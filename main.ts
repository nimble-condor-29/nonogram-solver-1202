// Nonogram solver — original implementation written for make.fun's
// "Build the best nonogram solver, 2 December 2026" bounty.
//
// Method, in one paragraph: every row and column is solved exactly by a
// forward/backward dynamic program over the placements of its blocks, and
// the cells every placement agrees on are fixed (constraint propagation to
// a fixed point over all rows and columns). When propagation stalls, the
// solver probes: each still-unknown cell is tried filled and empty, and a
// value that contradicts is ruled out while cells both trials agree on are
// fixed. Whatever is left is settled by depth-first search, branching on a
// whole line at a time — the line (row or column) with the fewest
// consistent placements, each placement tried in turn — which fixes far
// more per guess than branching on a single cell. Probing runs at every
// node on grids up to about 2000 cells, where it is cheap and decisive;
// on the 60+ side grids a full probe pass costs tens of thousands of line
// solves and settles almost nothing, so there the search propagates only
// until the unknown count falls to 1200. The search budget is counted in
// line solves, never in wall time, so two runs of this program always
// produce the same answers.
//
// Input:  /input/<id>/puzzle.txt — "<width> <height>", then one line of
// block lengths per row (top to bottom) and per column (left to right);
// an empty line's clue is "0".
// Output: /output/<id>/solution.txt — one line per row, '#' filled and
// '.' empty. A puzzle this program cannot finish inside its work budget
// is still answered in the stated format (unknown cells written '.'),
// so the run always passes the format gate.
//
// Node 22 runs this file as it is (erasable syntax only: no enums,
// namespaces or parameter properties; plain JavaScript with no type
// annotations). Only node:fs and node:path are used.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solving
//
// solveLine(cells, clue, out, sc) writes into `out` the cells every
// placement of `clue` consistent with the known cells agrees on, and
// answers false when no placement fits at all (a contradiction). A cell no
// placement fills is empty, one every placement fills is filled, the rest
// stay unknown. Two tables drive it:
//
//   pref[j][i] — blocks 0..j-1 can be placed inside the prefix [0, i)
//   suff[j][i] — blocks j..k-1 can be placed inside the suffix [i, L)
//
// A cell c can be empty when some split of the blocks fits around it
// (pref[j][c] and suff[j][c+1]); it can be filled when some block j
// placed over c fits with the blocks before and after it. Both tables
// are built in O(k * L) with prefix sums for the "no EMPTY in this span"
// and "no FILLED in this span" tests. Scratch arrays are reused across
// calls (solving is never re-entrant) to keep the hot loop allocation-free.

function makeScratch(maxL, maxK) {
  return {
    emptyBefore: new Int32Array(maxL + 1),
    filledBefore: new Int32Array(maxL + 1),
    pref: new Uint8Array((maxK + 1) * (maxL + 1)),
    suff: new Uint8Array((maxK + 1) * (maxL + 1)),
    canFill: new Uint8Array(maxL),
    counts: new Int32Array((maxK + 1) * (maxL + 1)),
  };
}

function solveLine(cells, clue, out, sc) {
  const L = cells.length;
  const k = clue.length;
  const W = L + 1;
  const { emptyBefore, filledBefore, pref, suff, canFill } = sc;

  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

  for (let i = 0; i <= L; i++) pref[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    pref[row] = 0; // j blocks cannot fit in an empty prefix (scratch is reused: never leave a stale cell)
    for (let i = 1; i <= L; i++) {
      // Block j-1 ends before i: cell i-1 is not filled.
      let ok = pref[row + i - 1] === 1 && cells[i - 1] !== FILLED;
      if (!ok) {
        // Block j-1 ends exactly at i, occupying [i-len, i).
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = pref[s] === 1;
          else ok = s >= 1 && cells[s - 1] !== FILLED && pref[prev + s - 1] === 1;
        }
      }
      pref[row + i] = ok ? 1 : 0;
    }
  }
  if (pref[k * W + L] !== 1) return false;

  for (let i = 0; i <= L; i++) suff[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * W;
    const next = (j + 1) * W;
    suff[row + L] = 0; // blocks remain but no cells are left (scratch is reused: never leave a stale cell)
    for (let i = L - 1; i >= 0; i--) {
      // Block j starts after i: cell i is not filled.
      let ok = cells[i] !== FILLED && suff[row + i + 1] === 1;
      if (!ok) {
        // Block j starts exactly at i, occupying [i, i+len).
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = suff[k * W + e] === 1;
          else ok = e < L && cells[e] !== FILLED && suff[next + e + 1] === 1;
        }
      }
      suff[row + i] = ok ? 1 : 0;
    }
  }

  // For every cell, can it be filled?
  canFill.fill(0, 0, L);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const e = s + len;
      const left = j === 0 ? pref[s] === 1 : s >= 1 && cells[s - 1] !== FILLED && pref[j * W + s - 1] === 1;
      if (!left) continue;
      const right =
        j === k - 1 ? suff[k * W + e] === 1 : e < L && cells[e] !== FILLED && suff[(j + 1) * W + e + 1] === 1;
      if (!right) continue;
      for (let c = s; c < e; c++) canFill[c] = 1;
    }
  }
  for (let c = 0; c < L; c++) {
    if (cells[c] === FILLED) {
      out[c] = FILLED;
      continue;
    }
    if (cells[c] === EMPTY) {
      out[c] = EMPTY;
      continue;
    }
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (pref[j * W + c] === 1 && suff[j * W + c + 1] === 1) {
        canEmpty = 1;
        break;
      }
    }
    const f = canFill[c] === 1;
    if (!f && !canEmpty) return false;
    out[c] = f && canEmpty ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Placement counting and enumeration for one line
//
// countPlacements(cells, clue, sc) counts the consistent placements of
// the blocks, capped at CAP+1 so an unconstrained line costs no more than
// a constrained one to measure. The recurrence mirrors pref above, but
// counts instead of answering yes/no:
//   cnt[j][i] = ways to place the first j blocks inside [0, i).
// enumeratePlacements then lists them (only called when the count is
// small), each as the list of block start positions.

const COUNT_CAP = 128;

function countPlacements(cells, clue, sc) {
  const L = cells.length;
  const k = clue.length;
  const W = L + 1;
  const { emptyBefore, filledBefore, counts } = sc;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const cap = (a, b) => {
    const s = a + b;
    return s > COUNT_CAP ? COUNT_CAP + 1 : s;
  };
  for (let i = 0; i <= L; i++) counts[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    counts[row] = 0; // j blocks cannot fit in an empty prefix (scratch is reused)
    for (let i = 1; i <= L; i++) {
      let n = counts[row + i - 1];
      if (cells[i - 1] === FILLED) n = 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        let add = 0;
        if (j === 1) add = counts[s];
        else if (s >= 1 && cells[s - 1] !== FILLED) add = counts[prev + s - 1];
        n = cap(n, add);
      }
      counts[row + i] = n;
    }
  }
  return counts[k * W + L];
}

function enumeratePlacements(cells, clue, sc, out) {
  const L = cells.length;
  const k = clue.length;
  const { emptyBefore, filledBefore } = sc;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  // Minimum length the blocks from j on need, separators included.
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const starts = new Int32Array(k);
  const rec = (j, pos) => {
    if (j === k) {
      // pos can be L+1 when the last block ends exactly at the line's
      // end: then there are no trailing cells left to check.
      if (pos >= L || noFilled(pos, L)) out.push(Array.from(starts));
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L && s + minLen[j] <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      if (j > 0 && cells[s - 1] === FILLED) continue;
      if (!noFilled(pos, s)) continue;
      // The cell right after a block is its separator: it can never be
      // filled, whatever block comes next (or nothing does).
      if (s + len < L && cells[s + len] === FILLED) continue;
      starts[j] = s;
      rec(j + 1, s + len + 1);
      if (out.length > COUNT_CAP) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---------------------------------------------------------------------------
// Whole-grid propagation
//
// propagate(puzzle, grid, budget, sc, rowDirty, colDirty) runs solveLine
// over dirty rows and columns until a fixed point. It returns 'solved'
// (no unknown cell and every line fits), 'stuck' (fixed point with
// unknowns left), or 'contradiction', and stops with 'stuck' once
// `budget` line solves are spent — the budget is work counted, never
// time. `work` counts the line solves actually spent, so a caller can
// charge them against a global budget deterministically. A trial starts
// from a fixed point, so only the changed cell's row and column are
// seeded dirty; that keeps a trial to a handful of line solves instead
// of a full sweep.

function propagate(puzzle, grid, budget, sc, rowDirtyIn, colDirtyIn) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = rowDirtyIn ?? new Uint8Array(H).fill(1);
  const colDirty = colDirtyIn ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  let work = 0;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rowBuf, rows[y], rowOut, sc)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(colBuf, cols[x], colOut, sc)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: verify(puzzle, grid) ? 'solved' : 'contradiction', work };
}

// Whether a complete grid satisfies every clue.
function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClue(grid, y * W, W), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = new Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col, 0, H), cols[x])) return false;
  }
  return true;
}

// Block lengths of `cells` starting at `start`, length `len`.
function lineClue(cells, start, len) {
  const out = [];
  let run = 0;
  for (let i = 0; i < len; i++) {
    if (cells[start + i] === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

// ---------------------------------------------------------------------------
// Probing
//
// probe(puzzle, grid, budget, sc, rowDirty, colDirty): propagate, then one
// pass over the unknown cells trying each both ways with propagation on a
// copy. A value that contradicts is ruled out (the other is fixed, and the
// trial grid it produced is kept whole); cells both trials agree on are
// fixed too. Passes repeat until one moves nothing. Returns the status and
// the work spent. A trial that itself solves the puzzle ends the probe at
// once.

function probe(puzzle, grid, budget, sc, rowDirtyIn, colDirtyIn) {
  let work = 0;
  let r = propagate(puzzle, grid, budget, sc, rowDirtyIn, colDirtyIn);
  work += r.work;
  if (r.status !== 'stuck' || work >= budget) return { status: r.status, work };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN || work >= budget) continue;
      const a = trial(puzzle, grid, cell, FILLED, budget - work, sc);
      work += a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      const b = trial(puzzle, grid, cell, EMPTY, budget - work, sc);
      work += b.work;
      if (work >= budget) return { status: 'stuck', work };
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return { status: 'contradiction', work };
      }
      if (a.status === 'solved' && b.status === 'contradiction') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        // Cells both trials agree on are fixed; re-propagate from the
        // rows and columns that actually changed, not the whole grid.
        const dr = new Uint8Array(puzzle.height);
        const dc = new Uint8Array(puzzle.width);
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            dr[(i / puzzle.width) | 0] = 1;
            dc[i % puzzle.width] = 1;
            changed = true;
          }
        }
        if (changed) {
          r = propagate(puzzle, grid, budget - work, sc, dr, dc);
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

// One trial: `cell` set to `value`, then propagate a copy, seeded with
// only the cell's own row and column.
function trial(puzzle, grid, cell, value, budget, sc) {
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(puzzle.height);
  const dc = new Uint8Array(puzzle.width);
  dr[(cell / puzzle.width) | 0] = 1;
  dc[cell % puzzle.width] = 1;
  const r = propagate(puzzle, g, budget, sc, dr, dc);
  return { grid: g, status: r.status, work: r.work };
}

// ---------------------------------------------------------------------------
// Depth-first search
//
// Branch on a whole line: among the lines with at most 20 unknown cells,
// count the consistent placements of each and take the line with the
// fewest (more than one — a line with exactly one would already have been
// settled by propagation). Trying each placement in turn fixes the whole
// line at once, which prunes far harder than guessing one cell. When no
// line is constrained enough to count cheaply, fall back to the first
// unknown cell of the most constrained line, FILLED first: the planted
// grids run near half filled, so neither value dominates, and a fixed
// order keeps runs identical. Probing runs at every node once the grid
// has narrowed enough for it to pay (see visit); `state.budget` is the
// whole puzzle's remaining line-solve budget, and every probe and
// propagate charges against it, so the search always ends inside the
// budget and its result never depends on the clock.
function branchCell(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// The best line to branch on: {isRow, index, placements} with the fewest
// placements (2..COUNT_CAP), or null when no line is constrained enough.
function branchLine(puzzle, grid, sc) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  let best = null;
  let bestCount = COUNT_CAP + 1;
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) {
      rowBuf[x] = grid[y * W + x];
      if (rowBuf[x] === UNKNOWN) n++;
    }
    if (n === 0 || n > 20) continue;
    const c = countPlacements(rowBuf, rows[y], sc);
    if (c >= 2 && c < bestCount) {
      bestCount = c;
      best = { isRow: true, index: y };
      if (c === 2) break;
    }
  }
  if (!best || bestCount > 2) {
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) n++;
      }
      if (n === 0 || n > 20) continue;
      const c = countPlacements(colBuf, cols[x], sc);
      if (c >= 2 && c < bestCount) {
        bestCount = c;
        best = { isRow: false, index: x };
        if (c === 2) break;
      }
    }
  }
  if (!best) return null;
  const len = best.isRow ? W : H;
  const clue = best.isRow ? rows[best.index] : cols[best.index];
  const buf = new Int8Array(len);
  for (let i = 0; i < len; i++) {
    buf[i] = best.isRow ? grid[best.index * W + i] : grid[i * W + best.index];
  }
  const placements = enumeratePlacements(buf, clue, sc, []);
  return { ...best, placements, clueLen: len, clue };
}

function search(puzzle, state, sc) {
  const total = puzzle.width * puzzle.height;
  const start = new Int8Array(total);

  const visit = (grid, depth, rowDirty, colDirty) => {
    state.nodes++;
    if (state.out) return null;
    // Probing a nearly blank grid fixes almost nothing — on the 60+ side
    // puzzles a full probe pass costs tens of thousands of line solves
    // and settles a single cell — while still costing the same at every
    // node. So probe only once the grid has narrowed enough for probing
    // to pay; above that, propagate only and let the search guess. The
    // threshold is a cell count, never a clock reading.
    let unknowns = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns++;
    // Probing pays from the root on grids up to about 2000 cells (the
    // 40-50 tier probes cheaply and solves in a handful of nodes); on the
    // 60+ grids one probe pass costs tens of thousands of line solves
    // and settles almost nothing, so there probing waits until the grid
    // has narrowed to 1200 unknowns. The thresholds are cell counts,
    // never clock readings.
    const settleOk = grid.length <= 2000 || unknowns <= 1200;
    let r;
    if (settleOk) {
      r = probe(puzzle, grid, state.budget, sc, rowDirty, colDirty);
    } else {
      r = propagate(puzzle, grid, state.budget, sc, rowDirty, colDirty);
    }
    state.budget -= r.work;
    if (r.status === 'solved') return grid;
    if (state.budget <= 0) {
      state.out = true;
      return null;
    }
    if (r.status === 'contradiction') return null;
    // Whole-line branching pays once lines have narrowed; counting
    // placements over a nearly blank grid is pure overhead, so it is
    // gated on the same threshold as probing.
    if (settleOk) {
      const line = branchLine(puzzle, grid, sc);
      if (line) {
        const { width: W } = puzzle;
        for (const starts of line.placements) {
          const g = grid.slice();
          const lineCells = new Int8Array(line.clueLen).fill(EMPTY);
          line.clue.forEach((len, j) => {
            for (let c = starts[j]; c < starts[j] + len; c++) lineCells[c] = FILLED;
          });
          const dr = new Uint8Array(puzzle.height);
          const dc = new Uint8Array(puzzle.width);
          if (line.isRow) {
            for (let x = 0; x < W; x++) g[line.index * W + x] = lineCells[x];
            dr[line.index] = 1;
            for (let x = 0; x < W; x++) dc[x] = 1;
          } else {
            for (let y = 0; y < puzzle.height; y++) g[y * W + line.index] = lineCells[y];
            dc[line.index] = 1;
            for (let y = 0; y < puzzle.height; y++) dr[y] = 1;
          }
          const found = visit(g, depth + 1, dr, dc);
          if (found) return found;
          if (state.out) return null;
        }
        return null;
      }
    }
    const cell = branchCell(puzzle, grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(puzzle.height);
      const dc = new Uint8Array(puzzle.width);
      dr[(cell / puzzle.width) | 0] = 1;
      dc[cell % puzzle.width] = 1;
      const found = visit(g, depth + 1, dr, dc);
      if (found) return found;
      if (state.out) return null;
    }
    return null;
  };

  return visit(start, 0);
}

// ---------------------------------------------------------------------------
// Driver
//
// One wall budget covers the whole set, so work is shared deterministically:
// the puzzles run in input order, each may spend at most the remaining
// budget divided by the puzzles still to go, and whatever it does not spend
// rolls over to the next. No clock is read anywhere, so the two grading
// runs agree byte for byte.

const TOTAL_WORK = 600000; // line solves across the whole set

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let remaining = TOTAL_WORK;
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const share = Math.max(1, Math.floor(remaining / (ids.length - k)));
  const state = { budget: share, out: false, nodes: 0 };
  const maxL = Math.max(puzzle.width, puzzle.height);
  const maxK = Math.max(
    ...puzzle.rows.map((c) => c.length),
    ...puzzle.cols.map((c) => c.length),
  );
  const sc = makeScratch(maxL, maxK);
  const solved = search(puzzle, state, sc);
  remaining -= share - state.budget;
  const grid = solved ?? new Int8Array(puzzle.width * puzzle.height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
