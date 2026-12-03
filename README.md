# Nonogram Solver

A fast, original nonogram (paint-by-numbers) solver written for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty.

## Method

- **Exact line solving.** Every row and column is solved by a
  forward/backward dynamic program over the placements of its blocks; the
  cells every placement agrees on are fixed. Propagation runs to a fixed
  point over all rows and columns.
- **Probing.** Each still-unknown cell is tried filled and empty; a value
  that contradicts is ruled out, and cells both trials agree on are fixed.
  On grids up to about 2000 cells probing runs at every search node; on
  larger grids it waits until the unknown count falls to 1200, because a
  full probe pass over a nearly blank 60+ grid costs tens of thousands of
  line solves and settles almost nothing.
- **Depth-first search, branching on whole lines.** The solver branches on
  the line (row or column) with the fewest consistent placements — counted
  by a capped DP, enumerated lazily — and tries each placement in turn,
  which fixes far more per guess than branching on a single cell. It falls
  back to the first unknown cell of the most constrained line when no line
  is constrained enough to count cheaply.
- **Deterministic work budget.** The search budget is counted in line
  solves, never in wall time, and is shared across the set's 10 puzzles
  with unspent budget rolling over. No clock is read anywhere, so two runs
  produce byte-identical answers.

## Usage

```sh
node main.ts   # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

With `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` set, those directories are
used instead (the way the kit's local grading runs it). Node 22 runs
`main.ts` as it is (erasable syntax only; no dependencies beyond
`node:fs` and `node:path`).

## Local results (kit `grade-local`, process driver)

- Practice set: **600,000 / 1,000,000** — 6 of 10 puzzles solved
  (all four 15–30 puzzles and both 40–50 puzzles; the four 60–70 puzzles
  are not solved inside the work budget). House baseline `line-guess`
  scores 200,000 on the same set.
- Two freshly drawn sets from the kit's own generator: 400,000 and
  500,000, so the expected scored-set result is around 500,000.
- Whole-set wall time about 17 s on this machine, inside the 60 s budget;
  two runs produce byte-identical outputs.
- Line solver, placement counter and placement enumerator verified against
  a brute-force reference on 3,000 random lines.

## License

MIT. See `LICENSE`.
