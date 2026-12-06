# Rubik's Cube Solver — two-phase solver, three orientations

A Rubik's Cube solver built on Herbert Kociemba's two-phase algorithm, written
from scratch for the make.fun bounty "Build the best Rubik's Cube solver".

## How it works

The cube is kept as cubies (corner/edge permutation and orientation) and
reduced to Kociemba's coordinates: corner twist, edge flip, the UD-slice, and
the corner/edge blocks. Phase 1 drives the cube into the subgroup
H = <U, D, R2, F2, L2, B2>; phase 2 finishes inside H. All move and pruning
tables are built at startup by breadth-first search, so the repository ships
no precomputed tables.

For each cube the solver first secures a valid solution (the first one found,
at most 22 moves), then improves it: it enumerates every phase-1 solution of
length at most 12, ranks them by their phase-2 lower bound, and tries phase 2
best-first, keeping the shortest solution. Candidates are tried best-first, so
the search stops as soon as no untried candidate can beat the best — it proves
the best two-phase solution of that orientation.

The same search runs on three reorientations of the cube (the identity and
the two 90-degree whole-cube rotations that put a different pair of faces on
the U/D axis), and the shortest solution across all three is kept. A
reorientation rotates the facelet positions and then relabels the colours so
the centres come back, which keeps the cube valid; the solution moves are
mapped back to the original orientation.

Everything is budgeted by node count, never by the wall clock, so two runs on
the same input produce byte-identical output.

## How it beats the house baseline

The house baseline (make.fun's two-phase 1.0.0) stops at its first solution of
at most 22 moves. This solver keeps searching for shorter solutions and
searches three orientations instead of one. On the practice set it averages
about 19 moves per cube (baseline: 22), scoring 697,332 against the
baseline's 585,405. On two freshly drawn random sets it scored 719,171 and
720,747.

## Run it

Requires Node.js 22+. No dependencies, nothing to install.

```sh
node main.ts
```

It reads `/input/<id>/cube.txt` for each instance (a 54-letter facelet string,
Kociemba order) and writes `/output/<id>/solution.txt` (space-separated moves,
half-turn metric). For local testing the directories can be overridden:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Attribution

The algorithm follows Kociemba's published two-phase method (as popularised
by the cubejs implementation, MIT, Copyright (c) 2013-2017 Petri Lehtinen and
Copyright (c) 2018 Ludovic Fernandez). The code here is an independent
implementation; see NOTICE.
