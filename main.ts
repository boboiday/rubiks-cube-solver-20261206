// Rubik's Cube solver — Herbert Kociemba's two-phase algorithm, written from scratch
// for the make.fun "Build the best Rubik's Cube solver" bounty (rubiks-cube-solver-01).
//
// How it works:
//   * The cube is kept as cubies (corner permutation/orientation, edge
//     permutation/orientation) and reduced to Kociemba's coordinates: corner twist
//     (3^7), edge flip (2^11), the UD-slice (495), the corner block URF..DLF
//     (20160) and the edge blocks UR..DF (20160), UR..UL (1320), UB..DF (1320).
//   * Phase 1 drives the cube into the subgroup H = <U, D, R2, F2, L2, B2> (all
//     orientations and the slice solved); phase 2 finishes inside H. Pruning tables
//     for both phases are built at startup by breadth-first search, so the repo
//     ships no tables at all.
//   * For each cube the search first secures a solution (first one found, at most
//     22 moves), then improves it: it enumerates every phase-1 solution of length
//     at most 12, scores each by its phase-2 lower bound, and tries phase 2 in
//     that order, keeping the shortest solution found. Because candidates are
//     tried best-first, the search stops as soon as no untried candidate can beat
//     the best — so it proves the best two-phase solution of that orientation.
//   * The same search is run on three reorientations of the cube (the identity
//     and the two 90-degree whole-cube rotations that put a different pair of
//     faces on the U/D axis). A reorientation is a rotation of the facelet
//     positions followed by a relabelling of the colours, which restores the
//     centres and keeps the cube valid; the solution moves are mapped back.
//   * Everything is budgeted by node count, never by the wall clock, so two runs
//     on the same input produce byte-identical output.
//
// The algorithm follows Kociemba's published two-phase method (as popularised by
// the cubejs implementation, MIT, Copyright (c) 2013-2017 Petri Lehtinen and
// Copyright (c) 2018 Ludovic Fernandez); the code here is an independent
// implementation. See NOTICE for the attribution.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ cubies

const FACES = 'URFDLB';

// The six face turns as cubie permutations and orientation deltas, in the order
// U R F D L B. A corner is named by the faces meeting at its home position
// (URF UFL ULB UBR DFR DLF DBL DRB = 0..7); an edge likewise
// (UR UF UL UB DR DF DL DB FR FL BL BR = 0..11).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function freshCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

// Multiply the cubie by a face turn (in place, corners and edges separately).
function turnCorners(c, m) {
  const cp = new Array(8);
  const co = new Array(8);
  for (let to = 0; to < 8; to++) {
    const from = m.cp[to];
    cp[to] = c.cp[from];
    co[to] = (c.co[from] + m.co[to]) % 3;
  }
  c.cp = cp;
  c.co = co;
}
function turnEdges(c, m) {
  const ep = new Array(12);
  const eo = new Array(12);
  for (let to = 0; to < 12; to++) {
    const from = m.ep[to];
    ep[to] = c.ep[from];
    eo[to] = (c.eo[from] + m.eo[to]) % 2;
  }
  c.ep = ep;
  c.eo = eo;
}
// Apply move number m (face * 3 + power; power 0 quarter, 1 half, 2 counter).
function applyMove(c, m) {
  const face = BASIC[(m / 3) | 0];
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) {
    turnCorners(c, face);
    turnEdges(c, face);
  }
}

// Facelet positions of each corner and edge, Kociemba's numbering.
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)], [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)], [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)], [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)], [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)], [fidx('U', 8), fidx('F', 2)], [fidx('U', 4), fidx('L', 2)], [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)], [fidx('D', 2), fidx('F', 8)], [fidx('D', 4), fidx('L', 8)], [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)], [fidx('F', 4), fidx('L', 6)], [fidx('B', 6), fidx('L', 4)], [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The cubie a 54-letter facelet string names, or null when it names no cube.
function cubieFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = freshCubie();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------- coordinates

const Cnk = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const factorial = (n) => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};
const rotateLeft = (a, l, r) => {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
};
const rotateRight = (a, l, r) => {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
};

// The index of a run of cubies (corners start..end, or edges start..end) in a
// cubie: a combination part (which positions hold them) times a permutation part
// (their order), the standard factorial-number-system encoding.
function permIndex(corners, start, end, fromEnd) {
  const span = end - start;
  const maxB = factorial(span + 1);
  const last = corners ? 7 : 11;
  const name = corners ? 'cp' : 'ep';
  const our = new Array(span + 1).fill(0);
  return {
    get(cube) {
      const perm = cube[name];
      for (let i = 0; i <= span; i++) our[i] = -1;
      let a = 0;
      let b = 0;
      let x = 0;
      if (fromEnd) {
        for (let j = last; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(last - j, x + 1);
            our[span - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= last; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(j, x + 1);
            our[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = span; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) {
          rotateLeft(our, 0, j);
          k++;
        }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
    set(cube, index) {
      for (let i = 0; i <= span; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[name];
      for (let i = 0; i <= last; i++) perm[i] = -1;
      for (let j = 1; j <= span; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) {
          rotateRight(our, 0, j);
          k--;
        }
      }
      let x = span;
      if (fromEnd) {
        for (let j = 0; j <= last; j++) {
          const c = Cnk(last - j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[span - x];
            a -= c;
            x--;
          }
        }
      } else {
        for (let j = last; j >= 0; j--) {
          const c = Cnk(j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[x];
            a -= c;
            x--;
          }
        }
      }
      return cube;
    },
  };
}

const COORD = {
  twist: {
    set(cube, twist) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) {
        const ori = twist % 3;
        twist = (twist / 3) | 0;
        cube.co[i] = ori;
        parity += ori;
      }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i];
      return v;
    },
  },
  flip: {
    set(cube, flip) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) {
        const ori = flip % 2;
        flip = (flip / 2) | 0;
        cube.eo[i] = ori;
        parity += ori;
      }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i];
      return v;
    },
  },
  URFtoDLF: permIndex(true, 0, 5, false),
  URtoUL: permIndex(false, 0, 2, false),
  UBtoDF: permIndex(false, 3, 5, false),
  URtoDF: permIndex(false, 0, 5, false),
  FRtoBR: permIndex(false, 8, 11, true),
};

function cornerParity(cube) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------------- tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRtoBR = 11880;
const N_SLICE1 = 495;
const N_SLICE2 = 24;
const N_URFtoDLF = 20160;
const N_URtoDF = 20160;
const N_URtoUL = 1320;
const N_UBtoDF = 1320;
const N_PARITY = 2;

const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];

// The moves allowed after a move of face `last` (6 = start): never the same
// face twice running, and opposite faces only in the order U D, R L, F B.
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) {
    if (last === 6 || (face !== last && face !== last - 3)) {
      for (let p = 0; p < 3; p++) out.push(face * 3 + p);
    }
  }
  return out;
});
const NEXT2 = Array.from({ length: 7 }, (_, last) =>
  MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)),
);

const T = {};

function moveTable(corners, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = freshCubie();
  const apply = corners ? turnCorners : turnEdges;
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        apply(cube, BASIC[j]);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      apply(cube, BASIC[j]);
    }
  }
  return table;
}

function pruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) {
          table[j] = depth + 1;
          done++;
        }
      }
    }
  }
  return table;
}

function initTables() {
  if (T.ready) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', N_FRtoBR);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = moveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = moveTable(false, 'UBtoDF', N_UBtoDF);
  T.merge = new Int32Array(336 * 336);
  const a = freshCubie();
  const b = freshCubie();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) {
            v = -1;
            break;
          }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = v === -1 ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  T.sliceTwist = pruningTable(N_SLICE1 * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE1;
    const twist = (i / N_SLICE1) | 0;
    return T.twist[twist * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE1 * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE1;
    const flip = (i / N_SLICE1) | 0;
    return T.flip[flip * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFtoDLF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URtoDF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = true;
}

// ---------------------------------------------------------------------- search

const dist1 = (flip, twist, slice) =>
  Math.max(T.sliceFlip[N_SLICE1 * flip + slice], T.sliceTwist[N_SLICE1 * twist + slice]);
const dist2 = (urtodf, urftodlf, slice24, parity) =>
  Math.max(
    T.sliceURtoDFParity[(N_SLICE2 * urtodf + slice24) * 2 + parity],
    T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + slice24) * 2 + parity],
  );

function startCoords(cube) {
  return {
    flip: COORD.flip.get(cube),
    twist: COORD.twist.get(cube),
    frtobr: COORD.FRtoBR.get(cube),
    parity: cornerParity(cube),
    urftodlf: COORD.URFtoDLF.get(cube),
    urtoul: COORD.URtoUL.get(cube),
    ubtodf: COORD.UBtoDF.get(cube),
  };
}

// The first solution of at most maxLength moves (nested two-phase search,
// stopping at the first one). Used only to secure a valid answer quickly.
function solveFirst(sc, maxLength) {
  const path = new Int8Array(64);
  let found = null;
  let spent = 0;

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    spent++;
    if (togo === 0) return urtodf === 0 && urftodlf === 0 && frtobr === 0 && parity === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (
        phase2(
          depth + 1,
          togo - 1,
          T.URtoDF[urtodf * 18 + m],
          T.URFtoDLF[urftodlf * 18 + m],
          T.FRtoBR[frtobr * 18 + m],
          PARITY_MOVE[parity][m],
          (m / 3) | 0,
        )
      ) {
        return true;
      }
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = sc.urftodlf;
    let frtobr = sc.frtobr;
    let parity = sc.parity;
    let urtoul = sc.urtoul;
    let ubtodf = sc.ubtodf;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m];
      frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m];
      ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 <= maxLength; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        found = Array.from(path.subarray(0, d1 + d2));
        return true;
      }
    }
    return false;
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    spent++;
    const d1est = dist1(flip, twist, slice);
    if (togo === 0) {
      if (d1est === 0) return startPhase2(depth);
      return false;
    }
    if (d1est > togo) return false;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (
        phase1(
          depth + 1,
          togo - 1,
          T.flip[flip * 18 + m],
          T.twist[twist * 18 + m],
          (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0,
          (m / 3) | 0,
        )
      ) {
        return true;
      }
    }
    return false;
  }

  for (let d1 = 0; d1 <= maxLength && found === null; d1++) {
    phase1(0, d1, sc.flip, sc.twist, (sc.frtobr / 24) | 0, 6);
  }
  return { moves: found, nodes: spent };
}

// The best two-phase solution of this orientation: enumerate every phase-1
// solution of length at most 12, rank them by their phase-2 lower bound, and
// try phase 2 best-first. Stops when no untried candidate can beat bestLen,
// which proves the best solution of this orientation. `budget` caps the nodes
// spent; a truncated run still returns the best solution found so far (the
// candidates found before the cap are still tried, best-first).
function solveBest(sc, budget, bestLen) {
  const path = new Int8Array(32);
  const p2path = new Int8Array(32);
  const cands = [];
  let spent = 0;
  let stop = false;
  let best = null;
  let bestLenNow = bestLen;

  function phase2(depth, togo, urtodf, urftodlf, slice24, parity, last) {
    if (++spent > budget) {
      stop = true;
      return false;
    }
    if (togo === 0) return urtodf === 0 && urftodlf === 0 && slice24 === 0 && parity === 0;
    if (dist2(urtodf, urftodlf, slice24, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      p2path[depth] = m;
      if (
        phase2(
          depth + 1,
          togo - 1,
          T.URtoDF[urtodf * 18 + m],
          T.URFtoDLF[urftodlf * 18 + m],
          T.FRtoBR[slice24 * 18 + m],
          PARITY_MOVE[parity][m],
          (m / 3) | 0,
        )
      ) {
        return true;
      }
      if (stop) return false;
    }
    return false;
  }

  function phase1(depth, targetD1, flip, twist, frtobr, last) {
    if (++spent > budget) {
      stop = true;
      return;
    }
    const slice = (frtobr / 24) | 0;
    const d1est = dist1(flip, twist, slice);
    if (depth === targetD1) {
      if (d1est === 0) {
        let urftodlf = sc.urftodlf;
        let fr = sc.frtobr;
        let parity = sc.parity;
        let urtoul = sc.urtoul;
        let ubtodf = sc.ubtodf;
        for (let i = 0; i < targetD1; i++) {
          const m = path[i];
          urftodlf = T.URFtoDLF[urftodlf * 18 + m];
          fr = T.FRtoBR[fr * 18 + m];
          parity = PARITY_MOVE[parity][m];
          urtoul = T.URtoUL[urtoul * 18 + m];
          ubtodf = T.UBtoDF[ubtodf * 18 + m];
        }
        const urtodf = T.merge[urtoul * 336 + ubtodf];
        cands.push({
          d1: targetD1,
          p1: Array.from(path.subarray(0, targetD1)),
          urtodf,
          urftodlf,
          slice24: fr,
          parity,
          d2min: dist2(urtodf, urftodlf, fr, parity),
        });
      }
      return;
    }
    if (d1est === 0) return;
    if (d1est > targetD1 - depth) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, targetD1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], T.FRtoBR[frtobr * 18 + m], (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 <= 12 && !stop; d1++) {
    phase1(0, d1, sc.flip, sc.twist, sc.frtobr, 6);
  }
  cands.sort((a, b) => a.d1 + a.d2min - (b.d1 + b.d2min) || a.d1 - b.d1);
  for (const c of cands) {
    if (stop) break;
    if (c.d1 + c.d2min >= bestLenNow) break;
    const last = c.d1 === 0 ? 6 : (c.p1[c.d1 - 1] / 3) | 0;
    for (let d2 = c.d2min; c.d1 + d2 < bestLenNow; d2++) {
      for (let i = 0; i < c.d1; i++) p2path[i] = c.p1[i];
      if (phase2(c.d1, d2, c.urtodf, c.urftodlf, c.slice24, c.parity, last)) {
        best = Array.from(p2path.subarray(0, c.d1 + d2));
        bestLenNow = c.d1 + d2;
        break;
      }
      if (stop) break;
    }
  }
  return { moves: best, nodes: spent, complete: !stop };
}

// ---------------------------------------------------------------- reorientation

// A facelet's 3D position and outward normal, by facelet index (face order
// U R F D L B, nine facelets each, read row by row as seen from outside).
const FNORM = { U: [0, 1, 0], R: [1, 0, 0], F: [0, 0, 1], D: [0, -1, 0], L: [-1, 0, 0], B: [0, 0, -1] };
const FPOS = new Array(54);
const FNOR = new Array(54);
for (let r = 0; r < 3; r++) {
  for (let c = 0; c < 3; c++) {
    FPOS[r * 3 + c] = [c - 1, 1, r - 1];
    FNOR[r * 3 + c] = FNORM.U;
    FPOS[9 + r * 3 + c] = [1, 1 - r, 1 - c];
    FNOR[9 + r * 3 + c] = FNORM.R;
    FPOS[18 + r * 3 + c] = [c - 1, 1 - r, 1];
    FNOR[18 + r * 3 + c] = FNORM.F;
    FPOS[27 + r * 3 + c] = [c - 1, -1, 1 - r];
    FNOR[27 + r * 3 + c] = FNORM.D;
    FPOS[36 + r * 3 + c] = [-1, 1 - r, c - 1];
    FNOR[36 + r * 3 + c] = FNORM.L;
    FPOS[45 + r * 3 + c] = [1 - c, 1 - r, -1];
    FNOR[45 + r * 3 + c] = FNORM.B;
  }
}
const fkey = (p, n) => p.join(',') + '|' + n.join(',');
const FIDX = new Map(FPOS.map((p, i) => [fkey(p, FNOR[i]), i]));
const ROTMAT = {
  id: ([x, y, z]) => [x, y, z],
  z: ([x, y, z]) => [-y, x, z],
  x: ([x, y, z]) => [x, -z, y],
};
// Colour relabelling that restores the centres after the rotation, and the
// inverse face map for turning a solution of the reoriented cube back.
const SIGMA = {
  id: { U: 'U', R: 'R', F: 'F', D: 'D', L: 'L', B: 'B' },
  z: { U: 'L', R: 'U', D: 'R', L: 'D', F: 'F', B: 'B' },
  x: { U: 'F', F: 'D', D: 'B', B: 'U', R: 'R', L: 'L' },
};
const MOVE_BACK = {
  id: { U: 'U', R: 'R', F: 'F', D: 'D', L: 'L', B: 'B' },
  z: { U: 'R', R: 'D', F: 'F', D: 'L', L: 'U', B: 'B' },
  x: { U: 'B', R: 'R', F: 'U', D: 'F', L: 'L', B: 'D' },
};

// The cube seen with a different pair of faces on the U/D axis: rotate the
// facelet positions, then relabel the colours so the centres come back.
function reorientFacelets(s, rot) {
  const R = ROTMAT[rot];
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[FIDX.get(fkey(R(FPOS[i]), R(FNOR[i])))] = s[i];
  const sigma = SIGMA[rot];
  return out.map((ch) => sigma[ch]).join('');
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------------- driver

// Node budget per cube for the whole improvement pass (secure + all three
// orientations). Node counts, never the clock, so the run is deterministic.
const NODES_PER_CUBE = 80000000;
const MAX_LENGTH = 22;
const ORIENTATIONS = ['id', 'z', 'x'];

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = cubieFromFacelets(facelets);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);

  // Secure a valid answer first: the first solution of at most 22 moves.
  const sc0 = startCoords(cube);
  const secured = solveFirst(sc0, MAX_LENGTH);
  let best = secured.moves;
  let bestLen = best !== null ? best.length : MAX_LENGTH + 1;
  let spent = secured.nodes;

  // Improve it, orientation by orientation, with what budget is left.
  for (const rot of ORIENTATIONS) {
    const left = NODES_PER_CUBE - spent;
    if (left <= 0) break;
    const oriented = rot === 'id' ? facelets : reorientFacelets(facelets, rot);
    const ocube = rot === 'id' ? cube : cubieFromFacelets(oriented);
    if (ocube === null) continue;
    const sc = startCoords(ocube);
    const res = solveBest(sc, left, bestLen);
    spent += res.nodes;
    if (res.moves !== null && res.moves.length < bestLen) {
      const back = MOVE_BACK[rot];
      best = res.moves.map((m) => {
        const nm = moveName(m);
        return back[nm[0]] + nm.slice(1);
      });
      bestLen = res.moves.length;
    }
  }

  const text = best !== null ? best.map((m) => (typeof m === 'number' ? moveName(m) : m)).join(' ') : '';
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), text + '\n');
}
