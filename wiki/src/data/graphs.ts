/**
 * Exact BigInt rational Chevalley–Eilenberg cohomology engine for Dani–Mainkar Lie algebras,
 * plus the complete 23-graph Atlas dataset (all 18 graphs on <= 4 vertices + P₅, S₄, C₅, House, P₆).
 */

export interface GraphPreset {
  id: string;
  name: string;
  label: string;
  n: number;
  edges: [number, number][];
  category: 'path' | 'star' | 'cycle' | 'complete' | 'disconnected' | 'other';
  note?: string;
}

export interface CohomologyResult {
  n: number;
  m: number;
  edges: [number, number][];
  dim: number;
  betti: number[];
  ess: number[];
  total: number;
  euler: number;
  essEuler: number;
  bigraded: Record<string, number>;
  bySubset: Record<number, number[]>;
  isConnected: boolean;
  diam: number | null;
  symplectic: boolean;
  centerDim: number;
  tiraoBound: number;
  diamFibBound: number | null;
}

export interface AtlasGraphEntry {
  id: string;
  name: string;
  subtitle?: string;
  n: number;
  edges: [number, number][];
  m: number;
  dim: number;
  symplectic: boolean;
  diam: number | null;
  tirao: number;
  fib: number | null;
  total: number;
  betti: number[];
  ess: number[];
  presetId?: string;
  tags: string[];
  leanVerified: boolean;
  leanDecl: string;
  leanFile: string;
}

function bigAbs(x: bigint): bigint {
  return x < 0n ? -x : x;
}

function gcd(a: bigint, b: bigint): bigint {
  a = bigAbs(a);
  b = bigAbs(b);
  while (b !== 0n) {
    const t = a % b;
    a = b;
    b = t;
  }
  return a;
}

type Rat = [bigint, bigint];

function ratMake(n: bigint, d: bigint): Rat {
  if (n === 0n) return [0n, 1n];
  if (d < 0n) {
    n = -n;
    d = -d;
  }
  const g = gcd(n, d);
  return [n / g, d / g];
}

function ratSub(a: Rat, b: Rat): Rat {
  return ratMake(a[0] * b[1] - b[0] * a[1], a[1] * b[1]);
}

function ratDiv(a: Rat, b: Rat): Rat {
  return ratMake(a[0] * b[1], a[1] * b[0]);
}

function exactRank(rawRows: number[][], ncols: number): number {
  const mat: Rat[][] = [];
  for (let i = 0; i < rawRows.length; i++) {
    const row = rawRows[i];
    if (row.some((v) => v !== 0)) {
      mat.push(row.map((v): Rat => [BigInt(v), 1n]));
    }
  }
  let r = 0;
  const nrows = mat.length;
  for (let c = 0; c < ncols && r < nrows; c++) {
    let piv = -1;
    for (let i = r; i < nrows; i++) {
      if (mat[i][c][0] !== 0n) {
        piv = i;
        break;
      }
    }
    if (piv === -1) continue;
    if (piv !== r) {
      const tmp = mat[r];
      mat[r] = mat[piv];
      mat[piv] = tmp;
    }
    const pv = mat[r][c];
    for (let j = c; j < ncols; j++) {
      mat[r][j] = ratDiv(mat[r][j], pv);
    }
    for (let i = r + 1; i < nrows; i++) {
      const f = mat[i][c];
      if (f[0] === 0n) continue;
      mat[i][c] = [0n, 1n];
      for (let j = c + 1; j < ncols; j++) {
        if (mat[r][j][0] !== 0n) {
          mat[i][j] = ratSub(mat[i][j], ratMake(f[0] * mat[r][j][0], f[1] * mat[r][j][1]));
        }
      }
    }
    r++;
  }
  return r;
}

export function normalizeEdges(n: number, edges: [number, number][]): [number, number][] {
  const seen = new Set<string>();
  const out: [number, number][] = [];
  for (const [a, b] of edges) {
    if (a === b || a < 0 || b < 0 || a >= n || b >= n) continue;
    const u = a < b ? a : b;
    const v = a < b ? b : a;
    const key = `${u},${v}`;
    if (!seen.has(key)) {
      seen.add(key);
      out.push([u, v]);
    }
  }
  out.sort((e1, e2) => (e1[0] !== e2[0] ? e1[0] - e2[0] : e1[1] - e2[1]));
  return out;
}

export function fib(k: number): bigint {
  let a = 0n;
  let b = 1n;
  for (let i = 0; i < k; i++) {
    const t = a + b;
    a = b;
    b = t;
  }
  return a;
}

function connectedComponents(n: number, edges: [number, number][]) {
  const adj: number[][] = Array.from({ length: n }, () => []);
  for (const [u, v] of edges) {
    adj[u].push(v);
    adj[v].push(u);
  }
  const vis = new Array<boolean>(n).fill(false);
  const comps: { verts: number[]; edges: number }[] = [];
  for (let i = 0; i < n; i++) {
    if (vis[i]) continue;
    const stack = [i];
    vis[i] = true;
    const verts: number[] = [];
    while (stack.length > 0) {
      const u = stack.pop()!;
      verts.push(u);
      for (const w of adj[u]) {
        if (!vis[w]) {
          vis[w] = true;
          stack.push(w);
        }
      }
    }
    const vset = new Set(verts);
    let ecount = 0;
    for (const [u, v] of edges) {
      if (vset.has(u) && vset.has(v)) ecount++;
    }
    comps.push({ verts, edges: ecount });
  }
  return { comps, adj };
}

function graphDiameter(n: number, adj: number[][], isConnected: boolean): number | null {
  if (!isConnected || n <= 1) return isConnected ? 0 : null;
  let diam = 0;
  for (let s = 0; s < n; s++) {
    const dist = new Array<number>(n).fill(-1);
    dist[s] = 0;
    const q = [s];
    for (let qi = 0; qi < q.length; qi++) {
      const u = q[qi];
      for (const w of adj[u]) {
        if (dist[w] === -1) {
          dist[w] = dist[u] + 1;
          if (dist[w] > diam) diam = dist[w];
          q.push(w);
        }
      }
    }
  }
  return diam;
}

export function computeGraphCohomology(n: number, rawEdges: [number, number][]): CohomologyResult {
  const edges = normalizeEdges(n, rawEdges);
  const m = edges.length;
  const dim = n + m;
  const supp = new Array<number>(dim);
  const wt = new Array<number>(dim);
  for (let i = 0; i < n; i++) {
    supp[i] = 1 << i;
    wt[i] = 1;
  }
  for (let j = 0; j < m; j++) {
    const [u, v] = edges[j];
    supp[n + j] = (1 << u) | (1 << v);
    wt[n + j] = 2;
  }
  const fullMask = (1 << n) - 1;

  const groups = new Map<string, Map<number, number[][]>>();
  const cur: number[] = [];
  function gen(start: number, p: number, mk: number, w: number) {
    if (cur.length === p) {
      const gkey = `${mk}|${w}`;
      let byP = groups.get(gkey);
      if (!byP) {
        byP = new Map();
        groups.set(gkey, byP);
      }
      let arr = byP.get(p);
      if (!arr) {
        arr = [];
        byP.set(p, arr);
      }
      arr.push(cur.slice());
      return;
    }
    const need = p - cur.length;
    for (let idx = start; idx <= dim - need; idx++) {
      cur.push(idx);
      gen(idx + 1, p, mk | supp[idx], w + wt[idx]);
      cur.pop();
    }
  }
  for (let p = 0; p <= dim; p++) {
    gen(0, p, 0, 0);
  }

  const betti = new Array<number>(dim + 1).fill(0);
  const ess = new Array<number>(dim + 1).fill(0);
  const bigraded: Record<string, number> = {};
  const bySubset: Record<number, number[]> = {};

  for (const [gkey, byP] of groups.entries()) {
    const sep = gkey.indexOf('|');
    const mk = Number(gkey.slice(0, sep));
    const w = Number(gkey.slice(sep + 1));
    const ps = Array.from(byP.keys()).sort((a, b) => a - b);
    const ranks = new Map<number, number>();
    for (const p of ps) {
      const cols = byP.get(p);
      const rowsBasis = byP.get(p + 1);
      if (!cols || !rowsBasis || cols.length === 0 || rowsBasis.length === 0) {
        ranks.set(p, 0);
        continue;
      }
      const rowIdx = new Map<string, number>();
      for (let i = 0; i < rowsBasis.length; i++) {
        rowIdx.set(rowsBasis[i].join(','), i);
      }
      const matCols: number[][] = [];
      for (const S of cols) {
        const vec = new Array<number>(rowsBasis.length).fill(0);
        const Sset = new Set(S);
        let hasNz = false;
        for (let pos = 0; pos < S.length; pos++) {
          const x = S[pos];
          if (x >= n) {
            const [u, v] = edges[x - n];
            if (Sset.has(u) || Sset.has(v)) continue;
            const rest: number[] = [];
            let invU = 0;
            let invV = 0;
            for (let t = 0; t < S.length; t++) {
              if (t === pos) continue;
              const y = S[t];
              rest.push(y);
              if (y < u) invU++;
              if (y < v) invV++;
            }
            const sign = (pos + invU + invV) % 2 === 1 ? -1 : 1;
            rest.push(u, v);
            rest.sort((a, b) => a - b);
            const ri = rowIdx.get(rest.join(','))!;
            vec[ri] += sign;
            hasNz = true;
          }
        }
        if (hasNz) matCols.push(vec);
      }
      ranks.set(p, exactRank(matCols, rowsBasis.length));
    }
    for (const p of ps) {
      const dp = byP.get(p)!.length - (ranks.get(p) || 0) - (ranks.get(p - 1) || 0);
      if (dp === 0) continue;
      betti[p] += dp;
      if (mk === fullMask) ess[p] += dp;
      const bgKey = `${p},${w}`;
      bigraded[bgKey] = (bigraded[bgKey] || 0) + dp;
      if (!bySubset[mk]) bySubset[mk] = new Array<number>(dim + 1).fill(0);
      bySubset[mk][p] += dp;
    }
  }

  const total = betti.reduce((a, b) => a + b, 0);
  let euler = 0;
  let essEuler = 0;
  for (let p = 0; p <= dim; p++) {
    const s = p % 2 === 0 ? 1 : -1;
    euler += s * betti[p];
    essEuler += s * ess[p];
  }

  const { comps, adj } = connectedComponents(n, edges);
  const isConnected = comps.length === 1;
  const diam = graphDiameter(n, adj, isConnected);
  const isolatedCount = comps.filter((c) => c.verts.length === 1).length;
  const centerDim = m + isolatedCount;
  const nonCenterDim = n - isolatedCount;
  const tiraoBound = 2 ** (centerDim + Math.floor((nonCenterDim + 1) / 2));
  const diamFibBound = diam !== null ? Number(2n ** BigInt(diam) * fib(diam + 3)) : null;
  const symplectic = dim % 2 === 0 && comps.every((c) => c.edges <= c.verts.length);

  return {
    n,
    m,
    edges,
    dim,
    betti,
    ess,
    total,
    euler,
    essEuler,
    bigraded,
    bySubset,
    isConnected,
    diam,
    symplectic,
    centerDim,
    tiraoBound,
    diamFibBound,
  };
}

export function formatPolyLatex(coeffs: number[], variable = 'x'): string {
  const terms: string[] = [];
  for (let p = 0; p < coeffs.length; p++) {
    const c = coeffs[p];
    if (c === 0) continue;
    if (p === 0) terms.push(`${c}`);
    else if (p === 1) terms.push(c === 1 ? variable : `${c}${variable}`);
    else terms.push(c === 1 ? `${variable}^{${p}}` : `${c}${variable}^{${p}}`);
  }
  return terms.length > 0 ? terms.join(' + ') : '0';
}

export function polygonCoords(n: number, width: number, height: number, pad = 12): [number, number][] {
  const cx = width / 2;
  const cy = height / 2;
  const r = Math.min(width, height) / 2 - pad;
  const pts: [number, number][] = [];
  for (let i = 0; i < n; i++) {
    const ang = -Math.PI / 2 + (2 * Math.PI * i) / Math.max(n, 1);
    pts.push([cx + (n === 1 ? 0 : r * Math.cos(ang)), cy + (n === 1 ? 0 : r * Math.sin(ang))]);
  }
  return pts;
}

export const ATLAS_GRAPHS: AtlasGraphEntry[] = [
  {
    id: 'K1',
    name: 'K₁ = P₁',
    n: 1,
    edges: [],
    m: 0,
    dim: 1,
    symplectic: false,
    diam: 0,
    tirao: 2,
    fib: 2,
    total: 2,
    betti: [1, 1],
    ess: [0, 1],
    tags: ['path', 'complete', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: '2K1',
    name: '2K₁',
    n: 2,
    edges: [],
    m: 0,
    dim: 2,
    symplectic: true,
    diam: null,
    tirao: 4,
    fib: null,
    total: 4,
    betti: [1, 2, 1],
    ess: [0, 0, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_2k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'P2',
    name: 'P₂ = K₂',
    subtitle: '3D Heisenberg',
    n: 2,
    edges: [[0, 1]],
    m: 1,
    dim: 3,
    symplectic: false,
    diam: 1,
    tirao: 4,
    fib: 6,
    total: 6,
    betti: [1, 2, 2, 1],
    ess: [0, 0, 2, 1],
    tags: ['path', 'star', 'complete', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p2',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: '3K1',
    name: '3K₁',
    n: 3,
    edges: [],
    m: 0,
    dim: 3,
    symplectic: false,
    diam: null,
    tirao: 8,
    fib: null,
    total: 8,
    betti: [1, 3, 3, 1],
    ess: [0, 0, 0, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_3k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'P2+K1',
    name: 'P₂ + K₁',
    n: 3,
    edges: [[0, 1]],
    m: 1,
    dim: 4,
    symplectic: true,
    diam: null,
    tirao: 8,
    fib: null,
    total: 12,
    betti: [1, 3, 4, 3, 1],
    ess: [0, 0, 0, 2, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p2_k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'P3',
    name: 'P₃ = S₂',
    n: 3,
    edges: [[0, 1], [1, 2]],
    m: 2,
    dim: 5,
    symplectic: false,
    diam: 2,
    tirao: 16,
    fib: 20,
    total: 20,
    betti: [1, 3, 6, 6, 3, 1],
    ess: [0, 0, 1, 4, 3, 1],
    tags: ['path', 'star', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p3',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'K3',
    name: 'K₃ = C₃',
    subtitle: 'Free 2-step (3 gen)',
    n: 3,
    edges: [[0, 1], [1, 2], [0, 2]],
    m: 3,
    dim: 6,
    symplectic: true,
    diam: 1,
    tirao: 32,
    fib: 6,
    total: 36,
    betti: [1, 3, 8, 12, 8, 3, 1],
    ess: [0, 0, 2, 9, 8, 3, 1],
    tags: ['cycle', 'complete', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_k3',
    leanFile: 'Compute/AtlasCerts/SmallCerts.lean',
  },
  {
    id: '4K1',
    name: '4K₁',
    n: 4,
    edges: [],
    m: 0,
    dim: 4,
    symplectic: true,
    diam: null,
    tirao: 16,
    fib: null,
    total: 16,
    betti: [1, 4, 6, 4, 1],
    ess: [0, 0, 0, 0, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_4k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'P2+2K1',
    name: 'P₂ + 2K₁',
    n: 4,
    edges: [[0, 1]],
    m: 1,
    dim: 5,
    symplectic: false,
    diam: null,
    tirao: 16,
    fib: null,
    total: 24,
    betti: [1, 4, 7, 7, 4, 1],
    ess: [0, 0, 0, 0, 2, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p2_2k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: '2P2',
    name: '2P₂',
    n: 4,
    edges: [[0, 1], [2, 3]],
    m: 2,
    dim: 6,
    symplectic: true,
    diam: null,
    tirao: 16,
    fib: null,
    total: 36,
    betti: [1, 4, 8, 10, 8, 4, 1],
    ess: [0, 0, 0, 0, 4, 4, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_2p2',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'P3+K1',
    name: 'P₃ + K₁',
    n: 4,
    edges: [[0, 1], [1, 2]],
    m: 2,
    dim: 6,
    symplectic: true,
    diam: null,
    tirao: 32,
    fib: null,
    total: 40,
    betti: [1, 4, 9, 12, 9, 4, 1],
    ess: [0, 0, 0, 1, 4, 3, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p3_k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'P4',
    name: 'P₄',
    n: 4,
    edges: [[0, 1], [1, 2], [2, 3]],
    m: 3,
    dim: 7,
    symplectic: false,
    diam: 3,
    tirao: 32,
    fib: 64,
    total: 64,
    betti: [1, 4, 11, 16, 16, 11, 4, 1],
    ess: [0, 0, 0, 1, 8, 9, 4, 1],
    tags: ['path', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p4',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'S3',
    name: 'S₃ = K₁,₃',
    subtitle: 'Claw',
    n: 4,
    edges: [[0, 1], [0, 2], [0, 3]],
    m: 3,
    dim: 7,
    symplectic: false,
    diam: 2,
    tirao: 32,
    fib: 20,
    total: 70,
    betti: [1, 4, 12, 18, 18, 12, 4, 1],
    ess: [0, 0, 0, 2, 9, 9, 4, 1],
    tags: ['star', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_s3',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'K3+K1',
    name: 'K₃ + K₁',
    n: 4,
    edges: [[0, 1], [1, 2], [0, 2]],
    m: 3,
    dim: 7,
    symplectic: false,
    diam: null,
    tirao: 64,
    fib: null,
    total: 72,
    betti: [1, 4, 11, 20, 20, 11, 4, 1],
    ess: [0, 0, 0, 2, 9, 8, 3, 1],
    tags: ['disconnected', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_k3_k1',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'Paw',
    name: 'Paw',
    n: 4,
    edges: [[0, 1], [1, 2], [0, 2], [2, 3]],
    m: 4,
    dim: 8,
    symplectic: true,
    diam: 2,
    tirao: 64,
    fib: 20,
    total: 120,
    betti: [1, 4, 14, 26, 30, 26, 14, 4, 1],
    ess: [0, 0, 0, 3, 15, 21, 13, 4, 1],
    tags: ['other', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_paw',
    leanFile: 'Compute/AtlasCerts/SmallCerts.lean',
  },
  {
    id: 'C4',
    name: 'C₄ = K₂,₂',
    subtitle: '4-cycle',
    n: 4,
    edges: [[0, 1], [1, 2], [2, 3], [0, 3]],
    m: 4,
    dim: 8,
    symplectic: true,
    diam: 2,
    tirao: 64,
    fib: 20,
    total: 116,
    betti: [1, 4, 14, 25, 28, 25, 14, 4, 1],
    ess: [0, 0, 0, 5, 16, 21, 14, 4, 1],
    tags: ['cycle', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_c4',
    leanFile: 'Compute/AtlasCerts/SmallCerts.lean',
  },
  {
    id: 'Diamond',
    name: 'Diamond',
    subtitle: 'K₄ − e',
    n: 4,
    edges: [[0, 1], [1, 2], [0, 2], [1, 3], [2, 3]],
    m: 5,
    dim: 9,
    symplectic: false,
    diam: 2,
    tirao: 128,
    fib: 20,
    total: 220,
    betti: [1, 4, 17, 39, 49, 49, 39, 17, 4, 1],
    ess: [0, 0, 0, 8, 27, 41, 37, 17, 4, 1],
    tags: ['other', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_diamond',
    leanFile: 'Compute/AtlasCerts/SmallCerts.lean',
  },
  {
    id: 'K4',
    name: 'K₄',
    subtitle: 'Free 2-step (4 gen)',
    n: 4,
    edges: [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
    m: 6,
    dim: 10,
    symplectic: false,
    diam: 1,
    tirao: 256,
    fib: 6,
    total: 420,
    betti: [1, 4, 20, 56, 84, 90, 84, 56, 20, 4, 1],
    ess: [0, 0, 0, 14, 52, 78, 80, 56, 20, 4, 1],
    tags: ['complete', 'le4'],
    leanVerified: true,
    leanDecl: 'bettiNumber_k4',
    leanFile: 'Compute/AtlasCerts/K4Cert.lean',
  },
  {
    id: 'P5',
    name: 'P₅',
    n: 5,
    edges: [[0, 1], [1, 2], [2, 3], [3, 4]],
    m: 4,
    dim: 9,
    symplectic: false,
    diam: 4,
    tirao: 128,
    fib: 208,
    total: 208,
    betti: [1, 5, 17, 33, 48, 48, 33, 17, 5, 1],
    ess: [0, 0, 0, 0, 5, 17, 22, 15, 5, 1],
    tags: ['path', 'ge5'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p5',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'S4',
    name: 'S₄ = K₁,₄',
    n: 5,
    edges: [[0, 1], [0, 2], [0, 3], [0, 4]],
    m: 4,
    dim: 9,
    symplectic: false,
    diam: 2,
    tirao: 128,
    fib: 20,
    total: 252,
    betti: [1, 5, 20, 40, 60, 60, 40, 20, 5, 1],
    ess: [0, 0, 0, 0, 5, 18, 24, 16, 5, 1],
    tags: ['star', 'ge5'],
    leanVerified: true,
    leanDecl: 'bettiNumber_s4',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
  {
    id: 'C5',
    name: 'C₅',
    subtitle: '5-cycle',
    n: 5,
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]],
    m: 5,
    dim: 10,
    symplectic: true,
    diam: 2,
    tirao: 256,
    fib: 20,
    total: 364,
    betti: [1, 5, 20, 41, 70, 90, 70, 41, 20, 5, 1],
    ess: [0, 0, 0, 1, 10, 40, 50, 36, 20, 5, 1],
    tags: ['cycle', 'ge5'],
    leanVerified: true,
    leanDecl: 'bettiNumber_c5',
    leanFile: 'Compute/AtlasCerts/C5HouseFull.lean',
  },
  {
    id: 'House',
    name: 'House',
    n: 5,
    edges: [[0, 1], [1, 2], [2, 3], [3, 0], [2, 4], [3, 4]],
    m: 6,
    dim: 11,
    symplectic: false,
    diam: 2,
    tirao: 512,
    fib: 20,
    total: 700,
    betti: [1, 5, 24, 59, 105, 156, 156, 105, 59, 24, 5, 1],
    ess: [0, 0, 0, 1, 14, 66, 107, 91, 56, 24, 5, 1],
    tags: ['other', 'ge5'],
    leanVerified: true,
    leanDecl: 'bettiNumber_house',
    leanFile: 'Compute/AtlasCerts/C5HouseFull.lean',
  },
  {
    id: 'P6',
    name: 'P₆',
    n: 6,
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]],
    m: 5,
    dim: 11,
    symplectic: false,
    diam: 5,
    tirao: 256,
    fib: 672,
    total: 672,
    betti: [1, 6, 24, 58, 107, 140, 140, 107, 58, 24, 6, 1],
    ess: [0, 0, 0, 0, 1, 8, 37, 56, 44, 22, 6, 1],
    tags: ['path', 'ge5'],
    leanVerified: true,
    leanDecl: 'bettiNumber_p6',
    leanFile: 'Compute/AtlasCerts/Families.lean',
  },
];

export const EXPLORER_PRESETS: GraphPreset[] = [
  { id: 'P2', name: 'P₂', label: 'P₂ (Heisenberg)', n: 2, edges: [[0, 1]], category: 'path' },
  { id: 'P3', name: 'P₃', label: 'P₃ (S₂)', n: 3, edges: [[0, 1], [1, 2]], category: 'path' },
  { id: 'K3', name: 'K₃', label: 'K₃ (C₃)', n: 3, edges: [[0, 1], [1, 2], [0, 2]], category: 'complete' },
  { id: 'P4', name: 'P₄', label: 'P₄', n: 4, edges: [[0, 1], [1, 2], [2, 3]], category: 'path' },
  { id: 'S3', name: 'S₃', label: 'S₃ (K₁,₃)', n: 4, edges: [[0, 1], [0, 2], [0, 3]], category: 'star' },
  { id: 'C4', name: 'C₄', label: 'C₄ (K₂,₂)', n: 4, edges: [[0, 1], [1, 2], [2, 3], [0, 3]], category: 'cycle' },
  { id: '2P2', name: '2P₂', label: '2P₂', n: 4, edges: [[0, 1], [2, 3]], category: 'disconnected' },
  { id: 'Paw', name: 'Paw', label: 'Paw', n: 4, edges: [[0, 1], [1, 2], [0, 2], [2, 3]], category: 'other' },
  { id: 'Diamond', name: 'Diamond', label: 'Diamond', n: 4, edges: [[0, 1], [1, 2], [0, 2], [1, 3], [2, 3]], category: 'other' },
  { id: 'K4', name: 'K₄', label: 'K₄', n: 4, edges: [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]], category: 'complete' },
  { id: 'P5', name: 'P₅', label: 'P₅', n: 5, edges: [[0, 1], [1, 2], [2, 3], [3, 4]], category: 'path' },
  { id: 'S4', name: 'S₄', label: 'S₄ (K₁,₄)', n: 5, edges: [[0, 1], [0, 2], [0, 3], [0, 4]], category: 'star' },
  { id: 'C5', name: 'C₅', label: 'C₅', n: 5, edges: [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]], category: 'cycle' },
  { id: 'House', name: 'House', label: 'House', n: 5, edges: [[0, 1], [1, 2], [2, 3], [3, 0], [2, 4], [3, 4]], category: 'other' },
  { id: 'Bull', name: 'Bull', label: 'Bull', n: 5, edges: [[0, 1], [1, 2], [0, 2], [0, 3], [1, 4]], category: 'other' },
  { id: 'P6', name: 'P₆', label: 'P₆', n: 6, edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]], category: 'path' },
];
