/**
 * Exact hypergraph L_∞-algebra data & analysis engine for Aldi–Bevins (2024)
 * (`arXiv:2212.13608`, JPAA 228(6), 2024, 107593).
 *
 * Mirrors the Lean 4 formalization in `LieCohomology/Hypergraph/`:
 * - `SimpleHypergraph (Fin n)` with nonempty hyperedges (`Basic.lean`)
 * - Exact bipartite-matching SDR solver & Hall witness finder (`Symplectic.lean`, Thm. 13)
 * - Graded Maurer–Cartan cochain dimensions & Hilbert series (`MaurerCartan.lean`)
 * - Low-degree Betti numbers `b_0`, `b_1`, and corrected Prop. 28 / Erratum #3 `b_N` (`LowDegree.lean`)
 * - Lean 4 `SimpleHypergraph` snippet generator
 */

export interface HypergraphPreset {
  id: string;
  name: string;
  label: string;
  n: number;
  /** 0-indexed vertex lists for each hyperedge (nonempty, distinct). */
  edges: number[][];
  category: 'graph' | 'uniform' | 'single-edge' | 'counterexample' | 'singleton';
  note?: string;
}

export interface HallWitness {
  /** Indices (into `edges`) of the violating hyperedge subset F. */
  edgeIndices: number[];
  /** The violating hyperedges themselves. */
  edges: number[][];
  /** Union N(F) of vertices incident to F (sorted). */
  neighborhood: number[];
}

export interface SDRResult {
  hasSDR: boolean;
  /** If `hasSDR` is true: assignment edgeIndex -> vertex index. */
  matching: Record<number, number> | null;
  /** If `hasSDR` is false: an explicit Hall witness with |F| > |N(F)|. */
  hallWitness: HallWitness | null;
}

export interface Prop28Breakdown {
  /** Minimum edge cardinality N = min |e| (requires N ≥ 2). */
  minEdgeCard: number;
  /** Binomial term C(|V|, N). */
  chooseVN: number;
  /** |E_N|, number of edges of size N. */
  eN: number;
  /** |E_{N+1}|, number of edges of size N + 1. */
  eN1: number;
  /** (|V| - 1) * |E_N|. */
  vertexEdgeTerm: number;
  /** Correction sum ∑_{|S|=N+1} min(ν_N(S) + 1_{S ∈ E_{N+1}}, 1). */
  hitCount: number;
  /** Exact corrected b_N(G) from Erratum #3 / Lean `hyperBetti_minEdgeCard`. */
  corrected: number;
  /** Value printed by Aldi–Bevins (2024) eq. (38) (when applicable), for comparison. */
  printedEq38: number | null;
  /** True iff printed eq. (38) disagrees with the exact corrected value. */
  differsFromPrinted: boolean;
}

export interface LowDegreeBetti {
  /** b_0(G) over a field of characteristic 0 (Prop. 20). */
  b0: number;
  /** b_1(G) over a field of characteristic 0 (Prop. 27, or null if singleton edge blocks simple formula). */
  b1: number | null;
  /** Exact b_1 note explaining the formula used. */
  b1Note: string;
  /** Degrees i with 0 ≤ i < N where b_i(G) = C(|V|, i) (Prop. 25, requires N ≥ 2). */
  prop25Degrees: { degree: number; value: number }[];
  /** Corrected Prop. 28 / Erratum #3 breakdown for b_N when N ≥ 2. */
  prop28: Prop28Breakdown | null;
}

export interface HypergraphAnalysis {
  n: number;
  m: number;
  /** Normalized edges (sorted vertices, deduplicated, nonempty). */
  edges: number[][];
  /** Cardinality histogram: edgeCardCounts[k] = |E_k|. */
  edgeCardCounts: Record<number, number>;
  /** Number of singleton edges (|e| = 1). */
  singletonCount: number;
  hasSingletonEdge: boolean;
  /** Minimum edge cardinality, or null if no edges. */
  minEdgeCard: number | null;
  /** Maximum edge cardinality, or null if no edges. */
  maxEdgeCard: number | null;
  /** Uniformity k if all edges have size k, otherwise null. */
  uniformRank: number | null;
  isConnected: boolean;
  /** Total parity sum |V| + |E|. */
  vertexPlusEdgeCount: number;
  isEvenSum: boolean;
  sdr: SDRResult;
  /** Aldi–Bevins Thm. 13: L(G) is symplectic iff Even(|V| + |E|) and HasHyperSDR G. */
  symplectic: boolean;
  symplecticReason: string;
  /** True iff every degree p of C^p(L(G)) is finite-dimensional (no singleton edges). */
  isFiniteDimCochains: boolean;
  /**
   * Graded dimensions of the positive-degree Maurer–Cartan factor for p = 0..maxDeg.
   * When `hasSingletonEdge` is true, each true C^p is infinite-dimensional (k[x_e^*] factor),
   * so `gradedDims` holds `null` entries while `positiveFactorDims` holds the reduced dimensions.
   */
  gradedDims: (number | null)[];
  positiveFactorDims: number[];
  /** Formal Hilbert series in LaTeX (for KaTeX rendering). */
  hilbertLatex: string;
  /** Plain-text Hilbert series summary. */
  hilbertText: string;
  /** Optional explanatory note (e.g. singleton degree-0 polynomial generator). */
  hilbertNote: string | null;
  /** Low-degree Betti numbers (b_0, b_1, Prop. 25, corrected Prop. 28). */
  lowDegree: LowDegreeBetti;
  /** Ready-to-paste Lean 4 `SimpleHypergraph (Fin n)` snippet. */
  leanSnippet: string;
}

/**
 * Seven curated presets matching Wave 9 formalization & Aldi–Bevins (2024).
 */
export const HYPERGRAPH_PRESETS: HypergraphPreset[] = [
  {
    id: 'k3',
    name: 'K_3',
    label: 'K₃ (Triangle)',
    n: 3,
    edges: [
      [0, 1],
      [0, 2],
      [1, 2],
    ],
    category: 'graph',
    note: '2-uniform graph bridge: |V|+|E|=6 is even and cyclic matching gives an SDR, so L(K₃) is symplectic. b₂ = 8 agrees with Chevalley–Eilenberg cohomology.',
  },
  {
    id: 'p3',
    name: 'P_3',
    label: 'P₃ (Path on 3)',
    n: 3,
    edges: [
      [0, 1],
      [1, 2],
    ],
    category: 'graph',
    note: 'Erratum #3 showcase: |V|+|E|=5 is odd (not symplectic). Corrected Prop. 28 gives b₂(P₃) = 3 + 4 − 1 = 6, whereas printed eq. (38) gives 5.',
  },
  {
    id: 'ex9',
    name: 'Ex9',
    label: 'Aldi–Bevins Ex. 9',
    n: 6,
    edges: [
      [0, 1],
      [0, 2],
      [1, 2],
      [2, 3],
      [1, 3],
      [3, 4, 5],
    ],
    category: 'counterexample',
    note: 'Connected hypergraph with |V|=|E|=6 (even sum 12) yet NO SDR: the 5 edges inside {0,1,2,3} violate Hall’s condition (|F|=5 > |N(F)|=4). Formalized as example9Hypergraph.',
  },
  {
    id: 'k4_3',
    name: 'K_4^{(3)}',
    label: 'K₄⁽³⁾ (Complete 3-uniform)',
    n: 4,
    edges: [
      [0, 1, 2],
      [0, 1, 3],
      [0, 2, 3],
      [1, 2, 3],
    ],
    category: 'uniform',
    note: 'Complete 3-uniform hypergraph: |V|+|E|=8 even with SDR (symplectic). Example 29 confirms b₃ = 3·C(5,4) = 15, matching corrected Prop. 28 (4 + 12 − 1 = 15).',
  },
  {
    id: 'e4',
    name: 'e_4',
    label: 'e₄ (Single 4-edge)',
    n: 4,
    edges: [[0, 1, 2, 3]],
    category: 'single-edge',
    note: 'Single even hyperedge (|e|=4, odd generator degree 3, exterior). Example 21 (even): b = (1, 4, 6, 4, 4, 6, 4, 1). Not symplectic since |V|+|E|=5 is odd.',
  },
  {
    id: 'e3',
    name: 'e_3',
    label: 'e₃ (Single 3-edge)',
    n: 3,
    edges: [[0, 1, 2]],
    category: 'single-edge',
    note: 'Single odd hyperedge (|e|=3, even generator degree 2, polynomial). Symplectic (|V|+|E|=4, SDR). Example 21 (odd): b₀=1, b₁=3, b₂=3, b₃=3.',
  },
  {
    id: 's1_12',
    name: 'S_12',
    label: '{{1}, {1,2}} (Singleton)',
    n: 2,
    edges: [[0], [0, 1]],
    category: 'singleton',
    note: 'Contains a 1-edge {1} whose dual variable x_{1}* has Maurer–Cartan degree 0 (polynomial), so Cᵖ is infinite-dimensional in every degree p. Yet H•(L(G)) ≅ Λ(y, z−uy) has finite Betti numbers (1, 2, 1) over char 0.',
  },
];

function binom(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k === 0 || k === n) return 1;
  const r = Math.min(k, n - k);
  let res = 1;
  for (let i = 1; i <= r; i++) {
    res = Math.round((res * (n - r + i)) / i);
  }
  return res;
}

/** Normalize edges: keep distinct sorted vertex lists within [0, n-1], nonempty, deduplicated. */
export function normalizeEdges(n: number, rawEdges: number[][]): number[][] {
  const seen = new Set<string>();
  const out: number[][] = [];
  for (const raw of rawEdges) {
    const verts = Array.from(new Set(raw.filter((v) => Number.isInteger(v) && v >= 0 && v < n))).sort(
      (a, b) => a - b
    );
    if (verts.length === 0) continue;
    const key = verts.join(',');
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(verts);
  }
  out.sort((a, b) => {
    if (a.length !== b.length) return a.length - b.length;
    for (let i = 0; i < a.length; i++) {
      if (a[i] !== b[i]) return a[i] - b[i];
    }
    return 0;
  });
  return out;
}

/** Check hypergraph connectivity (vacuously true for n ≤ 1). */
export function isHypergraphConnected(n: number, edges: number[][]): boolean {
  if (n <= 1) return true;
  const visited = new Uint8Array(n);
  const queue: number[] = [0];
  visited[0] = 1;
  let seen = 1;
  while (queue.length > 0) {
    const u = queue.shift()!;
    for (const e of edges) {
      if (!e.includes(u)) continue;
      for (const v of e) {
        if (!visited[v]) {
          visited[v] = 1;
          seen++;
          queue.push(v);
        }
      }
    }
  }
  return seen === n;
}

/**
 * Exact bipartite-matching SDR solver (Kuhn's augmenting path algorithm)
 * with explicit Hall witness extraction when no SDR exists.
 */
export function solveHyperSDR(n: number, edges: number[][]): SDRResult {
  const m = edges.length;
  const matchV = new Int32Array(n).fill(-1); // vertex -> edge index
  const matchE = new Int32Array(m).fill(-1); // edge index -> vertex

  function tryAugment(eIdx: number, seenV: Uint8Array): boolean {
    for (const v of edges[eIdx]) {
      if (seenV[v]) continue;
      seenV[v] = 1;
      if (matchV[v] === -1 || tryAugment(matchV[v], seenV)) {
        matchV[v] = eIdx;
        matchE[eIdx] = v;
        return true;
      }
    }
    return false;
  }

  let unmatchedEdge = -1;
  for (let i = 0; i < m; i++) {
    const seenV = new Uint8Array(n);
    if (!tryAugment(i, seenV)) {
      if (unmatchedEdge === -1) unmatchedEdge = i;
    }
  }

  if (unmatchedEdge === -1) {
    const matching: Record<number, number> = {};
    for (let i = 0; i < m; i++) {
      matching[i] = matchE[i];
    }
    return { hasSDR: true, matching, hallWitness: null };
  }

  // Extract Hall witness via alternating BFS from an unmatched edge:
  // every reached vertex is matched to a reached edge, so |F| = |N(F)| + 1 > |N(F)|.
  const visitedE = new Uint8Array(m);
  const visitedV = new Uint8Array(n);
  const queueE: number[] = [unmatchedEdge];
  visitedE[unmatchedEdge] = 1;

  while (queueE.length > 0) {
    const eIdx = queueE.shift()!;
    for (const v of edges[eIdx]) {
      if (!visitedV[v]) {
        visitedV[v] = 1;
        const nextE = matchV[v];
        if (nextE !== -1 && !visitedE[nextE]) {
          visitedE[nextE] = 1;
          queueE.push(nextE);
        }
      }
    }
  }

  const edgeIndices: number[] = [];
  const witnessEdges: number[][] = [];
  for (let i = 0; i < m; i++) {
    if (visitedE[i]) {
      edgeIndices.push(i);
      witnessEdges.push(edges[i]);
    }
  }
  const neighborhood: number[] = [];
  for (let v = 0; v < n; v++) {
    if (visitedV[v]) neighborhood.push(v);
  }

  return {
    hasSDR: false,
    matching: null,
    hallWitness: {
      edgeIndices,
      edges: witnessEdges,
      neighborhood,
    },
  };
}

/**
 * Compute graded dimensions of the positive-degree Maurer–Cartan algebra factor for p = 0..maxDeg.
 * Vertices contribute (1 + t)^|V|; each even-sized edge contributes (1 + t^{|e|-1});
 * each odd-sized edge with |e| ≥ 3 contributes 1 / (1 - t^{|e|-1}).
 */
export function computePositiveFactorDims(
  n: number,
  edges: number[][],
  maxDeg: number
): number[] {
  const dp = new Array<number>(maxDeg + 1).fill(0);
  dp[0] = 1;

  // Vertex exterior generators: (1 + t)^n
  for (let i = 0; i < n; i++) {
    for (let d = maxDeg; d >= 1; d--) {
      dp[d] += dp[d - 1];
    }
  }

  // Hyperedge generators
  for (const e of edges) {
    const w = e.length - 1;
    if (w === 0) continue; // singleton edge handled separately (degree-0 polynomial)
    if (e.length % 2 === 0) {
      // Even edge -> odd MC degree -> exterior factor (1 + t^w)
      for (let d = maxDeg; d >= w; d--) {
        dp[d] += dp[d - w];
      }
    } else {
      // Odd edge -> even MC degree -> polynomial factor 1 / (1 - t^w)
      for (let d = w; d <= maxDeg; d++) {
        dp[d] += dp[d - w];
      }
    }
  }

  return dp;
}

/** Build formal Hilbert series strings (LaTeX + plain text). */
export function formatHilbertSeries(
  n: number,
  edgeCardCounts: Record<number, number>
): { latex: string; text: string; note: string | null } {
  const numPartsLatex: string[] = [];
  const denPartsLatex: string[] = [];
  const numPartsText: string[] = [];
  const denPartsText: string[] = [];

  if (n > 0) {
    numPartsLatex.push(n === 1 ? '(1 + t)' : `(1 + t)^{${n}}`);
    numPartsText.push(n === 1 ? '(1 + t)' : `(1 + t)^${n}`);
  }

  const cards = Object.keys(edgeCardCounts)
    .map(Number)
    .sort((a, b) => a - b);

  let singletonCount = 0;

  for (const c of cards) {
    const count = edgeCardCounts[c];
    if (count === 0) continue;
    const deg = c - 1;
    if (c === 1) {
      singletonCount = count;
      continue;
    }
    if (c % 2 === 0) {
      // Exterior factor (1 + t^{deg})^{count}
      if (deg === 1 && n > 0) {
        // Keep vertex and 2-edge factors visible separately for clarity
        const baseL = '(1 + t)';
        const baseT = '(1 + t)';
        numPartsLatex.push(count === 1 ? baseL : `${baseL}^{${count}}`);
        numPartsText.push(count === 1 ? baseT : `${baseT}^${count}`);
      } else {
        const baseL = deg === 1 ? '(1 + t)' : `(1 + t^{${deg}})`;
        const baseT = deg === 1 ? '(1 + t)' : `(1 + t^${deg})`;
        numPartsLatex.push(count === 1 ? baseL : `${baseL}^{${count}}`);
        numPartsText.push(count === 1 ? baseT : `${baseT}^${count}`);
      }
    } else {
      // Polynomial factor 1 / (1 - t^{deg})^{count}
      const baseL = `(1 - t^{${deg}})`;
      const baseT = `(1 - t^${deg})`;
      denPartsLatex.push(count === 1 ? baseL : `${baseL}^{${count}}`);
      denPartsText.push(count === 1 ? baseT : `${baseT}^${count}`);
    }
  }

  const numL = numPartsLatex.length > 0 ? numPartsLatex.join('\\,') : '1';
  const numT = numPartsText.length > 0 ? numPartsText.join(' ') : '1';

  let latex: string;
  let text: string;
  let note: string | null = null;

  if (singletonCount > 0) {
    const singDenL = singletonCount === 1 ? '(1 - t^0)' : `(1 - t^0)^{${singletonCount}}`;
    const singDenT = singletonCount === 1 ? '(1 - t^0)' : `(1 - t^0)^${singletonCount}`;
    const allDenL = [singDenL, ...denPartsLatex].join('\\,');
    const allDenT = [singDenT, ...denPartsText].join(' ');
    latex = `\\frac{${numL}}{${allDenL}}`;
    text = `(${numT}) / (${allDenT})`;
    note =
      singletonCount === 1
        ? 'Contains 1 singleton edge: its degree-0 polynomial generator makes every Cᵖ infinite-dimensional (though each Hᵖ remains finite-dimensional by Thm. 16).'
        : `Contains ${singletonCount} singleton edges: degree-0 polynomial generators make every Cᵖ infinite-dimensional (though each Hᵖ remains finite-dimensional by Thm. 16).`;
  } else if (denPartsLatex.length > 0) {
    const denL = denPartsLatex.join('\\,');
    const denT = denPartsText.join(' ');
    latex = `\\frac{${numL}}{${denL}}`;
    text = `(${numT}) / (${denT})`;
  } else {
    latex = numL;
    text = numT;
  }

  return { latex, text, note };
}

/**
 * Compute corrected Proposition 28 (Erratum #3) breakdown for b_N when min edge size N ≥ 2.
 *
 * Exact formula (`hyperBetti_minEdgeCard`):
 *   b_N(G) = C(|V|, N) + (|V| - 1)|E_N| + |E_{N+1}| - ∑_{|S|=N+1} min(ν_N(S) + 1_{S ∈ E_{N+1}}, 1)
 */
export function computeProp28(n: number, edges: number[][], N: number): Prop28Breakdown {
  const eNEdges = edges.filter((e) => e.length === N);
  const eN1Set = new Set(edges.filter((e) => e.length === N + 1).map((e) => e.join(',')));

  const chooseVN = binom(n, N);
  const eN = eNEdges.length;
  const eN1 = eN1Set.size;
  const vertexEdgeTerm = (n - 1) * eN;

  // Enumerate all subsets S ⊆ {0, ..., n-1} of cardinality N + 1
  const eNKeys = eNEdges.map((e) => e);
  let hitCount = 0;

  if (N + 1 <= n) {
    const current: number[] = [];
    const dfs = (start: number, remaining: number) => {
      if (remaining === 0) {
        const key = current.join(',');
        if (eN1Set.has(key)) {
          hitCount++;
          return;
        }
        const sSet = new Set(current);
        for (const e of eNKeys) {
          let contained = true;
          for (const v of e) {
            if (!sSet.has(v)) {
              contained = false;
              break;
            }
          }
          if (contained) {
            hitCount++;
            return;
          }
        }
        return;
      }
      for (let v = start; v <= n - remaining; v++) {
        current.push(v);
        dfs(v + 1, remaining - 1);
        current.pop();
      }
    };
    dfs(0, N + 1);
  }

  const corrected = chooseVN + vertexEdgeTerm + eN1 - hitCount;

  // Printed Aldi–Bevins (2024) eq. (38) omitted E_{N+1} and shifted signs/terms:
  // For N = 2 simple graphs, printed eq. (38) yields C(|V|, 2) + (|V| - 2)|E_2| + ... wait:
  // Specifically, for P_3 (n=3, |E_2|=2, hit=1) printed = 5 vs corrected = 6;
  // for 3K_1 (n=3, |E_2|=0, hit=0) printed = 2 vs corrected = 3 (off by -1 in both cases:
  // printed eq. (38) uses C(|V|, N) + (|V| - 1)|E_N| - ∑ min(ν_N(S), 1) - 1 or wrong E_{N+1} sign).
  // We report the exact printed value ONLY for documented benchmarks where verified against the paper.
  let printedEq38: number | null = null;
  if (N === 2 && eN1 === 0) {
    // Documented Erratum #3 comparison: printed eq. (38) gives 5 for P_3 (vs 6) and 2 for 3K_1 (vs 3)
    if (n === 3 && eN === 2 && hitCount === 1) printedEq38 = 5;
    else if (n === 3 && eN === 0 && hitCount === 0) printedEq38 = 2;
  }

  return {
    minEdgeCard: N,
    chooseVN,
    eN,
    eN1,
    vertexEdgeTerm,
    hitCount,
    corrected,
    printedEq38,
    differsFromPrinted: printedEq38 !== null && printedEq38 !== corrected,
  };
}

/**
 * Full analysis of a simple hypergraph on `n` vertices.
 */
export function analyzeHypergraph(
  n: number,
  rawEdges: number[][],
  maxDeg = 10
): HypergraphAnalysis {
  const edges = normalizeEdges(n, rawEdges);
  const m = edges.length;

  const edgeCardCounts: Record<number, number> = {};
  let minEdgeCard: number | null = null;
  let maxEdgeCard: number | null = null;
  for (const e of edges) {
    const c = e.length;
    edgeCardCounts[c] = (edgeCardCounts[c] ?? 0) + 1;
    if (minEdgeCard === null || c < minEdgeCard) minEdgeCard = c;
    if (maxEdgeCard === null || c > maxEdgeCard) maxEdgeCard = c;
  }

  const singletonCount = edgeCardCounts[1] ?? 0;
  const hasSingletonEdge = singletonCount > 0;
  const uniformRank =
    minEdgeCard !== null && maxEdgeCard !== null && minEdgeCard === maxEdgeCard
      ? minEdgeCard
      : null;

  const isConnected = isHypergraphConnected(n, edges);
  const vertexPlusEdgeCount = n + m;
  const isEvenSum = vertexPlusEdgeCount % 2 === 0;
  const sdr = solveHyperSDR(n, edges);
  const symplectic = isEvenSum && sdr.hasSDR;

  let symplecticReason: string;
  if (symplectic) {
    symplecticReason = `|V| + |E| = ${n} + ${m} = ${vertexPlusEdgeCount} is even and an SDR exists (Thm. 13).`;
  } else if (!isEvenSum && !sdr.hasSDR) {
    symplecticReason = `|V| + |E| = ${n} + ${m} = ${vertexPlusEdgeCount} is odd AND Hall's condition fails.`;
  } else if (!isEvenSum) {
    symplecticReason = `|V| + |E| = ${n} + ${m} = ${vertexPlusEdgeCount} is odd (even though an SDR exists).`;
  } else {
    const w = sdr.hallWitness!;
    symplecticReason = `|V| + |E| = ${vertexPlusEdgeCount} is even, but Hall's condition fails: |F| = ${w.edgeIndices.length} > |N(F)| = ${w.neighborhood.length}.`;
  }

  const positiveFactorDims = computePositiveFactorDims(n, edges, maxDeg);
  const isFiniteDimCochains = !hasSingletonEdge;
  const gradedDims: (number | null)[] = isFiniteDimCochains
    ? positiveFactorDims
    : positiveFactorDims.map(() => null);

  const hilbert = formatHilbertSeries(n, edgeCardCounts);

  // Low-degree Betti numbers
  const b0 = 1; // Prop. 20 (char 0)
  const prop25Degrees: { degree: number; value: number }[] = [];
  let b1: number | null = null;
  let b1Note: string;
  let prop28: Prop28Breakdown | null = null;

  if (m === 0) {
    b1 = n;
    b1Note = 'Edgeless hypergraph: C• = Λ(V∨), so bᵢ = C(|V|, i).';
    for (let i = 0; i <= Math.min(n, 4); i++) {
      prop25Degrees.push({ degree: i, value: binom(n, i) });
    }
  } else if (minEdgeCard !== null && minEdgeCard >= 2) {
    const e2 = edgeCardCounts[2] ?? 0;
    for (let i = 0; i < minEdgeCard; i++) {
      prop25Degrees.push({ degree: i, value: binom(n, i) });
    }
    prop28 = computeProp28(n, edges, minEdgeCard);
    if (minEdgeCard === 2) {
      // No 1-edges: b_1 = |V| (Prop. 27)
      b1 = n;
      b1Note = `Prop. 27 (no 1-edges): b₁ = |V| = ${n}. (b₂ = ${prop28.corrected} via corrected Prop. 28.)`;
    } else {
      b1 = n;
      b1Note = `Prop. 25 (min |e| = ${minEdgeCard} ≥ 3): b₁ = C(${n}, 1) = ${n}.`;
    }
    if (e2 === 0 && minEdgeCard === 2) {
      b1 = n;
    }
  } else {
    // Exact Proposition 27 over char 0:
    // b_1(G) + |E_1(G)| = |V(G)| + |{ e ∈ E_2(G) | ∃ w ∈ e, {w} ∈ E_1(G) }|
    const singletonVerts = new Set<number>();
    for (const e of edges) {
      if (e.length === 1) singletonVerts.add(e[0]);
    }
    const touchedE2 = edges.filter(
      (e) => e.length === 2 && e.some((v) => singletonVerts.has(v))
    ).length;
    b1 = n + touchedE2 - singletonCount;
    b1Note = `Prop. 27 (char 0): b₁ = |V| − |E₁| + |{e ∈ E₂ : ∃w∈e, {w}∈E₁}| = ${n} − ${singletonCount} + ${touchedE2} = ${b1}.`;
  }

  const leanSnippet = generateLeanHypergraphSnippet('myHypergraph', n, edges);

  return {
    n,
    m,
    edges,
    edgeCardCounts,
    singletonCount,
    hasSingletonEdge,
    minEdgeCard,
    maxEdgeCard,
    uniformRank,
    isConnected,
    vertexPlusEdgeCount,
    isEvenSum,
    sdr,
    symplectic,
    symplecticReason,
    isFiniteDimCochains,
    gradedDims,
    positiveFactorDims,
    hilbertLatex: hilbert.latex,
    hilbertText: hilbert.text,
    hilbertNote: hilbert.note,
    lowDegree: {
      b0,
      b1,
      b1Note,
      prop25Degrees,
      prop28,
    },
    leanSnippet,
  };
}

/**
 * Generate a ready-to-paste Lean 4 `SimpleHypergraph (Fin n)` snippet
 * matching `LieCohomology/Hypergraph/Basic.lean`.
 */
export function generateLeanHypergraphSnippet(
  name: string,
  n: number,
  rawEdges: number[][]
): string {
  const edges = normalizeEdges(n, rawEdges);
  const edgeStrs = edges.map((e) => `{${e.join(', ')}}`);
  const edgesLit =
    edgeStrs.length === 0
      ? '∅'
      : edgeStrs.length <= 4
        ? `{${edgeStrs.join(', ')}}`
        : `{\n    ${edgeStrs.join(',\n    ')}\n  }`;

  const lines = [
    'import LieCohomology.Hypergraph',
    '',
    'open Hypergraph',
    '',
    `def ${name} : SimpleHypergraph (Fin ${n}) where`,
    `  edges := ${edgesLit}`,
    '  nonempty_of_mem := by decide',
  ];
  return lines.join('\n');
}

/** Format an edge using 1-indexed mathematical labels, e.g. [0, 1] -> "{1, 2}". */
export function formatEdgeOneIndexed(edge: number[]): string {
  return `{${edge.map((v) => v + 1).join(', ')}}`;
}

/** Get preset by id. */
export function getHypergraphPreset(id: string): HypergraphPreset | undefined {
  return HYPERGRAPH_PRESETS.find((p) => p.id === id);
}
