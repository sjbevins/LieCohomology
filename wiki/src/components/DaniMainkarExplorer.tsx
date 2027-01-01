import React, { useEffect, useMemo, useState } from 'react';
import katex from 'katex';
import {
  EXPLORER_PRESETS,
  computeGraphCohomology,
  formatPolyLatex,
  normalizeEdges,
  polygonCoords,
} from '../data/graphs';
import {
  HYPERGRAPH_PRESETS,
  analyzeHypergraph,
  formatEdgeOneIndexed,
  normalizeEdges as normalizeHyperEdges,
} from '../data/hypergraphs';

interface Props {
  baseUrl?: string;
}

type ExplorerMode = 'graph' | 'hypergraph';

const HEDGE_PALETTE = [
  { fill: 'rgba(27, 77, 137, 0.14)', stroke: '#1B4D89', chip: '#1B4D89' },
  { fill: 'rgba(23, 102, 66, 0.14)', stroke: '#176642', chip: '#176642' },
  { fill: 'rgba(149, 87, 16, 0.14)', stroke: '#B06A14', chip: '#B06A14' },
  { fill: 'rgba(128, 60, 140, 0.14)', stroke: '#803C8C', chip: '#803C8C' },
  { fill: 'rgba(164, 51, 51, 0.13)', stroke: '#A43333', chip: '#A43333' },
  { fill: 'rgba(22, 118, 128, 0.14)', stroke: '#167680', chip: '#167680' },
];

function renderMath(tex: string): string {
  try {
    return katex.renderToString(tex, { throwOnError: false, displayMode: false });
  } catch {
    return tex;
  }
}

function leanSnippet(n: number, edges: [number, number][]): string {
  const pairs = edges.map(([u, v]) => `(a = ${u} ∧ b = ${v}) ∨ (a = ${v} ∧ b = ${u})`);
  const body = pairs.length === 0 ? 'False' : pairs.join(' ∨\n      ');
  return [
    `def myGraph : SimpleGraph (Fin ${n}) where`,
    `  Adj a b :=`,
    `    ${body}`,
    `  symm := by intro a b h; omega -- or: decide`,
    `  loopless := ⟨by decide⟩`,
    ``,
    `abbrev myAlg (R : Type*) := DaniMainkar R myGraph`,
  ].join('\n');
}

/** Monotone chain convex hull for smooth rounded SVG hyperedge rendering. */
function convexHull(points: [number, number][]): [number, number][] {
  if (points.length <= 2) return points;
  const pts = [...points].sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]));
  const cross = (o: [number, number], a: [number, number], b: [number, number]) =>
    (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
  const lower: [number, number][] = [];
  for (const p of pts) {
    while (lower.length >= 2 && cross(lower[lower.length - 2], lower[lower.length - 1], p) <= 0) {
      lower.pop();
    }
    lower.push(p);
  }
  const upper: [number, number][] = [];
  for (let i = pts.length - 1; i >= 0; i--) {
    const p = pts[i];
    while (upper.length >= 2 && cross(upper[upper.length - 2], upper[upper.length - 1], p) <= 0) {
      upper.pop();
    }
    upper.push(p);
  }
  lower.pop();
  upper.pop();
  return [...lower, ...upper];
}

function expandHull(hull: [number, number][], pad: number): [number, number][] {
  const cx = hull.reduce((s, p) => s + p[0], 0) / hull.length;
  const cy = hull.reduce((s, p) => s + p[1], 0) / hull.length;
  return hull.map(([x, y]) => {
    const dx = x - cx;
    const dy = y - cy;
    const len = Math.hypot(dx, dy) || 1;
    return [x + (dx / len) * pad, y + (dy / len) * pad];
  });
}

function smoothClosedPath(pts: [number, number][]): string {
  if (pts.length === 0) return '';
  if (pts.length < 3) {
    return pts.map((p, i) => `${i === 0 ? 'M' : 'L'} ${p[0].toFixed(1)} ${p[1].toFixed(1)}`).join(' ') + ' Z';
  }
  const n = pts.length;
  const mid = (a: [number, number], b: [number, number]): [number, number] => [
    (a[0] + b[0]) / 2,
    (a[1] + b[1]) / 2,
  ];
  const start = mid(pts[n - 1], pts[0]);
  let d = `M ${start[0].toFixed(1)} ${start[1].toFixed(1)}`;
  for (let i = 0; i < n; i++) {
    const cur = pts[i];
    const next = pts[(i + 1) % n];
    const m = mid(cur, next);
    d += ` Q ${cur[0].toFixed(1)} ${cur[1].toFixed(1)} ${m[0].toFixed(1)} ${m[1].toFixed(1)}`;
  }
  return `${d} Z`;
}

export default function DaniMainkarExplorer({ baseUrl = '/LieCohomology' }: Props) {
  const [mode, setMode] = useState<ExplorerMode>('graph');

  /* ---------- Graph Mode State ---------- */
  const [n, setN] = useState(3);
  const [edges, setEdges] = useState<[number, number][]>([
    [0, 1],
    [1, 2],
  ]);
  const [selectedV, setSelectedV] = useState<number | null>(null);
  const [activePreset, setActivePreset] = useState<string | null>('P3');
  const [forceCompute, setForceCompute] = useState(false);
  const [copied, setCopied] = useState(false);

  /* ---------- Hypergraph L∞ Mode State ---------- */
  const [hn, setHn] = useState(4);
  const [hEdges, setHEdges] = useState<number[][]>([
    [0, 1, 2],
    [1, 2, 3],
  ]);
  const [hActivePreset, setHActivePreset] = useState<string | null>('ex9');
  const [hDraft, setHDraft] = useState<number[]>([]);
  const [hCopied, setHCopied] = useState(false);

  useEffect(() => {
    const params = new URLSearchParams(window.location.search);
    const modeParam = params.get('mode');
    const presetParam = params.get('preset');

    if (modeParam === 'hypergraph') {
      setMode('hypergraph');
      if (presetParam) {
        const hm = HYPERGRAPH_PRESETS.find((p) => p.id.toLowerCase() === presetParam.toLowerCase());
        if (hm) {
          setHn(hm.n);
          setHEdges(hm.edges.map((e) => [...e]));
          setHActivePreset(hm.id);
          setHDraft([]);
        }
      }
      return;
    }

    if (!presetParam) return;
    const match = EXPLORER_PRESETS.find(
      (p) => p.id.toLowerCase() === presetParam.toLowerCase() || p.name === presetParam,
    );
    if (match) {
      setN(match.n);
      setEdges(match.edges.map(([u, v]) => [u, v]));
      setActivePreset(match.id);
      setSelectedV(null);
      setForceCompute(false);
    } else {
      const hm = HYPERGRAPH_PRESETS.find((p) => p.id.toLowerCase() === presetParam.toLowerCase());
      if (hm) {
        setMode('hypergraph');
        setHn(hm.n);
        setHEdges(hm.edges.map((e) => [...e]));
        setHActivePreset(hm.id);
        setHDraft([]);
      }
    }
  }, []);

  /* ---------- Graph Computations ---------- */
  const normEdges = useMemo(() => normalizeEdges(n, edges), [n, edges]);
  const dim = n + normEdges.length;
  const edgeSet = useMemo(
    () => new Set(normEdges.map(([u, v]) => `${u},${v}`)),
    [normEdges],
  );
  const pts = useMemo(() => polygonCoords(n, 340, 276, 48), [n]);

  const tooBig = dim > 12 && !forceCompute;
  const result = useMemo(() => {
    if (mode !== 'graph' || tooBig) return null;
    return computeGraphCohomology(n, normEdges);
  }, [mode, n, normEdges, tooBig]);

  const weights = useMemo(() => {
    if (!result) return [];
    return Array.from(new Set(Object.keys(result.bigraded).map((k) => Number(k.split(',')[1])))).sort(
      (a, b) => a - b,
    );
  }, [result]);

  const subsetEntries = useMemo(() => {
    if (!result) return [];
    return Object.keys(result.bySubset)
      .map((mk) => Number(mk))
      .sort((a, b) => {
        const ca = a.toString(2).split('1').length - 1;
        const cb = b.toString(2).split('1').length - 1;
        return ca !== cb ? ca - cb : a - b;
      });
  }, [result]);

  const snippet = useMemo(() => leanSnippet(n, normEdges), [n, normEdges]);

  /* ---------- Hypergraph Computations ---------- */
  const hNormEdges = useMemo(() => normalizeHyperEdges(hn, hEdges), [hn, hEdges]);
  const hPts = useMemo(() => polygonCoords(hn, 340, 276, 52), [hn]);
  const hAnalysis = useMemo(() => analyzeHypergraph(hn, hNormEdges, 8), [hn, hNormEdges]);

  function switchMode(next: ExplorerMode) {
    setMode(next);
    const url = new URL(window.location.href);
    if (next === 'hypergraph') {
      url.searchParams.set('mode', 'hypergraph');
      if (hActivePreset) url.searchParams.set('preset', hActivePreset);
      else url.searchParams.delete('preset');
    } else {
      url.searchParams.delete('mode');
      if (activePreset) url.searchParams.set('preset', activePreset);
      else url.searchParams.delete('preset');
    }
    window.history.replaceState({}, '', url.toString());
  }

  /* ---------- Graph Handlers ---------- */
  function toggleEdge(u: number, v: number) {
    if (u === v) return;
    const a = Math.min(u, v);
    const b = Math.max(u, v);
    const key = `${a},${b}`;
    setEdges((prev) => {
      const clean = normalizeEdges(n, prev);
      return clean.some(([x, y]) => `${x},${y}` === key)
        ? clean.filter(([x, y]) => `${x},${y}` !== key)
        : [...clean, [a, b]];
    });
    setActivePreset(null);
    setForceCompute(false);
  }

  function handleVertexTap(v: number) {
    if (selectedV === null) {
      setSelectedV(v);
    } else if (selectedV === v) {
      setSelectedV(null);
    } else {
      const u = selectedV;
      setSelectedV(null);
      toggleEdge(u, v);
    }
  }

  function applyPreset(id: string) {
    const p = EXPLORER_PRESETS.find((x) => x.id === id);
    if (!p) return;
    setN(p.n);
    setEdges(p.edges.map(([u, v]) => [u, v]));
    setActivePreset(p.id);
    setSelectedV(null);
    setForceCompute(false);
    const url = new URL(window.location.href);
    url.searchParams.delete('mode');
    url.searchParams.set('preset', p.id);
    window.history.replaceState({}, '', url.toString());
  }

  /* ---------- Hypergraph Handlers ---------- */
  function applyHyperPreset(id: string) {
    const p = HYPERGRAPH_PRESETS.find((x) => x.id === id);
    if (!p) return;
    setHn(p.n);
    setHEdges(p.edges.map((e) => [...e]));
    setHActivePreset(p.id);
    setHDraft([]);
    const url = new URL(window.location.href);
    url.searchParams.set('mode', 'hypergraph');
    url.searchParams.set('preset', p.id);
    window.history.replaceState({}, '', url.toString());
  }

  function toggleDraftVertex(v: number) {
    setHDraft((prev) => (prev.includes(v) ? prev.filter((x) => x !== v) : [...prev, v].sort((a, b) => a - b)));
  }

  function addDraftHyperedge() {
    if (hDraft.length === 0) return;
    setHEdges((prev) => normalizeHyperEdges(hn, [...prev, hDraft]));
    setHDraft([]);
    setHActivePreset(null);
  }

  function removeHyperedge(idx: number) {
    setHEdges((prev) => prev.filter((_, i) => i !== idx));
    setHActivePreset(null);
  }

  function handleCopy(text: string, isHyper: boolean) {
    navigator.clipboard?.writeText(text).then(() => {
      if (isHyper) {
        setHCopied(true);
        window.setTimeout(() => setHCopied(false), 1800);
      } else {
        setCopied(true);
        window.setTimeout(() => setCopied(false), 1800);
      }
    });
  }

  return (
    <div className="dm-shell not-content">
      <div className="dm-mode-bar">
        <div className="mono-seg" role="tablist" aria-label="Explorer mode">
          <button
            type="button"
            role="tab"
            aria-selected={mode === 'graph'}
            className={`mono-seg-btn${mode === 'graph' ? ' active' : ''}`}
            onClick={() => switchMode('graph')}
          >
            Graph Mode (L(G))
          </button>
          <button
            type="button"
            role="tab"
            aria-selected={mode === 'hypergraph'}
            className={`mono-seg-btn${mode === 'hypergraph' ? ' active' : ''}`}
            onClick={() => switchMode('hypergraph')}
          >
            Hypergraph L∞ Mode
          </button>
        </div>
        <a
          href={`${baseUrl.replace(/\/$/, '')}/${
            mode === 'graph' ? 'examples/graph-atlas/' : 'literature/hypergraphs-aldi-bevins/'
          }`}
          className="mono-btn mono-btn-sm"
        >
          {mode === 'graph' ? '23-Graph Atlas →' : 'Hypergraph Guide →'}
        </a>
      </div>

      {mode === 'graph' ? (
        <>
          <div className="dm-toolbar">
            <div className="mono-toolbar-row dm-ctrl-row">
              <label className="dm-field-label">
                Vertices
                <select
                  className="mono-select"
                  value={n}
                  onChange={(ev) => {
                    const nextN = Number(ev.target.value);
                    setN(nextN);
                    setEdges((prev) => prev.filter(([u, v]) => u < nextN && v < nextN));
                    setSelectedV(null);
                    setActivePreset(null);
                    setForceCompute(false);
                  }}
                >
                  {[1, 2, 3, 4, 5, 6].map((k) => (
                    <option key={k} value={k}>
                      |V| = {k}
                    </option>
                  ))}
                </select>
              </label>
              <button
                type="button"
                className="mono-btn mono-btn-sm"
                onClick={() => {
                  setEdges([]);
                  setActivePreset(null);
                  setForceCompute(false);
                }}
              >
                <span className="dm-label-full">Clear edges</span>
                <span className="dm-label-short">Clear</span>
              </button>
              <button
                type="button"
                className="mono-btn mono-btn-sm"
                onClick={() => {
                  const all: [number, number][] = [];
                  for (let i = 0; i < n; i++) {
                    for (let j = i + 1; j < n; j++) all.push([i, j]);
                  }
                  setEdges(all);
                  setActivePreset(null);
                  setForceCompute(false);
                }}
              >
                <span><span className="dm-label-full">Complete </span>K<sub>{n}</sub></span>
              </button>
            </div>
            <div className="dm-preset-strip" role="group" aria-label="Graph presets">
              {EXPLORER_PRESETS.map((pr) => (
                <button
                  key={pr.id}
                  type="button"
                  className={`mono-pill${activePreset === pr.id ? ' active' : ''}`}
                  onClick={() => applyPreset(pr.id)}
                >
                  {pr.label}
                </button>
              ))}
            </div>
          </div>

          <div className="duo-split">
            <div className="dm-canvas-card">
              <div className="dm-canvas-frame">
                <svg viewBox="0 0 340 276" aria-label="Interactive Dani–Mainkar graph editor">
                  {Array.from({ length: n }).flatMap((_, u) =>
                    Array.from({ length: n - u - 1 }).map((__, offset) => {
                      const v = u + offset + 1;
                      const active = edgeSet.has(`${u},${v}`);
                      const [x1, y1] = pts[u];
                      const [x2, y2] = pts[v];
                      return (
                        <g key={`${u}-${v}`} onClick={() => toggleEdge(u, v)} style={{ cursor: 'pointer' }}>
                          <line
                            x1={x1}
                            y1={y1}
                            x2={x2}
                            y2={y2}
                            stroke={active ? 'var(--svg-edge)' : 'var(--svg-edge-inactive)'}
                            strokeWidth={active ? 3.5 : 1.75}
                            strokeDasharray={active ? undefined : '5 5'}
                            strokeLinecap="round"
                          />
                          <line x1={x1} y1={y1} x2={x2} y2={y2} stroke="transparent" strokeWidth={24} />
                        </g>
                      );
                    }),
                  )}
                  {pts.map(([x, y], i) => {
                    const sel = selectedV === i;
                    return (
                      <g
                        key={i}
                        onClick={() => handleVertexTap(i)}
                        style={{ cursor: 'pointer' }}
                        role="button"
                        tabIndex={0}
                        aria-label={`Vertex ${i + 1}`}
                      >
                        <circle cx={x} cy={y} r={30} fill="transparent" />
                        <circle
                          cx={x}
                          cy={y}
                          r={19}
                          fill={sel ? 'var(--svg-node-selected)' : 'var(--svg-node)'}
                          stroke="var(--svg-node-ring)"
                          strokeWidth={3}
                        />
                        <text
                          x={x}
                          y={y + 5}
                          textAnchor="middle"
                          fill="var(--svg-label)"
                          fontFamily="var(--mono-font-ui)"
                          fontSize={13}
                          fontWeight={700}
                        >
                          {i + 1}
                        </text>
                      </g>
                    );
                  })}
                </svg>
              </div>
              <p className="dm-canvas-note">
                Tap any edge (solid or dashed), or tap two vertices in sequence to toggle an edge.
                {selectedV !== null && (
                  <span className="dm-canvas-selection">
                    Vertex {selectedV + 1} selected — tap another vertex.
                  </span>
                )}
              </p>
            </div>

            <div className="dm-results-col">
              {tooBig && (
                <div className="dm-poly-box">
                  <div className="dm-poly-label">Large complex</div>
                  <p style={{ margin: '0.25rem 0 0.75rem', fontSize: '0.94rem', color: 'var(--mono-ink-soft)' }}>
                    <code>dim L(G) = {dim}</code> ({2 ** dim} cochains). Dense graphs above dimension
                    12 can take several seconds inside the browser.
                  </p>
                  <button
                    type="button"
                    className="mono-btn mono-btn-primary mono-btn-sm"
                    onClick={() => setForceCompute(true)}
                  >
                    Compute anyway
                  </button>
                </div>
              )}

              {result && (
                <>
                  <div className="dm-stats-grid">
                    <div className="dm-stat">
                      <div className="dm-stat-label">dim L(G)</div>
                      <div className="dm-stat-value">
                        {result.dim}{' '}
                        <span className="dm-stat-sub">
                          ({result.n}+{result.m})
                        </span>
                      </div>
                    </div>
                    <div className="dm-stat">
                      <div className="dm-stat-label">Total b(G, 1)</div>
                      <div className="dm-stat-value">{result.total}</div>
                    </div>
                    <div className="dm-stat">
                      <div className="dm-stat-label">Symplectic?</div>
                      <div className="dm-stat-value">
                        <span
                          className={`mono-badge ${
                            result.symplectic ? 'mono-badge-verified' : 'mono-badge-no'
                          }`}
                        >
                          {result.symplectic ? 'Yes' : 'No'}
                        </span>
                      </div>
                    </div>
                    <div className="dm-stat">
                      <div className="dm-stat-label">Diam / Fib bound</div>
                      <div className="dm-stat-value">
                        {result.diam === null ? '∞' : `${result.diam} (≥ ${result.diamFibBound})`}
                      </div>
                    </div>
                    <div className="dm-stat">
                      <div className="dm-stat-label">Tirao TRC bound</div>
                      <div className="dm-stat-value">≥ {result.tiraoBound}</div>
                    </div>
                    <div className="dm-stat">
                      <div className="dm-stat-label">
                        <span style={{ textTransform: 'none' }}>χ</span>(G) /{' '}
                        <span style={{ textTransform: 'none' }}>χ</span>
                        <sub style={{ textTransform: 'none' }}>ess</sub>(G)
                      </div>
                      <div className="dm-stat-value">
                        {result.euler} / {result.essEuler}
                      </div>
                    </div>
                  </div>

                  <div className="dm-poly-box">
                    <div className="dm-poly-label">Total Poincaré Polynomial</div>
                    <div
                      dangerouslySetInnerHTML={{
                        __html: renderMath(`b(G, x) = ${formatPolyLatex(result.betti)}`),
                      }}
                    />
                  </div>

                  <div className="dm-poly-box dm-poly-box-ess">
                    <div className="dm-poly-label">Essential Poincaré Polynomial</div>
                    <div
                      dangerouslySetInnerHTML={{
                        __html: renderMath(`\\beta(G, x) = ${formatPolyLatex(result.ess)}`),
                      }}
                    />
                  </div>

                  <details className="dm-panel" open>
                    <summary>
                      Bigraded cohomology dim H<sup>p,w</sup>(L(G), ℚ)
                    </summary>
                    <div className="dm-panel-body">
                      <table className="dm-bigrade-table">
                        <thead>
                          <tr>
                            <th>p \ w</th>
                            {weights.map((w) => (
                              <th key={w}>{w}</th>
                            ))}
                            <th>
                              b<sub>p</sub>
                            </th>
                          </tr>
                        </thead>
                        <tbody>
                          {result.betti.map((bp, p) => {
                            if (bp === 0) return null;
                            return (
                              <tr key={p}>
                                <th>{p}</th>
                                {weights.map((w) => {
                                  const v = result.bigraded[`${p},${w}`] || 0;
                                  return (
                                    <td key={w}>
                                      {v === 0 ? (
                                        <span style={{ color: 'var(--mono-ink-muted)' }}>·</span>
                                      ) : (
                                        <strong>{v}</strong>
                                      )}
                                    </td>
                                  );
                                })}
                                <th>{bp}</th>
                              </tr>
                            );
                          })}
                        </tbody>
                      </table>
                    </div>
                  </details>

                  <details className="dm-panel">
                    <summary>
                      Induced-subgraph decomposition ({subsetEntries.length} nonzero subsets)
                    </summary>
                    <div className="dm-panel-body">
                      <table className="dm-bigrade-table">
                        <thead>
                          <tr>
                            <th>Support S</th>
                            <th>β(G[S], x)</th>
                            <th>Total</th>
                          </tr>
                        </thead>
                        <tbody>
                          {subsetEntries.map((mk) => {
                            const verts: number[] = [];
                            for (let i = 0; i < n; i++) {
                              if (mk & (1 << i)) verts.push(i + 1);
                            }
                            const label = verts.length === 0 ? '∅' : `{${verts.join(', ')}}`;
                            const sumS = result.bySubset[mk].reduce((a, b) => a + b, 0);
                            return (
                              <tr key={mk}>
                                <td>{label}</td>
                                <td
                                  style={{ textAlign: 'left' }}
                                  dangerouslySetInnerHTML={{
                                    __html: renderMath(formatPolyLatex(result.bySubset[mk])),
                                  }}
                                />
                                <td>{sumS}</td>
                              </tr>
                            );
                          })}
                        </tbody>
                      </table>
                    </div>
                  </details>

                  <details className="dm-panel">
                    <summary>Lean 4 graph snippet</summary>
                    <div className="dm-panel-body">
                      <button
                        type="button"
                        className="mono-btn mono-btn-sm"
                        onClick={() => handleCopy(snippet, false)}
                      >
                        {copied ? '✓ Copied to clipboard' : 'Copy Lean 4 snippet'}
                      </button>
                      <pre className="dm-lean-pre">{snippet}</pre>
                    </div>
                  </details>
                </>
              )}
            </div>
          </div>
        </>
      ) : (
        /* ===================== HYPERGRAPH L∞ MODE ===================== */
        <>
          <div className="dm-toolbar">
            <div className="mono-toolbar-row dm-ctrl-row">
              <label className="dm-field-label">
                Vertices
                <select
                  className="mono-select"
                  value={hn}
                  onChange={(ev) => {
                    const nextN = Number(ev.target.value);
                    setHn(nextN);
                    setHEdges((prev) =>
                      normalizeHyperEdges(
                        nextN,
                        prev.map((e) => e.filter((v) => v < nextN)),
                      ),
                    );
                    setHDraft((prev) => prev.filter((v) => v < nextN));
                    setHActivePreset(null);
                  }}
                >
                  {[1, 2, 3, 4, 5, 6].map((k) => (
                    <option key={k} value={k}>
                      |V| = {k}
                    </option>
                  ))}
                </select>
              </label>
              <button
                type="button"
                className={`mono-btn mono-btn-sm${hDraft.length > 0 ? ' mono-btn-primary' : ' mono-btn-disabled'}`}
                disabled={hDraft.length === 0}
                onClick={addDraftHyperedge}
                title={hDraft.length === 0 ? 'Tap one or more vertices on the canvas to select a hyperedge first' : undefined}
              >
                {hDraft.length > 0 ? `+ Add edge ${formatEdgeOneIndexed(hDraft)}` : '+ Add edge (tap vertices)'}
              </button>
              <button
                type="button"
                className="mono-btn mono-btn-sm"
                onClick={() => {
                  setHEdges([]);
                  setHDraft([]);
                  setHActivePreset(null);
                }}
              >
                Clear hyperedges
              </button>
            </div>
            <div className="dm-preset-strip" role="group" aria-label="Hypergraph presets">
              {HYPERGRAPH_PRESETS.map((pr) => (
                <button
                  key={pr.id}
                  type="button"
                  className={`mono-pill${hActivePreset === pr.id ? ' active' : ''}`}
                  onClick={() => applyHyperPreset(pr.id)}
                >
                  {pr.label}
                </button>
              ))}
            </div>
          </div>

          <div className="duo-split">
            <div className="dm-canvas-card">
              <div className="dm-canvas-frame">
                <svg viewBox="0 0 340 276" aria-label="Interactive hypergraph editor">
                  {/* Smooth convex hulls for |e| >= 3 */}
                  {hNormEdges.map((edge, idx) => {
                    const color = HEDGE_PALETTE[idx % HEDGE_PALETTE.length];
                    if (edge.length >= 3) {
                      const hull = expandHull(convexHull(edge.map((v) => hPts[v])), 24 + (idx % 3) * 4);
                      const d = smoothClosedPath(hull);
                      return (
                        <path
                          key={`h-${idx}`}
                          d={d}
                          fill={color.fill}
                          stroke={color.stroke}
                          strokeWidth={2}
                          strokeOpacity={0.78}
                        />
                      );
                    }
                    if (edge.length === 2) {
                      const [x1, y1] = hPts[edge[0]];
                      const [x2, y2] = hPts[edge[1]];
                      return (
                        <line
                          key={`h-${idx}`}
                          x1={x1}
                          y1={y1}
                          x2={x2}
                          y2={y2}
                          stroke={color.stroke}
                          strokeWidth={5}
                          strokeOpacity={0.62}
                          strokeLinecap="round"
                        />
                      );
                    }
                    const [x, y] = hPts[edge[0]];
                    return (
                      <circle
                        key={`h-${idx}`}
                        cx={x}
                        cy={y}
                        r={29}
                        fill={color.fill}
                        stroke={color.stroke}
                        strokeWidth={2}
                        strokeDasharray="4 3"
                      />
                    );
                  })}

                  {/* Vertices */}
                  {hPts.map(([x, y], i) => {
                    const inDraft = hDraft.includes(i);
                    return (
                      <g
                        key={i}
                        onClick={() => toggleDraftVertex(i)}
                        style={{ cursor: 'pointer' }}
                        role="button"
                        tabIndex={0}
                        aria-label={`Toggle vertex ${i + 1} in draft hyperedge`}
                      >
                        <circle cx={x} cy={y} r={30} fill="transparent" />
                        <circle
                          cx={x}
                          cy={y}
                          r={18.5}
                          fill={inDraft ? 'var(--svg-node-selected)' : 'var(--svg-node)'}
                          stroke="var(--svg-node-ring)"
                          strokeWidth={3}
                        />
                        <text
                          x={x}
                          y={y + 5}
                          textAnchor="middle"
                          fill="var(--svg-label)"
                          fontFamily="var(--mono-font-ui)"
                          fontSize={13}
                          fontWeight={700}
                        >
                          {i + 1}
                        </text>
                      </g>
                    );
                  })}
                </svg>
              </div>

              <p className="dm-canvas-note">
                Tap vertices to select a subset, then press <strong>+ Add edge</strong> to create a
                1-edge, 2-edge, or higher hyperedge.
                {hDraft.length > 0 && (
                  <span className="dm-canvas-selection">
                    Draft hyperedge: {formatEdgeOneIndexed(hDraft)}
                  </span>
                )}
              </p>

              {hNormEdges.length > 0 && (
                <div className="hg-edge-chips" aria-label="Active hyperedges">
                  {hNormEdges.map((edge, idx) => {
                    const color = HEDGE_PALETTE[idx % HEDGE_PALETTE.length];
                    return (
                      <span key={`${edge.join('-')}-${idx}`} className="hg-edge-chip">
                        <span className="hg-edge-swatch" style={{ background: color.chip }} />
                        <span>
                          e<sub>{idx + 1}</sub> = {formatEdgeOneIndexed(edge)}
                        </span>
                        <button
                          type="button"
                          className="hg-edge-remove"
                          onClick={() => removeHyperedge(idx)}
                          aria-label={`Remove hyperedge ${formatEdgeOneIndexed(edge)}`}
                        >
                          ×
                        </button>
                      </span>
                    );
                  })}
                </div>
              )}
            </div>

            <div className="dm-results-col">
              <div className="dm-stats-grid">
                <div className="dm-stat">
                  <div className="dm-stat-label">dim L(G)</div>
                  <div className="dm-stat-value">
                    {hAnalysis.vertexPlusEdgeCount}{' '}
                    <span className="dm-stat-sub">
                      ({hAnalysis.n}+{hAnalysis.m})
                    </span>
                  </div>
                </div>
                <div className="dm-stat">
                  <div className="dm-stat-label">Symplectic (Thm. 13)</div>
                  <div className="dm-stat-value">
                    <span
                      className={`mono-badge ${
                        hAnalysis.symplectic ? 'mono-badge-verified' : 'mono-badge-no'
                      }`}
                    >
                      {hAnalysis.symplectic ? 'Yes' : 'No'}
                    </span>
                  </div>
                </div>
                <div className="dm-stat">
                  <div className="dm-stat-label">SDR Matching</div>
                  <div className="dm-stat-value">
                    <span
                      className={`mono-badge ${
                        hAnalysis.sdr.hasSDR ? 'mono-badge-verified' : 'mono-badge-no'
                      }`}
                    >
                      {hAnalysis.sdr.hasSDR ? 'Exists' : 'Blocked'}
                    </span>
                  </div>
                </div>
                <div className="dm-stat">
                  <div className="dm-stat-label">Uniformity</div>
                  <div className="dm-stat-value">
                    {hAnalysis.uniformRank !== null
                      ? `${hAnalysis.uniformRank}-uniform`
                      : hAnalysis.m === 0
                        ? 'Empty'
                        : `${hAnalysis.minEdgeCard}..${hAnalysis.maxEdgeCard}`}
                  </div>
                </div>
                <div className="dm-stat">
                  <div className="dm-stat-label">|V| + |E| parity</div>
                  <div className="dm-stat-value">
                    {hAnalysis.isEvenSum ? 'Even' : 'Odd'}
                  </div>
                </div>
                <div className="dm-stat">
                  <div className="dm-stat-label">Connected?</div>
                  <div className="dm-stat-value">
                    {hAnalysis.isConnected ? 'Yes' : 'No'}
                  </div>
                </div>
              </div>

              <div className="dm-poly-box">
                <div className="dm-poly-label">Maurer–Cartan Hilbert Series (Aldi–Bevins 2024)</div>
                <div
                  dangerouslySetInnerHTML={{
                    __html: renderMath(hAnalysis.hilbertLatex),
                  }}
                />
                {hAnalysis.hilbertNote && (
                  <p style={{ fontSize: '0.8rem', color: 'var(--mono-ink-muted)', marginTop: '0.45rem', fontFamily: 'var(--mono-font-ui)' }}>
                    {hAnalysis.hilbertNote}
                  </p>
                )}
              </div>

              <details className="dm-panel" open>
                <summary>
                  SDR Symplectic Certificate &amp; Hall Witness (Thm. 13)
                </summary>
                <div className="dm-panel-body">
                  <p style={{ fontSize: '0.85rem', color: 'var(--mono-ink-soft)', margin: '0.4rem 0', fontFamily: 'var(--mono-font-ui)' }}>
                    {hAnalysis.symplecticReason}
                  </p>
                  {hAnalysis.sdr.hasSDR && hAnalysis.sdr.matching ? (
                    <div className="hg-sdr-list">
                      {Object.entries(hAnalysis.sdr.matching).map(([eIdx, vIdx]) => (
                        <span key={eIdx} className="mono-badge mono-badge-verified">
                          e<sub>{Number(eIdx) + 1}</sub>{' '}
                          {formatEdgeOneIndexed(hAnalysis.edges[Number(eIdx)])} ↦ v
                          <sub>{vIdx + 1}</sub>
                        </span>
                      ))}
                      {Object.keys(hAnalysis.sdr.matching).length === 0 && (
                        <span className="mono-badge mono-badge-muted">Empty SDR (vacuously true)</span>
                      )}
                    </div>
                  ) : hAnalysis.sdr.hallWitness ? (
                    <div className="hg-hall-box">
                      <strong>Hall witness found:</strong> edge subset{' '}
                      <code>
                        F = &#123;
                        {hAnalysis.sdr.hallWitness.edges.map((e) => formatEdgeOneIndexed(e)).join(', ')}
                        &#125;
                      </code>{' '}
                      has <strong>|F| = {hAnalysis.sdr.hallWitness.edges.length}</strong> &gt;{' '}
                      <strong>
                        |N(F)| = {hAnalysis.sdr.hallWitness.neighborhood.length}
                      </strong>{' '}
                      (<code>{formatEdgeOneIndexed(hAnalysis.sdr.hallWitness.neighborhood)}</code>).
                    </div>
                  ) : null}
                </div>
              </details>

              <details className="dm-panel" open>
                <summary>
                  Low-degree Betti numbers &amp; Erratum #3 (Prop. 28)
                </summary>
                <div className="dm-panel-body">
                  <div style={{ display: 'flex', flexWrap: 'wrap', gap: '0.45rem', margin: '0.45rem 0 0.65rem' }}>
                    <span className="mono-badge mono-badge-muted">
                      b₀ = {hAnalysis.lowDegree.b0}
                    </span>
                    <span className="mono-badge mono-badge-muted">
                      b₁ = {hAnalysis.lowDegree.b1 !== null ? hAnalysis.lowDegree.b1 : 'see ExactSeq'}
                    </span>
                    {hAnalysis.lowDegree.prop25Degrees.map((d) => (
                      <span key={d.degree} className="mono-badge mono-badge-verified">
                        b<sub>{d.degree}</sub> = {d.value}
                      </span>
                    ))}
                  </div>
                  <p style={{ fontSize: '0.8rem', color: 'var(--mono-ink-muted)', margin: '0 0 0.6rem', fontFamily: 'var(--mono-font-ui)' }}>
                    {hAnalysis.lowDegree.b1Note}
                  </p>
                  {hAnalysis.lowDegree.prop28 && (
                    <table className="dm-bigrade-table">
                      <thead>
                        <tr>
                          <th>Term</th>
                          <th>Value</th>
                        </tr>
                      </thead>
                      <tbody>
                        <tr>
                          <td style={{ textAlign: 'left' }}>Minimum edge size N</td>
                          <td>{hAnalysis.lowDegree.prop28.minEdgeCard}</td>
                        </tr>
                        <tr>
                          <td style={{ textAlign: 'left' }}>C(|V|, N) + (|V|−1)|E_N| + |E_{'{N+1}'}|</td>
                          <td>
                            {hAnalysis.lowDegree.prop28.chooseVN} +{' '}
                            {hAnalysis.lowDegree.prop28.vertexEdgeTerm} +{' '}
                            {hAnalysis.lowDegree.prop28.eN1}
                          </td>
                        </tr>
                        <tr>
                          <td style={{ textAlign: 'left' }}>Hit count ∑ min(ν_N(S) + 1_E, 1)</td>
                          <td>− {hAnalysis.lowDegree.prop28.hitCount}</td>
                        </tr>
                        <tr>
                          <th style={{ textAlign: 'left' }}>
                            Corrected b<sub>{hAnalysis.lowDegree.prop28.minEdgeCard}</sub> (Erratum #3)
                          </th>
                          <th>{hAnalysis.lowDegree.prop28.corrected}</th>
                        </tr>
                        {hAnalysis.lowDegree.prop28.printedEq38 !== null && (
                          <tr>
                            <td style={{ textAlign: 'left' }}>Printed Aldi–Bevins eq. (38)</td>
                            <td>
                              {hAnalysis.lowDegree.prop28.printedEq38}{' '}
                              {hAnalysis.lowDegree.prop28.differsFromPrinted && (
                                <span className="mono-badge mono-badge-no" style={{ marginInlineStart: '0.35rem' }}>
                                  Differs!
                                </span>
                              )}
                            </td>
                          </tr>
                        )}
                      </tbody>
                    </table>
                  )}
                </div>
              </details>

              <details className="dm-panel">
                <summary>Graded cochain dimensions Cᵖ(L(G))</summary>
                <div className="dm-panel-body">
                  <table className="dm-bigrade-table">
                    <thead>
                      <tr>
                        <th>Degree p</th>
                        {hAnalysis.gradedDims.map((_, p) => (
                          <th key={p}>{p}</th>
                        ))}
                      </tr>
                    </thead>
                    <tbody>
                      <tr>
                        <th>dim Cᵖ</th>
                        {hAnalysis.gradedDims.map((v, p) => (
                          <td key={p}>{v === null ? '∞' : v}</td>
                        ))}
                      </tr>
                      {hAnalysis.hasSingletonEdge && (
                        <tr>
                          <th>Pos. factor</th>
                          {hAnalysis.positiveFactorDims.map((v, p) => (
                            <td key={p}>{v}</td>
                          ))}
                        </tr>
                      )}
                    </tbody>
                  </table>
                </div>
              </details>

              <details className="dm-panel">
                <summary>Lean 4 SimpleHypergraph snippet</summary>
                <div className="dm-panel-body">
                  <button
                    type="button"
                    className="mono-btn mono-btn-sm"
                    onClick={() => handleCopy(hAnalysis.leanSnippet, true)}
                  >
                    {hCopied ? '✓ Copied to clipboard' : 'Copy Lean 4 snippet'}
                  </button>
                  <pre className="dm-lean-pre">{hAnalysis.leanSnippet}</pre>
                </div>
              </details>
            </div>
          </div>
        </>
      )}
    </div>
  );
}
