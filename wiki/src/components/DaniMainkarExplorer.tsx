import React, { useEffect, useMemo, useState } from 'react';
import katex from 'katex';
import {
  EXPLORER_PRESETS,
  computeGraphCohomology,
  formatPolyLatex,
  normalizeEdges,
  polygonCoords,
} from '../data/graphs';

interface Props {
  baseUrl?: string;
}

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

export default function DaniMainkarExplorer({ baseUrl = '/LieCohomology' }: Props) {
  const [n, setN] = useState(3);
  const [edges, setEdges] = useState<[number, number][]>([
    [0, 1],
    [1, 2],
  ]);
  const [selectedV, setSelectedV] = useState<number | null>(null);
  const [activePreset, setActivePreset] = useState<string | null>('P3');
  const [forceCompute, setForceCompute] = useState(false);
  const [copied, setCopied] = useState(false);

  useEffect(() => {
    const params = new URLSearchParams(window.location.search);
    const presetParam = params.get('preset');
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
    }
  }, []);

  const normEdges = useMemo(() => normalizeEdges(n, edges), [n, edges]);
  const dim = n + normEdges.length;
  const edgeSet = useMemo(
    () => new Set(normEdges.map(([u, v]) => `${u},${v}`)),
    [normEdges],
  );

  const pts = useMemo(() => polygonCoords(n, 320, 260, 42), [n]);

  const tooBig = dim > 12 && !forceCompute;
  const result = useMemo(() => {
    if (tooBig) return null;
    return computeGraphCohomology(n, normEdges);
  }, [n, normEdges, tooBig]);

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
    url.searchParams.set('preset', p.id);
    window.history.replaceState({}, '', url.toString());
  }

  function handleCopy() {
    navigator.clipboard?.writeText(snippet).then(() => {
      setCopied(true);
      window.setTimeout(() => setCopied(false), 1800);
    });
  }

  return (
    <div className="dm-shell not-content">
      <div className="mono-toolbar" style={{ marginTop: 0 }}>
        <div className="mono-toolbar-row">
          <label style={{ display: 'inline-flex', alignItems: 'center', gap: '0.45rem', fontSize: '0.84rem', fontWeight: 600 }}>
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
            Clear edges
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
            Complete K<sub>{n}</sub>
          </button>
          <a
            href={`${baseUrl.replace(/\/$/, '')}/examples/graph-atlas/`}
            className="mono-btn mono-btn-sm"
            style={{ marginInlineStart: 'auto' }}
          >
            Atlas →
          </a>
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
          <svg viewBox="0 0 320 260" aria-label="Interactive Dani–Mainkar graph editor">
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
                    />
                    <line
                      x1={x1}
                      y1={y1}
                      x2={x2}
                      y2={y2}
                      stroke="transparent"
                      strokeWidth={24}
                    />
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
                  <circle cx={x} cy={y} r={24} fill="transparent" />
                  <circle
                    cx={x}
                    cy={y}
                    r={18}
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
          <p className="dm-canvas-note">
            Tap any edge (solid or dashed), or tap two vertices in sequence to toggle an edge.
            {selectedV !== null && (
              <strong style={{ color: 'var(--mono-verified)', display: 'block', marginTop: '0.25rem' }}>
                Vertex {selectedV + 1} selected — tap another vertex.
              </strong>
            )}
          </p>
        </div>

        <div style={{ minWidth: 0 }}>
          {tooBig && (
            <div className="dm-poly-box">
              <div className="dm-poly-label">Large complex</div>
              <p style={{ margin: '0.25rem 0 0.75rem', fontSize: '0.94rem' }}>
                <code>dim L(G) = {dim}</code> ({2 ** dim} cochains). Dense graphs above dimension 12
                can take several seconds inside the browser.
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
                    <span style={{ fontSize: '0.82rem', color: 'var(--mono-ink-muted)', fontFamily: 'var(--mono-font-ui)' }}>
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
                  <div className="dm-stat-value" style={{ marginTop: '0.25rem' }}>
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
                  <div className="dm-stat-label">χ(G) / χ_ess(G)</div>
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

              <div className="dm-poly-box">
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
                    onClick={handleCopy}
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
    </div>
  );
}
