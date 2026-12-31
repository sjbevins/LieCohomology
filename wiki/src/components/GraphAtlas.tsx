import React, { useEffect, useMemo, useState } from 'react';
import { ATLAS_GRAPHS, polygonCoords, type AtlasGraphEntry } from '../data/graphs';

interface Props {
  baseUrl?: string;
}

type FilterKey = 'all' | 'symplectic' | 'path' | 'star' | 'le4' | 'ge5';
type SortKey = 'default' | 'n' | 'dim' | 'total';

function MiniGraph({ g }: { g: AtlasGraphEntry }) {
  const pts = polygonCoords(g.n, 64, 56, 10);
  return (
    <svg className="atlas-mini-svg" viewBox="0 0 64 56" aria-hidden="true">
      {g.edges.map(([u, v]) => (
        <line
          key={`${u}-${v}`}
          x1={pts[u][0]}
          y1={pts[u][1]}
          x2={pts[v][0]}
          y2={pts[v][1]}
          stroke="var(--svg-edge)"
          strokeWidth={1.8}
        />
      ))}
      {pts.map(([x, y], i) => (
        <circle
          key={i}
          cx={x}
          cy={y}
          r={g.n >= 5 ? 3.2 : 3.8}
          fill="var(--svg-node)"
        />
      ))}
    </svg>
  );
}

const FILTERS: { key: FilterKey; label: string }[] = [
  { key: 'all', label: 'All (23)' },
  { key: 'symplectic', label: 'Symplectic' },
  { key: 'path', label: 'Paths' },
  { key: 'star', label: 'Stars' },
  { key: 'le4', label: '≤ 4 vertices' },
  { key: 'ge5', label: '5–6 vertices' },
];

export default function GraphAtlas({ baseUrl = '/LieCohomology' }: Props) {
  const [query, setQuery] = useState('');
  const [filter, setFilter] = useState<FilterKey>('all');
  const [sort, setSort] = useState<SortKey>('default');
  const [view, setView] = useState<'cards' | 'table'>('cards');

  useEffect(() => {
    if (window.innerWidth >= 1024) {
      setView('table');
    }
  }, []);

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    let list = ATLAS_GRAPHS.filter((g) => {
      if (filter === 'symplectic' && !g.symplectic) return false;
      if (filter !== 'all' && filter !== 'symplectic' && !g.tags.includes(filter)) return false;
      if (!q) return true;
      return (
        g.name.toLowerCase().includes(q) ||
        g.id.toLowerCase().includes(q) ||
        (g.subtitle ?? '').toLowerCase().includes(q)
      );
    });
    if (sort === 'n') list = [...list].sort((a, b) => a.n - b.n || a.m - b.m);
    if (sort === 'dim') list = [...list].sort((a, b) => a.dim - b.dim || a.total - b.total);
    if (sort === 'total') list = [...list].sort((a, b) => b.total - a.total);
    return list;
  }, [query, filter, sort]);

  const exploreHref = (id: string) =>
    `${baseUrl.replace(/\/$/, '')}/examples/explorer/?preset=${encodeURIComponent(id)}`;

  const leanHref = (g: AtlasGraphEntry) =>
    `https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/${g.leanFile}`;

  const canExplore = (g: AtlasGraphEntry) =>
    g.n >= 2 && (g.tags.includes('path') || g.tags.includes('star') || g.tags.includes('cycle') || g.tags.includes('complete') || ['2P2', 'Paw', 'Diamond', 'House'].includes(g.id));

  return (
    <div className="not-content">
      <div className="mono-toolbar">
        <div className="mono-toolbar-row">
          <input
            type="search"
            className="mono-search"
            placeholder="Search graph (e.g., P₄, Paw, C₅, K₄)…"
            value={query}
            onChange={(ev) => setQuery(ev.target.value)}
            aria-label="Search graphs"
          />
          <select
            className="mono-select"
            value={sort}
            onChange={(ev) => setSort(ev.target.value as SortKey)}
            aria-label="Sort graphs"
          >
            <option value="default">Sort: Atlas order</option>
            <option value="n">Sort: |V| ascending</option>
            <option value="dim">Sort: dim L(G)</option>
            <option value="total">Sort: Total b(G, 1) ↓</option>
          </select>
          <div className="mono-seg" role="group" aria-label="View mode">
            <button
              type="button"
              className={`mono-seg-btn${view === 'cards' ? ' active' : ''}`}
              onClick={() => setView('cards')}
            >
              Cards
            </button>
            <button
              type="button"
              className={`mono-seg-btn${view === 'table' ? ' active' : ''}`}
              onClick={() => setView('table')}
            >
              Table
            </button>
          </div>
        </div>
        <div className="mono-pills" role="group" aria-label="Filter graphs">
          {FILTERS.map((f) => (
            <button
              key={f.key}
              type="button"
              className={`mono-pill${filter === f.key ? ' active' : ''}`}
              onClick={() => setFilter(f.key)}
            >
              {f.label}
            </button>
          ))}
        </div>
      </div>

      <p style={{ fontFamily: 'var(--mono-font-ui)', fontSize: '0.8rem', color: 'var(--mono-ink-muted)', margin: '0 0 0.75rem' }}>
        Showing {filtered.length} of {ATLAS_GRAPHS.length} graphs · Exact rational arithmetic over ℚ
      </p>

      {view === 'cards' ? (
        <div className="atlas-card-grid">
          {filtered.map((g) => (
            <article key={g.id} className="atlas-card">
              <div className="atlas-card-top">
                <MiniGraph g={g} />
                <div style={{ minWidth: 0, flex: 1 }}>
                  <h3 className="atlas-card-title">{g.name}</h3>
                  <div className="atlas-card-meta">
                    |V|={g.n} · |E|={g.m}
                    {g.subtitle ? ` · ${g.subtitle}` : ''}
                  </div>
                  <div style={{ marginTop: '0.3rem', display: 'flex', flexWrap: 'wrap', gap: '0.3rem' }}>
                    <span className={`mono-badge ${g.symplectic ? 'mono-badge-verified' : 'mono-badge-muted'}`}>
                      {g.symplectic ? 'Symplectic' : 'Non-symp.'}
                    </span>
                    {g.diam !== null && (
                      <span className="mono-badge mono-badge-muted">diam {g.diam}</span>
                    )}
                    {g.leanVerified && (
                      <a
                        href={leanHref(g)}
                        target="_blank"
                        rel="noopener noreferrer"
                        className="mono-badge mono-badge-verified"
                        title={`${g.leanDecl} in ${g.leanFile}`}
                        style={{ textDecoration: 'none' }}
                      >
                        Lean 4 ✓
                      </a>
                    )}
                  </div>
                </div>
              </div>

              <div className="atlas-metrics">
                <div className="atlas-metric">
                  <div className="atlas-metric-k">dim</div>
                  <div className="atlas-metric-v">{g.dim}</div>
                </div>
                <div className="atlas-metric">
                  <div className="atlas-metric-k">b(G,1)</div>
                  <div className="atlas-metric-v">{g.total}</div>
                </div>
                <div className="atlas-metric">
                  <div className="atlas-metric-k">Tirao / Fib</div>
                  <div className="atlas-metric-v">
                    {g.tirao} / {g.fib ?? '—'}
                  </div>
                </div>
              </div>

              <div className="atlas-seq" title="Betti numbers">
                b: [{g.betti.join(', ')}]
              </div>
              <div className="atlas-seq" title="Essential Betti numbers">
                β: [{g.ess.join(', ')}]
              </div>

              {canExplore(g) && (
                <a href={exploreHref(g.id)} className="mono-btn mono-btn-sm" style={{ marginTop: 'auto' }}>
                  Explore live →
                </a>
              )}
            </article>
          ))}
        </div>
      ) : (
        <div className="atlas-table-wrap">
          <table className="atlas-table">
            <thead>
              <tr>
                <th className="sticky-col">Graph</th>
                <th>|V|</th>
                <th>|E|</th>
                <th>dim</th>
                <th>Symp.</th>
                <th>diam</th>
                <th>Tirao</th>
                <th>Fib</th>
                <th>b(G,1)</th>
                <th>Betti numbers b₀…b_d</th>
                <th>Essential β₀…β_d</th>
                <th>Lean 4</th>
                <th></th>
              </tr>
            </thead>
            <tbody>
              {filtered.map((g) => (
                <tr key={g.id}>
                  <td className="sticky-col">
                    <div style={{ display: 'flex', alignItems: 'center', gap: '0.55rem' }}>
                      <MiniGraph g={g} />
                      <div>
                        <strong style={{ color: 'var(--mono-ink)' }}>{g.name}</strong>
                        {g.subtitle && (
                          <div style={{ fontSize: '0.7rem', color: 'var(--mono-ink-muted)' }}>
                            {g.subtitle}
                          </div>
                        )}
                      </div>
                    </div>
                  </td>
                  <td>{g.n}</td>
                  <td>{g.m}</td>
                  <td>{g.dim}</td>
                  <td>
                    <span className={`mono-badge ${g.symplectic ? 'mono-badge-verified' : 'mono-badge-muted'}`}>
                      {g.symplectic ? 'Yes' : 'No'}
                    </span>
                  </td>
                  <td>{g.diam ?? '∞'}</td>
                  <td>{g.tirao}</td>
                  <td>{g.fib ?? '—'}</td>
                  <td>
                    <strong>{g.total}</strong>
                  </td>
                  <td style={{ fontFamily: 'var(--mono-font-code)', fontSize: '0.74rem' }}>
                    {g.betti.join(', ')}
                  </td>
                  <td style={{ fontFamily: 'var(--mono-font-code)', fontSize: '0.74rem' }}>
                    {g.ess.join(', ')}
                  </td>
                  <td>
                    {g.leanVerified && (
                      <a
                        href={leanHref(g)}
                        target="_blank"
                        rel="noopener noreferrer"
                        className="mono-badge mono-badge-verified"
                        title={`${g.leanDecl} in ${g.leanFile}`}
                        style={{ textDecoration: 'none', whiteSpace: 'nowrap' }}
                      >
                        Lean 4 ✓
                      </a>
                    )}
                  </td>
                  <td>
                    {canExplore(g) && (
                      <a href={exploreHref(g.id)} className="mono-btn mono-btn-sm">
                        Explore →
                      </a>
                    )}
                  </td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
    </div>
  );
}
