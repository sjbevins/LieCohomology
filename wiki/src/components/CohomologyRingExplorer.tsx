import React, { useEffect, useMemo, useState } from 'react';
import catalogRaw from '../data/canonicalCatalog.json';
import { polygonCoords } from '../data/graphs';

interface NonFormalWitness {
  found: boolean;
  a?: number;
  b?: number;
  c?: number;
  p?: number;
  w?: number;
  mu?: number[];
  desc?: string;
}

interface CatalogGraph {
  id: string;
  sweep: 'atlas' | 'tree-sweep' | 'cycle-sweep';
  name: string;
  n: number;
  m: number;
  dim: number;
  g6: string;
  canonInt: number;
  edges: [number, number][];
  degSeq: number[];
  components: number;
  compSizes: number[];
  isConnected: boolean;
  diam: number | null;
  isTree: boolean;
  isForest: boolean;
  isPath: boolean;
  isStar: boolean;
  isCycle: boolean;
  isComplete: boolean;
  isBipartite: boolean;
  triangles: number;
  indepPoly: number[];
  centerDim: number;
  tiraoBound: number;
  diamFibBound: number | null;
  symplectic: boolean;
  contact: boolean;
  threshold: boolean;
  menetInvFormDim: number;
  menetHL2Trivial: number;
  total: number;
  betti: number[];
  ess: number[];
  bigraded: Record<string, number>;
  euler: number;
  essEuler: number;
  granular: boolean;
  strictlyBasicGranular: boolean;
  unimodal: boolean;
  logConcave: boolean;
  autSize: number;
  orbits: number;
  maxBlockDim: number;
  pdOk: boolean;
  primeMismatch: boolean;
  hasRing: boolean;
  hasRingFile: boolean;
  nonGranMu?: number[];
  nonGranInfo?: string;
  indec?: number[];
  genDegree?: number;
  cupLength?: number;
  nzCups?: number;
  nzCupsPos?: number;
  maxDen?: number;
  pdVerified?: boolean;
  ratOk?: boolean;
  nonFormalWitness?: NonFormalWitness;
}

interface RingBasisItem {
  i: number;
  p: number;
  w: number;
  e: number;
  mu: number[];
  r?: [number, string][];
}

interface RingFileData {
  id: string;
  n: number;
  m: number;
  g6: string;
  canonInt: number;
  dim: number;
  total: number;
  betti: number[];
  ess: number[];
  indec: number[];
  genDegree: number;
  cupLength: number;
  nzCups: number;
  pdVerified: boolean;
  nonFormalWitness: NonFormalWitness;
  edges: [number, number][];
  basis: RingBasisItem[];
  cups: [number, number, number, string][];
}

interface CatalogData {
  schemaVersion: string;
  counts: {
    total: number;
    atlasN1to7: number;
    treesN8: number;
    treesN9: number;
    withRingInvariants: number;
    withRingFiles: number;
    nonGranular: number;
    nonUnimodal: number;
    nonLogConcave: number;
    torsionGraphsNle5: number;
    primeMismatches: number;
  };
  findings: {
    torsionFound: Array<{ id?: string; graphId?: string; primes?: number[]; [k: string]: unknown }>;
    [k: string]: unknown;
  };
  graphs: CatalogGraph[];
}

const CATALOG = catalogRaw as unknown as CatalogData;

const SPOTLIGHTS = [
  { id: 'DM-2-1', label: 'P₂ / K₂' },
  { id: 'DM-3-2', label: 'P₃' },
  { id: 'DM-3-3', label: 'K₃' },
  { id: 'DM-4-8', label: 'C₄' },
  { id: 'DM-4-9', label: 'Diamond' },
  { id: 'DM-4-10', label: 'K₄' },
  { id: 'DM-5-21', label: 'K₂,₃ (non-gran)' },
  { id: 'DM-5-24', label: 'Butterfly' },
  { id: 'DM-6-24', label: 'DoubleStar₂,₂' },
];

type PropFilter =
  | 'all'
  | 'ringFile'
  | 'hasRing'
  | 'symplectic'
  | 'contact'
  | 'threshold'
  | 'granular'
  | 'nonGranular'
  | 'nonLogConcave'
  | 'tree'
  | 'cycle';

const PAGE_SIZE = 25;

function MiniPreview({ n, edges, size = 46 }: { n: number; edges: [number, number][]; size?: number }) {
  const h = Math.round(size * 0.82);
  const pts = polygonCoords(n, size, h, Math.max(5, size * 0.16));
  return (
    <svg className="ring-mini-svg" style={{ width: size, height: h }} viewBox={`0 0 ${size} ${h}`} aria-hidden="true">
      {edges.map(([u, v]) => (
        <line
          key={`${u}-${v}`}
          x1={pts[u][0]}
          y1={pts[u][1]}
          x2={pts[v][0]}
          y2={pts[v][1]}
          stroke="var(--svg-edge)"
          strokeWidth={size >= 90 ? 2 : 1.5}
          opacity="0.88"
        />
      ))}
      {pts.map(([x, y], i) => (
        <circle
          key={i}
          cx={x}
          cy={y}
          r={size >= 90 ? (n >= 7 ? 4.2 : 5.2) : n >= 6 ? 2.4 : 3.0}
          fill="var(--svg-node)"
        />
      ))}
    </svg>
  );
}

function formatTotal(v: number): string {
  if (v >= 1_000_000) return v.toExponential(2).replace('e+', '×10^');
  return v.toLocaleString();
}

function decodeMask(mask: number, n: number, edges: [number, number][]): string {
  if (mask === 0) return '1';
  const parts: string[] = [];
  for (let v = 0; v < n; v++) {
    if ((mask & (1 << v)) !== 0) parts.push(`x${v + 1}*`);
  }
  for (let ei = 0; ei < edges.length; ei++) {
    if ((mask & (1 << (n + ei))) !== 0) {
      const [u, v] = edges[ei];
      parts.push(`e${u + 1},${v + 1}*`);
    }
  }
  return parts.join('∧');
}

function formatRep(item: RingBasisItem | undefined, n: number, edges: [number, number][]): string {
  if (!item) return '—';
  if (!item.r || item.r.length === 0) return `(p=${item.p}, w=${item.w}, μ=[${item.mu.join(',')}])`;
  return item.r
    .slice(0, 6)
    .map(([mask, coeff], idx) => {
      const mon = decodeMask(mask, n, edges);
      if (coeff === '1') return idx === 0 ? mon : `+ ${mon}`;
      if (coeff === '-1') return idx === 0 ? `−${mon}` : `− ${mon}`;
      const clean = coeff.startsWith('-') ? `−${coeff.slice(1)}` : idx === 0 ? coeff : `+ ${coeff}`;
      return `${clean}·${mon}`;
    })
    .join(' ') + (item.r.length > 6 ? ' + …' : '');
}

function formatName(raw: string): string {
  return raw
    .replace(/_\{([^}]+)\}/g, (_, s) => s)
    .replace(/_/g, '');
}

interface Props {
  baseUrl?: string;
}

export default function CohomologyRingExplorer({ baseUrl = '/LieCohomology' }: Props) {
  const [query, setQuery] = useState('');
  const [nFilter, setNFilter] = useState<string>('all');
  const [sweepFilter, setSweepFilter] = useState<string>('all');
  const [propFilter, setPropFilter] = useState<PropFilter>('all');
  const [sortBy, setSortBy] = useState<'canon' | 'totalDesc' | 'totalAsc' | 'genDeg'>('canon');
  const [page, setPage] = useState(0);
  const [selectedId, setSelectedId] = useState<string>('DM-3-2');

  const [ringData, setRingData] = useState<RingFileData | null>(null);
  const [ringLoading, setRingLoading] = useState(false);
  const [ringError, setRingError] = useState<string | null>(null);
  const [cupP1, setCupP1] = useState(1);
  const [cupP2, setCupP2] = useState(1);
  const [selectedCell, setSelectedCell] = useState<[number, number] | null>(null);
  const [heatHover, setHeatHover] = useState<{ p: number; w: number; val: number } | null>(null);
  const [copiedKey, setCopiedKey] = useState<string | null>(null);

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    let rows = CATALOG.graphs.filter((g) => {
      if (nFilter !== 'all' && g.n !== Number(nFilter)) return false;
      if (sweepFilter !== 'all' && g.sweep !== sweepFilter) return false;
      switch (propFilter) {
        case 'ringFile': if (!g.hasRingFile) return false; break;
        case 'hasRing': if (!g.hasRing) return false; break;
        case 'symplectic': if (!g.symplectic) return false; break;
        case 'contact': if (!g.contact) return false; break;
        case 'threshold': if (!g.threshold) return false; break;
        case 'granular': if (!g.granular) return false; break;
        case 'nonGranular': if (g.granular) return false; break;
        case 'nonLogConcave': if (g.logConcave) return false; break;
        case 'tree': if (!g.isTree) return false; break;
        case 'cycle': if (!g.isCycle) return false; break;
        default: break;
      }
      if (!q) return true;
      const hay = `${g.id} ${g.name} ${formatName(g.name)} ${g.g6} ${g.canonInt}`.toLowerCase();
      return hay.includes(q);
    });
    if (sortBy === 'totalDesc') rows = [...rows].sort((a, b) => b.total - a.total);
    else if (sortBy === 'totalAsc') rows = [...rows].sort((a, b) => a.total - b.total);
    else if (sortBy === 'genDeg') rows = [...rows].sort((a, b) => (b.genDegree ?? -1) - (a.genDegree ?? -1) || b.total - a.total);
    return rows;
  }, [query, nFilter, sweepFilter, propFilter, sortBy]);

  const totalPages = Math.max(1, Math.ceil(filtered.length / PAGE_SIZE));
  const safePage = Math.min(page, totalPages - 1);
  const pageRows = useMemo(
    () => filtered.slice(safePage * PAGE_SIZE, (safePage + 1) * PAGE_SIZE),
    [filtered, safePage],
  );

  const selected = useMemo(
    () => CATALOG.graphs.find((g) => g.id === selectedId) ?? CATALOG.graphs[0],
    [selectedId],
  );

  // Fetch per-graph ring JSON on demand
  useEffect(() => {
    setSelectedCell(null);
    setHeatHover(null);
    if (!selected?.hasRingFile) {
      setRingData(null);
      setRingError(null);
      setRingLoading(false);
      return;
    }
    let cancelled = false;
    setRingLoading(true);
    setRingError(null);
    const url = `${baseUrl.replace(/\/$/, '')}/data/rings/${encodeURIComponent(selected.id)}.json`;
    fetch(url)
      .then((res) => {
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        return res.json() as Promise<RingFileData>;
      })
      .then((data) => {
        if (cancelled) return;
        setRingData(data);
        setRingLoading(false);
        setCupP1(selected.n >= 1 ? 1 : 0);
        setCupP2(selected.n >= 1 ? 1 : 0);
      })
      .catch((err) => {
        if (cancelled) return;
        setRingError(String(err));
        setRingLoading(false);
      });
    return () => {
      cancelled = true;
    };
  }, [selected?.id, selected?.hasRingFile, baseUrl]);

  // Bigraded heatmap matrix for selected graph
  const heatmap = useMemo(() => {
    const entries = Object.entries(selected.bigraded).map(([k, v]) => {
      const [p, w] = k.split(',').map(Number);
      return { p, w, v };
    });
    const maxP = Math.max(selected.dim, ...entries.map((e) => e.p));
    const weights = Array.from(new Set(entries.map((e) => e.w))).sort((a, b) => a - b);
    const maxVal = Math.max(1, ...entries.map((e) => e.v));
    const map = new Map<string, number>();
    for (const e of entries) map.set(`${e.p},${e.w}`, e.v);
    return { maxP, weights, maxVal, map };
  }, [selected]);

  // Layered Betti / Essential / Indecomposable bar chart
  const layerChart = useMemo(() => {
    const len = selected.betti.length;
    const maxV = Math.max(1, ...selected.betti);
    const W = 520;
    const H = 200;
    const pad = { top: 18, right: 16, bottom: 32, left: 46 };
    const plotW = W - pad.left - pad.right;
    const plotH = H - pad.top - pad.bottom;
    const slot = plotW / Math.max(len, 1);
    const bw = Math.max(3, Math.min(22, slot * 0.72));
    return { len, maxV, W, H, pad, plotW, plotH, slot, bw };
  }, [selected]);

  // Cup product lookup for selected (cupP1, cupP2)
  const cupSlice = useMemo(() => {
    if (!ringData) return null;
    const basisByI = new Map<number, RingBasisItem>();
    for (const b of ringData.basis) basisByI.set(b.i, b);
    const rows = ringData.basis.filter((b) => b.p === cupP1);
    const cols = ringData.basis.filter((b) => b.p === cupP2);
    const pairMap = new Map<string, [number, string][]>();
    for (const [i, j, k, c] of ringData.cups) {
      const bi = basisByI.get(i);
      const bj = basisByI.get(j);
      if (!bi || !bj) continue;
      if (bi.p === cupP1 && bj.p === cupP2) {
        const key = `${i},${j}`;
        const list = pairMap.get(key) ?? [];
        list.push([k, c]);
        pairMap.set(key, list);
      }
    }
    const maxPairs = 16;
    return {
      basisByI,
      rows: rows.slice(0, maxPairs),
      cols: cols.slice(0, maxPairs),
      rowsTrunc: rows.length > maxPairs,
      colsTrunc: cols.length > maxPairs,
      totalRows: rows.length,
      totalCols: cols.length,
      pairMap,
    };
  }, [ringData, cupP1, cupP2]);

  function copyText(text: string, key: string) {
    navigator.clipboard?.writeText(text).then(() => {
      setCopiedKey(key);
      window.setTimeout(() => setCopiedKey(null), 1600);
    });
  }

  function heatBg(val: number): string {
    if (val === 0) return 'transparent';
    const ratio = Math.log1p(val) / Math.log1p(heatmap.maxVal);
    const alpha = 0.14 + ratio * 0.72;
    return `rgba(27, 77, 137, ${alpha.toFixed(2)})`;
  }

  function pickSpotlight(id: string) {
    setSelectedId(id);
    const el = document.getElementById('ring-detail-anchor');
    el?.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
  }

  return (
    <div className="ring-shell not-content">
      {/* Top KPI summary */}
      <div className="ring-kpis">
        <div className="ring-kpi-card">
          <div className="ring-kpi-num">{CATALOG.counts.total.toLocaleString()}</div>
          <div className="ring-kpi-lbl">Canonical graphs (0 mismatches)</div>
        </div>
        <div className="ring-kpi-card">
          <div className="ring-kpi-num">{CATALOG.counts.withRingInvariants}</div>
          <div className="ring-kpi-lbl">Exact ℚ cohomology rings</div>
        </div>
        <div className="ring-kpi-card">
          <div className="ring-kpi-num">{CATALOG.counts.withRingFiles}</div>
          <div className="ring-kpi-lbl">Interactive cup-product tables</div>
        </div>
        <div className="ring-kpi-card">
          <div className="ring-kpi-num">{CATALOG.counts.total - CATALOG.counts.nonGranular}</div>
          <div className="ring-kpi-lbl">Granular ({CATALOG.counts.torsionGraphsNle5} torsion, n≤5)</div>
        </div>
      </div>

      {/* Spotlight quick picks */}
      <div className="mono-pills" role="group" aria-label="Spotlight graphs">
        {SPOTLIGHTS.map((sp) => (
          <button
            key={sp.id}
            type="button"
            className={`mono-pill ${selected.id === sp.id ? 'active' : ''}`}
            onClick={() => pickSpotlight(sp.id)}
          >
            {sp.label}
          </button>
        ))}
      </div>

      {/* Filter Toolbar */}
      <div className="mono-toolbar">
        <div className="mono-toolbar-row">
          <input
            type="search"
            className="mono-search"
            placeholder="Search ID, name, g6…"
            value={query}
            onChange={(e) => {
              setQuery(e.target.value);
              setPage(0);
            }}
            aria-label="Search canonical graph database"
          />
          <select
            className="mono-select"
            value={nFilter}
            onChange={(e) => {
              setNFilter(e.target.value);
              setPage(0);
            }}
            aria-label="Filter by vertex count"
          >
            <option value="all">All |V|</option>
            {[1, 2, 3, 4, 5, 6, 7, 8, 9].map((k) => (
              <option key={k} value={String(k)}>|V| = {k}</option>
            ))}
          </select>
          <select
            className="mono-select"
            value={sweepFilter}
            onChange={(e) => {
              setSweepFilter(e.target.value);
              setPage(0);
            }}
            aria-label="Filter by sweep"
          >
            <option value="all">All sweeps</option>
            <option value="atlas">Atlas (n ≤ 7)</option>
            <option value="tree-sweep">Trees (n = 8–9)</option>
            <option value="cycle-sweep">Cycles (C₈–C₉)</option>
          </select>
          <select
            className="mono-select"
            value={sortBy}
            onChange={(e) => setSortBy(e.target.value as typeof sortBy)}
            aria-label="Sort graphs"
          >
            <option value="canon">Sort: Canonical</option>
            <option value="totalDesc">Sort: b(G,1) ↓</option>
            <option value="totalAsc">Sort: b(G,1) ↑</option>
            <option value="genDeg">Sort: genDegree ↓</option>
          </select>
        </div>

        <div className="mono-pills" role="group" aria-label="Filter by property">
          {(
            [
              ['all', 'All'],
              ['ringFile', 'Cup Table JSON (95)'],
              ['hasRing', 'Has Ring (275)'],
              ['symplectic', 'Symplectic'],
              ['contact', 'Contact'],
              ['granular', 'Granular'],
              ['nonGranular', 'Non-Granular'],
              ['threshold', 'Threshold'],
              ['nonLogConcave', 'Non-Log-Concave'],
              ['tree', 'Trees'],
              ['cycle', 'Cycles'],
            ] as [PropFilter, string][]
          ).map(([key, label]) => (
            <button
              key={key}
              type="button"
              className={`mono-pill ${propFilter === key ? 'active' : ''}`}
              onClick={() => {
                setPropFilter(key);
                setPage(0);
              }}
            >
              {label}
            </button>
          ))}
        </div>
      </div>

      {/* Pagination & count */}
      <div className="ring-pager-bar">
        <span className="mono-toolbar-meta" style={{ margin: 0 }}>
          Showing <strong>{filtered.length === 0 ? 0 : safePage * PAGE_SIZE + 1}–{Math.min((safePage + 1) * PAGE_SIZE, filtered.length)}</strong> of <strong>{filtered.length}</strong> graphs (click any row to inspect)
        </span>
        <div className="ring-pager-btns">
          <button
            type="button"
            className="mono-btn mono-btn-sm"
            disabled={safePage === 0}
            onClick={() => setPage((p) => Math.max(0, p - 1))}
          >
            ← Prev
          </button>
          <span className="atlas-table-code">{safePage + 1}/{totalPages}</span>
          <button
            type="button"
            className="mono-btn mono-btn-sm"
            disabled={safePage >= totalPages - 1}
            onClick={() => setPage((p) => Math.min(totalPages - 1, p + 1))}
          >
            Next →
          </button>
        </div>
      </div>

      {/* Canonical Table */}
      <div className="atlas-table-wrap">
        <table className="atlas-table ring-table">
          <thead>
            <tr>
              <th className="sticky-col">Canonical ID</th>
              <th>g6 / canonInt</th>
              <th>(n, m)</th>
              <th>b(G, 1)</th>
              <th>cup</th>
              <th>gen</th>
              <th>Properties</th>
            </tr>
          </thead>
          <tbody>
            {pageRows.map((g) => (
              <tr
                key={g.id}
                className={g.id === selected.id ? 'ring-row-selected' : ''}
                onClick={() => setSelectedId(g.id)}
              >
                <td className="sticky-col">
                  <div className="ring-id-cell">
                    <MiniPreview n={g.n} edges={g.edges} />
                    <div>
                      <strong style={{ color: 'var(--mono-ink)' }}>{g.id}</strong>
                      <div className="atlas-table-sub">{formatName(g.name)}</div>
                    </div>
                  </div>
                </td>
                <td className="atlas-table-code">
                  <div>{g.g6}</div>
                  <div className="atlas-table-sub">#{g.canonInt}</div>
                </td>
                <td>({g.n}, {g.m})</td>
                <td><strong>{formatTotal(g.total)}</strong></td>
                <td>{g.cupLength ?? '—'}</td>
                <td>{g.genDegree ?? '—'}</td>
                <td>
                  <div className="ring-badge-group">
                    {g.hasRingFile && <span className="mono-badge mono-badge-accent">Cup JSON</span>}
                    {g.symplectic && <span className="mono-badge mono-badge-verified">Symp</span>}
                    {g.contact && <span className="mono-badge mono-badge-verified">Contact</span>}
                    <span className={`mono-badge ${g.granular ? 'mono-badge-verified' : 'mono-badge-planned'}`}>
                      {g.granular ? 'Gran' : 'Non-Gran'}
                    </span>
                    {g.threshold && <span className="mono-badge mono-badge-muted">Thresh</span>}
                    {!g.logConcave && <span className="mono-badge mono-badge-no">¬LC</span>}
                  </div>
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>

      {/* Deep-Dive Panel */}
      <section id="ring-detail-anchor" className="ring-detail-card">
        <div className="ring-detail-head">
          <div style={{ display: 'flex', alignItems: 'center', gap: '1rem', flexWrap: 'wrap' }}>
            <MiniPreview n={selected.n} edges={selected.edges} size={96} />
            <div>
              <div className="viz-kicker">Deep-Dive Inspector · {selected.sweep}</div>
              <h3 className="ring-detail-title">
                {selected.id} — {formatName(selected.name)}
              </h3>
              <div className="ring-detail-meta">
                g6: <code>{selected.g6}</code> · canonInt: <code>{selected.canonInt}</code> · deg: [{selected.degSeq.join(',')}] · |Aut|={selected.autSize} · t={selected.triangles}
              </div>
              <div className="ring-badge-group" style={{ marginTop: '0.45rem' }}>
                {selected.symplectic && <span className="mono-badge mono-badge-verified">Symplectic</span>}
                {selected.contact && <span className="mono-badge mono-badge-verified">Contact</span>}
                <span className={`mono-badge ${selected.granular ? 'mono-badge-verified' : 'mono-badge-planned'}`}>
                  {selected.granular ? 'Granular' : 'Non-Granular'}
                </span>
                {selected.threshold && <span className="mono-badge mono-badge-muted">Threshold</span>}
                <span className={`mono-badge ${selected.unimodal ? 'mono-badge-verified' : 'mono-badge-no'}`}>
                  {selected.unimodal ? 'Unimodal' : 'Non-Unimodal'}
                </span>
                <span className={`mono-badge ${selected.logConcave ? 'mono-badge-verified' : 'mono-badge-no'}`}>
                  {selected.logConcave ? 'Log-Concave' : 'Non-Log-Concave'}
                </span>
              </div>
            </div>
          </div>
          <div className="ring-detail-actions">
            <button
              type="button"
              className="mono-btn mono-btn-sm"
              onClick={() => copyText(selected.g6, 'g6')}
            >
              {copiedKey === 'g6' ? 'Copied g6 ✓' : 'Copy graph6'}
            </button>
            {selected.hasRingFile && (
              <a
                className="mono-btn mono-btn-sm"
                href={`${baseUrl.replace(/\/$/, '')}/data/rings/${encodeURIComponent(selected.id)}.json`}
                target="_blank"
                rel="noopener noreferrer"
              >
                Raw JSON ↗
              </a>
            )}
          </div>
        </div>

        {/* Invariant readout strip */}
        <div className="viz-kpi-row">
          <div className="viz-kpi">
            <span className="viz-kpi-k">dim L(G) / Total b(G,1)</span>
            <span className="viz-kpi-v">{selected.dim} / {formatTotal(selected.total)}</span>
          </div>
          <div className="viz-kpi">
            <span className="viz-kpi-k">cup-length / genDegree</span>
            <span className="viz-kpi-v">{selected.cupLength ?? '—'} / {selected.genDegree ?? '—'}</span>
          </div>
          <div className="viz-kpi">
            <span className="viz-kpi-k">Menet InvForm / HL²</span>
            <span className="viz-kpi-v">{selected.menetInvFormDim} / {selected.menetHL2Trivial}</span>
          </div>
          <div className="viz-kpi">
            <span className="viz-kpi-k">I(G, x) · maxDen</span>
            <span className="viz-kpi-v">[{selected.indepPoly.join(',')}] · {selected.maxDen ?? '—'}</span>
          </div>
        </div>

        {!selected.granular && selected.nonGranInfo && (
          <div className="ring-witness-box">
            <strong>Non-granularity witness (HMP Dec 2026):</strong> μ = [{(selected.nonGranMu ?? []).join(', ')}] → <code>{selected.nonGranInfo}</code>
          </div>
        )}

        {selected.nonFormalWitness?.found && (
          <div className="ring-witness-box">
            <strong>Non-formality witness (triple Massey product):</strong> <code>{selected.nonFormalWitness.desc}</code>
            {selected.nonFormalWitness.mu && (
              <span> · degree {selected.nonFormalWitness.p}, weight {selected.nonFormalWitness.w}, μ=[{selected.nonFormalWitness.mu.join(',')}]</span>
            )}
          </div>
        )}

        {/* Heatmap + Layered Bar Chart */}
        <div className="ring-viz-grid">
          <div className="ring-subpanel">
            <h4 className="ring-subpanel-title">Bigraded Betti Heatmap bₚ,w</h4>
            <div className="ring-heatmap-wrap">
              <table className="ring-heatmap" aria-label={`Bigraded Betti table for ${selected.id}`}>
                <thead>
                  <tr>
                    <th>p\w</th>
                    {heatmap.weights.map((w) => (
                      <th key={w}>{w}</th>
                    ))}
                  </tr>
                </thead>
                <tbody>
                  {Array.from({ length: heatmap.maxP + 1 }, (_, p) => (
                    <tr key={p}>
                      <th>{p}</th>
                      {heatmap.weights.map((w) => {
                        const v = heatmap.map.get(`${p},${w}`) ?? 0;
                        const darkCell = v > 0 && Math.log1p(v) / Math.log1p(heatmap.maxVal) > 0.55;
                        return (
                          <td
                            key={w}
                            style={{
                              background: heatBg(v),
                              color: darkCell ? '#FFFFFF' : 'var(--mono-ink)',
                              fontWeight: v > 0 ? 600 : 400,
                              cursor: v > 0 ? 'pointer' : 'default',
                            }}
                            onMouseEnter={() => v > 0 && setHeatHover({ p, w, val: v })}
                            onClick={() => v > 0 && setHeatHover({ p, w, val: v })}
                          >
                            {v > 0 ? (v >= 10000 ? `${(v / 1000).toFixed(0)}k` : v) : '·'}
                          </td>
                        );
                      })}
                    </tr>
                  ))}
                </tbody>
              </table>
            </div>
            <div className="viz-readout" style={{ marginTop: '0.5rem' }}>
              {heatHover
                ? `H^{${heatHover.p}, ${heatHover.w}} = ${heatHover.val.toLocaleString()}`
                : 'Hover or tap any nonzero cell for exact bₚ,w.'}
            </div>
          </div>

          <div className="ring-subpanel">
            <h4 className="ring-subpanel-title">Layered Betti · Essential · Indecomposable</h4>
            <svg viewBox={`0 0 ${layerChart.W} ${layerChart.H}`} style={{ width: '100%', height: 'auto', display: 'block' }} role="img" aria-label={`Betti, essential, and indecomposable dimensions for ${selected.id}`}>
              {[0, 0.5, 1].map((f) => {
                const y = layerChart.pad.top + layerChart.plotH * (1 - f);
                return (
                  <g key={f}>
                    <line x1={layerChart.pad.left} y1={y} x2={layerChart.W - layerChart.pad.right} y2={y} stroke="var(--chart-grid)" strokeDasharray={f === 0 ? undefined : '3 3'} />
                    <text x={layerChart.pad.left - 6} y={y + 3.5} textAnchor="end" fontSize="9.5" fill="var(--mono-ink-muted)" fontFamily="var(--mono-font-code)">
                      {f === 0 ? '0' : formatTotal(Math.round(layerChart.maxV * f))}
                    </text>
                  </g>
                );
              })}
              {selected.betti.map((bv, p) => {
                const ev = selected.ess[p] ?? 0;
                const iv = selected.indec?.[p] ?? 0;
                const xc = layerChart.pad.left + (p + 0.5) * layerChart.slot;
                const bh = (bv / layerChart.maxV) * layerChart.plotH;
                const eh = (ev / layerChart.maxV) * layerChart.plotH;
                const ih = (iv / layerChart.maxV) * layerChart.plotH;
                const y0 = layerChart.pad.top + layerChart.plotH;
                return (
                  <g key={p}>
                    <rect x={xc - layerChart.bw / 2} y={y0 - bh} width={layerChart.bw} height={Math.max(0, bh)} rx="2" fill="var(--chart-primary)" opacity="0.45" />
                    {ev > 0 && (
                      <rect x={xc - layerChart.bw / 2} y={y0 - eh} width={layerChart.bw} height={Math.max(1, eh)} rx="2" fill="var(--chart-tertiary)" opacity="0.88" />
                    )}
                    {iv > 0 && (
                      <rect x={xc - layerChart.bw * 0.28} y={y0 - ih} width={layerChart.bw * 0.56} height={Math.max(1.5, ih)} rx="1.5" fill="var(--chart-secondary)" />
                    )}
                    <text x={xc} y={layerChart.H - 12} textAnchor="middle" fontSize="9.5" fill="var(--mono-ink-muted)" fontFamily="var(--mono-font-code)">{p}</text>
                  </g>
                );
              })}
            </svg>
            <div className="viz-legend" style={{ marginTop: '0.45rem', fontSize: '0.73rem' }}>
              <span className="viz-leg-item"><i className="viz-swatch" style={{ background: 'var(--chart-primary)', opacity: 0.6 }} />bₚ</span>
              <span className="viz-leg-item"><i className="viz-swatch" style={{ background: 'var(--chart-tertiary)' }} />Essential βₚ</span>
              <span className="viz-leg-item"><i className="viz-swatch" style={{ background: 'var(--chart-secondary)' }} />Indec. genₚ</span>
            </div>
            {selected.indec && (
              <div className="viz-readout" style={{ marginTop: '0.38rem' }}>
                indec = [{selected.indec.join(', ')}] · nzCups = {(selected.nzCups ?? 0).toLocaleString()}
              </div>
            )}
          </div>
        </div>

        {/* Interactive Cup-Product Multiplication Matrix */}
        <div className="ring-subpanel">
          <div className="viz-head" style={{ marginBottom: '0.6rem' }}>
            <h4 className="ring-subpanel-title" style={{ margin: 0 }}>
              Interactive Cup-Product Matrix (eᵢ ⌣ eⱼ over ℚ)
            </h4>
            {ringData && (
              <div className="les-controls">
                <label className="viz-inline-ctrl">
                  <span>p₁</span>
                  <select className="mono-select" value={cupP1} onChange={(e) => { setCupP1(Number(e.target.value)); setSelectedCell(null); }}>
                    {selected.betti.map((cnt, deg) => cnt > 0 && (
                      <option key={deg} value={deg}>{deg} (dim {cnt})</option>
                    ))}
                  </select>
                </label>
                <label className="viz-inline-ctrl">
                  <span>p₂</span>
                  <select className="mono-select" value={cupP2} onChange={(e) => { setCupP2(Number(e.target.value)); setSelectedCell(null); }}>
                    {selected.betti.map((cnt, deg) => cnt > 0 && (
                      <option key={deg} value={deg}>{deg} (dim {cnt})</option>
                    ))}
                  </select>
                </label>
              </div>
            )}
          </div>

          {!selected.hasRingFile && (
            <p className="viz-readout">
              Full per-pair cup table JSON is emitted for graphs with <code>total ≤ 1,000</code> (95 files, 12.76 MB budget). Select a graph tagged <strong>Cup JSON</strong> (or any spotlight above) to explore exact multiplication tables!
            </p>
          )}
          {selected.hasRingFile && ringLoading && <p className="viz-readout">Loading {selected.id}.json…</p>}
          {selected.hasRingFile && ringError && <p className="viz-readout" style={{ color: 'var(--mono-alert)' }}>Failed to load ring JSON: {ringError}</p>}

          {selected.hasRingFile && ringData && cupSlice && (
            <>
              {(cupSlice.rowsTrunc || cupSlice.colsTrunc) && (
                <p className="viz-readout" style={{ marginBottom: '0.45rem' }}>
                  Showing first 16×16 slice of {cupSlice.totalRows}×{cupSlice.totalCols} classes in degree ({cupP1}, {cupP2}).
                </p>
              )}
              <div className="ring-cup-table-wrap">
                <table className="ring-cup-table">
                  <thead>
                    <tr>
                      <th>eᵢ ⌣ eⱼ</th>
                      {cupSlice.cols.map((cb) => (
                        <th key={cb.i}>e{cb.i}</th>
                      ))}
                    </tr>
                  </thead>
                  <tbody>
                    {cupSlice.rows.map((rb) => (
                      <tr key={rb.i}>
                        <th>e{rb.i}</th>
                        {cupSlice.cols.map((cb) => {
                          const terms = cupSlice.pairMap.get(`${rb.i},${cb.i}`);
                          const isActive = selectedCell && selectedCell[0] === rb.i && selectedCell[1] === cb.i;
                          return (
                            <td
                              key={cb.i}
                              className={terms ? `ring-cup-cell-nz ${isActive ? 'ring-cup-cell-active' : ''}` : ''}
                              onClick={() => terms && setSelectedCell([rb.i, cb.i])}
                            >
                              {terms ? (terms.length === 1 ? `${terms[0][1] === '1' ? '' : terms[0][1] === '-1' ? '−' : terms[0][1]}e${terms[0][0]}` : `${terms.length} terms`) : '0'}
                            </td>
                          );
                        })}
                      </tr>
                    ))}
                  </tbody>
                </table>
              </div>

              <div className="ring-class-inspector" style={{ marginTop: '0.65rem' }}>
                {selectedCell ? (() => {
                  const [i, j] = selectedCell;
                  const bi = cupSlice.basisByI.get(i);
                  const bj = cupSlice.basisByI.get(j);
                  const terms = cupSlice.pairMap.get(`${i},${j}`) ?? [];
                  const rhs = terms.map(([k, c], idx) => {
                    const sign = c.startsWith('-') ? `− ${c.slice(1)}` : idx === 0 ? c : `+ ${c}`;
                    return `${sign === '1' ? '' : sign === '− 1' ? '− ' : sign === '+ 1' ? '+ ' : `${sign}·`}e${k}`;
                  }).join(' ');
                  return (
                    <>
                      <div><strong>e{i} ⌣ e{j} = {rhs || '0'}</strong></div>
                      <div>e{i} (p={bi?.p}, w={bi?.w}): {formatRep(bi, ringData.n, ringData.edges)}</div>
                      <div>e{j} (p={bj?.p}, w={bj?.w}): {formatRep(bj, ringData.n, ringData.edges)}</div>
                      {terms.map(([k, c]) => (
                        <div key={k} style={{ color: 'var(--mono-ink-muted)' }}>
                          → coeff {c} on e{k}: {formatRep(cupSlice.basisByI.get(k), ringData.n, ringData.edges)}
                        </div>
                      ))}
                    </>
                  );
                })() : (
                  <div>Click any highlighted nonzero cell above to inspect its exact ℚ structure constants and exterior-monomial representatives.</div>
                )}
              </div>
            </>
          )}
        </div>
      </section>
    </div>
  );
}
