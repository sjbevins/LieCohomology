import React, { useMemo, useState } from 'react';

type LitStatus = 'verified' | 'partial' | 'roadmap' | 'adjacent';
type LitTopic = 'core' | 'dm' | 'hypergraph' | 'families' | 'rigidity' | 'recent2026';

interface LitRow {
  id: string;
  year: string;
  authors: string;
  title: string;
  venue: string;
  arxiv?: string;
  topic: LitTopic;
  status: LitStatus;
  leanTarget: string;
  keyResults: string | React.ReactNode;
  notes?: string;
}

const LITERATURE_MATRIX: LitRow[] = [
  {
    id: 'nomizu-1954',
    year: '1954',
    authors: 'K. Nomizu',
    title: 'On the cohomology of compact homogeneous spaces of nilpotent Lie groups',
    venue: 'Ann. of Math. 59, 531–538',
    topic: 'core',
    status: 'adjacent',
    leanTarget: 'Background motivation',
    keyResults: (
      <>
        H<sup>•</sup><sub>dR</sub>(N) ≅ H<sup>•</sup><sub>CE</sub>(𝔤) for compact nilmanifolds N = Γ\G
      </>
    ),
    notes: 'Connects smooth nilmanifold topology to algebraic Chevalley–Eilenberg cohomology.',
  },
  {
    id: 'dixmier-1955',
    year: '1955',
    authors: 'J. Dixmier',
    title: 'Cohomologie des algèbres de Lie nilpotentes',
    venue: 'Acta Sci. Math. 16, 246–250',
    topic: 'core',
    status: 'verified',
    leanTarget: 'ForMathlib/Dixmier.lean · DixmierBounds.lean',
    keyResults: 'Codimension-1 ideal LES with δ = Lₓ; nilpotent Betti bounds bₚ ≥ 2',
  },
  {
    id: 'kostant-1961',
    year: '1961',
    authors: 'B. Kostant',
    title: 'Lie algebra cohomology and the generalized Borel–Weil theorem',
    venue: 'Ann. of Math. 74, 329–387',
    topic: 'core',
    status: 'roadmap',
    leanTarget: 'Phase 3 (representation-theoretic core)',
    keyResults: 'H•(𝔲) decomposition via Weyl group; foundation for free 2-step nilpotent algebras',
  },
  {
    id: 'arocha-1984',
    year: '1984',
    authors: 'J. L. Arocha',
    title: 'Properties of the independence polynomial of a graph',
    venue: 'Cienc. Mat. (Havana) 5(3), 103–110',
    topic: 'families',
    status: 'verified',
    leanTarget: 'PathGraphs/Arocha.lean',
    keyResults: 'sₖ(Pₙ) = C(n−k+1, k); independent-set run decomposition of bₙ(x)',
  },
  {
    id: 'sigg-1996',
    year: '1996',
    authors: 'S. Sigg',
    title: 'Laplacian and homology of free two-step nilpotent Lie algebras',
    venue: 'J. Algebra 185(1), 144–161',
    topic: 'families',
    status: 'roadmap',
    leanTarget: 'Phase 3 (Kₙ exact Betti formula)',
    keyResults: 'Complete GLₙ-module homology of L(Kₙ) for every n',
  },
  {
    id: 'acj-1997',
    year: '1997',
    authors: 'Armstrong, Cairns, Jessup',
    title: 'Explicit Betti numbers for a family of nilpotent Lie algebras',
    venue: 'Proc. AMS 125(2), 381–385',
    topic: 'families',
    status: 'verified',
    leanTarget: 'Literature/StarGraphs.lean · StarBool.lean',
    keyResults: 'Complete Betti numbers & total C(2n+2, n+1) for star graphs Sₙ = K₁,ₙ',
  },
  {
    id: 'tirao-2000',
    year: '2000',
    authors: 'P. Tirao',
    title: 'A refinement of the toral rank conjecture for 2-step nilpotent Lie algebras',
    venue: 'Proc. AMS 128(10), 2875–2878',
    topic: 'core',
    status: 'verified',
    leanTarget: 'ForMathlib/TiraoGeneral.lean · Literature/TiraoBound.lean',
    keyResults: 'b(𝔤, 1) ≥ 2^(dim(𝔤/[𝔤,𝔤]) + ⌊dim([𝔤,𝔤])/2⌋) (TRC verified for all 2-step Lie algebras)',
  },
  {
    id: 'dm-2005',
    year: '2005',
    authors: 'S. G. Dani, M. G. Mainkar',
    title: 'Anosov automorphisms on compact nilmanifolds associated with graphs',
    venue: 'Trans. AMS 357(6), 2235–2251',
    topic: 'dm',
    status: 'verified',
    leanTarget: 'DaniMainkar/Basic.lean · Grading.lean',
    keyResults: 'Graph Lie algebra L(G), bracket structure, weight bigrading (p, w)',
  },
  {
    id: 'pt-2009',
    year: '2009',
    authors: 'H. Pouseele, P. Tirao',
    title: 'Compact symplectic nilmanifolds associated with graphs',
    venue: 'JPAA 213(9), 1788–1794',
    topic: 'dm',
    status: 'verified',
    leanTarget: 'Literature/Symplectic.lean · LowDegree.lean',
    keyResults: 'SDR / Hall symplectic characterization; exact b₁ = n and b₂ formula over any field',
  },
  {
    id: 'mainkar-2015',
    year: '2015',
    authors: 'M. Mainkar',
    title: 'Graphs and two-step nilpotent Lie algebras',
    venue: 'Groups Geom. Dyn. 9, 55–65',
    topic: 'rigidity',
    status: 'verified',
    leanTarget: 'Literature/Rigidity.lean · RigidityDeriv.lean',
    keyResults: 'G ≅ H ⇔ L(G) ≅ L(H) over every field k (via derivation twin-class blocks)',
  },
  {
    id: 'ab-2024',
    year: '2024',
    authors: 'M. Aldi, S. Bevins',
    title: '2-step nilpotent L∞-algebras and hypergraphs',
    venue: 'JPAA 228(6), 107593',
    arxiv: '2212.13608',
    topic: 'hypergraph',
    status: 'verified',
    leanTarget: 'Hypergraph/ (18 files, 10,345 LOC)',
    keyResults: 'Thm. 7 rigidity, Thm. 13 SDR symplectic + Ex. 9, Lem. 13 LES, Thm. 16 finite-dim, corrected Prop. 28 (Erratum #3)',
  },
  {
    id: 'abgglp-2025',
    year: '2025',
    authors: 'Aldi, Butler, Gardiner, Grandini, Lichtenwalner, Pan',
    title: 'On the cohomology of Lie algebras associated with graphs',
    venue: 'JPAA 229(1), 107838',
    arxiv: '2402.14188',
    topic: 'dm',
    status: 'verified',
    leanTarget: 'Essential.lean · DegreeThree.lean · DisjointUnion.lean',
    keyResults: 'Def. 15 essential cohomology, Thm. 20 induced-subgraph decomposition, b₃ formula & table',
  },
  {
    id: 'agghk-2026a',
    year: '2026a',
    authors: 'Aldi, Gabrielsen, Grandini, Harris, Kelley',
    title: 'An efficiently computable lower bound for the independence number of hypergraphs',
    venue: 'Ars Combin. 169, 3–18',
    topic: 'hypergraph',
    status: 'partial',
    leanTarget: 'Literature/AGGHKBase.lean · AGGHK.lean',
    keyResults: 'Spectral/algebraic lower bounds on hypergraph independence numbers α(H)',
  },
  {
    id: 'agghk-2026b',
    year: '2026b',
    authors: 'Aldi, Gabrielsen, Grandini, Harris, Kelley',
    title: 'Independence polynomials of 2-step nilpotent Lie algebras',
    venue: 'JPAA 230(7), 108169',
    arxiv: '2504.19836',
    topic: 'dm',
    status: 'verified',
    leanTarget: 'AGGHKBase.lean · AGGHK.lean · AGGHKBounds.lean',
    keyResults: 'I(G, x) equality, Prop. 20(1)–(2) Lie independence bounds, Thm. 27 & Cor. 28 real upper bounds',
  },
  {
    id: 'btv-2026',
    year: 'Apr 2026',
    authors: 'Barrionuevo, Tirao, Vera',
    title: 'Cohomology / geometry of nilpotent Lie algebras (arXiv:2604.24638v1)',
    venue: 'Preprint',
    arxiv: '2604.24638',
    topic: 'recent2026',
    status: 'roadmap',
    leanTarget: 'Track B / literature audit pending',
    keyResults: 'Recent 2026 Lie-algebraic / nilmanifold results under active Track B verification',
  },
  {
    id: 'mizoguchi-2026',
    year: 'Oct 2026',
    authors: 'Mizoguchi',
    title: 'Nilpotent / graph Lie algebra cohomology (arXiv:2610.25883v1)',
    venue: 'Preprint',
    arxiv: '2610.25883',
    topic: 'recent2026',
    status: 'roadmap',
    leanTarget: 'Track B / literature audit pending',
    keyResults: 'Recent October 2026 contribution audited for overlap with Dani–Mainkar cohomology',
  },
  {
    id: 'paths-2026',
    year: 'Nov 2026',
    authors: 'Aldi, Bevins, Chatzitheodoridis, Da Silva, Frias, Mejía Gómez',
    title: 'Poincaré polynomials of nilmanifolds associated with path graphs',
    venue: 'Preprint (v2)',
    arxiv: '2611.17014',
    topic: 'families',
    status: 'verified',
    leanTarget: 'PathGraphs/ (15 files, 17/17 theorems)',
    keyResults: 'Coupled (p,q,r,t) recursion, explicit βₙ/bₙ, unimodality, 2ⁿ⁻¹Fₙ₊₂, diam bound, Thm. 6.4 saddle-point',
  },
  {
    id: 'agr-2026',
    year: 'Dec 2026',
    authors: 'Aldi, Gharibian, Rudolph',
    title: 'QSAT dictionary & basic cohomology of 2-step nilpotent Lie algebras (arXiv:2612.20269v1)',
    venue: 'Preprint',
    arxiv: '2612.20269',
    topic: 'recent2026',
    status: 'verified',
    leanTarget: 'Literature/QSATDictionary.lean',
    keyResults: 'QsatLieAlg, clique-union quotient, basic cohomology dual ≅ satisfying space, nontrivial iff satisfiable',
  },
  {
    id: 'menet-2026a',
    year: 'Dec 2026',
    authors: 'Menet',
    title: 'Invariant symmetric forms & threshold graphs (arXiv:2612.26226v2)',
    venue: 'Preprint (v2)',
    arxiv: '2612.26226',
    topic: 'recent2026',
    status: 'verified',
    leanTarget: 'Literature/VicinalAdjoint.lean',
    keyResults: 'Vicinal preorder threshold char., dim InvSym = C(|V|+1, 2) + t(G), Cartan–Koszul clique-free test',
  },
  {
    id: 'menet-2026b',
    year: 'Dec 2026',
    authors: 'Menet',
    title: 'Weight −3 adjoint cocycles & HL² of graph Lie algebras (arXiv:2612.33761v1)',
    venue: 'Preprint',
    arxiv: '2612.33761',
    topic: 'recent2026',
    status: 'verified',
    leanTarget: 'Literature/VicinalAdjoint.lean',
    keyResults: 'weightNeg3AdjointCocycle_eq_zero; HL²(𝔫_G, k) = |V|² + |E| + ∑ C(deg v, 2) tracked in catalog',
  },
  {
    id: 'hmp-2026',
    year: 'Dec 2026',
    authors: 'Hanlon, Moon, Park',
    title: 'Granularity of graph Lie algebra cohomology (arXiv:2612.37901v1)',
    venue: 'Preprint',
    arxiv: '2612.37901',
    topic: 'recent2026',
    status: 'partial',
    leanTarget: 'MultidegreeGranular.lean · MultidegreeStar.lean',
    keyResults: 'IsGranular & star granularity verified ([CharZero k₀]); C₃–C₉ verified granular in Track A (spider/path deferred)',
  },
];

const STATUS_META: Record<LitStatus, { label: string; cls: string }> = {
  verified: { label: '✓ Verified', cls: 'mono-badge-verified' },
  partial: { label: '◐ Partial', cls: 'mono-badge-accent' },
  roadmap: { label: '◎ Roadmap', cls: 'mono-badge-planned' },
  adjacent: { label: '○ Context', cls: 'mono-badge-muted' },
};

const TOPIC_LABELS: Record<LitTopic | 'all', string> = {
  all: 'All topics',
  core: 'Core CE',
  dm: 'Dani–Mainkar',
  hypergraph: 'Hypergraphs',
  families: 'Graph Families',
  rigidity: 'Rigidity',
  recent2026: '2026 Preprints',
};

export default function LiteratureCoverageMatrix() {
  const [query, setQuery] = useState('');
  const [statusFilter, setStatusFilter] = useState<LitStatus | 'all'>('all');
  const [topicFilter, setTopicFilter] = useState<LitTopic | 'all'>('all');

  const counts = useMemo(() => {
    const out = { verified: 0, partial: 0, roadmap: 0, adjacent: 0 };
    for (const r of LITERATURE_MATRIX) out[r.status]++;
    return out;
  }, []);

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    return LITERATURE_MATRIX.filter((row) => {
      if (statusFilter !== 'all' && row.status !== statusFilter) return false;
      if (topicFilter !== 'all' && row.topic !== topicFilter) return false;
      if (!q) return true;
      const krText = typeof row.keyResults === 'string' ? row.keyResults : 'H_dR(N) = H_CE(g) compact nilmanifolds Gamma\\G';
      const hay = `${row.year} ${row.authors} ${row.title} ${row.venue} ${row.arxiv ?? ''} ${row.leanTarget} ${krText}`.toLowerCase();
      return hay.includes(q);
    });
  }, [query, statusFilter, topicFilter]);

  return (
    <div className="lit-matrix not-content">
      <div className="lit-summary-strip">
        <div className="lit-sum-card">
          <div className="lit-sum-num">{LITERATURE_MATRIX.length}</div>
          <div className="lit-sum-lbl">Total papers (1954–2026)</div>
        </div>
        <div className="lit-sum-card lit-sum-verified">
          <div className="lit-sum-num">{counts.verified}</div>
          <div className="lit-sum-lbl">Verified in Lean 4</div>
        </div>
        <div className="lit-sum-card">
          <div className="lit-sum-num">{counts.partial}</div>
          <div className="lit-sum-lbl">Partially formalized</div>
        </div>
        <div className="lit-sum-card">
          <div className="lit-sum-num">{counts.roadmap + counts.adjacent}</div>
          <div className="lit-sum-lbl">Roadmap / 2026 survey</div>
        </div>
      </div>

      <div className="mono-toolbar">
        <div className="mono-toolbar-row">
          <input
            type="search"
            className="mono-search"
            placeholder="Filter author, arXiv, Lean…"
            value={query}
            onChange={(e) => setQuery(e.target.value)}
            aria-label="Filter literature coverage matrix"
          />
          <select
            className="mono-select"
            value={statusFilter}
            onChange={(e) => setStatusFilter(e.target.value as LitStatus | 'all')}
            aria-label="Filter by status"
          >
            <option value="all">All statuses</option>
            <option value="verified">Verified in Lean</option>
            <option value="partial">Partial</option>
            <option value="roadmap">Open / Roadmap</option>
            <option value="adjacent">Context / Adjacent</option>
          </select>
        </div>
        <div className="mono-pills" role="group" aria-label="Filter by topic">
          {(Object.keys(TOPIC_LABELS) as (LitTopic | 'all')[]).map((t) => (
            <button
              key={t}
              type="button"
              className={`mono-pill ${topicFilter === t ? 'active' : ''}`}
              onClick={() => setTopicFilter(t)}
            >
              {TOPIC_LABELS[t]}
            </button>
          ))}
        </div>
      </div>

      <p className="mono-toolbar-meta">
        Showing <strong>{filtered.length}</strong> of {LITERATURE_MATRIX.length} papers · Cutoff: December 31, 2026
      </p>

      <div className="lit-card-list">
        {filtered.map((row) => {
          const sm = STATUS_META[row.status];
          return (
            <article key={`card-${row.id}`} className="lit-mobile-card">
              <div className="lit-paper-top">
                <span className="lit-year">{row.year}</span>
                <span className={`mono-badge ${sm.cls}`}>{sm.label}</span>
              </div>
              <div className="lit-authors">{row.authors}</div>
              <div className="lit-title-cell">{row.title}</div>
              <div className="lit-results" style={{ marginTop: '0.35rem' }}>{row.keyResults}</div>
              {row.notes && <div className="lit-note">{row.notes}</div>}
              <div className="lit-card-foot">
                <code className="atlas-table-code">{row.leanTarget}</code>
                {row.arxiv && (
                  <a
                    className="lit-arxiv"
                    href={`https://arxiv.org/abs/${row.arxiv}`}
                    target="_blank"
                    rel="noopener noreferrer"
                  >
                    arXiv:{row.arxiv} ↗
                  </a>
                )}
              </div>
            </article>
          );
        })}
      </div>

      <div className="viz-swipe-hint" aria-hidden="true">Swipe table →</div>
      <div className="atlas-table-wrap lit-desktop-table">
        <table className="atlas-table lit-table">
          <colgroup>
            <col className="lit-col-paper" />
            <col className="lit-col-status" />
            <col className="lit-col-results" />
            <col className="lit-col-lean" />
          </colgroup>
          <thead>
            <tr>
              <th className="sticky-col">Year &amp; Paper</th>
              <th>Status</th>
              <th>Key Results &amp; Scope</th>
              <th>Lean 4 Target / Track</th>
            </tr>
          </thead>
          <tbody>
            {filtered.map((row) => {
              const sm = STATUS_META[row.status];
              return (
                <tr key={row.id}>
                  <td className="sticky-col lit-cell-paper">
                    <div className="lit-paper-top">
                      <span className="lit-year">{row.year}</span>
                      {row.arxiv && (
                        <a
                          className="lit-arxiv"
                          href={`https://arxiv.org/abs/${row.arxiv}`}
                          target="_blank"
                          rel="noopener noreferrer"
                        >
                          {row.arxiv} ↗
                        </a>
                      )}
                    </div>
                    <div className="lit-authors">{row.authors}</div>
                    <div className="lit-title-cell">{row.title}</div>
                  </td>
                  <td>
                    <span className={`mono-badge ${sm.cls}`}>{sm.label}</span>
                  </td>
                  <td className="lit-cell-wrap">
                    <div className="lit-results">{row.keyResults}</div>
                    {row.notes && <div className="lit-note">{row.notes}</div>}
                  </td>
                  <td className="lit-cell-wrap">
                    <code className="atlas-table-code">{row.leanTarget}</code>
                  </td>
                </tr>
              );
            })}
            {filtered.length === 0 && (
              <tr>
                <td colSpan={4} style={{ textAlign: 'center', padding: '1.8rem', color: 'var(--mono-ink-muted)' }}>
                  No papers match your current filter.
                </td>
              </tr>
            )}
          </tbody>
        </table>
      </div>
    </div>
  );
}
