import React, { useMemo, useState } from 'react';
import repoStats from '../data/repoStats.json';

interface ModuleNode {
  id: string;
  label: string;
  tier: 'ForMathlib' | 'DaniMainkar Core' | 'Major Suites' | 'Compute';
  file: string;
  deps: string[];
  summary: string;
  keyDecls: string;
  submodules?: string[];
}

const MODULES: ModuleNode[] = [
  {
    id: 'cohom-basic',
    label: 'Cohomology/Basic',
    tier: 'ForMathlib',
    file: 'ForMathlib/Algebra/Lie/Cohomology/Basic.lean',
    deps: [],
    summary: 'Arbitrary-degree alternating cochains, contraction ι_x, Lie derivative L_x, and differential d_n.',
    keyDecls: 'removeTwo, cochain, interiorProduct, lieDeriv, ceDifferential',
  },
  {
    id: 'cohom-low',
    label: 'Cohomology/LowDegree',
    tier: 'ForMathlib',
    file: 'ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean',
    deps: ['cohom-basic'],
    summary: 'Term-for-term compatibility with Mathlib.Algebra.Lie.Cochain (d₁₂, d₂₃).',
    keyDecls: 'cochainZeroEquiv, cochainOneEquiv, cochainTwoEquiv, ceDifferential_two_eq_d₂₃',
  },
  {
    id: 'cohom-cartan',
    label: 'Cohomology/CartanMagic',
    tier: 'ForMathlib',
    file: 'ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean',
    deps: ['cohom-basic'],
    summary: 'Cartan magic formula, inductive d² = 0, ModuleCat complex, ceCohomology, pullback functoriality.',
    keyDecls: 'interiorProduct_ceDifferential_succ, ceDifferential_comp_ceDifferential, ceCohomology',
  },
  {
    id: 'cohom-dixmier',
    label: 'Cohomology/Dixmier',
    tier: 'ForMathlib',
    file: 'ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean',
    deps: ['cohom-cartan'],
    summary: 'Codimension-1 ideal short & long exact sequence with connecting map δ = L_X.',
    keyDecls: 'CodimOneSplitting, dixmierShortExact, dixmier_connecting_eq_lieDeriv',
  },
  {
    id: 'cohom-gysin',
    label: 'Cohomology/Gysin',
    tier: 'ForMathlib',
    file: 'ForMathlib/Algebra/Lie/Cohomology/Gysin.lean',
    deps: ['cohom-cartan'],
    summary: '1-dimensional central ideal short exact sequence linking to LieAlgebra.Extension.twoCocycleOf.',
    keyDecls: 'CentralLineSplitting, interiorProduct_ceDifferential_of_central, gysinShortExact',
  },
  {
    id: 'cohom-cup',
    label: 'Cohomology/CupProduct',
    tier: 'ForMathlib',
    file: 'ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean',
    deps: ['cohom-cartan'],
    summary: 'Factorial-free cup product via AlternatingMap.domCoprod over any CommRing R.',
    keyDecls: 'cupProduct, scalarCup, ceDifferential_cupProduct, scalarCup_comm, scalarCup_assoc',
  },
  {
    id: 'rank-cert',
    label: 'Matrix/RankCert',
    tier: 'ForMathlib',
    file: 'ForMathlib/LinearAlgebra/Matrix/RankCert.lean',
    deps: [],
    summary: 'Zero-extra-axiom kernel rank certification from D = LR and UDV = I_r.',
    keyDecls: 'Matrix.rank_eq_of_cert',
  },
  {
    id: 'dm-basic',
    label: 'DaniMainkar/Basic',
    tier: 'DaniMainkar Core',
    file: 'DaniMainkar/Basic.lean',
    deps: [],
    summary: 'OrderedEdge, DaniMainkar R G, LieRing/Algebra, 2-step nilpotency, basis, isoEquiv, lift.',
    keyDecls: 'OrderedEdge, DaniMainkar, lowerCentralSeries_two_eq_bot, isoEquiv, lift',
  },
  {
    id: 'dm-examples',
    label: 'DaniMainkar/Examples',
    tier: 'DaniMainkar Core',
    file: 'DaniMainkar/Examples.lean',
    deps: ['dm-basic'],
    summary: 'Standard graph families (P_n, K_n, C_n) and concrete algebras (P₃, K₃, C₄).',
    keyDecls: 'pathGraphAlg, completeGraphAlg, cycleGraphAlg, pathThree, completeThree, cycleFour',
  },
  {
    id: 'dm-grading',
    label: 'DaniMainkar/Grading',
    tier: 'DaniMainkar Core',
    file: 'DaniMainkar/Grading.lean',
    deps: ['dm-basic', 'cohom-basic'],
    summary: 'Weight bigrading C^{p,w} (vertices weight 1, edges weight 2) preserved by d.',
    keyDecls: 'genWeight, subsetWeight, weightCochain, ceDifferential_mem_weightCochain',
  },
  {
    id: 'dm-exact',
    label: 'DaniMainkar/ExactSeqs',
    tier: 'DaniMainkar Core',
    file: 'DaniMainkar/ExactSeqs.lean',
    deps: ['dm-basic', 'cohom-dixmier', 'cohom-gysin'],
    summary: 'Vertex-deletion (Dixmier) and edge-deletion (Gysin) specializations for L(G).',
    keyDecls: 'vertexDeletedSplitting, edgeCentralSplitting, quotEdgeEquiv',
  },
  {
    id: 'dm-essential',
    label: 'DaniMainkar/Essential',
    tier: 'DaniMainkar Core',
    file: 'DaniMainkar/Essential.lean',
    deps: ['dm-grading', 'cohom-cartan'],
    summary: 'Support subcomplexes, essential cohomology H•(G), ABGGLP Thm. 20, disjoint union, Euler char.',
    keyDecls: 'supportCochain, essentialCohomology, bettiNumber_eq_sum_essential, essentialPoincarePoly_sum',
  },
  {
    id: 'dm-lit',
    label: 'DaniMainkar/Literature',
    tier: 'Major Suites',
    file: 'DaniMainkar/Literature.lean',
    deps: ['dm-essential'],
    summary: 'Classical results (1954–2026): b₀/b₁/b₂/b₃, duality, symplectic + Hall witness, rigidity, stars Sₙ, AGGHK, solvable graphs, Tirao bound.',
    keyDecls: 'bettiNumber_{zero,one,two}, hasSymplecticForm_iff, iso_iff_lieEquiv, bettiNumber_starGraph, totalBetti_ge_tirao',
    submodules: [
      'Common',
      'LowDegreeWt',
      'LowDegree',
      'PoincareDuality',
      'Symplectic',
      'SymplecticHall',
      'RigidityDeriv',
      'Rigidity',
      'BooleanLattice',
      'StarBool',
      'StarEssential',
      'StarGraphs',
      'TiraoBound',
      'AGGHK',
      'ClassicalFamilies',
      'DisjointUnion',
      'DegreeThree',
      'GraphSolvable',
    ],
  },
  {
    id: 'dm-path',
    label: 'DaniMainkar/PathGraphs',
    tier: 'Major Suites',
    file: 'DaniMainkar/PathGraphs.lean',
    deps: ['dm-essential', 'dm-exact', 'dm-examples'],
    summary: '14 verified submodules proving Sections 3–6 of arXiv:2611.17014v2 plus Arocha & asymptotics over any [Field k].',
    keyDecls: 'pathEssBetti_eq_rec, pathEssPoincarePoly_explicit, pathPoincarePoly_explicit, pathBetti_unimodal, pathTotalBetti_eq_fib, totalBetti_ge_diam_fib',
    submodules: [
      'Defs',
      'Exterior',
      'Diff',
      'TopSplit',
      'Bridge',
      'Operators',
      'EssDixmier',
      'OperatorRelations',
      'OpDInjective',
      'EssRecursion',
      'EssPoly',
      'TotalPoly',
      'Arocha',
      'Asymptotics',
    ],
  },
  {
    id: 'comp-diff',
    label: 'Compute/DiffMatrix',
    tier: 'Compute',
    file: 'Compute/DiffMatrix.lean',
    deps: ['dm-grading', 'cohom-cartan', 'rank-cert'],
    summary: 'Sparse differential matrices (entries in {-1, 0, 1}) and exact finrank cohomology bridge.',
    keyDecls: 'ceDiffMatrix, dmDiffMatrix, ceDiffMatrix_toLin_eq, finrank_cohomology_eq',
  },
  {
    id: 'comp-rref',
    label: 'Compute/RREF',
    tier: 'Compute',
    file: 'Compute/RREF.lean',
    deps: [],
    summary: 'Computable Gauss–Jordan RREF over ℚ / ZMod p, rank certificate emission, Dixmier θ_X matrix.',
    keyDecls: 'rref, computeRankCert, bettiNumbers, poincarePoly, dixmierThetaMatrix',
  },
];

const TIERS: ModuleNode['tier'][] = [
  'ForMathlib',
  'DaniMainkar Core',
  'Major Suites',
  'Compute',
];

const GH_BASE = 'https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/';

export default function ModuleGraph() {
  const [selectedId, setSelectedId] = useState<string>('dm-path');

  const locMap = useMemo(() => {
    const map: Record<string, number> = {};
    for (const f of repoStats.files) {
      map[f.rel] = f.loc;
    }
    return map;
  }, []);

  const selected = useMemo(
    () => MODULES.find((m) => m.id === selectedId) ?? MODULES[0],
    [selectedId],
  );

  const downstreamIds = useMemo(
    () => new Set(MODULES.filter((m) => m.deps.includes(selected.id)).map((m) => m.id)),
    [selected],
  );

  const upstreamIds = useMemo(() => new Set(selected.deps), [selected]);

  return (
    <div className="not-content">
      <p className="mod-legend">
        Tap any module to highlight its{' '}
        <span className="mod-legend-up">upstream dependencies</span> and{' '}
        <span className="mod-legend-down">downstream dependents</span>. All{' '}
        {repoStats.topLevelModules} top-level modules ({repoStats.totalModules} Lean modules,{' '}
        {repoStats.verifiedDeclarations.toLocaleString()} verified declarations) compile with zero{' '}
        <code>sorry</code>.
      </p>

      <div className="mod-tiers">
        {TIERS.map((tier) => (
          <div key={tier} className="mod-tier-card">
            <div className="mod-tier-title">{tier}</div>
            <div className="mod-node-list">
              {MODULES.filter((m) => m.tier === tier).map((m) => {
                const cls =
                  m.id === selected.id
                    ? 'mod-node selected'
                    : upstreamIds.has(m.id)
                      ? 'mod-node upstream'
                      : downstreamIds.has(m.id)
                        ? 'mod-node downstream'
                        : 'mod-node';
                return (
                  <button
                    key={m.id}
                    type="button"
                    className={cls}
                    onClick={() => setSelectedId(m.id)}
                  >
                    {m.label}
                  </button>
                );
              })}
            </div>
          </div>
        ))}
      </div>

      <div className="mod-detail">
        <div className="mod-detail-head">
          <h3 className="mod-detail-title">{selected.label}.lean</h3>
          <div className="mod-detail-meta">
            <span className="mono-badge mono-badge-muted">
              {locMap[selected.file] ?? '—'} LOC
            </span>
            {selected.submodules && (
              <span className="mono-badge mono-badge-verified">
                {selected.submodules.length} submodules
              </span>
            )}
            <a
              href={`${GH_BASE}${selected.file}`}
              target="_blank"
              rel="noopener noreferrer"
              className="mono-thm-src"
            >
              Open on GitHub ↗
            </a>
          </div>
        </div>
        <p className="mod-detail-summary">{selected.summary}</p>
        <div className="mod-detail-decls">
          <strong>Key decls:</strong> {selected.keyDecls}
        </div>
        {selected.submodules && (
          <div className="mod-detail-subs">
            {selected.submodules.map((sub) => (
              <span key={sub} className="mono-badge mono-badge-muted">
                {sub}.lean
              </span>
            ))}
          </div>
        )}
      </div>
    </div>
  );
}
