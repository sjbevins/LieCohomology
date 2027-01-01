import React, { useState } from 'react';

type Variant = 'dixmier-p3' | 'gysin-p3' | 'gysin-p2' | 'hypergraph-vertex';

interface Props {
  variant: Variant;
}

interface SequenceNode {
  id: string;
  label: string;
  sublabel: string;
  dim?: number;
  highlight?: boolean;
  detail: string;
}

interface SequenceArrow {
  label: string;
  rank?: number;
  dashed?: boolean;
  connecting?: boolean;
}

const SUB_MAP: Record<string, string> = {
  '0': '₀', '1': '₁', '2': '₂', '3': '₃', '4': '₄', '5': '₅', '6': '₆', '7': '₇', '8': '₈', '9': '₉',
  '-': '₋', '−': '₋', '+': '₊', 'p': 'ₚ', 'k': 'ₖ', 'v': 'ᵥ', 'n': 'ₙ',
};
const SUP_MAP: Record<string, string> = {
  '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹',
  '-': '⁻', '−': '⁻', '+': '⁺', 'p': 'ᵖ',
};
const toSub = (v: string | number) => String(v).split('').map((c) => SUB_MAP[c] ?? c).join('');
const toSup = (v: string | number) => String(v).split('').map((c) => SUP_MAP[c] ?? c).join('');

export default function ExactSequenceDiagram({ variant }: Props) {
  const [p, setP] = useState(variant === 'hypergraph-vertex' ? 2 : 2);
  const [singletonMode, setSingletonMode] = useState(false);
  const [selectedId, setSelectedId] = useState<string>('target');

  const cfg = (() => {
    if (variant === 'dixmier-p3') {
      const bI = [1, 3, 4, 3, 1, 0, 0];
      const bL = [1, 3, 6, 6, 3, 1, 0];
      const r = [0, 1, 0, 1, 0, 0, 0]; // rank(delta_p : H^p(I) -> H^p(I))
      const maxP = 5;
      const deg = Math.min(Math.max(0, p), maxP);
      const getI = (d: number) => (d >= 0 && d < bI.length ? bI[d] : 0);
      const getR = (d: number) => (d >= 0 && d < r.length ? r[d] : 0);
      const cokerPrev = getI(deg - 1) - getR(deg - 1);
      const kerCur = getI(deg) - getR(deg);
      const nodes: SequenceNode[] = [
        {
          id: 'prev-src',
          label: `H${toSup(deg - 1)}(I)`,
          sublabel: `dim ${getI(deg - 1)}`,
          dim: getI(deg - 1),
          detail: `Ideal I = span(x₁, x₂, x₁₂, x₂₃) ≅ L(P₂) ⊕ ℚx₂₃. In degree p − 1 = ${deg - 1}, dim H${toSup(deg - 1)}(I) = ${getI(deg - 1)}.`,
        },
        {
          id: 'prev-dst',
          label: `H${toSup(deg - 1)}(I)`,
          sublabel: `coker = ${cokerPrev}`,
          dim: getI(deg - 1),
          detail: `Cokernel of δ${toSub(deg - 1)} = Lₓ₃ has dimension ${getI(deg - 1)} − ${getR(deg - 1)} = ${cokerPrev}. It injects into H${toSup(deg)}(P₃) via x₃* ∧.`,
        },
        {
          id: 'target',
          label: `H${toSup(deg)}(P₃)`,
          sublabel: `dim ${bL[deg]}`,
          dim: bL[deg],
          highlight: true,
          detail: `Exactness gives dim H${toSup(deg)}(P₃) = coker(δ${toSub(deg - 1)}) + ker(δ${toSub(deg)}) = ${cokerPrev} + ${kerCur} = ${bL[deg]}.`,
        },
        {
          id: 'cur-src',
          label: `H${toSup(deg)}(I)`,
          sublabel: `ker = ${kerCur}`,
          dim: getI(deg),
          detail: `Restriction r : H${toSup(deg)}(P₃) → H${toSup(deg)}(I) maps onto ker(δ${toSub(deg)}), of dimension ${getI(deg)} − ${getR(deg)} = ${kerCur}.`,
        },
        {
          id: 'cur-dst',
          label: `H${toSup(deg)}(I)`,
          sublabel: `dim ${getI(deg)}`,
          dim: getI(deg),
          detail: `Target of δ${toSub(deg)} = Lₓ₃ : H${toSup(deg)}(I) → H${toSup(deg)}(I), which has rank ${getR(deg)}.`,
        },
      ];
      const arrows: SequenceArrow[] = [
        { label: `δ = Lₓ₃ (r=${getR(deg - 1)})`, rank: getR(deg - 1), connecting: true },
        { label: 'x₃* ∧', dashed: false },
        { label: 'res r', dashed: false },
        { label: `δ = Lₓ₃ (r=${getR(deg)})`, rank: getR(deg), connecting: true },
      ];
      return {
        kicker: 'Dixmier Long Exact Sequence · Vertex Peeling',
        title: 'Peeling vertex 3 from P₃ (δ = Lₓ₃)',
        citation: 'Dixmier (1955) · ForMathlib/Dixmier.lean',
        maxP,
        deg,
        nodes,
        arrows,
        equation: `b${toSub(deg)}(P₃) = coker(δ${toSub(deg - 1)}) + ker(δ${toSub(deg)}) = ${cokerPrev} + ${kerCur} = ${bL[deg]}`,
        extraNote:
          deg === 2
            ? 'Key witness: [x₂₃* x₁*] ∈ ker(δ₂) because x₂* x₁* = Q(−x₁₂*) is exact — generating the triple Massey product C₃([x₁*]) = [x₃* x₁₂* + x₂₃* x₁*] ∈ H²(P₃).'
            : deg === 1
              ? 'δ₁ sends [x₂₃*] ↦ [x₂*] (rank 1), eliminating the central edge dual from H¹(P₃).'
              : undefined,
      };
    }

    if (variant === 'gysin-p3' || variant === 'gysin-p2') {
      const isP3 = variant === 'gysin-p3';
      const bQ = isP3 ? [1, 3, 4, 3, 1, 0, 0] : [1, 2, 1, 0, 0];
      const bL = isP3 ? [1, 3, 6, 6, 3, 1, 0] : [1, 2, 2, 1, 0];
      const r = isP3 ? [1, 0, 1, 0, 0, 0, 0] : [1, 0, 0, 0, 0];
      const maxP = isP3 ? 5 : 3;
      const deg = Math.min(Math.max(0, p), maxP);
      const getQ = (d: number) => (d >= 0 && d < bQ.length ? bQ[d] : 0);
      const getR = (d: number) => (d >= 0 && d < r.length ? r[d] : 0);
      const qName = isP3 ? 'P₂+K₁' : '2K₁';
      const lName = isP3 ? 'P₃' : 'P₂';
      const edgeName = isP3 ? 'x₂₃' : 'x₁₂';
      const edgeSub = isP3 ? '₂₃' : '₁₂';
      const omega = isP3 ? 'x₂* x₃*' : 'x₁* x₂*';
      const coker = getQ(deg) - getR(deg - 2);
      const ker = getQ(deg - 1) - getR(deg - 1);
      const nodes: SequenceNode[] = [
        {
          id: 'prev-src',
          label: `H${toSup(deg - 2)}(${qName})`,
          sublabel: `dim ${getQ(deg - 2)}`,
          detail: `Quotient algebra L(${qName}) obtained by killing the central basis element ${edgeName}.`,
        },
        {
          id: 'prev-dst',
          label: `H${toSup(deg)}(${qName})`,
          sublabel: `coker = ${coker}`,
          detail: `Image of π* has dimension dim H${toSup(deg)}(${qName}) − rank(−⌣[${omega}]) = ${getQ(deg)} − ${getR(deg - 2)} = ${coker}.`,
        },
        {
          id: 'target',
          label: `H${toSup(deg)}(${lName})`,
          sublabel: `dim ${bL[deg]}`,
          highlight: true,
          detail: `Exactness gives b${toSub(deg)}(${lName}) = coker(δ${toSub(deg - 2)}) + ker(δ${toSub(deg - 1)}) = ${coker} + ${ker} = ${bL[deg]}.`,
        },
        {
          id: 'cur-src',
          label: `H${toSup(deg - 1)}(${qName})`,
          sublabel: `ker = ${ker}`,
          detail: `Contraction ι${edgeSub} maps H${toSup(deg)}(${lName}) onto ker(δ${toSub(deg - 1)}), of dimension ${getQ(deg - 1)} − ${getR(deg - 1)} = ${ker}.`,
        },
        {
          id: 'cur-dst',
          label: `H${toSup(deg + 1)}(${qName})`,
          sublabel: `dim ${getQ(deg + 1)}`,
          detail: `Target of the Euler-class cup map δ${toSub(deg - 1)}([β]) = −[β ⌣ ${omega}], rank ${getR(deg - 1)}.`,
        },
      ];
      const arrows: SequenceArrow[] = [
        { label: `−⌣ω (r=${getR(deg - 2)})`, connecting: true },
        { label: 'π*', dashed: false },
        { label: `ι${edgeSub}`, dashed: false },
        { label: `−⌣ω (r=${getR(deg - 1)})`, connecting: true },
      ];
      return {
        kicker: 'Gysin Long Exact Sequence · Central Edge Deletion',
        title: `Deleting edge ${isP3 ? '{2, 3} from P₃' : '{1, 2} from Heisenberg P₂'} (ω = ${omega})`,
        citation: 'Gysin / ForMathlib/GysinCup.lean',
        maxP,
        deg,
        nodes,
        arrows,
        equation: `b${toSub(deg)}(${lName}) = coker(δ${toSub(deg - 2)}) + ker(δ${toSub(deg - 1)}) = ${coker} + ${ker} = ${bL[deg]}`,
        extraNote:
          !isP3 && deg === 1
            ? 'In Heisenberg P₂, δ₀([1]) = −[x₁* x₂*] kills the 2-cocycle of the abelian base 2K₁, leaving b₁(P₂) = 2.'
            : isP3 && deg === 2
              ? 'δ₁ sends [x₂*], [x₃*] ↦ 0 (skewness) and [x₁*] ↦ −[x₁* x₂* x₃*] = Q(x₁₂* x₃*) = 0, so ker(δ₁) = 3 and b₂(P₃) = 3 + 3 = 6.'
              : undefined,
      };
    }

    // Hypergraph vertex deletion (Aldi-Bevins 2024, Lemma 13)
    const maxP = 4;
    const deg = Math.min(Math.max(1, p), maxP);
    const nodes: SequenceNode[] = singletonMode
      ? [
          {
            id: 'prev-src',
            label: `H${toSup(deg - 1)}(D)`,
            sublabel: 'δ surjective',
            detail: `When {v} ∈ E and char k = 0, δ = θᵥ ∘ d is locally nilpotent and surjective on H${toSup(deg - 1)}(D), so coker(δ${toSub(deg - 1)}) = 0.`,
          },
          {
            id: 'prev-dst',
            label: '0',
            sublabel: 'coker = 0',
            detail: 'The connecting map kills the left-hand term completely via the degree-0 polynomial variable x{v}*.',
          },
          {
            id: 'target',
            label: `H${toSup(deg)}(L(G))`,
            sublabel: `≅ ker δ${toSub(deg)}`,
            highlight: true,
            detail: `Singleton collapse (Thm. 16): H${toSup(deg)}(L(G)) ≅ ker(δ${toSub(deg)} : H${toSup(deg)}(D) → H${toSup(deg)}(D)), finite-dimensional despite infinite-dim cochains!`,
          },
          {
            id: 'cur-src',
            label: `H${toSup(deg)}(D)`,
            sublabel: `ker δ${toSub(deg)}`,
            detail: `Projection P : C•(L(G)) → D• restricts to an isomorphism Hᵖ(L(G)) ≅ ker δₚ.`,
          },
          {
            id: 'cur-dst',
            label: `H${toSup(deg)}(D)`,
            sublabel: 'δ = θᵥ ∘ d',
            detail: 'Connecting operator δ = θᵥ ∘ d acts with cohomological degree 0 on the deleted subcomplex D• = im(θᵥ Δᵥ).',
          },
        ]
      : [
          {
            id: 'prev-src',
            label: `H${toSup(deg - 1)}(D)`,
            sublabel: 'deleted subcomplex',
            detail: 'D• = im(θᵥ Δᵥ) consists of all Maurer–Cartan cochains containing no factor of xᵥ*.',
          },
          {
            id: 'prev-dst',
            label: `H${toSup(deg - 1)}(D)`,
            sublabel: 'coker δ',
            detail: `Left multiplication Δᵥ = xᵥ* ∧ maps coker(δ${toSub(deg - 1)}) injectively into H${toSup(deg)}(L(G)).`,
          },
          {
            id: 'target',
            label: `H${toSup(deg)}(L(G))`,
            sublabel: 'total L∞ cohom.',
            highlight: true,
            detail: 'Valid over every field k for any simple hypergraph G and any vertex v ∈ V (Lem. 13).',
          },
          {
            id: 'cur-src',
            label: `H${toSup(deg)}(D)`,
            sublabel: 'ker δ',
            detail: `Projection P = θᵥ Δᵥ forgets terms divisible by xᵥ* and lands onto ker(δ${toSub(deg)}).`,
          },
          {
            id: 'cur-dst',
            label: `H${toSup(deg)}(D)`,
            sublabel: 'δ = θᵥ ∘ d',
            detail: 'Connecting homomorphism δ = θᵥ ∘ d satisfies θᵥ Δᵥ + Δᵥ θᵥ = id (MaurerCartanOps.lean).',
          },
        ];
    const arrows: SequenceArrow[] = singletonMode
      ? [
          { label: 'δ (surj.)', connecting: true },
          { label: 'Δᵥ = 0', dashed: true },
          { label: 'P (≅ onto ker)', dashed: false },
          { label: 'δ = θᵥ ∘ d', connecting: true },
        ]
      : [
          { label: 'δ = θᵥ ∘ d', connecting: true },
          { label: 'Δᵥ = xᵥ* ∧', dashed: false },
          { label: 'P = θᵥΔᵥ', dashed: false },
          { label: 'δ = θᵥ ∘ d', connecting: true },
        ];
    return {
      kicker: singletonMode
        ? 'Hypergraph Vertex Deletion · Singleton Edge {v} ∈ E'
        : 'Hypergraph Vertex Deletion · General Case',
      title: 'Aldi–Bevins Lemma 13 Exact Sequence',
      citation: 'Aldi–Bevins (2024) · Hypergraph/ExactSeq.lean & SingletonCohom.lean',
      maxP,
      deg,
      nodes,
      arrows,
      equation: singletonMode
        ? `H${toSup(deg)}(L(G)) ≅ ker(δ${toSub(deg)} : H${toSup(deg)}(D) → H${toSup(deg)}(D))`
        : `0 → coker(δ${toSub(deg - 1)}) → H${toSup(deg)}(L(G)) → ker(δ${toSub(deg)}) → 0`,
      extraNote: singletonMode
        ? 'Because x_{v}* has Maurer–Cartan degree 0, each cochain space Cᵖ(L(G)) is infinite-dimensional — yet Δᵥ = dφᵥ − φᵥd collapses the LES to ker δᵖ (finite-dim, Thm. 16).'
        : 'Specializing G to a 2-uniform simple graph recovers the classical Dixmier exact sequence via GraphBridge.lean.',
    };
  })();

  const activeNode = cfg.nodes.find((nd) => nd.id === selectedId) ?? cfg.nodes[2];

  // SVG layout
  const W = 740;
  const H = 148;
  const boxW = 110;
  const boxH = 56;
  const gap = 36;
  const startX = (W - (5 * boxW + 4 * gap)) / 2;
  const boxY = 38;

  return (
    <div className="viz-card les-card not-content">
      <header className="viz-head">
        <div>
          <div className="viz-kicker">{cfg.kicker}</div>
          <h3 className="viz-title">{cfg.title}</h3>
          <div className="viz-sub">{cfg.citation}</div>
        </div>
        <div className="les-controls">
          {variant === 'hypergraph-vertex' && (
            <button
              type="button"
              className={`mono-pill ${singletonMode ? 'active' : ''}`}
              onClick={() => setSingletonMode((v) => !v)}
            >
              {singletonMode ? '{v} ∈ E (char 0)' : 'General {v}'}
            </button>
          )}
          <div className="les-deg-strip" aria-label="Select degree p">
            <span className="les-deg-lbl">p =</span>
            {Array.from({ length: cfg.maxP + 1 }, (_, i) => i)
              .filter((d) => variant !== 'hypergraph-vertex' || d >= 1)
              .map((d) => (
                <button
                  key={d}
                  type="button"
                  className={`les-deg-btn ${cfg.deg === d ? 'active' : ''}`}
                  onClick={() => setP(d)}
                >
                  {d}
                </button>
              ))}
          </div>
        </div>
      </header>

      <div className="viz-swipe-hint" aria-hidden="true">Swipe diagram →</div>
      <div className="viz-svg-wrap">
        <svg viewBox={`0 0 ${W} ${H}`} className="viz-svg" role="img" aria-label={cfg.title}>
          <defs>
            <marker
              id={`les-arrow-${variant}`}
              viewBox="0 0 10 10"
              refX="8"
              refY="5"
              markerWidth="6"
              markerHeight="6"
              orient="auto-start-reverse"
            >
              <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--mono-ink-muted)" />
            </marker>
            <marker
              id={`les-arrow-conn-${variant}`}
              viewBox="0 0 10 10"
              refX="8"
              refY="5"
              markerWidth="6"
              markerHeight="6"
              orient="auto-start-reverse"
            >
              <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--chart-secondary)" />
            </marker>
          </defs>

          {/* Subtle continuation dots */}
          <text x={startX - 10} y={boxY + boxH / 2 + 4} textAnchor="end" fontSize="14" fill="var(--mono-ink-muted)">⋯</text>
          <text x={startX + 5 * boxW + 4 * gap + 10} y={boxY + boxH / 2 + 4} textAnchor="start" fontSize="14" fill="var(--mono-ink-muted)">⋯</text>

          {/* Arrows */}
          {cfg.arrows.map((ar, i) => {
            const x1 = startX + i * (boxW + gap) + boxW;
            const x2 = x1 + gap;
            const midX = (x1 + x2) / 2;
            const y = boxY + boxH / 2;
            const isConn = Boolean(ar.connecting);
            return (
              <g key={i}>
                <line
                  x1={x1 + 2}
                  y1={y}
                  x2={x2 - 4}
                  y2={y}
                  stroke={isConn ? 'var(--chart-secondary)' : 'var(--mono-ink-muted)'}
                  strokeWidth={isConn ? 2 : 1.5}
                  strokeDasharray={ar.dashed ? '4 3' : undefined}
                  markerEnd={isConn ? `url(#les-arrow-conn-${variant})` : `url(#les-arrow-${variant})`}
                />
                <text
                  x={midX}
                  y={boxY - 10}
                  textAnchor="middle"
                  fontSize="9.8"
                  fontWeight={isConn ? '700' : '600'}
                  fill={isConn ? 'var(--chart-secondary)' : 'var(--mono-ink-muted)'}
                  fontFamily="var(--mono-font-code)"
                >
                  {ar.label}
                </text>
              </g>
            );
          })}

          {/* Nodes */}
          {cfg.nodes.map((nd, i) => {
            const x = startX + i * (boxW + gap);
            const isSel = nd.id === selectedId;
            const fill = nd.highlight
              ? 'var(--mono-accent-soft-strong)'
              : isSel
                ? 'var(--mono-bg-subtle)'
                : 'var(--mono-bg-elevated)';
            const stroke = nd.highlight
              ? 'var(--mono-accent)'
              : isSel
                ? 'var(--chart-secondary)'
                : 'var(--mono-border-strong)';
            return (
              <g
                key={nd.id}
                onClick={() => setSelectedId(nd.id)}
                style={{ cursor: 'pointer' }}
                role="button"
                tabIndex={0}
                onKeyDown={(e) => {
                  if (e.key === 'Enter' || e.key === ' ') {
                    e.preventDefault();
                    setSelectedId(nd.id);
                  }
                }}
              >
                <rect
                  x={x}
                  y={boxY}
                  width={boxW}
                  height={boxH}
                  rx="9"
                  fill={fill}
                  stroke={stroke}
                  strokeWidth={nd.highlight || isSel ? 2.2 : 1.3}
                />
                <text
                  x={x + boxW / 2}
                  y={boxY + 24}
                  textAnchor="middle"
                  fontSize="13.5"
                  fontWeight="700"
                  fill={nd.highlight ? 'var(--mono-accent)' : 'var(--mono-ink)'}
                  fontFamily="var(--mono-font-display)"
                >
                  {nd.label}
                </text>
                <text
                  x={x + boxW / 2}
                  y={boxY + 42}
                  textAnchor="middle"
                  fontSize="10.2"
                  fill="var(--mono-ink-muted)"
                  fontFamily="var(--mono-font-code)"
                >
                  {nd.sublabel}
                </text>
              </g>
            );
          })}

          {/* Exactness bracket annotation */}
          <text
            x={W / 2}
            y={H - 12}
            textAnchor="middle"
            fontSize="11"
            fill="var(--mono-ink-muted)"
            fontFamily="var(--mono-font-code)"
          >
            {cfg.equation}
          </text>
        </svg>
      </div>

      <div className="les-inspector">
        <div className="les-inspector-tag">{activeNode.label} · Click any term above to inspect</div>
        <p className="les-inspector-text">{activeNode.detail}</p>
        {cfg.extraNote && <p className="les-inspector-note">{cfg.extraNote}</p>}
      </div>
    </div>
  );
}
