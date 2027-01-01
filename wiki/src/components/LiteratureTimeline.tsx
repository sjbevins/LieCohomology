import React from 'react';

interface TimelineEntry {
  year: string;
  authors: string;
  note: string;
  status: 'verified' | 'partial' | 'background';
  badge: string;
}

const TIMELINE: TimelineEntry[] = [
  {
    year: '1948–56',
    authors: 'Chevalley–Eilenberg · Cartan',
    note: 'General Lie algebra cohomology, Cartan magic formula, and cochain-level cup product.',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '1954',
    authors: 'K. Nomizu',
    note: 'Nilmanifold de Rham cohomology is isomorphic to Chevalley–Eilenberg cohomology.',
    status: 'background',
    badge: 'Context',
  },
  {
    year: '1955',
    authors: 'J. Dixmier',
    note: 'Codimension-1 ideal long exact sequence (δ = Lₓ); vanishing & lower bounds formalized.',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '1961 / 1996',
    authors: 'B. Kostant · S. Sigg',
    note: 'Laplacian & Schur-functor homology of free 2-step nilpotent algebras L(Kₙ).',
    status: 'background',
    badge: 'Phase 3',
  },
  {
    year: '1984',
    authors: 'J. L. Arocha',
    note: 'Independent sets of path graphs sₖ(Pₙ) = C(n−k+1, k), used in 2611.17014v2 Prop. 5.1.',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '1997',
    authors: 'Armstrong · Cairns · Jessup',
    note: 'Exact Betti numbers of star graphs bₚ(Sₙ) = C(n+1, ⌈p/2⌉)C(n, ⌊p/2⌋) over CharZero k₀.',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '2000',
    authors: 'P. Tirao',
    note: 'Refined toral rank conjecture lower bound; verified for all Dani–Mainkar graph algebras.',
    status: 'partial',
    badge: 'Graphs Verified',
  },
  {
    year: '2005',
    authors: 'S. G. Dani · M. G. Mainkar',
    note: 'Introduces graph 2-step nilpotent Lie algebras L(G) with canonical basis & grading.',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '2009',
    authors: 'H. Pouseele · P. Tirao',
    note: 'SDR symplectic criterion and explicit formulas for b₁(G) and b₂(G) over any field k.',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '2015',
    authors: 'M. Mainkar',
    note: 'Isomorphism rigidity G ≅ H ⇔ L(G) ≅ L(H), strengthened to every field k.',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '2024',
    authors: 'M. Aldi · S. Bevins',
    note: 'Hypergraph 2-step nilpotent L∞-algebras; 18 modules verified (incl. Erratum #3 on Prop. 28).',
    status: 'verified',
    badge: 'Formalized',
  },
  {
    year: '2025',
    authors: 'ABGGLP',
    note: 'Essential cohomology H•(G), induced-subgraph decomposition, and star diagonal βₙ(Sₙ).',
    status: 'partial',
    badge: 'Core Verified',
  },
  {
    year: '2026a/b',
    authors: 'AGGHK',
    note: 'Independence polynomials and cohomological lower bounds on α(G) for hypergraphs.',
    status: 'background',
    badge: 'Phase 3',
  },
  {
    year: '2026',
    authors: 'Aldi · Bevins et al. (2611.17014v2)',
    note: 'Path-graph essential & total Poincaré polynomials, unimodality, Fibonacci, diameter & Thm. 6.4 saddle-point.',
    status: 'verified',
    badge: '17/17 Verified',
  },
];

export default function LiteratureTimeline() {
  return (
    <div className="tl-wrap not-content">
      <div className="tl-grid">
        {TIMELINE.map((item) => (
          <div
            key={`${item.year}-${item.authors}`}
            className={`tl-item ${
              item.status === 'verified'
                ? 'tl-verified'
                : item.status === 'partial'
                  ? 'tl-partial'
                  : ''
            }`}
          >
            <div className="tl-head">
              <span className="tl-year">{item.year}</span>
              <span className="tl-authors">{item.authors}</span>
              <span
                className={`mono-badge ${
                  item.status === 'verified'
                    ? 'mono-badge-verified'
                    : item.status === 'partial'
                      ? 'mono-badge-muted'
                      : 'mono-badge-planned'
                }`}
              >
                {item.badge}
              </span>
            </div>
            <p className="tl-note">{item.note}</p>
          </div>
        ))}
      </div>
    </div>
  );
}
