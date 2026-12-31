import React, { useMemo, useState } from 'react';
import katex from 'katex';
import {
  THEOREMS,
  leanGithubUrl,
  type TheoremCategory,
  type TheoremStatus,
} from '../data/theorems';

function renderMath(tex: string): string {
  try {
    return katex.renderToString(tex, { throwOnError: false, displayMode: false });
  } catch {
    return tex;
  }
}

const CATEGORIES: ('All' | TheoremCategory)[] = [
  'All',
  'ForMathlib',
  'Classical & Dani–Mainkar',
  'Essential (ABGGLP 2025)',
  'Path Graphs (2611.17014v2)',
  'Upcoming Roadmap',
];

export default function TheoremIndex() {
  const [query, setQuery] = useState('');
  const [category, setCategory] = useState<'All' | TheoremCategory>('All');
  const [status, setStatus] = useState<'all' | TheoremStatus>('all');

  const verifiedCount = useMemo(
    () => THEOREMS.filter((t) => t.status === 'verified').length,
    [],
  );

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    return THEOREMS.filter((t) => {
      if (category !== 'All' && t.category !== category) return false;
      if (status !== 'all' && t.status !== status) return false;
      if (!q) return true;
      return (
        t.title.toLowerCase().includes(q) ||
        t.paper.toLowerCase().includes(q) ||
        t.number.toLowerCase().includes(q) ||
        (t.leanDecl ?? '').toLowerCase().includes(q) ||
        (t.leanFile ?? '').toLowerCase().includes(q)
      );
    });
  }, [query, category, status]);

  return (
    <div className="not-content">
      <div className="mono-toolbar">
        <div className="mono-toolbar-row">
          <input
            type="search"
            className="mono-search"
            placeholder="Search theorem, paper, or Lean identifier…"
            value={query}
            onChange={(ev) => setQuery(ev.target.value)}
            aria-label="Search theorems"
          />
          <select
            className="mono-select"
            value={status}
            onChange={(ev) => setStatus(ev.target.value as 'all' | TheoremStatus)}
            aria-label="Filter by status"
          >
            <option value="all">Status: All ({THEOREMS.length})</option>
            <option value="verified">Verified in Lean 4 ({verifiedCount})</option>
            <option value="planned">Planned Roadmap ({THEOREMS.length - verifiedCount})</option>
          </select>
        </div>
        <div className="mono-pills" role="group" aria-label="Filter by category">
          {CATEGORIES.map((cat) => (
            <button
              key={cat}
              type="button"
              className={`mono-pill${category === cat ? ' active' : ''}`}
              onClick={() => setCategory(cat)}
            >
              {cat}
            </button>
          ))}
        </div>
      </div>

      <p style={{ fontFamily: 'var(--mono-font-ui)', fontSize: '0.8rem', color: 'var(--mono-ink-muted)', margin: '0 0 0.85rem' }}>
        Showing {filtered.length} entries ({filtered.filter((t) => t.status === 'verified').length} verified in Lean 4, zero <code>sorry</code>)
      </p>

      <div className="thm-list">
        {filtered.map((t) => (
          <article
            key={t.id}
            className={`thm-card${t.status === 'planned' ? ' thm-card-planned' : ''}`}
          >
            <div className="thm-card-head">
              <div style={{ minWidth: 0 }}>
                <div className="thm-card-paper">
                  {t.paper} · {t.number}
                </div>
                <h3 className="thm-card-title">{t.title}</h3>
              </div>
              <span
                className={`mono-badge ${
                  t.status === 'verified' ? 'mono-badge-verified' : 'mono-badge-planned'
                }`}
              >
                {t.status === 'verified' ? '✓ Verified' : t.phase ?? 'Planned'}
              </span>
            </div>

            <div
              className="thm-card-math"
              dangerouslySetInnerHTML={{ __html: renderMath(t.latexStatement) }}
            />

            <div className="thm-card-foot">
              <span className="mono-badge mono-badge-muted">{t.fieldHypothesis}</span>
              {t.leanFile ? (
                <a
                  href={leanGithubUrl(t.leanFile)}
                  target="_blank"
                  rel="noopener noreferrer"
                  style={{ fontFamily: 'var(--mono-font-code)', fontSize: '0.72rem' }}
                >
                  {t.leanFile.split('/').pop()} ↗
                </a>
              ) : (
                <span style={{ color: 'var(--mono-ink-muted)', fontSize: '0.72rem' }}>
                  Scheduled in Roadmap
                </span>
              )}
            </div>
            {t.leanDecl && (
              <div style={{ fontFamily: 'var(--mono-font-code)', fontSize: '0.68rem', color: 'var(--mono-ink-muted)', overflowWrap: 'anywhere' }}>
                {t.leanDecl}
              </div>
            )}
          </article>
        ))}
      </div>
    </div>
  );
}
