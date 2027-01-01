import React, { useMemo, useState } from 'react';

interface FamilyPoint {
  n: number;
  value: number;
}

const SQRT5 = Math.sqrt(5);
const SIGMA2 = (5 + 3 * SQRT5) / 20; // exact variance per step ≈ 0.5854101966
const SADDLE_BASE = 1 + SQRT5; // ≈ 3.2360679775
const SADDLE_PREFACTOR = Math.sqrt((5 + 3 * SQRT5) / (40 * Math.PI));

function computePathPolyBigInt(n: number): bigint[] {
  if (n <= 0) return [1n];
  if (n === 1) return [1n, 1n];
  if (n === 2) return [1n, 2n, 2n, 1n];
  let prev2 = [1n, 1n];
  let prev1 = [1n, 2n, 2n, 1n];
  for (let k = 3; k <= n; k++) {
    const len = Math.max(prev1.length + 2, prev2.length + 3);
    const cur = new Array<bigint>(len).fill(0n);
    for (let i = 0; i < prev1.length; i++) {
      cur[i] += prev1[i];
      cur[i + 2] += prev1[i];
    }
    for (let i = 0; i < prev2.length; i++) {
      cur[i + 1] += prev2[i];
      cur[i + 2] += 2n * prev2[i];
      cur[i + 3] += prev2[i];
    }
    while (cur.length > 1 && cur[cur.length - 1] === 0n) cur.pop();
    prev2 = prev1;
    prev1 = cur;
  }
  return prev1;
}

function fibBigInt(k: number): bigint {
  let a = 0n;
  let b = 1n;
  for (let i = 0; i < k; i++) {
    const next = a + b;
    a = b;
    b = next;
  }
  return a;
}

function binomBigInt(n: number, k: number): bigint {
  if (k < 0 || k > n) return 0n;
  let res = 1n;
  for (let i = 1; i <= k; i++) {
    res = (res * BigInt(n - k + i)) / BigInt(i);
  }
  return res;
}

function formatCompact(v: number): string {
  if (!Number.isFinite(v)) return '—';
  if (v === 0) return '0';
  if (v < 1000) return v >= 100 ? v.toFixed(0) : v.toFixed(1).replace(/\.0$/, '');
  const exp = Math.floor(Math.log10(Math.abs(v)));
  if (exp < 6) return Math.round(v).toLocaleString();
  const mant = v / 10 ** exp;
  return `${mant.toFixed(2)}×10^${exp}`;
}

function formatBigIntShort(x: bigint): string {
  const s = x.toString();
  if (s.length <= 9) return Number(x).toLocaleString();
  const exp = s.length - 1;
  const lead = `${s[0]}.${s.slice(1, 4)}`;
  return `${lead}×10^${exp}`;
}

function saddlePeak(n: number): number {
  return (SADDLE_PREFACTOR / Math.sqrt(n)) * Math.pow(SADDLE_BASE, n);
}

function gaussianAt(n: number, p: number): number {
  const mu = n - 0.5;
  const z = p - mu;
  return saddlePeak(n) * Math.exp(-(z * z) / (2 * n * SIGMA2));
}

function log10BigInt(x: bigint): number {
  const s = x.toString();
  if (s.length <= 15) return Math.log10(Number(x));
  const lead = Number(s.slice(0, 15));
  return Math.log10(lead) + (s.length - 15);
}

const VERIFIED_CYCLES: FamilyPoint[] = [
  { n: 3, value: 36 },
  { n: 4, value: 116 },
  { n: 5, value: 364 },
  { n: 6, value: 1172 },
  { n: 7, value: 3756 },
  { n: 8, value: 12116 },
  { n: 9, value: 39084 },
];

const VERIFIED_COMPLETE: FamilyPoint[] = [
  { n: 1, value: 2 },
  { n: 2, value: 6 },
  { n: 3, value: 36 },
  { n: 4, value: 420 },
  { n: 5, value: 9800 },
  { n: 6, value: 452760 },
  { n: 7, value: 41835024 },
];

export default function PathAsymptoticsChart() {
  const [n, setN] = useState(14);
  const [yMode, setYMode] = useState<'linear' | 'log'>('linear');
  const [hoverP, setHoverP] = useState<number | null>(null);
  const [hoverN, setHoverN] = useState<number | null>(null);
  const [growthN, setGrowthN] = useState(12);

  const pathData = useMemo(() => {
    const coeffs = computePathPolyBigInt(n);
    const totalBig = (1n << BigInt(n - 1)) * fibBigInt(n + 2);
    const nums = coeffs.map((c) => Number(c));
    const maxExact = Math.max(...nums, 1);
    const peak = saddlePeak(n);
    const maxY = Math.max(maxExact, peak);
    const peakExactBig = coeffs[n] ?? coeffs[coeffs.length - 1];
    const ratio = Number(peakExactBig) / peak;
    const midLeft = coeffs[n - 1] ?? 0n;
    return {
      coeffs,
      nums,
      totalBig,
      maxExact,
      maxY,
      peak,
      ratio,
      peakExactBig,
      midLeft,
      deg: coeffs.length - 1,
    };
  }, [n]);

  // SVG dimensions for profile chart
  const W = 740;
  const H = 316;
  const pad = { top: 24, right: 24, bottom: 48, left: 76 };
  const plotW = W - pad.left - pad.right;
  const plotH = H - pad.top - pad.bottom;

  const yMapProfile = (val: number) => {
    if (yMode === 'linear') {
      return pad.top + plotH - (val / (pathData.maxY * 1.08)) * plotH;
    }
    const maxLog = Math.max(1, Math.log10(pathData.maxY * 1.3));
    const clamped = Math.max(0.5, val);
    return pad.top + plotH - (Math.log10(clamped) / maxLog) * plotH;
  };

  const count = pathData.deg + 1;
  const slotW = plotW / Math.max(count, 1);
  const barW = Math.max(2, Math.min(26, slotW * 0.72));
  const xCenter = (p: number) => pad.left + (p + 0.5) * slotW;

  const gaussianPath = useMemo(() => {
    const steps = 160;
    const pts: string[] = [];
    for (let i = 0; i <= steps; i++) {
      const p = (i / steps) * pathData.deg;
      const g = gaussianAt(n, p);
      if (yMode === 'log' && g < 0.5) continue;
      const x = xCenter(p);
      const y = Math.min(pad.top + plotH, Math.max(pad.top, yMapProfile(g)));
      pts.push(`${pts.length === 0 ? 'M' : 'L'} ${x.toFixed(1)} ${y.toFixed(1)}`);
    }
    return pts.join(' ');
  }, [n, yMode, pathData.deg, pathData.maxY]);

  const profileYTicks = useMemo(() => {
    if (yMode === 'linear') {
      const top = pathData.maxY * 1.08;
      return [0, 0.25, 0.5, 0.75, 1].map((f) => ({
        val: top * f,
        y: pad.top + plotH * (1 - f),
        label: f === 0 ? '0' : formatCompact(top * f),
      }));
    }
    const maxLog = Math.max(1, Math.ceil(Math.log10(pathData.maxY * 1.3)));
    const step = maxLog <= 5 ? 1 : Math.ceil(maxLog / 5);
    const out: { val: number; y: number; label: string }[] = [];
    for (let e = 0; e <= maxLog; e += step) {
      out.push({
        val: 10 ** e,
        y: pad.top + plotH - (e / Math.max(1, Math.log10(pathData.maxY * 1.3))) * plotH,
        label: e === 0 ? '1' : `10^${e}`,
      });
    }
    return out;
  }, [yMode, pathData.maxY]);

  const xTickStep = pathData.deg <= 12 ? 1 : pathData.deg <= 24 ? 2 : pathData.deg <= 40 ? 4 : 5;
  const activeP = hoverP !== null && hoverP <= pathData.deg ? hoverP : n;

  // Growth Comparison Chart (log10 total Betti number vs vertex count n)
  const growthSeries = useMemo(() => {
    const ns = Array.from({ length: growthN }, (_, i) => i + 1);
    const nK1 = ns.map((k) => ({ n: k, log10: log10BigInt(1n << BigInt(k)), label: formatBigIntShort(1n << BigInt(k)) }));
    const tirao = ns.map((k) => {
      const exp = k - 1 + Math.floor((k + 1) / 2);
      const v = 1n << BigInt(exp);
      return { n: k, log10: log10BigInt(v), label: formatBigIntShort(v) };
    });
    const path = ns.map((k) => {
      const v = (1n << BigInt(k - 1)) * fibBigInt(k + 2);
      return { n: k, log10: log10BigInt(v), label: formatBigIntShort(v) };
    });
    const star = ns.map((k) => {
      const v = binomBigInt(2 * k, k);
      return { n: k, log10: log10BigInt(v), label: formatBigIntShort(v) };
    });
    const cycles = VERIFIED_CYCLES.filter((pt) => pt.n <= growthN).map((pt) => ({
      n: pt.n,
      log10: Math.log10(pt.value),
      label: pt.value.toLocaleString(),
    }));
    const complete = VERIFIED_COMPLETE.filter((pt) => pt.n <= growthN).map((pt) => ({
      n: pt.n,
      log10: Math.log10(pt.value),
      label: pt.value.toLocaleString(),
    }));
    const maxLog = Math.max(
      ...star.map((p) => p.log10),
      ...path.map((p) => p.log10),
      ...cycles.map((p) => p.log10),
      ...complete.map((p) => p.log10),
      2,
    );
    return { ns, nK1, tirao, path, star, cycles, complete, maxLog: Math.ceil(maxLog * 1.08) };
  }, [growthN]);

  const gW = 740;
  const gH = 316;
  const gPad = { top: 24, right: 38, bottom: 48, left: 68 };
  const gPlotW = gW - gPad.left - gPad.right;
  const gPlotH = gH - gPad.top - gPad.bottom;
  const gx = (k: number) =>
    growthN <= 1 ? gPad.left + gPlotW / 2 : gPad.left + ((k - 1) / (growthN - 1)) * gPlotW;
  const gy = (logVal: number) => gPad.top + gPlotH - (logVal / growthSeries.maxLog) * gPlotH;
  const toLine = (pts: { n: number; log10: number }[]) =>
    pts.map((p, i) => `${i === 0 ? 'M' : 'L'} ${gx(p.n).toFixed(1)} ${gy(p.log10).toFixed(1)}`).join(' ');

  const gYTicks = useMemo(() => {
    const step = growthSeries.maxLog <= 6 ? 1 : growthSeries.maxLog <= 12 ? 2 : 3;
    const arr: number[] = [];
    for (let e = 0; e <= growthSeries.maxLog; e += step) arr.push(e);
    return arr;
  }, [growthSeries.maxLog]);

  const inspectN = hoverN !== null && hoverN >= 1 && hoverN <= growthN ? hoverN : Math.min(4, growthN);

  return (
    <div className="viz-stack not-content">
      {/* Chart 1: Exact b_p(P_n) vs Thm 6.4 Gaussian Envelope */}
      <section className="viz-card">
        <header className="viz-head">
          <div>
            <div className="viz-kicker">Interactive · Theorem 6.4</div>
            <h3 className="viz-title">Exact Betti Profile bₚ(Pₙ) vs. Gaussian Saddle-Point Envelope</h3>
          </div>
          <div className="mono-seg" role="tablist" aria-label="Y-axis scale">
            <button
              type="button"
              role="tab"
              aria-selected={yMode === 'linear'}
              className={`mono-seg-btn ${yMode === 'linear' ? 'active' : ''}`}
              onClick={() => setYMode('linear')}
            >
              Linear
            </button>
            <button
              type="button"
              role="tab"
              aria-selected={yMode === 'log'}
              className={`mono-seg-btn ${yMode === 'log' ? 'active' : ''}`}
              onClick={() => setYMode('log')}
            >
              Log₁₀
            </button>
          </div>
        </header>

        <div className="viz-controls">
          <label className="viz-slider-label" htmlFor="pn-slider">
            <span>Path vertices <strong>n = {n}</strong></span>
            <span className="viz-slider-sub">deg = {pathData.deg} · dim L(Pₙ) = {2 * n - 1}</span>
          </label>
          <input
            id="pn-slider"
            className="viz-range"
            type="range"
            min={1}
            max={30}
            value={n}
            onChange={(e) => {
              setN(Number(e.target.value));
              setHoverP(null);
            }}
          />
          <div className="viz-quick-n">
            {[2, 4, 6, 10, 14, 20, 30].map((v) => (
              <button
                key={v}
                type="button"
                className={`mono-pill ${n === v ? 'active' : ''}`}
                onClick={() => {
                  setN(v);
                  setHoverP(null);
                }}
              >
                P{v}
              </button>
            ))}
          </div>
        </div>

        <div className="viz-kpi-row">
          <div className="viz-kpi">
            <span className="viz-kpi-k">Total b(P<sub>n</sub>, 1)</span>
            <span className="viz-kpi-v">{formatBigIntShort(pathData.totalBig)}</span>
          </div>
          <div className="viz-kpi">
            <span className="viz-kpi-k">Exact b<sub>n</sub>(P<sub>n</sub>)</span>
            <span className="viz-kpi-v">{formatBigIntShort(pathData.peakExactBig)}</span>
          </div>
          <div className="viz-kpi">
            <span className="viz-kpi-k">Thm. 6.4 peak A<sub>n</sub></span>
            <span className="viz-kpi-v">{formatCompact(pathData.peak)}</span>
          </div>
          <div className="viz-kpi">
            <span className="viz-kpi-k">Ratio b<sub>n</sub> / A<sub>n</sub></span>
            <span className="viz-kpi-v viz-kpi-accent">{pathData.ratio.toFixed(4)}</span>
          </div>
        </div>

        <div className="viz-swipe-hint" aria-hidden="true">Swipe chart →</div>
        <div className="viz-svg-wrap">
          <svg
            viewBox={`0 0 ${W} ${H}`}
            className="viz-svg"
            role="img"
            aria-label={`Exact Betti numbers b_p(P_${n}) compared with Theorem 6.4 Gaussian saddle-point envelope`}
          >
            {/* Horizontal grid lines */}
            {profileYTicks.map((t, idx) => (
              <g key={idx}>
                <line
                  x1={pad.left}
                  y1={t.y}
                  x2={W - pad.right}
                  y2={t.y}
                  stroke="var(--chart-grid)"
                  strokeDasharray={idx === 0 ? undefined : '3 3'}
                />
                <text
                  x={pad.left - 8}
                  y={t.y + 4}
                  textAnchor="end"
                  fontSize="11"
                  fill="var(--mono-ink-muted)"
                  fontFamily="var(--mono-font-code)"
                >
                  {t.label}
                </text>
              </g>
            ))}

            {/* Exact b_p(P_n) bars */}
            {pathData.nums.map((val, p) => {
              const yTop = Math.min(pad.top + plotH, Math.max(pad.top, yMapProfile(val)));
              const bh = Math.max(1, pad.top + plotH - yTop);
              const isActive = p === activeP;
              return (
                <g
                  key={p}
                  onMouseEnter={() => setHoverP(p)}
                  onMouseLeave={() => setHoverP(null)}
                  onClick={() => setHoverP(p)}
                  style={{ cursor: 'pointer' }}
                >
                  <rect
                    x={xCenter(p) - slotW / 2}
                    y={pad.top}
                    width={slotW}
                    height={plotH}
                    fill="transparent"
                  />
                  <rect
                    x={xCenter(p) - barW / 2}
                    y={yTop}
                    width={barW}
                    height={bh}
                    rx={Math.min(3, barW / 3)}
                    fill={isActive ? 'var(--chart-accent)' : 'var(--chart-primary)'}
                    opacity={isActive ? 0.98 : 0.72}
                  />
                </g>
              );
            })}

            {/* Gaussian envelope curve */}
            <path
              d={gaussianPath}
              fill="none"
              stroke="var(--chart-secondary)"
              strokeWidth="2.5"
              strokeLinejoin="round"
            />

            {/* X-axis ticks */}
            {pathData.nums.map((_, p) => {
              if (p % xTickStep !== 0 && p !== pathData.deg) return null;
              return (
                <text
                  key={p}
                  x={xCenter(p)}
                  y={H - pad.bottom + 18}
                  textAnchor="middle"
                  fontSize="11"
                  fill="var(--mono-ink-muted)"
                  fontFamily="var(--mono-font-code)"
                >
                  {p}
                </text>
              );
            })}

            {/* Axis label */}
            <text
              x={pad.left + plotW / 2}
              y={H - 8}
              textAnchor="middle"
              fontSize="11.5"
              fill="var(--mono-ink-soft)"
              fontFamily="var(--mono-font-ui)"
              fontWeight="600"
            >
              Cohomological degree p
            </text>
          </svg>
        </div>

        <div className="viz-legend-bar">
          <div className="viz-legend">
            <span className="viz-leg-item">
              <i className="viz-swatch" style={{ background: 'var(--chart-primary)' }} />
              Exact b<sub>p</sub>(P<sub>n</sub>)
            </span>
            <span className="viz-leg-item">
              <i className="viz-swatch viz-swatch-line" style={{ background: 'var(--chart-secondary)' }} />
              Thm. 6.4 Gaussian envelope (σ² = (5+3√5)/20 ≈ 0.5854)
            </span>
          </div>
          <div className="viz-readout">
            p = <strong>{activeP}</strong>: exact{' '}
            <strong>{formatBigIntShort(pathData.coeffs[activeP] ?? 0n)}</strong> · env{' '}
            <strong>{formatCompact(gaussianAt(n, activeP))}</strong>
          </div>
        </div>
      </section>

      {/* Chart 2: Log-scale Total Betti Growth Comparison */}
      <section className="viz-card">
        <header className="viz-head">
          <div>
            <div className="viz-kicker">Comparative Growth · Log₁₀ Scale</div>
            <h3 className="viz-title">Total Betti Number b(G, 1) by Vertex Count n</h3>
          </div>
          <label className="viz-inline-ctrl" htmlFor="growth-n-select">
            <span>Max n</span>
            <select
              id="growth-n-select"
              className="mono-select"
              value={growthN}
              onChange={(e) => setGrowthN(Number(e.target.value))}
            >
              <option value={8}>n ≤ 8</option>
              <option value={12}>n ≤ 12</option>
              <option value={16}>n ≤ 16</option>
            </select>
          </label>
        </header>

        <div className="viz-swipe-hint" aria-hidden="true">Swipe chart →</div>
        <div className="viz-svg-wrap">
          <svg
            viewBox={`0 0 ${gW} ${gH}`}
            className="viz-svg"
            role="img"
            aria-label="Log-scale total Betti number comparison across nK1, Tirao bound, path graphs Pn, stars Sn-1, cycles Cn, and complete graphs Kn"
          >
            {/* Horizontal grid */}
            {gYTicks.map((e) => (
              <g key={e}>
                <line
                  x1={gPad.left}
                  y1={gy(e)}
                  x2={gW - gPad.right}
                  y2={gy(e)}
                  stroke="var(--chart-grid)"
                  strokeDasharray={e === 0 ? undefined : '3 3'}
                />
                <text
                  x={gPad.left - 8}
                  y={gy(e) + 4}
                  textAnchor="end"
                  fontSize="11"
                  fill="var(--mono-ink-muted)"
                  fontFamily="var(--mono-font-code)"
                >
                  {e === 0 ? '1' : `10^${e}`}
                </text>
              </g>
            ))}

            {/* Vertical hover band */}
            {growthSeries.ns.map((k) => (
              <g
                key={k}
                onMouseEnter={() => setHoverN(k)}
                onClick={() => setHoverN(k)}
                style={{ cursor: 'pointer' }}
              >
                {inspectN === k && (
                  <line
                    x1={gx(k)}
                    y1={gPad.top}
                    x2={gx(k)}
                    y2={gPad.top + gPlotH}
                    stroke="var(--mono-accent-border)"
                    strokeWidth="1.5"
                    strokeDasharray="3 3"
                  />
                )}
                <rect
                  x={gx(k) - gPlotW / (2 * Math.max(growthN - 1, 1))}
                  y={gPad.top}
                  width={gPlotW / Math.max(growthN - 1, 1)}
                  height={gPlotH}
                  fill="transparent"
                />
                <text
                  x={gx(k)}
                  y={gH - gPad.bottom + 18}
                  textAnchor="middle"
                  fontSize="11"
                  fontWeight={inspectN === k ? '700' : '400'}
                  fill={inspectN === k ? 'var(--mono-ink)' : 'var(--mono-ink-muted)'}
                  fontFamily="var(--mono-font-code)"
                >
                  {k}
                </text>
              </g>
            ))}

            {/* Series lines */}
            <path d={toLine(growthSeries.nK1)} fill="none" stroke="var(--chart-muted)" strokeWidth="1.8" strokeDasharray="4 4" />
            <path d={toLine(growthSeries.tirao)} fill="none" stroke="var(--chart-quaternary)" strokeWidth="2.2" strokeDasharray="6 3" />
            <path d={toLine(growthSeries.path)} fill="none" stroke="var(--chart-primary)" strokeWidth="2.6" />
            <path d={toLine(growthSeries.star)} fill="none" stroke="var(--chart-secondary)" strokeWidth="2.6" />
            {growthSeries.cycles.length > 1 && (
              <path d={toLine(growthSeries.cycles)} fill="none" stroke="var(--chart-tertiary)" strokeWidth="2.2" />
            )}
            {growthSeries.complete.length > 1 && (
              <path d={toLine(growthSeries.complete)} fill="none" stroke="var(--chart-accent)" strokeWidth="2.4" />
            )}

            {/* Verified dots for C_n and K_n */}
            {growthSeries.cycles.map((pt) => (
              <circle key={`c-${pt.n}`} cx={gx(pt.n)} cy={gy(pt.log10)} r={inspectN === pt.n ? 5.5 : 4} fill="var(--chart-tertiary)" stroke="var(--mono-bg-elevated)" strokeWidth="1.5" />
            ))}
            {growthSeries.complete.map((pt) => (
              <circle key={`k-${pt.n}`} cx={gx(pt.n)} cy={gy(pt.log10)} r={inspectN === pt.n ? 5.5 : 4} fill="var(--chart-accent)" stroke="var(--mono-bg-elevated)" strokeWidth="1.5" />
            ))}
            <circle cx={gx(inspectN)} cy={gy(growthSeries.path[inspectN - 1].log10)} r="4.5" fill="var(--chart-primary)" stroke="var(--mono-bg-elevated)" strokeWidth="1.5" />
            <circle cx={gx(inspectN)} cy={gy(growthSeries.star[inspectN - 1].log10)} r="4.5" fill="var(--chart-secondary)" stroke="var(--mono-bg-elevated)" strokeWidth="1.5" />

            <text
              x={gPad.left + gPlotW / 2}
              y={gH - 8}
              textAnchor="middle"
              fontSize="11.5"
              fill="var(--mono-ink-soft)"
              fontFamily="var(--mono-font-ui)"
              fontWeight="600"
            >
              Number of vertices n
            </text>
          </svg>
        </div>

        <div className="viz-legend-bar">
          <div className="viz-legend">
            <span className="viz-leg-item"><i className="viz-swatch viz-swatch-line" style={{ background: 'var(--chart-muted)' }} />nK₁ (2ⁿ)</span>
            <span className="viz-leg-item"><i className="viz-swatch viz-swatch-line" style={{ background: 'var(--chart-quaternary)' }} />Tirao bound</span>
            <span className="viz-leg-item"><i className="viz-swatch viz-swatch-line" style={{ background: 'var(--chart-primary)' }} />Pₙ (2ⁿ⁻¹Fₙ₊₂)</span>
            <span className="viz-leg-item"><i className="viz-swatch viz-swatch-line" style={{ background: 'var(--chart-secondary)' }} />K₁,ₙ₋₁ = Sₙ₋₁ (C(2n,n))</span>
            <span className="viz-leg-item"><i className="viz-swatch" style={{ background: 'var(--chart-tertiary)' }} />Cₙ (exact n=3–9)</span>
            <span className="viz-leg-item"><i className="viz-swatch" style={{ background: 'var(--chart-accent)' }} />Kₙ (exact n=1–7)</span>
          </div>
        </div>

        <div className="viz-inspect-strip">
          <span><strong>n = {inspectN}:</strong></span>
          <span>nK₁ = <code>{growthSeries.nK1[inspectN - 1].label}</code></span>
          <span>Tirao ≥ <code>{growthSeries.tirao[inspectN - 1].label}</code></span>
          <span>Pₙ = <code>{growthSeries.path[inspectN - 1].label}</code></span>
          <span>Sₙ₋₁ = <code>{growthSeries.star[inspectN - 1].label}</code></span>
          {VERIFIED_CYCLES.find((c) => c.n === inspectN) && (
            <span>Cₙ = <code>{VERIFIED_CYCLES.find((c) => c.n === inspectN)!.value.toLocaleString()}</code></span>
          )}
          {VERIFIED_COMPLETE.find((c) => c.n === inspectN) && (
            <span>Kₙ = <code>{VERIFIED_COMPLETE.find((c) => c.n === inspectN)!.value.toLocaleString()}</code></span>
          )}
        </div>
      </section>
    </div>
  );
}
