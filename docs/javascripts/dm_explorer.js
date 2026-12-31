/* Exact BigInt rational Chevalley–Eilenberg cohomology explorer for Dani–Mainkar Lie algebras.
 * Exploits the direct-sum splitting by (vertex support mask, weight) so small/medium graphs
 * compute instantaneously in the browser with zero floating-point error.
 */
(function () {
  "use strict";

  function bigAbs(x) {
    return x < 0n ? -x : x;
  }

  function gcd(a, b) {
    a = bigAbs(a);
    b = bigAbs(b);
    while (b !== 0n) {
      const t = a % b;
      a = b;
      b = t;
    }
    return a;
  }

  function ratMake(n, d) {
    if (n === 0n) return [0n, 1n];
    if (d < 0n) {
      n = -n;
      d = -d;
    }
    const g = gcd(n, d);
    return [n / g, d / g];
  }

  function ratSub(a, b) {
    return ratMake(a[0] * b[1] - b[0] * a[1], a[1] * b[1]);
  }

  function ratDiv(a, b) {
    return ratMake(a[0] * b[1], a[1] * b[0]);
  }

  function exactRank(rawRows, ncols) {
    const mat = [];
    for (let i = 0; i < rawRows.length; i++) {
      const row = rawRows[i];
      let nonzero = false;
      for (let j = 0; j < ncols; j++) {
        if (row[j] !== 0) {
          nonzero = true;
          break;
        }
      }
      if (nonzero) {
        mat.push(row.map((v) => [BigInt(v), 1n]));
      }
    }
    let r = 0;
    const nrows = mat.length;
    for (let c = 0; c < ncols && r < nrows; c++) {
      let piv = -1;
      for (let i = r; i < nrows; i++) {
        if (mat[i][c][0] !== 0n) {
          piv = i;
          break;
        }
      }
      if (piv === -1) continue;
      if (piv !== r) {
        const tmp = mat[r];
        mat[r] = mat[piv];
        mat[piv] = tmp;
      }
      const pv = mat[r][c];
      for (let j = c; j < ncols; j++) {
        mat[r][j] = ratDiv(mat[r][j], pv);
      }
      for (let i = r + 1; i < nrows; i++) {
        const f = mat[i][c];
        if (f[0] === 0n) continue;
        mat[i][c] = [0n, 1n];
        for (let j = c + 1; j < ncols; j++) {
          if (mat[r][j][0] !== 0n) {
            mat[i][j] = ratSub(mat[i][j], ratMake(f[0] * mat[r][j][0], f[1] * mat[r][j][1]));
          }
        }
      }
      r++;
    }
    return r;
  }

  function normalizeEdges(n, edges) {
    const seen = new Set();
    const out = [];
    for (const [a, b] of edges) {
      if (a === b || a < 0 || b < 0 || a >= n || b >= n) continue;
      const u = a < b ? a : b;
      const v = a < b ? b : a;
      const key = `${u},${v}`;
      if (!seen.has(key)) {
        seen.add(key);
        out.push([u, v]);
      }
    }
    out.sort((e1, e2) => (e1[0] !== e2[0] ? e1[0] - e2[0] : e1[1] - e2[1]));
    return out;
  }

  function fib(k) {
    let a = 0n;
    let b = 1n;
    for (let i = 0; i < k; i++) {
      const t = a + b;
      a = b;
      b = t;
    }
    return a;
  }

  function connectedComponents(n, edges) {
    const adj = Array.from({ length: n }, () => []);
    for (const [u, v] of edges) {
      adj[u].push(v);
      adj[v].push(u);
    }
    const vis = new Array(n).fill(false);
    const comps = [];
    for (let i = 0; i < n; i++) {
      if (vis[i]) continue;
      const stack = [i];
      vis[i] = true;
      const verts = [];
      while (stack.length > 0) {
        const u = stack.pop();
        verts.push(u);
        for (const w of adj[u]) {
          if (!vis[w]) {
            vis[w] = true;
            stack.push(w);
          }
        }
      }
      const vset = new Set(verts);
      let ecount = 0;
      for (const [u, v] of edges) {
        if (vset.has(u) && vset.has(v)) ecount++;
      }
      comps.push({ verts, edges: ecount });
    }
    return { comps, adj };
  }

  function graphDiameter(n, adj, isConnected) {
    if (!isConnected || n <= 1) return isConnected ? 0 : null;
    let diam = 0;
    for (let s = 0; s < n; s++) {
      const dist = new Array(n).fill(-1);
      dist[s] = 0;
      const q = [s];
      for (let qi = 0; qi < q.length; qi++) {
        const u = q[qi];
        for (const w of adj[u]) {
          if (dist[w] === -1) {
            dist[w] = dist[u] + 1;
            if (dist[w] > diam) diam = dist[w];
            q.push(w);
          }
        }
      }
    }
    return diam;
  }

  function computeGraphCohomology(n, rawEdges) {
    const edges = normalizeEdges(n, rawEdges);
    const m = edges.length;
    const dim = n + m;
    const supp = new Array(dim);
    const wt = new Array(dim);
    for (let i = 0; i < n; i++) {
      supp[i] = 1 << i;
      wt[i] = 1;
    }
    for (let j = 0; j < m; j++) {
      const [u, v] = edges[j];
      supp[n + j] = (1 << u) | (1 << v);
      wt[n + j] = 2;
    }
    const fullMask = (1 << n) - 1;

    // Group subsets by (support mask, weight)
    const groups = new Map();
    const cur = [];
    function gen(start, p, mk, w) {
      if (cur.length === p) {
        const gkey = `${mk}|${w}`;
        let byP = groups.get(gkey);
        if (!byP) {
          byP = new Map();
          groups.set(gkey, byP);
        }
        let arr = byP.get(p);
        if (!arr) {
          arr = [];
          byP.set(p, arr);
        }
        arr.push(cur.slice());
        return;
      }
      const need = p - cur.length;
      for (let idx = start; idx <= dim - need; idx++) {
        cur.push(idx);
        gen(idx + 1, p, mk | supp[idx], w + wt[idx]);
        cur.pop();
      }
    }
    for (let p = 0; p <= dim; p++) {
      gen(0, p, 0, 0);
    }

    const betti = new Array(dim + 1).fill(0);
    const ess = new Array(dim + 1).fill(0);
    const bigraded = {};
    const bySubset = {};

    for (const [gkey, byP] of groups.entries()) {
      const sep = gkey.indexOf("|");
      const mk = Number(gkey.slice(0, sep));
      const w = Number(gkey.slice(sep + 1));
      const ps = Array.from(byP.keys()).sort((a, b) => a - b);
      const ranks = new Map();
      for (const p of ps) {
        const cols = byP.get(p);
        const rowsBasis = byP.get(p + 1);
        if (!cols || !rowsBasis || cols.length === 0 || rowsBasis.length === 0) {
          ranks.set(p, 0);
          continue;
        }
        const rowIdx = new Map();
        for (let i = 0; i < rowsBasis.length; i++) {
          rowIdx.set(rowsBasis[i].join(","), i);
        }
        const matCols = [];
        for (const S of cols) {
          const vec = new Array(rowsBasis.length).fill(0);
          const Sset = new Set(S);
          let hasNz = false;
          for (let pos = 0; pos < S.length; pos++) {
            const x = S[pos];
            if (x >= n) {
              const [u, v] = edges[x - n];
              if (Sset.has(u) || Sset.has(v)) continue;
              const rest = [];
              let invU = 0;
              let invV = 0;
              for (let t = 0; t < S.length; t++) {
                if (t === pos) continue;
                const y = S[t];
                rest.push(y);
                if (y < u) invU++;
                if (y < v) invV++;
              }
              const sign = (pos + invU + invV) % 2 === 1 ? -1 : 1;
              rest.push(u, v);
              rest.sort((a, b) => a - b);
              const rkey = rest.join(",");
              const ri = rowIdx.get(rkey);
              vec[ri] += sign;
              hasNz = true;
            }
          }
          if (hasNz) matCols.push(vec);
        }
        ranks.set(p, exactRank(matCols, rowsBasis.length));
      }
      for (const p of ps) {
        const dp = byP.get(p).length - (ranks.get(p) || 0) - (ranks.get(p - 1) || 0);
        if (dp === 0) continue;
        betti[p] += dp;
        if (mk === fullMask) ess[p] += dp;
        const bgKey = `${p},${w}`;
        bigraded[bgKey] = (bigraded[bgKey] || 0) + dp;
        if (!bySubset[mk]) bySubset[mk] = new Array(dim + 1).fill(0);
        bySubset[mk][p] += dp;
      }
    }

    const total = betti.reduce((a, b) => a + b, 0);
    let euler = 0;
    let essEuler = 0;
    for (let p = 0; p <= dim; p++) {
      const s = p % 2 === 0 ? 1 : -1;
      euler += s * betti[p];
      essEuler += s * ess[p];
    }

    const { comps, adj } = connectedComponents(n, edges);
    const isConnected = comps.length === 1;
    const diam = graphDiameter(n, adj, isConnected);
    const isolatedCount = comps.filter((c) => c.verts.length === 1).length;
    const centerDim = m + isolatedCount;
    const nonCenterDim = n - isolatedCount;
    const tiraoBound = 2 ** (centerDim + Math.floor((nonCenterDim + 1) / 2));
    const diamFibBound = diam !== null ? Number(2n ** BigInt(diam) * fib(diam + 3)) : null;
    const symplectic =
      dim % 2 === 0 && comps.every((c) => c.edges <= c.verts.length);

    return {
      n,
      m,
      edges,
      dim,
      betti,
      ess,
      total,
      euler,
      essEuler,
      bigraded,
      bySubset,
      isConnected,
      diam,
      symplectic,
      centerDim,
      tiraoBound,
      diamFibBound,
    };
  }

  const PRESETS = [
    { name: "P₂", label: "P₂ (Heisenberg)", n: 2, edges: [[0, 1]] },
    { name: "P₃", label: "P₃ (S₂)", n: 3, edges: [[0, 1], [1, 2]] },
    { name: "C₃", label: "K₃ (C₃)", n: 3, edges: [[0, 1], [1, 2], [0, 2]] },
    { name: "P₄", label: "P₄", n: 4, edges: [[0, 1], [1, 2], [2, 3]] },
    { name: "S₃", label: "S₃ (K₁,₃)", n: 4, edges: [[0, 1], [0, 2], [0, 3]] },
    { name: "C₄", label: "C₄ (K₂,₂)", n: 4, edges: [[0, 1], [1, 2], [2, 3], [0, 3]] },
    { name: "2P₂", label: "2P₂", n: 4, edges: [[0, 1], [2, 3]] },
    { name: "Paw", label: "Paw", n: 4, edges: [[0, 1], [1, 2], [0, 2], [2, 3]] },
    { name: "Diamond", label: "Diamond", n: 4, edges: [[0, 1], [1, 2], [0, 2], [1, 3], [2, 3]] },
    { name: "K₄", label: "K₄", n: 4, edges: [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]] },
    { name: "P₅", label: "P₅", n: 5, edges: [[0, 1], [1, 2], [2, 3], [3, 4]] },
    { name: "S₄", label: "S₄ (K₁,₄)", n: 5, edges: [[0, 1], [0, 2], [0, 3], [0, 4]] },
    { name: "C₅", label: "C₅", n: 5, edges: [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]] },
    {
      name: "House",
      label: "House",
      n: 5,
      edges: [[0, 1], [1, 2], [2, 3], [3, 0], [2, 4], [3, 4]],
    },
    {
      name: "Bull",
      label: "Bull",
      n: 5,
      edges: [[0, 1], [1, 2], [0, 2], [0, 3], [1, 4]],
    },
  ];

  function formatPoly(coeffs) {
    const terms = [];
    for (let p = 0; p < coeffs.length; p++) {
      const c = coeffs[p];
      if (c === 0) continue;
      if (p === 0) terms.push(`${c}`);
      else if (p === 1) terms.push(c === 1 ? "x" : `${c}x`);
      else terms.push(c === 1 ? `x^${p}` : `${c}x^${p}`);
    }
    return terms.length > 0 ? terms.join(" + ") : "0";
  }

  function leanSnippet(n, edges) {
    const pairs = edges.map(([u, v]) => `(a = ${u} ∧ b = ${v}) ∨ (a = ${v} ∧ b = ${u})`);
    const body = pairs.length === 0 ? "False" : pairs.join(" ∨\n      ");
    return [
      `def myGraph : SimpleGraph (Fin ${n}) where`,
      `  Adj a b :=`,
      `    ${body}`,
      `  symm := by intro a b h; omega -- or: decide`,
      `  loopless := ⟨by decide⟩`,
      ``,
      `abbrev myAlg (R : Type*) := DaniMainkar R myGraph`,
    ].join("\n");
  }

  function mountExplorer(root) {
    let state = {
      n: 3,
      edges: [[0, 1], [1, 2]],
      selectedV: null,
      activePreset: "P₃",
      forceCompute: false,
    };

    function edgeSet() {
      return new Set(normalizeEdges(state.n, state.edges).map(([u, v]) => `${u},${v}`));
    }

    function toggleEdge(u, v) {
      if (u === v) return;
      const a = u < v ? u : v;
      const b = u < v ? v : u;
      const key = `${a},${b}`;
      const norm = normalizeEdges(state.n, state.edges);
      const exists = norm.some(([x, y]) => `${x},${y}` === key);
      state.edges = exists
        ? norm.filter(([x, y]) => `${x},${y}` !== key)
        : [...norm, [a, b]];
      state.activePreset = null;
      state.forceCompute = false;
      render();
    }

    function vertexCoords(n) {
      const cx = 150;
      const cy = 120;
      const r = n <= 2 ? 68 : 84;
      const pts = [];
      for (let i = 0; i < n; i++) {
        const ang = -Math.PI / 2 + (2 * Math.PI * i) / Math.max(n, 1);
        pts.push([cx + (n === 1 ? 0 : r * Math.cos(ang)), cy + (n === 1 ? 0 : r * Math.sin(ang))]);
      }
      return pts;
    }

    function render() {
      const norm = normalizeEdges(state.n, state.edges);
      const dim = state.n + norm.length;
      const pts = vertexCoords(state.n);
      const eset = edgeSet();

      let svgEdges = "";
      for (let u = 0; u < state.n; u++) {
        for (let v = u + 1; v < state.n; v++) {
          const active = eset.has(`${u},${v}`);
          const [x1, y1] = pts[u];
          const [x2, y2] = pts[v];
          svgEdges += `<line data-u="${u}" data-v="${v}" x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" ` +
            `stroke="${active ? "#3f51b5" : "rgba(128,128,128,0.22)"}" ` +
            `stroke-width="${active ? 4 : 2}" stroke-dasharray="${active ? "" : "4 4"}" ` +
            `style="cursor:pointer" />`;
          // Wide invisible hit area
          svgEdges += `<line data-u="${u}" data-v="${v}" x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" ` +
            `stroke="transparent" stroke-width="14" style="cursor:pointer" />`;
        }
      }
      let svgVerts = "";
      for (let i = 0; i < state.n; i++) {
        const [x, y] = pts[i];
        const sel = state.selectedV === i;
        svgVerts += `<g data-vert="${i}" style="cursor:pointer">` +
          `<circle cx="${x}" cy="${y}" r="18" fill="${sel ? "#009688" : "#3f51b5"}" ` +
          `stroke="#ffffff" stroke-width="2.5" />` +
          `<text x="${x}" y="${y + 5}" text-anchor="middle" fill="#ffffff" ` +
          `font-size="13" font-weight="700">${i + 1}</text></g>`;
      }

      const presetButtons = PRESETS.map(
        (pr) =>
          `<button class="dm-btn${state.activePreset === pr.name ? " active" : ""}" ` +
          `data-preset="${pr.name}">${pr.label}</button>`
      ).join("");

      const vertOptions = [1, 2, 3, 4, 5, 6]
        .map(
          (k) => `<option value="${k}"${state.n === k ? " selected" : ""}>|V| = ${k}</option>`
        )
        .join("");

      let outputHtml = "";
      if (dim > 12 && !state.forceCompute) {
        outputHtml = `<div class="dm-poly">dim L(G) = ${dim} (2^${dim} = ${2 ** dim} cochains). ` +
          `Dense graphs above dimension 12 can take several seconds in the browser. ` +
          `<button class="dm-btn" id="dm-force-btn">Compute anyway</button></div>`;
      } else {
        const res = computeGraphCohomology(state.n, norm);
        const weights = Array.from(
          new Set(Object.keys(res.bigraded).map((k) => Number(k.split(",")[1])))
        ).sort((a, b) => a - b);

        let bgRows = "";
        for (let p = 0; p <= res.dim; p++) {
          if (res.betti[p] === 0) continue;
          const cells = weights
            .map((w) => {
              const v = res.bigraded[`${p},${w}`] || 0;
              return `<td>${v === 0 ? "·" : `<strong>${v}</strong>`}</td>`;
            })
            .join("");
          bgRows += `<tr><th>p=${p}</th>${cells}<th>${res.betti[p]}</th></tr>`;
        }

        const subsetEntries = Object.keys(res.bySubset)
          .map((mk) => Number(mk))
          .sort((a, b) => {
            const ca = a.toString(2).split("1").length - 1;
            const cb = b.toString(2).split("1").length - 1;
            return ca !== cb ? ca - cb : a - b;
          });
        let subRows = "";
        for (const mk of subsetEntries) {
          const verts = [];
          for (let i = 0; i < state.n; i++) {
            if (mk & (1 << i)) verts.push(i + 1);
          }
          const label = verts.length === 0 ? "∅" : `{${verts.join(",")}}`;
          const poly = formatPoly(res.bySubset[mk]);
          const sumS = res.bySubset[mk].reduce((a, b) => a + b, 0);
          subRows += `<tr><td>${label}</td><td>${poly}</td><td>${sumS}</td></tr>`;
        }

        outputHtml = `
          <div class="dm-stats">
            <div class="dm-stat">
              <div class="dm-stat-label">dim L(G) = |V|+|E|</div>
              <div class="dm-stat-value">${res.dim} (${res.n}+${res.m})</div>
            </div>
            <div class="dm-stat">
              <div class="dm-stat-label">Total b(G, 1)</div>
              <div class="dm-stat-value">${res.total}</div>
            </div>
            <div class="dm-stat">
              <div class="dm-stat-label">Symplectic?</div>
              <div class="dm-stat-value ${res.symplectic ? "dm-badge-ok" : "dm-badge-no"}">
                ${res.symplectic ? "Yes" : "No"}
              </div>
            </div>
            <div class="dm-stat">
              <div class="dm-stat-label">Diameter / Fib bound</div>
              <div class="dm-stat-value">${res.diam === null ? "∞" : `${res.diam} (≥ ${res.diamFibBound})`}</div>
            </div>
            <div class="dm-stat">
              <div class="dm-stat-label">Tirao TRC bound</div>
              <div class="dm-stat-value">≥ ${res.tiraoBound}</div>
            </div>
            <div class="dm-stat">
              <div class="dm-stat-label">χ(G) / χ_ess(G)</div>
              <div class="dm-stat-value">${res.euler} / ${res.essEuler}</div>
            </div>
          </div>
          <div class="dm-poly"><strong>b(G, x)</strong> = ${formatPoly(res.betti)}</div>
          <div class="dm-poly"><strong>β(G, x)</strong> = ${formatPoly(res.ess)}</div>
          <details open>
            <summary><strong>Bigraded cohomology dim H<sup>p,w</sup>(L(G), ℚ)</strong></summary>
            <div class="dm-table-wrap">
              <table class="dm-table">
                <thead>
                  <tr><th>p \\ w</th>${weights.map((w) => `<th>${w}</th>`).join("")}<th>b<sub>p</sub></th></tr>
                </thead>
                <tbody>${bgRows}</tbody>
              </table>
            </div>
          </details>
          <details>
            <summary><strong>Induced-subgraph decomposition (${subsetEntries.length} nonzero subsets)</strong></summary>
            <div class="dm-table-wrap">
              <table class="dm-table">
                <thead><tr><th>Support S</th><th>β(G[S], x)</th><th>Total</th></tr></thead>
                <tbody>${subRows}</tbody>
              </table>
            </div>
          </details>
          <details>
            <summary><strong>Lean 4 snippet</strong></summary>
            <div class="dm-lean">${leanSnippet(state.n, norm).replace(/&/g, "&amp;").replace(/</g, "&lt;")}</div>
          </details>
        `;
      }

      root.innerHTML = `
        <div class="dm-explorer">
          <div class="dm-controls">
            <label><strong>Vertices:</strong>
              <select id="dm-n-select">${vertOptions}</select>
            </label>
            <button class="dm-btn" id="dm-clear-btn">Clear edges</button>
            <button class="dm-btn" id="dm-complete-btn">Complete K<sub>${state.n}</sub></button>
          </div>
          <div class="dm-controls">${presetButtons}</div>
          <div class="dm-grid">
            <div class="dm-canvas-box">
              <svg viewBox="0 0 300 240" aria-label="Interactive graph editor">
                ${svgEdges}
                ${svgVerts}
              </svg>
              <div class="dm-note">Click any edge (solid or dashed) or click two vertices to toggle an edge.</div>
            </div>
            <div>${outputHtml}</div>
          </div>
        </div>
      `;

      root.querySelector("#dm-n-select").addEventListener("change", (ev) => {
        const nextN = Number(ev.target.value);
        state.n = nextN;
        state.edges = state.edges.filter(([u, v]) => u < nextN && v < nextN);
        state.selectedV = null;
        state.activePreset = null;
        state.forceCompute = false;
        render();
      });

      root.querySelector("#dm-clear-btn").addEventListener("click", () => {
        state.edges = [];
        state.activePreset = null;
        state.forceCompute = false;
        render();
      });

      root.querySelector("#dm-complete-btn").addEventListener("click", () => {
        const e = [];
        for (let i = 0; i < state.n; i++) {
          for (let j = i + 1; j < state.n; j++) e.push([i, j]);
        }
        state.edges = e;
        state.activePreset = null;
        state.forceCompute = false;
        render();
      });

      root.querySelectorAll("[data-preset]").forEach((btn) => {
        btn.addEventListener("click", () => {
          const pr = PRESETS.find((p) => p.name === btn.getAttribute("data-preset"));
          if (!pr) return;
          state.n = pr.n;
          state.edges = pr.edges.map(([u, v]) => [u, v]);
          state.selectedV = null;
          state.activePreset = pr.name;
          state.forceCompute = false;
          render();
        });
      });

      root.querySelectorAll("line[data-u]").forEach((ln) => {
        ln.addEventListener("click", () => {
          toggleEdge(Number(ln.getAttribute("data-u")), Number(ln.getAttribute("data-v")));
        });
      });

      root.querySelectorAll("g[data-vert]").forEach((g) => {
        g.addEventListener("click", () => {
          const v = Number(g.getAttribute("data-vert"));
          if (state.selectedV === null) {
            state.selectedV = v;
            render();
          } else if (state.selectedV === v) {
            state.selectedV = null;
            render();
          } else {
            const u = state.selectedV;
            state.selectedV = null;
            toggleEdge(u, v);
          }
        });
      });

      const forceBtn = root.querySelector("#dm-force-btn");
      if (forceBtn) {
        forceBtn.addEventListener("click", () => {
          state.forceCompute = true;
          render();
        });
      }
    }

    render();
  }

  function initAll() {
    if (typeof document === "undefined") return;
    const root = document.getElementById("dm-explorer-root");
    if (root) mountExplorer(root);
  }

  if (typeof module !== "undefined" && module.exports) {
    module.exports = { computeGraphCohomology, PRESETS, formatPoly };
  }
  if (typeof document$ !== "undefined" && document$.subscribe) {
    document$.subscribe(initAll);
  } else if (typeof document !== "undefined") {
    document.addEventListener("DOMContentLoaded", initAll);
  }
})();
