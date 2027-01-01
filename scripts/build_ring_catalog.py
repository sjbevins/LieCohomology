#!/usr/bin/env python3
"""
Build the canonical finite-graph cohomology ring catalog and per-graph ring JSON files.

Owned by Track A (`ring-engine`).
Outputs:
  - wiki/src/data/canonicalCatalog.json
  - wiki/public/data/rings/<id>.json
All temporary binaries, inputs, and logs live strictly inside the scratch directory.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import shutil
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any

import networkx as nx

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SCRATCH = Path(
    r"C:\Users\Sam\.gemini\antigravity\brain\2d41149c-8acf-4af7-a185-b0e7b0f66e9e\scratch"
)
ENGINE_EXE = DEFAULT_SCRATCH / "cohom_ring_engine.exe"
CATALOG_OUT = REPO_ROOT / "wiki" / "src" / "data" / "canonicalCatalog.json"
RINGS_DIR = REPO_ROOT / "wiki" / "public" / "data" / "rings"


def fib(k: int) -> int:
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def mask_to_g6(n: int, mask: int) -> str:
    """Standard McKay graph6 encoding from column-major MSB-first upper-triangle bitmask."""
    nbits = n * (n - 1) // 2
    out = [chr(n + 63)]
    nchunks = (nbits + 5) // 6
    for c in range(nchunks):
        v = 0
        for b in range(6):
            idx = c * 6 + b
            bit = (mask >> (nbits - 1 - idx)) & 1 if idx < nbits else 0
            v = (v << 1) | bit
        out.append(chr(v + 63))
    return "".join(out)


def mask_to_edges(n: int, mask: int) -> list[list[int]]:
    """Decode column-major MSB-first upper-triangle bitmask to sorted edge list [[u, v], ...]."""
    nbits = n * (n - 1) // 2
    edges: list[list[int]] = []
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if (mask >> (nbits - 1 - idx)) & 1:
                edges.append([i, j])
            idx += 1
    edges.sort()
    return edges


def exact_canon_int(n: int, edges: list[tuple[int, int]]) -> int:
    """
    Exact minimum column-major MSB-first upper-triangular adjacency bitmask over S_n.
    Uses branch-and-bound prefix pruning + twin symmetry breaking.
    """
    if n <= 1:
        return 0
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    deg = [bin(a).count("1") for a in adj]
    m = sum(deg) // 2
    nbits = n * (n - 1) // 2
    if m == 0:
        return 0
    if m == nbits:
        return (1 << nbits) - 1

    # Greedy seed for tight upper bound
    best_perm: list[int] = []
    used_s = 0
    for pos in range(n):
        best_c = (1 << (pos + 1), 100, 100)
        pick = -1
        for v in range(n):
            if used_s & (1 << v):
                continue
            col = 0
            for i in range(pos):
                col = (col << 1) | ((adj[v] >> best_perm[i]) & 1)
            key = (col, deg[v], v)
            if key < best_c:
                best_c = key
                pick = v
        best_perm.append(pick)
        used_s |= 1 << pick
    best = 0
    for j in range(1, n):
        aj = adj[best_perm[j]]
        for i in range(j):
            best = (best << 1) | ((aj >> best_perm[i]) & 1)

    best_cols = [0] * n

    def refresh(b: int) -> None:
        shift = 0
        for pos in range(n - 1, 0, -1):
            best_cols[pos] = (b >> shift) & ((1 << pos) - 1)
            shift += pos
        best_cols[0] = 0

    refresh(best)
    perm = [0] * n
    full_mask = (1 << n) - 1

    def dfs(pos: int, tight: bool, cur: int, placed: int) -> None:
        nonlocal best
        if pos == n:
            if cur < best:
                best = cur
                refresh(best)
            return
        rem = full_mask & ~placed
        limit = best_cols[pos] if tight else (1 << pos)
        cands = []
        for v in range(n):
            if placed & (1 << v):
                continue
            col = 0
            av = adj[v]
            for i in range(pos):
                col = (col << 1) | ((av >> perm[i]) & 1)
            if tight and col > limit:
                continue
            rem_adj = av & rem
            cands.append((col, bin(rem_adj).count("1"), v, rem_adj))
        if not cands:
            return
        cands.sort()
        for idx, (col, _, v, radj) in enumerate(cands):
            if tight and col > best_cols[pos]:
                break
            # Twin symmetry breaking
            dup = False
            for p_idx in range(idx):
                pcol, _, pu, pradj = cands[p_idx]
                if pcol != col:
                    continue
                both = (1 << pu) | (1 << v)
                if (pradj & ~both) == (radj & ~both):
                    dup = True
                    break
            if dup:
                continue
            perm[pos] = v
            ntight = tight and (col == best_cols[pos])
            ncur = 0 if pos == 0 else ((cur << pos) | col)
            dfs(pos + 1, ntight, ncur, placed | (1 << v))

    dfs(0, True, 0, 0)
    return best


def is_threshold_graph(g: nx.Graph) -> bool:
    """Threshold iff no induced P_4, C_4, or 2K_2 (equivalently total vicinal preorder)."""
    n = g.number_of_nodes()
    if n <= 3:
        return True
    # Exact vicinal preorder check: for every pair u != v, N(u) <= N[v] or N(v) <= N[u]
    nodes = list(g.nodes())
    nbr = {u: set(g.neighbors(u)) for u in nodes}
    nbr_c = {u: nbr[u] | {u} for u in nodes}
    for i in range(n):
        u = nodes[i]
        for j in range(i + 1, n):
            v = nodes[j]
            if not (nbr[u] <= nbr_c[v] or nbr[v] <= nbr_c[u]):
                return False
    return True


def independence_poly(g: nx.Graph) -> list[int]:
    """Exact independence polynomial I(G, x) coefficients [c_0, c_1, ...]."""
    nodes = sorted(g.nodes())
    n = len(nodes)
    if n == 0:
        return [1]
    idx = {u: i for i, u in enumerate(nodes)}
    adj = [0] * n
    for u, v in g.edges():
        iu, iv = idx[u], idx[v]
        adj[iu] |= 1 << iv
        adj[iv] |= 1 << iu

    # Multiply across connected components for speed
    memo: dict[int, list[int]] = {}

    def solve(mask: int) -> list[int]:
        if mask == 0:
            return [1]
        if mask in memo:
            return memo[mask]
        # Pick highest-degree vertex in mask for fast branching
        best_v = -1
        best_d = -1
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            d = bin(adj[v] & mask).count("1")
            if d > best_d:
                best_d = d
                best_v = v
        if best_d == 0:
            k = bin(mask).count("1")
            res = [math.comb(k, i) for i in range(k + 1)]
            memo[mask] = res
            return res
        p1 = solve(mask & ~(1 << best_v))
        p2 = solve(mask & ~(1 << best_v) & ~adj[best_v])
        L = max(len(p1), len(p2) + 1)
        res = [0] * L
        for i, c in enumerate(p1):
            res[i] += c
        for i, c in enumerate(p2):
            res[i + 1] += c
        memo[mask] = res
        return res

    return solve((1 << n) - 1)


def count_triangles(g: nx.Graph) -> int:
    return sum(nx.triangles(g).values()) // 3


def build_named_templates() -> list[tuple[str, nx.Graph]]:
    """Standard named graphs matched by exact isomorphism."""
    named: list[tuple[str, nx.Graph]] = []
    # Named small connected graphs
    named.extend([
        ("K_2", nx.path_graph(2)),
        ("Paw", nx.Graph([(0, 1), (0, 2), (1, 2), (2, 3)])),
        ("Diamond", nx.diamond_graph()),
        ("House", nx.house_graph()),
        ("Bull", nx.bull_graph()),
        ("Dart", nx.Graph([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4)])),
        ("Banner", nx.Graph([(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)])),
        ("Fork", nx.Graph([(0, 1), (1, 2), (1, 3), (3, 4)])),
        ("Cricket", nx.Graph([(0, 1), (1, 2), (0, 2), (2, 3), (2, 4)])),
        ("Gem", nx.Graph([(0, 1), (1, 2), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4)])),
        ("Butterfly", nx.Graph([(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4)])),
        ("Kite", nx.Graph([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4)])),
        ("W_4", nx.wheel_graph(5)),
        ("W_5", nx.wheel_graph(6)),
        ("W_6", nx.wheel_graph(7)),
        ("Prism", nx.circular_ladder_graph(3)),
        ("Octahedron", nx.octahedral_graph()),
        ("Moser", nx.Graph([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)])),
        ("K_{2,2}", nx.complete_bipartite_graph(2, 2)),
        ("K_{2,3}", nx.complete_bipartite_graph(2, 3)),
        ("K_{2,4}", nx.complete_bipartite_graph(2, 4)),
        ("K_{2,5}", nx.complete_bipartite_graph(2, 5)),
        ("K_{3,3}", nx.complete_bipartite_graph(3, 3)),
        ("K_{3,4}", nx.complete_bipartite_graph(3, 4)),
        ("Net", nx.Graph([(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)])),
        ("Sunlet_3", nx.Graph([(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)])),
        ("Fish", nx.Graph([(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (2, 5)])),
        ("Domino", nx.ladder_graph(3)),
        ("Tadpole_{3,2}", nx.Graph([(0, 1), (1, 2), (0, 2), (2, 3), (3, 4)])),
        ("Tadpole_{4,2}", nx.Graph([(0, 1), (1, 2), (2, 3), (0, 3), (3, 4), (4, 5)])),
        ("DoubleStar_{2,2}", nx.Graph([(0, 5), (1, 5), (2, 4), (3, 4), (4, 5)])),
        ("DoubleStar_{3,2}", nx.Graph([(0, 6), (1, 6), (2, 6), (3, 5), (4, 5), (5, 6)])),
        ("Q_3-v", nx.Graph([(0, 1), (1, 2), (2, 3), (0, 3), (0, 4), (1, 5), (2, 6), (4, 5), (5, 6)])),
    ])
    # Replace duplicates (keep first)
    seen = set()
    uniq = []
    for nm, gr in named:
        if nm in ("K_{2,2}", "Sunlet_3"):
            continue
        uniq.append((nm, gr))
    # Remove K_2 template duplicate (handled by complete check)
    uniq = [x for x in uniq if x[0] != "K_2"]
    return uniq


def identify_name(g: nx.Graph, templates: list[tuple[str, nx.Graph]]) -> str:
    n = g.number_of_nodes()
    m = g.number_of_edges()
    if m == 0:
        return "K_1" if n == 1 else f"{n}K_1"
    if m == n * (n - 1) // 2:
        return f"K_{n}"
    if nx.is_connected(g):
        degs = sorted(d for _, d in g.degree())
        if m == n - 1:
            if degs == [1, 1] + [2] * (n - 2):
                return f"P_{n}"
            if n >= 4 and degs == [1] * (n - 1) + [n - 1]:
                return f"S_{n - 1}"
        if m == n and degs == [2] * n:
            return f"C_{n}"
        # Disjoint check not needed; check templates
        for tname, tg in templates:
            if tg.number_of_nodes() == n and tg.number_of_edges() == m:
                if nx.is_isomorphic(g, tg):
                    return tname
        if n == 5 and m == 7 and degs == [2, 2, 3, 3, 4]:
            return "Gem"
        if n == 4 and m == 4:
            return "Paw"
        return f"G_{n},{m}"
    # Disconnected: combine component names
    comps = [g.subgraph(c).copy() for c in nx.connected_components(g)]
    cnames = [identify_name(c, templates) for c in comps]
    cnt = Counter(cnames)
    # Sort by descending vertex count / edge count, putting isolated K_1 last
    def sort_key(item: tuple[str, int]) -> tuple[int, int, str]:
        nm, _ = item
        if nm == "K_1":
            return (1, 0, nm)
        return (0, -len(nm), nm)
    parts = []
    for nm, k in sorted(cnt.items(), key=sort_key):
        parts.append(nm if k == 1 else f"{k}{nm}")
    return "+".join(parts)


def is_unimodal(seq: list[int]) -> bool:
    if len(seq) <= 2:
        return True
    i = 0
    while i + 1 < len(seq) and seq[i] <= seq[i + 1]:
        i += 1
    while i + 1 < len(seq) and seq[i] >= seq[i + 1]:
        i += 1
    return i == len(seq) - 1


def is_log_concave(seq: list[int]) -> bool:
    for i in range(1, len(seq) - 1):
        if seq[i] * seq[i] < seq[i - 1] * seq[i + 1]:
            return False
    return True


def graph_meta(g: nx.Graph, gid: str, sweep: str, canon_int: int, templates: list[tuple[str, nx.Graph]]) -> dict[str, Any]:
    n = g.number_of_nodes()
    m = g.number_of_edges()
    g6 = mask_to_g6(n, canon_int)
    edges = mask_to_edges(n, canon_int)
    gc = nx.Graph()
    gc.add_nodes_from(range(n))
    gc.add_edges_from((u, v) for u, v in edges)

    degs = sorted((d for _, d in gc.degree()), reverse=True)
    comps = [list(c) for c in nx.connected_components(gc)]
    comp_sizes = sorted((len(c) for c in comps), reverse=True)
    is_conn = len(comps) == 1
    diam = nx.diameter(gc) if is_conn else None
    is_forest = nx.is_forest(gc)
    is_tree = is_conn and is_forest
    is_path = is_tree and (n <= 2 or sorted(degs) == [1, 1] + [2] * (n - 2))
    is_star = is_tree and n >= 2 and (degs[0] == n - 1)
    is_cycle = is_conn and n >= 3 and m == n and all(d == 2 for d in degs)
    is_complete = m == n * (n - 1) // 2
    is_bip = nx.is_bipartite(gc)
    tris = count_triangles(gc)
    indep = independence_poly(gc)

    iso_count = sum(1 for c in comps if len(c) == 1)
    center_dim = m + iso_count
    non_center = n - iso_count
    tirao_bound = 1 << (center_dim + (non_center + 1) // 2)
    diam_fib = (1 << diam) * fib(diam + 3) if diam is not None else None

    comp_edge_ok = all(gc.subgraph(c).number_of_edges() <= len(c) for c in comps)
    symplectic = ((n + m) % 2 == 0) and comp_edge_ok
    contact = (n == 2 and m == 1)
    threshold = is_threshold_graph(gc)
    menet_inv = math.comb(n + 1, 2) + tris
    menet_hl2 = n * n + m + sum(math.comb(d, 2) for d in degs)
    name = identify_name(gc, templates)

    return {
        "id": gid,
        "sweep": sweep,
        "name": name,
        "n": n,
        "m": m,
        "dim": n + m,
        "g6": g6,
        "canonInt": canon_int,
        "edges": edges,
        "degSeq": degs,
        "components": len(comps),
        "compSizes": comp_sizes,
        "isConnected": is_conn,
        "diam": diam,
        "isTree": is_tree,
        "isForest": is_forest,
        "isPath": is_path,
        "isStar": is_star,
        "isCycle": is_cycle,
        "isComplete": is_complete,
        "isBipartite": is_bip,
        "triangles": tris,
        "indepPoly": indep,
        "centerDim": center_dim,
        "tiraoBound": tirao_bound,
        "diamFibBound": diam_fib,
        "symplectic": symplectic,
        "contact": contact,
        "threshold": threshold,
        "menetInvFormDim": menet_inv,
        "menetHL2Trivial": menet_hl2,
    }


def prepare_graphs(scratch: Path) -> list[dict[str, Any]]:
    t0 = time.time()
    templates = build_named_templates()

    # 1. Complete canonical atlas for n = 1..7 (all 1,252 non-isomorphic graphs)
    atlas = [g for g in nx.graph_atlas_g() if 1 <= g.number_of_nodes() <= 7]
    by_n: dict[int, list[tuple[int, int, int, nx.Graph]]] = {}
    for g in atlas:
        n = g.number_of_nodes()
        m = g.number_of_edges()
        nodes = list(g.nodes())
        imap = {u: i for i, u in enumerate(nodes)}
        es = [(imap[u], imap[v]) for u, v in g.edges()]
        ci = exact_canon_int(n, es)
        by_n.setdefault(n, []).append((n, m, ci, g))

    entries: list[dict[str, Any]] = []
    for n in range(1, 8):
        lst = sorted(by_n[n], key=lambda x: (x[0], x[1], x[2]))
        # Verify strict uniqueness of canonInt per n
        seen_ci = set()
        for rank, (_, m, ci, g) in enumerate(lst):
            assert ci not in seen_ci, f"Duplicate canonInt {ci} at n={n}"
            seen_ci.add(ci)
            gid = f"DM-{n}-{rank}"
            entries.append(graph_meta(g, gid, "atlas", ci, templates))

    # 2. Bonus sweeps: ALL trees on n=8 (23) & n=9 (47), plus C_8 & C_9
    for tn in (8, 9):
        trees = list(nx.nonisomorphic_trees(tn))
        tlst = []
        for g in trees:
            nodes = list(g.nodes())
            imap = {u: i for i, u in enumerate(nodes)}
            es = [(imap[u], imap[v]) for u, v in g.edges()]
            ci = exact_canon_int(tn, es)
            tlst.append((tn, tn - 1, ci, g))
        tlst.sort(key=lambda x: x[2])
        for rank, (_, _, ci, g) in enumerate(tlst):
            gid = f"DM-{tn}-T{rank}"
            entries.append(graph_meta(g, gid, "tree-sweep", ci, templates))

        # Cycle C_n
        cg = nx.cycle_graph(tn)
        es = list(cg.edges())
        ci = exact_canon_int(tn, es)
        entries.append(graph_meta(cg, f"DM-{tn}-C{tn}", "cycle-sweep", ci, templates))

    # Write engine input file (sorted by n, m, canonInt)
    in_path = scratch / "all_graphs_input.txt"
    with open(in_path, "w", encoding="utf-8", newline="\n") as f:
        for e in entries:
            flat = " ".join(f"{u} {v}" for u, v in e["edges"])
            f.write(f"{e['id']} {e['n']} {e['m']} {flat}\n")

    meta_path = scratch / "all_graphs_meta.json"
    with open(meta_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(entries, f, separators=(",", ":"))

    dt = time.time() - t0
    print(f"Prepared {len(entries)} canonical graphs in {dt:.2f}s -> {in_path}")
    return entries


def verify_all(entries_by_id: dict[str, dict[str, Any]], entries_list: list[dict[str, Any]]) -> dict[str, Any]:
    """Cross-verify every theorem, closed form, and all 23 Lean AtlasCerts vectors."""
    report: dict[str, Any] = {
        "pdPassed": 0,
        "eulerPassed": 0,
        "b0Passed": 0,
        "b1Passed": 0,
        "b2PouseeleTiraoPassed": 0,
        "b3ABGGLPPassed": 0,
        "pathsPassed": [],
        "starsPassed": [],
        "atlasCertsPassed": [],
        "errors": [],
    }

    # Build lookup by (n, canonInt) for induced-subgraph ABGGLP b_3 check
    by_nc: dict[tuple[int, int], dict[str, Any]] = {}
    for e in entries_list:
        by_nc[(e["n"], e["canonInt"])] = e

    # Precompute essential b_3 on all n <= 5 canonical graphs
    ess3_by_nc: dict[tuple[int, int], int] = {}
    for e in entries_list:
        if e["n"] <= 5:
            ess3_by_nc[(e["n"], e["canonInt"])] = e["ess"][3] if len(e["ess"]) > 3 else 0

    for e in entries_list:
        gid = e["id"]
        n, m, d = e["n"], e["m"], e["dim"]
        b = e["betti"]
        if len(b) != d + 1:
            report["errors"].append(f"{gid}: betti len {len(b)} != {d + 1}")
            continue
        if b == list(reversed(b)):
            report["pdPassed"] += 1
        else:
            report["errors"].append(f"{gid}: PD failed")
        ec = sum(((-1) ** p) * b[p] for p in range(d + 1))
        if ec == 0:
            report["eulerPassed"] += 1
        else:
            report["errors"].append(f"{gid}: Euler char {ec} != 0")
        if b[0] == 1:
            report["b0Passed"] += 1
        else:
            report["errors"].append(f"{gid}: b_0={b[0]}")
        if b[1] == n:
            report["b1Passed"] += 1
        else:
            report["errors"].append(f"{gid}: b_1={b[1]} != {n}")
        # Pouseele-Tirao b_2 formula: 2 b_2 + 2 t(G) = n(n-1) + sum deg^2
        if d >= 2:
            lhs = 2 * b[2] + 2 * e["triangles"]
            rhs = n * (n - 1) + sum(dv * dv for dv in e["degSeq"])
            if lhs == rhs:
                report["b2PouseeleTiraoPassed"] += 1
            else:
                report["errors"].append(f"{gid}: b_2 PT failed {lhs} != {rhs}")
        else:
            report["b2PouseeleTiraoPassed"] += 1

        # ABGGLP Thm. 25 b_3 check: sum over subsets S (|S| <= 5) of ess_3(G[S])
        if n <= 7 and d >= 3:
            b3_pred = 0
            adj = [0] * n
            for u, v in e["edges"]:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            from itertools import combinations
            for sz in range(2, min(n, 5) + 1):
                for comb in combinations(range(n), sz):
                    sub_es = []
                    for a in range(sz):
                        for bb in range(a + 1, sz):
                            if adj[comb[a]] & (1 << comb[bb]):
                                sub_es.append((a, bb))
                    sci = exact_canon_int(sz, sub_es)
                    b3_pred += ess3_by_nc[(sz, sci)]
            if b[3] == b3_pred:
                report["b3ABGGLPPassed"] += 1
            else:
                report["errors"].append(f"{gid}: b_3 ABGGLP failed {b[3]} != {b3_pred}")
        elif d < 3:
            report["b3ABGGLPPassed"] += 1

        # PathGraphs formula: 2^{n-1} F_{n+2}
        if e["isPath"]:
            expected = (1 << (n - 1)) * fib(n + 2)
            if e["total"] == expected:
                report["pathsPassed"].append(f"P_{n}={e['total']}")
            else:
                report["errors"].append(f"P_{n}: total {e['total']} != {expected}")

        # StarGraphs formula: C(2k+2, k+1) where k = n - 1 leaves
        if e["isStar"]:
            k = n - 1
            expected = math.comb(2 * k + 2, k + 1)
            if e["total"] == expected:
                report["starsPassed"].append(f"S_{k}={e['total']}")
            else:
                report["errors"].append(f"S_{k}: total {e['total']} != {expected}")

        # Complete graph b_3 closed form: C(n,2) + 9 C(n,3) + 14 C(n,4) + 6 C(n,5)
        if e["isComplete"] and d >= 3:
            exp3 = math.comb(n, 2) + 9 * math.comb(n, 3) + 14 * math.comb(n, 4) + 6 * math.comb(n, 5)
            if b[3] != exp3:
                report["errors"].append(f"K_{n}: b_3={b[3]} != {exp3}")

    # All 23 Lean AtlasCerts vectors (P_2 = K_2 canonical name)
    lean_certs: dict[str, list[int]] = {
        "K_1": [1, 1],
        "2K_1": [1, 2, 1],
        "3K_1": [1, 3, 3, 1],
        "4K_1": [1, 4, 6, 4, 1],
        "K_2": [1, 2, 2, 1],
        "P_3": [1, 3, 6, 6, 3, 1],
        "P_4": [1, 4, 11, 16, 16, 11, 4, 1],
        "P_5": [1, 5, 17, 33, 48, 48, 33, 17, 5, 1],
        "P_6": [1, 6, 24, 58, 107, 140, 140, 107, 58, 24, 6, 1],
        "S_3": [1, 4, 12, 18, 18, 12, 4, 1],
        "S_4": [1, 5, 20, 40, 60, 60, 40, 20, 5, 1],
        "K_3": [1, 3, 8, 12, 8, 3, 1],
        "Paw": [1, 4, 14, 26, 30, 26, 14, 4, 1],
        "C_4": [1, 4, 14, 25, 28, 25, 14, 4, 1],
        "Diamond": [1, 4, 17, 39, 49, 49, 39, 17, 4, 1],
        "K_4": [1, 4, 20, 56, 84, 90, 84, 56, 20, 4, 1],
        "C_5": [1, 5, 20, 41, 70, 90, 70, 41, 20, 5, 1],
        "House": [1, 5, 24, 59, 105, 156, 156, 105, 59, 24, 5, 1],
        "K_2+K_1": [1, 3, 4, 3, 1],
        "K_2+2K_1": [1, 4, 7, 7, 4, 1],
        "2K_2": [1, 4, 8, 10, 8, 4, 1],
        "P_3+K_1": [1, 4, 9, 12, 9, 4, 1],
        "K_3+K_1": [1, 4, 11, 20, 20, 11, 4, 1],
    }
    by_name = {e["name"]: e for e in entries_list}
    for nm, exp in lean_certs.items():
        if nm not in by_name:
            report["errors"].append(f"Lean cert {nm}: name not found")
            continue
        got = by_name[nm]["betti"]
        if got == exp:
            report["atlasCertsPassed"].append(nm)
        else:
            report["errors"].append(f"Lean cert {nm}: got {got} != exp {exp}")

    return report


def dir_size_bytes(path: Path) -> int:
    total = 0
    if not path.exists():
        return 0
    for p in path.rglob("*"):
        if p.is_file():
            total += p.stat().st_size
    return total


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--scratch", type=Path, default=DEFAULT_SCRATCH)
    ap.add_argument("--prepare-only", action="store_true")
    ap.add_argument("--max-ring-betti", type=int, default=15000)
    ap.add_argument("--max-ring-dump-betti", type=int, default=800)
    ap.add_argument("--skip-engine", action="store_true")
    ap.add_argument("--threads", type=int, default=32)
    args = ap.parse_args()

    scratch = args.scratch
    scratch.mkdir(parents=True, exist_ok=True)
    meta_path = scratch / "all_graphs_meta.json"
    in_path = scratch / "all_graphs_input.txt"
    betti_out = scratch / "betti_results.jsonl"
    ring_out = scratch / "ring_results.jsonl"
    tmp_rings_dir = scratch / "rings_tmp"

    if args.prepare_only or not meta_path.exists() or not in_path.exists():
        entries = prepare_graphs(scratch)
        if args.prepare_only:
            return
    else:
        with open(meta_path, encoding="utf-8") as f:
            entries = json.load(f)

    if not args.skip_engine:
        if tmp_rings_dir.exists():
            shutil.rmtree(tmp_rings_dir)
        tmp_rings_dir.mkdir(parents=True, exist_ok=True)
        cmd = [
            str(ENGINE_EXE),
            "--in", str(in_path),
            "--betti-out", str(betti_out),
            "--ring-summary-out", str(ring_out),
            "--ring-dir", str(tmp_rings_dir),
            "--max-ring-betti", str(args.max_ring_betti),
            "--max-ring-dump-betti", str(args.max_ring_dump_betti),
            "--torsion-max-n", "5",
            "--threads", str(args.threads),
        ]
        print("Running:", " ".join(cmd), flush=True)
        t0 = time.time()
        subprocess.run(cmd, check=True)
        print(f"Engine finished in {time.time() - t0:.2f}s", flush=True)

    # Load engine outputs
    betti_map: dict[str, dict[str, Any]] = {}
    with open(betti_out, encoding="utf-8") as f:
        for line in f:
            if line.strip():
                obj = json.loads(line)
                betti_map[obj["id"]] = obj

    ring_map: dict[str, dict[str, Any]] = {}
    if ring_out.exists():
        with open(ring_out, encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    obj = json.loads(line)
                    ring_map[obj["id"]] = obj

    # Merge into canonical catalog entries
    merged: list[dict[str, Any]] = []
    by_id: dict[str, dict[str, Any]] = {}
    torsion_found: list[dict[str, Any]] = []
    non_granular: list[dict[str, Any]] = []
    non_unimodal: list[dict[str, Any]] = []
    non_log_concave: list[dict[str, Any]] = []
    prime_mismatches = 0

    for m_entry in entries:
        gid = m_entry["id"]
        if gid not in betti_map:
            continue
        bobj = betti_map[gid]
        assert bobj["canonInt"] == m_entry["canonInt"], f"canonInt mismatch on {gid}: {bobj['canonInt']} != {m_entry['canonInt']}"
        assert bobj["g6"] == m_entry["g6"], f"g6 mismatch on {gid}: {bobj['g6']} != {m_entry['g6']}"
        if bobj["primeMismatch"]:
            prime_mismatches += 1
        if bobj["torsion"]:
            torsion_found.append({"id": gid, "name": m_entry["name"], "n": m_entry["n"], "torsion": bobj["torsion"]})

        bvec = bobj["betti"]
        uni = is_unimodal(bvec)
        lc = is_log_concave(bvec)
        gran = bool(bobj["granular"])
        rec: dict[str, Any] = {
            **m_entry,
            "total": bobj["total"],
            "betti": bvec,
            "ess": bobj["ess"],
            "bigraded": bobj["bigraded"],
            "euler": sum(((-1) ** p) * bvec[p] for p in range(len(bvec))),
            "essEuler": sum(((-1) ** p) * bobj["ess"][p] for p in range(len(bobj["ess"]))),
            "granular": gran,
            "strictlyBasicGranular": bool(bobj["strictlyBasicGranular"]),
            "unimodal": uni,
            "logConcave": lc,
            "autSize": bobj["autSize"],
            "orbits": bobj["orbits"],
            "maxBlockDim": bobj["maxBlockDim"],
            "pdOk": bool(bobj["pdOk"]),
            "primeMismatch": bool(bobj["primeMismatch"]),
            "hasRing": False,
            "hasRingFile": False,
        }
        if not gran:
            rec["nonGranMu"] = bobj["nonGranMu"]
            rec["nonGranInfo"] = bobj["nonGranInfo"]
            non_granular.append({"id": gid, "name": m_entry["name"], "n": m_entry["n"], "m": m_entry["m"], "mu": bobj["nonGranMu"], "info": bobj["nonGranInfo"], "isTree": m_entry["isTree"]})
        if not uni:
            non_unimodal.append({"id": gid, "name": m_entry["name"], "n": m_entry["n"], "m": m_entry["m"], "total": bobj["total"]})
        if not lc:
            non_log_concave.append({"id": gid, "name": m_entry["name"], "n": m_entry["n"], "m": m_entry["m"], "total": bobj["total"]})

        if gid in ring_map:
            robj = ring_map[gid]
            rec["hasRing"] = True
            rec["hasRingFile"] = bool(robj["hasTable"])
            rec["indec"] = robj["indec"]
            rec["genDegree"] = robj["genDegree"]
            rec["cupLength"] = robj["cupLength"]
            rec["nzCups"] = robj["nzCups"]
            rec["nzCupsPos"] = robj["nzCupsPos"]
            rec["maxDen"] = robj["maxDen"]
            rec["pdVerified"] = bool(robj["pdVerified"])
            rec["ratOk"] = bool(robj["ratOk"])
            rec["nonFormalWitness"] = robj["nonFormalWitness"]

        merged.append(rec)
        by_id[gid] = rec

    # Cross-verification
    vrep = verify_all(by_id, merged)
    print("\n=== CROSS-VERIFICATION ===")
    print(f"Graphs verified: {len(merged)}")
    print(f"PD: {vrep['pdPassed']} | Euler: {vrep['eulerPassed']} | b0: {vrep['b0Passed']} | b1: {vrep['b1Passed']}")
    print(f"b2 PT: {vrep['b2PouseeleTiraoPassed']} | b3 ABGGLP: {vrep['b3ABGGLPPassed']}")
    print(f"Paths passed ({len(vrep['pathsPassed'])}): {vrep['pathsPassed']}")
    print(f"Stars passed ({len(vrep['starsPassed'])}): {vrep['starsPassed']}")
    print(f"Lean AtlasCerts passed ({len(vrep['atlasCertsPassed'])}/23)")
    print(f"Prime mismatches: {prime_mismatches}")
    print(f"Torsion on n<=5 (p in {{2,3,5}}): {len(torsion_found)} graphs")
    print(f"Non-granular: {len(non_granular)} | Non-unimodal: {len(non_unimodal)} | Non-log-concave: {len(non_log_concave)}")
    if vrep["errors"]:
        print("ERRORS:", vrep["errors"][:20])

    # Copy ring files into wiki/public/data/rings/ while enforcing < 20 MB total budget
    if RINGS_DIR.exists():
        shutil.rmtree(RINGS_DIR)
    RINGS_DIR.mkdir(parents=True, exist_ok=True)

    # First compute catalog size without bigraded? Keep bigraded for n<=6 and bonus sweeps,
    # or check exact size with ALL bigraded included!
    summary = {
        "schemaVersion": "1.0",
        "canonOrder": "column-major MSB-first upper-triangular adjacency bitmask (matches McKay graph6)",
        "primes": [2147483647, 2147483629],
        "torsionPrimesChecked": [2, 3, 5],
        "torsionMaxN": 5,
        "counts": {
            "total": len(merged),
            "byN": {str(k): v for k, v in sorted(Counter(e["n"] for e in merged).items())},
            "atlasN1to7": sum(1 for e in merged if e["sweep"] == "atlas"),
            "treesN8": sum(1 for e in merged if e["sweep"] == "tree-sweep" and e["n"] == 8),
            "treesN9": sum(1 for e in merged if e["sweep"] == "tree-sweep" and e["n"] == 9),
            "cycles": sorted([e["name"] for e in merged if e["isCycle"]], key=lambda s: int(s.split("_")[1])),
            "withRingInvariants": sum(1 for e in merged if e["hasRing"]),
            "withRingFiles": 0,
            "nonGranular": len(non_granular),
            "nonUnimodal": len(non_unimodal),
            "nonLogConcave": len(non_log_concave),
            "torsionGraphsNle5": len(torsion_found),
            "primeMismatches": prime_mismatches,
        },
        "findings": {
            "smallestNonGranular": non_granular[:10],
            "smallestNonGranularTree": [x for x in non_granular if x["isTree"]][:10],
            "cyclesGranular": {e["name"]: e["granular"] for e in sorted((x for x in merged if x["isCycle"]), key=lambda x: x["n"])},
            "torsionFound": torsion_found[:20],
            "nonUnimodalSample": non_unimodal[:10],
            "nonLogConcaveSample": non_log_concave[:10],
        },
        "verification": {
            "pdPassed": vrep["pdPassed"],
            "eulerPassed": vrep["eulerPassed"],
            "b0Passed": vrep["b0Passed"],
            "b1Passed": vrep["b1Passed"],
            "b2PouseeleTiraoPassed": vrep["b2PouseeleTiraoPassed"],
            "b3ABGGLPPassed": vrep["b3ABGGLPPassed"],
            "pathsPassed": len(vrep["pathsPassed"]),
            "starsPassed": len(vrep["starsPassed"]),
            "atlasCertsPassed": len(vrep["atlasCertsPassed"]),
            "errors": len(vrep["errors"]),
        },
        "graphs": merged,
    }

    CATALOG_OUT.parent.mkdir(parents=True, exist_ok=True)
    with open(CATALOG_OUT, "w", encoding="utf-8", newline="\n") as f:
        json.dump(summary, f, separators=(",", ":"))
    cat_bytes = CATALOG_OUT.stat().st_size

    # Budget remaining for ring JSON files: 19.0 MB hard cap (margin under 20 MB!)
    budget = int(19.0 * 1024 * 1024) - cat_bytes
    if budget < 0:
        # Strip bigraded from n==7 entries in catalog? Wait: keep bigraded in per-graph files!
        print(f"Catalog {cat_bytes/1e6:.2f} MB exceeds 19 MB; moving n=7 bigraded into ring files / compacting...")
        for e in summary["graphs"]:
            if e["n"] == 7 and e["sweep"] == "atlas":
                e.pop("bigraded", None)
        with open(CATALOG_OUT, "w", encoding="utf-8", newline="\n") as f:
            json.dump(summary, f, separators=(",", ":"))
        cat_bytes = CATALOG_OUT.stat().st_size
        budget = int(19.0 * 1024 * 1024) - cat_bytes

    # Copy ring files in ascending (n, total) order until budget reached
    used_rings = 0
    kept_ring_files = 0
    candidates = sorted(
        (e for e in merged if e["hasRingFile"]),
        key=lambda e: (e["n"], e["total"], e["canonInt"]),
    )
    for e in candidates:
        src = tmp_rings_dir / f"{e['id']}.json"
        if not src.exists():
            e["hasRingFile"] = False
            continue
        sz = src.stat().st_size
        if used_rings + sz <= budget:
            shutil.copy2(src, RINGS_DIR / src.name)
            used_rings += sz
            kept_ring_files += 1
        else:
            e["hasRingFile"] = False

    summary["counts"]["withRingFiles"] = kept_ring_files
    with open(CATALOG_OUT, "w", encoding="utf-8", newline="\n") as f:
        json.dump(summary, f, separators=(",", ":"))
    cat_bytes = CATALOG_OUT.stat().st_size
    total_bytes = cat_bytes + dir_size_bytes(RINGS_DIR)
    print(f"\nStorage: catalog={cat_bytes/1e6:.2f} MB + rings({kept_ring_files} files)={used_rings/1e6:.2f} MB = {total_bytes/1e6:.2f} MB (limit 20 MB)")
    if vrep["errors"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
