#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

static constexpr uint32_t P1 = 2147483647u; // 2^31 - 1 (prime)
static constexpr uint32_t P2 = 2147483629u; // prime

inline uint32_t addmod(uint32_t a, uint32_t b, uint32_t p) {
    uint32_t c = a + b;
    return c >= p ? c - p : c;
}

inline uint32_t submod(uint32_t a, uint32_t b, uint32_t p) {
    return a >= b ? a - b : a + p - b;
}

inline uint32_t mulmod(uint32_t a, uint32_t b, uint32_t p) {
    return static_cast<uint32_t>((static_cast<uint64_t>(a) * b) % p);
}

inline uint32_t mod_signed(int64_t x, uint32_t p) {
    int64_t r = x % static_cast<int64_t>(p);
    if (r < 0) r += p;
    return static_cast<uint32_t>(r);
}

uint32_t invmod(uint32_t a, uint32_t p) {
    // Extended Euclidean algorithm
    int64_t t = 0, newt = 1;
    int64_t r = p, newr = a;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt;
        t = newt;
        newt = tmp;
        tmp = r - q * newr;
        r = newr;
        newr = tmp;
    }
    if (r != 1) {
        std::cerr << "FATAL: invmod failed for " << a << " mod " << p << "\n";
        std::exit(2);
    }
    if (t < 0) t += p;
    return static_cast<uint32_t>(t);
}

struct Rat {
    int64_t num = 0;
    int64_t den = 1;
    bool ok = false;
};

Rat rat_reconstruct(uint32_t r1, uint32_t r2) {
    static const uint32_t inv_p1_mod_p2 = invmod(P1 % P2, P2);
    uint32_t diff = submod(r2, r1 % P2, P2);
    uint32_t k = mulmod(diff, inv_p1_mod_p2, P2);
    __uint128_t M = static_cast<__uint128_t>(P1) * static_cast<__uint128_t>(P2);
    __uint128_t x = static_cast<__uint128_t>(r1) + static_cast<__uint128_t>(P1) * static_cast<__uint128_t>(k);
    if (x == 0) return {0, 1, true};

    // Extended Euclidean rational reconstruction with bound B = floor(sqrt(M/2))
    static const __uint128_t BOUND = 1518500242ULL; // <= sqrt(P1*P2/2)
    __int128 r0 = static_cast<__int128>(M), r1e = static_cast<__int128>(x);
    __int128 t0 = 0, t1 = 1;
    while (r1e > static_cast<__int128>(BOUND)) {
        __int128 q = r0 / r1e;
        __int128 nr = r0 - q * r1e;
        __int128 nt = t0 - q * t1;
        r0 = r1e;
        r1e = nr;
        t0 = t1;
        t1 = nt;
    }
    __int128 num = r1e;
    __int128 den = t1;
    if (den < 0) {
        num = -num;
        den = -den;
    }
    if (den == 0 || den > static_cast<__int128>(BOUND)) return {0, 1, false};
    if (num < 0 && -num > static_cast<__int128>(BOUND)) return {0, 1, false};
    if (num > 0 && num > static_cast<__int128>(BOUND)) return {0, 1, false};
    // Verify against P1 and P2
    uint32_t d1 = static_cast<uint32_t>(den % P1);
    uint32_t d2 = static_cast<uint32_t>(den % P2);
    if (d1 == 0 || d2 == 0) return {0, 1, false};
    int64_t n64 = static_cast<int64_t>(num);
    int64_t d64 = static_cast<int64_t>(den);
    if (mulmod(d1, r1, P1) != mod_signed(n64, P1)) return {0, 1, false};
    if (mulmod(d2, r2, P2) != mod_signed(n64, P2)) return {0, 1, false};
    // Reduce gcd
    auto igcd = [](int64_t a, int64_t b) {
        if (a < 0) a = -a;
        while (b != 0) {
            int64_t t = a % b;
            a = b;
            b = t;
        }
        return a;
    };
    int64_t g = igcd(n64, d64);
    return {n64 / g, d64 / g, true};
}

std::string rat_to_str(const Rat& r) {
    if (r.den == 1) return std::to_string(r.num);
    return std::to_string(r.num) + "/" + std::to_string(r.den);
}

// ============================================================
// Graph representation, exact canonicalization (column-major MSB-first = graph6 order), Aut(G)
// ============================================================

static constexpr int MAXN = 12;

struct Graph {
    std::string id;
    int n = 0;
    int m = 0;
    uint16_t adj[MAXN] = {};
    uint8_t deg[MAXN] = {};
    std::vector<std::pair<int, int>> edges;
    uint64_t canonInt = 0;
    std::string g6;
    std::vector<std::array<uint8_t, MAXN>> auts; // capped at 5040
    bool aut_complete = false;
    bool is_connected = true;
};

std::string mask_to_g6(int n, uint64_t mask) {
    int nbits = n * (n - 1) / 2;
    std::string s;
    s.push_back(static_cast<char>(n + 63));
    int nchunks = (nbits + 5) / 6;
    for (int c = 0; c < nchunks; ++c) {
        int v = 0;
        for (int b = 0; b < 6; ++b) {
            int idx = c * 6 + b;
            int bit = 0;
            if (idx < nbits) {
                bit = static_cast<int>((mask >> (nbits - 1 - idx)) & 1u);
            }
            v = (v << 1) | bit;
        }
        s.push_back(static_cast<char>(v + 63));
    }
    return s;
}

// Exact minimum column-major MSB-first upper-triangular adjacency bitmask over S_n
// Uses branch-and-bound with prefix pruning + twin symmetry breaking.
uint64_t exact_canon_int(int n, const uint16_t* adj) {
    if (n <= 1) return 0;
    int m = 0;
    uint8_t deg[MAXN] = {};
    for (int i = 0; i < n; ++i) {
        deg[i] = static_cast<uint8_t>(__builtin_popcount(adj[i]));
        m += deg[i];
    }
    m /= 2;
    if (m == 0) return 0;
    int nbits = n * (n - 1) / 2;
    uint64_t full = (nbits == 64) ? ~uint64_t(0) : ((uint64_t(1) << nbits) - 1);
    if (m == nbits) return full;

    // Seed best with a greedy ordering (prefer low-degree / non-adjacent vertices early)
    int best_perm[MAXN];
    uint8_t used_seed[MAXN] = {};
    for (int pos = 0; pos < n; ++pos) {
        int pick = -1;
        uint32_t best_col = ~0u;
        int best_deg = 100;
        for (int v = 0; v < n; ++v) {
            if (used_seed[v]) continue;
            uint32_t col = 0;
            for (int i = 0; i < pos; ++i) {
                col = (col << 1) | ((adj[v] >> best_perm[i]) & 1u);
            }
            if (col < best_col || (col == best_col && deg[v] < best_deg)) {
                best_col = col;
                best_deg = deg[v];
                pick = v;
            }
        }
        best_perm[pos] = pick;
        used_seed[pick] = 1;
    }
    uint64_t best = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            best = (best << 1) | ((adj[best_perm[j]] >> best_perm[i]) & 1u);
        }
    }

    int perm[MAXN];
    uint16_t placed_mask = 0;
    uint64_t best_col_arr[MAXN];
    auto refresh_cols = [&](uint64_t b) {
        int shift = 0;
        for (int pos = n - 1; pos >= 1; --pos) {
            uint64_t maskp = (uint64_t(1) << pos) - 1;
            best_col_arr[pos] = (b >> shift) & maskp;
            shift += pos;
        }
        best_col_arr[0] = 0;
    };
    refresh_cols(best);

    auto dfs = [&](auto&& self, int pos, bool tight, uint64_t cur) -> void {
        if (pos == n) {
            if (cur < best) {
                best = cur;
                refresh_cols(best);
            }
            return;
        }
        // Build candidate list sorted by column signature to already-placed vertices
        struct Cand {
            uint32_t col;
            uint16_t rem_adj;
            uint8_t v;
        };
        Cand cands[MAXN];
        int nc = 0;
        uint16_t rem_mask = static_cast<uint16_t>(((1u << n) - 1u) & ~placed_mask);
        uint32_t limit = tight ? static_cast<uint32_t>(best_col_arr[pos]) : ~0u;
        for (int v = 0; v < n; ++v) {
            if (placed_mask & (1u << v)) continue;
            uint32_t col = 0;
            for (int i = 0; i < pos; ++i) {
                col = (col << 1) | ((adj[v] >> perm[i]) & 1u);
            }
            if (tight && col > limit) continue;
            cands[nc++] = {col, static_cast<uint16_t>(adj[v] & rem_mask), static_cast<uint8_t>(v)};
        }
        if (nc == 0) return;
        std::sort(cands, cands + nc, [](const Cand& a, const Cand& b) {
            if (a.col != b.col) return a.col < b.col;
            int pa = __builtin_popcount(a.rem_adj);
            int pb = __builtin_popcount(b.rem_adj);
            if (pa != pb) return pa < pb;
            return a.v < b.v;
        });

        // Twin symmetry breaking among remaining vertices: two candidates u, v are equivalent
        // if col(u) == col(v) and their neighborhoods in rem_mask \ {u, v} coincide.
        for (int idx = 0; idx < nc; ++idx) {
            uint32_t col = cands[idx].col;
            if (tight && col > best_col_arr[pos]) break;
            uint8_t v = cands[idx].v;
            bool skip_twin = false;
            for (int prev = 0; prev < idx; ++prev) {
                if (cands[prev].col != col) continue;
                uint8_t u = cands[prev].v;
                uint16_t both = static_cast<uint16_t>((1u << u) | (1u << v));
                if ((cands[prev].rem_adj & ~both) == (cands[idx].rem_adj & ~both)) {
                    skip_twin = true;
                    break;
                }
            }
            if (skip_twin) continue;
            perm[pos] = v;
            placed_mask |= static_cast<uint16_t>(1u << v);
            bool next_tight = tight && (col == best_col_arr[pos]);
            uint64_t next_cur = (pos == 0) ? 0 : ((cur << pos) | col);
            self(self, pos + 1, next_tight, next_cur);
            placed_mask &= static_cast<uint16_t>(~(1u << v));
        }
    };

    dfs(dfs, 0, true, 0);
    return best;
}

// Compute exact Aut(G) via color-refinement-guided backtracking (capped at max_auts)
void compute_aut(Graph& G, size_t max_auts = 5040) {
    G.auts.clear();
    int n = G.n;
    // Fast path for complete or empty graphs
    int m = G.m;
    if (n <= 7 && (m == 0 || m == n * (n - 1) / 2)) {
        std::array<uint8_t, MAXN> p{};
        for (int i = 0; i < n; ++i) p[i] = static_cast<uint8_t>(i);
        do {
            G.auts.push_back(p);
            if (G.auts.size() >= max_auts) break;
        } while (std::next_permutation(p.begin(), p.begin() + n));
        G.aut_complete = (G.auts.size() < max_auts) || (n <= 7);
        return;
    }

    // Color refinement to prune
    std::array<int, MAXN> col{};
    for (int i = 0; i < n; ++i) col[i] = G.deg[i];
    for (int iter = 0; iter < n; ++iter) {
        std::vector<std::pair<std::vector<int>, int>> sigs(n);
        for (int i = 0; i < n; ++i) {
            std::vector<int> s;
            s.push_back(col[i]);
            std::vector<int> nbrs;
            for (int j = 0; j < n; ++j)
                if (G.adj[i] & (1u << j)) nbrs.push_back(col[j]);
            std::sort(nbrs.begin(), nbrs.end());
            s.insert(s.end(), nbrs.begin(), nbrs.end());
            sigs[i] = {s, i};
        }
        std::sort(sigs.begin(), sigs.end());
        std::array<int, MAXN> ncol{};
        int curc = 0;
        for (int i = 0; i < n; ++i) {
            if (i > 0 && sigs[i].first != sigs[i - 1].first) curc++;
            ncol[sigs[i].second] = curc;
        }
        if (ncol == col) break;
        col = ncol;
    }

    std::vector<int> by_col[MAXN];
    for (int i = 0; i < n; ++i) by_col[col[i]].push_back(i);

    std::array<uint8_t, MAXN> perm{};
    uint16_t used = 0;
    bool hit_cap = false;

    auto dfs = [&](auto&& self, int pos) -> void {
        if (hit_cap) return;
        if (pos == n) {
            G.auts.push_back(perm);
            if (G.auts.size() >= max_auts) hit_cap = true;
            return;
        }
        int c = col[pos];
        for (int v : by_col[c]) {
            if (used & (1u << v)) continue;
            bool ok = true;
            for (int i = 0; i < pos; ++i) {
                int a1 = (G.adj[pos] >> i) & 1;
                int a2 = (G.adj[v] >> perm[i]) & 1;
                if (a1 != a2) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            perm[pos] = static_cast<uint8_t>(v);
            used |= static_cast<uint16_t>(1u << v);
            self(self, pos + 1);
            used &= static_cast<uint16_t>(~(1u << v));
            if (hit_cap) return;
        }
    };
    dfs(dfs, 0);
    G.aut_complete = !hit_cap;
}

bool check_connected(const Graph& G) {
    if (G.n <= 1) return true;
    uint16_t vis = 1;
    int q[MAXN], qh = 0, qt = 0;
    q[qt++] = 0;
    while (qh < qt) {
        int u = q[qh++];
        uint16_t nb = G.adj[u] & ~vis;
        while (nb) {
            int v = __builtin_ctz(nb);
            nb &= nb - 1;
            vis |= static_cast<uint16_t>(1u << v);
            q[qt++] = v;
        }
    }
    return qt == G.n;
}

Graph build_graph(const std::string& id, int n, const std::vector<std::pair<int, int>>& raw_edges) {
    Graph G;
    G.id = id;
    G.n = n;
    for (auto [u, v] : raw_edges) {
        if (u == v || u < 0 || v < 0 || u >= n || v >= n) continue;
        if (!(G.adj[u] & (1u << v))) {
            G.adj[u] |= static_cast<uint16_t>(1u << v);
            G.adj[v] |= static_cast<uint16_t>(1u << u);
        }
    }
    for (int u = 0; u < n; ++u) {
        G.deg[u] = static_cast<uint8_t>(__builtin_popcount(G.adj[u]));
        for (int v = u + 1; v < n; ++v) {
            if (G.adj[u] & (1u << v)) G.edges.push_back({u, v});
        }
    }
    G.m = static_cast<int>(G.edges.size());
    G.is_connected = check_connected(G);
    G.canonInt = (n <= 11) ? exact_canon_int(n, G.adj) : 0;
    G.g6 = (n <= 11) ? mask_to_g6(n, G.canonInt) : "";
    return G;
}

Graph induced_subgraph(const Graph& G, uint16_t smask) {
    int verts[MAXN], k = 0;
    for (int i = 0; i < G.n; ++i) {
        if (smask & (1u << i)) {
            verts[k++] = i;
        }
    }
    std::vector<std::pair<int, int>> es;
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            if (G.adj[verts[i]] & (1u << verts[j])) es.push_back({i, j});
        }
    }
    return build_graph("", k, es);
}

// ============================================================
// Fast Sparse + Dense GF(p) Matrix Rank Solver
// ============================================================

using SparseVec = std::vector<std::pair<int, uint32_t>>;

int dense_rank(std::vector<uint32_t>& mat, int R, int C, uint32_t p) {
    int rank = 0;
    for (int c = 0; c < C && rank < R; ++c) {
        int piv = -1;
        for (int r = rank; r < R; ++r) {
            if (mat[static_cast<size_t>(r) * C + c] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != rank) {
            uint32_t* a = &mat[static_cast<size_t>(rank) * C + c];
            uint32_t* b = &mat[static_cast<size_t>(piv) * C + c];
            for (int j = c; j < C; ++j) std::swap(a[j - c], b[j - c]);
        }
        uint32_t* prow = &mat[static_cast<size_t>(rank) * C];
        uint32_t inv = invmod(prow[c], p);
        for (int j = c; j < C; ++j) {
            if (prow[j] != 0) prow[j] = mulmod(prow[j], inv, p);
        }
        for (int r = rank + 1; r < R; ++r) {
            uint32_t* crow = &mat[static_cast<size_t>(r) * C];
            uint32_t f = crow[c];
            if (f == 0) continue;
            uint32_t negf = p - f;
            crow[c] = 0;
            for (int j = c + 1; j < C; ++j) {
                if (prow[j] != 0) {
                    uint64_t val = static_cast<uint64_t>(crow[j]) + static_cast<uint64_t>(negf) * prow[j];
                    crow[j] = static_cast<uint32_t>(val % p);
                }
            }
        }
        rank++;
    }
    return rank;
}

// Compute exact rank of sparse matrix (rows[0..nrows-1] over 0..ncols-1) mod p
int sparse_matrix_rank(int nrows, int ncols, const std::vector<SparseVec>& orig_rows, uint32_t p) {
    if (nrows == 0 || ncols == 0) return 0;

    // Make mutable row copy (coalescing any duplicates)
    std::vector<SparseVec> rows(nrows);
    std::vector<int> row_nnz(nrows, 0);
    std::vector<int> col_deg(ncols, 0);
    std::vector<std::vector<int>> col_rows(ncols);

    for (int r = 0; r < nrows; ++r) {
        if (orig_rows[r].empty()) continue;
        rows[r] = orig_rows[r];
        row_nnz[r] = static_cast<int>(rows[r].size());
        for (auto [c, v] : rows[r]) {
            col_deg[c]++;
            col_rows[c].push_back(r);
        }
    }

    std::vector<uint8_t> row_alive(nrows, 1), col_alive(ncols, 1);
    std::vector<int> q_row, q_col;
    for (int r = 0; r < nrows; ++r) {
        if (row_nnz[r] == 0) row_alive[r] = 0;
        else if (row_nnz[r] == 1) q_row.push_back(r);
    }
    for (int c = 0; c < ncols; ++c) {
        if (col_deg[c] == 0) col_alive[c] = 0;
        else if (col_deg[c] == 1) q_col.push_back(c);
    }

    auto kill_col = [&](int c) {
        if (!col_alive[c]) return;
        col_alive[c] = 0;
        for (int r : col_rows[c]) {
            if (!row_alive[r]) continue;
            row_nnz[r]--;
            if (row_nnz[r] == 0) row_alive[r] = 0;
            else if (row_nnz[r] == 1) q_row.push_back(r);
        }
    };

    auto kill_row = [&](int r) {
        if (!row_alive[r]) return;
        row_alive[r] = 0;
        for (auto [c, v] : rows[r]) {
            if (!col_alive[c]) continue;
            col_deg[c]--;
            if (col_deg[c] == 0) col_alive[c] = 0;
            else if (col_deg[c] == 1) q_col.push_back(c);
        }
    };

    int rank = 0;
    while (!q_row.empty() || !q_col.empty()) {
        while (!q_row.empty()) {
            int r = q_row.back();
            q_row.pop_back();
            if (!row_alive[r] || row_nnz[r] != 1) continue;
            int piv_c = -1;
            for (auto [c, v] : rows[r]) {
                if (col_alive[c]) {
                    piv_c = c;
                    break;
                }
            }
            if (piv_c == -1) {
                row_alive[r] = 0;
                continue;
            }
            rank++;
            row_alive[r] = 0;
            kill_col(piv_c);
        }
        while (!q_col.empty() && q_row.empty()) {
            int c = q_col.back();
            q_col.pop_back();
            if (!col_alive[c] || col_deg[c] != 1) continue;
            int piv_r = -1;
            for (int r : col_rows[c]) {
                if (row_alive[r]) {
                    piv_r = r;
                    break;
                }
            }
            if (piv_r == -1) {
                col_alive[c] = 0;
                continue;
            }
            rank++;
            col_alive[c] = 0;
            kill_row(piv_r);
        }
    }

    // Remap remaining active rows/cols
    std::vector<int> rmap(nrows, -1), cmap(ncols, -1);
    int R = 0, C = 0;
    for (int r = 0; r < nrows; ++r)
        if (row_alive[r]) rmap[r] = R++;
    for (int c = 0; c < ncols; ++c)
        if (col_alive[c]) cmap[c] = C++;
    if (R == 0 || C == 0) return rank;

    std::vector<SparseVec> srows(R);
    size_t nnz = 0;
    for (int r = 0; r < nrows; ++r) {
        int nr = rmap[r];
        if (nr < 0) continue;
        for (auto [c, v] : rows[r]) {
            int nc = cmap[c];
            if (nc >= 0 && v != 0) {
                srows[nr].push_back({nc, v});
                nnz++;
            }
        }
    }

    // If small/dense enough, jump directly to dense Gaussian elimination
    if (static_cast<int64_t>(R) * C <= 2500000LL) {
        if (R <= C) {
            std::vector<uint32_t> mat(static_cast<size_t>(R) * C, 0);
            for (int r = 0; r < R; ++r)
                for (auto [c, v] : srows[r]) mat[static_cast<size_t>(r) * C + c] = v;
            return rank + dense_rank(mat, R, C, p);
        } else {
            std::vector<uint32_t> mat(static_cast<size_t>(C) * R, 0);
            for (int r = 0; r < R; ++r)
                for (auto [c, v] : srows[r]) mat[static_cast<size_t>(c) * R + r] = v;
            return rank + dense_rank(mat, C, R, p);
        }
    }

    // Sparse Gaussian elimination with sparse pivot rows & Markowitz-style shortest-row pivot
    // Maintain column-to-active-row index via sparse vectors (lazy)
    std::vector<uint8_t> active(R, 1);
    std::vector<uint8_t> cused(C, 0);
    std::vector<std::vector<int>> c2r(C);
    std::vector<int> ccount(C, 0);
    for (int r = 0; r < R; ++r) {
        for (auto [c, v] : srows[r]) {
            c2r[c].push_back(r);
            ccount[c]++;
        }
    }

    std::vector<uint32_t> acc(C, 0);
    std::vector<uint8_t> in_touched(C, 0);
    std::vector<int> touched;
    touched.reserve(C);

    int remR = R, remC = C;
    while (remR > 0 && remC > 0) {
        // Check switch to dense
        if (static_cast<int64_t>(remR) * remC <= 2500000LL) {
            std::vector<int> ar, ac(C, -1);
            ar.reserve(remR);
            int nc = 0;
            for (int c = 0; c < C; ++c)
                if (!cused[c] && ccount[c] > 0) ac[c] = nc++;
            for (int r = 0; r < R; ++r)
                if (active[r] && !srows[r].empty()) ar.push_back(r);
            int dR = static_cast<int>(ar.size()), dC = nc;
            if (dR == 0 || dC == 0) break;
            if (dR <= dC) {
                std::vector<uint32_t> mat(static_cast<size_t>(dR) * dC, 0);
                for (int i = 0; i < dR; ++i)
                    for (auto [c, v] : srows[ar[i]])
                        if (ac[c] >= 0) mat[static_cast<size_t>(i) * dC + ac[c]] = v;
                return rank + dense_rank(mat, dR, dC, p);
            } else {
                std::vector<uint32_t> mat(static_cast<size_t>(dC) * dR, 0);
                for (int i = 0; i < dR; ++i)
                    for (auto [c, v] : srows[ar[i]])
                        if (ac[c] >= 0) mat[static_cast<size_t>(ac[c]) * dR + i] = v;
                return rank + dense_rank(mat, dC, dR, p);
            }
        }

        // Find minimum Markowitz cost pivot among shortest rows (sample up to 64 rows for speed)
        int best_r = -1, best_c = -1;
        int64_t best_cost = std::numeric_limits<int64_t>::max();
        int best_rlen = std::numeric_limits<int>::max();
        for (int r = 0; r < R; ++r) {
            if (!active[r]) continue;
            int rl = static_cast<int>(srows[r].size());
            if (rl == 0) {
                active[r] = 0;
                remR--;
                continue;
            }
            if (rl == 1) {
                best_r = r;
                best_c = srows[r][0].first;
                break;
            }
            if (rl <= best_rlen + 2) {
                for (auto [c, v] : srows[r]) {
                    int64_t cost = static_cast<int64_t>(rl - 1) * (ccount[c] - 1);
                    if (cost < best_cost) {
                        best_cost = cost;
                        best_r = r;
                        best_c = c;
                        best_rlen = rl;
                    }
                }
            }
            if (best_cost == 0) break;
        }
        if (best_r == -1) break;

        // Pivot on (best_r, best_c)
        active[best_r] = 0;
        cused[best_c] = 1;
        remR--;
        remC--;
        rank++;

        uint32_t pv = 0;
        for (auto [c, v] : srows[best_r]) {
            ccount[c]--;
            if (c == best_c) pv = v;
        }
        uint32_t inv_pv = invmod(pv, p);
        SparseVec prow;
        prow.reserve(srows[best_r].size());
        for (auto [c, v] : srows[best_r]) {
            if (c != best_c) prow.push_back({c, mulmod(v, inv_pv, p)});
        }
        srows[best_r].clear();

        // Eliminate best_c from all other active rows containing best_c
        std::vector<int> targets;
        targets.swap(c2r[best_c]);
        for (int r : targets) {
            if (!active[r]) continue;
            uint32_t f = 0;
            bool found = false;
            for (auto [c, v] : srows[r]) {
                if (c == best_c) {
                    f = v;
                    found = true;
                    break;
                }
            }
            if (!found || f == 0) continue;
            if (prow.empty()) {
                // Just remove best_c from srows[r]
                for (size_t i = 0; i < srows[r].size(); ++i) {
                    if (srows[r][i].first == best_c) {
                        srows[r][i] = srows[r].back();
                        srows[r].pop_back();
                        break;
                    }
                }
                if (srows[r].empty()) {
                    active[r] = 0;
                    remR--;
                }
                continue;
            }
            uint32_t negf = p - f;
            touched.clear();
            for (auto [c, v] : srows[r]) {
                ccount[c]--;
                if (c == best_c) continue;
                acc[c] = v;
                in_touched[c] = 1;
                touched.push_back(c);
            }
            for (auto [c, v] : prow) {
                if (!in_touched[c]) {
                    acc[c] = mulmod(negf, v, p);
                    in_touched[c] = 1;
                    touched.push_back(c);
                } else {
                    uint64_t val = static_cast<uint64_t>(acc[c]) + static_cast<uint64_t>(negf) * v;
                    acc[c] = static_cast<uint32_t>(val % p);
                }
            }
            srows[r].clear();
            for (int c : touched) {
                uint32_t v = acc[c];
                acc[c] = 0;
                in_touched[c] = 0;
                if (v != 0) {
                    srows[r].push_back({c, v});
                    ccount[c]++;
                    c2r[c].push_back(r);
                }
            }
            if (srows[r].empty()) {
                active[r] = 0;
                remR--;
            }
        }
    }
    return rank;
}

// ============================================================
// Exact Multidegree Differential Builder
// ============================================================

inline uint64_t pack_mu(const uint8_t* mu, int n) {
    uint64_t key = 0;
    for (int i = 0; i < n; ++i) {
        key |= (static_cast<uint64_t>(mu[i]) << (4 * i));
    }
    return key;
}

inline void unpack_mu(uint64_t key, int n, uint8_t* mu) {
    for (int i = 0; i < n; ++i) {
        mu[i] = static_cast<uint8_t>((key >> (4 * i)) & 0xFu);
    }
}

// Differential action on a single basis monomial `mask` (bit 0..n-1 = vertices, bit n..n+m-1 = edges).
// Appends (out_mask, sign) with sign = +1 or -1.
inline void diff_monomial(const Graph& G, uint32_t mask, std::vector<std::pair<uint32_t, int>>& out) {
    out.clear();
    uint32_t edge_bits = mask >> G.n;
    while (edge_bits) {
        int e = __builtin_ctz(edge_bits);
        edge_bits &= edge_bits - 1;
        auto [u, v] = G.edges[e];
        if ((mask & (1u << u)) || (mask & (1u << v))) continue;
        int ebit = G.n + e;
        uint32_t rest = mask ^ (1u << ebit);
        int pos = __builtin_popcount(mask & ((1u << ebit) - 1u));
        int inv_u = __builtin_popcount(rest & ((1u << u) - 1u));
        int inv_v = __builtin_popcount(rest & ((1u << v) - 1u));
        int s = ((pos + inv_u + inv_v) & 1) ? -1 : 1;
        uint32_t target = rest | (1u << u) | (1u << v);
        out.push_back({target, s});
    }
}

// Generate all basis masks of graph G with EXACT vertex multidegree mu[0..n-1]
// Grouped by degree p in 0..dim.
void gen_block_basis(const Graph& G, const uint8_t* target_mu,
                     std::vector<std::vector<uint32_t>>& by_p) {
    int n = G.n, m = G.m;
    int dim = n + m;
    by_p.assign(dim + 1, {});
    // Remaining budget of vertices + edges touching each vertex
    uint8_t cur_mu[MAXN] = {};

    // First branch on edges (since each edge consumes 2 vertices!), then vertices are uniquely determined!
    // OH! Once edges are chosen, x_v MUST be included iff cur_mu[v] == target_mu[v] - 1,
    // and cur_mu[v] must be in {target_mu[v] - 1, target_mu[v]}!
    uint8_t edge_rem[MAXN];
    for (int i = 0; i < n; ++i) edge_rem[i] = G.deg[i];

    auto rec = [&](auto&& self, int eidx, uint32_t emask, int ecnt) -> void {
        if (eidx == m) {
            uint32_t vmask = 0;
            int vcnt = 0;
            for (int v = 0; v < n; ++v) {
                int need = static_cast<int>(target_mu[v]) - static_cast<int>(cur_mu[v]);
                if (need == 0) {
                    continue;
                } else if (need == 1) {
                    vmask |= (1u << v);
                    vcnt++;
                } else {
                    return;
                }
            }
            uint32_t full_mask = vmask | (emask << n);
            by_p[vcnt + ecnt].push_back(full_mask);
            return;
        }
        auto [u, v] = G.edges[eidx];
        // Prune: check u and v can still reach target_mu[u], target_mu[v]
        edge_rem[u]--;
        edge_rem[v]--;

        // Option 1: include edge eidx
        if (cur_mu[u] + 1 <= target_mu[u] && cur_mu[v] + 1 <= target_mu[v]) {
            cur_mu[u]++;
            cur_mu[v]++;
            if (cur_mu[u] + edge_rem[u] + 1 >= target_mu[u] &&
                cur_mu[v] + edge_rem[v] + 1 >= target_mu[v]) {
                self(self, eidx + 1, emask | (1u << eidx), ecnt + 1);
            }
            cur_mu[u]--;
            cur_mu[v]--;
        }

        // Option 2: exclude edge eidx
        if (cur_mu[u] + edge_rem[u] + 1 >= target_mu[u] &&
            cur_mu[v] + edge_rem[v] + 1 >= target_mu[v]) {
            self(self, eidx + 1, emask, ecnt);
        }

        edge_rem[u]++;
        edge_rem[v]++;
    };
    rec(rec, 0, 0, 0);
    for (int p = 0; p <= dim; ++p) std::sort(by_p[p].begin(), by_p[p].end());
}

// Fast block cohomology Betti numbers over prime(s)
struct BlockBettiResult {
    std::vector<int> betti;
    bool prime_mismatch = false;
    bool euler_mismatch = false;
    int max_mat_dim = 0;
    size_t max_nnz = 0;
};

BlockBettiResult compute_block_betti(const Graph& G, const uint8_t* mu,
                                     const std::vector<uint32_t>& primes) {
    int dim = G.n + G.m;
    std::vector<std::vector<uint32_t>> by_p;
    gen_block_basis(G, mu, by_p);

    BlockBettiResult res;
    res.betti.assign(dim + 1, 0);

    std::vector<int> dims(dim + 1, 0);
    for (int p = 0; p <= dim; ++p) dims[p] = static_cast<int>(by_p[p].size());

    // Compute ranks r[p] = rank(d_p : C^p -> C^{p+1})
    std::vector<std::vector<int>> ranks(primes.size(), std::vector<int>(dim + 1, 0));
    std::vector<std::pair<uint32_t, int>> dtmp;
    dtmp.reserve(dim);

    for (int p = 0; p < dim; ++p) {
        int ncols = dims[p];
        int nrows = dims[p + 1];
        if (ncols == 0 || nrows == 0) continue;
        if (ncols > res.max_mat_dim) res.max_mat_dim = ncols;
        if (nrows > res.max_mat_dim) res.max_mat_dim = nrows;

        std::unordered_map<uint32_t, int> row_idx;
        row_idx.reserve(nrows * 2);
        for (int i = 0; i < nrows; ++i) row_idx[by_p[p + 1][i]] = i;

        // Build base rows with signed integers in {-1, +1}
        std::vector<std::vector<std::pair<int, int>>> base_rows(nrows);
        size_t nnz = 0;
        for (int c = 0; c < ncols; ++c) {
            diff_monomial(G, by_p[p][c], dtmp);
            for (auto [tmask, s] : dtmp) {
                auto it = row_idx.find(tmask);
                if (it != row_idx.end()) {
                    base_rows[it->second].push_back({c, s});
                    nnz++;
                }
            }
        }
        if (nnz > res.max_nnz) res.max_nnz = nnz;

        for (size_t pi = 0; pi < primes.size(); ++pi) {
            uint32_t pr = primes[pi];
            std::vector<SparseVec> srows(nrows);
            for (int r = 0; r < nrows; ++r) {
                if (base_rows[r].empty()) continue;
                srows[r].reserve(base_rows[r].size());
                for (auto [c, s] : base_rows[r]) {
                    srows[r].push_back({c, s > 0 ? 1u : (pr - 1u)});
                }
            }
            ranks[pi][p] = sparse_matrix_rank(nrows, ncols, srows, pr);
        }
        if (primes.size() >= 2 && ranks[0][p] != ranks[1][p]) {
            res.prime_mismatch = true;
        }
    }

    int64_t ec_chain = 0, ec_hom = 0;
    for (int p = 0; p <= dim; ++p) {
        int r_out = ranks[0][p];
        int r_in = (p > 0) ? ranks[0][p - 1] : 0;
        res.betti[p] = dims[p] - r_out - r_in;
        int64_t sgn = (p % 2 == 0) ? 1 : -1;
        ec_chain += sgn * dims[p];
        ec_hom += sgn * res.betti[p];
    }
    if (ec_chain != ec_hom) res.euler_mismatch = true;
    return res;
}

// ============================================================
// Mode A: Full Betti + Bigraded + Essential + Granularity + Torsion
//         Using strictly-basic multidegrees + Aut(G) orbits + PD + inclusion-exclusion!
// ============================================================

using Poly2D = std::map<std::pair<int, int>, int64_t>; // (p, w) -> coeff

struct GraphBettiData {
    std::vector<int64_t> betti;
    std::vector<int64_t> ess;
    Poly2D bigraded; // total b_{p,w}
    Poly2D basic;    // strictly basic s_{p,w} (1 <= mu_v <= deg(v) for all v)
    bool strictly_basic_granular = true;
    bool granular = true;
    std::vector<int> non_gran_mu; // witness multidegree (either on G or induced)
    std::string non_gran_deg_info;
    bool prime_mismatch = false;
    bool euler_mismatch = false;
    bool pd_ok = true;
    int max_block_dim = 0;
    size_t max_block_nnz = 0;
    int num_orbits = 0;
    int num_basic_mus = 0;
    std::map<int, std::vector<std::tuple<std::vector<int>, std::vector<int>, std::vector<int>>>> torsion;
    // prime -> list of (mu, betti_Q, betti_Fp) where they differ
    double elapsed_ms = 0.0;
};

static inline std::array<uint8_t, MAXN> canonicalize_mu_under_aut(
    const Graph& G, const std::array<uint8_t, MAXN>& mu) {
    if (G.m == G.n * (G.n - 1) / 2) {
        std::array<uint8_t, MAXN> best = mu;
        std::sort(best.begin(), best.begin() + G.n);
        return best;
    }
    if (G.auts.empty()) return mu;
    std::array<uint8_t, MAXN> best = mu;
    for (const auto& p : G.auts) {
        std::array<uint8_t, MAXN> q{};
        for (int i = 0; i < G.n; ++i) q[p[i]] = mu[i];
        bool smaller = false;
        for (int i = 0; i < G.n; ++i) {
            if (q[i] != best[i]) {
                smaller = (q[i] < best[i]);
                break;
            }
        }
        if (smaller) best = q;
    }
    return best;
}

static inline std::array<uint8_t, MAXN> dual_mu(const Graph& G, const std::array<uint8_t, MAXN>& mu) {
    std::array<uint8_t, MAXN> d{};
    for (int i = 0; i < G.n; ++i) d[i] = static_cast<uint8_t>(G.deg[i] + 1 - mu[i]);
    return d;
}

static inline bool mu_less(const std::array<uint8_t, MAXN>& a, const std::array<uint8_t, MAXN>& b, int n) {
    for (int i = 0; i < n; ++i) {
        if (a[i] != b[i]) return a[i] < b[i];
    }
    return false;
}

Poly2D multiply_poly2d(const Poly2D& A, const Poly2D& B) {
    Poly2D C;
    for (const auto& [ka, va] : A) {
        if (va == 0) continue;
        for (const auto& [kb, vb] : B) {
            if (vb == 0) continue;
            C[{ka.first + kb.first, ka.second + kb.second}] += va * vb;
        }
    }
    return C;
}

// Lookup bigraded / essential / basic / granular from cache, factoring disconnected graphs via Künneth
bool lookup_or_factor(const Graph& H,
                      const std::map<std::pair<int, uint64_t>, GraphBettiData>& cache,
                      Poly2D& out_bg,
                      Poly2D* out_ess,
                      bool* out_gran,
                      std::vector<int>* out_ng_mu,
                      std::string* out_ng_info) {
    if (H.n == 0) {
        out_bg = {{{0, 0}, 1}};
        if (out_ess) *out_ess = {{{0, 0}, 1}};
        if (out_gran) *out_gran = true;
        return true;
    }
    auto it = cache.find({H.n, H.canonInt});
    if (it != cache.end()) {
        out_bg = it->second.bigraded;
        if (out_ess) {
            out_ess->clear();
            // Compute essential from cache? Wait: store ess_bg in cache!
        }
        if (out_gran) *out_gran = it->second.granular;
        if (out_ng_mu && out_ng_mu->empty() && !it->second.granular) {
            *out_ng_mu = it->second.non_gran_mu;
            if (out_ng_info) *out_ng_info = it->second.non_gran_deg_info;
        }
        return true;
    }
    if (H.is_connected) return false;
    out_bg = {{{0, 0}, 1}};
    if (out_ess) *out_ess = {{{0, 0}, 1}};
    if (out_gran) *out_gran = true;
    uint16_t vis = 0;
    for (int s = 0; s < H.n; ++s) {
        if (vis & (1u << s)) continue;
        uint16_t comp = 0;
        int q[MAXN], qh = 0, qt = 0;
        q[qt++] = s;
        comp |= static_cast<uint16_t>(1u << s);
        while (qh < qt) {
            int u = q[qh++];
            uint16_t nb = H.adj[u] & ~comp;
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                comp |= static_cast<uint16_t>(1u << v);
                q[qt++] = v;
            }
        }
        vis |= comp;
        Graph C = induced_subgraph(H, comp);
        auto cit = cache.find({C.n, C.canonInt});
        if (cit == cache.end()) return false;
        out_bg = multiply_poly2d(out_bg, cit->second.bigraded);
        if (out_gran && !cit->second.granular) {
            *out_gran = false;
            if (out_ng_mu && out_ng_mu->empty()) {
                *out_ng_mu = cit->second.non_gran_mu;
                if (out_ng_info) *out_ng_info = cit->second.non_gran_deg_info;
            }
        }
    }
    return true;
}

// Compute strictly-basic cohomology of a single graph G (assumes all connected induced subgraphs
// already exist in `cache` keyed by (n, canonInt)!)
void solve_graph_betti_mode(Graph& G,
                            const std::map<std::pair<int, uint64_t>, GraphBettiData>& cache,
                            GraphBettiData& out,
                            bool check_torsion,
                            int max_orbit_limit = 0) {
    auto t0 = std::chrono::steady_clock::now();
    int n = G.n, m = G.m, dim = n + m;
    out.betti.assign(dim + 1, 0);
    out.ess.assign(dim + 1, 0);

    // Base case: n == 0
    if (n == 0) {
        out.betti = {1};
        out.ess = {1};
        out.bigraded[{0, 0}] = 1;
        out.elapsed_ms = 0.0;
        return;
    }

    // Check if any vertex is isolated: if so, S(G) = 0 immediately!
    bool has_isolated = false;
    for (int i = 0; i < n; ++i)
        if (G.deg[i] == 0) has_isolated = true;

    // Fast path for disconnected graphs: factor via Künneth using cache!
    if (!G.is_connected) {
        uint16_t vis = 0;
        Poly2D prod_bg;
        prod_bg[{0, 0}] = 1;
        std::vector<int64_t> prod_ess = {1};
        out.granular = true;
        out.strictly_basic_granular = true;
        bool all_cached = true;
        for (int s = 0; s < n; ++s) {
            if (vis & (1u << s)) continue;
            uint16_t comp = 0;
            int q[MAXN], qh = 0, qt = 0;
            q[qt++] = s;
            comp |= static_cast<uint16_t>(1u << s);
            while (qh < qt) {
                int u = q[qh++];
                uint16_t nb = G.adj[u] & ~comp;
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    comp |= static_cast<uint16_t>(1u << v);
                    q[qt++] = v;
                }
            }
            vis |= comp;
            Graph H = induced_subgraph(G, comp);
            auto it = cache.find({H.n, H.canonInt});
            if (it == cache.end()) {
                all_cached = false;
                break;
            }
            prod_bg = multiply_poly2d(prod_bg, it->second.bigraded);
            std::vector<int64_t> ne(prod_ess.size() + it->second.ess.size() - 1, 0);
            for (size_t i = 0; i < prod_ess.size(); ++i)
                for (size_t j = 0; j < it->second.ess.size(); ++j)
                    ne[i + j] += prod_ess[i] * it->second.ess[j];
            prod_ess = std::move(ne);
            if (!it->second.granular) {
                out.granular = false;
                if (out.non_gran_mu.empty()) {
                    out.non_gran_mu = it->second.non_gran_mu;
                    out.non_gran_deg_info = it->second.non_gran_deg_info;
                }
            }
            if (check_torsion && !it->second.torsion.empty()) {
                for (const auto& [pr, vec] : it->second.torsion) {
                    for (const auto& tup : vec) out.torsion[pr].push_back(tup);
                }
            }
        }
        if (all_cached) {
            out.bigraded = std::move(prod_bg);
            for (const auto& [kw, val] : out.bigraded) {
                if (kw.first <= dim) out.betti[kw.first] += val;
            }
            for (size_t p = 0; p < prod_ess.size() && static_cast<int>(p) <= dim; ++p) {
                out.ess[p] = prod_ess[p];
            }
            // Note: S(G) = prod of S(comp), only needed if G is later a subgraph of something larger
            if (!has_isolated) {
                Poly2D prod_s;
                prod_s[{0, 0}] = 1;
                uint16_t vis2 = 0;
                for (int s = 0; s < n; ++s) {
                    if (vis2 & (1u << s)) continue;
                    uint16_t comp = 0;
                    int q[MAXN], qh = 0, qt = 0;
                    q[qt++] = s;
                    comp |= static_cast<uint16_t>(1u << s);
                    while (qh < qt) {
                        int u = q[qh++];
                        uint16_t nb = G.adj[u] & ~comp;
                        while (nb) {
                            int v = __builtin_ctz(nb);
                            nb &= nb - 1;
                            comp |= static_cast<uint16_t>(1u << v);
                            q[qt++] = v;
                        }
                    }
                    vis2 |= comp;
                    Graph H = induced_subgraph(G, comp);
                    prod_s = multiply_poly2d(prod_s, cache.at({H.n, H.canonInt}).basic);
                }
                out.basic = std::move(prod_s);
            }
            auto t1 = std::chrono::steady_clock::now();
            out.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            return;
        }
    }

    // Connected graph (or fallback): compute Aut(G) and enumerate strictly basic multidegree orbits
    if (!has_isolated) {
        if (m == n * (n - 1) / 2) {
            G.aut_complete = true; // handled via exact sort(mu) in canonicalize_mu_under_aut
        } else {
            compute_aut(G, 5040);
        }
        // If |Aut(G)| is huge on a non-complete graph (e.g. K_7 - e has 240), prune auts to a small
        // fast subgroup? No, exact subgroup generated by keeping only elements fixing vertices?
        // Actually for n <= 7, max |Aut| for non-complete is 720 (K_6+K_1) or 240 (K_7-e) or 144 (K_{3,4}).
        // Even simpler: compute total_basic first, and if n==7 & total_basic > 50000 & auts > 48,
        // keep only auts in a proper subgroup (wait: only valid if it IS a subgroup!).
        // Better: just compute orbits directly for K_n (sorted tuples) in O(1)!
        struct OrbitInfo {
            std::array<uint8_t, MAXN> rep{};
            int64_t mult = 0;
            bool self_dual = false;
            int w = 0;
        };
        std::map<std::array<uint8_t, MAXN>, int64_t> orb_count;
        int total_basic = 0;
        if (m == n * (n - 1) / 2) {
            // Exact sorted partitions for K_n with multinomial multiplicity!
            int64_t fact[MAXN + 1];
            fact[0] = 1;
            for (int i = 1; i <= n; ++i) fact[i] = fact[i - 1] * i;
            std::array<uint8_t, MAXN> cur{};
            auto enum_kn = [&](auto&& self, int v, int lo) -> void {
                if (v == n) {
                    int64_t mult = fact[n];
                    int run = 1;
                    for (int i = 1; i < n; ++i) {
                        if (cur[i] == cur[i - 1]) run++;
                        else { mult /= fact[run]; run = 1; }
                    }
                    mult /= fact[run];
                    total_basic += static_cast<int>(mult);
                    auto dc = canonicalize_mu_under_aut(G, dual_mu(G, cur));
                    auto key = mu_less(dc, cur, n) ? dc : cur;
                    orb_count[key] += mult;
                    return;
                }
                for (int val = lo; val <= n - 1; ++val) {
                    cur[v] = static_cast<uint8_t>(val);
                    self(self, v + 1, val);
                }
            };
            enum_kn(enum_kn, 0, 1);
        } else {
            // If G has twin vertices, detect twin pairs? Even simpler: keep exact full Aut(G)
            // unless total_basic * G.auts.size() is large; check quick upper bound
            uint64_t est = 1;
            for (int i = 0; i < n; ++i) est *= (G.deg[i] > 0 ? G.deg[i] : 1);
            // If est * |Aut| > 30M, replace Aut with the trivial subgroup (Wait: no, we want Aut speedup!).
            // Actually, deduplicate identical twin permutations by sorting coordinates inside
            // any orbit of the first 100ms — or simply for est * |Aut| > 30M, pre-build a
            // generating set of twin swaps? For n<=7, only K_7 (handled above!), K_7-e (240),
            // K_6 + e etc. Wait: K_7-e has est = 5^2 * 6^5 = 194,400, * 240 = 46M (takes ~0.2s in C++!).
            // So just run full exact Aut(G) directly — fast enough!
            std::array<uint8_t, MAXN> cur{};
            auto enum_mu = [&](auto&& self, int v, int wsum) -> void {
                if (v == n) {
                    total_basic++;
                    auto c = canonicalize_mu_under_aut(G, cur);
                    auto dc = canonicalize_mu_under_aut(G, dual_mu(G, cur));
                    auto key = mu_less(dc, c, n) ? dc : c;
                    orb_count[key]++;
                    return;
                }
                for (uint8_t val = 1; val <= G.deg[v]; ++val) {
                    cur[v] = val;
                    self(self, v + 1, wsum + val);
                }
            };
            enum_mu(enum_mu, 0, 0);
        }
        out.num_basic_mus = total_basic;

        // Build flat orbit list for OpenMP parallelism
        std::vector<OrbitInfo> orbits;
        orbits.reserve(orb_count.size());
        for (const auto& [rep, mult] : orb_count) {
            OrbitInfo oi;
            oi.rep = rep;
            oi.mult = mult;
            int w = 0;
            for (int i = 0; i < n; ++i) w += rep[i];
            oi.w = w;
            auto dc = canonicalize_mu_under_aut(G, dual_mu(G, rep));
            oi.self_dual = (dc == rep);
            orbits.push_back(oi);
        }
        out.num_orbits = static_cast<int>(orbits.size());

        std::vector<uint32_t> primes = {P1, P2};
        std::vector<BlockBettiResult> orb_res(orbits.size());

        bool do_par = (orbits.size() >= 8) && (max_orbit_limit == 0 || static_cast<int>(orbits.size()) <= max_orbit_limit);
        (void)do_par;
        #pragma omp parallel for schedule(dynamic, 1) if(orbits.size() >= 4)
        for (int idx = 0; idx < static_cast<int>(orbits.size()); ++idx) {
            orb_res[idx] = compute_block_betti(G, orbits[idx].rep.data(), primes);
        }

        int total_w = n + 2 * m;
        for (size_t idx = 0; idx < orbits.size(); ++idx) {
            const auto& oi = orbits[idx];
            const auto& r = orb_res[idx];
            if (r.prime_mismatch) out.prime_mismatch = true;
            if (r.euler_mismatch) out.euler_mismatch = true;
            if (r.max_mat_dim > out.max_block_dim) out.max_block_dim = r.max_mat_dim;
            if (r.max_nnz > out.max_block_nnz) out.max_block_nnz = r.max_nnz;

            int nz_degs = 0;
            std::string deg_str;
            for (int p = 0; p <= dim; ++p) {
                if (r.betti[p] > 0) {
                    nz_degs++;
                    if (!deg_str.empty()) deg_str += ",";
                    deg_str += "p" + std::to_string(p) + ":" + std::to_string(r.betti[p]);
                }
            }
            if (nz_degs > 1) {
                out.strictly_basic_granular = false;
                out.granular = false;
                if (out.non_gran_mu.empty()) {
                    out.non_gran_mu.assign(oi.rep.begin(), oi.rep.begin() + n);
                    out.non_gran_deg_info = deg_str;
                }
            }

            if (oi.self_dual) {
                for (int p = 0; p <= dim; ++p) {
                    if (r.betti[p] != r.betti[dim - p]) out.pd_ok = false;
                    if (r.betti[p] > 0) {
                        out.basic[{p, oi.w}] += oi.mult * r.betti[p];
                    }
                }
            } else {
                // Orbit count includes BOTH the orbit of rep and the orbit of dual(rep)
                // Because we keyed by min(canon(mu), canon(dual(mu))), `mult` is the sum of BOTH!
                // So half of `mult` goes to (p, w) and half to (dim - p, total_w - w).
                int64_t half = oi.mult / 2;
                for (int p = 0; p <= dim; ++p) {
                    if (r.betti[p] > 0) {
                        out.basic[{p, oi.w}] += half * r.betti[p];
                        out.basic[{dim - p, total_w - oi.w}] += half * r.betti[p];
                    }
                }
            }

            // Torsion check on small primes {2, 3, 5}
            if (check_torsion) {
                for (uint32_t tp : {2u, 3u, 5u}) {
                    auto tr = compute_block_betti(G, oi.rep.data(), {tp});
                    if (tr.betti != r.betti) {
                        std::vector<int> mv(oi.rep.begin(), oi.rep.begin() + n);
                        out.torsion[static_cast<int>(tp)].push_back({mv, r.betti, tr.betti});
                    }
                }
            }
        }
    }

    // Reconstruct total B(G; t, q) from S(G; t, q) + cached induced subgraphs via inclusion-exclusion:
    // B(G) = S(G) - sum_{Z cap F = empty, e(Z, F) = 0, Z cup F != empty} (-1)^{|Z|+|F|} t^{pf} q^{wf} B(G[R])
    out.bigraded = out.basic;
    // Enumerate valid (Z, F) by backtracking: each vertex in {0=R, 1=Z, 2=F}
    uint16_t zmask = 0, fmask = 0;
    uint16_t f_nbrs = 0, z_nbrs = 0;
    auto ie_dfs = [&](auto&& self, int v, uint16_t zm, uint16_t fm, int zc, int fc) -> void {
        if (v == n) {
            if (zm == 0 && fm == 0) return;
            uint16_t rmask = static_cast<uint16_t>(((1u << n) - 1u) & ~(zm | fm));
            int p_shift = fc;
            int w_shift = fc;
            for (const auto& [eu, ev] : G.edges) {
                bool uF = (fm & (1u << eu)) != 0;
                bool vF = (fm & (1u << ev)) != 0;
                bool uZ = (zm & (1u << eu)) != 0;
                bool vZ = (zm & (1u << ev)) != 0;
                if ((uF && !vZ) || (vF && !uZ)) {
                    p_shift += 1;
                    w_shift += 2;
                }
            }
            int64_t sgn = ((zc + fc) % 2 == 0) ? -1 : 1; // negated LHS sign!
            if (rmask == 0) {
                out.bigraded[{p_shift, w_shift}] += sgn;
            } else {
                Graph H = induced_subgraph(G, rmask);
                Poly2D hbg;
                if (!lookup_or_factor(H, cache, hbg, nullptr, nullptr, nullptr, nullptr)) {
                    std::cerr << "FATAL: missing cached subgraph n=" << H.n << " canon=" << H.canonInt << " for " << G.id << "\n";
                    std::exit(3);
                }
                for (const auto& [kw, val] : hbg) {
                    out.bigraded[{kw.first + p_shift, kw.second + w_shift}] += sgn * val;
                }
            }
            return;
        }
        // Option 0: v in R
        self(self, v + 1, zm, fm, zc, fc);
        // Option 1: v in Z (allowed if no neighbor in F)
        if ((G.adj[v] & fm) == 0) {
            self(self, v + 1, static_cast<uint16_t>(zm | (1u << v)), fm, zc + 1, fc);
        }
        // Option 2: v in F (allowed if no neighbor in Z)
        if ((G.adj[v] & zm) == 0) {
            self(self, v + 1, zm, static_cast<uint16_t>(fm | (1u << v)), zc, fc + 1);
        }
    };
    (void)zmask; (void)fmask; (void)f_nbrs; (void)z_nbrs;
    ie_dfs(ie_dfs, 0, 0, 0, 0, 0);

    // Drop zeros from bigraded and accumulate total Betti
    for (auto it = out.bigraded.begin(); it != out.bigraded.end();) {
        if (it->second == 0) {
            it = out.bigraded.erase(it);
        } else {
            if (it->first.first >= 0 && it->first.first <= dim) {
                out.betti[it->first.first] += it->second;
            }
            ++it;
        }
    }

    // Check full granularity (G is granular iff strictly-basic-granular AND all proper induced subgraphs granular)
    for (uint16_t sm = 1; sm < (1u << n) - 1; ++sm) {
        Graph H = induced_subgraph(G, sm);
        Poly2D dummy;
        bool hgran = true;
        std::vector<int> ngm;
        std::string ngi;
        if (lookup_or_factor(H, cache, dummy, nullptr, &hgran, &ngm, &ngi) && !hgran) {
            out.granular = false;
            if (out.non_gran_mu.empty()) {
                out.non_gran_mu = ngm;
                out.non_gran_deg_info = "sub(" + H.g6 + "):" + ngi;
            }
            break;
        }
    }

    // Essential Betti via inclusion-exclusion over Z subset V:
    // E(G) = sum_{Z subset V} (-1)^{|Z|} B(G[V \ Z])
    Poly2D ess_bg;
    for (uint16_t zm = 0; zm < (1u << n); ++zm) {
        int zc = __builtin_popcount(zm);
        int64_t sgn = (zc % 2 == 0) ? 1 : -1;
        uint16_t rmask = static_cast<uint16_t>(((1u << n) - 1u) & ~zm);
        if (zm == 0) {
            for (const auto& [kw, val] : out.bigraded) ess_bg[kw] += sgn * val;
        } else if (rmask == 0) {
            ess_bg[{0, 0}] += sgn;
        } else {
            Graph H = induced_subgraph(G, rmask);
            Poly2D hb;
            lookup_or_factor(H, cache, hb, nullptr, nullptr, nullptr, nullptr);
            for (const auto& [kw, val] : hb) ess_bg[kw] += sgn * val;
        }
    }
    for (const auto& [kw, val] : ess_bg) {
        if (val != 0 && kw.first >= 0 && kw.first <= dim) out.ess[kw.first] += val;
    }

    // Sanity check PD on total Betti & Euler char
    for (int p = 0; p <= dim; ++p) {
        if (out.betti[p] != out.betti[dim - p]) out.pd_ok = false;
    }
    int64_t ec = 0;
    for (int p = 0; p <= dim; ++p) ec += ((p % 2 == 0) ? 1 : -1) * out.betti[p];
    if (ec != 0) out.euler_mismatch = true;

    auto t1 = std::chrono::steady_clock::now();
    out.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
}

// ============================================================
// Mode B: Exact Cohomology Ring Solver (dual-prime + CRT rational reconstruction)
// ============================================================

struct BasisClass {
    int id = 0;
    int p = 0;
    int w = 0;
    bool essential = false;
    uint64_t mu_key = 0;
    std::vector<uint8_t> mu;
    int local_idx = 0; // index inside (mu_key, p) block
    // Sparse cocycle representative mod P1 and P2 (sorted by mask)
    std::vector<std::pair<uint32_t, uint32_t>> rep_p1;
    std::vector<std::pair<uint32_t, uint32_t>> rep_p2;
};

struct BlockRingData {
    uint64_t mu_key = 0;
    int p = 0;
    int dim_c = 0;
    int dim_h = 0;
    int dim_im = 0;
    int dim_ker = 0;
    std::vector<uint32_t> masks; // basis of C^{mu, p}
    std::vector<int> piv_rows;   // size = dim_im + dim_h (indices into masks)
    // Projection matrix from z[piv_rows] -> H coordinates (dim_h x (dim_im + dim_h))
    std::vector<uint32_t> proj_p1;
    std::vector<uint32_t> proj_p2;
    std::vector<int> class_ids; // global class id for each h = 0..dim_h-1
};

// Invert square k x k matrix mod p (returns false if singular)
bool invert_mat_mod(const std::vector<uint32_t>& A, int k, uint32_t p, std::vector<uint32_t>& out_inv) {
    out_inv.assign(static_cast<size_t>(k) * k, 0);
    std::vector<uint32_t> M(static_cast<size_t>(k) * 2 * k, 0);
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) M[static_cast<size_t>(i) * 2 * k + j] = A[static_cast<size_t>(i) * k + j];
        M[static_cast<size_t>(i) * 2 * k + k + i] = 1;
    }
    int W = 2 * k;
    for (int c = 0; c < k; ++c) {
        int piv = -1;
        for (int r = c; r < k; ++r) {
            if (M[static_cast<size_t>(r) * W + c] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) return false;
        if (piv != c) {
            for (int j = c; j < W; ++j) std::swap(M[static_cast<size_t>(c) * W + j], M[static_cast<size_t>(piv) * W + j]);
        }
        uint32_t inv = invmod(M[static_cast<size_t>(c) * W + c], p);
        for (int j = c; j < W; ++j) M[static_cast<size_t>(c) * W + j] = mulmod(M[static_cast<size_t>(c) * W + j], inv, p);
        for (int r = 0; r < k; ++r) {
            if (r == c) continue;
            uint32_t f = M[static_cast<size_t>(r) * W + c];
            if (f == 0) continue;
            uint32_t negf = p - f;
            for (int j = c; j < W; ++j) {
                uint64_t val = static_cast<uint64_t>(M[static_cast<size_t>(r) * W + j]) +
                               static_cast<uint64_t>(negf) * M[static_cast<size_t>(c) * W + j];
                M[static_cast<size_t>(r) * W + j] = static_cast<uint32_t>(val % p);
            }
        }
    }
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j) out_inv[static_cast<size_t>(i) * k + j] = M[static_cast<size_t>(i) * W + k + j];
    return true;
}

// Compute RREF of dense nrows x ncols matrix mod p, returning pivot columns
std::vector<int> dense_rref(std::vector<uint32_t>& mat, int nrows, int ncols, uint32_t p) {
    std::vector<int> piv_cols;
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; ++c) {
        int piv = -1;
        for (int i = r; i < nrows; ++i) {
            if (mat[static_cast<size_t>(i) * ncols + c] != 0) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < ncols; ++j)
                std::swap(mat[static_cast<size_t>(r) * ncols + j], mat[static_cast<size_t>(piv) * ncols + j]);
        }
        uint32_t inv = invmod(mat[static_cast<size_t>(r) * ncols + c], p);
        for (int j = c; j < ncols; ++j)
            if (mat[static_cast<size_t>(r) * ncols + j] != 0)
                mat[static_cast<size_t>(r) * ncols + j] = mulmod(mat[static_cast<size_t>(r) * ncols + j], inv, p);
        for (int i = 0; i < nrows; ++i) {
            if (i == r) continue;
            uint32_t f = mat[static_cast<size_t>(i) * ncols + c];
            if (f == 0) continue;
            uint32_t negf = p - f;
            mat[static_cast<size_t>(i) * ncols + c] = 0;
            for (int j = c + 1; j < ncols; ++j) {
                uint32_t pv = mat[static_cast<size_t>(r) * ncols + j];
                if (pv != 0) {
                    uint64_t val = static_cast<uint64_t>(mat[static_cast<size_t>(i) * ncols + j]) +
                                   static_cast<uint64_t>(negf) * pv;
                    mat[static_cast<size_t>(i) * ncols + j] = static_cast<uint32_t>(val % p);
                }
            }
        }
        piv_cols.push_back(c);
        r++;
    }
    return piv_cols;
}

// Compute dense matrix rank mod p (used for small blocks inside Ring mode)
int compute_rank_cols_mod(std::vector<std::vector<uint32_t>>& cols, int nrows, uint32_t p) {
    int ncols = static_cast<int>(cols.size());
    if (ncols == 0 || nrows == 0) return 0;
    std::vector<uint32_t> mat(static_cast<size_t>(nrows) * ncols, 0);
    for (int c = 0; c < ncols; ++c)
        for (int r = 0; r < nrows; ++r) mat[static_cast<size_t>(r) * ncols + c] = cols[c][r];
    return dense_rank(mat, nrows, ncols, p);
}

// Helper: compute wedge product of two sparse cocycles mod p, projected to target block
inline void project_wedge(const std::vector<std::pair<uint32_t, uint32_t>>& a,
                          const std::vector<std::pair<uint32_t, uint32_t>>& b,
                          const BlockRingData& tgt,
                          uint32_t p,
                          std::vector<uint32_t>& out_coords) {
    out_coords.assign(tgt.dim_h, 0);
    if (tgt.dim_h == 0) return;
    int K = tgt.dim_im + tgt.dim_h;
    std::unordered_map<uint32_t, int> pr_map;
    pr_map.reserve(K * 2 + 4);
    for (int i = 0; i < K; ++i) pr_map[tgt.masks[tgt.piv_rows[i]]] = i;

    std::vector<uint32_t> z_piv(K, 0);
    bool any = false;
    for (const auto& [m1, v1] : a) {
        if (v1 == 0) continue;
        for (const auto& [m2, v2] : b) {
            if (v2 == 0 || (m1 & m2) != 0) continue;
            uint32_t um = m1 | m2;
            auto it = pr_map.find(um);
            if (it == pr_map.end()) continue;
            // Compute sign (-1)^{inversions(m1, m2)}
            int inv = 0;
            uint32_t tmp = m1;
            while (tmp) {
                int bit = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                inv += __builtin_popcount(m2 & ((1u << bit) - 1u));
            }
            uint32_t prod = mulmod(v1, v2, p);
            if (inv & 1) prod = prod ? (p - prod) : 0;
            z_piv[it->second] = addmod(z_piv[it->second], prod, p);
            any = true;
        }
    }
    if (!any) return;
    for (int h = 0; h < tgt.dim_h; ++h) {
        uint64_t sum = 0;
        const uint32_t* row = &tgt.proj_p1[static_cast<size_t>(h) * K];
        if (p == P2) row = &tgt.proj_p2[static_cast<size_t>(h) * K];
        for (int i = 0; i < K; ++i) {
            if (z_piv[i] != 0 && row[i] != 0) {
                sum = (sum + static_cast<uint64_t>(row[i]) * z_piv[i]) % p;
            }
        }
        out_coords[h] = static_cast<uint32_t>(sum);
    }
}

struct CupEntry {
    int i;
    int j;
    int k;
    std::string coeff;
};

struct NonFormalWitness {
    bool found = false;
    int a_id = -1, b_id = -1, c_id = -1;
    int target_p = 0, target_w = 0;
    std::vector<int> target_mu;
    std::string class_desc;
};

struct RingResult {
    bool ok = false;
    bool prime_mismatch = false;
    bool pd_verified = true;
    bool rat_ok = true;
    int total_betti = 0;
    int dim = 0;
    std::vector<int> betti;
    std::vector<int> ess;
    std::vector<int> indec;
    int gen_degree = 0;
    int cup_length = 0;
    int64_t nz_cups = 0;
    int64_t nz_cups_pos = 0;
    int max_den = 1;
    std::vector<BasisClass> basis;
    std::vector<CupEntry> cups; // populated only if dump_table == true
    NonFormalWitness witness;
    double elapsed_ms = 0.0;
};

RingResult compute_cohomology_ring(const Graph& G, int max_dump_betti, bool search_massey) {
    auto t0 = std::chrono::steady_clock::now();
    RingResult res;
    int n = G.n, m = G.m, dim = n + m;
    res.dim = dim;
    if (dim > 30) {
        res.ok = false;
        return res;
    }

    // Group ALL basis masks by (mu_key, p)
    std::map<uint64_t, std::vector<std::vector<uint32_t>>> groups;
    uint8_t cur_mu[MAXN] = {};
    uint32_t total_masks = 1u << dim;
    for (uint32_t mask = 0; mask < total_masks; ++mask) {
        // Quick multidegree
        std::memset(cur_mu, 0, n);
        uint32_t vm = mask & ((1u << n) - 1u);
        while (vm) {
            int v = __builtin_ctz(vm);
            vm &= vm - 1;
            cur_mu[v]++;
        }
        uint32_t em = mask >> n;
        while (em) {
            int e = __builtin_ctz(em);
            em &= em - 1;
            cur_mu[G.edges[e].first]++;
            cur_mu[G.edges[e].second]++;
        }
        uint64_t mk = pack_mu(cur_mu, n);
        int p = __builtin_popcount(mask);
        auto& vec = groups[mk];
        if (vec.empty()) vec.resize(dim + 1);
        vec[p].push_back(mask);
    }

    // Check max block size so we don't blow RAM in dense RREF
    for (const auto& [mk, by_p] : groups) {
        for (int p = 0; p <= dim; ++p) {
            if (by_p[p].size() > 1600) {
                res.ok = false;
                return res;
            }
        }
    }

    // Solve each (mu_key, p) block
    std::map<std::pair<uint64_t, int>, BlockRingData> blocks;
    res.betti.assign(dim + 1, 0);
    res.ess.assign(dim + 1, 0);

    std::vector<std::pair<uint32_t, int>> dtmp;
    for (const auto& [mk, by_p] : groups) {
        uint8_t mu_arr[MAXN];
        unpack_mu(mk, n, mu_arr);
        bool is_ess = true;
        int wt = 0;
        for (int i = 0; i < n; ++i) {
            wt += mu_arr[i];
            if (mu_arr[i] == 0) is_ess = false;
        }
        std::vector<uint8_t> mu_vec(mu_arr, mu_arr + n);

        // Prebuild signed differential matrices d_p : C^p -> C^{p+1}
        std::vector<std::vector<uint32_t>> dp_p1(dim + 1), dp_p2(dim + 1);
        std::vector<std::vector<int>> dp_pivs(dim + 1);
        for (int p = 0; p < dim; ++p) {
            int nc = static_cast<int>(by_p[p].size());
            int nr = static_cast<int>(by_p[p + 1].size());
            if (nc == 0 || nr == 0) continue;
            std::unordered_map<uint32_t, int> rmap;
            rmap.reserve(nr * 2);
            for (int r = 0; r < nr; ++r) rmap[by_p[p + 1][r]] = r;

            std::vector<uint32_t> m1(static_cast<size_t>(nr) * nc, 0);
            std::vector<uint32_t> m2(static_cast<size_t>(nr) * nc, 0);
            for (int c = 0; c < nc; ++c) {
                diff_monomial(G, by_p[p][c], dtmp);
                for (auto [tm, s] : dtmp) {
                    auto it = rmap.find(tm);
                    if (it != rmap.end()) {
                        int r = it->second;
                        m1[static_cast<size_t>(r) * nc + c] = s > 0 ? 1u : (P1 - 1u);
                        m2[static_cast<size_t>(r) * nc + c] = s > 0 ? 1u : (P2 - 1u);
                    }
                }
            }
            // Keep original columns of d_p for building im(d_p) at degree p+1!
            auto m1_orig = m1;
            auto m2_orig = m2;
            auto piv1 = dense_rref(m1, nr, nc, P1);
            auto piv2 = dense_rref(m2, nr, nc, P2);
            if (piv1 != piv2) {
                res.prime_mismatch = true;
            }
            dp_pivs[p] = piv1;
            // Store RREF of d_p inside dp_p1/p2? Actually store BOTH: we store RREF for ker(d_p)
            // and we can compute im(d_{p-1}) below using original d_{p-1} cols.
            dp_p1[p] = std::move(m1);
            dp_p2[p] = std::move(m2);
            (void)m1_orig; (void)m2_orig;
        }

        // Now for each p, construct ker(d_p), im(d_{p-1}), quotient basis H^{mu, p}, and projector
        for (int p = 0; p <= dim; ++p) {
            int dim_c = static_cast<int>(by_p[p].size());
            if (dim_c == 0) continue;
            int r_out = static_cast<int>(dp_pivs[p].size());
            int r_in = (p > 0) ? static_cast<int>(dp_pivs[p - 1].size()) : 0;
            int dim_h = dim_c - r_out - r_in;
            if (dim_h <= 0) continue;

            BlockRingData bd;
            bd.mu_key = mk;
            bd.p = p;
            bd.dim_c = dim_c;
            bd.dim_h = dim_h;
            bd.dim_im = r_in;
            bd.dim_ker = dim_c - r_out;
            bd.masks = by_p[p];

            // Build im(d_{p-1}) columns (length dim_c) from original d_{p-1} at dp_pivs[p-1]
            std::vector<std::vector<uint32_t>> im1(r_in, std::vector<uint32_t>(dim_c, 0));
            std::vector<std::vector<uint32_t>> im2(r_in, std::vector<uint32_t>(dim_c, 0));
            if (r_in > 0) {
                std::unordered_map<uint32_t, int> rmap;
                rmap.reserve(dim_c * 2);
                for (int r = 0; r < dim_c; ++r) rmap[by_p[p][r]] = r;
                for (int ci = 0; ci < r_in; ++ci) {
                    int src_col = dp_pivs[p - 1][ci];
                    diff_monomial(G, by_p[p - 1][src_col], dtmp);
                    for (auto [tm, s] : dtmp) {
                        auto it = rmap.find(tm);
                        if (it != rmap.end()) {
                            int r = it->second;
                            im1[ci][r] = s > 0 ? 1u : (P1 - 1u);
                            im2[ci][r] = s > 0 ? 1u : (P2 - 1u);
                        }
                    }
                }
            }

            // Build ker(d_p) basis vectors from RREF of d_p (free columns)
            std::vector<uint8_t> is_piv(dim_c, 0);
            for (int c : dp_pivs[p]) is_piv[c] = 1;
            std::vector<int> free_cols;
            for (int c = 0; c < dim_c; ++c)
                if (!is_piv[c]) free_cols.push_back(c);

            std::vector<std::vector<uint32_t>> ker1(free_cols.size(), std::vector<uint32_t>(dim_c, 0));
            std::vector<std::vector<uint32_t>> ker2(free_cols.size(), std::vector<uint32_t>(dim_c, 0));
            for (size_t fi = 0; fi < free_cols.size(); ++fi) {
                int fc = free_cols[fi];
                ker1[fi][fc] = 1;
                ker2[fi][fc] = 1;
                for (int ri = 0; ri < r_out; ++ri) {
                    int pc = dp_pivs[p][ri];
                    uint32_t v1 = dp_p1[p][static_cast<size_t>(ri) * dim_c + fc];
                    uint32_t v2 = dp_p2[p][static_cast<size_t>(ri) * dim_c + fc];
                    ker1[fi][pc] = v1 ? (P1 - v1) : 0;
                    ker2[fi][pc] = v2 ? (P2 - v2) : 0;
                }
            }

            // Greedy column basis selection for [im | ker] using row pivots mod P1
            std::vector<int> piv_rows;
            std::vector<std::vector<uint32_t>> red_cols;
            std::vector<int> chosen_ker;
            auto try_add_col = [&](const std::vector<uint32_t>& col) -> int {
                std::vector<uint32_t> w = col;
                for (size_t i = 0; i < piv_rows.size(); ++i) {
                    int pr = piv_rows[i];
                    uint32_t f = w[pr];
                    if (f == 0) continue;
                    uint32_t negf = P1 - f;
                    for (int r = 0; r < dim_c; ++r) {
                        uint32_t rv = red_cols[i][r];
                        if (rv != 0) {
                            uint64_t val = static_cast<uint64_t>(w[r]) + static_cast<uint64_t>(negf) * rv;
                            w[r] = static_cast<uint32_t>(val % P1);
                        }
                    }
                }
                int np = -1;
                for (int r = 0; r < dim_c; ++r) {
                    if (w[r] != 0) {
                        np = r;
                        break;
                    }
                }
                if (np == -1) return -1;
                uint32_t inv = invmod(w[np], P1);
                for (int r = 0; r < dim_c; ++r)
                    if (w[r] != 0) w[r] = mulmod(w[r], inv, P1);
                piv_rows.push_back(np);
                red_cols.push_back(std::move(w));
                return np;
            };

            for (int ci = 0; ci < r_in; ++ci) {
                if (try_add_col(im1[ci]) < 0) {
                    std::cerr << "FATAL: dependent im col in " << G.id << "\n";
                    res.ok = false;
                    return res;
                }
            }
            for (size_t fi = 0; fi < free_cols.size(); ++fi) {
                if (try_add_col(ker1[fi]) >= 0) {
                    chosen_ker.push_back(static_cast<int>(fi));
                }
            }
            if (static_cast<int>(chosen_ker.size()) != dim_h) {
                std::cerr << "FATAL: chosen_ker size mismatch in " << G.id << "\n";
                res.ok = false;
                return res;
            }
            bd.piv_rows = piv_rows;

            // Build K x K submatrix M_R = [im | chosen_ker] restricted to piv_rows, invert mod P1 & P2
            int K = r_in + dim_h;
            std::vector<uint32_t> mr1(static_cast<size_t>(K) * K, 0), mr2(static_cast<size_t>(K) * K, 0);
            for (int r = 0; r < K; ++r) {
                int gr = piv_rows[r];
                for (int c = 0; c < r_in; ++c) {
                    mr1[static_cast<size_t>(r) * K + c] = im1[c][gr];
                    mr2[static_cast<size_t>(r) * K + c] = im2[c][gr];
                }
                for (int h = 0; h < dim_h; ++h) {
                    int fi = chosen_ker[h];
                    mr1[static_cast<size_t>(r) * K + r_in + h] = ker1[fi][gr];
                    mr2[static_cast<size_t>(r) * K + r_in + h] = ker2[fi][gr];
                }
            }
            std::vector<uint32_t> inv1, inv2;
            bool ok1 = invert_mat_mod(mr1, K, P1, inv1);
            bool ok2 = invert_mat_mod(mr2, K, P2, inv2);
            if (!ok1 || !ok2) {
                res.prime_mismatch = true;
                res.ok = false;
                return res;
            }
            bd.proj_p1.assign(static_cast<size_t>(dim_h) * K, 0);
            bd.proj_p2.assign(static_cast<size_t>(dim_h) * K, 0);
            for (int h = 0; h < dim_h; ++h) {
                for (int j = 0; j < K; ++j) {
                    bd.proj_p1[static_cast<size_t>(h) * K + j] = inv1[static_cast<size_t>(r_in + h) * K + j];
                    bd.proj_p2[static_cast<size_t>(h) * K + j] = inv2[static_cast<size_t>(r_in + h) * K + j];
                }
            }

            // Record global basis classes
            for (int h = 0; h < dim_h; ++h) {
                int fi = chosen_ker[h];
                BasisClass bc;
                bc.id = static_cast<int>(res.basis.size());
                bc.p = p;
                bc.w = wt;
                bc.essential = is_ess;
                bc.mu_key = mk;
                bc.mu = mu_vec;
                bc.local_idx = h;
                for (int r = 0; r < dim_c; ++r) {
                    if (ker1[fi][r] != 0 || ker2[fi][r] != 0) {
                        bc.rep_p1.push_back({by_p[p][r], ker1[fi][r]});
                        bc.rep_p2.push_back({by_p[p][r], ker2[fi][r]});
                    }
                }
                bd.class_ids.push_back(bc.id);
                res.basis.push_back(std::move(bc));
                res.betti[p]++;
                if (is_ess) res.ess[p]++;
            }

            blocks[{mk, p}] = std::move(bd);
        }
    }

    res.total_betti = static_cast<int>(res.basis.size());
    bool dump_table = (max_dump_betti > 0) && (res.total_betti <= max_dump_betti);

    // Group basis class IDs by (mu_key, p) for fast lookup (blocks already has class_ids)
    std::vector<uint8_t> mu_cap(n);
    for (int i = 0; i < n; ++i) mu_cap[i] = static_cast<uint8_t>(G.deg[i] + 1);

    // Organize block list for fast compatible pair iteration
    std::vector<const BlockRingData*> block_list;
    block_list.reserve(blocks.size());
    for (const auto& [k, bd] : blocks) block_list.push_back(&bd);

    // Decomposables tracking per block: Decomp[(mu_key, p)] = list of column vectors in H^{mu,p}
    std::map<std::pair<uint64_t, int>, std::vector<std::vector<uint32_t>>> decomp_p1, decomp_p2;

    // Sparse product cache for I^k computation (only positive-degree classes):
    // prod_map[i] -> list of (j, k_block_id, coords_p1, coords_p2) or store sparse products on demand
    // Even cleaner: compute ALL compatible positive-degree products (p_i >= 1, p_j >= 1, i <= j)
    // and keep sparse product results for cup-length & PD verification!
    std::vector<uint32_t> c1, c2;
    std::map<std::pair<int, int>, std::vector<std::pair<int, uint32_t>>> sparse_prod_p1;
    bool store_sparse = (res.total_betti <= 4000);

    // Also compute PD pairing: find top-degree block (mu_top, dim)
    std::vector<uint8_t> full_mu(n);
    for (int i = 0; i < n; ++i) full_mu[i] = static_cast<uint8_t>(G.deg[i] + 1);
    uint64_t top_mk = pack_mu(full_mu.data(), n);
    auto top_it = blocks.find({top_mk, dim});
    if (top_it == blocks.end() || top_it->second.dim_h != 1) {
        res.pd_verified = false;
    }

    // Track cup-product pairs
    for (size_t bi = 0; bi < block_list.size(); ++bi) {
        const BlockRingData& b1 = *block_list[bi];
        if (b1.p == 0) {
            // Skip unit multiplication from nz_cups unless dumping table
            if (dump_table) {
                for (int i_loc = 0; i_loc < b1.dim_h; ++i_loc) {
                    int id1 = b1.class_ids[i_loc];
                    for (int id2 = 0; id2 < res.total_betti; ++id2) {
                        if (id2 >= id1) {
                            res.cups.push_back({id1, id2, id2, "1"});
                        }
                    }
                }
            }
            continue;
        }
        uint8_t mu1[MAXN];
        unpack_mu(b1.mu_key, n, mu1);

        for (size_t bj = bi; bj < block_list.size(); ++bj) {
            const BlockRingData& b2 = *block_list[bj];
            if (b2.p == 0) continue;
            int tp = b1.p + b2.p;
            if (tp > dim) continue;
            uint8_t mu2[MAXN], mut[MAXN];
            unpack_mu(b2.mu_key, n, mu2);
            bool fits = true;
            for (int v = 0; v < n; ++v) {
                int s = static_cast<int>(mu1[v]) + static_cast<int>(mu2[v]);
                if (s > mu_cap[v]) {
                    fits = false;
                    break;
                }
                mut[v] = static_cast<uint8_t>(s);
            }
            if (!fits) continue;
            uint64_t tmk = pack_mu(mut, n);
            auto tit = blocks.find({tmk, tp});
            if (tit == blocks.end()) continue;
            const BlockRingData& bt = tit->second;

            for (int i_loc = 0; i_loc < b1.dim_h; ++i_loc) {
                int id1 = b1.class_ids[i_loc];
                int j_start = (bi == bj) ? i_loc : 0;
                for (int j_loc = j_start; j_loc < b2.dim_h; ++j_loc) {
                    int id2 = b2.class_ids[j_loc];
                    project_wedge(res.basis[id1].rep_p1, res.basis[id2].rep_p1, bt, P1, c1);
                    project_wedge(res.basis[id1].rep_p2, res.basis[id2].rep_p2, bt, P2, c2);
                    bool any1 = false, any2 = false;
                    for (int h = 0; h < bt.dim_h; ++h) {
                        if (c1[h] != 0) any1 = true;
                        if (c2[h] != 0) any2 = true;
                    }
                    if (any1 != any2) res.prime_mismatch = true;
                    if (!any1) continue;

                    decomp_p1[{tmk, tp}].push_back(c1);
                    decomp_p2[{tmk, tp}].push_back(c2);

                    if (store_sparse) {
                        std::vector<std::pair<int, uint32_t>> sp;
                        for (int h = 0; h < bt.dim_h; ++h)
                            if (c1[h] != 0) sp.push_back({bt.class_ids[h], c1[h]});
                        sparse_prod_p1[{id1, id2}] = std::move(sp);
                    }

                    for (int h = 0; h < bt.dim_h; ++h) {
                        if (c1[h] == 0 && c2[h] == 0) continue;
                        res.nz_cups_pos++;
                        if (dump_table) {
                            Rat r = rat_reconstruct(c1[h], c2[h]);
                            if (!r.ok) res.rat_ok = false;
                            if (r.den > res.max_den) res.max_den = static_cast<int>(r.den);
                            res.cups.push_back({id1, id2, bt.class_ids[h], rat_to_str(r)});
                        } else if (res.nz_cups_pos <= 100000) {
                            // Spot-check rational reconstruction for first 100k nonzeros
                            Rat r = rat_reconstruct(c1[h], c2[h]);
                            if (!r.ok) res.rat_ok = false;
                            if (r.den > res.max_den) res.max_den = static_cast<int>(r.den);
                        }
                    }
                }
            }
        }
    }

    res.nz_cups = res.nz_cups_pos + (res.total_betti > 0 ? res.total_betti : 0);

    // Compute indecomposables indec[p] and generation degree gen_degree
    res.indec.assign(dim + 1, 0);
    for (const auto& [kp, bd] : blocks) {
        if (bd.p == 0) continue;
        auto it1 = decomp_p1.find(kp);
        auto it2 = decomp_p2.find(kp);
        int r1 = 0, r2 = 0;
        if (it1 != decomp_p1.end()) r1 = compute_rank_cols_mod(it1->second, bd.dim_h, P1);
        if (it2 != decomp_p2.end()) r2 = compute_rank_cols_mod(it2->second, bd.dim_h, P2);
        if (r1 != r2) res.prime_mismatch = true;
        res.indec[bd.p] += (bd.dim_h - r1);
    }
    res.gen_degree = 0;
    for (int p = 1; p <= dim; ++p) {
        if (res.indec[p] > 0) res.gen_degree = p;
    }

    // Verify Poincaré duality pairing on every (mu, p) block
    if (res.pd_verified && top_it != blocks.end()) {
        const BlockRingData& btop = top_it->second;
        for (const auto& [kp, b1] : blocks) {
            uint8_t mu1[MAXN], mud[MAXN];
            unpack_mu(b1.mu_key, n, mu1);
            for (int v = 0; v < n; ++v) mud[v] = static_cast<uint8_t>(G.deg[v] + 1 - mu1[v]);
            uint64_t mkd = pack_mu(mud, n);
            int pd_deg = dim - b1.p;
            auto dit = blocks.find({mkd, pd_deg});
            if (dit == blocks.end() || dit->second.dim_h != b1.dim_h) {
                res.pd_verified = false;
                break;
            }
            const BlockRingData& b2 = dit->second;
            int k = b1.dim_h;
            std::vector<uint32_t> pm1(static_cast<size_t>(k) * k, 0), pm2(static_cast<size_t>(k) * k, 0);
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) {
                    project_wedge(res.basis[b1.class_ids[i]].rep_p1, res.basis[b2.class_ids[j]].rep_p1, btop, P1, c1);
                    project_wedge(res.basis[b1.class_ids[i]].rep_p2, res.basis[b2.class_ids[j]].rep_p2, btop, P2, c2);
                    pm1[static_cast<size_t>(i) * k + j] = c1[0];
                    pm2[static_cast<size_t>(i) * k + j] = c2[0];
                }
            }
            if (dense_rank(pm1, k, k, P1) != k || dense_rank(pm2, k, k, P2) != k) {
                res.pd_verified = false;
                break;
            }
        }
    }

    // Compute exact cup-length = max { k : I^k != 0 } using generator subspaces
    // Wait: we pick a minimal homogeneous generating set `gens` (by selecting independent cols after Decomp)
    std::vector<int> gen_ids;
    for (const auto& [kp, bd] : blocks) {
        if (bd.p == 0) continue;
        // Find basis vectors not in decomp_p1[kp]
        std::vector<std::vector<uint32_t>> basis_cols;
        auto it = decomp_p1.find(kp);
        if (it != decomp_p1.end()) basis_cols = it->second;
        int cur_r = compute_rank_cols_mod(basis_cols, bd.dim_h, P1);
        for (int h = 0; h < bd.dim_h; ++h) {
            std::vector<uint32_t> ev(bd.dim_h, 0);
            ev[h] = 1;
            basis_cols.push_back(ev);
            int nr = compute_rank_cols_mod(basis_cols, bd.dim_h, P1);
            if (nr > cur_r) {
                cur_r = nr;
                gen_ids.push_back(bd.class_ids[h]);
            } else {
                basis_cols.pop_back();
            }
        }
    }

    // Track basis of I^k per (mu_key, p) block (as sparse/dense vectors in H^{mu,p})
    // I^1 = all positive-degree H^{mu,p}
    auto reduce_basis = [&](std::vector<std::vector<uint32_t>>& vecs, int dim_h) {
        // Reduce into row-echelon basis (pivots sorted)
        std::vector<std::vector<uint32_t>> out;
        std::vector<int> pivs;
        for (auto v : vecs) {
            for (size_t i = 0; i < pivs.size(); ++i) {
                int pr = pivs[i];
                uint32_t f = v[pr];
                if (f == 0) continue;
                uint32_t negf = P1 - f;
                for (int r = 0; r < dim_h; ++r) {
                    if (out[i][r] != 0) {
                        uint64_t val = static_cast<uint64_t>(v[r]) + static_cast<uint64_t>(negf) * out[i][r];
                        v[r] = static_cast<uint32_t>(val % P1);
                    }
                }
            }
            int np = -1;
            for (int r = 0; r < dim_h; ++r) {
                if (v[r] != 0) {
                    np = r;
                    break;
                }
            }
            if (np == -1) continue;
            uint32_t inv = invmod(v[np], P1);
            for (int r = 0; r < dim_h; ++r)
                if (v[r] != 0) v[r] = mulmod(v[r], inv, P1);
            pivs.push_back(np);
            out.push_back(std::move(v));
        }
        return out;
    };

    using BlockSpace = std::map<std::pair<uint64_t, int>, std::vector<std::vector<uint32_t>>>;
    BlockSpace Ik;
    for (const auto& [kp, bd] : blocks) {
        if (bd.p == 0) continue;
        std::vector<std::vector<uint32_t>> bs(bd.dim_h, std::vector<uint32_t>(bd.dim_h, 0));
        for (int h = 0; h < bd.dim_h; ++h) bs[h][h] = 1;
        Ik[kp] = std::move(bs);
    }

    int cup_len = Ik.empty() ? 0 : 1;
    // Helper: multiply a class id1 by a class id2 -> vector in target block
    auto mul_classes = [&](int id1, int id2, const BlockRingData& bt, std::vector<uint32_t>& out_v) {
        if (store_sparse) {
            int a = id1, b = id2;
            bool flip = false;
            if (a > b) {
                std::swap(a, b);
                if ((res.basis[a].p & 1) && (res.basis[b].p & 1)) flip = true;
            }
            out_v.assign(bt.dim_h, 0);
            auto it = sparse_prod_p1.find({a, b});
            if (it == sparse_prod_p1.end()) return;
            for (auto [cid, val] : it->second) {
                out_v[res.basis[cid].local_idx] = flip ? (P1 - val) : val;
            }
        } else {
            project_wedge(res.basis[id1].rep_p1, res.basis[id2].rep_p1, bt, P1, out_v);
        }
    };

    // Pre-group gen_ids by (mu_key, p)
    std::map<std::pair<uint64_t, int>, std::vector<int>> gens_by_block;
    for (int gid : gen_ids) gens_by_block[{res.basis[gid].mu_key, res.basis[gid].p}].push_back(gid);

    while (!Ik.empty()) {
        BlockSpace next_raw;
        for (const auto& [kp1, bvec] : Ik) {
            const BlockRingData& bd1 = blocks.at(kp1);
            uint8_t mu1[MAXN];
            unpack_mu(bd1.mu_key, n, mu1);
            for (const auto& [kp2, gvec] : gens_by_block) {
                int tp = kp1.second + kp2.second;
                if (tp > dim) continue;
                uint8_t mu2[MAXN], mut[MAXN];
                unpack_mu(kp2.first, n, mu2);
                bool fits = true;
                for (int v = 0; v < n; ++v) {
                    int s = static_cast<int>(mu1[v]) + static_cast<int>(mu2[v]);
                    if (s > mu_cap[v]) {
                        fits = false;
                        break;
                    }
                    mut[v] = static_cast<uint8_t>(s);
                }
                if (!fits) continue;
                uint64_t tmk = pack_mu(mut, n);
                auto tit = blocks.find({tmk, tp});
                if (tit == blocks.end()) continue;
                const BlockRingData& bt = tit->second;
                auto& dst = next_raw[{tmk, tp}];

                // Precompute products bd1.class_ids[i] * gid for each gid
                std::vector<std::vector<uint32_t>> tmp(bd1.dim_h);
                for (int gid : gvec) {
                    bool any_g = false;
                    for (int i = 0; i < bd1.dim_h; ++i) {
                        mul_classes(bd1.class_ids[i], gid, bt, tmp[i]);
                        for (uint32_t v : tmp[i])
                            if (v != 0) {
                                any_g = true;
                                break;
                            }
                    }
                    if (!any_g) continue;
                    for (const auto& coef : bvec) {
                        std::vector<uint32_t> acc(bt.dim_h, 0);
                        bool nz = false;
                        for (int i = 0; i < bd1.dim_h; ++i) {
                            if (coef[i] == 0) continue;
                            for (int h = 0; h < bt.dim_h; ++h) {
                                if (tmp[i][h] != 0) {
                                    uint64_t val = static_cast<uint64_t>(acc[h]) +
                                                   static_cast<uint64_t>(coef[i]) * tmp[i][h];
                                    acc[h] = static_cast<uint32_t>(val % P1);
                                    if (acc[h] != 0) nz = true;
                                }
                            }
                        }
                        if (nz) dst.push_back(std::move(acc));
                    }
                }
            }
        }
        BlockSpace next_ik;
        for (auto& [kp, vecs] : next_raw) {
            auto rb = reduce_basis(vecs, blocks.at(kp).dim_h);
            if (!rb.empty()) next_ik[kp] = std::move(rb);
        }
        if (next_ik.empty()) break;
        cup_len++;
        Ik = std::move(next_ik);
    }
    res.cup_length = cup_len;

    // Non-formality witness via triple Massey product <x_u, x_v, x_v> for any edge (u, v)
    // Verify explicitly: d(a) = x_u ^ x_v, b = 0, c = a ^ x_v = e_{uv} ^ x_v (closed, nonzero in H^{mu, 2} mod indet!)
    if (search_massey && m > 0) {
        auto [u, v] = G.edges[0];
        // Find basis classes corresponding to x_u, x_v (degree 1, weight 1)
        uint8_t mu_u[MAXN] = {}, mu_v[MAXN] = {}, mu_uv[MAXN] = {}, mu_t[MAXN] = {};
        mu_u[u] = 1;
        mu_v[v] = 1;
        mu_uv[u] = 1;
        mu_uv[v] = 1;
        mu_t[u] = 1;
        mu_t[v] = 2;
        uint64_t mku = pack_mu(mu_u, n), mkv = pack_mu(mu_v, n);
        uint64_t mkuv = pack_mu(mu_uv, n), mkt = pack_mu(mu_t, n);
        auto it_u = blocks.find({mku, 1});
        auto it_v = blocks.find({mkv, 1});
        auto it_t = blocks.find({mkt, 2});
        if (it_u != blocks.end() && it_v != blocks.end() && it_t != blocks.end()) {
            int aid = it_u->second.class_ids[0];
            int bid = it_v->second.class_ids[0];
            // Check <x_u, x_v, x_v> is well-defined: H^{(u,v), 2} == 0 and H^{(0,2), 2} == 0
            // (always true since d(e_{uv}) = x_u^x_v and C^{(0,2), 2} = 0!)
            bool def_ok = (blocks.find({mkuv, 2}) == blocks.end());
            // Indeterminacy = [x_u] * H^{mu_v+mu_v, 1} + H^{mu_uv, 1} * [x_v]
            uint8_t mu_vv[MAXN] = {};
            mu_vv[v] = 2;
            bool indet_zero = (blocks.find({pack_mu(mu_vv, n), 1}) == blocks.end()) &&
                              (blocks.find({mkuv, 1}) == blocks.end());
            if (def_ok && indet_zero && it_t->second.dim_h >= 1) {
                // Verify e_{uv} ^ x_v projects nonzero to H^{mu_t, 2} mod P1 & P2
                uint32_t e_mask = 1u << (n + 0);
                uint32_t v_mask = 1u << v;
                std::vector<std::pair<uint32_t, uint32_t>> a_rep = {{e_mask, 1}};
                std::vector<std::pair<uint32_t, uint32_t>> v_rep = {{v_mask, 1}};
                project_wedge(a_rep, v_rep, it_t->second, P1, c1);
                project_wedge(a_rep, v_rep, it_t->second, P2, c2);
                bool nz = false;
                for (int h = 0; h < it_t->second.dim_h; ++h)
                    if (c1[h] != 0 && c2[h] != 0) nz = true;
                if (nz) {
                    res.witness.found = true;
                    res.witness.a_id = aid;
                    res.witness.b_id = bid;
                    res.witness.c_id = bid;
                    res.witness.target_p = 2;
                    res.witness.target_w = 3;
                    res.witness.target_mu.assign(mu_t, mu_t + n);
                    res.witness.class_desc = "<x_" + std::to_string(u) + ", x_" + std::to_string(v) +
                                             ", x_" + std::to_string(v) + "> = {[e_{" + std::to_string(u) +
                                             "," + std::to_string(v) + "} ^ x_" + std::to_string(v) +
                                             "]} (zero indeterminacy)";
                }
            }
        }
    }

    res.ok = true;
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return res;
}

// ============================================================
// JSON escaping & output helpers
// ============================================================

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 2);
    for (char c : s) {
        if (c == '\\') out += "\\\\";
        else if (c == '"') out += "\\\"";
        else if (c == '\n') out += "\\n";
        else out.push_back(c);
    }
    return out;
}

template <typename T>
void write_vec_json(std::ostream& os, const std::vector<T>& v) {
    os << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i > 0) os << ",";
        if constexpr (std::is_same_v<T, uint8_t> || std::is_same_v<T, int8_t>) {
            os << static_cast<int>(v[i]);
        } else {
            os << v[i];
        }
    }
    os << "]";
}

void write_poly2d_json(std::ostream& os, const Poly2D& poly) {
    os << "{";
    bool first = true;
    for (const auto& [kw, val] : poly) {
        if (val == 0) continue;
        if (!first) os << ",";
        first = false;
        os << "\"" << kw.first << "," << kw.second << "\":" << val;
    }
    os << "}";
}

} // namespace

// ============================================================
// Main CLI
// ============================================================

int main(int argc, char** argv) {
    std::string in_path, betti_out, ring_summary_out, ring_dir;
    bool do_betti = false, do_ring = false, ring_only = false;
    int max_ring_betti = 15000;
    int max_ring_dump_betti = 1000;
    int torsion_max_n = 5;
    int threads = 0;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--in" && i + 1 < argc) in_path = argv[++i];
        else if (arg == "--betti-out" && i + 1 < argc) { betti_out = argv[++i]; do_betti = true; }
        else if (arg == "--ring-summary-out" && i + 1 < argc) { ring_summary_out = argv[++i]; do_ring = true; }
        else if (arg == "--ring-only") ring_only = true;
        else if (arg == "--ring-dir" && i + 1 < argc) ring_dir = argv[++i];
        else if (arg == "--max-ring-betti" && i + 1 < argc) max_ring_betti = std::stoi(argv[++i]);
        else if (arg == "--max-ring-dump-betti" && i + 1 < argc) max_ring_dump_betti = std::stoi(argv[++i]);
        else if (arg == "--torsion-max-n" && i + 1 < argc) torsion_max_n = std::stoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (arg == "--selftest") {
            // Quick self-test of primes, CRT rational reconstruction, and rank solver
            Rat r1 = rat_reconstruct(1, 1);
            Rat r2 = rat_reconstruct(P1 - 1, P2 - 1);
            Rat r3 = rat_reconstruct(invmod(2, P1), invmod(2, P2));
            Rat r4 = rat_reconstruct(mulmod(P1 - 7, invmod(13, P1), P1), mulmod(P2 - 7, invmod(13, P2), P2));
            std::cout << "CRT test: " << rat_to_str(r1) << " " << rat_to_str(r2) << " "
                      << rat_to_str(r3) << " " << rat_to_str(r4) << "\n";
            // Test P_2, K_3, C_4, K_4
            auto check = [&](const char* name, int n, std::vector<std::pair<int, int>> es, std::vector<int64_t> exp) {
                std::map<std::pair<int, uint64_t>, GraphBettiData> dummy;
                Graph G = build_graph(name, n, es);
                std::vector<uint32_t> ps = {P1, P2};
                // Direct multidegree sum
                std::vector<int64_t> tot(n + G.m + 1, 0);
                std::vector<uint8_t> mu(n);
                auto rec = [&](auto&& self, int v) -> void {
                    if (v == n) {
                        auto r = compute_block_betti(G, mu.data(), ps);
                        if (r.prime_mismatch || r.euler_mismatch) {
                            std::cerr << "FAIL mismatch on " << name << "\n";
                            std::exit(1);
                        }
                        for (size_t p = 0; p < tot.size(); ++p) tot[p] += r.betti[p];
                        return;
                    }
                    for (uint8_t x = 0; x <= G.deg[v] + 1; ++x) {
                        mu[v] = x;
                        self(self, v + 1);
                    }
                };
                rec(rec, 0);
                if (tot != exp) {
                    std::cerr << "FAIL " << name << " got=";
                    write_vec_json(std::cerr, tot);
                    std::cerr << " exp=";
                    write_vec_json(std::cerr, exp);
                    std::cerr << "\n";
                    std::exit(1);
                }
                auto ring = compute_cohomology_ring(G, 0, true);
                std::cout << name << " OK g6=" << G.g6 << " canonInt=" << G.canonInt
                          << " betti=";
                write_vec_json(std::cout, tot);
                std::cout << " cupLen=" << ring.cup_length << " genDeg=" << ring.gen_degree
                          << " pd=" << ring.pd_verified << " massey=" << ring.witness.found
                          << " indec=";
                write_vec_json(std::cout, ring.indec);
                std::cout << "\n";
            };
            check("P2", 2, {{0, 1}}, {1, 2, 2, 1});
            check("K3", 3, {{0, 1}, {0, 2}, {1, 2}}, {1, 3, 8, 12, 8, 3, 1});
            check("C4", 4, {{0, 1}, {1, 2}, {2, 3}, {0, 3}}, {1, 4, 14, 25, 28, 25, 14, 4, 1});
            check("K4", 4, {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}, {1, 4, 20, 56, 84, 90, 84, 56, 20, 4, 1});
            std::cout << "SELFTEST PASSED\n";
            return 0;
        }
    }

#ifdef _OPENMP
    if (threads > 0) omp_set_num_threads(threads);
#endif

    if (in_path.empty()) {
        std::cerr << "Usage: cohom_ring_engine --in <graphs.txt> [--betti-out <out.jsonl>] [--ring-summary-out <out.jsonl>] [--ring-dir <dir>]\n";
        return 1;
    }

    std::ifstream fin(in_path);
    if (!fin) {
        std::cerr << "Cannot open input: " << in_path << "\n";
        return 1;
    }

    std::vector<Graph> graphs;
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string id;
        int n, m;
        if (!(iss >> id >> n >> m)) continue;
        std::vector<std::pair<int, int>> es;
        es.reserve(m);
        for (int i = 0; i < m; ++i) {
            int u, v;
            iss >> u >> v;
            es.push_back({u, v});
        }
        graphs.push_back(build_graph(id, n, es));
    }

    // Sort by (n, m, canonInt) so induced subgraphs are ALWAYS solved before supergraphs
    std::sort(graphs.begin(), graphs.end(), [](const Graph& a, const Graph& b) {
        if (a.n != b.n) return a.n < b.n;
        if (a.m != b.m) return a.m < b.m;
        return a.canonInt < b.canonInt;
    });

    auto t_start = std::chrono::steady_clock::now();
    std::map<std::pair<int, uint64_t>, GraphBettiData> betti_cache;

    std::ofstream fb;
    if (do_betti) {
        fb.open(betti_out, std::ios::binary);
        if (!fb) {
            std::cerr << "Cannot open betti-out: " << betti_out << "\n";
            return 1;
        }
    }

    std::ofstream fr;
    if (do_ring) {
        fr.open(ring_summary_out, std::ios::binary);
        if (!fr) {
            std::cerr << "Cannot open ring-summary-out: " << ring_summary_out << "\n";
            return 1;
        }
    }

    int n_betti_done = 0, n_ring_done = 0, n_ring_dumped = 0;
    int last_n = -1;
    if (do_ring && ring_only) {
        #pragma omp parallel for schedule(dynamic, 1)
        for (int gi = 0; gi < static_cast<int>(graphs.size()); ++gi) {
            const Graph& G = graphs[gi];
            if (G.n + G.m > 22) continue;
            int dump_cap = ring_dir.empty() ? 0 : max_ring_dump_betti;
            RingResult rr = compute_cohomology_ring(G, dump_cap, true);
            if (!rr.ok) {
                #pragma omp critical
                std::cerr << "[SKIP ring] " << G.id << " n=" << G.n << " m=" << G.m << "\n";
                continue;
            }
            bool dumped = false;
            bool should_dump = (dump_cap > 0) && (rr.total_betti <= dump_cap);
            if (should_dump) {
                std::string rpath = ring_dir + "/" + G.id + ".json";
                std::ofstream fd(rpath, std::ios::binary);
                if (fd) {
                    fd << "{\"id\":\"" << json_escape(G.id) << "\""
                       << ",\"n\":" << G.n
                       << ",\"m\":" << G.m
                       << ",\"g6\":\"" << json_escape(G.g6) << "\""
                       << ",\"canonInt\":" << G.canonInt
                       << ",\"dim\":" << rr.dim
                       << ",\"total\":" << rr.total_betti
                       << ",\"betti\":";
                    write_vec_json(fd, rr.betti);
                    fd << ",\"ess\":";
                    write_vec_json(fd, rr.ess);
                    fd << ",\"indec\":";
                    write_vec_json(fd, rr.indec);
                    fd << ",\"genDegree\":" << rr.gen_degree
                       << ",\"cupLength\":" << rr.cup_length
                       << ",\"nzCups\":" << rr.nz_cups
                       << ",\"pdVerified\":" << (rr.pd_verified ? "true" : "false")
                       << ",\"nonFormalWitness\":";
                    if (rr.witness.found) {
                        fd << "{\"found\":true,\"a\":" << rr.witness.a_id
                           << ",\"b\":" << rr.witness.b_id
                           << ",\"c\":" << rr.witness.c_id
                           << ",\"p\":" << rr.witness.target_p
                           << ",\"w\":" << rr.witness.target_w
                           << ",\"desc\":\"" << json_escape(rr.witness.class_desc) << "\"}";
                    } else {
                        fd << "{\"found\":false}";
                    }
                    fd << ",\"edges\":[";
                    for (size_t ei = 0; ei < G.edges.size(); ++ei) {
                        if (ei > 0) fd << ",";
                        fd << "[" << G.edges[ei].first << "," << G.edges[ei].second << "]";
                    }
                    fd << "],\"basis\":[";
                    for (size_t bi = 0; bi < rr.basis.size(); ++bi) {
                        const auto& bc = rr.basis[bi];
                        if (bi > 0) fd << ",";
                        fd << "{\"i\":" << bc.id
                           << ",\"p\":" << bc.p
                           << ",\"w\":" << bc.w
                           << ",\"e\":" << (bc.essential ? 1 : 0)
                           << ",\"mu\":";
                        write_vec_json(fd, bc.mu);
                        if (rr.total_betti <= 400) {
                            fd << ",\"r\":[";
                            bool rf = true;
                            for (size_t ti = 0; ti < bc.rep_p1.size(); ++ti) {
                                Rat rat = rat_reconstruct(bc.rep_p1[ti].second, bc.rep_p2[ti].second);
                                if (!rf) fd << ",";
                                rf = false;
                                fd << "[" << bc.rep_p1[ti].first << ",\"" << rat_to_str(rat) << "\"]";
                            }
                            fd << "]";
                        }
                        fd << "}";
                    }
                    fd << "],\"cups\":[";
                    bool include_units = (rr.total_betti <= 120);
                    bool cf = true;
                    for (const auto& ce : rr.cups) {
                        if (!include_units && (rr.basis[ce.i].p == 0 || rr.basis[ce.j].p == 0)) continue;
                        if (!cf) fd << ",";
                        cf = false;
                        fd << "[" << ce.i << "," << ce.j << "," << ce.k << ",\"" << ce.coeff << "\"]";
                    }
                    fd << "]}\n";
                    dumped = true;
                }
            }
            #pragma omp critical
            {
                n_ring_done++;
                if (dumped) n_ring_dumped++;
                fr << "{\"id\":\"" << json_escape(G.id) << "\""
                   << ",\"n\":" << G.n
                   << ",\"m\":" << G.m
                   << ",\"g6\":\"" << json_escape(G.g6) << "\""
                   << ",\"canonInt\":" << G.canonInt
                   << ",\"total\":" << rr.total_betti
                   << ",\"indec\":";
                write_vec_json(fr, rr.indec);
                fr << ",\"genDegree\":" << rr.gen_degree
                   << ",\"cupLength\":" << rr.cup_length
                   << ",\"nzCups\":" << rr.nz_cups
                   << ",\"nzCupsPos\":" << rr.nz_cups_pos
                   << ",\"maxDen\":" << rr.max_den
                   << ",\"pdVerified\":" << (rr.pd_verified ? "true" : "false")
                   << ",\"primeMismatch\":" << (rr.prime_mismatch ? "true" : "false")
                   << ",\"ratOk\":" << (rr.rat_ok ? "true" : "false")
                   << ",\"hasTable\":" << (dumped ? "true" : "false")
                   << ",\"nonFormalWitness\":";
                if (rr.witness.found) {
                    fr << "{\"found\":true,\"a\":" << rr.witness.a_id
                       << ",\"b\":" << rr.witness.b_id
                       << ",\"c\":" << rr.witness.c_id
                       << ",\"p\":" << rr.witness.target_p
                       << ",\"w\":" << rr.witness.target_w
                       << ",\"mu\":";
                    write_vec_json(fr, rr.witness.target_mu);
                    fr << ",\"desc\":\"" << json_escape(rr.witness.class_desc) << "\"}";
                } else {
                    fr << "{\"found\":false}";
                }
                fr << ",\"elapsedMs\":" << std::fixed << std::setprecision(2) << rr.elapsed_ms
                   << "}\n";
                if (n_ring_done % 25 == 0 || rr.elapsed_ms > 500.0) {
                    fr.flush();
                    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                    std::cerr << "[t=" << std::fixed << std::setprecision(1) << dt << "s] rings="
                              << n_ring_done << "/" << graphs.size() << " last=" << G.id
                              << " (total=" << rr.total_betti << ", cupLen=" << rr.cup_length
                              << ", genDeg=" << rr.gen_degree << ", " << rr.elapsed_ms << "ms)\n";
                }
            }
        }
        double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        std::cerr << "DONE in " << std::fixed << std::setprecision(2) << total_s << "s"
                  << " | betti=" << n_betti_done
                  << " | rings=" << n_ring_done
                  << " | dumped=" << n_ring_dumped << "\n";
        return 0;
    }

    for (size_t gi = 0; gi < graphs.size(); ++gi) {
        Graph& G = graphs[gi];
        if (G.n != last_n) {
            last_n = G.n;
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            std::cerr << "[t=" << std::fixed << std::setprecision(1) << dt << "s] Starting n=" << G.n << " (idx " << gi << "/" << graphs.size() << ")\n";
        }

        GraphBettiData bd;
        if (do_betti) {
            bool ct = (G.n <= torsion_max_n);
            solve_graph_betti_mode(G, betti_cache, bd, ct);
            int64_t total_betti = 0;
            for (int64_t v : bd.betti) total_betti += v;

            fb << "{\"id\":\"" << json_escape(G.id) << "\""
               << ",\"n\":" << G.n
               << ",\"m\":" << G.m
               << ",\"g6\":\"" << json_escape(G.g6) << "\""
               << ",\"canonInt\":" << G.canonInt
               << ",\"total\":" << total_betti
               << ",\"betti\":";
            write_vec_json(fb, bd.betti);
            fb << ",\"ess\":";
            write_vec_json(fb, bd.ess);
            fb << ",\"bigraded\":";
            write_poly2d_json(fb, bd.bigraded);
            fb << ",\"granular\":" << (bd.granular ? "true" : "false")
               << ",\"strictlyBasicGranular\":" << (bd.strictly_basic_granular ? "true" : "false")
               << ",\"nonGranMu\":";
            write_vec_json(fb, bd.non_gran_mu);
            fb << ",\"nonGranInfo\":\"" << json_escape(bd.non_gran_deg_info) << "\""
               << ",\"primeMismatch\":" << (bd.prime_mismatch ? "true" : "false")
               << ",\"eulerMismatch\":" << (bd.euler_mismatch ? "true" : "false")
               << ",\"pdOk\":" << (bd.pd_ok ? "true" : "false")
               << ",\"autSize\":" << G.auts.size()
               << ",\"orbits\":" << bd.num_orbits
               << ",\"basicMus\":" << bd.num_basic_mus
               << ",\"maxBlockDim\":" << bd.max_block_dim
               << ",\"maxBlockNnz\":" << bd.max_block_nnz
               << ",\"elapsedMs\":" << std::fixed << std::setprecision(2) << bd.elapsed_ms
               << ",\"torsion\":{";
            bool tf = true;
            for (const auto& [pr, vec] : bd.torsion) {
                if (!tf) fb << ",";
                tf = false;
                fb << "\"" << pr << "\":[";
                for (size_t k = 0; k < vec.size(); ++k) {
                    if (k > 0) fb << ",";
                    fb << "{\"mu\":";
                    write_vec_json(fb, std::get<0>(vec[k]));
                    fb << ",\"q\":";
                    write_vec_json(fb, std::get<1>(vec[k]));
                    fb << ",\"fp\":";
                    write_vec_json(fb, std::get<2>(vec[k]));
                    fb << "}";
                }
                fb << "]";
            }
            fb << "}}\n";
            if ((gi % 50 == 0) || G.n >= 7) fb.flush();
            betti_cache[{G.n, G.canonInt}] = std::move(bd);
            n_betti_done++;
        }

        if (do_ring) {
            int64_t est_total = 0;
            auto cit = betti_cache.find({G.n, G.canonInt});
            if (cit != betti_cache.end()) {
                for (int64_t v : cit->second.betti) est_total += v;
            }
            bool eligible = ring_only ? ((G.n + G.m) <= 22)
                                      : (est_total > 0 && est_total <= max_ring_betti && (G.n + G.m) <= 22);
            if (eligible) {
                bool dump = !ring_dir.empty() && (ring_only ? true : (est_total <= max_ring_dump_betti));
                if (ring_only && est_total == 0) {
                    // Use max_ring_dump_betti cap after computing ring? For fast ring-only, pass dump via separate cap
                    dump = !ring_dir.empty() && ((G.n + G.m) <= 13);
                }
                RingResult rr = compute_cohomology_ring(G, dump ? max_ring_dump_betti : 0, true);
                if (rr.ok) {
                    n_ring_done++;
                    fr << "{\"id\":\"" << json_escape(G.id) << "\""
                       << ",\"n\":" << G.n
                       << ",\"m\":" << G.m
                       << ",\"g6\":\"" << json_escape(G.g6) << "\""
                       << ",\"canonInt\":" << G.canonInt
                       << ",\"total\":" << rr.total_betti
                       << ",\"indec\":";
                    write_vec_json(fr, rr.indec);
                    fr << ",\"genDegree\":" << rr.gen_degree
                       << ",\"cupLength\":" << rr.cup_length
                       << ",\"nzCups\":" << rr.nz_cups
                       << ",\"nzCupsPos\":" << rr.nz_cups_pos
                       << ",\"maxDen\":" << rr.max_den
                       << ",\"pdVerified\":" << (rr.pd_verified ? "true" : "false")
                       << ",\"primeMismatch\":" << (rr.prime_mismatch ? "true" : "false")
                       << ",\"ratOk\":" << (rr.rat_ok ? "true" : "false")
                       << ",\"hasTable\":" << (dump ? "true" : "false")
                       << ",\"nonFormalWitness\":";
                    if (rr.witness.found) {
                        fr << "{\"found\":true,\"a\":" << rr.witness.a_id
                           << ",\"b\":" << rr.witness.b_id
                           << ",\"c\":" << rr.witness.c_id
                           << ",\"p\":" << rr.witness.target_p
                           << ",\"w\":" << rr.witness.target_w
                           << ",\"mu\":";
                        write_vec_json(fr, rr.witness.target_mu);
                        fr << ",\"desc\":\"" << json_escape(rr.witness.class_desc) << "\"}";
                    } else {
                        fr << "{\"found\":false}";
                    }
                    fr << ",\"elapsedMs\":" << std::fixed << std::setprecision(2) << rr.elapsed_ms
                       << "}\n";
                    fr.flush();

                    if (dump) {
                        std::string rpath = ring_dir + "/" + G.id + ".json";
                        std::ofstream fd(rpath, std::ios::binary);
                        if (fd) {
                            fd << "{\"id\":\"" << json_escape(G.id) << "\""
                               << ",\"n\":" << G.n
                               << ",\"m\":" << G.m
                               << ",\"g6\":\"" << json_escape(G.g6) << "\""
                               << ",\"canonInt\":" << G.canonInt
                               << ",\"dim\":" << rr.dim
                               << ",\"total\":" << rr.total_betti
                               << ",\"betti\":";
                            write_vec_json(fd, rr.betti);
                            fd << ",\"ess\":";
                            write_vec_json(fd, rr.ess);
                            fd << ",\"indec\":";
                            write_vec_json(fd, rr.indec);
                            fd << ",\"genDegree\":" << rr.gen_degree
                               << ",\"cupLength\":" << rr.cup_length
                               << ",\"nzCups\":" << rr.nz_cups
                               << ",\"pdVerified\":" << (rr.pd_verified ? "true" : "false")
                               << ",\"nonFormalWitness\":";
                            if (rr.witness.found) {
                                fd << "{\"found\":true,\"a\":" << rr.witness.a_id
                                   << ",\"b\":" << rr.witness.b_id
                                   << ",\"c\":" << rr.witness.c_id
                                   << ",\"p\":" << rr.witness.target_p
                                   << ",\"w\":" << rr.witness.target_w
                                   << ",\"desc\":\"" << json_escape(rr.witness.class_desc) << "\"}";
                            } else {
                                fd << "{\"found\":false}";
                            }
                            fd << ",\"edges\":[";
                            for (size_t ei = 0; ei < G.edges.size(); ++ei) {
                                if (ei > 0) fd << ",";
                                fd << "[" << G.edges[ei].first << "," << G.edges[ei].second << "]";
                            }
                            fd << "],\"basis\":[";
                            for (size_t bi = 0; bi < rr.basis.size(); ++bi) {
                                const auto& bc = rr.basis[bi];
                                if (bi > 0) fd << ",";
                                // Write compact basis entry + rational rep (first term or full if small)
                                fd << "{\"i\":" << bc.id
                                   << ",\"p\":" << bc.p
                                   << ",\"w\":" << bc.w
                                   << ",\"e\":" << (bc.essential ? 1 : 0)
                                   << ",\"mu\":";
                                write_vec_json(fd, bc.mu);
                                if (rr.total_betti <= 400) {
                                    fd << ",\"r\":[";
                                    bool rf = true;
                                    for (size_t ti = 0; ti < bc.rep_p1.size(); ++ti) {
                                        Rat rat = rat_reconstruct(bc.rep_p1[ti].second, bc.rep_p2[ti].second);
                                        if (!rf) fd << ",";
                                        rf = false;
                                        fd << "[" << bc.rep_p1[ti].first << ",\"" << rat_to_str(rat) << "\"]";
                                    }
                                    fd << "]";
                                }
                                fd << "}";
                            }
                            fd << "],\"cups\":[";
                            // Only dump non-unit cup products for compact storage when total > 250
                            bool include_units = (rr.total_betti <= 120);
                            bool cf = true;
                            for (const auto& ce : rr.cups) {
                                if (!include_units && (rr.basis[ce.i].p == 0 || rr.basis[ce.j].p == 0)) continue;
                                if (!cf) fd << ",";
                                cf = false;
                                fd << "[" << ce.i << "," << ce.j << "," << ce.k << ",\"" << ce.coeff << "\"]";
                            }
                            fd << "]}\n";
                            n_ring_dumped++;
                        }
                    }
                }
            }
        }
    }

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cerr << "DONE in " << std::fixed << std::setprecision(2) << total_s << "s"
              << " | betti=" << n_betti_done
              << " | rings=" << n_ring_done
              << " | dumped=" << n_ring_dumped << "\n";
    return 0;
}
