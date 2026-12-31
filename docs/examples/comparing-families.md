# Comparing Graph Families: Bigraded Surprises

Total Betti numbers hide rich structural phenomena visible only in the **weight bigrading**
\(H^{p,w}(\mathcal{L}(G))\) (where vertices have weight 1 and edges have weight 2).

## 1. Three Dimension-7 Graphs: \(P_4\) vs \(S_3\) vs \(K_3 + K_1\)

All three have \(|V| = 4\), \(|E| = 3\), and \(\dim \mathcal{L}(G) = 7\), yet their cohomology
profiles separate cleanly:

| Graph | \(b_0, \dots, b_7\) | Total | \(H^{2,2}\) | \(H^{3,3}\) | Explanation |
|---|---|---:|---:|---:|---|
| **\(P_4\)** | `1, 4, 11, 16, 16, 11, 4, 1` | 64 | 3 | **0** | No independent set of size 3 |
| **\(S_3 = K_{1,3}\)** | `1, 4, 12, 18, 18, 12, 4, 1` | 70 | 3 | **1** | The 3 leaves form an independent set (`x₂* x₃* x₄*`)! |
| **\(K_3 + K_1\)** | `1, 4, 11, 20, 20, 11, 4, 1` | 72 | 3 | **0** | No independent 3-set; `b₃ = 12 + 8 = 20` via Künneth with `K₁` |

### Full Bigraded Tables

=== "\(P_4\) (total 64)"
    | \(p \setminus w\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
    |---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
    | **0** | 1 | · | · | · | · | · | · | · | · | · | · |
    | **1** | · | 4 | · | · | · | · | · | · | · | · | · |
    | **2** | · | · | 3 | 8 | · | · | · | · | · | · | · |
    | **3** | · | · | · | · | 14 | 2 | · | · | · | · | · |
    | **4** | · | · | · | · | · | 2 | 14 | · | · | · | · |
    | **5** | · | · | · | · | · | · | · | 8 | 3 | · | · |
    | **6** | · | · | · | · | · | · | · | · | · | 4 | · |
    | **7** | · | · | · | · | · | · | · | · | · | · | 1 |

=== "\(S_3\) (total 70)"
    | \(p \setminus w\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
    |---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
    | **0** | 1 | · | · | · | · | · | · | · | · | · | · |
    | **1** | · | 4 | · | · | · | · | · | · | · | · | · |
    | **2** | · | · | 3 | 9 | · | · | · | · | · | · | · |
    | **3** | · | · | · | **1** | 14 | 3 | · | · | · | · | · |
    | **4** | · | · | · | · | · | 3 | 14 | **1** | · | · | · |
    | **5** | · | · | · | · | · | · | · | 9 | 3 | · | · |
    | **6** | · | · | · | · | · | · | · | · | · | 4 | · |
    | **7** | · | · | · | · | · | · | · | · | · | · | 1 |

Notice how **Poincaré duality** acts as a 180° rotation sending \((p, w) \mapsto (d - p, W - w)\),
where \(W = |V| + 2|E| = 10\)!

## 2. Two Symplectic Dimension-8 Graphs: Paw vs \(C_4\)

Both **Paw** and **\(C_4\)** have \(|V| = 4\), \(|E| = 4\), \(\dim = 8\), diameter \(2\), are
**symplectic**, and have the **exact same** \(b_0, b_1, b_2 = (1, 4, 14)\) (same \(b_2\) despite
Paw having a triangle and \(C_4\) having none, because \(\frac{1}{2}\sum \deg^2 - t_3 = 9 - 1 = 8 = 8 - 0\)!).

Yet they diverge immediately at \(p = 3\) and \(p = 4\):

| Graph | \(b_3\) | \(b_4\) | Total | \(H^{4,5}\) | \(H^{4,6}\) | \(H^{4,7}\) |
|---|---:|---:|---:|---:|---:|---:|
| **\(C_4 = K_{2,2}\)** | 25 | 28 | 116 | **0** | **28** | **0** |
| **Paw** | 26 | 30 | 120 | **1** | **28** | **1** |

- \(C_4\) has **pure middle cohomology** — all 28 classes in \(H^4(C_4)\) live at weight \(w = 6\)!
- Paw splits \(H^4(\text{Paw})\) into weights `5, 6, 7` (`1, 28, 1`)!

## 3. Free 2-Step Nilpotent Algebras: \(K_3\) and \(K_4\)

Complete graphs correspond to free 2-step nilpotent Lie algebras (Sigg 1996). Because there are
zero non-edges, \(H^{2,2}(K_n) = 0\) and \(H^{p, p}(K_n) = 0\) for all \(p \ge 2\).

=== "\(K_3\) (dim 6, total 36, symplectic)"
    | \(p \setminus w\) | 0 | 1 | 3 | 4 | 5 | 6 | 8 | 9 | \(b_p\) |
    |---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
    | **0** | 1 | · | · | · | · | · | · | · | 1 |
    | **1** | · | 3 | · | · | · | · | · | · | 3 |
    | **2** | · | · | 8 | · | · | · | · | · | 8 |
    | **3** | · | · | · | 6 | 6 | · | · | · | 12 |
    | **4** | · | · | · | · | · | 8 | · | · | 8 |
    | **5** | · | · | · | · | · | · | 3 | · | 3 |
    | **6** | · | · | · | · | · | · | · | 1 | 1 |

=== "\(K_4\) (dim 10, total 420, non-symplectic)"
    | \(p \setminus w\) | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 16 | \(b_p\) |
    |---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
    | **0** | 1 | · | · | · | · | · | · | · | · | · | · | · | · | · | · | 1 |
    | **1** | · | 4 | · | · | · | · | · | · | · | · | · | · | · | · | · | 4 |
    | **2** | · | · | 20 | · | · | · | · | · | · | · | · | · | · | · | · | 20 |
    | **3** | · | · | · | 20 | 36 | · | · | · | · | · | · | · | · | · | · | 56 |
    | **4** | · | · | · | · | · | 64 | 20 | · | · | · | · | · | · | · | · | 84 |
    | **5** | · | · | · | · | · | · | · | 90 | · | · | · | · | · | · | · | 90 |
    | **6** | · | · | · | · | · | · | · | · | 20 | 64 | · | · | · | · | · | 84 |
    | **7** | · | · | · | · | · | · | · | · | · | · | 36 | 20 | · | · | · | 56 |
    | **8** | · | · | · | · | · | · | · | · | · | · | · | · | 20 | · | · | 20 |
    | **9** | · | · | · | · | · | · | · | · | · | · | · | · | · | 4 | · | 4 |
    | **10** | · | · | · | · | · | · | · | · | · | · | · | · | · | · | 1 | 1 |

## 4. Path Graphs \(P_1, \dots, P_6\) vs Tirao's Lower Bound

| \(n\) | \(\dim \mathcal{L}(P_n)\) | Tirao bound \(2^{n-1+\lfloor (n+1)/2 \rfloor}\) | Exact \(b(P_n, 1) = 2^{n-1} F_{n+2}\) | Ratio \(b / \text{Tirao}\) |
|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 2 | 1.00 |
| 2 | 3 | 4 | 6 | 1.50 |
| 3 | 5 | 16 | 20 | 1.25 |
| 4 | 7 | 32 | 64 | 2.00 |
| 5 | 9 | 128 | 208 | 1.625 |
| 6 | 11 | 256 | 672 | 2.625 |

Asymptotically, the ratio grows as \(\bigl(\frac{1 + \sqrt{5}}{2^{3/2}}\bigr)^n \approx 1.144^n\)!
