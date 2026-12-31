# Worked Example: Dixmier & Gysin Exact Sequences on \(P_3\)

The path graph \(P_3\) (equivalently the star \(S_2\)) has vertices \(\{1, 2, 3\}\) and edges
\(\{1, 2\}, \{2, 3\}\). Its Dani–Mainkar algebra \(\mathcal{L}(P_3)\) has dimension **5** with
ordered basis \(x_1, x_2, x_3\) (weight 1) and \(x_{1,2}, x_{2,3}\) (weight 2), and brackets
\([x_1, x_2] = x_{1,2}\), \([x_2, x_3] = x_{2,3}\).

This example walks through **all three** tools in the repo on \(P_3\): weight-block matrices, the
Dixmier vertex-deletion sequence (producing the first **triple Massey product** \(C_3\)), and the
Gysin edge-deletion sequence.

## 1. Complete Bigraded Cohomology Table of \(P_3\)

| \(p \setminus w\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | \(b_p(P_3)\) | \(\beta_p(P_3)\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | **1** | · | · | · | · | · | · | · | 1 | 0 |
| **1** | · | **3** | · | · | · | · | · | · | 3 | 0 |
| **2** | · | · | **1** | **5** | · | · | · | · | 6 | 1 |
| **3** | · | · | · | · | **5** | **1** | · | · | 6 | 4 |
| **4** | · | · | · | · | · | · | **3** | · | 3 | 3 |
| **5** | · | · | · | · | · | · | · | **1** | 1 | 1 |

- \(b(P_3, x) = 1 + 3x + 6x^2 + 6x^3 + 3x^4 + x^5\) (total **20** \(= 2^2 F_5\)).
- \(\beta(P_3, x) = x^2 + 4x^3 + 3x^4 + x^5\) (check: `pathEssBettiRec 3` gives `[0, 1, 4, 3, 1]`).
- Notice \(H^{2,2}(P_3) = \mathbb{Q} \cdot [x_1^* x_3^*]\) comes from the **non-edge** \(\{1, 3\}\)!

## 2. All Nonzero Weight-Block Differential Matrices (\(Q\)-convention)

Every matrix below has entries strictly in \(\{-1, 0, 1\}\) (our Lean `ceDiffMatrix` gives the
negative \(-Q\)):

- **Weight \(w = 2\):** \(Q_{1,2} : \operatorname{span}(x_{1,2}^*, x_{2,3}^*) \to \operatorname{span}(x_1^* x_2^*, x_1^* x_3^*, x_2^* x_3^*)\):
  \[
  Q_{1,2} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 1 \end{pmatrix}, \qquad \operatorname{rank} = 2.
  \]
  Hence \(H^{1,2} = 0\) and \(\dim H^{2,2} = 3 - 2 = 1\) (spanned by \([x_1^* x_3^*]\)).

- **Weight \(w = 3\):** \(Q_{2,3} : \operatorname{span}(x_1^* x_{1,2}^*, x_1^* x_{2,3}^*, x_2^* x_{1,2}^*, x_2^* x_{2,3}^*, x_3^* x_{1,2}^*, x_3^* x_{2,3}^*) \to \operatorname{span}(x_1^* x_2^* x_3^*)\):
  \[
  Q_{2,3} = \begin{pmatrix} 0 & -1 & 0 & 0 & -1 & 0 \end{pmatrix}, \qquad \operatorname{rank} = 1.
  \]
  Hence \(\dim H^{2,3} = 6 - 1 = 5\) and \(H^{3,3} = 0\). Notice the **non-trivial cocycle**
  \(x_1^* x_{2,3}^* - x_3^* x_{1,2}^* = x_1^* x_{2,3}^* + x_{1,2}^* x_3^*\) lies in \(\ker Q_{2,3}\)!

- **Weight \(w = 4\):** \(Q_{2,4} : \operatorname{span}(x_{1,2}^* x_{2,3}^*) \to C^{3,4}\) (6-dim),
  sending \(x_{1,2}^* x_{2,3}^* \mapsto x_1^* x_2^* x_{2,3}^* - x_2^* x_3^* x_{1,2}^*\): rank \(1\).
  Hence \(H^{2,4} = 0\) and \(\dim H^{3,4} = 6 - 1 = 5\).

- **Weight \(w = 5\):** \(Q_{3,5} : \operatorname{span}(x_1^* x_{1,2}^* x_{2,3}^*, x_2^* x_{1,2}^* x_{2,3}^*, x_3^* x_{1,2}^* x_{2,3}^*) \to \operatorname{span}(x_1^* x_2^* x_3^* x_{1,2}^*, x_1^* x_2^* x_3^* x_{2,3}^*)\):
  \[
  Q_{3,5} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix}, \qquad \operatorname{rank} = 2.
  \]
  Hence \(\dim H^{3,5} = 3 - 2 = 1\) (spanned by \([x_2^* x_{1,2}^* x_{2,3}^*]\)) and \(H^{4,5} = 0\).

(See [Kernel Rank Certificates](rank-certificates.md) for the Lean 4 certificate proof for \(Q_{1,2}\)
and \(Q_{3,5}\)!)

## 3. Dixmier Exact Sequence (Peeling Vertex \(3\))

Let \(I = \operatorname{span}(x_1, x_2, x_{1,2}, x_{2,3})\) be `vertexDeletedIdeal R (pathGraph 3) 2`
(0-indexed vertex `2` = paper vertex `3`), with complementary element \(X = x_3\). Then
\[
I \cong \mathcal{L}(P_2) \oplus \mathbb{Q} x_{2,3},
\]
so \(\mathcal{D}^\bullet \cong \mathcal{C}^\bullet(P_2) \oplus x_{2,3}^* \mathcal{C}^\bullet(P_2)\)
with differential \(D(\theta + x_{2,3}^* \omega) = Q(\theta) - x_{2,3}^* Q(\omega)\).

The Dixmier connecting map \(\delta^k : H^k(\mathcal{D}^\bullet) \to H^k(\mathcal{D}^\bullet)\) is
\(\frac{\partial}{\partial x_3^*} \circ Q\), which sends:
\[
\delta(\theta + x_{2,3}^* \omega) = x_2^* \omega.
\]
Hence:
- \(\operatorname{im} \delta = x_2^* H^\bullet(P_2)\): in particular,
  \(\delta(x_{2,3}^* [1]) = [x_2^*] \ne 0\), whereas \(\delta(x_{2,3}^* [x_1^*]) = [x_2^* x_1^*] = 0\)
  because \(x_2^* x_1^* = Q(-x_{1,2}^*)\) is exact!
- **Therefore \([x_1^*] \in \kappa_2^1 = \ker(x_2^* \cdot : H^1(P_2) \to H^2(P_2))\)** because
  \(x_2^* x_1^* = Q(-x_{1,2}^*)\)!
- This gives the **triple Massey product** class (paper Example 3.3):
  \[
  C_3(A_1([1])) = C_3([x_1^*]) = [x_3^* x_{1,2}^* + x_{2,3}^* x_1^*] \in \mathcal{H}^{2,3}(P_3)!
  \]
- Every single class in \(\mathcal{H}^\bullet(P_3)\) appears in Lemma 3.2:
  - \(\mathcal{H}^2_3 = \operatorname{span}\bigl(C_3 A_1([1])\bigr)\) (dim 1)
  - \(\mathcal{H}^3_3 = \operatorname{span}\bigl(A_3 B_2([1]),\; A_3 C_2 A_1([1]),\; B_3 A_1([1]),\; C_3 B_2([1])\bigr)\) (dim 4)
  - \(\mathcal{H}^4_3 = \operatorname{span}\bigl(A_3 B_2 A_1([1]),\; B_3 B_2([1]),\; B_3 C_2 A_1([1])\bigr)\) (dim 3)
  - \(\mathcal{H}^5_3 = \operatorname{span}\bigl(B_3 B_2 A_1([1])\bigr)\) (dim 1)

## 4. Gysin Exact Sequence (Deleting Edge \(\{2, 3\}\))

Quotienting \(\mathcal{L}(P_3)\) by the central line \(I = \mathbb{Q} x_{2,3}\) (`edgeCentralIdeal`)
gives \(\mathcal{L}(P_3) / \langle x_{2,3} \rangle \cong \mathcal{L}(P_2 + K_1)\), which has Betti
numbers \((1, 3, 4, 3, 1)\) and extension 2-cocycle \(\omega = x_2^* x_3^*\).

The Gysin sequence reads
\[
\cdots \to H^{p-2}(P_2 + K_1) \xrightarrow{\;-\smile [x_2^* x_3^*]\;} H^p(P_2 + K_1)
\xrightarrow{\;\pi^*\;} H^p(P_3) \xrightarrow{\;\iota_{x_{2,3}}\;} H^{p-1}(P_2 + K_1) \to \cdots
\]

Checking degree \(p = 2\):
- \(H^0(P_2 + K_1) = \mathbb{Q} \cdot [1] \xrightarrow{\smile [x_2^* x_3^*]} \mathbb{Q} \cdot [x_2^* x_3^*] \subset H^2(P_2 + K_1)\) has rank **1**, leaving \(\operatorname{coker} = 4 - 1 = 3\).
- \(H^1(P_2 + K_1) \xrightarrow{\smile [x_2^* x_3^*]} H^3(P_2 + K_1)\) kills \([x_2^*]\) and \([x_3^*]\) (since \((x_2^*)^2 = (x_3^*)^2 = 0\)) and sends \([x_1^*] \mapsto [x_1^* x_2^* x_3^*] = Q(x_{1,2}^* x_3^*) = 0\)! Wait: \([x_1^* x_2^* x_3^*]\) is exact, so the map \(H^1 \to H^3\) is **zero**, giving \(\ker = 3\)!
- Hence \(b_2(P_3) = 3 + 3 = \mathbf{6}\)! Exact agreement with the matrix calculation!
