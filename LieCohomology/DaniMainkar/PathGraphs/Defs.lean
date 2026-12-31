/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Combinatorial definitions and recurrences for path-graph Poincaré polynomials

Contains the six computable/noncomputable definitions from `arXiv:2611.17014v2`:
`pathPQRT`, `pathEssBettiRec`, `pathEssPolyRec`, `pathPolyRec`, `thetaPoly`, and `psiPoly`,
together with pure algebraic recurrences proving:

* the scalar recurrence for `pathEssBettiRec` (Lemma 4.1 on `ℕ`),
* the order-3 recurrence for `thetaPoly` (eliminating formal power series in Theorem 4.3), and
* the order-2 recurrence for `psiPoly` (eliminating formal power series in Theorem 5.4).
-/

@[expose] public section

namespace DaniMainkar

/-- Coupled 4-tuple recurrence `(p_{n,k}, q_{n,k}, r_{n,k}, t_{n,k})` from `arXiv:2611.17014v2`,
Theorem 3.10 (Tables 1–4). Terminates structurally on `n`. -/
def pathPQRT : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (0, 0, 0, 0)
  | _, 0 => (0, 0, 0, 0)
  | 1, 1 => (1, 0, 0, 0)
  | 1, _ => (0, 0, 0, 0)
  | 2, 2 => (0, 0, 1, 1)
  | 2, 3 => (0, 1, 0, 0)
  | 2, _ => (0, 0, 0, 0)
  | 3, 2 => (0, 0, 0, 1)
  | _ + 3, 1 => (0, 0, 0, 0)
  | _ + 3, 2 => (0, 0, 0, 0)
  | n + 3, k + 3 =>
    let (p₁₁, q₁₁, r₁₁, t₁₁) := pathPQRT (n + 2) (k + 2)
    let (p₁₂, q₁₂, r₁₂, t₁₂) := pathPQRT (n + 2) (k + 1)
    let (p₂₁, q₂₁, _r₂₁, _t₂₁) := pathPQRT (n + 1) (k + 2)
    let (p₂₂, q₂₂, r₂₂, t₂₂) := pathPQRT (n + 1) (k + 1)
    let p := r₁₁ + t₁₁
    let q := p₁₂ + p₂₂ + q₁₂ + q₂₂ + r₁₂
    let r := r₂₂ + t₁₂ + t₂₂
    let t := p₁₁ + p₂₁ + q₁₁ + q₂₁ + r₁₁
    (p, q, r, t)
termination_by n _ => n

/-- Essential Betti number `β_k(P_n)` computed via Theorem 3.10 of `arXiv:2611.17014v2`. -/
def pathEssBettiRec (n k : ℕ) : ℕ :=
  let (p, q, r, t) := pathPQRT n k
  p + q + r + t

/-- Essential Poincaré polynomial `β(P_n, x)` via Lemma 4.2 of `arXiv:2611.17014v2`. -/
noncomputable def pathEssPolyRec : ℕ → Polynomial ℕ
  | 0 => 1
  | 1 => Polynomial.X
  | 2 => Polynomial.monomial 2 2 + Polynomial.monomial 3 1
  | 3 =>
    Polynomial.monomial 2 1 + Polynomial.monomial 3 4 +
      Polynomial.monomial 4 3 + Polynomial.monomial 5 1
  | n + 4 =>
    Polynomial.X ^ 2 * pathEssPolyRec (n + 3) +
      Polynomial.X ^ 2 * (3 + Polynomial.X) * pathEssPolyRec (n + 2) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * pathEssPolyRec (n + 1)

/-- Total Poincaré polynomial `b(P_n, x)` via Lemma 5.3 of `arXiv:2611.17014v2`. -/
noncomputable def pathPolyRec : ℕ → Polynomial ℕ
  | 0 => 1
  | 1 => 1 + Polynomial.X
  | 2 => 1 + Polynomial.monomial 1 2 + Polynomial.monomial 2 2 + Polynomial.monomial 3 1
  | n + 3 =>
    (1 + Polynomial.X ^ 2) * pathPolyRec (n + 2) +
      Polynomial.X * (1 + Polynomial.X) ^ 2 * pathPolyRec (n + 1)

/-- Auxiliary polynomial `Θ_ℓ(x)` from `arXiv:2611.17014v2`, Theorem 4.3 (Eq. (21)). -/
noncomputable def thetaPoly (ℓ : ℕ) : Polynomial ℕ :=
  ∑ n ∈ Finset.range (ℓ + 1),
    ∑ m ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (m + 1),
        if n + m + k = ℓ then
          Polynomial.C (Nat.choose n m * Nat.choose m k) *
            Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ k
        else 0

/-- Auxiliary polynomial `Ψ_ℓ(x)` from `arXiv:2611.17014v2`, Theorem 5.4. -/
noncomputable def psiPoly (ℓ : ℕ) : Polynomial ℕ :=
  ∑ n ∈ Finset.Icc ((ℓ + 1) / 2) ℓ,
    Polynomial.C (Nat.choose n (2 * n - ℓ)) *
      Polynomial.X ^ (ℓ - n) *
      (1 + Polynomial.X ^ 2) ^ (2 * n - ℓ) *
      (1 + Polynomial.X) ^ (2 * (ℓ - n))

namespace PathGraphs

/-- First component `p_{n,k}` of `pathPQRT n k`. -/
def pathP (n k : ℕ) : ℕ := (pathPQRT n k).1

/-- Second component `q_{n,k}` of `pathPQRT n k`. -/
def pathQ (n k : ℕ) : ℕ := (pathPQRT n k).2.1

/-- Third component `r_{n,k}` of `pathPQRT n k`. -/
def pathR (n k : ℕ) : ℕ := (pathPQRT n k).2.2.1

/-- Fourth component `t_{n,k}` of `pathPQRT n k`. -/
def pathT (n k : ℕ) : ℕ := (pathPQRT n k).2.2.2

/-- Sum decomposition of `pathEssBettiRec`. -/
lemma pathEssBettiRec_eq_sum (n k : ℕ) :
    pathEssBettiRec n k = pathP n k + pathQ n k + pathR n k + pathT n k := by
  simp only [pathEssBettiRec, pathP, pathQ, pathR, pathT]

@[simp] lemma pathPQRT_zero_left (k : ℕ) : pathPQRT 0 k = (0, 0, 0, 0) := by
  unfold pathPQRT; rfl

@[simp] lemma pathPQRT_zero_right (n : ℕ) : pathPQRT n 0 = (0, 0, 0, 0) := by
  cases n <;> simp [pathPQRT]

@[simp] lemma pathPQRT_one_one : pathPQRT 1 1 = (1, 0, 0, 0) := by
  unfold pathPQRT; rfl

@[simp] lemma pathPQRT_one_of_ne_one {k : ℕ} (hk : k ≠ 1) : pathPQRT 1 k = (0, 0, 0, 0) := by
  cases k with
  | zero => simp
  | succ j =>
    cases j with
    | zero => exact (hk rfl).elim
    | succ _ => simp [pathPQRT]

lemma pathPQRT_two_one : pathPQRT 2 1 = (0, 0, 0, 0) := by
  unfold pathPQRT; rfl

@[simp] lemma pathPQRT_two_two : pathPQRT 2 2 = (0, 0, 1, 1) := by
  unfold pathPQRT; rfl

@[simp] lemma pathPQRT_two_three : pathPQRT 2 3 = (0, 1, 0, 0) := by
  unfold pathPQRT; rfl

@[simp] lemma pathPQRT_two_of_ne {k : ℕ} (h2 : k ≠ 2) (h3 : k ≠ 3) :
    pathPQRT 2 k = (0, 0, 0, 0) := by
  match k with
  | 0 | 1 | _ + 4 => simp [pathPQRT]
  | 2 => exact (h2 rfl).elim
  | 3 => exact (h3 rfl).elim

@[simp] lemma pathPQRT_three_two : pathPQRT 3 2 = (0, 0, 0, 1) := by
  unfold pathPQRT; rfl

@[simp] lemma pathPQRT_add_three_one (n : ℕ) : pathPQRT (n + 3) 1 = (0, 0, 0, 0) := by
  unfold pathPQRT; rfl

@[simp] lemma pathPQRT_add_four_two (n : ℕ) : pathPQRT (n + 4) 2 = (0, 0, 0, 0) := by
  unfold pathPQRT; rfl

lemma pathP_add_three (n k : ℕ) :
    pathP (n + 3) (k + 3) = pathR (n + 2) (k + 2) + pathT (n + 2) (k + 2) := by
  simp [pathP, pathR, pathT, pathPQRT]

lemma pathQ_add_three (n k : ℕ) :
    pathQ (n + 3) (k + 3) =
      pathP (n + 2) (k + 1) + pathP (n + 1) (k + 1) +
        pathQ (n + 2) (k + 1) + pathQ (n + 1) (k + 1) + pathR (n + 2) (k + 1) := by
  simp [pathQ, pathP, pathR, pathPQRT]

lemma pathR_add_three (n k : ℕ) :
    pathR (n + 3) (k + 3) =
      pathR (n + 1) (k + 1) + pathT (n + 2) (k + 1) + pathT (n + 1) (k + 1) := by
  simp [pathR, pathT, pathPQRT]

lemma pathT_add_three (n k : ℕ) :
    pathT (n + 3) (k + 3) =
      pathP (n + 2) (k + 2) + pathP (n + 1) (k + 2) +
        pathQ (n + 2) (k + 2) + pathQ (n + 1) (k + 2) + pathR (n + 2) (k + 2) := by
  simp [pathT, pathP, pathQ, pathR, pathPQRT]

/-- Shift identity `q_{n, k+1} = t_{n, k}` for all `n, k`. -/
lemma pathQ_succ (n k : ℕ) : pathQ n (k + 1) = pathT n k := by
  match n with
  | 0 => simp [pathQ, pathT]
  | 1 =>
    by_cases hk : k = 0
    · subst hk; simp [pathQ, pathT]
    · simp [pathQ, pathT, pathPQRT_one_of_ne_one (by omega : k + 1 ≠ 1)]
      by_cases h1 : k = 1
      · subst h1; simp
      · simp [pathPQRT_one_of_ne_one h1]
  | 2 =>
    match k with
    | 0 | 1 | 2 | 3 | _ + 4 => simp [pathQ, pathT]
  | m + 3 =>
    match k with
    | 0 => simp [pathQ, pathT]
    | 1 =>
      cases m with
      | zero => simp [pathQ, pathT]
      | succ j => simp [pathQ, pathT]
    | 2 =>
      rw [show (2 : ℕ) + 1 = 0 + 3 from rfl, pathQ_add_three]
      cases m with
      | zero => simp [pathP, pathQ, pathR, pathT]
      | succ j =>
        cases j with
        | zero => simp [pathP, pathQ, pathR, pathT]
        | succ j' => simp [pathP, pathQ, pathR, pathT]
    | j + 3 =>
      rw [show j + 3 + 1 = (j + 1) + 3 from rfl, pathQ_add_three, pathT_add_three]

/-- Recurrence for `p_{n,k}` valid for all `n, k : ℕ`. -/
lemma pathP_eq (n k : ℕ) :
    pathP n k = pathR (n - 1) (k - 1) + pathT (n - 1) (k - 1) +
      if n = 1 ∧ k = 1 then 1 else 0 := by
  match n, k with
  | 0, _ | _, 0 => simp [pathP, pathR, pathT]
  | 1, 1 => simp [pathP, pathR, pathT]
  | 1, _ + 2 => simp [pathP, pathR, pathT]
  | 2, 1 => simp [pathP, pathR, pathT]
  | 2, k' + 2 =>
    by_cases h1 : k' = 0
    · subst h1; simp [pathP, pathR, pathT]
    · by_cases h2 : k' = 1
      · subst h2; simp [pathP, pathR, pathT]
      · simp [pathP, pathR, pathT, pathPQRT_two_of_ne (by omega : k' + 2 ≠ 2)
          (by omega : k' + 2 ≠ 3), pathPQRT_one_of_ne_one (by omega : k' + 1 ≠ 1)]
  | m + 3, 1 => simp [pathP, pathR, pathT]
  | m + 3, 2 =>
    cases m with
    | zero => simp [pathP, pathR, pathT]
    | succ j => simp [pathP, pathR, pathT]
  | m + 3, j + 3 =>
    simpa [pathP, pathR, pathT] using pathP_add_three m j

/-- Identity `t_{n,k} = r_{n,k} + r_{n-1,k} + r_{n-1,k-1}` valid for all `n, k : ℕ`. -/
lemma pathT_eq (n k : ℕ) :
    pathT n k = pathR n k + pathR (n - 1) k + pathR (n - 1) (k - 1) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    match n with
    | 0 => simp [pathT, pathR]
    | 1 =>
      match k with
      | 0 | 1 | _ + 2 => simp [pathT, pathR]
    | 2 =>
      match k with
      | 0 | 1 | 2 | 3 | _ + 4 => simp [pathT, pathR]
    | m + 3 =>
      match k with
      | 0 => simp [pathT, pathR]
      | 1 =>
        cases m with
        | zero => simp [pathT, pathR]
        | succ j => simp [pathT, pathR]
      | 2 =>
        cases m with
        | zero => simp [pathT, pathR]
        | succ j =>
          cases j with
          | zero => simp [pathT, pathR]
          | succ j' => simp [pathT, pathR]
      | j + 3 =>
        rw [pathT_add_three, pathQ_succ, pathQ_succ]
        rw [pathP_eq (m + 2) (j + 2), pathP_eq (m + 1) (j + 2)]
        have hδ1 : ¬(m + 2 = 1 ∧ j + 2 = 1) := by omega
        have hδ2 : ¬(m + 1 = 1 ∧ j + 2 = 1) := by omega
        simp only [hδ1, hδ2, ↓reduceIte, add_zero, Nat.add_sub_cancel]
        have hr1 : pathR (m + 3) (j + 3) =
            pathR (m + 1) (j + 1) + pathT (m + 2) (j + 1) + pathT (m + 1) (j + 1) :=
          pathR_add_three m j
        have hr2 : pathR (m + 2) (j + 3) =
            pathR m (j + 1) + pathT (m + 1) (j + 1) + pathT m (j + 1) := by
          cases m with
          | zero =>
            simp only [pathR, pathT, pathPQRT_zero_left, add_zero, zero_add]
            have h1 : pathPQRT 2 (j + 3) = if j = 0 then (0, 1, 0, 0) else (0, 0, 0, 0) := by
              cases j with
              | zero => simp
              | succ j' => exact pathPQRT_two_of_ne (by omega) (by omega)
            have h2 : pathPQRT 1 (j + 1) = if j = 0 then (1, 0, 0, 0) else (0, 0, 0, 0) := by
              cases j with
              | zero => simp
              | succ j' => exact pathPQRT_one_of_ne_one (by omega)
            rw [h1, h2]; split_ifs <;> rfl
          | succ m' =>
            have h3 := pathR_add_three m' j
            exact h3
        have ht1 := ih (m + 1) (by omega) (j + 1)
        have ht2 := ih m (by omega) (j + 1)
        simp only [Nat.add_sub_cancel] at ht1 ht2
        rw [show m + 3 - 1 = m + 2 from rfl, show j + 3 - 1 = j + 2 from rfl,
          show m + 2 - 1 = m + 1 from rfl, show j + 2 - 1 = j + 1 from rfl,
          hr1, hr2, ht1, ht2]
        omega

/-- Linear recurrence operator `R_op` from Lemma 4.1 of `arXiv:2611.17014v2`. -/
def rOp (f : ℕ → ℕ → ℕ) (n k : ℕ) : ℕ :=
  f (n - 1) (k - 2) + 3 * f (n - 2) (k - 2) + f (n - 2) (k - 3) +
    f (n - 3) (k - 2) + f (n - 3) (k - 3)

/-- Linear combination operator `L_op` expressing `pathEssBettiRec` in terms of `pathR`. -/
def lOp (f : ℕ → ℕ → ℕ) (n k : ℕ) : ℕ :=
  2 * f n k + f (n - 1) k + 4 * f (n - 1) (k - 1) +
    f (n - 2) (k - 1) + f (n - 2) (k - 2) + f n (k - 1) + f (n - 1) (k - 2)

/-- Recurrence for `r_{n,k}` valid for all `n, k : ℕ`. -/
lemma pathR_eq (n k : ℕ) :
    pathR n k = rOp pathR n k + if n = 2 ∧ k = 2 then 1 else 0 := by
  match n with
  | 0 => simp [pathR, rOp]
  | 1 =>
    match k with
    | 0 | 1 | _ + 2 => simp [pathR, rOp]
  | 2 =>
    match k with
    | 0 | 1 | 2 | 3 | _ + 4 => simp [pathR, rOp]
  | m + 3 =>
    match k with
    | 0 | 1 => simp [pathR, rOp]
    | 2 =>
      cases m with
      | zero => simp [pathR, rOp]
      | succ j => simp [pathR, rOp]
    | j + 3 =>
      have hδ : ¬(m + 3 = 2 ∧ j + 3 = 2) := by omega
      simp only [hδ, ↓reduceIte, add_zero]
      rw [pathR_add_three, pathT_eq (m + 2) (j + 1), pathT_eq (m + 1) (j + 1)]
      simp only [rOp]
      rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl,
        show m + 3 - 3 = m from rfl, show m + 2 - 1 = m + 1 from rfl,
        show m + 1 - 1 = m from rfl, show j + 3 - 2 = j + 1 from rfl,
        show j + 3 - 3 = j from rfl, show j + 1 - 1 = j from rfl]
      ring

/-- Expression of `pathEssBettiRec` as `lOp pathR + δ_{1,1}` for all `n, k : ℕ`. -/
lemma pathEssBettiRec_eq_lOp (n k : ℕ) :
    pathEssBettiRec n k = lOp pathR n k + if n = 1 ∧ k = 1 then 1 else 0 := by
  rw [pathEssBettiRec_eq_sum]
  cases k with
  | zero => simp [pathP, pathQ, pathR, pathT, lOp]
  | succ j =>
    rw [pathQ_succ, pathP_eq, pathT_eq n (j + 1), pathT_eq n j,
      show j + 1 - 1 = j from rfl, pathT_eq (n - 1) j]
    simp only [lOp]
    rw [show n - 1 - 1 = n - 2 from Nat.sub_sub n 1 1,
      show j + 1 - 1 = j from rfl, show j + 1 - 2 = j - 1 from by omega]
    ring

/-- Commutativity of `lOp` and `rOp` for `n ≥ 4, k ≥ 4`. -/
private lemma lOp_rOp_comm (f : ℕ → ℕ → ℕ) {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) :
    lOp (rOp f) n k = rOp (lOp f) n k := by
  simp only [lOp, rOp]
  have hsub (a b c : ℕ) : a - b - c = a - (b + c) := Nat.sub_sub a b c
  simp only [hsub]
  simp only [show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl,
    show 2 + 2 = 4 from rfl, show 2 + 3 = 5 from rfl]
  have _ := hn; have _ := hk
  ring

/-- Scalar recurrence for `pathEssBettiRec` (Lemma 4.1 of `arXiv:2611.17014v2`). -/
theorem pathEssBettiRec_scalar {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) :
    pathEssBettiRec n k =
      pathEssBettiRec (n - 1) (k - 2) +
        3 * pathEssBettiRec (n - 2) (k - 2) +
        pathEssBettiRec (n - 2) (k - 3) +
        pathEssBettiRec (n - 3) (k - 2) +
        pathEssBettiRec (n - 3) (k - 3) := by
  have hlOp_add : ∀ (f g : ℕ → ℕ → ℕ) a b,
      lOp (fun x y ↦ f x y + g x y) a b = lOp f a b + lOp g a b := by
    intro f g a b; simp only [lOp]; ring
  have hrOp_add : ∀ (f g : ℕ → ℕ → ℕ) a b,
      rOp (fun x y ↦ f x y + g x y) a b = rOp f a b + rOp g a b := by
    intro f g a b; simp only [rOp]; ring
  have hL : pathEssBettiRec n k = lOp (rOp pathR) n k + if n = 4 ∧ k = 4 then 1 else 0 := by
    have h1 := pathEssBettiRec_eq_lOp n k
    have hδ1 : ¬(n = 1 ∧ k = 1) := by omega
    rw [h1, ite_eq_right hδ1, add_zero]
    have hfun : pathR = fun x y ↦ rOp pathR x y + if x = 2 ∧ y = 2 then 1 else 0 :=
      funext fun x ↦ funext fun y ↦ pathR_eq x y
    conv_lhs => rw [hfun]
    rw [hlOp_add]
    congr 1
    simp only [lOp]
    split_ifs <;> omega
  have hR : rOp pathEssBettiRec n k =
      rOp (lOp pathR) n k + if n = 4 ∧ k = 4 then 1 else 0 := by
    have hfun : pathEssBettiRec = fun x y ↦ lOp pathR x y + if x = 1 ∧ y = 1 then 1 else 0 :=
      funext fun x ↦ funext fun y ↦ pathEssBettiRec_eq_lOp x y
    rw [hfun, hrOp_add]
    congr 1
    simp only [rOp]
    split_ifs <;> omega
  change pathEssBettiRec n k = rOp pathEssBettiRec n k
  rw [hL, hR, lOp_rOp_comm pathR hn hk]

/-- Value of `thetaPoly 0`. -/
lemma thetaPoly_zero : thetaPoly 0 = 1 := by
  simp [thetaPoly]

/-- Value of `thetaPoly 1`. -/
lemma thetaPoly_one : thetaPoly 1 = Polynomial.X ^ 2 := by
  simp [thetaPoly, Finset.sum_range_succ]

/-- Value of `thetaPoly 2`. -/
lemma thetaPoly_two :
    thetaPoly 2 = Polynomial.X ^ 4 + Polynomial.X ^ 2 * (3 + Polynomial.X) := by
  simp only [thetaPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Inner term of `thetaPoly`. -/
private noncomputable def thetaTerm (n m k : ℕ) : Polynomial ℕ :=
  Polynomial.C (Nat.choose n m * Nat.choose m k) *
    Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ k

/-- Recurrence helper: splits the outer `m` sum using Pascal's identity. -/
private lemma thetaSum_pascal_m (ℓ n : ℕ) :
    ∑ m ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (m + 1),
        (if (n + 1) + m + k = ℓ + 3 then thetaTerm (n + 1) m k else 0) =
      Polynomial.X ^ 2 * (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (if n + m + k = ℓ + 2 then thetaTerm n m k else 0)) +
      Polynomial.X ^ 2 * (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 2),
          (if n + m + k = ℓ + 1 then
            Polynomial.C (Nat.choose n m * Nat.choose (m + 1) k) *
              Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m + 1 - k) *
              (1 + Polynomial.X) ^ k
          else 0)) := by
  have hL : ∑ m ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (m + 1),
        (if (n + 1) + m + k = ℓ + 3 then thetaTerm (n + 1) m k else 0) =
      (∑ k ∈ Finset.range 1,
        (if (n + 1) + 0 + k = ℓ + 3 then thetaTerm (n + 1) 0 k else 0)) +
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 2),
        (if (n + 1) + (m + 1) + k = ℓ + 3 then thetaTerm (n + 1) (m + 1) k else 0) := by
    rw [Finset.sum_range_succ']; exact add_comm _ _
  rw [hL]
  have h0 : ∑ k ∈ Finset.range 1,
        (if (n + 1) + 0 + k = ℓ + 3 then thetaTerm (n + 1) 0 k else 0) =
      Polynomial.X ^ 2 * ∑ k ∈ Finset.range 1,
        (if n + 0 + k = ℓ + 2 then thetaTerm n 0 k else 0) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    by_cases h : n = ℓ + 2
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [thetaTerm, Nat.choose_zero_right, mul_one, pow_zero, Nat.sub_self, map_one,
        one_mul, Nat.mul_add]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  have hsplit : ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 2),
        (if (n + 1) + (m + 1) + k = ℓ + 3 then thetaTerm (n + 1) (m + 1) k else 0) =
      Polynomial.X ^ 2 * (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 2),
        (if n + (m + 1) + k = ℓ + 2 then thetaTerm n (m + 1) k else 0)) +
      Polynomial.X ^ 2 * (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 2),
        (if n + m + k = ℓ + 1 then
          Polynomial.C (Nat.choose n m * Nat.choose (m + 1) k) *
            Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m + 1 - k) * (1 + Polynomial.X) ^ k
        else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : n + m + k = ℓ + 1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h]
      simp only [thetaTerm, Nat.choose_succ_succ n m, add_mul, map_add, Nat.mul_add]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h, mul_zero, add_zero]
  rw [h0, hsplit, ← add_assoc, ← mul_add]
  congr 1; congr 1
  rw [Finset.sum_range_succ' (fun m ↦ ∑ k ∈ Finset.range (m + 1),
    if n + m + k = ℓ + 2 then thetaTerm n m k else 0) n, add_comm]
  congr 1
  rw [Finset.sum_range_succ (fun m ↦ ∑ k ∈ Finset.range (m + 2),
    if n + (m + 1) + k = ℓ + 2 then thetaTerm n (m + 1) k else 0) n]
  have hlast : ∑ k ∈ Finset.range (n + 2),
      (if n + (n + 1) + k = ℓ + 2 then thetaTerm n (n + 1) k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp [thetaTerm]
  rw [hlast, add_zero]

/-- Recurrence helper: splits the inner `k` sum using Pascal's identity. -/
private lemma thetaSum_pascal_k (ℓ n m : ℕ) :
    ∑ k ∈ Finset.range (m + 2),
        (if n + m + k = ℓ + 1 then
          Polynomial.C (Nat.choose n m * Nat.choose (m + 1) k) *
            Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m + 1 - k) * (1 + Polynomial.X) ^ k
        else 0) =
      (3 + Polynomial.X) * (∑ k ∈ Finset.range (m + 1),
        (if n + m + k = ℓ + 1 then thetaTerm n m k else 0)) +
      (1 + Polynomial.X) * (∑ k ∈ Finset.range (m + 1),
        (if n + m + k = ℓ then thetaTerm n m k else 0)) := by
  have hL : ∑ k ∈ Finset.range (m + 2),
        (if n + m + k = ℓ + 1 then
          Polynomial.C (Nat.choose n m * Nat.choose (m + 1) k) *
            Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m + 1 - k) * (1 + Polynomial.X) ^ k
        else 0) =
      (if n + m = ℓ + 1 then
        Polynomial.C (Nat.choose n m) * Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m + 1)
      else 0) +
      ∑ k ∈ Finset.range (m + 1),
        (if n + m + (k + 1) = ℓ + 1 then
          Polynomial.C (Nat.choose n m * Nat.choose (m + 1) (k + 1)) *
            Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m - k) *
            (1 + Polynomial.X) ^ (k + 1)
        else 0) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp [Nat.choose_zero_right]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
  rw [hL]
  have hsplit : ∑ k ∈ Finset.range (m + 1),
        (if n + m + (k + 1) = ℓ + 1 then
          Polynomial.C (Nat.choose n m * Nat.choose (m + 1) (k + 1)) *
            Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m - k) *
            (1 + Polynomial.X) ^ (k + 1)
        else 0) =
      (3 + Polynomial.X) * (∑ k ∈ Finset.range (m + 1),
        (if n + m + (k + 1) = ℓ + 1 then thetaTerm n m (k + 1) else 0)) +
      (1 + Polynomial.X) * (∑ k ∈ Finset.range (m + 1),
        (if n + m + k = ℓ then thetaTerm n m k else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h : n + m + k = ℓ
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h]
      simp only [thetaTerm, Nat.choose_succ_succ m k, mul_add, map_add]
      by_cases hkm : k = m
      · subst hkm
        simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero, map_zero,
          zero_mul, add_zero, pow_succ]
        ring
      · have hsub : m - k = m - (k + 1) + 1 := by omega
        have hp : ((3 : Polynomial ℕ) + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ (k + 1) =
            (3 + Polynomial.X) * ((3 + Polynomial.X) ^ (m - (k + 1)) *
              (1 + Polynomial.X) ^ (k + 1)) := by
          rw [hsub, pow_succ]; ring
        have h1 : ((3 : Polynomial ℕ) + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ (k + 1) =
            (1 + Polynomial.X) * ((3 + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ k) := by
          rw [pow_succ]; ring
        calc _ = Polynomial.C (Nat.choose n m * Nat.choose m (k + 1)) *
              Polynomial.X ^ (2 * n) *
              ((3 + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ (k + 1)) +
            Polynomial.C (Nat.choose n m * Nat.choose m k) *
              Polynomial.X ^ (2 * n) *
              ((3 + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ (k + 1)) := by
              rw [add_comm]; ring
          _ = _ := by
              congr 1
              · rw [hp]; ring
              · rw [h1]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
      simp
  rw [hsplit, ← add_assoc]
  congr 1
  rw [Finset.sum_range_succ' (fun k ↦ if n + m + k = ℓ + 1 then thetaTerm n m k else 0) m,
    mul_add, add_comm ((3 + Polynomial.X) * ∑ k ∈ Finset.range m, _)]
  congr 1
  · by_cases h : n + m = ℓ + 1
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      simp only [thetaTerm, Nat.choose_zero_right, mul_one, pow_zero, Nat.sub_zero, pow_succ]
      ring
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
  · congr 1
    rw [Finset.sum_range_succ (fun k ↦
      if n + m + (k + 1) = ℓ + 1 then thetaTerm n m (k + 1) else 0) m]
    simp [thetaTerm]

/-- Order-3 recurrence for `thetaPoly` (eliminates formal power series in Theorem 4.3). -/
lemma thetaPoly_add_three (ℓ : ℕ) :
    thetaPoly (ℓ + 3) =
      Polynomial.X ^ 2 * thetaPoly (ℓ + 2) +
        Polynomial.X ^ 2 * (3 + Polynomial.X) * thetaPoly (ℓ + 1) +
        Polynomial.X ^ 2 * (1 + Polynomial.X) * thetaPoly ℓ := by
  have htrim : ∀ r N : ℕ, r ≤ N →
      thetaPoly r = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (m + 1), if n + m + k = r then thetaTerm n m k else 0 := by
    intro r N hle
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_
    have hgt : r < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    exact ite_eq_right (by omega)
  rw [htrim (ℓ + 3) (ℓ + 3) le_rfl, Finset.sum_range_succ']
  have hzero : ∑ m ∈ Finset.range 1, ∑ k ∈ Finset.range (m + 1),
      (if 0 + m + k = ℓ + 3 then thetaTerm 0 m k else 0) = 0 := by simp
  rw [hzero, add_zero]
  conv_lhs =>
    arg 2; ext n
    rw [thetaSum_pascal_m ℓ n]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [htrim (ℓ + 2) (ℓ + 2) le_rfl, htrim (ℓ + 1) (ℓ + 2) (by omega),
    htrim ℓ (ℓ + 2) (by omega)]
  have hmid : ∑ n ∈ Finset.range (ℓ + 3), ∑ m ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (m + 2),
          (if n + m + k = ℓ + 1 then
            Polynomial.C (Nat.choose n m * Nat.choose (m + 1) k) *
              Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m + 1 - k) *
              (1 + Polynomial.X) ^ k
          else 0) =
      (3 + Polynomial.X) * (∑ n ∈ Finset.range (ℓ + 3), ∑ m ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (m + 1),
          if n + m + k = ℓ + 1 then thetaTerm n m k else 0) +
      (1 + Polynomial.X) * (∑ n ∈ Finset.range (ℓ + 3), ∑ m ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (m + 1),
          if n + m + k = ℓ then thetaTerm n m k else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ thetaSum_pascal_k ℓ n m
  rw [hmid]; ring

/-- Value of `psiPoly 0`. -/
lemma psiPoly_zero : psiPoly 0 = 1 := by
  simp [psiPoly]

/-- Value of `psiPoly 1`. -/
lemma psiPoly_one : psiPoly 1 = 1 + Polynomial.X ^ 2 := by
  simp [psiPoly]

/-- Rewrites `psiPoly ℓ` as a sum over `Finset.range (ℓ + 1)` using `Nat.choose_symm`. -/
lemma psiPoly_eq_sum_range (ℓ : ℕ) :
    psiPoly ℓ = ∑ n ∈ Finset.range (ℓ + 1),
      Polynomial.C (Nat.choose n (ℓ - n)) *
        Polynomial.X ^ (ℓ - n) *
        (1 + Polynomial.X ^ 2) ^ (2 * n - ℓ) *
        (1 + Polynomial.X) ^ (2 * (ℓ - n)) := by
  unfold psiPoly
  symm
  rw [← Finset.sum_subset (show Finset.Icc ((ℓ + 1) / 2) ℓ ⊆ Finset.range (ℓ + 1) from
    fun n hn ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega))]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h1 : (ℓ + 1) / 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h2 : n ≤ ℓ := (Finset.mem_Icc.mp hn).2
    have hle : ℓ - n ≤ n := by omega
    rw [show 2 * n - ℓ = n - (ℓ - n) by omega, Nat.choose_symm hle]
  · intro n hn hnot
    have hlt : n < ℓ - n := by
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, map_zero, zero_mul, zero_mul, zero_mul]

/-- Order-2 recurrence for `psiPoly` (eliminates formal power series in Theorem 5.4). -/
lemma psiPoly_add_two (ℓ : ℕ) :
    psiPoly (ℓ + 2) =
      (1 + Polynomial.X ^ 2) * psiPoly (ℓ + 1) +
        Polynomial.X * (1 + Polynomial.X) ^ 2 * psiPoly ℓ := by
  rw [psiPoly_eq_sum_range (ℓ + 2), psiPoly_eq_sum_range (ℓ + 1), psiPoly_eq_sum_range ℓ]
  rw [Finset.sum_range_succ' _ (ℓ + 2)]
  have hz : Polynomial.C (Nat.choose 0 (ℓ + 2 - 0)) * Polynomial.X ^ (ℓ + 2 - 0) *
      (1 + Polynomial.X ^ 2) ^ (2 * 0 - (ℓ + 2)) *
      (1 + Polynomial.X) ^ (2 * (ℓ + 2 - 0)) = 0 := by simp
  rw [hz, add_zero]
  rw [Finset.sum_range_succ _ (ℓ + 1)]
  have htop : Polynomial.C (Nat.choose (ℓ + 2) (ℓ + 2 - (ℓ + 2))) *
      Polynomial.X ^ (ℓ + 2 - (ℓ + 2)) *
      (1 + Polynomial.X ^ 2) ^ (2 * (ℓ + 2) - (ℓ + 2)) *
      (1 + Polynomial.X) ^ (2 * (ℓ + 2 - (ℓ + 2))) =
      (1 + Polynomial.X ^ 2) *
        (Polynomial.C (Nat.choose (ℓ + 1) (ℓ + 1 - (ℓ + 1))) *
          Polynomial.X ^ (ℓ + 1 - (ℓ + 1)) *
          (1 + Polynomial.X ^ 2) ^ (2 * (ℓ + 1) - (ℓ + 1)) *
          (1 + Polynomial.X) ^ (2 * (ℓ + 1 - (ℓ + 1)))) := by
    simp only [Nat.sub_self, Nat.choose_zero_right, map_one, pow_zero, one_mul, mul_one,
      show 2 * (ℓ + 2) - (ℓ + 2) = (2 * (ℓ + 1) - (ℓ + 1)) + 1 by omega, pow_succ]
    ring
  have hsplit : ∑ n ∈ Finset.range (ℓ + 1),
        Polynomial.C (Nat.choose (n + 1) (ℓ + 2 - (n + 1))) *
          Polynomial.X ^ (ℓ + 2 - (n + 1)) *
          (1 + Polynomial.X ^ 2) ^ (2 * (n + 1) - (ℓ + 2)) *
          (1 + Polynomial.X) ^ (2 * (ℓ + 2 - (n + 1))) =
      (1 + Polynomial.X ^ 2) * (∑ n ∈ Finset.range (ℓ + 1),
        Polynomial.C (Nat.choose n (ℓ + 1 - n)) *
          Polynomial.X ^ (ℓ + 1 - n) *
          (1 + Polynomial.X ^ 2) ^ (2 * n - (ℓ + 1)) *
          (1 + Polynomial.X) ^ (2 * (ℓ + 1 - n))) +
      Polynomial.X * (1 + Polynomial.X) ^ 2 * (∑ n ∈ Finset.range (ℓ + 1),
        Polynomial.C (Nat.choose n (ℓ - n)) *
          Polynomial.X ^ (ℓ - n) *
          (1 + Polynomial.X ^ 2) ^ (2 * n - ℓ) *
          (1 + Polynomial.X) ^ (2 * (ℓ - n))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : n ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub1 : ℓ + 2 - (n + 1) = (ℓ - n) + 1 := by omega
    have hsub2 : ℓ + 1 - n = (ℓ - n) + 1 := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ n (ℓ - n), map_add]
    have hA : ((1 : Polynomial ℕ) + Polynomial.X ^ 2) *
            (1 + Polynomial.X ^ 2) ^ (2 * n - (ℓ + 1)) =
          (1 + Polynomial.X ^ 2) ^ (2 * (n + 1) - (ℓ + 2)) ∨
        Nat.choose n (ℓ - n + 1) = 0 := by
      by_cases hgt : ℓ - n + 1 ≤ n
      · left
        rw [show 2 * (n + 1) - (ℓ + 2) = (2 * n - (ℓ + 1)) + 1 by omega]
        exact (pow_succ' ((1 : Polynomial ℕ) + Polynomial.X ^ 2) (2 * n - (ℓ + 1))).symm
      · right; exact Nat.choose_eq_zero_of_lt (by omega)
    have hB : 2 * (n + 1) - (ℓ + 2) = 2 * n - ℓ := by omega
    have hC : 2 * (ℓ - n + 1) = 2 * (ℓ - n) + 2 := by omega
    rw [hB, hC]
    rcases hA with ha | ha
    · have ha' : ((1 : Polynomial ℕ) + Polynomial.X ^ 2) ^ (2 * n - ℓ) =
          (1 + Polynomial.X ^ 2) * (1 + Polynomial.X ^ 2) ^ (2 * n - (ℓ + 1)) := by
        rw [← hB]; exact ha.symm
      have hp1 : (Polynomial.X : Polynomial ℕ) ^ (ℓ - n + 1) =
          Polynomial.X * Polynomial.X ^ (ℓ - n) := pow_succ' _ _
      have hp2 : ((1 : Polynomial ℕ) + Polynomial.X) ^ (2 * (ℓ - n) + 2) =
          (1 + Polynomial.X) ^ 2 * (1 + Polynomial.X) ^ (2 * (ℓ - n)) := by
        rw [pow_add, mul_comm]
      rw [hp1, hp2, add_mul, add_mul, add_mul, add_comm]
      congr 1
      · rw [ha']; ring
      · ring
    · simp only [ha, map_zero, zero_mul]
      rw [show Polynomial.X ^ (ℓ - n + 1) = Polynomial.X * Polynomial.X ^ (ℓ - n) by
        rw [pow_succ, mul_comm],
        show (1 + Polynomial.X) ^ (2 * (ℓ - n) + 2) =
          (1 + Polynomial.X) ^ 2 * (1 + Polynomial.X) ^ (2 * (ℓ - n)) by
        rw [pow_add, mul_comm]]
      ring
  rw [hsplit, htop, Finset.sum_range_succ (fun n ↦
      Polynomial.C (Nat.choose n (ℓ + 1 - n)) * Polynomial.X ^ (ℓ + 1 - n) *
        ((1 : Polynomial ℕ) + Polynomial.X ^ 2) ^ (2 * n - (ℓ + 1)) *
        (1 + Polynomial.X) ^ (2 * (ℓ + 1 - n)))
    (ℓ + 1)]
  ring

end PathGraphs

end DaniMainkar
