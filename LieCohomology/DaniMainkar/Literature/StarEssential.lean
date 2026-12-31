/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.LowDegree
public import LieCohomology.DaniMainkar.Literature.StarGraphs
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Full essential Betti numbers of star graphs (ABGGLP 2025, §4)

Computes `essentialBetti k₀ (starGraph n) p` for all `n, p : ℕ` over any characteristic-zero
field `k₀ : Type` by induced-subgraph Möbius inversion from `bettiNumber_starGraph` and
`bettiNumber_bot`, matching ABGGLP (2025) Lemma 34 and Proposition 39:

* `DaniMainkar.starEssFormula`: closed-form binomial formula for `β_p(S_n)`.
* `DaniMainkar.essentialBetti_starGraph`: `essentialBetti k₀ (starGraph n) p = starEssFormula n p`.
-/

@[expose] public section

namespace DaniMainkar

/-- Closed-form essential Betti number `β_p(S_n)` of the star graph `S_n = K_{1,n}`
(ABGGLP 2025, Lem. 34 & Prop. 39). -/
def starEssFormula (n p : ℕ) : ℕ :=
  if n = 0 then
    if p = 1 then 1 else 0
  else if p < n ∨ 2 * n + 1 < p then
    0
  else if p = n then
    Nat.choose n (n / 2) - 1
  else
    let t₁ := if p ≤ 2 * n then
      Nat.choose (2 * n - p) ((2 * n - p) / 2) * Nat.choose n (2 * n - p)
    else 0
    let t₂ := Nat.choose (2 * n + 1 - p) ((2 * n + 1 - p) / 2) * Nat.choose n (2 * n + 1 - p)
    t₁ + t₂

/-- Core multinomial-Vandermonde identity:
`∑_{j=0}^n C(n, j) * C(j, 2j - (a + b)) * C(2j - (a + b), j - a) = C(n, a) * C(n, b)`. -/
private lemma sum_choose_trinomial (n a b : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      if a ≤ j ∧ b ≤ j ∧ j ≤ a + b then
        Nat.choose n j * (Nat.choose j (2 * j - (a + b)) *
          Nat.choose (2 * j - (a + b)) (j - a))
      else 0) =
    Nat.choose n a * Nat.choose n b := by
  have hterm : ∀ j : ℕ,
      (if a ≤ j ∧ b ≤ j ∧ j ≤ a + b then
        Nat.choose n j * (Nat.choose j (2 * j - (a + b)) *
          Nat.choose (2 * j - (a + b)) (j - a))
      else 0) =
      if a ≤ j ∧ j ≤ a + b then
        Nat.choose n a * (Nat.choose (n - a) (j - a) * Nat.choose a (a + b - j))
      else 0 := fun j ↦ by
    by_cases h1 : a ≤ j ∧ b ≤ j ∧ j ≤ a + b
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.2⟩]
      by_cases hjn : j ≤ n
      · have hs1 : Nat.choose j (2 * j - (a + b)) * Nat.choose (2 * j - (a + b)) (j - a) =
            Nat.choose j (j - a) * Nat.choose (j - (j - a)) (2 * j - (a + b) - (j - a)) :=
          Nat.choose_mul (n := j) (k := 2 * j - (a + b)) (s := j - a) (by omega)
        have hja : j - (j - a) = a := by omega
        have hjb : 2 * j - (a + b) - (j - a) = j - b := by omega
        have hsym : Nat.choose a (j - b) = Nat.choose a (a + b - j) := by
          rw [← Nat.choose_symm (by omega : j - b ≤ a)]
          congr 1; omega
        have hs2 : Nat.choose n j * Nat.choose j (j - a) =
            Nat.choose n (j - a) * Nat.choose (n - (j - a)) (j - (j - a)) :=
          Nat.choose_mul (n := n) (k := j) (s := j - a) (by omega)
        have hsw : Nat.choose n (j - a) * Nat.choose (n - (j - a)) a =
            Nat.choose n a * Nat.choose (n - a) (j - a) := by
          have ha1 := Nat.choose_mul (n := n) (k := j - a + a) (s := j - a) (by omega)
          have ha2 := Nat.choose_mul (n := n) (k := a + (j - a)) (s := a) (by omega)
          rw [show j - a + a - (j - a) = a by omega] at ha1
          rw [show a + (j - a) - a = j - a by omega] at ha2
          rw [← ha1, ← ha2, show j - a + a = a + (j - a) by omega,
            ← Nat.choose_symm (by omega : j - a ≤ a + (j - a))]
          congr 2; omega
        rw [hs1, hja, hjb, hsym, ← mul_assoc, hs2, hja, hsw, mul_assoc]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < j), zero_mul]
        by_cases hna : a ≤ n
        · rw [Nat.choose_eq_zero_of_lt (by omega : n - a < j - a), zero_mul, mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega : n < a), zero_mul]
    · rw [ite_eq_right h1]
      by_cases h2 : a ≤ j ∧ j ≤ a + b
      · rw [ite_eq_left h2, Nat.choose_eq_zero_of_lt (by omega : a < a + b - j),
          mul_zero, mul_zero]
      · rw [ite_eq_right h2]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  by_cases hna : a ≤ n
  · have hbij : (∑ j ∈ Finset.range (n + 1),
        if a ≤ j ∧ j ≤ a + b then
          Nat.choose n a * (Nat.choose (n - a) (j - a) * Nat.choose a (a + b - j))
        else 0) =
        Nat.choose n a * ∑ s ∈ Finset.range (b + 1),
          Nat.choose (n - a) s * Nat.choose a (b - s) := by
      rw [Finset.mul_sum]
      calc (∑ j ∈ Finset.range (n + 1),
            if a ≤ j ∧ j ≤ a + b then
              Nat.choose n a * (Nat.choose (n - a) (j - a) * Nat.choose a (a + b - j))
            else 0)
          = ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ a ≤ j ∧ j ≤ a + b),
              Nat.choose n a * (Nat.choose (n - a) (j - a) * Nat.choose a (a + b - j)) := by
            rw [Finset.sum_filter]
        _ = ∑ s ∈ (Finset.range (b + 1)).filter (fun s ↦ s ≤ n - a),
              Nat.choose n a * (Nat.choose (n - a) s * Nat.choose a (b - s)) :=
            Finset.sum_bij (fun j _ ↦ j - a)
              (fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
              (fun j₁ h₁ j₂ h₂ heq ↦ by
                simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega)
              (fun s hs ↦ by
                simp only [Finset.mem_filter, Finset.mem_range] at hs
                exact ⟨s + a, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
              (fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_range] at hj
                congr 2; congr 1; omega)
        _ = ∑ s ∈ Finset.range (b + 1),
              Nat.choose n a * (Nat.choose (n - a) s * Nat.choose a (b - s)) :=
            Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ by
              simp only [Finset.mem_filter, not_and, not_le] at hnot
              rw [Nat.choose_eq_zero_of_lt (hnot hs), zero_mul, mul_zero]
    rw [hbij]
    congr 1
    have hv := Nat.add_choose_eq (n - a) a b
    rw [Nat.sub_add_cancel hna, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Nat.choose (n - a) i * Nat.choose a j)] at hv
    exact hv.symm
  · have h0 : Nat.choose n a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, zero_mul]
    exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h
      · exact zero_mul _
      · rfl

/-- Sum identity relating `starEssFormula` to `b_p(S_n)` (ABGGLP 2025, Thm. 40). -/
private lemma sum_choose_starEssFormula (n p : ℕ) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.range (n + 1), Nat.choose n j * starEssFormula j p) + Nat.choose n p =
      Nat.choose (n + 1) ((p + 1) / 2) * Nat.choose n (p / 2) := by
  let c := (p + 1) / 2
  let f := p / 2
  have h1 := sum_choose_trinomial n c f
  have h2 := sum_choose_trinomial n f (c - 1)
  have hcf : c + f = p := by omega
  have hfc : f + (c - 1) = p - 1 := by omega
  rw [hcf] at h1
  rw [hfc] at h2
  have hsum :
      (∑ j ∈ Finset.range (n + 1), Nat.choose n j * starEssFormula j p) + Nat.choose n p =
      (∑ j ∈ Finset.range (n + 1),
        if c ≤ j ∧ f ≤ j ∧ j ≤ p then
          Nat.choose n j * (Nat.choose j (2 * j - p) * Nat.choose (2 * j - p) (j - c))
        else 0) +
      (∑ j ∈ Finset.range (n + 1),
        if f ≤ j ∧ c - 1 ≤ j ∧ j ≤ p - 1 then
          Nat.choose n j * (Nat.choose j (2 * j - (p - 1)) *
            Nat.choose (2 * j - (p - 1)) (j - f))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    have hCp : Nat.choose n p =
        ∑ j ∈ Finset.range (n + 1), if j = p then Nat.choose n j else 0 := by
      by_cases hpn : p < n + 1
      · rw [Finset.sum_eq_single p (fun j _ hj ↦ ite_eq_right hj)
          (fun h ↦ absurd (Finset.mem_range.mpr hpn) h), ite_eq_left rfl]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact (Finset.sum_eq_zero fun j hj ↦
          ite_eq_right (ne_of_lt (by rw [Finset.mem_range] at hj; omega))).symm
    rw [hCp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold starEssFormula
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hp1 : p = 1
      · subst hp1; simp [c, f]
      · simp [hp1, c, f, show p ≠ 0 by omega, show 0 ≠ p by omega, show ¬(p ≤ 1) by omega]
    · by_cases hjp : j = p
      · subst hjp
        have hpos : 1 ≤ Nat.choose j (j / 2) := Nat.choose_pos (Nat.div_le_self j 2)
        have hrange1 : c ≤ j ∧ f ≤ j ∧ j ≤ j := by omega
        have hrange2 : ¬(f ≤ j ∧ c - 1 ≤ j ∧ j ≤ j - 1) := by omega
        simp only [hj0, ↓reduceIte, show ¬(j < j ∨ 2 * j + 1 < j) by omega,
          ite_eq_left hrange1, ite_eq_right hrange2, add_zero]
        have hsub : 2 * j - j = j := by omega
        have hjc : j - c = j / 2 := by omega
        rw [hsub, hjc, Nat.choose_self, one_mul]
        calc Nat.choose n j * (Nat.choose j (j / 2) - 1) + Nat.choose n j
            = Nat.choose n j * (Nat.choose j (j / 2) - 1 + 1) := by ring
          _ = Nat.choose n j * Nat.choose j (j / 2) := by rw [Nat.sub_add_cancel hpos]
      · simp only [hj0, hjp, ↓reduceIte, add_zero]
        by_cases hlt : p < j ∨ 2 * j + 1 < p
        · have hr1 : ¬(c ≤ j ∧ f ≤ j ∧ j ≤ p) := by omega
          have hr2 : ¬(f ≤ j ∧ c - 1 ≤ j ∧ j ≤ p - 1) := by omega
          rw [ite_eq_left hlt, mul_zero, ite_eq_right hr1, ite_eq_right hr2, add_zero]
        · rw [ite_eq_right hlt, ite_eq_right (Ne.symm hjp), mul_add]
          congr 1
          · by_cases h2j : p ≤ 2 * j
            · have hr1 : c ≤ j ∧ f ≤ j ∧ j ≤ p := by omega
              rw [ite_eq_left h2j, ite_eq_left hr1, mul_comm (Nat.choose (2 * j - p) _),
                show (2 * j - p) / 2 = j - c by omega]
            · have hr1 : ¬(c ≤ j ∧ f ≤ j ∧ j ≤ p) := by omega
              rw [ite_eq_right h2j, mul_zero, ite_eq_right hr1]
          · have hr2 : f ≤ j ∧ c - 1 ≤ j ∧ j ≤ p - 1 := by
              have h1 : j < p := by omega
              have h2 : p ≤ 2 * j + 1 := by omega
              omega
            rw [ite_eq_left hr2, mul_comm (Nat.choose (2 * j + 1 - p) _),
              show 2 * j - (p - 1) = 2 * j + 1 - p by omega,
              show (2 * j + 1 - p) / 2 = j - f by omega]
  rw [hsum, h1, h2]
  have hadd : Nat.choose n c + Nat.choose n (c - 1) = Nat.choose (n + 1) c := by
    cases hc : c with
    | zero => omega
    | succ c' =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ, add_comm]
  calc Nat.choose n c * Nat.choose n f + Nat.choose n f * Nat.choose n (c - 1)
      = (Nat.choose n c + Nat.choose n (c - 1)) * Nat.choose n f := by ring
    _ = Nat.choose (n + 1) c * Nat.choose n f := by rw [hadd]

/-- Graph isomorphism between an induced subgraph of `starGraph n` containing hub `0`
and `starGraph (S.card - 1)`. -/
private def starInduceWithHubIso {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : 0 ∈ S) :
    (starGraph n).induce (S : Set (Fin (n + 1))) ≃g starGraph (S.card - 1) := by
  let e : S ≃ Fin S.card := S.orderIsoOfFin rfl |>.symm.toEquiv
  have he0 : e ⟨0, h0⟩ = ⟨0, Finset.card_pos.mpr ⟨0, h0⟩⟩ := by
    apply Fin.ext
    have hle : (⟨0, Finset.card_pos.mpr ⟨0, h0⟩⟩ : Fin S.card).val ≤ (e ⟨0, h0⟩).val :=
      Nat.zero_le _
    have hge : (e ⟨0, h0⟩).val ≤ (⟨0, Finset.card_pos.mpr ⟨0, h0⟩⟩ : Fin S.card).val := by
      have h0_mem : (⟨0, h0⟩ : S) ≤ S.orderIsoOfFin rfl ⟨0, Finset.card_pos.mpr ⟨0, h0⟩⟩ :=
        Fin.zero_le _
      have hm := (S.orderIsoOfFin rfl).symm.monotone h0_mem
      have hm' : ((S.orderIsoOfFin rfl).symm ⟨0, h0⟩).val ≤ 0 := by
        simpa only [OrderIso.symm_apply_apply] using Fin.le_def.mp hm
      exact hm'
    exact le_antisymm hge hle
  have hcast : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)
  let ef : S ≃ Fin (S.card - 1 + 1) := e.trans (finCongr hcast.symm)
  exact
    { toEquiv := ef
      map_rel_iff' := fun {a b} ↦ by
        have ha0 : ef a = 0 ↔ a.val = 0 := by
          rw [show (0 : Fin (S.card - 1 + 1)) = ef ⟨0, h0⟩ from by
            apply Fin.ext; simp [ef, he0]]
          exact ef.injective.eq_iff.trans Subtype.ext_iff
        have hb0 : ef b = 0 ↔ b.val = 0 := by
          rw [show (0 : Fin (S.card - 1 + 1)) = ef ⟨0, h0⟩ from by
            apply Fin.ext; simp [ef, he0]]
          exact ef.injective.eq_iff.trans Subtype.ext_iff
        simp only [starGraph, SimpleGraph.induce_adj, ha0, hb0, ne_eq] }

/-- Graph isomorphism between an induced subgraph of `starGraph n` omitting hub `0`
and the edgeless graph `⊥` on `Fin S.card`. -/
private def starInduceNoHubIso {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : 0 ∉ S) :
    (starGraph n).induce (S : Set (Fin (n + 1))) ≃g (⊥ : SimpleGraph (Fin S.card)) where
  toEquiv := (S.orderIsoOfFin rfl).symm.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    have ha : a.val ≠ 0 := fun h ↦ h0 (h ▸ a.property)
    have hb : b.val ≠ 0 := fun h ↦ h0 (h ▸ b.property)
    simp [starGraph, ha, hb]

/-- Essential degree-0 Betti number vanishes on any nonempty graph. -/
private lemma essentialBetti_zero_of_nonempty (k₀ : Type) [Field k₀] {V : Type} [Fintype V]
    [LinearOrder V] [Nonempty V] (G : SimpleGraph V) :
    essentialBetti k₀ G 0 = 0 := by
  classical
  let b := (basis k₀ G).reindex toLex
  have hb : ∀ i, b i = genElem k₀ G (Equiv.refl _ (ofLex i)) := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply, Equiv.refl_apply]
    cases hi : ofLex i <;> simp [basis_inl, basis_inr, genElem, hi]
  rw [Literature.essentialBetti_eq_rank_formula_of_equiv G toLex.symm b
    (fun i ↦ by simpa using hb i) (Literature.dmStructConst k₀ G)
    (Literature.dmStructConst_spec k₀ G) 0]
  have hemp : IsEmpty (Literature.EssIdxOf G toLex.symm 0) :=
    ⟨fun ⟨⟨S, hS⟩, hsupp⟩ ↦ by
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      change S.biUnion (fun x ↦ genSupport G (toLex.symm x)) = Finset.univ at hsupp
      rw [hSe, Finset.biUnion_empty] at hsupp
      obtain ⟨v⟩ := ‹Nonempty V›
      have hv : v ∈ (∅ : Finset V) := hsupp.symm ▸ Finset.mem_univ v
      exact Finset.notMem_empty v hv⟩
  rw [@Fintype.card_eq_zero _ _ hemp]; simp

/-- Essential Betti numbers of the edgeless graph `m K₁`: `β_r(m K₁) = δ_{m, r}`. -/
lemma essentialBetti_bot (k₀ : Type) [Field k₀] (m r : ℕ) :
    essentialBetti k₀ (⊥ : SimpleGraph (Fin m)) r = if m = r then 1 else 0 := by
  classical
  let b := (basis k₀ (⊥ : SimpleGraph (Fin m))).reindex toLex
  have hb : ∀ i, b i = genElem k₀ (⊥ : SimpleGraph (Fin m)) (toLex.symm i) := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply]
    cases hi : ofLex i <;> simp [basis_inl, basis_inr, genElem, hi]
  rw [Literature.essentialBetti_eq_rank_formula_of_equiv (⊥ : SimpleGraph (Fin m)) toLex.symm b hb
    (Literature.dmStructConst k₀ (⊥ : SimpleGraph (Fin m)))
    (Literature.dmStructConst_spec k₀ (⊥ : SimpleGraph (Fin m))) r]
  have hempE : IsEmpty (OrderedEdge (⊥ : SimpleGraph (Fin m))) := ⟨fun e ↦ e.property.2⟩
  have hzero : ∀ q, Literature.essDiffMatrixOf (⊥ : SimpleGraph (Fin m)) toLex.symm
      (Literature.dmStructConst k₀ (⊥ : SimpleGraph (Fin m))) q = 0 := fun q ↦ by
    ext T S; by_contra hne
    obtain ⟨e, _⟩ := (Literature.dmDiffMatrix_ne_zero_iff
      (⊥ : SimpleGraph (Fin m)) q T.val S.val).mp hne
    exact hempE.elim e
  have hsupp_eq : ∀ S : Finset (Fin m ⊕ₗ OrderedEdge (⊥ : SimpleGraph (Fin m))),
      S.biUnion (fun x ↦ genSupport (⊥ : SimpleGraph (Fin m)) (toLex.symm x)) = Finset.univ ↔
      S = Finset.univ := fun S ↦ by
    constructor
    · intro h; ext x; simp only [Finset.mem_univ, iff_true]
      cases hx : ofLex x with
      | inr e => exact hempE.elim e
      | inl v =>
        have hv : v ∈ S.biUnion (fun y ↦ genSupport (⊥ : SimpleGraph (Fin m)) (toLex.symm y)) :=
          h.symm ▸ Finset.mem_univ v
        obtain ⟨y, hyS, hvy⟩ := Finset.mem_biUnion.mp hv
        cases hy : ofLex y with
        | inr e => exact hempE.elim e
        | inl u =>
          have huv : u = v := by
            have : toLex.symm y = Sum.inl u := hy
            rw [this, genSupport, Finset.mem_singleton] at hvy; exact hvy.symm
          have hxy : x = y := by
            have := (toLex_ofLex x).symm.trans (congrArg toLex hx)
            have := (toLex_ofLex y).symm.trans (congrArg toLex hy)
            subst huv; rw [← toLex_ofLex x, ← toLex_ofLex y, hx, hy]
          exact hxy ▸ hyS
    · rintro rfl; ext v; simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, true_and]
      exact ⟨toLex (Sum.inl v), by simp [genSupport]⟩
  have hcardU :
      (Finset.univ : Finset (Fin m ⊕ₗ OrderedEdge (⊥ : SimpleGraph (Fin m)))).card = m := by
    rw [Finset.card_univ, Fintype.card_congr toLex.symm, Fintype.card_sum,
      @Fintype.card_eq_zero _ _ hempE, Fintype.card_fin, add_zero]
  have hcard : Fintype.card (Literature.EssIdxOf (⊥ : SimpleGraph (Fin m)) toLex.symm r) =
      if m = r then 1 else 0 := by
    rw [Fintype.card_subtype]
    by_cases hmr : m = r
    · subst hmr; rw [ite_eq_left rfl]
      have huniq : Finset.univ.filter
          (fun T : LieCohomology.Compute.CochainIdx
              (Fin m ⊕ₗ OrderedEdge (⊥ : SimpleGraph (Fin m))) m ↦
            T.val.biUnion (fun x ↦ genSupport (⊥ : SimpleGraph (Fin m)) (toLex.symm x)) =
              Finset.univ) = {⟨Finset.univ, hcardU⟩} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hsupp_eq, Subtype.ext_iff]
      rw [huniq, Finset.card_singleton]
    · rw [ite_eq_right hmr]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun T _ hsupp ↦ ?_)
      have hT := (hsupp_eq T.val).mp hsupp
      have hp := T.property
      rw [hT, hcardU] at hp
      exact hmr hp
  rw [hcard, hzero r, Matrix.rank_zero, Nat.sub_zero]
  cases r with
  | zero => simp
  | succ q => dsimp only; rw [hzero q, Matrix.rank_zero, Nat.sub_zero]

/-- Full essential Betti numbers of star graphs `S_n` over any characteristic-zero field `k₀`
(ABGGLP 2025, Lem. 34 & Prop. 39). -/
theorem essentialBetti_starGraph (k₀ : Type) [Field k₀] [CharZero k₀] (n p : ℕ) :
    essentialBetti k₀ (starGraph n) p = starEssFormula n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases p with
    | zero =>
      have h0 : essentialBetti k₀ (starGraph n) 0 = 0 :=
        essentialBetti_zero_of_nonempty k₀ (starGraph n)
      rw [h0]
      by_cases hn : n = 0
      · simp [hn, starEssFormula]
      · simp [hn, starEssFormula, Nat.pos_of_ne_zero hn]
    | succ q =>
      have hp : 1 ≤ q + 1 := Nat.succ_pos q
      have hsplit : bettiNumber k₀ (starGraph n) (q + 1) =
          (∑ j ∈ Finset.range (n + 1), Nat.choose n j * essentialBetti k₀ (starGraph j) (q + 1)) +
          Nat.choose n (q + 1) := by
        rw [bettiNumber_eq_sum_essential k₀ (starGraph n) (q + 1)]
        let leaves : Finset (Fin (n + 1)) := Finset.univ.erase 0
        have hleaves_card : leaves.card = n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
          omega
        have hpart : (∑ S : Finset (Fin (n + 1)),
            essentialBetti k₀ ((starGraph n).induce (S : Set (Fin (n + 1)))) (q + 1)) =
            (∑ T ∈ leaves.powerset,
              essentialBetti k₀ ((starGraph n).induce ((insert 0 T : Finset _) : Set _)) (q + 1)) +
            (∑ T ∈ leaves.powerset,
              essentialBetti k₀ ((starGraph n).induce (T : Set _)) (q + 1)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun S : Finset (Fin (n + 1)) ↦ 0 ∈ S)]
          congr 1
          · refine Finset.sum_bij (fun S _ ↦ S.erase 0) ?_ ?_ ?_ ?_
            · intro S _; exact Finset.mem_powerset.mpr fun x hx ↦
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
            · intro S₁ h₁ S₂ h₂ heq
              have h1 := (Finset.mem_filter.mp h₁).2
              have h2 := (Finset.mem_filter.mp h₂).2
              rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
            · intro T hT
              have h0T : 0 ∉ T := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
              exact ⟨insert 0 T,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
                Finset.erase_insert h0T⟩
            · intro S hS; rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
          · refine Finset.sum_congr (by
              ext T; simp [leaves, Finset.mem_powerset, Finset.subset_iff]) fun _ _ ↦ rfl
        rw [hpart]
        congr 1
        · have h1 : ∀ T ∈ leaves.powerset,
              essentialBetti k₀ ((starGraph n).induce ((insert 0 T : Finset _) : Set _)) (q + 1) =
              essentialBetti k₀ (starGraph T.card) (q + 1) := fun T hT ↦ by
            have h0T : 0 ∉ T := fun h ↦
              (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
            have hc : (insert 0 T).card - 1 = T.card := by
              rw [Finset.card_insert_of_notMem h0T]; omega
            exact (essentialBetti_congr (k := k₀) _ _
              (starInduceWithHubIso (insert 0 T) (Finset.mem_insert_self _ _)) (q + 1)).trans
              (by change essentialBetti k₀ (starGraph ((insert 0 T).card - 1)) (q + 1) = _
                  rw [hc])
          rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to
            (g := Finset.card) (t := Finset.range (n + 1)) fun T hT ↦
              Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_card
                (Finset.mem_powerset.mp hT)).trans hleaves_card.le))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2],
            Finset.sum_const, smul_eq_mul]
          congr 1
          rw [show leaves.powerset.filter (fun T ↦ T.card = j) = leaves.powersetCard j from by
            ext T; simp [Finset.mem_powersetCard], Finset.card_powersetCard, hleaves_card]
        · have h2 : ∀ T ∈ leaves.powerset,
              essentialBetti k₀ ((starGraph n).induce (T : Set _)) (q + 1) =
              if T.card = q + 1 then 1 else 0 := fun T hT ↦ by
            have h0T : 0 ∉ T := fun h ↦
              (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
            exact (essentialBetti_congr (k := k₀) _ _ (starInduceNoHubIso T h0T) (q + 1)).trans
              (essentialBetti_bot k₀ T.card (q + 1))
          rw [Finset.sum_congr rfl h2]
          rw [show (∑ T ∈ leaves.powerset, if T.card = q + 1 then (1 : ℕ) else 0) =
              (leaves.powersetCard (q + 1)).card from by
            rw [Finset.sum_boole, show leaves.powerset.filter (fun T ↦ T.card = q + 1) =
              leaves.powersetCard (q + 1) from by ext T; simp [Finset.mem_powersetCard]]
            simp]
          rw [Finset.card_powersetCard, hleaves_card]
      have hstar := bettiNumber_starGraph k₀ n (q + 1)
      have hform := sum_choose_starEssFormula n (q + 1) hp
      have hceil : (q + 1 + 1) / 2 = (q + 1 + 1) / 2 := rfl
      rw [hstar] at hsplit
      have hlt_eq : ∑ j ∈ Finset.range n, Nat.choose n j * essentialBetti k₀ (starGraph j) (q + 1) =
          ∑ j ∈ Finset.range n, Nat.choose n j * starEssFormula j (q + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
      rw [Finset.sum_range_succ, Nat.choose_self, one_mul] at hsplit hform
      rw [hlt_eq] at hsplit
      omega

end DaniMainkar
