/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.DisjointUnion
public import LieCohomology.DaniMainkar.Literature.GraphSolvable
public import Mathlib.Algebra.Lie.Solvable

/-!
# Complete solvability and product-to-sum isomorphism for GGI graph Lie algebras

Proves Proposition 10 of ABGGLP (2025) and the direct-sum isomorphism needed for Theorem `isothm`:

* `DaniMainkar.ggi_isSolvable`: `GGISolvable R G σ` is solvable (derived length `≤ 3`).
* `DaniMainkar.ggiIdeal_mono`, `DaniMainkar.ggiIdeal_top`, `DaniMainkar.ggiIdeal_zero_iff`,
  `DaniMainkar.ggiIdeal_quot_finrank_one`: ascending ideal chain with 1-dimensional quotients.
* `DaniMainkar.daniMainkarProdEquivSum`:
  `DaniMainkar R G₁ × DaniMainkar R G₂ ≃ₗ⁅R⁆ DaniMainkar R (sumGraph G₁ G₂)`.
-/

@[expose] public section

universe u

namespace DaniMainkar

/-! ### Complete solvability (ABGGLP 2025, Proposition 10) -/

section Solvable

variable {R : Type u} [CommRing R] {V : Type u} [LinearOrder V]
variable (G : SimpleGraph V) {s : ℕ} (σ : Fin s → Finset V)

/-- Every `GGISolvable R G σ` is solvable (derived series vanishes at step 3). -/
theorem ggi_isSolvable : LieAlgebra.IsSolvable (GGISolvable R G σ) := by
  have h1 : ∀ x ∈ LieAlgebra.derivedSeries ℤ (GGISolvable R G σ) 1, x.tor = 0 := by
    intro x hx
    let I1 : LieIdeal ℤ (GGISolvable R G σ) :=
      { carrier := {y | y.tor = 0}
        add_mem' := fun {a b} ha hb ↦ by change a.tor + b.tor = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r {a} ha ↦ by change r • a.tor = 0; rw [ha, smul_zero]
        lie_mem := fun {_ _} _ ↦ rfl }
    have hle : LieAlgebra.derivedSeries ℤ (GGISolvable R G σ) 1 ≤ I1 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
      intro a _ b _; rfl
    exact hle hx
  have h2 : ∀ x ∈ LieAlgebra.derivedSeries ℤ (GGISolvable R G σ) 2,
      x.tor = 0 ∧ x.nil.vert = 0 := by
    intro x hx
    let I2 : LieIdeal ℤ (GGISolvable R G σ) :=
      { carrier := {y : GGISolvable R G σ | y.tor = 0 ∧ y.nil.vert = 0}
        add_mem' := fun {a b} ha hb ↦
          ⟨by change a.tor + b.tor = 0; rw [ha.1, hb.1, add_zero],
           by change a.nil.vert + b.nil.vert = 0; rw [ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun r {a} ha ↦
          ⟨by change r • a.tor = 0; rw [ha.1, smul_zero],
           by change r • a.nil.vert = 0; rw [ha.2, smul_zero]⟩
        lie_mem := fun {a b} hb ↦ by
          refine ⟨rfl, funext fun v ↦ ?_⟩
          have hsum_v : ∀ (f : Fin s → DaniMainkar R G),
              (∑ k : Fin s, f k).vert v = ∑ k : Fin s, (f k).vert v := fun f ↦ by
            induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
            | empty => rfl
            | cons c t _ ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              change (f c).vert v + _ = (f c).vert v + _; rw [ih]
          change (0 : R) + (∑ k : Fin s,
            (b.tor.vert k • diagDeriv (R := R) G (σ k) a.nil -
              a.tor.vert k • diagDeriv (R := R) G (σ k) b.nil)).vert v = 0
          rw [hsum_v]
          have hb1 := hb.1; have hb2 := hb.2
          change (0 : R) + ∑ k : Fin s,
            (b.tor.vert k * ((if v ∈ σ k then (1 : R) else 0) * a.nil.vert v) -
             a.tor.vert k * ((if v ∈ σ k then (1 : R) else 0) * b.nil.vert v)) = 0
          rw [hb1, hb2]; simp }
    have hle : LieAlgebra.derivedSeries ℤ (GGISolvable R G σ) 2 ≤ I2 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lie_le_iff]
      intro a ha b hb
      refine ⟨rfl, funext fun v ↦ ?_⟩
      have hsum_v : ∀ (f : Fin s → DaniMainkar R G),
          (∑ k : Fin s, f k).vert v = ∑ k : Fin s, (f k).vert v := fun f ↦ by
        induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
        | empty => rfl
        | cons c t _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (f c).vert v + _ = (f c).vert v + _; rw [ih]
      change (0 : R) + (∑ k : Fin s,
        (b.tor.vert k • diagDeriv (R := R) G (σ k) a.nil -
          a.tor.vert k • diagDeriv (R := R) G (σ k) b.nil)).vert v = 0
      rw [hsum_v]
      have hta := h1 a ha; have htb := h1 b hb
      change (0 : R) + ∑ k : Fin s,
        (b.tor.vert k * ((if v ∈ σ k then (1 : R) else 0) * a.nil.vert v) -
         a.tor.vert k * ((if v ∈ σ k then (1 : R) else 0) * b.nil.vert v)) = 0
      rw [hta, htb]; simp
    exact hle hx
  have h3 : LieAlgebra.derivedSeries ℤ (GGISolvable R G σ) 3 = ⊥ := by
    rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lie_le_iff]
    intro a ha b hb
    rw [LieSubmodule.mem_bot]
    have ⟨hta, hva⟩ := h2 a ha
    have ⟨htb, hvb⟩ := h2 b hb
    refine GGISolvable.ext ?_ rfl
    apply DaniMainkar.ext
    · funext v
      have hsum_v : ∀ (f : Fin s → DaniMainkar R G),
          (∑ k : Fin s, f k).vert v = ∑ k : Fin s, (f k).vert v := fun f ↦ by
        induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
        | empty => rfl
        | cons c t _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (f c).vert v + _ = (f c).vert v + _; rw [ih]
      change (0 : R) + (∑ k : Fin s,
        (b.tor.vert k • diagDeriv (R := R) G (σ k) a.nil -
          a.tor.vert k • diagDeriv (R := R) G (σ k) b.nil)).vert v = 0
      rw [hsum_v, hta, htb]; simp
    · funext ed
      have hsum_e : ∀ (f : Fin s → DaniMainkar R G),
          (∑ k : Fin s, f k).edge ed = ∑ k : Fin s, (f k).edge ed := fun f ↦ by
        induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
        | empty => rfl
        | cons c t _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (f c).edge ed + _ = (f c).edge ed + _; rw [ih]
      change (a.nil.vert ed.val.1 * b.nil.vert ed.val.2 -
          a.nil.vert ed.val.2 * b.nil.vert ed.val.1) +
        (∑ k : Fin s,
          (b.tor.vert k • diagDeriv (R := R) G (σ k) a.nil -
            a.tor.vert k • diagDeriv (R := R) G (σ k) b.nil)).edge ed = 0
      rw [hsum_e, hta, htb, hva, hvb]; simp
  exact ⟨3, h3⟩

/-- Monotonicity of the ascending ideal chain `ggiIdeal G σ`. -/
lemma ggiIdeal_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ggiIdeal (R := R) G σ m₁ ≤ ggiIdeal (R := R) G σ m₂ :=
  fun _ hx k hk ↦ hx k (hm.trans hk)

/-- The top ideal `ggiIdeal G σ s` equals `⊤`. -/
lemma ggiIdeal_top : ggiIdeal (R := R) G σ s = ⊤ :=
  eq_top_iff.mpr fun _ _ k hk ↦ absurd k.isLt (not_lt.mpr hk)

/-- The bottom ideal `ggiIdeal G σ 0` consists precisely of elements in `DaniMainkar R G`. -/
lemma ggiIdeal_zero_iff (x : GGISolvable R G σ) :
    x ∈ ggiIdeal (R := R) G σ 0 ↔ x.tor = 0 := by
  constructor
  · intro h
    apply DaniMainkar.ext
    · funext k; exact h k (Nat.zero_le _)
    · funext e; exact e.property.2.elim
  · intro h k _; rw [h]; rfl

/-- Each step `ggiIdeal (m + 1) / ggiIdeal m` in the ascending ideal chain is 1-dimensional
over any field `k` (ABGGLP 2025, Prop. 10). -/
lemma ggiIdeal_quot_finrank_one (k : Type u) [Field k] (m : ℕ) (hm : m < s) :
    Module.finrank k ((ggiIdeal (R := k) G σ (m + 1)) ⧸
      (ggiIdeal (R := k) G σ m).toSubmodule.comap
        (ggiIdeal (R := k) G σ (m + 1)).toSubmodule.subtype) = 1 := by
  let e_m : ggiIdeal (R := k) G σ (m + 1) :=
    ⟨⟨0, { vert := fun j ↦ if j.val = m then 1 else 0
           edge := fun e ↦ e.property.2.elim }⟩,
     fun j hj ↦ by dsimp only; exact ite_eq_right (by omega)⟩
  let φ : ggiIdeal (R := k) G σ (m + 1) →ₗ[k] k :=
    { toFun := fun x ↦ x.val.tor.vert ⟨m, hm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker φ =
      (ggiIdeal (R := k) G σ m).toSubmodule.comap
        (ggiIdeal (R := k) G σ (m + 1)).toSubmodule.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap]
    constructor
    · intro h0 j hj
      by_cases heq : j.val = m
      · have : j = ⟨m, hm⟩ := Fin.ext heq; subst this; exact h0
      · exact x.property j (by omega)
    · intro hx; exact hx ⟨m, hm⟩ le_rfl
  have hsurj : Function.Surjective φ := fun r ↦
    ⟨r • e_m, by simp [φ, e_m]⟩
  rw [← hker, (LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, Module.finrank_self]

end Solvable

/-! ### Product-to-disjoint-union Lie algebra isomorphism -/

/-- Helper: `e.val.1 = toLex (Sum.inl u₁)` and `e.val.2 = toLex (Sum.inr w₂)` contradicts
adjacency in `sumGraph G₁ G₂`. -/
lemma not_sumGraph_adj_inl_inr {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (e : OrderedEdge (sumGraph G₁ G₂)) {u : V₁} {w : V₂}
    (h1 : ofLex e.val.1 = Sum.inl u) (h2 : ofLex e.val.2 = Sum.inr w) : False := by
  have ha : e.val.1 = toLex (Sum.inl u) := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
  have hb : e.val.2 = toLex (Sum.inr w) := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
  have hadj := e.property.2
  rw [ha, hb] at hadj; simp [sumGraph] at hadj

lemma not_sumGraph_adj_inr_inl {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (e : OrderedEdge (sumGraph G₁ G₂)) {w : V₂} {u : V₁}
    (h1 : ofLex e.val.1 = Sum.inr w) (h2 : ofLex e.val.2 = Sum.inl u) : False := by
  have ha : e.val.1 = toLex (Sum.inr w) := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
  have hb : e.val.2 = toLex (Sum.inl u) := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
  have hadj := e.property.2
  rw [ha, hb] at hadj; simp [sumGraph] at hadj

/-- Helper: `toFun` of `daniMainkarProdEquivSum`. -/
def prodToSum (R : Type u) {V₁ V₂ : Type u}
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : DaniMainkar R G₁) (x₂ : DaniMainkar R G₂) :
    DaniMainkar R (sumGraph G₁ G₂) where
  vert v := match ofLex v with
    | Sum.inl u => x₁.vert u
    | Sum.inr w => x₂.vert w
  edge e := match h1 : ofLex e.val.1, h2 : ofLex e.val.2 with
    | Sum.inl u₁, Sum.inl u₂ =>
      x₁.edge ⟨(u₁, u₂), by
        have hlt := e.property.1; have hadj := e.property.2
        have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
        have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
        rw [ha, hb] at hlt hadj
        exact ⟨Sum.Lex.inl_lt_inl_iff.mp hlt, hadj⟩⟩
    | Sum.inr w₁, Sum.inr w₂ =>
      x₂.edge ⟨(w₁, w₂), by
        have hlt := e.property.1; have hadj := e.property.2
        have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
        have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
        rw [ha, hb] at hlt hadj
        exact ⟨Sum.Lex.inr_lt_inr_iff.mp hlt, hadj⟩⟩
    | Sum.inl _, Sum.inr _ => (not_sumGraph_adj_inl_inr G₁ G₂ e h1 h2).elim
    | Sum.inr _, Sum.inl _ => (not_sumGraph_adj_inr_inl G₁ G₂ e h1 h2).elim

lemma prodToSum_edge_inl (R : Type u) {V₁ V₂ : Type u}
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : DaniMainkar R G₁) (x₂ : DaniMainkar R G₂)
    (e : OrderedEdge (sumGraph G₁ G₂)) {u₁ u₂ : V₁}
    (h1 : ofLex e.val.1 = Sum.inl u₁) (h2 : ofLex e.val.2 = Sum.inl u₂)
    (hprop : u₁ < u₂ ∧ G₁.Adj u₁ u₂) :
    (prodToSum R G₁ G₂ x₁ x₂).edge e = x₁.edge ⟨(u₁, u₂), hprop⟩ := by
  unfold prodToSum; dsimp only
  split
  · rename_i a₁ a₂ ha hb
    have hu1 : a₁ = u₁ := Sum.inl.inj (ha.symm.trans h1)
    have hu2 : a₂ = u₂ := Sum.inl.inj (hb.symm.trans h2)
    subst hu1; subst hu2; rfl
  · rename_i w₁ w₂ ha _; exact absurd (ha.symm.trans h1) (by simp)
  · rename_i _ _ _ hb; exact absurd (hb.symm.trans h2) (by simp)
  · rename_i _ _ ha _; exact absurd (ha.symm.trans h1) (by simp)

lemma prodToSum_edge_inr (R : Type u) {V₁ V₂ : Type u}
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : DaniMainkar R G₁) (x₂ : DaniMainkar R G₂)
    (e : OrderedEdge (sumGraph G₁ G₂)) {w₁ w₂ : V₂}
    (h1 : ofLex e.val.1 = Sum.inr w₁) (h2 : ofLex e.val.2 = Sum.inr w₂)
    (hprop : w₁ < w₂ ∧ G₂.Adj w₁ w₂) :
    (prodToSum R G₁ G₂ x₁ x₂).edge e = x₂.edge ⟨(w₁, w₂), hprop⟩ := by
  unfold prodToSum; dsimp only
  split
  · rename_i _ _ ha _; exact absurd (ha.symm.trans h1) (by simp)
  · rename_i b₁ b₂ ha hb
    have hw1 : b₁ = w₁ := Sum.inr.inj (ha.symm.trans h1)
    have hw2 : b₂ = w₂ := Sum.inr.inj (hb.symm.trans h2)
    subst hw1; subst hw2; rfl
  · rename_i _ _ ha _; exact absurd (ha.symm.trans h1) (by simp)
  · rename_i _ _ _ hb; exact absurd (hb.symm.trans h2) (by simp)

/-- Canonical Lie algebra isomorphism
`DaniMainkar R G₁ × DaniMainkar R G₂ ≃ₗ⁅R⁆ DaniMainkar R (sumGraph G₁ G₂)`. -/
def daniMainkarProdEquivSum (R : Type u) [CommRing R] {V₁ V₂ : Type u}
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (DaniMainkar R G₁ × DaniMainkar R G₂) ≃ₗ⁅R⁆ DaniMainkar R (sumGraph G₁ G₂) where
  toFun p := prodToSum R G₁ G₂ p.1 p.2
  invFun y :=
    ({ vert := fun u ↦ y.vert (toLex (Sum.inl u))
       edge := fun e ↦ y.edge ⟨(toLex (Sum.inl e.val.1), toLex (Sum.inl e.val.2)),
         Sum.Lex.inl_lt_inl_iff.mpr e.property.1, e.property.2⟩ },
     { vert := fun w ↦ y.vert (toLex (Sum.inr w))
       edge := fun e ↦ y.edge ⟨(toLex (Sum.inr e.val.1), toLex (Sum.inr e.val.2)),
         Sum.Lex.inr_lt_inr_iff.mpr e.property.1, e.property.2⟩ })
  left_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext
    (DaniMainkar.ext rfl (funext fun e ↦ by
      change (prodToSum R G₁ G₂ x₁ x₂).edge
        ⟨(toLex (Sum.inl e.val.1), toLex (Sum.inl e.val.2)),
          Sum.Lex.inl_lt_inl_iff.mpr e.property.1, e.property.2⟩ = x₁.edge e
      exact prodToSum_edge_inl R G₁ G₂ x₁ x₂ _ rfl rfl e.property))
    (DaniMainkar.ext rfl (funext fun e ↦ by
      change (prodToSum R G₁ G₂ x₁ x₂).edge
        ⟨(toLex (Sum.inr e.val.1), toLex (Sum.inr e.val.2)),
          Sum.Lex.inr_lt_inr_iff.mpr e.property.1, e.property.2⟩ = x₂.edge e
      exact prodToSum_edge_inr R G₁ G₂ x₁ x₂ _ rfl rfl e.property))
  right_inv y := by
    apply DaniMainkar.ext
    · funext v; cases h : ofLex v with
      | inl u =>
        have hv : v = toLex (Sum.inl u) := (toLex_ofLex v).symm.trans (congrArg toLex h)
        change (match ofLex v with
          | Sum.inl u => y.vert (toLex (Sum.inl u))
          | Sum.inr w => y.vert (toLex (Sum.inr w))) = y.vert v
        rw [h]; exact congrArg y.vert hv.symm
      | inr w =>
        have hv : v = toLex (Sum.inr w) := (toLex_ofLex v).symm.trans (congrArg toLex h)
        change (match ofLex v with
          | Sum.inl u => y.vert (toLex (Sum.inl u))
          | Sum.inr w => y.vert (toLex (Sum.inr w))) = y.vert v
        rw [h]; exact congrArg y.vert hv.symm
    · funext e
      cases h1 : ofLex e.val.1 with
      | inl u₁ => cases h2 : ofLex e.val.2 with
        | inl u₂ =>
          have ha : e.val.1 = toLex (Sum.inl u₁) :=
            (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb : e.val.2 = toLex (Sum.inl u₂) :=
            (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : u₁ < u₂ ∧ G₁.Adj u₁ u₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inl_lt_inl_iff.mp this.1, this.2⟩
          rw [prodToSum_edge_inl R G₁ G₂ _ _ e h1 h2 hprop]
          exact congrArg y.edge (Subtype.ext (Prod.ext ha.symm hb.symm))
        | inr _ => exact (not_sumGraph_adj_inl_inr G₁ G₂ e h1 h2).elim
      | inr w₁ => cases h2 : ofLex e.val.2 with
        | inl _ => exact (not_sumGraph_adj_inr_inl G₁ G₂ e h1 h2).elim
        | inr w₂ =>
          have ha : e.val.1 = toLex (Sum.inr w₁) :=
            (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb : e.val.2 = toLex (Sum.inr w₂) :=
            (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : w₁ < w₂ ∧ G₂.Adj w₁ w₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inr_lt_inr_iff.mp this.1, this.2⟩
          rw [prodToSum_edge_inr R G₁ G₂ _ _ e h1 h2 hprop]
          exact congrArg y.edge (Subtype.ext (Prod.ext ha.symm hb.symm))
  map_add' := fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ by
    apply DaniMainkar.ext
    · funext v
      change (prodToSum R G₁ G₂ (x₁ + y₁) (x₂ + y₂)).vert v =
        (prodToSum R G₁ G₂ x₁ x₂).vert v + (prodToSum R G₁ G₂ y₁ y₂).vert v
      unfold prodToSum; dsimp only; cases h : ofLex v <;> rfl
    · funext e
      cases h1 : ofLex e.val.1 with
      | inl u₁ => cases h2 : ofLex e.val.2 with
        | inl u₂ =>
          have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : u₁ < u₂ ∧ G₁.Adj u₁ u₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inl_lt_inl_iff.mp this.1, this.2⟩
          rw [show (x₁, x₂) + (y₁, y₂) = (x₁ + y₁, x₂ + y₂) from rfl,
            prodToSum_edge_inl R G₁ G₂ (x₁ + y₁) (x₂ + y₂) e h1 h2 hprop]
          change (x₁.edge _ + y₁.edge _) =
            (prodToSum R G₁ G₂ x₁ x₂).edge e + (prodToSum R G₁ G₂ y₁ y₂).edge e
          rw [prodToSum_edge_inl R G₁ G₂ x₁ x₂ e h1 h2 hprop,
            prodToSum_edge_inl R G₁ G₂ y₁ y₂ e h1 h2 hprop]
        | inr _ => exact (not_sumGraph_adj_inl_inr G₁ G₂ e h1 h2).elim
      | inr w₁ => cases h2 : ofLex e.val.2 with
        | inl _ => exact (not_sumGraph_adj_inr_inl G₁ G₂ e h1 h2).elim
        | inr w₂ =>
          have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : w₁ < w₂ ∧ G₂.Adj w₁ w₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inr_lt_inr_iff.mp this.1, this.2⟩
          rw [show (x₁, x₂) + (y₁, y₂) = (x₁ + y₁, x₂ + y₂) from rfl,
            prodToSum_edge_inr R G₁ G₂ (x₁ + y₁) (x₂ + y₂) e h1 h2 hprop]
          change (x₂.edge _ + y₂.edge _) =
            (prodToSum R G₁ G₂ x₁ x₂).edge e + (prodToSum R G₁ G₂ y₁ y₂).edge e
          rw [prodToSum_edge_inr R G₁ G₂ x₁ x₂ e h1 h2 hprop,
            prodToSum_edge_inr R G₁ G₂ y₁ y₂ e h1 h2 hprop]
  map_smul' := fun r ⟨x₁, x₂⟩ ↦ by
    apply DaniMainkar.ext
    · funext v
      change (prodToSum R G₁ G₂ (r • x₁) (r • x₂)).vert v =
        r • (prodToSum R G₁ G₂ x₁ x₂).vert v
      unfold prodToSum; dsimp only; cases h : ofLex v <;> rfl
    · funext e
      cases h1 : ofLex e.val.1 with
      | inl u₁ => cases h2 : ofLex e.val.2 with
        | inl u₂ =>
          have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : u₁ < u₂ ∧ G₁.Adj u₁ u₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inl_lt_inl_iff.mp this.1, this.2⟩
          rw [show r • (x₁, x₂) = (r • x₁, r • x₂) from rfl,
            prodToSum_edge_inl R G₁ G₂ (r • x₁) (r • x₂) e h1 h2 hprop]
          change r • x₁.edge _ = r • (prodToSum R G₁ G₂ x₁ x₂).edge e
          rw [prodToSum_edge_inl R G₁ G₂ x₁ x₂ e h1 h2 hprop]
        | inr _ => exact (not_sumGraph_adj_inl_inr G₁ G₂ e h1 h2).elim
      | inr w₁ => cases h2 : ofLex e.val.2 with
        | inl _ => exact (not_sumGraph_adj_inr_inl G₁ G₂ e h1 h2).elim
        | inr w₂ =>
          have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : w₁ < w₂ ∧ G₂.Adj w₁ w₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inr_lt_inr_iff.mp this.1, this.2⟩
          rw [show r • (x₁, x₂) = (r • x₁, r • x₂) from rfl,
            prodToSum_edge_inr R G₁ G₂ (r • x₁) (r • x₂) e h1 h2 hprop]
          change r • x₂.edge _ = r • (prodToSum R G₁ G₂ x₁ x₂).edge e
          rw [prodToSum_edge_inr R G₁ G₂ x₁ x₂ e h1 h2 hprop]
  map_lie' := fun {p₁ p₂} ↦ by
    rcases p₁ with ⟨x₁, x₂⟩; rcases p₂ with ⟨y₁, y₂⟩
    apply DaniMainkar.ext
    · funext v; cases h : ofLex v <;> (unfold prodToSum; dsimp only; rw [h]; rfl)
    · funext e
      cases h1 : ofLex e.val.1 with
      | inl u₁ => cases h2 : ofLex e.val.2 with
        | inl u₂ =>
          have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : u₁ < u₂ ∧ G₁.Adj u₁ u₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inl_lt_inl_iff.mp this.1, this.2⟩
          rw [show ⁅(x₁, x₂), (y₁, y₂)⁆ = (⁅x₁, y₁⁆, ⁅x₂, y₂⁆) from rfl,
            prodToSum_edge_inl R G₁ G₂ ⁅x₁, y₁⁆ ⁅x₂, y₂⁆ e h1 h2 hprop,
            bracket_edge, bracket_edge]
          change _ =
            (match ofLex e.val.1 with | Sum.inl u => x₁.vert u | Sum.inr w => x₂.vert w) *
            (match ofLex e.val.2 with | Sum.inl u => y₁.vert u | Sum.inr w => y₂.vert w) -
            (match ofLex e.val.2 with | Sum.inl u => x₁.vert u | Sum.inr w => x₂.vert w) *
            (match ofLex e.val.1 with | Sum.inl u => y₁.vert u | Sum.inr w => y₂.vert w)
          rw [h1, h2]
        | inr _ => exact (not_sumGraph_adj_inl_inr G₁ G₂ e h1 h2).elim
      | inr w₁ => cases h2 : ofLex e.val.2 with
        | inl _ => exact (not_sumGraph_adj_inr_inl G₁ G₂ e h1 h2).elim
        | inr w₂ =>
          have ha := (toLex_ofLex e.val.1).symm.trans (congrArg toLex h1)
          have hb := (toLex_ofLex e.val.2).symm.trans (congrArg toLex h2)
          have hprop : w₁ < w₂ ∧ G₂.Adj w₁ w₂ := by
            have := e.property; rw [ha, hb] at this
            exact ⟨Sum.Lex.inr_lt_inr_iff.mp this.1, this.2⟩
          rw [show ⁅(x₁, x₂), (y₁, y₂)⁆ = (⁅x₁, y₁⁆, ⁅x₂, y₂⁆) from rfl,
            prodToSum_edge_inr R G₁ G₂ ⁅x₁, y₁⁆ ⁅x₂, y₂⁆ e h1 h2 hprop,
            bracket_edge, bracket_edge]
          change _ =
            (match ofLex e.val.1 with | Sum.inl u => x₁.vert u | Sum.inr w => x₂.vert w) *
            (match ofLex e.val.2 with | Sum.inl u => y₁.vert u | Sum.inr w => y₂.vert w) -
            (match ofLex e.val.2 with | Sum.inl u => x₁.vert u | Sum.inr w => x₂.vert w) *
            (match ofLex e.val.1 with | Sum.inl u => y₁.vert u | Sum.inr w => y₂.vert w)
          rw [h1, h2]

end DaniMainkar
