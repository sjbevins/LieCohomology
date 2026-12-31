/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Vicinal preorder, bracket derivations, and block projection

Develops the bracket-derivation algebra `derivAlg k G`, the twin-class block algebra
`BlockAlg k G`, and the block projection `blockProj k G : derivAlg k G →ₐ[k] BlockAlg k G`
whose kernel is the nilpotent radical, used by `LieCohomology.DaniMainkar.Literature.Rigidity`.
-/

@[expose] public section

universe u

namespace DaniMainkar.Literature

/-- Vicinal preorder on vertices of `G`: `a ≼ b` iff every neighbor of `a` distinct from `b` is
also adjacent to `b`. -/
def vicinalLE {V : Type u} (G : SimpleGraph V) (a b : V) : Prop :=
  ∀ c : V, c ≠ a → c ≠ b → G.Adj a c → G.Adj b c

/-- Reflexivity of `vicinalLE`. -/
lemma vicinalLE_refl {V : Type u} (G : SimpleGraph V) (a : V) : vicinalLE G a a :=
  fun _ _ _ h ↦ h

private lemma dm_sum_vert {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleGraph V} {α : Type*} (s : Finset α) (g : α → DaniMainkar k G) :
    (∑ a ∈ s, g a).vert = ∑ a ∈ s, (g a).vert := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_vert, ih, Finset.sum_insert ha]

private lemma dm_sum_edge {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleGraph V} {α : Type*} (s : Finset α) (g : α → DaniMainkar k G) :
    (∑ a ∈ s, g a).edge = ∑ a ∈ s, (g a).edge := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_edge, ih, Finset.sum_insert ha]

/-- Transitivity of `vicinalLE`. -/
lemma vicinalLE_trans {V : Type u} (G : SimpleGraph V) {a b c : V}
    (hab : vicinalLE G a b) (hbc : vicinalLE G b c) : vicinalLE G a c := by
  intro z hza hzc haz
  by_cases hzb : z = b
  · subst hzb
    by_cases hac : a = c
    · subst hac; exact haz
    · have hca : G.Adj c a := hbc a (fun h ↦ G.loopless.irrefl a (h ▸ haz)) hac haz.symm
      exact (hab c hca.ne hzc.symm hca.symm).symm
  · exact hbc z hzb hzc (hab z hza hzb haz)

/-- Twin equivalence relation induced by the vicinal preorder `vicinalLE G`. -/
def twinSetoid {V : Type u} (G : SimpleGraph V) : Setoid V where
  r a b := vicinalLE G a b ∧ vicinalLE G b a
  iseqv :=
    ⟨fun a ↦ ⟨vicinalLE_refl G a, vicinalLE_refl G a⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
     fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨vicinalLE_trans G h1 h3, vicinalLE_trans G h4 h2⟩⟩

/-- Equivalence classes of vertices of `G` under `twinSetoid G`. -/
abbrev TwinClass {V : Type u} (G : SimpleGraph V) := Quotient (twinSetoid G)

instance twinClassPartialOrder {V : Type u} (G : SimpleGraph V) :
    PartialOrder (TwinClass G) where
  le := Quotient.lift₂ (vicinalLE G) fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ vicinalLE_trans G (vicinalLE_trans G ha.2 h) hb.1,
     fun h ↦ vicinalLE_trans G (vicinalLE_trans G ha.1 h) hb.2⟩
  le_refl := Quotient.ind fun a ↦ vicinalLE_refl G a
  le_trans := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ h1 h2 ↦ vicinalLE_trans G h1 h2
  le_antisymm := Quotient.ind₂ fun _ _ h1 h2 ↦ Quotient.sound ⟨h1, h2⟩

/-- Adjacency in `G` is invariant under replacing vertices by twins. -/
lemma adj_of_twin {V : Type u} (G : SimpleGraph V) {a₁ a₂ b₁ b₂ : V}
    (ha : (twinSetoid G).r a₁ a₂) (hb : (twinSetoid G).r b₁ b₂)
    (hadj : G.Adj a₁ b₁) (hne : a₂ ≠ b₂) : G.Adj a₂ b₂ := by
  have hstep : ∀ {x y z : V}, (twinSetoid G).r x y → G.Adj x z → y ≠ z → G.Adj y z :=
    fun hxy hxz hyz ↦ hxy.1 _ hxz.ne.symm hyz.symm hxz
  by_cases h1 : a₂ ≠ b₁
  · exact (hstep hb (hstep ha hadj h1).symm hne.symm).symm
  · push Not at h1; subst h1
    by_cases h2 : a₁ ≠ b₂
    · exact hstep ha (hstep hb hadj.symm h2.symm).symm hne
    · push Not at h2; subst h2; exact hadj.symm

/-- The derived subalgebra `lowerCentralSeries 1` of `DaniMainkar k G` equals `edgeSubmodule`. -/
lemma lcs_one_eq_edge (k : Type u) [Field k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) :
    (LieModule.lowerCentralSeries k (DaniMainkar k G) (DaniMainkar k G) 1).toSubmodule =
      edgeSubmodule k G := by
  let _ := Fintype.ofFinite V
  classical
  ext x; constructor
  · intro hx
    have hle : LieModule.lowerCentralSeries k (DaniMainkar k G) (DaniMainkar k G) 1 ≤
        ({ carrier := { z : DaniMainkar k G | z.vert = 0 }
           add_mem' := fun {a b} ha hb ↦ by change a.vert + b.vert = 0; rw [ha, hb, add_zero]
           zero_mem' := rfl
           smul_mem' := fun r z hz ↦ by change r • z.vert = 0; rw [hz, smul_zero]
           lie_mem := fun {a m} _ ↦ bracket_vert a m } :
          LieSubmodule k (DaniMainkar k G) (DaniMainkar k G)) := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lie_le_iff]
      intro a _ b _; exact bracket_vert a b
    exact hle hx
  · intro hx
    have hsum : x = ∑ e : OrderedEdge G, x.edge e • edgeGen k G e := by
      ext i
      · rw [dm_sum_vert]; simp [edgeGen, show x.vert = 0 from hx]
      · rw [dm_sum_edge]; simp [edgeGen, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
    have hbr : edgeGen k G e = ⁅vertGen k G e.val.1, vertGen k G e.val.2⁆ := by
      rw [bracket_vertGen, dite_eq_left e.property]
    rw [hbr, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

/-- Bracket-derivation predicate on `End_k (V → k)`. -/
def IsBracketDeriv (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) (D : Module.End k (V → k)) : Prop :=
  ∃ D₂ : edgeSubmodule k G →ₗ[k] edgeSubmodule k G,
    ∀ x y : DaniMainkar k G,
      (D₂ ⟨⁅x, y⁆, bracket_mem_edgeSubmodule x y⟩).val =
        ⁅(⟨D x.vert, 0⟩ : DaniMainkar k G), y⁆ + ⁅x, (⟨D y.vert, 0⟩ : DaniMainkar k G)⁆

/-- A bracket derivation only maps `b` to `a` when `vicinalLE G a b`. -/
lemma isBracketDeriv_mp {k : Type u} [Field k] {V : Type u} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} {D : Module.End k (V → k)} (hD : IsBracketDeriv k G D)
    (a b : V) (hnz : D (Pi.single b 1) a ≠ 0) : vicinalLE G a b := by
  let _ := Fintype.ofFinite V
  classical
  by_cases hab : a = b
  · subst hab; exact vicinalLE_refl G a
  obtain ⟨D₂, hD₂⟩ := hD
  intro c hca hcb hac; by_contra hnbc
  have hbr : ⁅vertGen k G b, vertGen k G c⁆ = 0 := by
    rw [bracket_vertGen]; split_ifs with h1 h2
    · exact absurd h1.2 hnbc
    · exact absurd h2.2.symm hnbc
    · rfl
  have h0 := hD₂ (vertGen k G b) (vertGen k G c)
  have hlhs : (D₂ ⟨⁅vertGen k G b, vertGen k G c⁆, bracket_mem_edgeSubmodule _ _⟩).val = 0 := by
    have : (⟨⁅vertGen k G b, vertGen k G c⁆, bracket_mem_edgeSubmodule _ _⟩ :
        edgeSubmodule k G) = 0 := Subtype.ext hbr
    rw [this, map_zero]; rfl
  rw [hlhs] at h0
  let e : OrderedEdge G :=
    if hlt : a < c then ⟨(a, c), hlt, hac⟩
    else ⟨(c, a), lt_of_le_of_ne (not_lt.mp hlt) hca, hac.symm⟩
  have he_val : e.val = if a < c then (a, c) else (c, a) := by
    dsimp only [e]; split_ifs <;> rfl
  have hc_eq := congrArg (fun z : DaniMainkar k G ↦ z.edge e) h0
  simp only [zero_edge, Pi.zero_apply, add_edge, Pi.add_apply, bracket_edge, vertGen_vert,
    Pi.single_apply] at hc_eq
  by_cases hlt : a < c
  · have h1 : e.val.1 = a := by rw [he_val, ite_eq_left hlt]
    have h2 : e.val.2 = c := by rw [he_val, ite_eq_left hlt]
    rw [h1, h2] at hc_eq
    simp only [hca.symm, hcb, hab, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_mul,
      add_zero] at hc_eq
    exact hnz hc_eq.symm
  · have h1 : e.val.1 = c := by rw [he_val, ite_eq_right hlt]
    have h2 : e.val.2 = a := by rw [he_val, ite_eq_right hlt]
    rw [h1, h2] at hc_eq
    simp only [hca.symm, hcb, hab, ↓reduceIte, mul_one, mul_zero, zero_sub, zero_mul,
      neg_zero, add_zero] at hc_eq
    exact hnz (neg_eq_zero.mp hc_eq.symm)

private lemma isBracketDeriv_mpr {k : Type u} [Field k] {V : Type u} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} {D : Module.End k (V → k)}
    (hvic : ∀ a b : V, D (Pi.single b 1) a ≠ 0 → vicinalLE G a b) :
    IsBracketDeriv k G D := by
  let _ := Fintype.ofFinite V
  classical
  let rhs (x y : V → k) : DaniMainkar k G :=
    ⁅(⟨D x, 0⟩ : DaniMainkar k G), (⟨y, 0⟩ : DaniMainkar k G)⁆ +
    ⁅(⟨x, 0⟩ : DaniMainkar k G), (⟨D y, 0⟩ : DaniMainkar k G)⁆
  let D₂Fun (z : edgeSubmodule k G) : DaniMainkar k G :=
    ∑ e : OrderedEdge G, z.val.edge e • rhs (Pi.single e.val.1 1) (Pi.single e.val.2 1)
  have hD₂_vert : ∀ z, (D₂Fun z).vert = 0 := fun z ↦ by
    ext v; rw [dm_sum_vert]; simp [rhs]
  let D₂ : edgeSubmodule k G →ₗ[k] edgeSubmodule k G :=
    { toFun := fun z ↦ ⟨D₂Fun z, hD₂_vert z⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [D₂Fun, Submodule.coe_add, add_edge, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [D₂Fun, SetLike.val_smul, smul_edge, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  have hbasis : ∀ b c : V,
      (D₂ ⟨⁅vertGen k G b, vertGen k G c⁆, bracket_mem_edgeSubmodule _ _⟩).val =
        rhs (Pi.single b 1) (Pi.single c 1) := fun b c ↦ by
    change D₂Fun ⟨⁅vertGen k G b, vertGen k G c⁆, bracket_mem_edgeSubmodule _ _⟩ = _
    by_cases h1 : b < c ∧ G.Adj b c
    · have hbr : ⁅vertGen k G b, vertGen k G c⁆ = edgeGen k G ⟨(b, c), h1⟩ := by
        rw [bracket_vertGen, dite_eq_left h1]
      simp only [D₂Fun, hbr, edgeGen_edge, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · by_cases h2 : c < b ∧ G.Adj c b
      · have hbr : ⁅vertGen k G b, vertGen k G c⁆ = -edgeGen k G ⟨(c, b), h2⟩ := by
          rw [bracket_vertGen, dite_eq_right h1, dite_eq_left h2]
        have hval : D₂Fun ⟨⁅vertGen k G b, vertGen k G c⁆, bracket_mem_edgeSubmodule _ _⟩ =
            -rhs (Pi.single c 1) (Pi.single b 1) := by
          simp only [D₂Fun, hbr, neg_edge, edgeGen_edge, Pi.neg_apply, Pi.single_apply,
            ite_smul, neg_smul, one_smul, zero_smul]
          rw [Finset.sum_eq_single ⟨(c, b), h2⟩ (fun x _ hx ↦ by simp [hx])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        rw [hval]
        ext i; · simp [rhs]
        · simp only [rhs, neg_edge, Pi.neg_apply, add_edge, Pi.add_apply, bracket_edge]; ring
      · have hbr : ⁅vertGen k G b, vertGen k G c⁆ = 0 := by
          rw [bracket_vertGen, dite_eq_right h1, dite_eq_right h2]
        have hnbc : ¬G.Adj b c := fun hadj ↦ by
          rcases lt_trichotomy b c with hlt | rfl | hgt
          · exact h1 ⟨hlt, hadj⟩
          · exact G.loopless.irrefl b hadj
          · exact h2 ⟨hgt, hadj.symm⟩
        rw [show D₂Fun ⟨⁅vertGen k G b, vertGen k G c⁆, bracket_mem_edgeSubmodule _ _⟩ = 0 by
          simp [D₂Fun, hbr]]
        symm; ext e; · simp [rhs]
        · simp only [rhs, add_edge, Pi.add_apply, bracket_edge, Pi.single_apply,
            zero_edge, Pi.zero_apply]
          by_cases hbc : b = c
          · subst hbc; ring
          · have hvan : ∀ (u w : V), u ≠ w → ¬G.Adj u w → ∀ (p q : V), p ≠ q → G.Adj p q →
                D (Pi.single u 1) p * (if q = w then (1 : k) else 0) = 0 :=
              fun u w huw_ne huw p q hpq hadj ↦ by
                by_cases hqw : q = w
                · subst hqw
                  by_cases hpu : p = u
                  · exact absurd (hpu ▸ hadj) huw
                  · by_cases hdu : D (Pi.single u 1) p = 0
                    · rw [hdu, zero_mul]
                    · exact absurd (hvic p u hdu q hpq.symm huw_ne.symm hadj) huw
                · simp [hqw]
            have t1 := hvan b c hbc hnbc e.val.1 e.val.2 (ne_of_lt e.property.1) e.property.2
            have t2 := hvan b c hbc hnbc e.val.2 e.val.1 (ne_of_gt e.property.1) e.property.2.symm
            have t3 := hvan c b (Ne.symm hbc) (fun h ↦ hnbc h.symm) e.val.2 e.val.1
              (ne_of_gt e.property.1) e.property.2.symm
            have t4 := hvan c b (Ne.symm hbc) (fun h ↦ hnbc h.symm) e.val.1 e.val.2
              (ne_of_lt e.property.1) e.property.2
            rw [mul_comm (if e.val.1 = b then (1 : k) else 0),
              mul_comm (if e.val.2 = b then (1 : k) else 0), t1, t2, t3, t4]
            ring
  refine ⟨D₂, fun x y ↦ ?_⟩
  have hbr_xy : ⁅x, y⁆ = ∑ b : V, ∑ c : V,
      (x.vert b * y.vert c) • ⁅vertGen k G b, vertGen k G c⁆ := by
    ext i
    · rw [dm_sum_vert]; simp [dm_sum_vert]
    · simp_rw [dm_sum_edge, Finset.sum_apply]
      simp only [smul_edge, Pi.smul_apply, smul_eq_mul, bracket_edge, vertGen_vert,
        Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      have hs1 : (∑ x_1 : V, ∑ x_2 : V, if i.val.2 = x_2 then
          (if i.val.1 = x_1 then x.vert x_1 * y.vert x_2 else 0) else 0) =
          x.vert i.val.1 * y.vert i.val.2 := by simp
      have hs2 : (∑ x_1 : V, ∑ x_2 : V, if i.val.1 = x_2 then
          (if i.val.2 = x_1 then x.vert x_1 * y.vert x_2 else 0) else 0) =
          x.vert i.val.2 * y.vert i.val.1 := by simp
      rw [hs1, hs2]
  have hsub_eq : (⟨⁅x, y⁆, bracket_mem_edgeSubmodule x y⟩ : edgeSubmodule k G) =
      ∑ b : V, ∑ c : V, (x.vert b * y.vert c) •
        ⟨⁅vertGen k G b, vertGen k G c⁆, bracket_mem_edgeSubmodule _ _⟩ :=
    Subtype.ext (by simpa [Submodule.coe_sum] using hbr_xy)
  rw [hsub_eq, map_sum]
  simp_rw [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul, hbasis]
  have hx : x.vert = ∑ b : V, x.vert b • Pi.single b (1 : k) := by ext v; simp [Pi.single_apply]
  have hy : y.vert = ∑ c : V, y.vert c • Pi.single c (1 : k) := by ext v; simp [Pi.single_apply]
  ext i
  · rw [dm_sum_vert, Finset.sum_apply, add_vert, bracket_vert, bracket_vert, add_zero,
      Pi.zero_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by
      rw [dm_sum_vert, Finset.sum_apply]
      exact Finset.sum_eq_zero fun c' _ ↦ by simp [rhs]
  · simp_rw [dm_sum_edge, Finset.sum_apply]
    dsimp only [rhs]
    simp only [add_edge, Pi.add_apply, bracket_edge, smul_edge, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [hx, hy]
    simp_rw [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    congr 1 <;> congr 1 <;>
      (rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Characterization of bracket derivations in terms of `vicinalLE`. -/
lemma isBracketDeriv_iff (k : Type u) [Field k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) (D : Module.End k (V → k)) :
    IsBracketDeriv k G D ↔ ∀ a b : V, D (Pi.single b 1) a ≠ 0 → vicinalLE G a b :=
  ⟨isBracketDeriv_mp, isBracketDeriv_mpr⟩

/-- The bracket-derivation subalgebra of `Module.End k (V → k)`. -/
def derivAlg (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : Subalgebra k (Module.End k (V → k)) where
  carrier := { D | IsBracketDeriv k G D }
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change IsBracketDeriv k G D₁ at h₁; change IsBracketDeriv k G D₂ at h₂
    change IsBracketDeriv k G (D₁ * D₂); rw [isBracketDeriv_iff] at h₁ h₂ ⊢
    intro a b hnz
    have hex : ∃ c : V, D₁ (Pi.single c 1) a ≠ 0 ∧ D₂ (Pi.single b 1) c ≠ 0 := by
      by_contra h; push Not at h; apply hnz
      have hdec : D₂ (Pi.single b 1) = ∑ c : V, D₂ (Pi.single b 1) c • Pi.single c (1 : k) := by
        ext v; simp [Pi.single_apply]
      change D₁ (D₂ (Pi.single b 1)) a = 0
      rw [hdec, map_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases h1 : D₁ (Pi.single c 1) a = 0
        · rw [h1, mul_zero]
        · rw [h c h1, zero_mul]
    obtain ⟨c, hc1, hc2⟩ := hex
    exact vicinalLE_trans G (h₁ a c hc1) (h₂ c b hc2)
  one_mem' := (isBracketDeriv_iff k G 1).mpr fun a b hnz ↦ by
    have : a = b := by by_contra h; exact hnz (by simp [h])
    subst this; exact vicinalLE_refl G a
  add_mem' {D₁ D₂} h₁ h₂ := by
    change IsBracketDeriv k G D₁ at h₁; change IsBracketDeriv k G D₂ at h₂
    change IsBracketDeriv k G (D₁ + D₂); rw [isBracketDeriv_iff] at h₁ h₂ ⊢
    intro a b hnz
    by_cases h : D₁ (Pi.single b 1) a ≠ 0
    · exact h₁ a b h
    · push Not at h; exact h₂ a b fun h0 ↦ hnz (by simp [h, h0])
  zero_mem' := (isBracketDeriv_iff k G 0).mpr fun _ _ h ↦ absurd rfl h
  algebraMap_mem' r := (isBracketDeriv_iff k G (algebraMap k _ r)).mpr fun a b hnz ↦ by
    have : a = b := by
      by_contra h; apply hnz
      change r * (Pi.single b (1 : k) : V → k) a = 0; simp [h]
    subst this; exact vicinalLE_refl G a

/-- Any endomorphism commuting with all of `Module.End k (α → k)` is a scalar multiple of `1`. -/
private lemma end_scalar_of_comm {k : Type*} [Field k] {α : Type*} [Finite α]
    [Nonempty α] (M : Module.End k (α → k)) (hcomm : ∀ E : Module.End k (α → k), M * E = E * M) :
    ∃ r : k, M = r • 1 := by
  let _ := Fintype.ofFinite α
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  refine ⟨M (Pi.single a₀ 1) a₀, LinearMap.ext fun v ↦ funext fun a ↦ ?_⟩
  have hmat : ∀ b b' : α, M (Pi.single b 1) b' =
      if b' = b then M (Pi.single a₀ 1) a₀ else 0 := fun b b' ↦ by
    by_cases hbb : b' = b
    · rcases hbb with rfl
      let E : Module.End k (α → k) :=
        { toFun := fun w ↦ w a₀ • Pi.single b' 1
          map_add' := fun _ _ ↦ by ext; simp [add_mul]
          map_smul' := fun _ _ ↦ by ext; simp [mul_assoc] }
      have hv := congrArg (fun f ↦ f (Pi.single a₀ 1) b') (hcomm E)
      dsimp only [Module.End.mul_eq_comp, LinearMap.comp_apply, E] at hv
      simpa [Pi.single_apply] using hv
    · let E : Module.End k (α → k) :=
        { toFun := fun w ↦ w b • Pi.single b 1
          map_add' := fun _ _ ↦ by ext; simp [add_mul]
          map_smul' := fun _ _ ↦ by ext; simp [mul_assoc] }
      have hv := congrArg (fun f ↦ f (Pi.single b 1) b') (hcomm E)
      dsimp only [Module.End.mul_eq_comp, LinearMap.comp_apply, E] at hv
      rw [ite_eq_right hbb]; simpa [Pi.single_apply, hbb] using hv
  have hdec : v = ∑ b : α, v b • Pi.single b (1 : k) := by ext x; simp [Pi.single_apply]
  change M v a = M (Pi.single a₀ 1) a₀ * v a
  conv_lhs => rw [hdec]
  rw [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single a
    (fun b _ hb ↦ by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hmat b a, ite_eq_right hb.symm, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hmat a a, ite_eq_left rfl, mul_comm]

/-- Any central idempotent of `∀ i, End (α i → k)` supported on a single block `i₀` and nonzero
equals `Pi.single i₀ 1`. -/
private lemma central_idem_on_single {k : Type*} [Field k] {ι : Type*} [Finite ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, Finite (α i)]
    [∀ i, Nonempty (α i)] (i₀ : ι) (g : ∀ i, Module.End k (α i → k))
    (hcent : ∀ x, g * x = x * g) (hidem : g * g = g) (hne : g ≠ 0)
    (hsupp : (Pi.single i₀ 1 : ∀ i, Module.End k (α i → k)) * g = g) :
    g = Pi.single i₀ 1 := by
  let _ := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (α i) := fun _ ↦ Fintype.ofFinite _
  classical
  have hg_out : ∀ i, i ≠ i₀ → g i = 0 := fun i hi ↦ by
    have := congrArg (fun M ↦ M i) hsupp; simpa [hi] using this.symm
  have hgi_ne : g i₀ ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by
    by_cases h : i = i₀
    · subst h; exact h0
    · rw [hg_out i h]; rfl)
  obtain ⟨r, hr⟩ := end_scalar_of_comm (g i₀) fun E ↦ by
    have := congrArg (fun M ↦ M i₀) (hcent (Pi.single i₀ E))
    simpa [Pi.mul_apply] using this
  have hrne : r ≠ 0 := fun h0 ↦ hgi_ne (by rw [hr, h0, zero_smul])
  have hsq := congrArg (fun M ↦ M i₀) hidem
  rw [Pi.mul_apply, hr, smul_mul_smul_comm, mul_one] at hsq
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (α i₀))
  have hval := congrArg (fun f ↦ f (Pi.single a₀ 1) a₀) hsq
  simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at hval
  have hr1 : r = 1 := by
    have hfac : r * (r - 1) = 0 := by linear_combination hval
    have hsub := (mul_eq_zero.mp hfac).resolve_left hrne
    linear_combination hsub
  funext i; by_cases h : i = i₀
  · subst h; rw [hr, hr1, one_smul, Pi.single_eq_same]
  · rw [hg_out i h, Pi.single_eq_of_ne h]

/-- Every algebra equivalence between finite products of matrix algebras induces a bijection on
their minimal central idempotents. -/
lemma algEquiv_single_idem {k : Type*} [Field k] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {α₁ : ι₁ → Type*} {α₂ : ι₂ → Type*}
    [∀ i, Finite (α₁ i)] [∀ i, Nonempty (α₁ i)]
    [∀ j, Finite (α₂ j)] [∀ j, Nonempty (α₂ j)]
    (Θ : (∀ i, Module.End k (α₁ i → k)) ≃ₐ[k] (∀ j, Module.End k (α₂ j → k)))
    (i₀ : ι₁) :
    ∃ j₀ : ι₂, Θ (Pi.single i₀ 1) = Pi.single j₀ 1 := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let _ : ∀ i, Fintype (α₁ i) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ j, Fintype (α₂ j) := fun _ ↦ Fintype.ofFinite _
  classical
  let e := Θ (Pi.single i₀ 1)
  have hcent : ∀ x, e * x = x * e := fun x ↦ by
    have := congrArg Θ (show (Pi.single i₀ 1 : ∀ i, Module.End k (α₁ i → k)) * Θ.symm x =
        Θ.symm x * Pi.single i₀ 1 from funext fun i ↦ by
      by_cases h : i = i₀
      · subst h; simp [Pi.single_eq_same]
      · simp [h])
    simpa [e, map_mul] using this
  have hidem : e * e = e := by
    dsimp only [e]; rw [← map_mul]; congr 1
    exact funext fun i ↦ by
      by_cases h : i = i₀
      · subst h; simp [Pi.single_eq_same]
      · simp [h]
  have hne : e ≠ 0 := fun h0 ↦ by
    have h := Θ.injective (h0.trans (map_zero Θ).symm)
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (α₁ i₀))
    have hv := congrArg (fun M ↦ M i₀ (Pi.single a₀ 1) a₀) h
    simp only [Pi.single_eq_same, one_apply_eq_self, Pi.zero_apply, LinearMap.zero_apply] at hv
    exact one_ne_zero hv
  have hsc : ∀ j : ι₂, ∃ c : k, e j = c • 1 := fun j ↦
    end_scalar_of_comm (e j) fun E ↦ by
      have := congrArg (fun M ↦ M j) (hcent (Pi.single j E))
      simpa [Pi.mul_apply] using this
  choose c hc using hsc
  have h01 : ∀ j : ι₂, c j = 0 ∨ c j = 1 := fun j ↦ by
    have hsq := congrArg (fun M ↦ M j) hidem
    rw [Pi.mul_apply, hc j, smul_mul_smul_comm, mul_one] at hsq
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (α₂ j))
    have hval := congrArg (fun f ↦ f (Pi.single a₀ 1) a₀) hsq
    simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one] at hval
    have hfac : c j * (c j - 1) = 0 := by linear_combination hval
    exact (mul_eq_zero.mp hfac).imp id fun h ↦ by linear_combination h
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι₂, c j = 1 := by
    by_contra h; push Not at h; apply hne
    ext j v a; rw [hc j, (h01 j).resolve_right (h j)]; simp
  have hsupp : (Pi.single i₀ 1 : ∀ i, Module.End k (α₁ i → k)) * Θ.symm (Pi.single j₀ 1) =
      Θ.symm (Pi.single j₀ 1) := by
    apply Θ.injective; rw [map_mul, Θ.apply_symm_apply]
    ext j v a; by_cases h : j = j₀
    · subst h; simp [e, hc j, hj₀]
    · simp [h]
  have hcent' : ∀ x, Θ.symm (Pi.single j₀ 1) * x = x * Θ.symm (Pi.single j₀ 1) := fun x ↦ by
    have := congrArg Θ.symm (show (Pi.single j₀ 1 : ∀ j, Module.End k (α₂ j → k)) * Θ x =
        Θ x * Pi.single j₀ 1 from funext fun j ↦ by
      by_cases h : j = j₀
      · subst h; simp [Pi.single_eq_same]
      · simp [h])
    simpa [map_mul] using this
  have hidem' : Θ.symm (Pi.single j₀ 1) * Θ.symm (Pi.single j₀ 1) = Θ.symm (Pi.single j₀ 1) := by
    rw [← map_mul]; congr 1; exact funext fun j ↦ by
      by_cases h : j = j₀
      · subst h; simp [Pi.single_eq_same]
      · simp [h]
  have hne' : Θ.symm (Pi.single j₀ 1) ≠ 0 := fun h0 ↦ by
    have h := Θ.symm.injective (h0.trans (map_zero Θ.symm).symm)
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (α₂ j₀))
    have := congrArg (fun M ↦ M j₀ (Pi.single a₀ 1) a₀) h
    simp at this
  have hEq := central_idem_on_single i₀ _ hcent' hidem' hne' hsupp
  exact ⟨j₀, by have := congrArg Θ hEq; simpa [e] using this.symm⟩

/-- Fiber (twin class block) of vertices belonging to `C`. -/
abbrev TwinBlk {V : Type u} (G : SimpleGraph V) (C : TwinClass G) :=
  { v : V // Quotient.mk (twinSetoid G) v = C }

/-- Product of endomorphism algebras over all twin classes of `G`. -/
abbrev BlockAlg (k : Type u) [Field k] {V : Type u} (G : SimpleGraph V) :=
  ∀ C : TwinClass G, Module.End k (TwinBlk G C → k)

/-- Coordinate projection of `V → k` onto the twin class `C`. -/
noncomputable def mkTwinProj (k : Type u) [Field k] {V : Type u}
    (G : SimpleGraph V) (C : TwinClass G) : Module.End k (V → k) := by
  classical
  exact { toFun := fun x a ↦ if Quotient.mk (twinSetoid G) a = C then x a else 0
          map_add' := fun _ _ ↦ funext fun a ↦ by
            by_cases h : Quotient.mk (twinSetoid G) a = C <;> simp [h]
          map_smul' := fun _ _ ↦ funext fun a ↦ by
            by_cases h : Quotient.mk (twinSetoid G) a = C <;> simp [h] }

/-- `mkTwinProj k G C` is a bracket derivation. -/
lemma mkTwinProj_mem (k : Type u) [Field k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) (C : TwinClass G) : IsBracketDeriv k G (mkTwinProj k G C) := by
  classical
  refine (isBracketDeriv_iff k G _).mpr fun a b hnz ↦ ?_
  have hab : a = b := by
    by_contra h; exact hnz (by dsimp [mkTwinProj]; split_ifs <;> simp [h])
  subst hab; exact vicinalLE_refl G a

/-- Algebra homomorphism projecting `derivAlg k G` onto diagonal twin-class blocks. -/
noncomputable def blockProj (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) : derivAlg k G →ₐ[k] BlockAlg k G := by
  classical
  refine
    { toFun := fun D C ↦
        { toFun := fun v a ↦
            D.val (fun x ↦ if hx : Quotient.mk (twinSetoid G) x = C then v ⟨x, hx⟩ else 0) a.val
          map_add' := fun u v ↦ by
            ext a
            have : (fun x ↦ if hx : Quotient.mk (twinSetoid G) x = C then (u + v) ⟨x, hx⟩
                else 0) =
              (fun x ↦ if hx : Quotient.mk (twinSetoid G) x = C then u ⟨x, hx⟩ else 0) +
              (fun x ↦ if hx : Quotient.mk (twinSetoid G) x = C then v ⟨x, hx⟩ else 0) :=
              funext fun x ↦ by by_cases h : Quotient.mk (twinSetoid G) x = C <;> simp [h]
            rw [this, map_add]; rfl
          map_smul' := fun r v ↦ by
            ext a
            have : (fun x ↦ if hx : Quotient.mk (twinSetoid G) x = C then (r • v) ⟨x, hx⟩
                else 0) =
              r • (fun x ↦ if hx : Quotient.mk (twinSetoid G) x = C then v ⟨x, hx⟩ else 0) :=
              funext fun x ↦ by by_cases h : Quotient.mk (twinSetoid G) x = C <;> simp [h]
            rw [this, map_smul]; rfl }
      map_one' := funext fun C ↦ LinearMap.ext fun v ↦ funext fun a ↦ by
        change (if ha : Quotient.mk (twinSetoid G) a.val = C then v ⟨a.val, ha⟩ else 0) = v a
        simp [a.property]
      map_mul' := fun D₁ D₂ ↦ funext fun C ↦ LinearMap.ext fun v ↦ funext fun a ↦ by
        let w := D₂.val (fun x ↦ if hx : Quotient.mk (twinSetoid G) x = C then v ⟨x, hx⟩ else 0)
        have hdec : ∀ u : V → k, D₁.val u a.val =
            ∑ b : V, u b * D₁.val (Pi.single b 1) a.val := fun u ↦ by
          have hu : u = ∑ b : V, u b • Pi.single b (1 : k) := by ext x; simp [Pi.single_apply]
          conv_lhs => rw [hu]
          rw [map_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
        change D₁.val w a.val =
          D₁.val (fun y ↦ if hy : Quotient.mk (twinSetoid G) y = C then w y else 0) a.val
        rw [hdec w, hdec]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : Quotient.mk (twinSetoid G) b = C
        · simp [hb]
        · simp only [hb, ↓reduceDIte, zero_mul]
          by_cases h1 : D₁.val (Pi.single b 1) a.val = 0
          · rw [h1, mul_zero]
          · have hle1 : C ≤ Quotient.mk (twinSetoid G) b := by
              rw [← a.property]; exact isBracketDeriv_mp D₁.property a.val b h1
            have hwb : w b = 0 := by
              have hdec2 : w b = ∑ c : V,
                  (if hc : Quotient.mk (twinSetoid G) c = C then v ⟨c, hc⟩ else 0) *
                  D₂.val (Pi.single c 1) b := by
                have h := congrArg (fun g ↦ g b) (show D₂.val (∑ c : V,
                    (if hc : Quotient.mk (twinSetoid G) c = C then v ⟨c, hc⟩ else 0) •
                    Pi.single c (1 : k)) = w from by
                  congr 1; funext x; rw [Finset.sum_apply, Finset.sum_eq_single x]
                  · split_ifs <;> simp
                  · intro c _ hne; simp [hne.symm]
                  · intro hx; exact absurd (Finset.mem_univ x) hx)
                rw [← h, map_sum, Finset.sum_apply]
                exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
              rw [hdec2]; refine Finset.sum_eq_zero fun c _ ↦ ?_
              by_cases hc : Quotient.mk (twinSetoid G) c = C
              · by_cases h2 : D₂.val (Pi.single c 1) b = 0
                · rw [h2, mul_zero]
                · have hle2 : Quotient.mk (twinSetoid G) b ≤ C := by
                    rw [← hc]; exact isBracketDeriv_mp D₂.property b c h2
                  exact absurd (le_antisymm hle2 hle1) hb
              · simp [hc]
            rw [hwb, zero_mul]
      map_zero' := by ext C v a; rfl
      map_add' := fun _ _ ↦ by ext C v a; rfl
      commutes' := fun r ↦ by ext C v a; simp [a.property] }

/-- `blockProj k G` is surjective onto `BlockAlg k G`. -/
lemma blockProj_surj (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : Function.Surjective (blockProj k G) := by
  classical
  intro M
  let D : Module.End k (V → k) :=
    { toFun := fun x a ↦ M (Quotient.mk (twinSetoid G) a) (fun b ↦ x b.val) ⟨a, rfl⟩
      map_add' := fun x y ↦ by
        ext a; change M _ ((fun b ↦ x b.val) + (fun b ↦ y b.val)) _ = _; rw [map_add]; rfl
      map_smul' := fun r x ↦ by
        ext a; change M _ (r • (fun b ↦ x b.val)) _ = _; rw [map_smul]; rfl }
  have hD : IsBracketDeriv k G D := (isBracketDeriv_iff k G D).mpr fun a b hnz ↦ by
    by_cases hcls : Quotient.mk (twinSetoid G) b = Quotient.mk (twinSetoid G) a
    · exact (Quotient.exact hcls).2
    · exfalso; apply hnz
      have h0 : (fun c : TwinBlk G (Quotient.mk (twinSetoid G) a) ↦
          (Pi.single b (1 : k) : V → k) c.val) = 0 := by
        ext ⟨c, hc⟩; simp [show c ≠ b from fun h ↦ hcls (h ▸ hc)]
      change M _ _ _ = 0; rw [h0, map_zero]; rfl
  refine ⟨⟨D, hD⟩, funext fun C ↦ LinearMap.ext fun v ↦ funext fun ⟨a, ha⟩ ↦ ?_⟩
  subst ha
  have harg : (fun b : TwinBlk G (Quotient.mk (twinSetoid G) a) ↦
      if hb : Quotient.mk (twinSetoid G) b.val = Quotient.mk (twinSetoid G) a
      then v ⟨b.val, hb⟩ else 0) = v := funext fun ⟨_, hb⟩ ↦ by simp [hb]
  change M _ _ _ = M _ v _
  rw [harg]

/-- The kernel of `blockProj k G` is the nilpotent radical. -/
lemma blockProj_ker_iff_nil (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) (D : derivAlg k G) :
    blockProj k G D = 0 ↔ ∀ Y : derivAlg k G, ∃ m : ℕ, 1 ≤ m ∧ (D * Y) ^ m = 0 := by
  classical
  constructor
  · intro h0 Y
    have hstrict : ∀ a b : V, (D * Y).val (Pi.single b 1) a ≠ 0 →
        Quotient.mk (twinSetoid G) a < Quotient.mk (twinSetoid G) b := fun a b hnz ↦ by
      refine lt_of_le_of_ne (isBracketDeriv_mp (D * Y).property a b hnz) fun heq ↦ hnz ?_
      have hblk0 : blockProj k G (D * Y) = 0 := by rw [map_mul, h0, zero_mul]
      have hval := congrArg (fun M ↦ M (Quotient.mk (twinSetoid G) b)
        (Pi.single (⟨b, rfl⟩ : TwinBlk G (Quotient.mk (twinSetoid G) b)) (1 : k)) ⟨a, heq⟩) hblk0
      have harg : (fun x : V ↦ if hx : Quotient.mk (twinSetoid G) x =
          Quotient.mk (twinSetoid G) b then
          (Pi.single (⟨b, rfl⟩ : TwinBlk G (Quotient.mk (twinSetoid G) b)) (1 : k) :
            TwinBlk G (Quotient.mk (twinSetoid G) b) → k) ⟨x, hx⟩
          else 0) = (Pi.single b (1 : k) : V → k) := by
        ext x; by_cases hxb : x = b
        · subst hxb; simp
        · split_ifs <;> simp [hxb, Subtype.ext_iff]
      simpa [blockProj, harg] using hval
    have hpow : ∀ m : ℕ, ∀ a b : V, ((D * Y) ^ m).val (Pi.single b 1) a ≠ 0 →
        m ≤ (Finset.univ.filter (fun C : TwinClass G ↦ C ≤ Quotient.mk (twinSetoid G) b)).card -
          (Finset.univ.filter (fun C : TwinClass G ↦ C ≤ Quotient.mk (twinSetoid G) a)).card := by
      intro m; induction m with
      | zero => intro _ _ _; omega
      | succ m ih =>
        intro a b hnz
        obtain ⟨c, hc1, hc2⟩ : ∃ c : V, ((D * Y) ^ m).val (Pi.single c 1) a ≠ 0 ∧
            (D * Y).val (Pi.single b 1) c ≠ 0 := by
          by_contra h; push Not at h; apply hnz
          have hdec : (D * Y).val (Pi.single b 1) =
              ∑ c : V, (D * Y).val (Pi.single b 1) c • Pi.single c (1 : k) := by
            ext x; simp [Pi.single_apply]
          change ((D * Y) ^ m).val ((D * Y).val (Pi.single b 1)) a = 0
          rw [hdec, map_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun c _ ↦ by
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
            by_cases h1 : ((D * Y) ^ m).val (Pi.single c 1) a = 0
            · rw [h1, mul_zero]
            · rw [h c h1, zero_mul]
        have hlt := hstrict c b hc2
        have hcard_lt : (Finset.univ.filter (fun C : TwinClass G ↦
            C ≤ Quotient.mk (twinSetoid G) c)).card <
            (Finset.univ.filter (fun C : TwinClass G ↦
            C ≤ Quotient.mk (twinSetoid G) b)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                le_trans (Finset.mem_filter.mp hC).2 hlt.le⟩,
             fun heq ↦ by
              have hm : Quotient.mk (twinSetoid G) b ∈ Finset.univ.filter
                  (fun C : TwinClass G ↦ C ≤ Quotient.mk (twinSetoid G) c) := by
                rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
              exact not_lt_of_ge (Finset.mem_filter.mp hm).2 hlt⟩)
        have hle_ac : (Finset.univ.filter (fun C : TwinClass G ↦
            C ≤ Quotient.mk (twinSetoid G) a)).card ≤
            (Finset.univ.filter (fun C : TwinClass G ↦
            C ≤ Quotient.mk (twinSetoid G) c)).card :=
          Finset.card_le_card fun C hC ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hC).2
              (isBracketDeriv_mp ((D * Y) ^ m).property a c hc1)⟩
        have h1 := ih a c hc1; omega
    refine ⟨Fintype.card (TwinClass G) + 1, by omega, Subtype.ext (LinearMap.ext fun v ↦
      funext fun a ↦ ?_)⟩
    have hv : v = ∑ b : V, v b • Pi.single b (1 : k) := by ext x; simp [Pi.single_apply]
    rw [hv, map_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hz : ((D * Y) ^ (Fintype.card (TwinClass G) + 1)).val (Pi.single b 1) a = 0
      · rw [hz, mul_zero]
      · have hbd := hpow (Fintype.card (TwinClass G) + 1) a b hz
        have hle := Finset.card_le_univ
          (Finset.univ.filter (fun C : TwinClass G ↦ C ≤ Quotient.mk (twinSetoid G) b))
        omega
  · intro hnil; by_contra hne
    obtain ⟨C, hC⟩ : ∃ C : TwinClass G, blockProj k G D C ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i, j, hij⟩ : ∃ i j : TwinBlk G C, blockProj k G D C (Pi.single j 1) i ≠ 0 := by
      by_contra h; push Not at h; apply hC
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      have hv : v = ∑ j, v j • Pi.single j (1 : k) := by ext x; simp [Pi.single_apply]
      rw [hv, map_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, h i j, mul_zero]
    let Eij : Module.End k (TwinBlk G C → k) :=
      { toFun := fun v ↦ v i • Pi.single j 1
        map_add' := fun _ _ ↦ by ext; simp [add_mul]
        map_smul' := fun _ _ ↦ by ext; simp [mul_assoc] }
    obtain ⟨Y, hY⟩ := blockProj_surj k G (Pi.single C Eij)
    obtain ⟨m, hm1, hm0⟩ := hnil Y
    have hproj0 : (blockProj k G D * blockProj k G Y) ^ m = 0 := by
      rw [← map_mul, ← map_pow, hm0, map_zero]
    have hfac : ∀ u : TwinBlk G C → k,
        ((blockProj k G D * blockProj k G Y) C u) i =
          u i * blockProj k G D C (Pi.single j 1) i := fun u ↦ by
      rw [Pi.mul_apply, hY, Pi.single_eq_same]
      dsimp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Eij, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (((blockProj k G D * blockProj k G Y) ^ n) C (Pi.single i 1)) i =
          (blockProj k G D C (Pi.single j 1) i) ^ n := fun n hn ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      induction r with
      | zero => simpa [pow_one] using hfac (Pi.single i 1)
      | succ r ih =>
        rw [show ((blockProj k G D * blockProj k G Y) ^ (r + 1 + 1)) C =
            (blockProj k G D * blockProj k G Y) C *
              ((blockProj k G D * blockProj k G Y) ^ (r + 1)) C from by
          rw [← Pi.mul_apply, ← pow_succ']]
        change ((blockProj k G D * blockProj k G Y) C
          (((blockProj k G D * blockProj k G Y) ^ (r + 1)) C (Pi.single i 1))) i = _
        rw [hfac, ih (Nat.succ_pos r), ← pow_succ]
    have hval := hstep m hm1; rw [hproj0] at hval
    exact pow_ne_zero m hij (by simpa using hval.symm)


end DaniMainkar.Literature
