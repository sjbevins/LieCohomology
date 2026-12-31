/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.Diff
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Cohomology bridge from `SimpleGraph.pathGraph n` to `HEss k n p`

Proves `essentialBetti_pathGraph_eq_finrank_HEss`:
`essentialBetti k (SimpleGraph.pathGraph n) p = Module.finrank k (HEss k n p)`
for all `n, p : ℕ` over any field `k`, by matching the exact matrix entries of
`ceDiffMatrix (pathStructConst k n)` with `-Q` on basis monomials.
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

variable (k : Type) [Field k]

/-- Generators restricted to `P_n` (inherits `LinearOrder` from `PathGen`). -/
abbrev PathGenN (n : ℕ) := { g : PathGen // g.inPath n }

instance (n : ℕ) : Fintype (PathGenN n) :=
  ⟨(pathGenFinset n).attach.map
      ⟨fun x : { x : PathGen // x ∈ pathGenFinset n } ↦
          (⟨x.val, (mem_pathGenFinset_iff n x.val).mp x.property⟩ : PathGenN n),
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : PathGenN n ↦ z.val) h)⟩,
    fun g ↦ Finset.mem_map.mpr
      ⟨⟨g.val, (mem_pathGenFinset_iff n g.val).mpr g.property⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- Equivalence identifying `PathGenN n` with `Fin n ⊕ OrderedEdge (SimpleGraph.pathGraph n)`. -/
def pathGenEquiv (n : ℕ) :
    PathGenN n ≃ Fin n ⊕ OrderedEdge (SimpleGraph.pathGraph n) where
  toFun g := match g with
    | ⟨.vert i, hi⟩ => Sum.inl ⟨i, hi⟩
    | ⟨.edge i, hi⟩ =>
      Sum.inr ⟨(⟨i, by simp only [PathGen.inPath] at hi; omega⟩,
        ⟨i + 1, hi⟩), ⟨Fin.lt_def.mpr (Nat.lt_succ_self i),
          SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩⟩
  invFun x := match x with
    | Sum.inl v => ⟨.vert v.val, v.isLt⟩
    | Sum.inr e => ⟨.edge e.val.1.val, by
        have h1 : e.val.1.val < e.val.2.val := Fin.lt_def.mp e.property.1
        have h2 := SimpleGraph.pathGraph_adj.mp e.property.2
        simp only [PathGen.inPath]; have := e.val.2.isLt; omega⟩
  left_inv g := by
    rcases g with ⟨_ | _, _⟩ <;> rfl
  right_inv x := by
    rcases x with v | ⟨⟨a, b⟩, hlt, hadj⟩
    · rfl
    · have h1 : a.val < b.val := Fin.lt_def.mp hlt
      have h2 := SimpleGraph.pathGraph_adj.mp hadj
      have hb : b.val = a.val + 1 := by
        rcases h2 with h2 | h2 <;> dsimp only at h2 <;> omega
      apply congrArg Sum.inr; apply Subtype.ext; apply Prod.ext
      · rfl
      · exact Fin.ext hb.symm

/-- Structure constants of `DaniMainkar k (pathGraph n)` in the `PathGenN n` basis. -/
noncomputable def pathStructConst (n : ℕ) (a b l : PathGenN n) : k :=
  match a.val, b.val, l.val with
  | .vert i, .vert j, .edge e =>
    if i = e ∧ j = e + 1 then 1
    else if i = e + 1 ∧ j = e then -1
    else 0
  | _, _, _ => 0

lemma pathStructConst_spec (n : ℕ) (a b l : PathGenN n) :
    let bd := (basis k (SimpleGraph.pathGraph n)).reindex (pathGenEquiv n).symm
    bd.repr ⁅bd a, bd b⁆ l = pathStructConst k n a b l := by
  intro bd
  have heq := Literature.dmStructConst_spec k (SimpleGraph.pathGraph n)
    (toLex (pathGenEquiv n a)) (toLex (pathGenEquiv n b)) (toLex (pathGenEquiv n l))
  dsimp only [bd]
  rw [Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply,
    Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  have h1 : (basis k (SimpleGraph.pathGraph n)).repr
      ⁅basis k (SimpleGraph.pathGraph n) (pathGenEquiv n a),
       basis k (SimpleGraph.pathGraph n) (pathGenEquiv n b)⁆ (pathGenEquiv n l) =
      Literature.dmStructConst k (SimpleGraph.pathGraph n)
        (toLex (pathGenEquiv n a)) (toLex (pathGenEquiv n b)) (toLex (pathGenEquiv n l)) := heq
  rw [h1]
  rcases a with ⟨i | i, hi⟩ <;> rcases b with ⟨j | j, hj⟩ <;> rcases l with ⟨e | e, he⟩ <;>
    simp [Literature.dmStructConst, pathGenEquiv, pathStructConst, Fin.ext_iff]

lemma genSupport_pathGenEquiv (n : ℕ) (g : PathGenN n) :
    (genSupport (SimpleGraph.pathGraph n) (pathGenEquiv n g)).image Fin.val = g.val.verts := by
  rcases g with ⟨i | i, hi⟩ <;> (ext v; simp [pathGenEquiv, genSupport, PathGen.verts])

private lemma pathStructConst_unique {n : ℕ} {a b l u w x : PathGenN n} {i : ℕ}
    (ha_eq : a.val = .vert i) (hb_eq : b.val = .vert (i + 1)) (hl_eq : l.val = .edge i)
    {S : Finset (PathGenN n)} (hlS : l ∈ S) (T : Finset (PathGenN n))
    (hrest : ∀ y, (y ∈ T ∧ y ≠ a ∧ y ≠ b) ↔ (y ∈ S ∧ y ≠ l))
    (huw : u < w) (hr : ∀ y, (y ∈ T ∧ y ≠ u ∧ y ≠ w) ↔ (y ∈ S ∧ y ≠ x))
    (hc : pathStructConst k n u w x ≠ 0) : u = a ∧ w = b ∧ x = l := by
  have hl_notT : l ∉ T := fun hlT ↦
    ((hrest l).mp ⟨hlT,
      fun h ↦ by have := congrArg Subtype.val h; simp [ha_eq, hl_eq] at this,
      fun h ↦ by have := congrArg Subtype.val h; simp [hb_eq, hl_eq] at this⟩).2 rfl
  have hxl : x = l := by
    by_contra hne'
    exact hl_notT ((hr l).mpr ⟨hlS, Ne.symm hne'⟩).1
  subst hxl
  dsimp only [pathStructConst] at hc
  rw [hl_eq] at hc
  rcases u with ⟨iu | iu, _⟩ <;> rcases w with ⟨iw | iw, _⟩ <;> simp only at hc
  · have hilt : iu < iw := by
      change PathGen.rank (.vert iu) < PathGen.rank (.vert iw) at huw
      dsimp only [PathGen.rank] at huw; omega
    by_cases h1 : iu = i ∧ iw = i + 1
    · exact ⟨Subtype.ext (by simp [ha_eq, h1.1]), Subtype.ext (by simp [hb_eq, h1.2]), rfl⟩
    · rw [ite_eq_right h1] at hc
      by_cases h2 : iu = i + 1 ∧ iw = i
      · omega
      · simp [h2] at hc
  · simp at hc
  · simp at hc
  · simp at hc

/-- Sign parity helper for `ceDiffMatrix_path_eq_neg_Q`. -/
private lemma path_sign_match {n p i : ℕ}
    (T : LieCohomology.Compute.CochainIdx (PathGenN n) (p + 1))
    (S : LieCohomology.Compute.CochainIdx (PathGenN n) p)
    (a b l : PathGenN n)
    (ha_eq : a.val = .vert i) (hb_eq : b.val = .vert (i + 1)) (hl_eq : l.val = .edge i)
    (haT : a ∈ T.val)
    (hrest : ∀ x, (x ∈ T.val ∧ x ≠ a ∧ x ≠ b) ↔ (x ∈ S.val ∧ x ≠ l)) :
    let S' := S.val.image Subtype.val
    (-1 : k) ^ ((T.val.filter (· < a)).card + (T.val.filter (· < b)).card +
      (S.val.filter (· < l)).card) =
    -((-1 : k) ^ ((S'.filter (· < .edge i)).card +
      ((S'.erase (.edge i)).filter (· < .vert (i + 1))).card +
      ((insert (.vert (i + 1)) (S'.erase (.edge i))).filter (· < .vert i)).card)) := by
  intro S'
  let T' := T.val.image Subtype.val
  let R := S'.erase (.edge i)
  have hmemS : ∀ g : PathGenN n, g.val ∈ S' ↔ g ∈ S.val := fun g ↦
    ⟨fun h ↦ by obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp h; exact Subtype.ext hxv ▸ hx,
     Finset.mem_image_of_mem _⟩
  have ha_notS : a ∉ S.val := fun haS ↦
    ((hrest a).mpr ⟨haS, fun h ↦ by
      have := congrArg Subtype.val h; simp [ha_eq, hl_eq] at this⟩).2.1 rfl
  have hb_notS : b ∉ S.val := fun hbS ↦
    ((hrest b).mpr ⟨hbS, fun h ↦ by
      have := congrArg Subtype.val h; simp [hb_eq, hl_eq] at this⟩).2.2 rfl
  have hf_eq : ∀ g : PathGen, g = .vert i ∨ g = .vert (i + 1) ∨ g = .edge i →
      R.filter (· < g) = R.filter (· < .vert i) := fun g hg ↦ by
    ext x; simp only [Finset.mem_filter]
    refine and_congr_right fun hx ↦ ?_
    have hxS : x ∈ S' := (Finset.mem_erase.mp hx).2
    have h1 : x ≠ .vert i := fun he ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxS
      exact ha_notS (Subtype.ext (he.trans ha_eq.symm) ▸ hy)
    have h2 : x ≠ .vert (i + 1) := fun he ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxS
      exact hb_notS (Subtype.ext (he.trans hb_eq.symm) ▸ hy)
    have h3 : x ≠ .edge i := (Finset.mem_erase.mp hx).1
    rw [PathGen.lt_iff_rank_lt, PathGen.lt_iff_rank_lt]
    cases x with
    | vert j =>
      have hj1 : j ≠ i := fun he ↦ h1 (by rw [he])
      have hj2 : j ≠ i + 1 := fun he ↦ h2 (by rw [he])
      rcases hg with rfl | rfl | rfl <;> simp only [PathGen.rank] <;> omega
    | edge j =>
      have hj3 : j ≠ i := fun he ↦ h3 (by rw [he])
      rcases hg with rfl | rfl | rfl <;> simp only [PathGen.rank] <;> omega
  let m := (R.filter (· < .vert i)).card
  have hbijT : ∀ (c : PathGenN n) (cg : PathGen), c.val = cg →
      (T.val.filter (· < c)).card = (T'.filter (· < cg)).card := fun c cg hcg ↦
    Finset.card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,
         hcg ▸ (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, by
          change y.val < c.val; rw [hcg]; exact (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  have hTa : (T.val.filter (· < a)).card = m := by
    rw [hbijT a (.vert i) ha_eq]
    congr 1; ext x
    simp only [Finset.mem_filter, R, Finset.mem_erase, T', S', Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
      have hya : y ≠ a := fun h ↦ lt_irrefl _ (by rwa [h, ha_eq] at hlt)
      have hyb : y ≠ b := fun h ↦ by
        rw [h, hb_eq, PathGen.lt_iff_rank_lt] at hlt; simp [PathGen.rank] at hlt
      have ⟨hyS, hyl⟩ := (hrest y).mp ⟨hy, hya, hyb⟩
      exact ⟨⟨fun he ↦ hyl (Subtype.ext (he.trans hl_eq.symm)), y, hyS, rfl⟩, hlt⟩
    · rintro ⟨⟨hxe, y, hyS, rfl⟩, hlt⟩
      have hyl : y ≠ l := fun h ↦ hxe (by rw [h, hl_eq])
      exact ⟨⟨y, ((hrest y).mpr ⟨hyS, hyl⟩).1, rfl⟩, hlt⟩
  have hTb : (T.val.filter (· < b)).card = m + 1 := by
    rw [hbijT b (.vert (i + 1)) hb_eq]
    have hTeq : T'.filter (· < .vert (i + 1)) =
        insert (.vert i) (R.filter (· < .vert (i + 1))) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, R, Finset.mem_erase, T', S',
        Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
        by_cases hya : y = a
        · exact Or.inl (by rw [hya, ha_eq])
        · have hyb : y ≠ b := fun h ↦ lt_irrefl _ (by rwa [h, hb_eq] at hlt)
          have ⟨hyS, hyl⟩ := (hrest y).mp ⟨hy, hya, hyb⟩
          exact Or.inr ⟨⟨fun he ↦ hyl (Subtype.ext (he.trans hl_eq.symm)), y, hyS, rfl⟩, hlt⟩
      · rintro (rfl | ⟨⟨hxe, y, hyS, rfl⟩, hlt⟩)
        · exact ⟨⟨a, haT, ha_eq⟩, by rw [PathGen.lt_iff_rank_lt]; simp [PathGen.rank]⟩
        · have hyl : y ≠ l := fun h ↦ hxe (by rw [h, hl_eq])
          exact ⟨⟨y, ((hrest y).mpr ⟨hyS, hyl⟩).1, rfl⟩, hlt⟩
    have ha_notR : PathGen.vert i ∉ R.filter (· < .vert (i + 1)) := fun h ↦
      ha_notS ((hmemS a).mp (ha_eq ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2))
    rw [hTeq, Finset.card_insert_of_notMem ha_notR, hf_eq _ (Or.inr (Or.inl rfl))]
  have hS_filt : (S'.filter (· < .edge i)).card = m := by
    have : S'.filter (· < .edge i) = R.filter (· < .edge i) := by
      ext x; simp only [Finset.mem_filter, R, Finset.mem_erase]
      exact ⟨fun ⟨hx, hl⟩ ↦ ⟨⟨ne_of_lt hl, hx⟩, hl⟩, fun ⟨⟨_, hx⟩, hl⟩ ↦ ⟨hx, hl⟩⟩
    rw [this, hf_eq _ (Or.inr (Or.inr rfl))]
  have hSl : (S.val.filter (· < l)).card = m := by
    have : (S.val.filter (· < l)).card = (S'.filter (· < .edge i)).card :=
      Finset.card_bij (fun x _ ↦ x.val)
        (fun x hx ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,
           hl_eq ▸ (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
          exact ⟨y, Finset.mem_filter.mpr ⟨hy, by
            change y.val < l.val; rw [hl_eq]; exact (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [this, hS_filt]
  have hR2 : (R.filter (· < .vert (i + 1))).card = m := by rw [hf_eq _ (Or.inr (Or.inl rfl))]
  have hR3 : ((insert (.vert (i + 1)) R).filter (· < .vert i)).card = m := by
    rw [Finset.filter_insert, ite_eq_right (by rw [PathGen.lt_iff_rank_lt]; simp [PathGen.rank])]
  rw [hTa, hTb, hSl, hS_filt, hR2, hR3,
    neg_one_pow_eq_of_mod_two (b := m + m + m + 1) (by omega), pow_succ, mul_neg, mul_one]

/-- Exact entry comparison: `ceDiffMatrix (pathStructConst k n) p T S = - Q(mono S')(T')`. -/
lemma ceDiffMatrix_path_eq_neg_Q (n p : ℕ)
    (T : LieCohomology.Compute.CochainIdx (PathGenN n) (p + 1))
    (S : LieCohomology.Compute.CochainIdx (PathGenN n) p) :
    LieCohomology.Compute.ceDiffMatrix (pathStructConst k n) p T S =
      -(Q (k := k) (mono (S.val.image Subtype.val))) (T.val.image Subtype.val) := by
  let T' : Finset PathGen := T.val.image Subtype.val
  let S' : Finset PathGen := S.val.image Subtype.val
  have hmemT : ∀ g : PathGenN n, g.val ∈ T' ↔ g ∈ T.val := fun g ↦
    ⟨fun h ↦ by obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp h; exact Subtype.ext hxv ▸ hx,
     Finset.mem_image_of_mem _⟩
  have hmemS : ∀ g : PathGenN n, g.val ∈ S' ↔ g ∈ S.val := fun g ↦
    ⟨fun h ↦ by obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp h; exact Subtype.ext hxv ▸ hx,
     Finset.mem_image_of_mem _⟩
  by_cases hne : LieCohomology.Compute.ceDiffMatrix (pathStructConst k n) p T S = 0
  · rw [hne]; symm; rw [neg_eq_zero]; by_contra hQ
    rw [Q_mono, extAlg_sum_apply] at hQ
    obtain ⟨g, hg, hgnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
    cases g with
    | vert _ => simp at hgnz
    | edge i =>
      simp only [derivGen_mono, hg, ↓reduceIte, map_smul, smul_apply, smul_eq_mul] at hgnz
      have h0 : (extMul (edgeQuad (k := k) i) (mono (S'.erase (.edge i)))) T' ≠ 0 :=
        fun hz ↦ hgnz (by rw [hz, mul_zero])
      rw [edgeQuad_eq_mono (k := k), extMul_mono, monoMul] at h0
      split_ifs at h0 with hD
      · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at h0
        split_ifs at h0 with heq
        · obtain ⟨eg, heg, hge⟩ := Finset.mem_image.mp hg
          have hip : i + 1 < n := by have := eg.property; rwa [hge] at this
          let a : PathGenN n := ⟨.vert i, by simp [PathGen.inPath]; omega⟩
          let b : PathGenN n := ⟨.vert (i + 1), by simp [PathGen.inPath]; omega⟩
          let l : PathGenN n := ⟨.edge i, hip⟩
          have haT : a ∈ T.val := (hmemT a).mp (by rw [heq]; simp [a])
          have hbT : b ∈ T.val := (hmemT b).mp (by rw [heq]; simp [b])
          have hlS : l ∈ S.val := (hmemS l).mp hg
          have hab : a < b := by
            change PathGen.vert i < PathGen.vert (i + 1)
            rw [PathGen.lt_iff_rank_lt]; simp [PathGen.rank]
          have hrest : ∀ x : PathGenN n,
              (x ∈ T.val ∧ x ≠ a ∧ x ≠ b) ↔ (x ∈ S.val ∧ x ≠ l) := fun x ↦ by
            rw [← hmemT x, ← hmemS x, heq]
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            have hna := Finset.disjoint_left.mp hD (show PathGen.vert i ∈ _ by simp)
            have hnb := Finset.disjoint_left.mp hD (show PathGen.vert (i + 1) ∈ _ by simp)
            constructor
            · rintro ⟨(h1 | h2) | ⟨h1, h2⟩, h3, h4⟩
              · exact (h3 (Subtype.ext h1)).elim
              · exact (h4 (Subtype.ext h2)).elim
              · exact ⟨h2, fun hl ↦ h1 (congrArg Subtype.val hl)⟩
            · rintro ⟨h1, h2⟩
              have hne_l : x.val ≠ .edge i := fun he ↦ h2 (Subtype.ext he)
              exact ⟨Or.inr ⟨hne_l, h1⟩,
                fun ha ↦ hna (by
                  have hxa : x.val = PathGen.vert i := congrArg Subtype.val ha
                  exact hxa ▸ Finset.mem_erase.mpr ⟨hne_l, h1⟩),
                fun hb ↦ hnb (by
                  have hxb : x.val = PathGen.vert (i + 1) := congrArg Subtype.val hb
                  exact hxb ▸ Finset.mem_erase.mpr ⟨hne_l, h1⟩)⟩
          have hval := Literature.ceDiffMatrix_apply_of_unique_triple (pathStructConst k n) p T S
            a b l haT hbT hab hlS hrest fun u w x _ _ huw _ hr hc ↦
              pathStructConst_unique k rfl rfl rfl hlS T.val hrest huw hr hc
          have hc1 : pathStructConst k n a b l = 1 := by simp [pathStructConst, a, b, l]
          rw [hval, hc1, mul_one] at hne
          exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hne
        · simp at h0
      · simp at h0
  · obtain ⟨a, b, l, haT, hbT, hab, hlS, hc, hrest⟩ :=
      Literature.ceDiffMatrix_ne_zero_elim (pathStructConst k n) p T S hne
    have hmatch : ∃ i : ℕ, a.val = .vert i ∧ b.val = .vert (i + 1) ∧ l.val = .edge i := by
      dsimp only [pathStructConst] at hc
      rcases a with ⟨ia | ia, _⟩ <;> rcases b with ⟨ib | ib, _⟩ <;>
        rcases l with ⟨il | il, _⟩ <;> simp only at hc
      · exact (hc rfl).elim
      · have hilt : ia < ib := by
          change PathGen.rank (.vert ia) < PathGen.rank (.vert ib) at hab
          dsimp only [PathGen.rank] at hab; omega
        by_cases h1 : ia = il ∧ ib = il + 1
        · exact ⟨il, by simp [h1.1], by simp [h1.2], rfl⟩
        · rw [ite_eq_right h1] at hc
          by_cases h2 : ia = il + 1 ∧ ib = il
          · omega
          · simp [h2] at hc
      all_goals exact (hc rfl).elim
    obtain ⟨i, ha_eq, hb_eq, hl_eq⟩ := hmatch
    have hL := Literature.ceDiffMatrix_apply_of_unique_triple (pathStructConst k n) p T S
      a b l haT hbT hab hlS hrest fun u w x _ _ huw _ hr hc' ↦
        pathStructConst_unique k ha_eq hb_eq hl_eq hlS T.val hrest huw hr hc'
    have hc1 : pathStructConst k n a b l = 1 := by simp [pathStructConst, ha_eq, hb_eq, hl_eq]
    rw [hL, hc1, mul_one]
    have hR : (Q (k := k) (mono S')) T' =
        (-1 : k) ^ ((S'.filter (· < .edge i)).card +
          ((S'.erase (.edge i)).filter (· < .vert (i + 1))).card +
          ((insert (.vert (i + 1)) (S'.erase (.edge i))).filter (· < .vert i)).card) := by
      rw [Q_mono, extAlg_sum_apply, Finset.sum_eq_single (.edge i)]
      · have he_in : PathGen.edge i ∈ S' := hl_eq ▸ (hmemS l).mpr hlS
        have hna : PathGen.vert i ∉ S'.erase (.edge i) := fun h ↦ by
          have haS : a ∈ S.val := (hmemS a).mp (ha_eq ▸ (Finset.mem_erase.mp h).2)
          exact ((hrest a).mpr ⟨haS, fun h1 ↦ by
            have := congrArg Subtype.val h1; simp [ha_eq, hl_eq] at this⟩).2.1 rfl
        have hnb : PathGen.vert (i + 1) ∉ S'.erase (.edge i) := fun h ↦ by
          have hbS : b ∈ S.val := (hmemS b).mp (hb_eq ▸ (Finset.mem_erase.mp h).2)
          exact ((hrest b).mpr ⟨hbS, fun h1 ↦ by
            have := congrArg Subtype.val h1; simp [hb_eq, hl_eq] at this⟩).2.2 rfl
        have hT_eq : insert (.vert i) (insert (.vert (i + 1)) (S'.erase (.edge i))) = T' := by
          ext x; simp only [Finset.mem_insert, Finset.mem_erase, T', S', Finset.mem_image]
          constructor
          · rintro (rfl | rfl | ⟨hxne, y, hy, rfl⟩)
            · exact ⟨a, haT, ha_eq⟩
            · exact ⟨b, hbT, hb_eq⟩
            · exact ⟨y, ((hrest y).mpr ⟨hy, fun he ↦ hxne (by rw [he, hl_eq])⟩).1, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            by_cases hya : y = a
            · exact Or.inl (by rw [hya, ha_eq])
            · by_cases hyb : y = b
              · exact Or.inr (Or.inl (by rw [hyb, hb_eq]))
              · have ⟨hyS, hyl⟩ := (hrest y).mp ⟨hy, hya, hyb⟩
                exact Or.inr (Or.inr
                  ⟨fun he ↦ hyl (Subtype.ext (he.trans hl_eq.symm)), y, hyS, rfl⟩)
        dsimp only
        rw [derivGen_mono, ite_eq_left he_in, map_smul, edgeQuad, extMul_assoc,
          show extMul (gen (.vert i)) (extMul (gen (.vert (i + 1))) (mono (S'.erase (.edge i)))) =
            mulGen (.vert i) (mulGen (.vert (i + 1)) (mono (S'.erase (.edge i)))) from rfl,
          mulGen_mono, ite_eq_right hnb, map_smul, mulGen_mono,
          ite_eq_right (by simp [hna]), hT_eq]
        simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_eq_same, mul_one,
          ← pow_add, add_assoc]
      · intro g hg hgn
        cases g with
        | vert _ => simp
        | edge j =>
          simp only [derivGen_mono, hg, ↓reduceIte, map_smul, smul_apply, smul_eq_mul]
          suffices (extMul (edgeQuad (k := k) j) (mono (S'.erase (.edge j)))) T' = 0 by
            rw [this, mul_zero]
          rw [edgeQuad_eq_mono (k := k), extMul_mono, monoMul]
          split_ifs with hD
          · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply]
            split_ifs with heq
            · exfalso
              have he_T : PathGen.edge i ∈ T' := by
                rw [heq]
                exact Finset.mem_union_right _
                  (Finset.mem_erase.mpr ⟨Ne.symm hgn, hl_eq ▸ (hmemS l).mpr hlS⟩)
              obtain ⟨y, hyT, hye⟩ := Finset.mem_image.mp he_T
              exact ((hrest y).mp ⟨hyT, fun h ↦ by simp [h, ha_eq] at hye,
                fun h ↦ by simp [h, hb_eq] at hye⟩).2 (Subtype.ext (hye.trans hl_eq.symm))
            · simp
          · simp [zero_apply]
      · intro h; exact absurd (hl_eq ▸ (hmemS l).mpr hlS) h
    rw [hR]
    exact path_sign_match k T S a b l ha_eq hb_eq hl_eq haT hrest

/-- Linear equivalence on cohomology induced by a chain equivalence. -/
private noncomputable def chainEquivHomology {C₁ C₂ : ℕ → Type}
    [∀ q, AddCommGroup (C₁ q)] [∀ q, Module k (C₁ q)]
    [∀ q, AddCommGroup (C₂ q)] [∀ q, Module k (C₂ q)]
    (d₁ : ∀ q, C₁ q →ₗ[k] C₁ (q + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    (eqv : ∀ q, C₁ q ≃ₗ[k] C₂ q) (hc : ∀ q x, d₂ q (eqv q x) = eqv (q + 1) (d₁ q x)) (p : ℕ) :
    (LinearMap.ker (d₁ p) ⧸ (prevImg k d₁ p).comap (LinearMap.ker (d₁ p)).subtype) ≃ₗ[k]
    (LinearMap.ker (d₂ p) ⧸ (prevImg k d₂ p).comap (LinearMap.ker (d₂ p)).subtype) := by
  let ke : LinearMap.ker (d₁ p) ≃ₗ[k] LinearMap.ker (d₂ p) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨eqv p x, by rw [LinearMap.mem_ker, hc, hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(eqv p).symm y, by
        apply (eqv (p + 1)).injective
        rw [← hc, (eqv p).apply_symm_apply, hy, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext ((eqv p).symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext ((eqv p).apply_symm_apply y) }
  let B₁ := (prevImg k d₁ p).comap (LinearMap.ker (d₁ p)).subtype
  let B₂ := (prevImg k d₂ p).comap (LinearMap.ker (d₂ p)).subtype
  refine LinearEquiv.ofBijective
    (Submodule.liftQ B₁ (B₂.mkQ.comp ke.toLinearMap) fun ⟨x, hx⟩ hmem ↦ ?_) ⟨?_, ?_⟩
  · change B₂.mkQ (ke ⟨x, hx⟩) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    cases p with
    | zero => change eqv 0 x = 0; rw [show x = 0 from hmem, map_zero]
    | succ q => obtain ⟨w, hw⟩ := hmem; exact ⟨eqv q w, by rw [hc, hw]; rfl⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : ke ⟨x, hx⟩ ∈ B₂ := (Submodule.Quotient.mk_eq_zero _).mp hq
    rw [Submodule.Quotient.mk_eq_zero]
    cases p with
    | zero =>
      have h0 : eqv 0 x = 0 := by simpa [B₂, ke, prevImg] using hmem
      exact (eqv 0).injective (by simpa using h0)
    | succ q =>
      obtain ⟨y, hy⟩ := hmem
      exact ⟨(eqv q).symm y, (eqv (q + 1)).injective (by
        rw [← hc, (eqv q).apply_symm_apply]; exact hy)⟩
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk (ke.symm y), by
      change Submodule.Quotient.mk (ke (ke.symm y)) = _; simp⟩

/-- Linear equivalence identifying `PathE k n q` with functions on `EssIdxOf (pathGraph n)`. -/
private noncomputable def pathE_equiv_essFun (n q : ℕ) :
    PathE k n q ≃ₗ[k]
      (Literature.EssIdxOf (SimpleGraph.pathGraph n) (pathGenEquiv n) q → k) := by
  let e := pathGenEquiv n
  have hmono_mem : ∀ S : Literature.EssIdxOf (SimpleGraph.pathGraph n) e q,
      mono (S.val.val.image Subtype.val) ∈ PathE k n q := fun S ↦ by
    change ∀ T : Finset PathGen, mono (S.val.val.image Subtype.val) T ≠ 0 →
      monoInPath n T ∧ monoSupp T = Finset.range n ∧ T.card = q
    intro T hT
    have hTeq : T = S.val.val.image Subtype.val := by
      by_contra hne; apply hT; simp [mono, Ne.symm hne]
    subst hTeq
    refine ⟨fun g hg ↦ ?_, ?_, ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hg; exact x.property
    · ext v
      simp only [monoSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
        have hsub := monoSupp_subset_range (n := n) (S := S.val.val.image Subtype.val)
          (fun g hg ↦ by
            obtain ⟨y : PathGenN n, _, rfl⟩ := Finset.mem_image.mp hg
            exact y.property)
        exact Finset.mem_range.mp (hsub (Finset.mem_biUnion.mpr
          ⟨x.val, Finset.mem_image_of_mem _ hx, hv⟩))
      · intro hv
        have hmem : (⟨v, hv⟩ : Fin n) ∈
            S.val.val.biUnion (fun x ↦ genSupport (SimpleGraph.pathGraph n) (e x)) := by
          rw [S.property]; exact Finset.mem_univ _
        obtain ⟨x, hx, hxv⟩ := Finset.mem_biUnion.mp hmem
        refine ⟨x.val, ⟨x, hx, rfl⟩, ?_⟩
        rw [← genSupport_pathGenEquiv n x]
        exact Finset.mem_image_of_mem Fin.val hxv
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, S.val.property]
  exact
    { toFun := fun α S ↦ α.val (S.val.val.image Subtype.val)
      invFun := fun f ↦
        ⟨∑ S : Literature.EssIdxOf (SimpleGraph.pathGraph n) e q,
          f S • mono (S.val.val.image Subtype.val),
          Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (hmono_mem S)⟩
      left_inv := fun α ↦ Subtype.ext <| by
        ext T
        rw [extAlg_sum_apply]
        simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply]
        by_cases hT : ∃ S : Literature.EssIdxOf (SimpleGraph.pathGraph n) e q,
            S.val.val.image Subtype.val = T
        · obtain ⟨S₀, rfl⟩ := hT
          rw [Finset.sum_eq_single S₀
            (fun S _ hne ↦ by
              have hne' : S.val.val.image Subtype.val ≠ S₀.val.val.image Subtype.val := fun he ↦
                hne (Subtype.ext (Subtype.ext (Finset.image_injective Subtype.val_injective he)))
              simp [hne'.symm])
            (fun h ↦ absurd (Finset.mem_univ S₀) h)]
          simp
        · rw [Finset.sum_eq_zero fun S _ ↦ by
            have hne' : S.val.val.image Subtype.val ≠ T := fun he ↦ hT ⟨S, he⟩
            simp [hne'.symm]]
          by_contra hne
          have ⟨hin, hsupp, hcard⟩ := α.property T (Ne.symm hne)
          let T₀ : Finset (PathGenN n) :=
            T.attach.image fun x ↦ ⟨x.val, hin x.val x.property⟩
          have himg : T₀.image Subtype.val = T := by
            ext g; simp only [T₀, Finset.mem_image, Finset.mem_attach, true_and]
            constructor
            · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩; exact hx
            · intro hg; exact ⟨⟨g, hin g hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
          have hT₀card : T₀.card = q := by
            rw [← Finset.card_image_of_injective T₀ Subtype.val_injective, himg, hcard]
          have hT₀supp : T₀.biUnion (fun x ↦ genSupport (SimpleGraph.pathGraph n) (e x)) =
              Finset.univ := by
            ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
            have hv : v.val ∈ monoSupp T := by rw [hsupp]; exact Finset.mem_range.mpr v.isLt
            obtain ⟨g, hg, hgv⟩ := Finset.mem_biUnion.mp hv
            refine ⟨⟨g, hin g hg⟩, Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
            rw [← genSupport_pathGenEquiv n ⟨g, hin g hg⟩, Finset.mem_image] at hgv
            obtain ⟨w, hw, hwv⟩ := hgv
            exact (Fin.ext hwv) ▸ hw
          exact hT ⟨⟨⟨T₀, hT₀card⟩, hT₀supp⟩, himg⟩
      right_inv := fun f ↦ funext fun T ↦ by
        dsimp only
        rw [extAlg_sum_apply]
        simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply]
        rw [Finset.sum_eq_single T
          (fun S _ hne ↦ by
            have hne' : S.val.val.image Subtype.val ≠ T.val.val.image Subtype.val := fun he ↦
              hne (Subtype.ext (Subtype.ext (Finset.image_injective Subtype.val_injective he)))
            simp [hne'.symm])
          (fun h ↦ absurd (Finset.mem_univ T) h)]
        simp
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }

/-- Negating every differential leaves cohomology dimension unchanged. -/
private noncomputable def homologyNegEquiv {C : ℕ → Type}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    (d : ∀ q, C q →ₗ[k] C (q + 1)) (p : ℕ) :
    (LinearMap.ker (d p) ⧸ (prevImg k d p).comap (LinearMap.ker (d p)).subtype) ≃ₗ[k]
    (LinearMap.ker (-d p) ⧸ (prevImg k (fun q ↦ -d q) p).comap (LinearMap.ker (-d p)).subtype) := by
  have hker : LinearMap.ker (d p) = LinearMap.ker (-d p) := by
    ext x; simp [LinearMap.mem_ker]
  have hprev : prevImg k d p = prevImg k (fun q ↦ -d q) p := by
    cases p with
    | zero => rfl
    | succ q =>
      ext x; simp only [prevImg, LinearMap.mem_range, LinearMap.neg_apply]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨-w, by simp [hw]⟩, fun ⟨w, hw⟩ ↦ ⟨-w, by simpa using hw⟩⟩
  refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) ?_
  apply Submodule.ext; intro ⟨x, hx⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨⟨y, hy⟩, hy_mem, hy_eq⟩
    have hxy : y = x := congrArg Subtype.val hy_eq
    subst hxy; exact hprev ▸ hy_mem
  · intro hx_mem
    exact ⟨⟨x, hker.symm ▸ hx⟩, hprev.symm ▸ hx_mem, rfl⟩

/-- Matrix commutation between `-essDiffMatrixOf` and `QSub`. -/
private lemma essDiffMatrix_comm_neg (n q : ℕ) (α : PathE k n q) :
    let e := pathGenEquiv n
    let c := pathStructConst k n
    let dM := (Literature.essDiffMatrixOf (SimpleGraph.pathGraph n) e c q).mulVecLin
    (-dM) (pathE_equiv_essFun k n q α) =
      pathE_equiv_essFun k n (q + 1) (QSub k n (Finset.range n) q α) := by
  intro e c dM; ext T
  change -(∑ S : Literature.EssIdxOf (SimpleGraph.pathGraph n) e q,
      LieCohomology.Compute.ceDiffMatrix c q T.val S.val * α.val (S.val.val.image Subtype.val)) =
    (Q α.val) (T.val.val.image Subtype.val)
  have hα : α.val = ∑ S : Literature.EssIdxOf (SimpleGraph.pathGraph n) e q,
      α.val (S.val.val.image Subtype.val) • mono (S.val.val.image Subtype.val) :=
    congrArg Subtype.val ((pathE_equiv_essFun k n q).left_inv α).symm
  conv_rhs => rw [hα]
  rw [map_sum, extAlg_sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, ceDiffMatrix_path_eq_neg_Q k n q T.val S.val]
  ring

/-- Rank-nullity cohomology dimension formula for a complex of finite-dimensional spaces
`I q → k`. -/
private lemma finrank_homology_of_fun {I : ℕ → Type} [∀ q, Fintype (I q)]
    (d : ∀ q, (I q → k) →ₗ[k] (I (q + 1) → k))
    (hd2 : ∀ q x, d (q + 1) (d q x) = 0) (p : ℕ) :
    Module.finrank k (LinearMap.ker (d p) ⧸ (prevImg k d p).comap (LinearMap.ker (d p)).subtype) =
      Fintype.card (I p) - Module.finrank k (LinearMap.range (d p)) -
        match p with | 0 => 0 | q + 1 => Module.finrank k (LinearMap.range (d q)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (d p)
  rw [Module.finrank_pi k] at hrn
  cases p with
  | zero =>
    have hbot : (prevImg k d 0).comap (LinearMap.ker (d 0)).subtype = ⊥ := by
      ext ⟨x, _⟩; simp [prevImg]
    rw [hbot, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq]
    dsimp only; omega
  | succ q =>
    have hsub : LinearMap.range (d q) ≤ LinearMap.ker (d (q + 1)) := by
      rintro _ ⟨x, rfl⟩; exact hd2 q x
    have hq := Submodule.finrank_quotient_add_finrank
      ((prevImg k d (q + 1)).comap (LinearMap.ker (d (q + 1))).subtype)
    have hcomap : Module.finrank k
        ((prevImg k d (q + 1)).comap (LinearMap.ker (d (q + 1))).subtype) =
        Module.finrank k (LinearMap.range (d q)) := by
      have hmap : ((prevImg k d (q + 1)).comap (LinearMap.ker (d (q + 1))).subtype).map
          (LinearMap.ker (d (q + 1))).subtype = LinearMap.range (d q) := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, prevImg, inf_eq_right.mpr hsub]
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
    dsimp only; omega

/-- Exact bridge: `essentialBetti k (SimpleGraph.pathGraph n) p = Module.finrank k (HEss k n p)`
for all `n, p : ℕ` over any field `k`. -/
theorem essentialBetti_pathGraph_eq_finrank_HEss (n p : ℕ) :
    essentialBetti k (SimpleGraph.pathGraph n) p = Module.finrank k (HEss k n p) := by
  let e := pathGenEquiv n
  let bd := (basis k (SimpleGraph.pathGraph n)).reindex e.symm
  let c := pathStructConst k n
  have hbd : ∀ i, bd i = genElem k (SimpleGraph.pathGraph n) (e i) := fun i ↦ by
    dsimp only [bd]; rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact basis_eq_genElem k (SimpleGraph.pathGraph n) (e i)
  let eExt (q : ℕ) := pathE_equiv_essFun k n q
  let dM (q : ℕ) :
      (Literature.EssIdxOf (SimpleGraph.pathGraph n) e q → k) →ₗ[k]
      (Literature.EssIdxOf (SimpleGraph.pathGraph n) e (q + 1) → k) :=
    (Literature.essDiffMatrixOf (SimpleGraph.pathGraph n) e c q).mulVecLin
  have hd2 : ∀ q v, dM (q + 1) (dM q v) = 0 := fun q v ↦ by
    let α := (eExt q).symm v
    have hv : eExt q α = v := (eExt q).apply_symm_apply v
    have h1 := essDiffMatrix_comm_neg k n q α
    have h2 := essDiffMatrix_comm_neg k n (q + 1) (QSub k n (Finset.range n) q α)
    have hqq : QSub k n (Finset.range n) (q + 1) (QSub k n (Finset.range n) q α) = 0 :=
      Subtype.ext (Q_comp_Q α.val)
    rw [hqq, map_zero] at h2
    change (-dM (q + 1)) (eExt (q + 1) (QSub k n (Finset.range n) q α)) = 0 at h2
    rw [← h1, hv, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg] at h2
    exact h2
  have hL := Literature.essentialBetti_eq_rank_formula_of_equiv
    (SimpleGraph.pathGraph n) e bd hbd c (pathStructConst_spec k n) p
  have hR1 := (chainEquivHomology k (QSub k n (Finset.range n)) (fun q ↦ -dM q) eExt
    (fun q α ↦ essDiffMatrix_comm_neg k n q α) p).finrank_eq
  have hR2 := (homologyNegEquiv k dM p).finrank_eq
  have hR3 := finrank_homology_of_fun k dM hd2 p
  rw [hL, hR1, ← hR2, hR3]
  cases p <;> simp only [dM, Matrix.finrank_range_mulVecLin]

end DaniMainkar.PathGraphs
