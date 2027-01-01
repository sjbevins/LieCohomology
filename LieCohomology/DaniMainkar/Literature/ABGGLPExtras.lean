/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.GraphSolvableChain
public import LieCohomology.DaniMainkar.Literature.StarGraphs
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Remaining ABGGLP (2025) results

Completes the remaining remarks and propositions of Aldi–Butler–Gardiner–Grandini–Lichtenwalner–Pan
(*J. Pure Appl. Algebra* **229**(1), 2025, 107838, `arXiv:2402.14188`):

1. **Remark 21** (support-degree bounds):
   * `DaniMainkar.supportCochain_eq_bot_of_lt_half_card`: `2 * p < |S| → C^p(G, S) = ⊥`.
   * `DaniMainkar.supportCochain_eq_bot_of_gt_dim`: `|S| + |E(G[S])| < p → C^p(G, S) = ⊥`.
2. **Proposition 10** (complete solvability of `L(G, Σ)`):
   * `DaniMainkar.IsCompletelySolvable`: finite ascending chain of ideals from `⊥` to `⊤` with
     1-dimensional successive quotients.
   * `DaniMainkar.ggi_isCompletelySolvable`: every `GGISolvable k G σ` over a field `k` is
     completely solvable.
3. **Star graph Stirling asymptotic** (Section 4):
   * `DaniMainkar.totalBetti_starGraph_asymptotic`:
     `b(S_n, 1) / (4^(n + 1) / √(π n)) → 1` as `n → ∞`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open Filter Topology LieModule.Cohomology LieCohomology.Compute

/-! ### 1. Remark 21: Support-degree bounds -/

section SupportBounds

variable (R : Type u) [CommRing R] {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- Every generator contributes at most `2` vertices to `tupleSupport`. -/
private lemma card_genSupport_le_two (x : V ⊕ OrderedEdge G) :
    (genSupport G x).card ≤ 2 := by
  cases x with
  | inl a => simp [genSupport]
  | inr e => exact Finset.card_le_two

/-- **ABGGLP (2025), Remark 21 (lower bound)**: if `2 * p < S.card`, then every `p`-cochain
supported on `S` is zero, because each generator covers at most `2` vertices. -/
theorem supportCochain_eq_bot_of_lt_half_card [Finite V]
    (S : Finset V) (p : ℕ) (hp : 2 * p < S.card) :
    supportCochain R G S p = ⊥ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (OrderedEdge G) := Fintype.ofFinite (OrderedEdge G)
  rw [eq_bot_iff]
  intro α hα
  change α = 0
  let b := basis R G
  have hzero : ∀ (f : Fin p → V ⊕ OrderedEdge G), α (b ∘ f) = 0 := fun f ↦ by
    have hEq : b ∘ f = genElem R G ∘ f := funext fun i ↦ by
      cases hf : f i <;> simp [b, genElem, hf, basis_inl, basis_inr]
    rw [hEq]
    refine hα f fun hsup ↦ ?_
    have hcard : (tupleSupport G f).card ≤ 2 * p :=
      calc (Finset.univ.biUnion fun i ↦ genSupport G (f i)).card
          ≤ ∑ i : Fin p, (genSupport G (f i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin p, 2 := Finset.sum_le_sum fun i _ ↦ card_genSupport_le_two G (f i)
        _ = 2 * p := by simp [mul_comm]
    rw [hsup] at hcard; omega
  have h1 : ∀ (n : ℕ) (v : Fin p → DaniMainkar R G),
      (∀ i, n ≤ i.val → ∃ g, v i = b g) → α v = 0 := by
    intro n; induction n with
    | zero =>
      intro v hv
      choose f hf using fun i : Fin p ↦ hv i (Nat.zero_le _)
      have : v = b ∘ f := funext hf
      rw [this]; exact hzero f
    | succ m ih =>
      intro v hv
      by_cases hm : m < p
      · let j : Fin p := ⟨m, hm⟩
        have hupd : Function.update v j (v j) = v := Function.update_eq_self j v
        rw [← hupd, show v j = ∑ g, b.repr (v j) g • b g from (b.sum_repr (v j)).symm,
          α.map_update_sum]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        rw [α.map_update_smul, ih (Function.update v j (b g)) (fun i hi ↦ ?_), smul_zero]
        by_cases hij : i = j
        · subst hij; exact ⟨g, Function.update_self j (b g) v⟩
        · have hgt : m + 1 ≤ i.val := by
            have : i.val ≠ m := fun h ↦ hij (Fin.ext h)
            omega
          rw [Function.update_of_ne hij]; exact hv i hgt
      · refine ih v fun i hi ↦ hv i (by omega)
  exact AlternatingMap.ext fun v ↦ h1 p v fun i hi ↦ absurd i.isLt (by omega)

/-- **ABGGLP (2025), Remark 21 (upper bound)**: if `S.card + |E(G[S])| < p`, then every
`p`-cochain supported on `S` is zero, because there are at most `|S| + |E(G[S])|` distinct
generators supported inside `S`. -/
theorem supportCochain_eq_bot_of_gt_dim [Fintype V] [DecidableRel G.Adj]
    (S : Finset V) (p : ℕ)
    (hp : S.card + (Finset.univ.filter fun e : OrderedEdge G ↦
      e.val.1 ∈ S ∧ e.val.2 ∈ S).card < p) :
    supportCochain R G S p = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro α hα
  change α = 0
  let genInS : Finset (V ⊕ OrderedEdge G) :=
    S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.univ.filter fun e : OrderedEdge G ↦ e.val.1 ∈ S ∧ e.val.2 ∈ S).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hgenInS_card : genInS.card ≤
      S.card + (Finset.univ.filter fun e : OrderedEdge G ↦
        e.val.1 ∈ S ∧ e.val.2 ∈ S).card := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map, Finset.card_map]
  have hzero_on : ∀ f : Fin p → V ⊕ OrderedEdge G, α (genElem R G ∘ f) = 0 := fun f ↦ by
    by_cases hsup : tupleSupport G f = S
    · have hsub : ∀ i : Fin p, f i ∈ genInS := fun i ↦ by
        have hmem : genSupport G (f i) ⊆ S := by
          rw [← hsup]
          exact Finset.subset_biUnion_of_mem (fun j ↦ genSupport G (f j)) (Finset.mem_univ i)
        cases hf : f i with
        | inl a =>
          exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨a, hmem (by simp [hf, genSupport]), rfl⟩)
        | inr e =>
          refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e, ?_, rfl⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            hmem (by simp [hf, genSupport]), hmem (by simp [hf, genSupport])⟩
      have hnot_inj : ¬Function.Injective f := fun hinj ↦ by
        have hsub' : (Finset.univ : Finset (Fin p)).image f ⊆ genInS :=
          Finset.image_subset_iff.mpr fun i _ ↦ hsub i
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
        omega
      rw [Function.not_injective_iff] at hnot_inj
      obtain ⟨i, j, hEq, hne⟩ := hnot_inj
      exact α.map_eq_zero_of_eq (genElem R G ∘ f) (i := i) (j := j)
        (by simp only [Function.comp_apply, hEq]) hne
    · exact hα f hsup
  let b := basis R G
  have hzero_b : ∀ f : Fin p → V ⊕ OrderedEdge G, α (b ∘ f) = 0 := fun f ↦ by
    have hEq : b ∘ f = genElem R G ∘ f := funext fun i ↦ by
      cases hf : f i <;> simp [b, genElem, hf, basis_inl, basis_inr]
    rw [hEq]; exact hzero_on f
  have h1 : ∀ (n : ℕ) (v : Fin p → DaniMainkar R G),
      (∀ i, n ≤ i.val → ∃ g, v i = b g) → α v = 0 := by
    intro n; induction n with
    | zero =>
      intro v hv
      choose f hf using fun i : Fin p ↦ hv i (Nat.zero_le _)
      have : v = b ∘ f := funext hf
      rw [this]; exact hzero_b f
    | succ m ih =>
      intro v hv
      by_cases hm : m < p
      · let j : Fin p := ⟨m, hm⟩
        have hupd : Function.update v j (v j) = v := Function.update_eq_self j v
        rw [← hupd, show v j = ∑ g, b.repr (v j) g • b g from (b.sum_repr (v j)).symm,
          α.map_update_sum]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        rw [α.map_update_smul, ih (Function.update v j (b g)) (fun i hi ↦ ?_), smul_zero]
        by_cases hij : i = j
        · subst hij; exact ⟨g, Function.update_self j (b g) v⟩
        · have hgt : m + 1 ≤ i.val := by
            have : i.val ≠ m := fun h ↦ hij (Fin.ext h)
            omega
          rw [Function.update_of_ne hij]; exact hv i hgt
      · refine ih v fun i hi ↦ hv i (by omega)
  exact AlternatingMap.ext fun v ↦ h1 p v fun i hi ↦ absurd i.isLt (by omega)

end SupportBounds

/-! ### 2. Proposition 10: Complete solvability of `GGISolvable k G σ` -/

section CompleteSolvability

/-- A finite-dimensional Lie algebra `L` over `k` is *completely solvable* if it admits an
ascending chain of ideals `0 = I_0 ≤ I_1 ≤ … ≤ I_d = L` with `dim_k I_i = i` for all `i ≤ d`
(ABGGLP 2025, Prop. 10). -/
def IsCompletelySolvable (k : Type u) [Field k] (L : Type u) [LieRing L] [LieAlgebra k L] : Prop :=
  ∃ (d : ℕ) (I : Fin (d + 1) → LieIdeal k L),
    I 0 = ⊥ ∧ I ⟨d, Nat.lt_succ_self d⟩ = ⊤ ∧
    Monotone I ∧ ∀ i : Fin d, Module.finrank k (I i.succ) = Module.finrank k (I i.castSucc) + 1

/-- Every `GGISolvable k G σ` over a field `k` is completely solvable
(ABGGLP 2025, Prop. 10). -/
theorem ggi_isCompletelySolvable (k : Type u) [Field k]
    {V : Type u} [Finite V] [LinearOrder V] (G : SimpleGraph V)
    {s : ℕ} (σ : Fin s → Finset V) :
    IsCompletelySolvable k (GGISolvable k G σ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (OrderedEdge G) := Fintype.ofFinite (OrderedEdge G)
  let L := GGISolvable k G σ
  let eIdx := OrderedEdge G
  let nE := Fintype.card eIdx
  let nV := Fintype.card V
  let eEquiv : Fin nE ≃ eIdx := (Fintype.equivFin eIdx).symm
  let vEquiv : Fin nV ≃ V := (Fintype.equivFin V).symm
  let total := nE + nV + s
  let idealAt (m : ℕ) : LieIdeal k L :=
    { carrier := { x : L |
        (∀ j : Fin nE, m ≤ j.val → x.nil.edge (eEquiv j) = 0) ∧
        (∀ j : Fin nV, m ≤ nE + j.val → x.nil.vert (vEquiv j) = 0) ∧
        (∀ j : Fin s, m ≤ nE + nV + j.val → x.tor.vert j = 0) }
      add_mem' := fun {a b} ha hb ↦
        ⟨fun j hj ↦ by
          change a.nil.edge _ + b.nil.edge _ = 0; rw [ha.1 j hj, hb.1 j hj, add_zero],
         fun j hj ↦ by
          change a.nil.vert _ + b.nil.vert _ = 0; rw [ha.2.1 j hj, hb.2.1 j hj, add_zero],
         fun j hj ↦ by
          change a.tor.vert _ + b.tor.vert _ = 0; rw [ha.2.2 j hj, hb.2.2 j hj, add_zero]⟩
      zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      smul_mem' := fun r {a} ha ↦
        ⟨fun j hj ↦ by change r * a.nil.edge _ = 0; rw [ha.1 j hj, mul_zero],
         fun j hj ↦ by change r * a.nil.vert _ = 0; rw [ha.2.1 j hj, mul_zero],
         fun j hj ↦ by change r * a.tor.vert _ = 0; rw [ha.2.2 j hj, mul_zero]⟩
      lie_mem := fun {a b} hb ↦ by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have hsum_e : ∀ (f : Fin s → DaniMainkar k G),
              (∑ r : Fin s, f r).edge (eEquiv j) = ∑ r : Fin s, (f r).edge (eEquiv j) := fun f ↦ by
            induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
            | empty => rfl
            | cons c t _ ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              change (f c).edge _ + _ = (f c).edge _ + _; rw [ih]
          change (a.nil.vert (eEquiv j).val.1 * b.nil.vert (eEquiv j).val.2 -
              a.nil.vert (eEquiv j).val.2 * b.nil.vert (eEquiv j).val.1) +
            (∑ r : Fin s,
              (b.tor.vert r • diagDeriv (R := k) G (σ r) a.nil -
                a.tor.vert r • diagDeriv (R := k) G (σ r) b.nil)).edge (eEquiv j) = 0
          have hbv : ∀ v : V, b.nil.vert v = 0 := fun v ↦ by
            have := hb.2.1 (vEquiv.symm v) (by omega)
            simpa using this
          have hbt : ∀ r : Fin s, b.tor.vert r = 0 := fun r ↦
            hb.2.2 r (by omega)
          have hbe : b.nil.edge (eEquiv j) = 0 := hb.1 j hj
          rw [hsum_e, hbv, hbv]
          simp [hbt, hbe, diagDeriv]
        · intro j hj
          have hsum_v : ∀ (f : Fin s → DaniMainkar k G),
              (∑ r : Fin s, f r).vert (vEquiv j) =
                ∑ r : Fin s, (f r).vert (vEquiv j) := fun f ↦ by
            induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
            | empty => rfl
            | cons c t _ ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              change (f c).vert _ + _ = (f c).vert _ + _; rw [ih]
          change (0 : k) + (∑ r : Fin s,
            (b.tor.vert r • diagDeriv (R := k) G (σ r) a.nil -
              a.tor.vert r • diagDeriv (R := k) G (σ r) b.nil)).vert (vEquiv j) = 0
          rw [hsum_v]
          have hbv : b.nil.vert (vEquiv j) = 0 := hb.2.1 j hj
          have hbt : ∀ r : Fin s, b.tor.vert r = 0 := fun r ↦ hb.2.2 r (by omega)
          simp [hbv, hbt, diagDeriv]
        · intro _ _; rfl }
  have hdim : ∀ m ≤ total, Module.finrank k (idealAt m) = m := fun m hm ↦ by
    let idxEquiv : (Fin m → k) ≃ₗ[k] idealAt m :=
      { toFun := fun c ↦
          ⟨⟨{ vert := fun v ↦
                if h : nE + (vEquiv.symm v).val < m then c ⟨nE + (vEquiv.symm v).val, h⟩ else 0
              edge := fun e ↦
                if h : (eEquiv.symm e).val < m then c ⟨(eEquiv.symm e).val, h⟩ else 0 },
            { vert := fun r ↦
                if h : nE + nV + r.val < m then c ⟨nE + nV + r.val, h⟩ else 0
              edge := fun e ↦ e.property.2.elim }⟩,
           ⟨fun j hj ↦ by simp [not_lt.mpr hj],
            fun j hj ↦ by simp [not_lt.mpr hj],
            fun j hj ↦ by simp [not_lt.mpr hj]⟩⟩
        invFun := fun x i ↦
          if h1 : i.val < nE then x.val.nil.edge (eEquiv ⟨i.val, h1⟩)
          else if h2 : i.val < nE + nV then x.val.nil.vert (vEquiv ⟨i.val - nE, by omega⟩)
          else x.val.tor.vert ⟨i.val - nE - nV, by omega⟩
        left_inv := fun c ↦ funext fun i ↦ by
          by_cases h1 : i.val < nE
          · simp [h1, i.isLt]
          · by_cases h2 : i.val < nE + nV
            · simp [h1, h2, show nE + (i.val - nE) = i.val by omega, i.isLt]
            · simp [h1, h2, show nE + nV + (i.val - nE - nV) = i.val by omega, i.isLt]
        right_inv := fun x ↦ Subtype.ext (GGISolvable.ext
          (DaniMainkar.ext
            (funext fun v ↦ by
              by_cases h : nE + (vEquiv.symm v).val < m
              · simp [h, show ¬(nE + (vEquiv.symm v).val < nE) by omega,
                  show nE + (vEquiv.symm v).val < nE + nV by omega]
              · simp [h]
                simpa using (x.property.2.1 (vEquiv.symm v) (not_lt.mp h)).symm)
            (funext fun e ↦ by
              by_cases h : (eEquiv.symm e).val < m
              · simp [h, (eEquiv.symm e).isLt]
              · simp [h]
                simpa using (x.property.1 (eEquiv.symm e) (not_lt.mp h)).symm))
          (DaniMainkar.ext
            (funext fun r ↦ by
              by_cases h : nE + nV + r.val < m
              · simp only [h, show ¬(nE + nV + r.val < nE) by omega,
                  show ¬(nE + nV + r.val < nE + nV) by omega, ↓reduceDIte]
                exact congrArg x.val.tor.vert (Fin.ext (by dsimp only; omega))
              · simp only [h, ↓reduceDIte]; exact (x.property.2.2 r (not_lt.mp h)).symm)
            (funext fun e ↦ e.property.2.elim)))
        map_add' := fun a b ↦ Subtype.ext (GGISolvable.ext
          (DaniMainkar.ext
            (funext fun v ↦ by
              change (if h : nE + (vEquiv.symm v).val < m then a _ + b _ else 0) =
                (if h : nE + (vEquiv.symm v).val < m then a _ else 0) +
                (if h : nE + (vEquiv.symm v).val < m then b _ else 0)
              split_ifs <;> simp)
            (funext fun e ↦ by
              change (if h : (eEquiv.symm e).val < m then a _ + b _ else 0) =
                (if h : (eEquiv.symm e).val < m then a _ else 0) +
                (if h : (eEquiv.symm e).val < m then b _ else 0)
              split_ifs <;> simp))
          (DaniMainkar.ext
            (funext fun r ↦ by
              change (if h : nE + nV + r.val < m then a _ + b _ else 0) =
                (if h : nE + nV + r.val < m then a _ else 0) +
                (if h : nE + nV + r.val < m then b _ else 0)
              split_ifs <;> simp)
            (funext fun e ↦ e.property.2.elim)))
        map_smul' := fun r a ↦ Subtype.ext (GGISolvable.ext
          (DaniMainkar.ext
            (funext fun v ↦ by
              change (if h : nE + (vEquiv.symm v).val < m then r * a _ else 0) =
                r * (if h : nE + (vEquiv.symm v).val < m then a _ else 0)
              split_ifs <;> simp)
            (funext fun e ↦ by
              change (if h : (eEquiv.symm e).val < m then r * a _ else 0) =
                r * (if h : (eEquiv.symm e).val < m then a _ else 0)
              split_ifs <;> simp))
          (DaniMainkar.ext
            (funext fun j ↦ by
              change (if h : nE + nV + j.val < m then r * a _ else 0) =
                r * (if h : nE + nV + j.val < m then a _ else 0)
              split_ifs <;> simp)
            (funext fun e ↦ e.property.2.elim))) }
    rw [← idxEquiv.finrank_eq, Module.finrank_pi k, Fintype.card_fin]
  refine ⟨total, fun i ↦ idealAt i.val, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hx
      refine GGISolvable.ext (DaniMainkar.ext ?_ ?_) (DaniMainkar.ext ?_ ?_)
      · funext v; simpa using hx.2.1 (vEquiv.symm v) (Nat.zero_le _)
      · funext e; simpa using hx.1 (eEquiv.symm e) (Nat.zero_le _)
      · funext r; exact hx.2.2 r (Nat.zero_le _)
      · funext e; exact e.property.2.elim
    · rintro rfl; exact (idealAt 0).zero_mem
  · ext x
    simp only [LieSubmodule.mem_top, iff_true]
    exact ⟨fun j hj ↦ absurd j.isLt (by omega),
           fun j hj ↦ absurd j.isLt (by omega),
           fun j hj ↦ absurd j.isLt (by omega)⟩
  · intro i j hij x hx
    exact ⟨fun r hr ↦ hx.1 r (le_trans hij hr),
           fun r hr ↦ hx.2.1 r (le_trans hij hr),
           fun r hr ↦ hx.2.2 r (le_trans hij hr)⟩
  · intro i
    change Module.finrank k (idealAt (i.val + 1)) = Module.finrank k (idealAt i.val) + 1
    rw [hdim (i.val + 1) i.isLt, hdim i.val (le_of_lt i.isLt)]

end CompleteSolvability

/-! ### 3. Star graph Stirling asymptotic (ABGGLP 2025, Section 4) -/

section StarAsymptotic

/-- **ABGGLP (2025), Section 4 Stirling asymptotic**: for the star graph `S_n = K_{1,n}`,
the total Betti number `b(S_n, 1) = C(2n + 2, n + 1)` satisfies
`b(S_n, 1) / (4^(n + 1) / √(π n)) → 1` as `n → ∞`. -/
theorem totalBetti_starGraph_asymptotic :
    Tendsto (fun n : ℕ ↦
      (((poincarePoly ℚ (starGraph n)).eval 1 : ℕ) : ℝ) /
        ((4 : ℝ) ^ (n + 1) / Real.sqrt (Real.pi * (n : ℝ))))
      atTop (nhds 1) := by
  have hchoose : ∀ n : ℕ, (poincarePoly ℚ (starGraph n)).eval 1 = (2 * (n + 1)).choose (n + 1) := by
    intro n
    rw [totalBetti_starGraph]
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1]
    have hsym := Nat.choose_succ_succ (2 * n + 1) n
    have heq : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
      have := Nat.choose_symm (by omega : n ≤ 2 * n + 1)
      rw [show 2 * n + 1 - n = n + 1 by omega] at this
      exact this
    rw [hsym, heq]; ring
  have hstirl : ∀ m : ℕ, 0 < m →
      (((2 * m).choose m : ℕ) : ℝ) / ((4 : ℝ) ^ m / Real.sqrt (Real.pi * (m : ℝ))) =
        (Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2) * Real.sqrt Real.pi := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hch : (((2 * m).choose m : ℕ) : ℝ) =
        ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      rw [show 2 * m - m = m by omega] at h
      have hr : (((2 * m).choose m : ℕ) : ℝ) * (m.factorial : ℝ) ^ 2 =
          ((2 * m).factorial : ℝ) := by
        exact_mod_cast (by linarith [h] : (2 * m).choose m * m.factorial ^ 2 = (2 * m).factorial)
      exact eq_div_of_mul_eq (pow_ne_zero 2 hfac_pos.ne') hr
    rw [hch]
    unfold Stirling.stirlingSeq
    have hpow : (2 * (m : ℝ) / Real.exp 1) ^ (2 * m) =
        (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
      rw [show (2 * (m : ℝ) / Real.exp 1) ^ (2 * m) =
            ((2 * (m : ℝ) / Real.exp 1) ^ 2) ^ m by rw [pow_mul],
          show (2 * (m : ℝ) / Real.exp 1) ^ 2 =
            4 * ((m : ℝ) / Real.exp 1) ^ 2 by ring,
          mul_pow, ← pow_mul, mul_comm 2 m, pow_mul]
    have hsqrt : Real.sqrt ((2 : ℝ) * (2 * (m : ℝ))) = 2 * Real.sqrt (m : ℝ) := by
      rw [show (2 : ℝ) * (2 * (m : ℝ)) = 2 ^ 2 * (m : ℝ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsqrt2 : (Real.sqrt (2 * (m : ℝ))) ^ 2 = 2 * (m : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hpi : Real.sqrt (Real.pi * (m : ℝ)) = Real.sqrt Real.pi * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul Real.pi_pos.le (m : ℝ)
    push_cast
    rw [hpow, hsqrt, hpi]
    have he1 : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2m : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [div_pow (m.factorial : ℝ), mul_pow (Real.sqrt (2 * (m : ℝ))), hsqrt2]
    field_simp
    rw [Real.sq_sqrt hm_pos.le]
  have hlim_seq : Tendsto (fun m : ℕ ↦
      (Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2) * Real.sqrt Real.pi)
      atTop (nhds 1) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m) tendsto_id)
    have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hlim : Tendsto (fun m : ℕ ↦
        (Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2) * Real.sqrt Real.pi)
        atTop (nhds ((Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2) * Real.sqrt Real.pi)) :=
      (h1.div h2 (pow_ne_zero 2 hsp)).mul_const (Real.sqrt Real.pi)
    have hval : (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2) * Real.sqrt Real.pi = 1 := by
      field_simp
    rwa [hval] at hlim
  have hlim_m : Tendsto (fun n : ℕ ↦
      (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) /
        ((4 : ℝ) ^ (n + 1) / Real.sqrt (Real.pi * ((n + 1 : ℕ) : ℝ))))
      atTop (nhds 1) := by
    refine (hlim_seq.comp (tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with n _
    exact (hstirl (n + 1) (Nat.succ_pos n)).symm
  have hratio : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
    have hinner : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n : ℝ) + 1) := by
        filter_upwards with n; push_cast; field_simp; ring
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hsub
      exact hsub.congr' (by filter_upwards [h] with n hn; exact hn.symm)
    simpa [Real.sqrt_one] using hinner.sqrt
  have hprod := hlim_m.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hchoose n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul Real.pi_pos.le (n : ℝ),
    Real.sqrt_mul Real.pi_pos.le ((n + 1 : ℕ) : ℝ)]
  have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsnp : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnp_pos).ne'
  field_simp

end StarAsymptotic

end DaniMainkar
