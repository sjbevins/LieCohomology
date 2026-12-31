/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.DisjointUnion
public import LieCohomology.DaniMainkar.Literature.GraphSolvableChain
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic

/-!
# Cohomology of Grantcharov–Grantcharov–Iliev solvable graph Lie algebras (ABGGLP 2025, §5)

Proves ABGGLP (2025) Theorem `isothm` and its Künneth dimension formula over any
characteristic-zero field `k₀ : Type` via a Cartan-magic weight-space contracting homotopy:

* `DaniMainkar.ceCohomologyGgiIsoProd`:
  `H^n(L(G, σ), k₀) ≅ H^n(L(G̃) × k₀^s, k₀)`.
* `DaniMainkar.ceCohomologyGgiIsoSumGraph` (ABGGLP 2025, Theorem `isothm`):
  `H^n(L(G, σ), k₀) ≅ H^n(L(G̃ + s K₁), k₀)`.
* `DaniMainkar.finrank_ceCohomology_ggi`:
  `dim H^n(L(G, σ), k₀) = ∑_{i=0}^n b_i(G̃) * C(s, n - i)` (note: ABGGLP eq. (48) has a harmless
  index typo `C(|Σ|, l)` in place of `C(|Σ|, n - l)`).
-/

@[expose] public section

namespace DaniMainkar

open CategoryTheory LieModule.Cohomology

section CohomologyIso

variable (k₀ : Type) [Field k₀] [CharZero k₀]

/-- Contravariant functoriality on `ceCochainComplex` with `TrivialLieModule` coefficients,
avoiding `LieRingModule.compLieHom` instance diamonds. -/
def trivialPullbackHom {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra k₀ L₁]
    [LieRing L₂] [LieAlgebra k₀ L₂] (f : L₁ →ₗ⁅k₀⁆ L₂) :
    ceCochainComplex k₀ L₂ (TrivialLieModule k₀ L₂ k₀) ⟶
      ceCochainComplex k₀ L₁ (TrivialLieModule k₀ L₁ k₀) where
  f n := ModuleCat.ofHom
    { toFun := fun α ↦ pullbackCochain f n α
      map_add' := fun α β ↦ pullbackCochain_add f n α β
      map_smul' := fun r α ↦ pullbackCochain_smul f n r α }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [ceCochainComplex_d, ceCochainComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun α ↦ ?_
    apply AlternatingMap.ext; intro v
    cases i with
    | zero =>
      let α' : cochain k₀ L₂ (TrivialLieModule k₀ L₂ k₀) 0 := α
      change ceDifferential k₀ L₁ (TrivialLieModule k₀ L₁ k₀) 0 (pullbackCochain f 0 α') v =
        (ceDifferential k₀ L₂ (TrivialLieModule k₀ L₂ k₀) 0 α') (f.toLinearMap ∘ v)
      rw [ceDifferential_zero_apply, ceDifferential_zero_apply,
        trivial_lie_zero, trivial_lie_zero]
      rfl
    | succ m =>
      let α' : cochain k₀ L₂ (TrivialLieModule k₀ L₂ k₀) (m + 1) := α
      change ceDifferential k₀ L₁ (TrivialLieModule k₀ L₁ k₀) (m + 1)
          (pullbackCochain f (m + 1) α') v =
        (ceDifferential k₀ L₂ (TrivialLieModule k₀ L₂ k₀) (m + 1) α') (f.toLinearMap ∘ v)
      rw [ceDifferential_succ_apply_of_isTrivial, ceDifferential_succ_apply_of_isTrivial]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          α' (f.toLinearMap ∘ Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
            (removeTwo p.val.1 p.val.2 p.property v)) =
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          α' (Matrix.vecCons ⁅f (v p.val.1), f (v p.val.2)⁆
            (removeTwo p.val.1 p.val.2 p.property (f ∘ v)))
      congr 2; funext k
      cases k using Fin.cases with
      | zero => exact f.map_lie (v p.val.1) (v p.val.2)
      | succ _ => rfl

section CompHelpers

variable {k₀ : Type} [Field k₀] {V : Type} [LinearOrder V]
variable {G : SimpleGraph V} {s : ℕ} {σ : Fin s → Finset V}

private lemma ggi_neg_nil (x : GGISolvable k₀ G σ) : (-x).nil = -x.nil := rfl
private lemma ggi_neg_tor (x : GGISolvable k₀ G σ) : (-x).tor = -x.tor := rfl
private lemma dm_neg_vert (x : DaniMainkar k₀ G) (u : V) : (-x).vert u = -x.vert u := rfl
private lemma dm_neg_edge (x : DaniMainkar k₀ G) (e : OrderedEdge G) :
    (-x).edge e = -x.edge e := rfl
private lemma dm_smul_vert (r : k₀) (x : DaniMainkar k₀ G) (u : V) :
    (r • x).vert u = r * x.vert u := rfl
private lemma dm_smul_edge (r : k₀) (x : DaniMainkar k₀ G) (e : OrderedEdge G) :
    (r • x).edge e = r * x.edge e := rfl
private lemma dm_zero_vert (u : V) : (0 : DaniMainkar k₀ G).vert u = 0 := rfl
private lemma dm_zero_edge (e : OrderedEdge G) : (0 : DaniMainkar k₀ G).edge e = 0 := rfl
private lemma sum_dm_vert {α : Type} (t : Finset α) (f : α → DaniMainkar k₀ G) (u : V) :
    (∑ r ∈ t, f r).vert u = ∑ r ∈ t, (f r).vert u := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons a _ _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).vert u + ·) ih
private lemma sum_dm_edge {α : Type} (t : Finset α) (f : α → DaniMainkar k₀ G) (e : OrderedEdge G) :
    (∑ r ∈ t, f r).edge e = ∑ r ∈ t, (f r).edge e := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons a _ _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).edge e + ·) ih
private lemma sum_ggi_tor_vert {α : Type} (t : Finset α) (f : α → GGISolvable k₀ G σ) (r : Fin s) :
    (∑ j ∈ t, f j).tor.vert r = ∑ j ∈ t, (f j).tor.vert r := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons a _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).tor.vert r + ·) ih
private lemma sum_ggi_nil_vert {α : Type} (t : Finset α) (f : α → GGISolvable k₀ G σ) (u : V) :
    (∑ j ∈ t, f j).nil.vert u = ∑ j ∈ t, (f j).nil.vert u := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons a _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).nil.vert u + ·) ih
private lemma sum_ggi_nil_edge {α : Type} (t : Finset α)
    (f : α → GGISolvable k₀ G σ) (ed : OrderedEdge G) :
    (∑ j ∈ t, f j).nil.edge ed = ∑ j ∈ t, (f j).nil.edge ed := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons a _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).nil.edge ed + ·) ih

end CompHelpers

variable {V : Type} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) {s : ℕ} (σ : Fin s → Finset V)

private abbrev GGICoeff := TrivialLieModule k₀ (GGISolvable k₀ G σ) k₀

/-- Index type for the canonical basis of `GGISolvable k₀ G σ`. -/
private abbrev GGIBasisIdx := (V ⊕ OrderedEdge G) ⊕ Fin s

/-- Canonical basis element of `GGISolvable k₀ G σ`. -/
private noncomputable def ggiGen (i : GGIBasisIdx G (s := s)) : GGISolvable k₀ G σ :=
  match i with
  | Sum.inl g => ⟨genElem k₀ G g, 0⟩
  | Sum.inr j =>
    ⟨0, { vert := fun r ↦ if r = j then 1 else 0
          edge := fun e ↦ e.property.2.elim }⟩

/-- Canonical `k₀`-basis of `GGISolvable k₀ G σ`. -/
private noncomputable def ggiBasis :
    Module.Basis (GGIBasisIdx G (s := s)) k₀ (GGISolvable k₀ G σ) := by
  classical
  let e : GGISolvable k₀ G σ ≃ₗ[k₀] (GGIBasisIdx G (s := s) → k₀) :=
    { toFun := fun x i ↦ match i with
        | Sum.inl (Sum.inl v) => x.nil.vert v
        | Sum.inl (Sum.inr ed) => x.nil.edge ed
        | Sum.inr j => x.tor.vert j
      invFun := fun f ↦
        ⟨{ vert := fun v ↦ f (Sum.inl (Sum.inl v))
           edge := fun ed ↦ f (Sum.inl (Sum.inr ed)) },
         { vert := fun j ↦ f (Sum.inr j)
           edge := fun ed ↦ ed.property.2.elim }⟩
      left_inv := fun _ ↦ GGISolvable.ext
        (DaniMainkar.ext rfl rfl)
        (DaniMainkar.ext rfl (funext fun ed ↦ ed.property.2.elim))
      right_inv := fun _ ↦ funext fun i ↦ by rcases i with (_ | _) | _ <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by rcases i with (_ | _) | _ <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by rcases i with (_ | _) | _ <;> rfl }
  exact Module.Basis.ofRepr (e.trans (Finsupp.linearEquivFunOnFinite k₀ k₀ _).symm)

omit [CharZero k₀] in
private lemma ggiBasis_apply (i : GGIBasisIdx G (s := s)) :
    ggiBasis k₀ G σ i = ggiGen k₀ G σ i := by
  classical
  apply GGISolvable.ext
  · apply DaniMainkar.ext
    · funext v; rcases i with (u | ed) | j
      · simp [ggiBasis, ggiGen, genElem, Pi.single_apply, eq_comm]
      · simp [ggiBasis, ggiGen, genElem, Pi.single_apply]
      · simp [ggiBasis, ggiGen, Pi.single_apply]
    · funext ed; rcases i with (u | ed') | j
      · simp [ggiBasis, ggiGen, genElem, Pi.single_apply]
      · simp [ggiBasis, ggiGen, genElem, Pi.single_apply, eq_comm]
      · simp [ggiBasis, ggiGen, Pi.single_apply]
  · apply DaniMainkar.ext
    · funext r; rcases i with (u | ed) | j
      · simp [ggiBasis, ggiGen, Pi.single_apply]
      · simp [ggiBasis, ggiGen, Pi.single_apply]
      · simp [ggiBasis, ggiGen, Pi.single_apply, eq_comm]
    · funext ed; exact ed.property.2.elim

/-- Nonnegative integer torus weight of a basis element of `GGISolvable k₀ G σ`. -/
private def ggiGenWt (i : GGIBasisIdx G (s := s)) : ℕ :=
  match i with
  | Sum.inl (Sum.inl v) => (Finset.univ.filter fun j : Fin s ↦ v ∈ σ j).card
  | Sum.inl (Sum.inr e) =>
    (Finset.univ.filter fun j : Fin s ↦ e.val.1 ∈ σ j).card +
    (Finset.univ.filter fun j : Fin s ↦ e.val.2 ∈ σ j).card
  | Sum.inr _ => 0

omit [Fintype V] in
private lemma ggiGenWt_le_two_mul (i : GGIBasisIdx G (s := s)) :
    ggiGenWt G σ i ≤ 2 * s := by
  have hv : ∀ v : V, (Finset.univ.filter fun j : Fin s ↦ v ∈ σ j).card ≤ s := fun v ↦
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  rcases i with (v | e) | _
  · have := hv v; dsimp [ggiGenWt]; omega
  · have := hv e.val.1; have := hv e.val.2; dsimp [ggiGenWt]; omega
  · dsimp [ggiGenWt]; omega

private lemma ggiGenWt_eq_zero_iff (i : GGIBasisIdx G (s := s)) :
    ggiGenWt G σ i = 0 ↔
      match i with
      | Sum.inl (Sum.inl v) => v ∈ residualVerts σ
      | Sum.inl (Sum.inr e) => e.val.1 ∈ residualVerts σ ∧ e.val.2 ∈ residualVerts σ
      | Sum.inr _ => True := by
  have hv : ∀ v : V, (Finset.univ.filter fun j : Fin s ↦ v ∈ σ j).card = 0 ↔
      v ∈ residualVerts σ := fun v ↦ by
    simp [residualVerts, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rcases i with (v | e) | _
  · exact hv v
  · dsimp [ggiGenWt]; rw [Nat.add_eq_zero_iff, hv, hv]
  · simp [ggiGenWt]

/-- Sum of torus basis elements `∑_k e_k`, acting semisimply with eigenvalue `-ggiGenWt`. -/
private def torusSum : GGISolvable k₀ G σ :=
  ⟨0, { vert := fun _ ↦ 1, edge := fun e ↦ e.property.2.elim }⟩

private lemma bracket_torusSum_basis (i : GGIBasisIdx G (s := s)) :
    ⁅torusSum k₀ G σ, ggiBasis k₀ G σ i⁆ =
      -((ggiGenWt G σ i : k₀)) • ggiBasis k₀ G σ i := by
  classical
  rw [ggiBasis_apply]
  apply GGISolvable.ext
  · rcases i with (v | e) | j
    · apply DaniMainkar.ext
      · funext u
        simp only [ggi_bracket_def, torusSum, ggiGen, ggiGenWt, zero_lie, zero_add, map_zero,
          smul_zero, zero_sub, neg_smul, ggi_neg_nil, ggi_smul_nil, dm_neg_vert, dm_smul_vert,
          one_smul, sum_dm_vert, diagDeriv, LinearMap.coe_mk, AddHom.coe_mk, genElem]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        by_cases huv : u = v <;> simp [huv, vertGen, Finset.sum_boole]
      · funext ed; simp [ggi_bracket_def, torusSum, ggiGen, ggiGenWt, ggi_neg_nil, ggi_smul_nil,
          dm_neg_edge, dm_smul_edge, sum_dm_edge, diagDeriv, genElem, vertGen]
    · apply DaniMainkar.ext
      · funext u; simp [ggi_bracket_def, torusSum, ggiGen, ggiGenWt, ggi_smul_nil,
          dm_neg_vert, dm_smul_vert, sum_dm_vert, diagDeriv, genElem, edgeGen]
      · funext ed
        simp only [ggi_bracket_def, torusSum, ggiGen, ggiGenWt, zero_lie, zero_add, map_zero,
          smul_zero, zero_sub, neg_smul, ggi_neg_nil, ggi_smul_nil, dm_neg_edge, dm_smul_edge,
          one_smul, sum_dm_edge, diagDeriv, LinearMap.coe_mk, AddHom.coe_mk, genElem]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        by_cases heq : ed = e <;> simp [heq, edgeGen, Finset.sum_add_distrib, Finset.sum_boole]
    · apply DaniMainkar.ext <;> funext _ <;>
        simp [ggi_bracket_def, torusSum, ggiGen, ggiGenWt, dm_zero_vert, dm_zero_edge]
  · apply DaniMainkar.ext
    · funext r
      rcases i with (v | e) | j <;>
        simp [ggi_bracket_def, ggiGen, ggiGenWt, ggi_neg_tor, ggi_smul_tor, dm_zero_vert]
    · funext ed; exact ed.property.2.elim

/-- Projection of `GGISolvable k₀ G σ` onto its weight-0 subalgebra
`ggiRestrIncl ∘ ggiRestrProj`. -/
private noncomputable def ggiWtZeroEndo :
    GGISolvable k₀ G σ →ₗ⁅k₀⁆ GGISolvable k₀ G σ :=
  (ggiRestrIncl (R := k₀) G σ).comp (ggiRestrProj (R := k₀) G σ)

omit [CharZero k₀] in
private lemma ggiWtZeroEndo_basis (i : GGIBasisIdx G (s := s)) :
    ggiWtZeroEndo k₀ G σ (ggiBasis k₀ G σ i) =
      if ggiGenWt G σ i = 0 then ggiBasis k₀ G σ i else 0 := by
  classical
  rw [ggiBasis_apply]
  simp only [ggiGenWt_eq_zero_iff]
  rcases i with (v | e) | j
  · apply GGISolvable.ext _ (by
      apply DaniMainkar.ext
      · funext r; by_cases hv : v ∈ residualVerts σ <;>
          simp [hv, ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen]
      · funext ed; exact ed.property.2.elim)
    apply DaniMainkar.ext
    · funext u; by_cases huv : u = v <;> by_cases hv : v ∈ residualVerts σ <;>
        simp [huv, hv, ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen, genElem, vertGen]
    · funext ed; by_cases hv : v ∈ residualVerts σ <;>
        simp [hv, ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen, genElem]
  · apply GGISolvable.ext _ (by
      apply DaniMainkar.ext
      · funext r; by_cases he : e.val.1 ∈ residualVerts σ ∧ e.val.2 ∈ residualVerts σ <;>
          simp [he, ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen]
      · funext ed; exact ed.property.2.elim)
    apply DaniMainkar.ext
    · funext u; by_cases he : e.val.1 ∈ residualVerts σ ∧ e.val.2 ∈ residualVerts σ <;>
        simp [he, ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen, genElem]
    · funext ed; by_cases hde : ed = e <;>
        by_cases he : e.val.1 ∈ residualVerts σ ∧ e.val.2 ∈ residualVerts σ <;>
        simp [hde, he, ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen, genElem, edgeGen]
  · apply GGISolvable.ext
    · apply DaniMainkar.ext <;> funext _ <;>
        simp [ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen]
    · apply DaniMainkar.ext
      · funext r; simp [ggiWtZeroEndo, ggiRestrIncl, ggiRestrProj, ggiGen]
      · funext ed; exact ed.property.2.elim

omit [CharZero k₀] in
private lemma prod_repr_update {p : ℕ} [DecidableEq (Fin p)] (w : Fin p → GGISolvable k₀ G σ)
    (v : Fin p → GGIBasisIdx G (s := s)) (i : Fin p) (z : GGISolvable k₀ G σ) :
    ∏ r : Fin p, (ggiBasis k₀ G σ).repr (Function.update w i z r) (v r) =
      (ggiBasis k₀ G σ).repr z (v i) *
        ∏ r ∈ Finset.univ.erase i, (ggiBasis k₀ G σ).repr (w r) (v r) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun r hr ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])

open Classical in
/-- Weight-`m` multilinear projection on scalar cochains of `GGISolvable k₀ G σ`. -/
private noncomputable def wtProj (p m : ℕ) :
    cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p →ₗ[k₀]
      cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p where
  toFun α :=
    { toFun := fun w ↦ ∑ v : Fin p → GGIBasisIdx G (s := s),
        if ∑ r : Fin p, ggiGenWt G σ (v r) = m then
          (∏ r : Fin p, (ggiBasis k₀ G σ).repr (w r) (v r)) • α (ggiBasis k₀ G σ ∘ v)
        else 0
      map_update_add' := fun w i x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs
        · rw [← add_smul]; congr 1
          rw [prod_repr_update k₀ G σ w v i (x + y), prod_repr_update k₀ G σ w v i x,
            prod_repr_update k₀ G σ w v i y, map_add, add_apply, add_mul]
        · simp
      map_update_smul' := fun w i c x ↦ by
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs
        · rw [smul_smul]; congr 1
          rw [prod_repr_update k₀ G σ w v i (c • x), prod_repr_update k₀ G σ w v i x,
            map_smul, smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        · simp
      map_eq_zero_of_eq' := fun w a b hwa hab ↦ by
        let σab : Equiv.Perm (Fin p) := Equiv.swap a b
        let f : (Fin p → GGIBasisIdx G (s := s)) → GGICoeff k₀ G σ := fun v ↦
          if ∑ r : Fin p, ggiGenWt G σ (v r) = m then
            (∏ r : Fin p, (ggiBasis k₀ G σ).repr (w r) (v r)) • α (ggiBasis k₀ G σ ∘ v)
          else 0
        have hsum_eq : (∑ v, f v) = -(∑ v, f v) := by
          conv_lhs => rw [← Equiv.sum_comp (Equiv.arrowCongr σab (Equiv.refl _))]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hw_eq : ∑ r : Fin p, ggiGenWt G σ (v (σab.symm r)) =
              ∑ r : Fin p, ggiGenWt G σ (v r) :=
            Equiv.sum_comp σab.symm (fun r ↦ ggiGenWt G σ (v r))
          have hp_eq : ∏ r : Fin p, (ggiBasis k₀ G σ).repr (w r) (v (σab.symm r)) =
              ∏ r : Fin p, (ggiBasis k₀ G σ).repr (w r) (v r) := by
            rw [← Equiv.prod_comp σab (fun r ↦ (ggiBasis k₀ G σ).repr (w r) (v (σab.symm r)))]
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            simp only [Equiv.symm_apply_apply]
            have hwr : w (σab r) = w r := by
              by_cases ha : r = a
              · subst ha; simp [σab, Equiv.swap_apply_left, hwa]
              · by_cases hb : r = b
                · subst hb; simp [σab, Equiv.swap_apply_right, hwa]
                · simp [σab, Equiv.swap_apply_of_ne_of_ne ha hb]
            rw [hwr]
          have hα_eq : α (ggiBasis k₀ G σ ∘ (v ∘ σab.symm)) = -α (ggiBasis k₀ G σ ∘ v) := by
            have := α.map_swap (ggiBasis k₀ G σ ∘ v) hab
            simpa [σab, Function.comp_def, Equiv.symm_swap] using this
          dsimp only [f]
          change (if ∑ r, ggiGenWt G σ (v (σab.symm r)) = m then
              (∏ r, (ggiBasis k₀ G σ).repr (w r) (v (σab.symm r))) •
                α (ggiBasis k₀ G σ ∘ (v ∘ σab.symm)) else 0) = _
          rw [hw_eq, hp_eq, hα_eq]
          split_ifs <;> simp [smul_neg]
        have h2 : (2 : k₀) • (∑ v, f v) = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsum_eq
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero }
  map_add' α β := by
    ext w; simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp [smul_add]
  map_smul' r α := by
    ext w; simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply,
      Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun v _ ↦ by
      split_ifs
      · rw [smul_comm]
      · simp

private lemma wtProj_apply_basis (p m : ℕ)
    (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p)
    (v : Fin p → GGIBasisIdx G (s := s)) :
    wtProj k₀ G σ p m α (ggiBasis k₀ G σ ∘ v) =
      if ∑ r : Fin p, ggiGenWt G σ (v r) = m then α (ggiBasis k₀ G σ ∘ v) else 0 := by
  classical
  dsimp only [wtProj, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.coe_mk,
    MultilinearMap.coe_mk]
  rw [Finset.sum_eq_single v
    (fun v' _ hne ↦ by
      split_ifs
      · have hex : ∃ r : Fin p, v' r ≠ v r := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨r, hr⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (by
          simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hr]), zero_smul]
      · rfl)
    (fun h ↦ absurd (Finset.mem_univ v) h)]
  simp [Module.Basis.repr_self]

omit [CharZero k₀] in
private lemma cochain_ext_ggiBasis {p : ℕ}
    {α β : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p}
    (h : ∀ v : Fin p → GGIBasisIdx G (s := s),
      α (ggiBasis k₀ G σ ∘ v) = β (ggiBasis k₀ G σ ∘ v)) : α = β := by
  classical
  have expand : ∀ (f : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p)
      (w : Fin p → GGISolvable k₀ G σ),
      f w = ∑ v : Fin p → GGIBasisIdx G (s := s),
        (∏ r : Fin p, (ggiBasis k₀ G σ).repr (w r) (v r)) • f (ggiBasis k₀ G σ ∘ v) := by
    intro f w
    have hhw : w = fun r ↦ ∑ i : GGIBasisIdx G (s := s),
        (ggiBasis k₀ G σ).repr (w r) i • ggiBasis k₀ G σ i :=
      funext fun r ↦ ((ggiBasis k₀ G σ).sum_repr (w r)).symm
    conv_lhs => rw [hhw]
    change f.toMultilinearMap (fun r ↦ ∑ i ∈ (Finset.univ : Finset (GGIBasisIdx G (s := s))),
        (ggiBasis k₀ G σ).repr (w r) i • ggiBasis k₀ G σ i) = _
    rw [f.toMultilinearMap.map_sum_finset]
    rw [show (Fintype.piFinset fun _ : Fin p ↦ (Finset.univ : Finset (GGIBasisIdx G (s := s)))) =
      Finset.univ from by ext v; simp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact f.toMultilinearMap.map_smul_univ
      (fun r ↦ (ggiBasis k₀ G σ).repr (w r) (v r)) (fun r ↦ ggiBasis k₀ G σ (v r))
  ext w
  rw [expand α w, expand β w]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [h v]

private lemma sum_wtProj (p : ℕ) (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p) :
    ∑ m ∈ Finset.range (2 * s * p + 1), wtProj k₀ G σ p m α = α := by
  refine cochain_ext_ggiBasis k₀ G σ fun v ↦ ?_
  have hsum_apply : ∀ (t : Finset ℕ)
      (f : ℕ → cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p),
      (∑ m ∈ t, f m) (ggiBasis k₀ G σ ∘ v) = ∑ m ∈ t, f m (ggiBasis k₀ G σ ∘ v) := fun t f ↦ by
    induction t using Finset.cons_induction with
    | empty => rfl
    | cons a rest _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
  rw [hsum_apply]
  simp_rw [wtProj_apply_basis]
  have hle : ∑ r : Fin p, ggiGenWt G σ (v r) < 2 * s * p + 1 := by
    calc ∑ r : Fin p, ggiGenWt G σ (v r)
        ≤ ∑ _r : Fin p, 2 * s := Finset.sum_le_sum fun r _ ↦ ggiGenWt_le_two_mul G σ (v r)
      _ = 2 * s * p := by simp [mul_comm]
      _ < 2 * s * p + 1 := Nat.lt_succ_self _
  rw [Finset.sum_eq_single (∑ r : Fin p, ggiGenWt G σ (v r))
    (fun m _ hm ↦ ite_eq_right hm.symm)
    (fun h ↦ absurd (Finset.mem_range.mpr hle) h), ite_eq_left rfl]

private lemma wtProj_zero_eq (p : ℕ) (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p) :
    wtProj k₀ G σ p 0 α = pullbackCochain (ggiWtZeroEndo k₀ G σ) p α := by
  refine cochain_ext_ggiBasis k₀ G σ fun v ↦ ?_
  rw [wtProj_apply_basis, pullbackCochain_apply]
  change _ = α (fun r ↦ ggiWtZeroEndo k₀ G σ (ggiBasis k₀ G σ (v r)))
  simp_rw [ggiWtZeroEndo_basis]
  by_cases h0 : ∑ r : Fin p, ggiGenWt G σ (v r) = 0
  · rw [ite_eq_left h0]
    congr 1; funext r
    exact (ite_eq_left ((Finset.sum_eq_zero_iff.mp h0) r (Finset.mem_univ r))).symm
  · rw [ite_eq_right h0]
    have hex : ∃ r : Fin p, ggiGenWt G σ (v r) ≠ 0 := by
      by_contra hall; push Not at hall
      exact h0 (Finset.sum_eq_zero fun r _ ↦ hall r)
    obtain ⟨r, hr⟩ := hex
    exact (α.map_coord_zero r (ite_eq_right hr)).symm

private lemma lieDeriv_torusSum_wtProj (p m : ℕ)
    (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p) :
    lieDeriv (torusSum k₀ G σ) (wtProj k₀ G σ p m α) = (m : k₀) • wtProj k₀ G σ p m α := by
  refine cochain_ext_ggiBasis k₀ G σ fun v ↦ ?_
  simp only [lieDeriv_apply, smul_apply, trivial_lie_zero, zero_sub]
  have hterm : ∀ r : Fin p,
      wtProj k₀ G σ p m α
        (Function.update (ggiBasis k₀ G σ ∘ v) r ⁅torusSum k₀ G σ, ggiBasis k₀ G σ (v r)⁆) =
      -((ggiGenWt G σ (v r) : k₀) • wtProj k₀ G σ p m α (ggiBasis k₀ G σ ∘ v)) := fun r ↦ by
    rw [bracket_torusSum_basis k₀ G σ (v r), AlternatingMap.map_update_smul, neg_smul]
    exact congrArg (fun x ↦ -((ggiGenWt G σ (v r) : k₀) • x))
      (congrArg (wtProj k₀ G σ p m α) (Function.update_eq_self r _))
  have hsum :
      (∑ r : Fin p, wtProj k₀ G σ p m α
        (Function.update (ggiBasis k₀ G σ ∘ v) r ⁅torusSum k₀ G σ, (ggiBasis k₀ G σ ∘ v) r⁆)) =
      -((∑ r : Fin p, (ggiGenWt G σ (v r) : k₀)) • wtProj k₀ G σ p m α (ggiBasis k₀ G σ ∘ v)) := by
    calc _ = ∑ r : Fin p,
            -((ggiGenWt G σ (v r) : k₀) • wtProj k₀ G σ p m α (ggiBasis k₀ G σ ∘ v)) :=
          Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = -(∑ r : Fin p,
            (ggiGenWt G σ (v r) : k₀) • wtProj k₀ G σ p m α (ggiBasis k₀ G σ ∘ v)) :=
          Finset.sum_neg_distrib _
      _ = _ := by rw [Finset.sum_smul]
  rw [hsum, neg_neg, wtProj_apply_basis]
  by_cases hm : ∑ r : Fin p, ggiGenWt G σ (v r) = m
  · simp only [hm, ↓reduceIte]; rw [← Nat.cast_sum, hm]
  · simp only [hm, ↓reduceIte, smul_zero]

omit [CharZero k₀] in
private lemma ggi_bracket_vert_vert (u w : V) :
    ∃ (c : k₀) (idx : Option (GGIBasisIdx G (s := s))),
      ⁅ggiGen k₀ G σ (Sum.inl (Sum.inl u)), ggiGen k₀ G σ (Sum.inl (Sum.inl w))⁆ =
        (match idx with | some l => c • ggiBasis k₀ G σ l | none => 0) ∧
      (∀ l, idx = some l →
        ggiGenWt G σ l = ggiGenWt G σ (Sum.inl (Sum.inl u)) +
          ggiGenWt G σ (Sum.inl (Sum.inl w))) := by
  by_cases huw : u = w
  · subst huw; exact ⟨0, none, lie_self _, fun _ h ↦ by cases h⟩
  · by_cases hadj : G.Adj u w
    · by_cases hlt : u < w
      · refine ⟨1, some (Sum.inl (Sum.inr ⟨(u, w), hlt, hadj⟩)), ?_, fun l hl ↦ by cases hl; rfl⟩
        dsimp only; rw [ggiBasis_apply, one_smul]; apply GGISolvable.ext
        · apply DaniMainkar.ext
          · funext _; simp [ggi_bracket_def, ggiGen, genElem, vertGen, edgeGen]
          · funext ed
            simp only [ggi_bracket_def, ggiGen, genElem, dm_zero_vert, zero_smul, sub_self,
              Finset.sum_const_zero, add_zero, bracket_edge, vertGen, edgeGen, Pi.single_apply]
            by_cases he : ed = ⟨(u, w), hlt, hadj⟩
            · subst he; simp [ne_of_lt hlt, ne_of_gt hlt]
            · have hne : ¬(ed.val.1 = u ∧ ed.val.2 = w) := fun ⟨h1, h2⟩ ↦
                he (Subtype.ext (Prod.ext h1 h2))
              have hne' : ¬(ed.val.2 = u ∧ ed.val.1 = w) := fun ⟨h1, h2⟩ ↦
                lt_asymm (h1 ▸ h2 ▸ ed.property.1) hlt
              simp only [he, ↓reduceIte]
              by_cases h1 : ed.val.1 = u <;> by_cases h2 : ed.val.2 = w <;>
                by_cases h3 : ed.val.1 = w <;> by_cases h4 : ed.val.2 = u <;> simp_all
        · rfl
      · have hlt' : w < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm huw)
        refine ⟨-1, some (Sum.inl (Sum.inr ⟨(w, u), hlt', hadj.symm⟩)), ?_,
          fun l hl ↦ by cases hl; dsimp [ggiGenWt]; omega⟩
        dsimp only; rw [ggiBasis_apply, neg_one_smul]; apply GGISolvable.ext
        · apply DaniMainkar.ext
          · funext _
            simp [ggi_bracket_def, ggiGen, genElem, vertGen, edgeGen, ggi_neg_nil, dm_neg_vert]
          · funext ed
            simp only [ggi_bracket_def, ggiGen, genElem, dm_zero_vert, zero_smul, sub_self,
              Finset.sum_const_zero, add_zero, ggi_neg_nil, dm_neg_edge, bracket_edge,
              vertGen, edgeGen, Pi.single_apply]
            by_cases he : ed = ⟨(w, u), hlt', hadj.symm⟩
            · subst he; simp [ne_of_lt hlt', ne_of_gt hlt']
            · have hne : ¬(ed.val.1 = w ∧ ed.val.2 = u) := fun ⟨h1, h2⟩ ↦
                he (Subtype.ext (Prod.ext h1 h2))
              have hne' : ¬(ed.val.2 = w ∧ ed.val.1 = u) := fun ⟨h1, h2⟩ ↦
                lt_asymm (h1 ▸ h2 ▸ ed.property.1) hlt'
              simp only [he, ↓reduceIte, neg_zero]
              by_cases h1 : ed.val.1 = u <;> by_cases h2 : ed.val.2 = w <;>
                by_cases h3 : ed.val.1 = w <;> by_cases h4 : ed.val.2 = u <;> simp_all
        · simp [ggi_bracket_def, ggiGen, ggi_neg_tor]
    · refine ⟨0, none, ?_, fun _ h ↦ by cases h⟩
      dsimp only; apply GGISolvable.ext
      · apply DaniMainkar.ext
        · funext _; simp [ggi_bracket_def, ggiGen, genElem, vertGen]
        · funext ed
          simp only [ggi_bracket_def, ggiGen, genElem, ggi_zero_nil, dm_zero_edge,
            dm_zero_vert, zero_smul, sub_self, Finset.sum_const_zero, add_zero,
            bracket_edge, vertGen, Pi.single_apply]
          by_cases h1 : ed.val.1 = u ∧ ed.val.2 = w
          · exact absurd (h1.1 ▸ h1.2 ▸ ed.property.2) hadj
          · by_cases h2 : ed.val.1 = w ∧ ed.val.2 = u
            · exact absurd (h2.1 ▸ h2.2 ▸ ed.property.2.symm) hadj
            · by_cases ha : ed.val.1 = u <;> by_cases hb : ed.val.2 = w <;>
                by_cases hc : ed.val.1 = w <;> by_cases hd : ed.val.2 = u <;> simp_all
      · rfl

omit [CharZero k₀] in
private lemma ggi_bracket_vert_tor (u : V) (b : Fin s) :
    ∃ (c : k₀) (idx : Option (GGIBasisIdx G (s := s))),
      ⁅ggiGen k₀ G σ (Sum.inl (Sum.inl u)), ggiGen k₀ G σ (Sum.inr b)⁆ =
        (match idx with | some l => c • ggiBasis k₀ G σ l | none => 0) ∧
      (∀ l, idx = some l →
        ggiGenWt G σ l = ggiGenWt G σ (Sum.inl (Sum.inl u)) + ggiGenWt G σ (Sum.inr b)) := by
  by_cases hub : u ∈ σ b
  · refine ⟨1, some (Sum.inl (Sum.inl u)), ?_, fun l hl ↦ by cases hl; simp [ggiGenWt]⟩
    dsimp only; rw [ggiBasis_apply, one_smul]; apply GGISolvable.ext
    · apply DaniMainkar.ext
      · funext x
        simp only [ggi_bracket_def, ggiGen, lie_zero, zero_add, dm_zero_vert, genElem, map_zero,
          smul_zero, sub_zero, sum_dm_vert, dm_smul_vert, diagDeriv, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [Finset.sum_eq_single b (fun _ _ hr ↦ by simp [hr]) (by simp)]
        by_cases hxu : x = u <;> simp [hxu, hub, vertGen]
      · funext ed; simp [ggi_bracket_def, ggiGen, genElem, diagDeriv, vertGen]
    · simp [ggi_bracket_def, ggiGen]
  · refine ⟨0, none, ?_, fun _ h ↦ by cases h⟩
    dsimp only; apply GGISolvable.ext
    · apply DaniMainkar.ext
      · funext x
        simp only [ggi_bracket_def, ggiGen, lie_zero, zero_add, dm_zero_vert, ggi_zero_nil,
          map_zero, smul_zero, sub_zero, sum_dm_vert, dm_smul_vert, diagDeriv, LinearMap.coe_mk,
          AddHom.coe_mk, genElem]
        rw [Finset.sum_eq_single b (fun _ _ hr ↦ by simp [hr]) (by simp)]
        by_cases hxu : x = u <;> simp [hxu, hub, vertGen]
      · funext ed; simp [ggi_bracket_def, ggiGen, diagDeriv, genElem, vertGen]
    · rfl

omit [CharZero k₀] in
private lemma ggi_bracket_edge_tor (e : OrderedEdge G) (b : Fin s) :
    ∃ (c : k₀) (idx : Option (GGIBasisIdx G (s := s))),
      ⁅ggiGen k₀ G σ (Sum.inl (Sum.inr e)), ggiGen k₀ G σ (Sum.inr b)⁆ =
        (match idx with | some l => c • ggiBasis k₀ G σ l | none => 0) ∧
      (∀ l, idx = some l →
        ggiGenWt G σ l = ggiGenWt G σ (Sum.inl (Sum.inr e)) + ggiGenWt G σ (Sum.inr b)) := by
  refine ⟨(if e.val.1 ∈ σ b then (1 : k₀) else 0) + (if e.val.2 ∈ σ b then 1 else 0),
    some (Sum.inl (Sum.inr e)), ?_, fun l hl ↦ by cases hl; simp [ggiGenWt]⟩
  dsimp only; rw [ggiBasis_apply]; apply GGISolvable.ext
  · apply DaniMainkar.ext
    · funext x
      simp only [ggi_bracket_def, ggiGen, lie_zero, zero_add, dm_zero_vert, ggi_smul_nil,
        dm_smul_vert, map_zero, smul_zero, sub_zero, sum_dm_vert, diagDeriv, LinearMap.coe_mk,
        AddHom.coe_mk, genElem, edgeGen]
      simp
    · funext ed
      simp only [ggi_bracket_def, ggiGen, lie_zero, zero_add, ggi_smul_nil, dm_smul_edge,
        map_zero, smul_zero, sub_zero, sum_dm_edge, diagDeriv, LinearMap.coe_mk, AddHom.coe_mk,
        genElem]
      rw [Finset.sum_eq_single b (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
      by_cases heq : ed = e <;> simp [heq, edgeGen]
  · simp [ggi_bracket_def, ggiGen]

omit [CharZero k₀] in
private lemma ggi_bracket_basis_wt (i j : GGIBasisIdx G (s := s)) :
    ∃ (c : k₀) (idx : Option (GGIBasisIdx G (s := s))),
      ⁅ggiBasis k₀ G σ i, ggiBasis k₀ G σ j⁆ =
        (match idx with | some l => c • ggiBasis k₀ G σ l | none => 0) ∧
      (∀ l, idx = some l → ggiGenWt G σ l = ggiGenWt G σ i + ggiGenWt G σ j) := by
  rw [ggiBasis_apply, ggiBasis_apply]
  rcases i with (u | e) | a <;> rcases j with (w | f) | b
  · exact ggi_bracket_vert_vert k₀ G σ u w
  · refine ⟨0, none, ?_, fun _ h ↦ by cases h⟩
    dsimp only; apply GGISolvable.ext
    · apply DaniMainkar.ext <;> funext _ <;>
        simp [ggi_bracket_def, ggiGen, genElem, vertGen, edgeGen]
    · rfl
  · exact ggi_bracket_vert_tor k₀ G σ u b
  · refine ⟨0, none, ?_, fun _ h ↦ by cases h⟩
    dsimp only; apply GGISolvable.ext
    · apply DaniMainkar.ext <;> funext _ <;>
        simp [ggi_bracket_def, ggiGen, genElem, vertGen, edgeGen]
    · rfl
  · refine ⟨0, none, ?_, fun _ h ↦ by cases h⟩
    dsimp only; apply GGISolvable.ext
    · apply DaniMainkar.ext <;> funext _ <;>
        simp [ggi_bracket_def, ggiGen, genElem, edgeGen]
    · rfl
  · exact ggi_bracket_edge_tor k₀ G σ e b
  · obtain ⟨c, idx, hbr, hwt⟩ := ggi_bracket_vert_tor k₀ G σ w a
    refine ⟨-c, idx, ?_, fun l hl ↦ by rw [hwt l hl, add_comm]⟩
    rw [← lie_skew, hbr]
    cases idx <;> simp [neg_smul]
  · obtain ⟨c, idx, hbr, hwt⟩ := ggi_bracket_edge_tor k₀ G σ f a
    refine ⟨-c, idx, ?_, fun l hl ↦ by rw [hwt l hl, add_comm]⟩
    rw [← lie_skew, hbr]
    cases idx <;> simp [neg_smul]
  · refine ⟨0, none, ?_, fun _ h ↦ by cases h⟩
    dsimp only; apply GGISolvable.ext
    · simp [ggi_bracket_def, ggiGen]
    · rfl

private lemma wtProj_ceDifferential (p m : ℕ)
    (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p) :
    wtProj k₀ G σ (p + 1) m
        (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p α) =
      ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p (wtProj k₀ G σ p m α) := by
  refine cochain_ext_ggiBasis k₀ G σ fun v ↦ ?_
  rw [wtProj_apply_basis]
  cases p with
  | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
  | succ q =>
    simp only [ceDifferential_succ_apply_of_isTrivial]
    have hterm_eq : ∀ (pr : { p : Fin (q + 2) × Fin (q + 2) // p.1 < p.2 }),
        wtProj k₀ G σ (q + 1) m α
          (Matrix.vecCons ⁅ggiBasis k₀ G σ (v pr.val.1), ggiBasis k₀ G σ (v pr.val.2)⁆
            (removeTwo pr.val.1 pr.val.2 pr.property (ggiBasis k₀ G σ ∘ v))) =
        if ∑ r : Fin (q + 2), ggiGenWt G σ (v r) = m then
          α (Matrix.vecCons ⁅ggiBasis k₀ G σ (v pr.val.1), ggiBasis k₀ G σ (v pr.val.2)⁆
            (removeTwo pr.val.1 pr.val.2 pr.property (ggiBasis k₀ G σ ∘ v)))
        else 0 := by
      intro ⟨⟨i, j⟩, hij⟩
      obtain ⟨c, idx, hbr, hwt⟩ := ggi_bracket_basis_wt k₀ G σ (v i) (v j)
      have hrem_eq : ∀ (l : GGIBasisIdx G (s := s)),
          Matrix.vecCons (ggiBasis k₀ G σ l)
            (removeTwo i j hij (ggiBasis k₀ G σ ∘ v)) =
          ggiBasis k₀ G σ ∘ Matrix.vecCons l (removeTwo i j hij v) := fun l ↦ by
        funext r; cases r using Fin.cases with
        | zero => rfl
        | succ t => simp [removeTwo, Fin.removeNth_apply]
      have hsum_rem : ∀ (l : GGIBasisIdx G (s := s)),
          ggiGenWt G σ l = ggiGenWt G σ (v i) + ggiGenWt G σ (v j) →
          ∑ r : Fin (q + 1), ggiGenWt G σ (Matrix.vecCons l (removeTwo i j hij v) r) =
            ∑ r : Fin (q + 2), ggiGenWt G σ (v r) := fun l hl ↦ by
        rw [Fin.sum_univ_succ, Matrix.cons_val_zero, hl]
        let i' : Fin (q + 1) := ⟨i.val, by have : i.val < j.val := hij; omega⟩
        have hisucc : j.succAbove i' = i := by
          apply Fin.ext
          rw [Fin.succAbove_of_castSucc_lt j i' (by
            change i.val < j.val; exact hij)]
          rfl
        have hsum_full := Fin.sum_univ_succAbove (fun r ↦ ggiGenWt G σ (v r)) j
        have hsum2 := Fin.sum_univ_succAbove
          (fun r : Fin (q + 1) ↦ ggiGenWt G σ (v (j.succAbove r))) i'
        rw [hisucc] at hsum2
        rw [hsum_full, hsum2]
        simp only [Matrix.cons_val_succ]
        have heq_t : ∑ r : Fin q, ggiGenWt G σ (removeTwo i j hij v r) =
            ∑ r : Fin q, ggiGenWt G σ (v (j.succAbove (i'.succAbove r))) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [heq_t]; ring
      cases idx with
      | none =>
        rw [hbr]
        dsimp only
        rw [AlternatingMap.map_coord_zero _ (0 : Fin (q + 1)) (by simp),
          AlternatingMap.map_coord_zero _ (0 : Fin (q + 1)) (by simp), ite_self]
      | some l =>
        rw [hbr]
        dsimp only
        have hmv : Matrix.vecCons (c • ggiBasis k₀ G σ l)
            (removeTwo i j hij (ggiBasis k₀ G σ ∘ v)) =
          Function.update (Matrix.vecCons (ggiBasis k₀ G σ l)
            (removeTwo i j hij (ggiBasis k₀ G σ ∘ v))) 0 (c • ggiBasis k₀ G σ l) := by
          funext r; cases r using Fin.cases <;> simp
        rw [hmv, AlternatingMap.map_update_smul, AlternatingMap.map_update_smul, hrem_eq l]
        have hupd0 : Function.update (ggiBasis k₀ G σ ∘ Matrix.vecCons l (removeTwo i j hij v))
            0 (ggiBasis k₀ G σ l) = ggiBasis k₀ G σ ∘ Matrix.vecCons l (removeTwo i j hij v) :=
          Function.update_eq_self 0 _
        rw [hupd0, wtProj_apply_basis, hsum_rem l (hwt l rfl)]
        split_ifs <;> simp
    have hsum_congr :
        (∑ p : { p : Fin (q + 2) × Fin (q + 2) // p.1 < p.2 },
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
            wtProj k₀ G σ (q + 1) m α
              (Matrix.vecCons ⁅(ggiBasis k₀ G σ ∘ v) p.val.1, (ggiBasis k₀ G σ ∘ v) p.val.2⁆
                (removeTwo p.val.1 p.val.2 p.property (ggiBasis k₀ G σ ∘ v)))) =
        ∑ p : { p : Fin (q + 2) × Fin (q + 2) // p.1 < p.2 },
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
            if ∑ r : Fin (q + 2), ggiGenWt G σ (v r) = m then
              α (Matrix.vecCons ⁅(ggiBasis k₀ G σ ∘ v) p.val.1, (ggiBasis k₀ G σ ∘ v) p.val.2⁆
                (removeTwo p.val.1 p.val.2 p.property (ggiBasis k₀ G σ ∘ v)))
            else 0 :=
      Finset.sum_congr rfl fun pr _ ↦ congrArg _ (hterm_eq pr)
    rw [hsum_congr]
    by_cases hm : ∑ r : Fin (q + 2), ggiGenWt G σ (v r) = m <;> simp [hm]

private lemma wtProj_interiorProduct (p m : ℕ)
    (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1)) :
    wtProj k₀ G σ p m (interiorProduct (torusSum k₀ G σ) α) =
      interiorProduct (torusSum k₀ G σ) (wtProj k₀ G σ (p + 1) m α) := by
  refine cochain_ext_ggiBasis k₀ G σ fun v ↦ ?_
  rw [wtProj_apply_basis, interiorProduct_apply, interiorProduct_apply]
  have ht : torusSum k₀ G σ = ∑ j : Fin s, ggiBasis k₀ G σ (Sum.inr j) := by
    apply GGISolvable.ext
    · apply DaniMainkar.ext
      · funext u; rw [sum_ggi_nil_vert]; simp [torusSum, ggiBasis_apply, ggiGen]
      · funext ed; rw [sum_ggi_nil_edge]; simp [torusSum, ggiBasis_apply, ggiGen]
    · apply DaniMainkar.ext
      · funext r; rw [sum_ggi_tor_vert]; simp [torusSum, ggiBasis_apply, ggiGen]
      · funext ed; exact ed.property.2.elim
  have hterm : ∀ (f : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1)),
      f (Matrix.vecCons (torusSum k₀ G σ) (ggiBasis k₀ G σ ∘ v)) =
        ∑ j : Fin s, f (ggiBasis k₀ G σ ∘ Matrix.vecCons (Sum.inr j) v) := fun f ↦ by
    have hupd : Matrix.vecCons (torusSum k₀ G σ) (ggiBasis k₀ G σ ∘ v) =
        Function.update (Matrix.vecCons 0 (ggiBasis k₀ G σ ∘ v)) 0 (torusSum k₀ G σ) := by
      funext r; cases r using Fin.cases <;> simp
    rw [hupd, ht, AlternatingMap.map_update_sum]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg f (by funext r; cases r using Fin.cases <;> simp)
  rw [hterm, hterm]
  simp_rw [wtProj_apply_basis, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hwt : ∀ j : Fin s, ggiGenWt G σ (Sum.inr j) + ∑ r : Fin p, ggiGenWt G σ (v r) =
      ∑ r : Fin p, ggiGenWt G σ (v r) := fun _ ↦ zero_add _
  simp only [hwt]
  split_ifs <;> simp

/-- The Cartan-magic contracting homotopy operator `K_p : C^{p+1}(L(G, σ)) → C^p(L(G, σ))`. -/
private noncomputable def ggiHomotopyOp (p : ℕ) :
    cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1) →ₗ[k₀]
      cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p :=
  ∑ m ∈ Finset.Ico 1 (2 * s * (p + 1) + 1),
    ((m : k₀)⁻¹) •
      (interiorProduct (R := k₀) (L := GGISolvable k₀ G σ) (M := GGICoeff k₀ G σ) (n := p)
        (torusSum k₀ G σ)).comp (wtProj k₀ G σ (p + 1) m)

private lemma ggiHomotopy_comm_zero
    (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) 0) :
    ggiHomotopyOp k₀ G σ 0 (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) 0 α) =
      α - pullbackCochain (ggiWtZeroEndo k₀ G σ) 0 α := by
  have hd0 : ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) 0 α = 0 := by
    ext v; simp [ceDifferential_zero_apply, trivial_lie_zero]
  have hsum := sum_wtProj k₀ G σ 0 α
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton] at hsum
  rw [hd0, map_zero, ← wtProj_zero_eq, hsum, sub_self]

private lemma ggiHomotopy_comm_succ (p : ℕ)
    (α : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1)) :
    ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p (ggiHomotopyOp k₀ G σ p α) +
      ggiHomotopyOp k₀ G σ (p + 1)
        (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1) α) =
    α - pullbackCochain (ggiWtZeroEndo k₀ G σ) (p + 1) α := by
  have h1 : ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p
        (ggiHomotopyOp k₀ G σ p α) =
      ∑ m ∈ Finset.Ico 1 (2 * s * (p + 1) + 1),
        ((m : k₀)⁻¹) • ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p
          (interiorProduct (torusSum k₀ G σ) (wtProj k₀ G σ (p + 1) m α)) := by
    simp [ggiHomotopyOp, map_sum, map_smul]
  have h2 : ggiHomotopyOp k₀ G σ (p + 1)
        (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1) α) =
      ∑ m ∈ Finset.Ico 1 (2 * s * (p + 2) + 1),
        ((m : k₀)⁻¹) • interiorProduct (torusSum k₀ G σ)
          (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1)
            (wtProj k₀ G σ (p + 1) m α)) := by
    simp only [ggiHomotopyOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [wtProj_ceDifferential]
  have hwt_hi : ∀ m, 2 * s * (p + 1) + 1 ≤ m → wtProj k₀ G σ (p + 1) m α = 0 := fun m hm ↦ by
    refine cochain_ext_ggiBasis k₀ G σ fun v ↦ ?_
    rw [wtProj_apply_basis, ite_eq_right (by
      have hle : ∑ r : Fin (p + 1), ggiGenWt G σ (v r) ≤ 2 * s * (p + 1) := by
        calc ∑ r : Fin (p + 1), ggiGenWt G σ (v r)
            ≤ ∑ _r : Fin (p + 1), 2 * s := Finset.sum_le_sum fun r _ ↦ ggiGenWt_le_two_mul G σ (v r)
          _ = 2 * s * (p + 1) := by simp [mul_comm]
      exact ne_of_lt (Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm)))]
    rfl
  have h2' : ggiHomotopyOp k₀ G σ (p + 1)
        (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1) α) =
      ∑ m ∈ Finset.Ico 1 (2 * s * (p + 1) + 1),
        ((m : k₀)⁻¹) • interiorProduct (torusSum k₀ G σ)
          (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1)
            (wtProj k₀ G σ (p + 1) m α)) := by
    rw [h2]; symm
    have hsub_r : 2 * s * (p + 1) + 1 ≤ 2 * s * (p + 2) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (2 * s) (Nat.succ_le_succ (Nat.le_succ p))) 1
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right hsub_r) fun m hm hnot ↦ ?_
    have hge : 2 * s * (p + 1) + 1 ≤ m := by
      simp only [Finset.mem_Ico] at hm hnot; omega
    rw [hwt_hi m hge, map_zero, map_zero, smul_zero]
  rw [h1, h2', ← Finset.sum_add_distrib]
  have hterm : ∀ m ∈ Finset.Ico 1 (2 * s * (p + 1) + 1),
      ((m : k₀)⁻¹) • ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p
          (interiorProduct (torusSum k₀ G σ) (wtProj k₀ G σ (p + 1) m α)) +
      ((m : k₀)⁻¹) • interiorProduct (torusSum k₀ G σ)
          (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1)
            (wtProj k₀ G σ (p + 1) m α)) =
      wtProj k₀ G σ (p + 1) m α := fun m hm ↦ by
    have hm_ne : (m : k₀) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Ico.mp hm).1; omega)
    have hcart :
        ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p
            (interiorProduct (torusSum k₀ G σ) (wtProj k₀ G σ (p + 1) m α)) +
          interiorProduct (torusSum k₀ G σ)
            (ceDifferential k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1)
              (wtProj k₀ G σ (p + 1) m α)) =
        (m : k₀) • wtProj k₀ G σ (p + 1) m α :=
      (add_comm _ _).trans
        ((interiorProduct_ceDifferential_succ k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) p
          (torusSum k₀ G σ) (wtProj k₀ G σ (p + 1) m α)).trans
          (lieDeriv_torusSum_wtProj k₀ G σ (p + 1) m α))
    rw [← smul_add, hcart, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  rw [Finset.sum_congr rfl hterm, ← wtProj_zero_eq]
  have hsplit : Finset.range (2 * s * (p + 1) + 1) =
      insert 0 (Finset.Ico 1 (2 * s * (p + 1) + 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have htot := sum_wtProj k₀ G σ (p + 1) α
  rw [hsplit, Finset.sum_insert (by simp)] at htot
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans htot)

lemma ggi_homology_comp_eq_id (n : ℕ) :
    HomologicalComplex.homologyMap
        (trivialPullbackHom k₀ (ggiRestrIncl (R := k₀) G σ)) n ≫
      HomologicalComplex.homologyMap
        (trivialPullbackHom k₀ (ggiRestrProj (R := k₀) G σ)) n = 𝟙 _ := by
  let pMap := trivialPullbackHom k₀ (ggiRestrIncl (R := k₀) G σ)
  let qMap := trivialPullbackHom k₀ (ggiRestrProj (R := k₀) G σ)
  let h : Homotopy
      (𝟙 (ceCochainComplex k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ))) (pMap ≫ qMap) :=
    { hom := fun i j ↦
        if hij : j + 1 = i then
          ((ceCochainComplex k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ)).XIsoOfEq hij.symm).hom ≫
            ModuleCat.ofHom (ggiHomotopyOp k₀ G σ j)
        else 0
      zero := fun i j hrel ↦ by
        have hne : j + 1 ≠ i := fun heq ↦ hrel heq
        simp [hne]
      comm := fun i ↦ by
        cases i with
        | zero =>
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by simp), prevD_eq_zero _ _ (by simp),
            ceCochainComplex_d]
          simp only [↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, CategoryTheory.Iso.refl_hom,
            add_zero, HomologicalComplex.id_f, HomologicalComplex.comp_f]
          refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
          let α' : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) 0 := α
          have hg := ggiHomotopy_comm_zero k₀ G σ α'
          change α' = ggiHomotopyOp k₀ G σ 0 (ceDifferential k₀ _ _ 0 α') +
            pullbackCochain (ggiWtZeroEndo k₀ G σ) 0 α'
          rw [hg]; abel
        | succ p =>
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (p + 1) (p + 2) by simp),
            prevD_eq _ (show (ComplexShape.up ℕ).Rel p (p + 1) by simp),
            ceCochainComplex_d, ceCochainComplex_d]
          simp only [↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, CategoryTheory.Iso.refl_hom,
            HomologicalComplex.id_f, HomologicalComplex.comp_f]
          refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
          let α' : cochain k₀ (GGISolvable k₀ G σ) (GGICoeff k₀ G σ) (p + 1) := α
          have hg := ggiHomotopy_comm_succ k₀ G σ p α'
          change α' = ggiHomotopyOp k₀ G σ (p + 1) (ceDifferential k₀ _ _ (p + 1) α') +
            ceDifferential k₀ _ _ p (ggiHomotopyOp k₀ G σ p α') +
            pullbackCochain (ggiWtZeroEndo k₀ G σ) (p + 1) α'
          rw [add_comm (ggiHomotopyOp k₀ G σ (p + 1) _), hg]; abel }
  change HomologicalComplex.homologyMap pMap n ≫ HomologicalComplex.homologyMap qMap n = 𝟙 _
  rw [← HomologicalComplex.homologyMap_comp, ← h.homologyMap_eq n,
    HomologicalComplex.homologyMap_id]

omit [CharZero k₀] in
lemma ggi_homology_comp_eq_id_other (n : ℕ) :
    HomologicalComplex.homologyMap
        (trivialPullbackHom k₀ (ggiRestrProj (R := k₀) G σ)) n ≫
      HomologicalComplex.homologyMap
        (trivialPullbackHom k₀ (ggiRestrIncl (R := k₀) G σ)) n = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_comp]
  have hpq : trivialPullbackHom k₀ (ggiRestrProj (R := k₀) G σ) ≫
      trivialPullbackHom k₀ (ggiRestrIncl (R := k₀) G σ) = 𝟙 _ := by
    apply HomologicalComplex.hom_ext; intro m
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
    apply AlternatingMap.ext; intro v
    let α' : cochain k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s)
      (TrivialLieModule k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s) k₀) m := α
    exact congrArg α' (funext fun r ↦ ggiRestrProj_comp_incl G σ (v r))
  rw [hpq, HomologicalComplex.homologyMap_id]

/-- **ABGGLP (2025), Theorem `isothm` (product form):**
Over any characteristic-zero field `k₀ : Type`, the Chevalley–Eilenberg cohomology of
`GGISolvable k₀ G σ` is isomorphic in every degree to `H^n(L(G̃) × k₀^s, k₀)`. -/
noncomputable def ceCohomologyGgiIsoProd (n : ℕ) :
    ceCohomology k₀ (GGISolvable k₀ G σ) (TrivialLieModule k₀ (GGISolvable k₀ G σ) k₀) n ≅
      ceCohomology k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s)
        (TrivialLieModule k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s) k₀) n :=
  { hom := HomologicalComplex.homologyMap
      (trivialPullbackHom k₀ (ggiRestrIncl (R := k₀) G σ)) n
    inv := HomologicalComplex.homologyMap
      (trivialPullbackHom k₀ (ggiRestrProj (R := k₀) G σ)) n
    hom_inv_id := ggi_homology_comp_eq_id k₀ G σ n
    inv_hom_id := ggi_homology_comp_eq_id_other k₀ G σ n }

/-- **ABGGLP (2025), Theorem `isothm`:**
`H^n(L(G, σ), k₀) ≅ H^n(L(G̃ + s K₁), k₀)` over any characteristic-zero field `k₀ : Type`. -/
noncomputable def ceCohomologyGgiIsoSumGraph (n : ℕ) :
    ceCohomology k₀ (GGISolvable k₀ G σ) (TrivialLieModule k₀ (GGISolvable k₀ G σ) k₀) n ≅
      ceCohomology k₀
        (DaniMainkar k₀ (sumGraph (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s))))
        (TrivialLieModule k₀
          (DaniMainkar k₀ (sumGraph (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s)))) k₀) n :=
  let e := daniMainkarProdEquivSum k₀ (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s))
  let iso :
      ceCochainComplex k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s)
        (TrivialLieModule k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s) k₀) ≅
      ceCochainComplex k₀
        (DaniMainkar k₀ (sumGraph (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s))))
        (TrivialLieModule k₀
          (DaniMainkar k₀ (sumGraph (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s)))) k₀) :=
    { hom := trivialPullbackHom k₀ e.symm.toLieHom
      inv := trivialPullbackHom k₀ e.toLieHom
      hom_inv_id := by
        apply HomologicalComplex.hom_ext; intro m
        refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
        apply AlternatingMap.ext; intro v
        let α' : cochain k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s)
          (TrivialLieModule k₀ (DaniMainkar k₀ (ggiResidualGraph G σ) × AbelianTorus k₀ s) k₀) m :=
          α
        exact congrArg α' (funext fun r ↦ e.symm_apply_apply (v r))
      inv_hom_id := by
        apply HomologicalComplex.hom_ext; intro m
        refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
        apply AlternatingMap.ext; intro v
        let α' : cochain k₀
          (DaniMainkar k₀ (sumGraph (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s))))
          (TrivialLieModule k₀
            (DaniMainkar k₀ (sumGraph (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s)))) k₀) m :=
          α
        exact congrArg α' (funext fun r ↦ e.apply_symm_apply (v r)) }
  (ceCohomologyGgiIsoProd k₀ G σ n) ≪≫ HomologicalComplex.homologyMapIso iso n

/-- Dimension formula for the cohomology of `GGISolvable k₀ G σ` via Künneth:
`dim H^n(L(G, σ), k₀) = ∑_{i=0}^n b_i(G̃) * C(s, n - i)`.
(Note: ABGGLP 2025, eq. (48) has a harmless index typo `C(|Σ|, l)` instead of `C(|Σ|, n - l)`.) -/
theorem finrank_ceCohomology_ggi (n : ℕ) :
    Module.finrank k₀
        (ceCohomology k₀ (GGISolvable k₀ G σ) (TrivialLieModule k₀ (GGISolvable k₀ G σ) k₀) n) =
      ∑ i ∈ Finset.range (n + 1),
        bettiNumber k₀ (ggiResidualGraph G σ) i * Nat.choose s (n - i) := by
  have heq :
      Module.finrank k₀
        (ceCohomology k₀ (GGISolvable k₀ G σ) (TrivialLieModule k₀ (GGISolvable k₀ G σ) k₀) n) =
      bettiNumber k₀ (sumGraph (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s))) n :=
    (ceCohomologyGgiIsoSumGraph k₀ G σ n).toLinearEquiv.finrank_eq
  rw [heq, bettiNumber_sumGraph k₀ (ggiResidualGraph G σ) (⊥ : SimpleGraph (Fin s)) n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bettiNumber_bot k₀ (V := Fin s) (n - i), Fintype.card_fin]

end CohomologyIso

end DaniMainkar
