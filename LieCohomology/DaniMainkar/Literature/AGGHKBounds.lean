/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.AGGHKBase
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CupProduct
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Upper bounds on independence numbers and abelian subalgebras (AGGHK 2026b)

Formalizes Proposition 20 and Theorem 27 (and its corollary) of Aldi, Gabrielsen, Grandini,
Harris, and Kelley (*J. Pure Appl. Algebra* **230**(7), 2026, 108169, `arXiv:2504.19836v2`)
over an arbitrary field `k` (including characteristic `2`):

* `DaniMainkar.wedgeProd`: determinant `r`-cochain `φ_0 ∧ … ∧ φ_{r-1}` of `r` linear functionals.
* `DaniMainkar.IsLieIndepTuple`: a tuple of `1`-forms on `L ⧸ [L, L]` whose wedge product is
  nonzero in basic cohomology `H_B^r(L)`.
* `DaniMainkar.lieIndepNum_eq_sup_indepTuple` (Proposition 20(1)).
* `DaniMainkar.finrank_abelianSubalgebra_le_lieIndepNum_add` (Proposition 20(2)).
* `DaniMainkar.lieIndepNum_sq_sub_le` & `DaniMainkar.lieIndepNum_real_upper_bound` (Theorem 27).
* `DaniMainkar.finrank_abelianSubalgebra_real_upper_bound` (Corollary 28).
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieModule.Cohomology LieCohomology.Compute

section AGGHKBounds

variable (k : Type u) [Field k] (L : Type u) [LieRing L] [LieAlgebra k L]
variable [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]

/-- The wedge product `φ_0 ∧ … ∧ φ_{r-1}` of `r` linear functionals, realized via the
determinant `(v ↦ det(φ j (v i)))`. -/
def wedgeProd {E : Type u} [AddCommGroup E] [Module k E] {r : ℕ}
    (φ : Fin r → (E →ₗ[k] k)) : E [⋀^Fin r]→ₗ[k] k :=
  (Matrix.detRowAlternating : (Fin r → k) [⋀^Fin r]→ₗ[k] k).compLinearMap
    { toFun := fun v j ↦ φ j v
      map_add' := fun _ _ ↦ by funext j; simp
      map_smul' := fun _ _ ↦ by funext j; simp }

/-- A tuple of `r` linear functionals on the abelianization `L ⧸ [L, L]` is *independent* if its
wedge product defines a nonzero basic cohomology class (AGGHK 2026b, Def. 19). -/
def IsLieIndepTuple {r : ℕ}
    (φ : Fin r → ((L ⧸ LieModule.lowerCentralSeries k L L 1) →ₗ[k] k)) : Prop :=
  abPullbackMap k L r (wedgeProd k φ) ≠ 0

/-- Every independent `r`-tuple witnesses `0 < basicBetti k L r`. -/
lemma basicBetti_pos_of_isLieIndepTuple [Module.Finite k L] {r : ℕ}
    {φ : Fin r → ((L ⧸ LieModule.lowerCentralSeries k L L 1) →ₗ[k] k)}
    (hφ : IsLieIndepTuple k L φ) : 0 < basicBetti k L r := by
  have : Module.Finite k (cochain k L k r) := finite_cochain _
  have : Module.Finite k (ceCohomologyQuot k L k r) := inferInstance
  have _ : Nontrivial (basicCohomology k L r) :=
    ⟨⟨⟨abPullbackMap k L r (wedgeProd k φ), ⟨wedgeProd k φ, rfl⟩⟩, 0,
      fun h ↦ hφ (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- Any independent `r`-tuple has size at most `lieIndepNum k L`. -/
lemma le_lieIndepNum_of_isLieIndepTuple [Module.Finite k L] {r : ℕ}
    {φ : Fin r → ((L ⧸ LieModule.lowerCentralSeries k L L 1) →ₗ[k] k)}
    (hφ : IsLieIndepTuple k L φ) : r ≤ lieIndepNum k L := by
  have hpos := basicBetti_pos_of_isLieIndepTuple k L hφ
  have hle : r ≤ Module.finrank k L := by
    by_contra hgt
    have : Module.Finite k (cochain k L k r) := finite_cochain _
    have h0 : Module.finrank k (cochain k L k r) = 0 := by
      have : r > Module.finrank k L := by omega
      have hss : Subsingleton (cochain k L k r) := ⟨fun α β ↦ by
        ext v
        have hli : ¬LinearIndependent k v := fun h ↦ by
          have := h.fintype_card_le_finrank; rw [Fintype.card_fin] at this; omega
        rw [Fintype.not_linearIndependent_iff] at hli
        obtain ⟨c, hc, i₀, hci₀⟩ := hli
        have hrel : v i₀ = -(c i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, c i • v i := by
          have h1 : c i₀ • v i₀ + ∑ i ∈ Finset.univ.erase i₀, c i • v i = 0 := by
            simpa [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] using hc
          have h2 : c i₀ • v i₀ = -∑ i ∈ Finset.univ.erase i₀, c i • v i :=
            eq_neg_of_add_eq_zero_left h1
          have h3 := congrArg ((c i₀)⁻¹ • ·) h2
          rw [smul_smul, inv_mul_cancel₀ hci₀, one_smul, smul_neg, ← neg_smul] at h3
          exact h3
        have hz : ∀ γ : cochain k L k r, γ v = 0 := fun γ ↦ by
          rw [← Function.update_eq_self i₀ v, hrel, γ.map_update_smul, γ.map_update_sum]
          have : ∑ i ∈ Finset.univ.erase i₀, γ (Function.update v i₀ (c i • v i)) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [γ.map_update_smul, γ.map_eq_zero_of_eq _ (i := i₀) (j := i)
                (by rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hi)])
                (Finset.ne_of_mem_erase hi).symm, smul_zero]
          rw [this, smul_zero]
        rw [hz α, hz β]⟩
      exact Module.finrank_zero_of_subsingleton
    have hb0 : basicBetti k L r = 0 :=
      Nat.eq_zero_of_le_zero ((basicBetti_le_finrank_ceCohomology k L r).trans (by
        rw [(ceCohomologyEquivQuotient k L k r).finrank_eq]
        exact (Submodule.finrank_quotient_le _).trans
          ((Submodule.finrank_le _).trans h0.le)))
    omega
  have hcoeff : (lieIndepPoly k L).coeff r = basicBetti k L r := by
    unfold lieIndepPoly
    rw [show (∑ p ∈ Finset.range (Module.finrank k L + 1),
          Polynomial.monomial p (basicBetti k L p)).coeff r =
        ∑ p ∈ Finset.range (Module.finrank k L + 1),
          (Polynomial.monomial p (basicBetti k L p)).coeff r from
      map_sum (Polynomial.lcoeff ℕ r) _ _]
    rw [Finset.sum_eq_single r]
    · simp [Polynomial.coeff_monomial]
    · intro p _ hp; simp [Polynomial.coeff_monomial, hp]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; omega)

/-- For `α = lieIndepNum k L`, `0 < basicBetti k L α`. -/
lemma basicBetti_lieIndepNum_pos [Module.Finite k L] :
    0 < basicBetti k L (lieIndepNum k L) := by
  by_contra h0; push Not at h0
  have hzero : basicBetti k L (lieIndepNum k L) = 0 := Nat.eq_zero_of_le_zero h0
  have hpoly_ne : lieIndepPoly k L ≠ 0 := fun hp ↦ by
    have hc := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) hp
    unfold lieIndepPoly at hc
    rw [show (∑ p ∈ Finset.range (Module.finrank k L + 1),
          Polynomial.monomial p (basicBetti k L p)).coeff 0 =
        ∑ p ∈ Finset.range (Module.finrank k L + 1),
          (Polynomial.monomial p (basicBetti k L p)).coeff 0 from
      map_sum (Polynomial.lcoeff ℕ 0) _ _, Finset.sum_eq_single 0] at hc
    · simp only [Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      have h0b : basicBetti k L 0 = 1 := basicBetti_zero k L
      rw [Finsupp.single_eq_same] at hc; omega
    · intro p _ hp; simp [Polynomial.coeff_monomial, hp]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  have hlc : (lieIndepPoly k L).coeff (lieIndepNum k L) ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hpoly_ne
  unfold lieIndepPoly at hlc
  rw [show (∑ p ∈ Finset.range (Module.finrank k L + 1),
        Polynomial.monomial p (basicBetti k L p)).coeff (lieIndepNum k L) =
      ∑ p ∈ Finset.range (Module.finrank k L + 1),
        (Polynomial.monomial p (basicBetti k L p)).coeff (lieIndepNum k L) from
    map_sum (Polynomial.lcoeff ℕ (lieIndepNum k L)) _ _] at hlc
  by_cases hle : lieIndepNum k L ≤ Module.finrank k L
  · rw [Finset.sum_eq_single (lieIndepNum k L)] at hlc
    · simp only [Polynomial.coeff_monomial] at hlc
      rw [Finsupp.single_eq_same] at hlc; exact hlc hzero
    · intro p _ hp; simp [Polynomial.coeff_monomial, hp]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · exact hlc (Finset.sum_eq_zero fun p hp ↦ by
      simp [Polynomial.coeff_monomial, show p ≠ lieIndepNum k L by
        have := Finset.mem_range.mp hp; omega])

/-- **AGGHK (2026b), Proposition 20(1)**: there exists an independent tuple of size
`lieIndepNum k L`, and no larger independent tuple exists. -/
theorem lieIndepNum_eq_sup_indepTuple [Module.Finite k L] :
    (∃ φ : Fin (lieIndepNum k L) → ((L ⧸ LieModule.lowerCentralSeries k L L 1) →ₗ[k] k),
      IsLieIndepTuple k L φ) ∧
    (∀ (r : ℕ) (φ : Fin r → ((L ⧸ LieModule.lowerCentralSeries k L L 1) →ₗ[k] k)),
      IsLieIndepTuple k L φ → r ≤ lieIndepNum k L) := by
  refine ⟨?_, fun _ _ hφ ↦ le_lieIndepNum_of_isLieIndepTuple k L hφ⟩
  set α := lieIndepNum k L
  let Q := L ⧸ LieModule.lowerCentralSeries k L L 1
  have : Module.Finite k Q := inferInstance
  let b := (Module.finBasis k Q).reindex Equiv.ulift.{u}.symm
  have _ : Nontrivial (basicCohomology k L α) :=
    Module.nontrivial_of_finrank_pos (basicBetti_lieIndepNum_pos k L)
  obtain ⟨⟨_, ⟨β, rfl⟩⟩, hne⟩ := exists_ne (0 : basicCohomology k L α)
  have hne' : abPullbackMap k L α β ≠ 0 := fun h ↦ hne (Subtype.ext h)
  by_contra hno; push Not at hno; apply hne'
  have hsum : β = ∑ T : CochainIdx (ULift.{u} (Fin (Module.finrank k Q))) α,
      β (b ∘ T.val.orderEmbOfFin T.property) •
        wedgeProd k (fun j ↦ b.coord (T.val.orderEmbOfFin T.property j)) := by
    let β' : cochain k Q (TrivialLieModule k Q k) α := β
    ext v
    have hv := congrArg (fun γ : cochain k Q (TrivialLieModule k Q k) α ↦ γ v)
      ((cochainBasis b α).sum_repr β').symm
    change β v = _; rw [show β v = β' v from rfl, hv]
    simp only [sum_apply, smul_apply, cochainBasis_repr, cochainBasis_apply]
    rfl
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [map_smul]
  have hz : abPullbackMap k L α
      (wedgeProd k (fun j ↦ b.coord (T.val.orderEmbOfFin T.property j))) = 0 := by
    by_contra h; exact hno _ h
  rw [hz, smul_zero]

/-- **AGGHK (2026b), Proposition 20(2)**: for every finite-dimensional Lie algebra `L` over any
field `k` and every abelian Lie subalgebra `H` of `L`,
`dim_k H ≤ α(L) + dim_k [L, L] = α(L) + dim_k L - b_1(L)`. -/
theorem finrank_abelianSubalgebra_le_lieIndepNum_add [Module.Finite k L]
    (H : LieSubalgebra k L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    Module.finrank k H ≤
      lieIndepNum k L + Module.finrank k L -
        Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) := by
  let I := LieModule.lowerCentralSeries k L L 1
  let Q := L ⧸ I
  let q := (LieIdeal.mkQ I).toLinearMap
  let f : H →ₗ[k] Q := q.comp H.toSubmodule.subtype
  have hrn : Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.ker f) =
      Module.finrank k H := LinearMap.finrank_range_add_finrank_ker f
  have hker_le : Module.finrank k (LinearMap.ker f) ≤ Module.finrank k I.toSubmodule :=
    LinearMap.finrank_le_finrank_of_injective
      (f := ({ toFun := fun x ↦ ⟨x.val.val, (Submodule.Quotient.mk_eq_zero _).mp x.property⟩
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } : LinearMap.ker f →ₗ[k] I.toSubmodule))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : I.toSubmodule ↦ z.val) h)))
  have hdim_I : Module.finrank k I.toSubmodule + Module.finrank k Q = Module.finrank k L := by
    have h := Submodule.finrank_quotient_add_finrank I.toSubmodule
    rw [add_comm] at h; exact h
  set r := Module.finrank k (LinearMap.range f)
  have hrange_le : r ≤ lieIndepNum k L := by
    let W := LinearMap.range f
    let bW := Module.finBasis k W
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
    let proj : Q →ₗ[k] W := W.projectionOnto C hC
    let φ : Fin r → (Q →ₗ[k] k) := fun j ↦ (bW.coord j).comp proj
    refine le_lieIndepNum_of_isLieIndepTuple k L (φ := φ) fun h0 ↦ ?_
    have hcob : (wedgeProd k φ).compLinearMap q ∈ ceCoboundaries k L k r := by
      have h' : Submodule.Quotient.mk
          (p := (ceCoboundaries k L k r).comap (ceCocycles k L k r).subtype)
          (⟨(wedgeProd k φ).compLinearMap q, abPullback_mem_ceCocycles k L r (wedgeProd k φ)⟩ :
            ceCocycles k L k r) = 0 := h0
      exact (Submodule.Quotient.mk_eq_zero
        ((ceCoboundaries k L k r).comap (ceCocycles k L k r).subtype)).mp h'
    choose lift hlift using fun j : Fin r ↦ (bW j).property
    have heval_lhs : ((wedgeProd k φ).compLinearMap q) (fun j ↦ (lift j).val) = 1 := by
      change Matrix.det (fun i j : Fin r ↦ bW.coord j (proj (f (lift i)))) = 1
      have hid : (fun i j : Fin r ↦ bW.coord j (proj (f (lift i)))) =
          (1 : Matrix (Fin r) (Fin r) k) := by
        funext i j
        have hproj : proj (f (lift i)) = bW i := by
          rw [hlift i]; exact Submodule.projectionOnto_apply_left hC (bW i)
        rw [hproj, Module.Basis.coord_apply, bW.repr_self]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hid]; exact Matrix.det_one
    have heval_rhs : ((wedgeProd k φ).compLinearMap q) (fun j ↦ (lift j).val) = 0 := by
      have haux : ∀ (m : ℕ) (φ' : Fin m → (Q →ₗ[k] k)) (lift' : Fin m → H),
          (wedgeProd k φ').compLinearMap q ∈ ceCoboundaries k L k m →
          ((wedgeProd k φ').compLinearMap q) (fun j ↦ (lift' j).val) = 0 := by
        intro m φ' lift' hcb
        cases m with
        | zero => change ((wedgeProd k φ').compLinearMap q) = 0 at hcb; rw [hcb]; rfl
        | succ t =>
          obtain ⟨γ, hγ⟩ := hcb; rw [← hγ]
          cases t with
          | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
          | succ s =>
            rw [ceDifferential_succ_apply_of_isTrivial]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            rw [hH _ (lift' p.val.1).property _ (lift' p.val.2).property,
              γ.map_coord_zero 0 rfl, smul_zero]
      exact haux r φ lift hcob
    exact one_ne_zero (heval_lhs.symm.trans heval_rhs)
  have hQ_eq : Module.finrank k Q =
      Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) := rfl
  have hrange_eq : r = Module.finrank k (LinearMap.range f) := rfl
  omega

/-- Helper: in a 2-step nilpotent Lie algebra, the derived ideal `[L, L]` is central. -/
private lemma twoStep_central {k' : Type u} [Field k'] {L' : Type u} [LieRing L'] [LieAlgebra k' L']
    (h2 : ∀ x y z : L', ⁅x, ⁅y, z⁆⁆ = 0) {a : L'}
    (ha : a ∈ LieModule.lowerCentralSeries k' L' L' 1) (z : L') : ⁅a, z⁆ = 0 := by
  have hle : LieModule.lowerCentralSeries k' L' L' 1 ≤
      { carrier := { w : L' | ∀ z : L', ⁅w, z⁆ = 0 }
        add_mem' := fun {u v} hu hv z ↦ by rw [add_lie, hu z, hv z, add_zero]
        zero_mem' := fun z ↦ zero_lie z
        smul_mem' := fun r {u} hu z ↦ by rw [smul_lie, hu z, smul_zero]
        lie_mem := fun {u v} _ z ↦ by rw [← lie_skew, h2 z u v, neg_zero] } := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_le_iff]
    intro u _ v _ z; rw [← lie_skew, h2 z u v, neg_zero]
  exact hle ha z

/-- Helper: in a 2-step nilpotent Lie algebra, `⁅x, y⁆` depends only on `x, y mod [L, L]`. -/
private lemma twoStep_bracket_eq_of_mkQ_eq {k' : Type u} [Field k'] {L' : Type u}
    [LieRing L'] [LieAlgebra k' L'] (h2 : ∀ x y z : L', ⁅x, ⁅y, z⁆⁆ = 0)
    {x y x' y' : L'}
    (hx : (LieIdeal.mkQ (LieModule.lowerCentralSeries k' L' L' 1)) x =
      (LieIdeal.mkQ (LieModule.lowerCentralSeries k' L' L' 1)) x')
    (hy : (LieIdeal.mkQ (LieModule.lowerCentralSeries k' L' L' 1)) y =
      (LieIdeal.mkQ (LieModule.lowerCentralSeries k' L' L' 1)) y') :
    ⁅x, y⁆ = ⁅x', y'⁆ := by
  have h1 : ⁅x - x', y⁆ = 0 := twoStep_central h2 ((Submodule.Quotient.eq _).mp hx) y
  have h2' : ⁅x', y - y'⁆ = 0 := by
    rw [← lie_skew, twoStep_central h2 ((Submodule.Quotient.eq _).mp hy) x', neg_zero]
  rw [sub_lie] at h1; rw [lie_sub] at h2'
  exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2')

/-- Helper: the well-defined bracket `L ⧸ [L, L] → L ⧸ [L, L] → [L, L]` for a 2-step nilpotent
Lie algebra. -/
private noncomputable def twoStepBracket {k' : Type u} [Field k'] {L' : Type u}
    [LieRing L'] [LieAlgebra k' L'] (h2 : ∀ x y z : L', ⁅x, ⁅y, z⁆⁆ = 0) :
    (L' ⧸ LieModule.lowerCentralSeries k' L' L' 1) [⋀^Fin 2]→ₗ[k']
      LieModule.lowerCentralSeries k' L' L' 1 :=
  let I := LieModule.lowerCentralSeries k' L' L' 1
  let q := (LieIdeal.mkQ I).toLinearMap
  let lift (x : L' ⧸ I) : L' := (Submodule.Quotient.mk_surjective _ x).choose
  have hlift (x : L' ⧸ I) : q (lift x) = x := (Submodule.Quotient.mk_surjective _ x).choose_spec
  have hwd : ∀ u w u' w' : L', q u = q u' → q w = q w' → ⁅u, w⁆ = ⁅u', w'⁆ :=
    fun _ _ _ _ hx hy ↦ twoStep_bracket_eq_of_mkQ_eq h2 hx hy
  have hmem : ∀ x y : L', ⁅x, y⁆ ∈ I := fun _ _ ↦ by
    change ⁅_, _⁆ ∈ LieModule.lowerCentralSeries k' L' L' 1
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial trivial
  { toFun := fun v ↦ ⟨⁅lift (v 0), lift (v 1)⁆, hmem _ _⟩
    map_update_add' := fun v i x y ↦ Subtype.ext <| by
      have h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide)
      have h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide)
      fin_cases i
      · change ⁅lift (Function.update v 0 (x + y) 0), lift (Function.update v 0 (x + y) 1)⁆ =
          ⁅lift (Function.update v 0 x 0), lift (Function.update v 0 x 1)⁆ +
          ⁅lift (Function.update v 0 y 0), lift (Function.update v 0 y 1)⁆
        rw [show ⁅lift (Function.update v 0 (x + y) 0), lift (Function.update v 0 (x + y) 1)⁆ =
          ⁅lift x + lift y, lift (v 1)⁆ from hwd _ _ _ _
            (by rw [Function.update_self, hlift, map_add, hlift, hlift])
            (by rw [Function.update_of_ne h10]),
          show ⁅lift (Function.update v 0 x 0), lift (Function.update v 0 x 1)⁆ =
          ⁅lift x, lift (v 1)⁆ from hwd _ _ _ _
            (by rw [Function.update_self]) (by rw [Function.update_of_ne h10]),
          show ⁅lift (Function.update v 0 y 0), lift (Function.update v 0 y 1)⁆ =
          ⁅lift y, lift (v 1)⁆ from hwd _ _ _ _
            (by rw [Function.update_self]) (by rw [Function.update_of_ne h10]), add_lie]
      · change ⁅lift (Function.update v 1 (x + y) 0), lift (Function.update v 1 (x + y) 1)⁆ =
          ⁅lift (Function.update v 1 x 0), lift (Function.update v 1 x 1)⁆ +
          ⁅lift (Function.update v 1 y 0), lift (Function.update v 1 y 1)⁆
        rw [show ⁅lift (Function.update v 1 (x + y) 0), lift (Function.update v 1 (x + y) 1)⁆ =
          ⁅lift (v 0), lift x + lift y⁆ from hwd _ _ _ _
            (by rw [Function.update_of_ne h01])
            (by rw [Function.update_self, hlift, map_add, hlift, hlift]),
          show ⁅lift (Function.update v 1 x 0), lift (Function.update v 1 x 1)⁆ =
          ⁅lift (v 0), lift x⁆ from hwd _ _ _ _
            (by rw [Function.update_of_ne h01]) (by rw [Function.update_self]),
          show ⁅lift (Function.update v 1 y 0), lift (Function.update v 1 y 1)⁆ =
          ⁅lift (v 0), lift y⁆ from hwd _ _ _ _
            (by rw [Function.update_of_ne h01]) (by rw [Function.update_self]), lie_add]
    map_update_smul' := fun v i r x ↦ Subtype.ext <| by
      have h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide)
      have h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide)
      fin_cases i
      · change ⁅lift (Function.update v 0 (r • x) 0), lift (Function.update v 0 (r • x) 1)⁆ =
          r • ⁅lift (Function.update v 0 x 0), lift (Function.update v 0 x 1)⁆
        rw [show ⁅lift (Function.update v 0 (r • x) 0), lift (Function.update v 0 (r • x) 1)⁆ =
          ⁅r • lift x, lift (v 1)⁆ from hwd _ _ _ _
            (by rw [Function.update_self, hlift, map_smul, hlift])
            (by rw [Function.update_of_ne h10]),
          show ⁅lift (Function.update v 0 x 0), lift (Function.update v 0 x 1)⁆ =
          ⁅lift x, lift (v 1)⁆ from hwd _ _ _ _
            (by rw [Function.update_self]) (by rw [Function.update_of_ne h10]), smul_lie]
      · change ⁅lift (Function.update v 1 (r • x) 0), lift (Function.update v 1 (r • x) 1)⁆ =
          r • ⁅lift (Function.update v 1 x 0), lift (Function.update v 1 x 1)⁆
        rw [show ⁅lift (Function.update v 1 (r • x) 0), lift (Function.update v 1 (r • x) 1)⁆ =
          ⁅lift (v 0), r • lift x⁆ from hwd _ _ _ _
            (by rw [Function.update_of_ne h01])
            (by rw [Function.update_self, hlift, map_smul, hlift]),
          show ⁅lift (Function.update v 1 x 0), lift (Function.update v 1 x 1)⁆ =
          ⁅lift (v 0), lift x⁆ from hwd _ _ _ _
            (by rw [Function.update_of_ne h01]) (by rw [Function.update_self]), lie_smul]
    map_eq_zero_of_eq' := fun v i j hij hne ↦ Subtype.ext <| by
      have h01 : v 0 = v 1 := by
        rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
        interval_cases iv <;> interval_cases jv
        · exact absurd rfl hne
        · exact hij
        · exact hij.symm
        · exact absurd rfl hne
      have hd : lift (v 0) - lift (v 1) ∈ I :=
        (Submodule.Quotient.eq _).mp (by
          change q (lift (v 0)) = q (lift (v 1)); rw [hlift, hlift, h01])
      have := twoStep_central h2 hd (lift (v 1))
      rwa [sub_lie, lie_self, sub_zero] at this }

/-- Helper: `scalarCup` commutes with pullback along a linear map `q : L →ₗ[k] Q`. -/
private lemma scalarCup_compLinearMap {k' : Type u} [Field k'] {L' Q' : Type u}
    [LieRing L'] [LieAlgebra k' L'] [LieRing Q'] [LieAlgebra k' Q']
    (q : L' →ₗ[k'] Q') (p r : ℕ) (α : cochain k' Q' k' p) (β : cochain k' Q' k' r) :
    (scalarCup k' Q' p r α β).compLinearMap q =
      scalarCup k' L' p r (α.compLinearMap q) (β.compLinearMap q) := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply, scalarCup, cupProduct, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
  change TensorProduct.lift (LinearMap.mul k' k')
      ((↑(α.domCoprod β) : (_ → _) →ₘₗ[k'] _) ((q ∘ v) ∘ finSumFinEquiv)) =
    TensorProduct.lift (LinearMap.mul k' k')
      ((↑((α.compLinearMap q).domCoprod (β.compLinearMap q)) : (_ → _) →ₘₗ[k'] _)
        (v ∘ finSumFinEquiv))
  rw [AlternatingMap.domCoprod_coe, AlternatingMap.domCoprod_coe, sum_apply, sum_apply,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | _ τ
  simp [AlternatingMap.domCoprod.summand_mk'', Function.comp_def]

/-- `basisCochain` with codomain viewed directly as `k`. -/
private noncomputable def bCochain {k' : Type u} [Field k'] {Q' : Type u}
    [AddCommGroup Q'] [Module k' Q'] {b r : ℕ}
    (bQ : Module.Basis (ULift.{u} (Fin b)) k' Q')
    (T : CochainIdx (ULift.{u} (Fin b)) r) : Q' [⋀^Fin r]→ₗ[k'] k' :=
  wedgeProd k' (fun j ↦ bQ.coord (T.val.orderEmbOfFin T.property j))

/-- Expansion of any alternating `r`-form on a finite-dimensional space in the `bCochain` basis. -/
private lemma cochain_eq_sum_bCochain {k' : Type u} [Field k'] {Q' : Type u}
    [LieRing Q'] [LieAlgebra k' Q'] {b r : ℕ}
    (bQ : Module.Basis (ULift.{u} (Fin b)) k' Q') (γ : Q' [⋀^Fin r]→ₗ[k'] k') :
    γ = ∑ T : CochainIdx (ULift.{u} (Fin b)) r,
      γ (bQ ∘ T.val.orderEmbOfFin T.property) • bCochain bQ T := by
  let γ' : cochain k' Q' (TrivialLieModule k' Q' k') r := γ
  ext v
  have hv := congrArg (fun α : cochain k' Q' (TrivialLieModule k' Q' k') r ↦ α v)
    ((cochainBasis bQ r).sum_repr γ').symm
  change γ v = _; rw [show γ v = γ' v from rfl, hv]
  simp only [sum_apply, smul_apply, cochainBasis_repr, cochainBasis_apply]
  rfl

/-- `scalarCup` of two `bCochain`s is `0` if their supports intersect, and `± bCochain` of their
union if disjoint. -/
private lemma scalarCup_bCochain {k' : Type u} [Field k'] {Q' : Type u}
    [LieRing Q'] [LieAlgebra k' Q'] {b p r : ℕ}
    (bQ : Module.Basis (ULift.{u} (Fin b)) k' Q')
    (P : CochainIdx (ULift.{u} (Fin b)) p) (R : CochainIdx (ULift.{u} (Fin b)) r) :
    (¬Disjoint P.val R.val → scalarCup k' Q' p r (bCochain bQ P) (bCochain bQ R) = 0) ∧
    (∀ hdisj : Disjoint P.val R.val,
      ∃ s : ℤˣ, scalarCup k' Q' p r (bCochain bQ P) (bCochain bQ R) =
        (s : k') • bCochain bQ ⟨P.val ∪ R.val, by
          rw [Finset.card_union_of_disjoint hdisj, P.property, R.property]⟩) := by
  have hsub : ∀ {s : ℕ} (S : CochainIdx (ULift.{u} (Fin b)) s) (g : Fin s → ULift.{u} (Fin b)),
      bCochain bQ S (fun i ↦ bQ (g i)) ≠ 0 → S.val ⊆ Finset.univ.image g := fun S g hne y hy ↦ by
    obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S.val S.property ▸ hy :
      y ∈ Set.range (S.val.orderEmbOfFin S.property))
    by_contra hnot; apply hne
    change Matrix.det (fun i t ↦ bQ.coord (S.val.orderEmbOfFin S.property t) (bQ (g i))) = 0
    exact Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by
      have : g i ≠ S.val.orderEmbOfFin S.property j := fun heq ↦
        hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.trans hj⟩)
      simp [Module.Basis.coord_apply, bQ.repr_self, this]
  have hdet_one : ∀ {s : ℕ} (S : CochainIdx (ULift.{u} (Fin b)) s),
      bCochain bQ S (fun i ↦ bQ (S.val.orderEmbOfFin S.property i)) = 1 := fun S ↦ by
    change Matrix.det (fun i j ↦ bQ.coord (S.val.orderEmbOfFin S.property j)
      (bQ (S.val.orderEmbOfFin S.property i))) = 1
    rw [show (fun i j ↦ bQ.coord (S.val.orderEmbOfFin S.property j)
        (bQ (S.val.orderEmbOfFin S.property i))) = (1 : Matrix _ _ k') from by
      funext i j; simp [Module.Basis.coord_apply, bQ.repr_self, Matrix.one_apply,
        Finsupp.single_apply, (S.val.orderEmbOfFin S.property).injective.eq_iff, eq_comm],
      Matrix.det_one]
  have heval_zero : ∀ (T : CochainIdx (ULift.{u} (Fin b)) (p + r)),
      (∀ τ : Equiv.Perm (Fin p ⊕ Fin r),
        bCochain bQ P (fun i ↦ bQ (T.val.orderEmbOfFin T.property
          (finSumFinEquiv (τ (Sum.inl i))))) = 0 ∨
        bCochain bQ R (fun j ↦ bQ (T.val.orderEmbOfFin T.property
          (finSumFinEquiv (τ (Sum.inr j))))) = 0) →
      scalarCup k' Q' p r (bCochain bQ P) (bCochain bQ R)
        (bQ ∘ T.val.orderEmbOfFin T.property) = 0 := fun T hzero ↦ by
    simp only [scalarCup, cupProduct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
    rw [AlternatingMap.domCoprod_apply, sum_apply, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    induction σ using Quotient.inductionOn with | _ τ
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Function.comp_apply]
    rcases hzero τ with h0 | h0 <;> simp [h0]
  constructor
  · intro hnd
    obtain ⟨x, hxP, hxR⟩ := Finset.not_disjoint_iff.mp hnd
    rw [cochain_eq_sum_bCochain bQ (scalarCup k' Q' p r (bCochain bQ P) (bCochain bQ R))]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [heval_zero T fun τ ↦ by
      by_contra hboth; push Not at hboth
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub P _ hboth.1 hxP)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub R _ hboth.2 hxR)
      exact absurd (τ.injective (finSumFinEquiv.injective
        ((T.val.orderEmbOfFin T.property).injective (hi.trans hj.symm)))) (by simp), zero_smul]
  · intro hdisj
    let U : CochainIdx (ULift.{u} (Fin b)) (p + r) := ⟨P.val ∪ R.val, by
      rw [Finset.card_union_of_disjoint hdisj, P.property, R.property]⟩
    let eU := U.val.orderEmbOfFin U.property
    let eP := P.val.orderEmbOfFin P.property
    let eR := R.val.orderEmbOfFin R.property
    let f : Fin p ⊕ Fin r → Fin (p + r) := fun
      | Sum.inl i => (Finset.range_orderEmbOfFin U.val U.property ▸
          Finset.mem_union_left R.val (Finset.orderEmbOfFin_mem P.val P.property i) :
          eP i ∈ Set.range eU).choose
      | Sum.inr j => (Finset.range_orderEmbOfFin U.val U.property ▸
          Finset.mem_union_right P.val (Finset.orderEmbOfFin_mem R.val R.property j) :
          eR j ∈ Set.range eU).choose
    have hf_inl : ∀ i, eU (f (Sum.inl i)) = eP i := fun i ↦
      (Finset.range_orderEmbOfFin U.val U.property ▸
        Finset.mem_union_left R.val (Finset.orderEmbOfFin_mem P.val P.property i) :
        eP i ∈ Set.range eU).choose_spec
    have hf_inr : ∀ j, eU (f (Sum.inr j)) = eR j := fun j ↦
      (Finset.range_orderEmbOfFin U.val U.property ▸
        Finset.mem_union_right P.val (Finset.orderEmbOfFin_mem R.val R.property j) :
        eR j ∈ Set.range eU).choose_spec
    let τ₀ : Equiv.Perm (Fin p ⊕ Fin r) :=
      (Equiv.ofBijective f ⟨by
        rintro (i₁ | j₁) (i₂ | j₂) h
        · exact congrArg Sum.inl (eP.injective ((hf_inl i₁).symm.trans (by rw [h, hf_inl])))
        · exact absurd ((hf_inl i₁).symm.trans (by rw [h, hf_inr]) ▸
            Finset.orderEmbOfFin_mem R.val R.property j₂)
            (Finset.disjoint_left.mp hdisj (Finset.orderEmbOfFin_mem P.val P.property i₁))
        · exact absurd ((hf_inr j₁).symm.trans (by rw [h, hf_inl]) ▸
            Finset.orderEmbOfFin_mem P.val P.property i₂)
            (Finset.disjoint_right.mp hdisj (Finset.orderEmbOfFin_mem R.val R.property j₁))
        · exact congrArg Sum.inr (eR.injective ((hf_inr j₁).symm.trans (by rw [h, hf_inr]))),
       fun t ↦ by
        rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem U.val U.property t) with hp | hr
        · obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin P.val P.property ▸ hp : eU t ∈ Set.range eP)
          exact ⟨Sum.inl i, eU.injective ((hf_inl i).trans hi)⟩
        · obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin R.val R.property ▸ hr : eU t ∈ Set.range eR)
          exact ⟨Sum.inr j, eU.injective ((hf_inr j).trans hj)⟩⟩).trans finSumFinEquiv.symm
    refine ⟨Equiv.Perm.sign τ₀, ?_⟩
    rw [cochain_eq_sum_bCochain bQ (scalarCup k' Q' p r (bCochain bQ P) (bCochain bQ R))]
    rw [Finset.sum_eq_single U]
    · congr 1
      simp only [scalarCup, cupProduct, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
      rw [AlternatingMap.domCoprod_apply, sum_apply, map_sum]
      have hτ₀_inl : ∀ i', eU (finSumFinEquiv (τ₀ (Sum.inl i'))) = eP i' := fun i' ↦ by
        rw [show finSumFinEquiv (τ₀ (Sum.inl i')) = f (Sum.inl i') from by
          simp only [τ₀, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl]; exact hf_inl i'
      have hτ₀_inr : ∀ j', eU (finSumFinEquiv (τ₀ (Sum.inr j'))) = eR j' := fun j' ↦ by
        rw [show finSumFinEquiv (τ₀ (Sum.inr j')) = f (Sum.inr j') from by
          simp only [τ₀, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl]; exact hf_inr j'
      refine (Finset.sum_eq_single (Quotient.mk'' τ₀) ?_ fun h ↦
        absurd (Finset.mem_univ _) h).trans ?_
      · intro σ _ hne; induction σ using Quotient.inductionOn with | _ τ
        simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
          MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
          AlternatingMap.coe_multilinearMap, Function.comp_apply]
        suffices h0 : bCochain bQ P (fun i ↦ bQ (eU (finSumFinEquiv (τ (Sum.inl i))))) = 0 ∨
            bCochain bQ R (fun j ↦ bQ (eU (finSumFinEquiv (τ (Sum.inr j))))) = 0 by
          change (TensorProduct.lift (LinearMap.mul k' k')) (Equiv.Perm.sign τ •
            (bCochain bQ P (fun i ↦ bQ (eU (finSumFinEquiv (τ (Sum.inl i))))) ⊗ₜ[k']
             bCochain bQ R (fun j ↦ bQ (eU (finSumFinEquiv (τ (Sum.inr j))))))) = 0
          rcases h0 with h0 | h0 <;> simp [h0]
        by_contra hboth; push Not at hboth
        have hmemP : ∀ i, eU (finSumFinEquiv (τ (Sum.inl i))) ∈ P.val := fun i ↦ by
          by_contra hnot; apply hboth.1
          change Matrix.det (fun a b' ↦
            bQ.coord (eP b') (bQ (eU (finSumFinEquiv (τ (Sum.inl a)))))) = 0
          exact Matrix.det_eq_zero_of_row_eq_zero i fun b' ↦ by
            simp [Module.Basis.coord_apply, bQ.repr_self, show eU (finSumFinEquiv (τ (Sum.inl i))) ≠
              eP b' from fun h ↦ hnot (h ▸ Finset.orderEmbOfFin_mem P.val P.property b')]
        have hmemR : ∀ j, eU (finSumFinEquiv (τ (Sum.inr j))) ∈ R.val := fun j ↦ by
          by_contra hnot; apply hboth.2
          change Matrix.det (fun a b' ↦
            bQ.coord (eR b') (bQ (eU (finSumFinEquiv (τ (Sum.inr a)))))) = 0
          exact Matrix.det_eq_zero_of_row_eq_zero j fun b' ↦ by
            simp [Module.Basis.coord_apply, bQ.repr_self, show eU (finSumFinEquiv (τ (Sum.inr j))) ≠
              eR b' from fun h ↦ hnot (h ▸ Finset.orderEmbOfFin_mem R.val R.property b')]
        apply hne; apply Quotient.sound
        choose fl hfl using fun i ↦ (by
          obtain ⟨i', hi'⟩ := (Finset.range_orderEmbOfFin P.val P.property ▸ hmemP i :
            eU (finSumFinEquiv (τ (Sum.inl i))) ∈ Set.range eP)
          exact ⟨i', eU.injective (by rw [hτ₀_inl, hi'])⟩ :
            ∃ i' : Fin p, finSumFinEquiv (τ (Sum.inl i)) = finSumFinEquiv (τ₀ (Sum.inl i')))
        choose fr hfr using fun j ↦ (by
          obtain ⟨j', hj'⟩ := (Finset.range_orderEmbOfFin R.val R.property ▸ hmemR j :
            eU (finSumFinEquiv (τ (Sum.inr j))) ∈ Set.range eR)
          exact ⟨j', eU.injective (by rw [hτ₀_inr, hj'])⟩ :
            ∃ j' : Fin r, finSumFinEquiv (τ (Sum.inr j)) = finSumFinEquiv (τ₀ (Sum.inr j')))
        let sl := Equiv.ofBijective fl (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦
          Sum.inl.inj (τ.injective (finSumFinEquiv.injective
            ((hfl i₁).trans (by rw [h, ← hfl i₂])))))
        let sr := Equiv.ofBijective fr (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦
          Sum.inr.inj (τ.injective (finSumFinEquiv.injective
            ((hfr j₁).trans (by rw [h, ← hfr j₂])))))
        refine ⟨⟨MulOpposite.op (Equiv.Perm.sumCongr sl sr), ⟨(sl, sr), rfl⟩⟩, ?_⟩
        ext x; cases x with
        | inl i => exact (finSumFinEquiv.injective (hfl i)).symm
        | inr j => exact (finSumFinEquiv.injective (hfr j)).symm
      · simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
          MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
          AlternatingMap.coe_multilinearMap, Function.comp_apply]
        have hP1 : bCochain bQ P (fun i ↦ bQ (eU (finSumFinEquiv (τ₀ (Sum.inl i))))) = 1 := by
          rw [show (fun i ↦ bQ (eU (finSumFinEquiv (τ₀ (Sum.inl i))))) = fun i ↦ bQ (eP i) from
            funext fun i ↦ congrArg bQ (hτ₀_inl i)]; exact hdet_one P
        have hR1 : bCochain bQ R (fun j ↦ bQ (eU (finSumFinEquiv (τ₀ (Sum.inr j))))) = 1 := by
          rw [show (fun j ↦ bQ (eU (finSumFinEquiv (τ₀ (Sum.inr j))))) = fun j ↦ bQ (eR j) from
            funext fun j ↦ congrArg bQ (hτ₀_inr j)]; exact hdet_one R
        change (TensorProduct.lift (LinearMap.mul k' k')) (Equiv.Perm.sign τ₀ •
          (bCochain bQ P (fun i ↦ bQ (eU (finSumFinEquiv (τ₀ (Sum.inl i))))) ⊗ₜ[k']
           bCochain bQ R (fun j ↦ bQ (eU (finSumFinEquiv (τ₀ (Sum.inr j))))))) = _
        rw [hP1, hR1, Units.smul_def, map_zsmul, TensorProduct.lift.tmul, LinearMap.mul_apply',
          mul_one, zsmul_eq_mul, mul_one]
    · intro T _ hne
      have hnot : ¬(U.val ⊆ T.val) := fun hsub ↦
        hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
          (by rw [T.property, U.property])).symm)
      rw [heval_zero T fun τ ↦ by
        by_contra hboth; push Not at hboth
        exact hnot (Finset.union_subset
          (fun y hy ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub P _ hboth.1 hy)
            exact Finset.orderEmbOfFin_mem T.val T.property _)
          (fun y hy ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub R _ hboth.2 hy)
            exact Finset.orderEmbOfFin_mem T.val T.property _)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ U) h

/-- Helper: `Fintype.card (CochainIdx ι s) = (Fintype.card ι).choose s`. -/
private lemma card_cochainIdx_eq {ι : Type u} [Fintype ι] (s : ℕ) :
    Fintype.card (CochainIdx ι s) = (Fintype.card ι).choose s := by
  classical
  rw [Fintype.card_subtype,
    show (Finset.univ.filter fun t : Finset ι ↦ t.card = s) = Finset.univ.powersetCard s by
      ext t; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_univ]

/-- Helper: `2 * n.choose 2 = n * (n - 1)`. -/
private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hev : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
  exact Nat.two_mul_div_two_of_even hev

omit [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] in
/-- Step 1 of AGGHK Thm. 27: for 2-step nilpotent `L`, `2 * dim [L, L] ≤ b * (b - 1)`. -/
private lemma twoStep_two_mul_derived_le [Module.Finite k L]
    (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    2 * Module.finrank k (LieModule.lowerCentralSeries k L L 1) ≤
      Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) *
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) - 1) := by
  let I := LieModule.lowerCentralSeries k L L 1; let Q := L ⧸ I
  let q := (LieIdeal.mkQ I).toLinearMap; set b := Module.finrank k Q
  let bQ := (Module.finBasis k Q).reindex Equiv.ulift.{u}.symm
  let brQ := twoStepBracket (k' := k) h2
  let pMap : (CochainIdx (ULift.{u} (Fin b)) 2 → k) →ₗ[k] I :=
    { toFun := fun f ↦ ∑ P, f P • brQ (bQ ∘ P.val.orderEmbOfFin P.property)
      map_add' := fun _ _ ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl }
  have hsurj : Function.Surjective pMap := by
    have hbr_mem : ∀ x y : L, (⟨⁅x, y⁆, by
        dsimp only [I]; rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial trivial⟩ : I) ∈ LinearMap.range pMap := by
      intro x y; let rx := bQ.repr (q x); let ry := bQ.repr (q y)
      have hupd0 : ∀ u v w : Q, Function.update ![u, v] 0 w = ![w, v] :=
        fun _ _ _ ↦ by funext t; fin_cases t <;> rfl
      have hupd1 : ∀ u v w : Q, Function.update ![u, v] 1 w = ![u, w] :=
        fun _ _ _ ↦ by funext t; fin_cases t <;> rfl
      have hbr_eq : brQ ![q x, q y] = ∑ i, ∑ j, (rx i * ry j) • brQ ![bQ i, bQ j] := by
        rw [show ![q x, q y] = Function.update ![q x, q y] 0 (q x) from (hupd0 _ _ _).symm,
          ← bQ.sum_repr (q x), brQ.map_update_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [brQ.map_update_smul, hupd0,
          show ![bQ i, q y] = Function.update ![bQ i, q y] 1 (q y) from (hupd1 _ _ _).symm,
          ← bQ.sum_repr (q y), brQ.map_update_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [brQ.map_update_smul, hupd1, smul_smul]
      rw [show (⟨⁅x, y⁆, _⟩ : I) = brQ ![q x, q y] from Subtype.ext (twoStep_bracket_eq_of_mkQ_eq h2
        (Submodule.Quotient.mk_surjective _ (q x)).choose_spec.symm
        (Submodule.Quotient.mk_surjective _ (q y)).choose_spec.symm), hbr_eq]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      have hpair : ∀ {a c : ULift.{u} (Fin b)} (hac : a < c),
          bQ ∘ ({a, c} : Finset (ULift.{u} (Fin b))).orderEmbOfFin
            (Finset.card_pair (ne_of_lt hac)) = ![bQ a, bQ c] := fun {a c} hac ↦ by
        have hlt := (({a, c} : Finset _).orderEmbOfFin
          (Finset.card_pair (ne_of_lt hac))).strictMono (by decide : (0 : Fin 2) < 1)
        have hm0 := Finset.orderEmbOfFin_mem ({a, c} : Finset _) (Finset.card_pair hac.ne) 0
        have hm1 := Finset.orderEmbOfFin_mem ({a, c} : Finset _) (Finset.card_pair hac.ne) 1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
        funext t; fin_cases t
        · rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
          · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)
          · exact congrArg bQ h0
          · rw [h0, h1] at hlt; exact absurd (lt_trans hac hlt) (lt_irrefl _)
          · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)
        · rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
          · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)
          · exact congrArg bQ h1
          · rw [h0, h1] at hlt; exact absurd (lt_trans hac hlt) (lt_irrefl _)
          · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)
      rcases lt_trichotomy i j with hij | rfl | hji
      · let P : CochainIdx (ULift.{u} (Fin b)) 2 := ⟨{i, j}, Finset.card_pair hij.ne⟩
        exact ⟨Pi.single (M := fun _ ↦ k) P 1, by
          change ∑ P', (Pi.single (M := fun _ ↦ k) P 1 P') • _ = _
          rw [Finset.sum_eq_single P (fun _ _ h ↦ by simp [h])
            (fun h ↦ absurd (Finset.mem_univ P) h)]; simp [P, hpair hij]⟩
      · exact ⟨0, by rw [map_zero]; exact (brQ.map_eq_zero_of_eq ![bQ i, bQ i] (i := 0) (j := 1)
          rfl (by decide)).symm⟩
      · let P : CochainIdx (ULift.{u} (Fin b)) 2 := ⟨{j, i}, Finset.card_pair hji.ne⟩
        have hsw := brQ.map_swap ![bQ j, bQ i] (by decide : (0 : Fin 2) ≠ 1)
        rw [show ![bQ j, bQ i] ∘ Equiv.swap (0 : Fin 2) 1 = ![bQ i, bQ j] from by
          funext t; fin_cases t <;> rfl] at hsw
        exact ⟨Pi.single (M := fun _ ↦ k) P (-1), by
          change ∑ P', (Pi.single (M := fun _ ↦ k) P (-1) P') • _ = _
          rw [Finset.sum_eq_single P (fun _ _ h ↦ by simp [h])
            (fun h ↦ absurd (Finset.mem_univ P) h)]; simp [P, hpair hji, hsw]⟩
    rintro ⟨z, hz⟩
    let S : LieSubmodule k L L :=
      { (LinearMap.range pMap).map I.toSubmodule.subtype with
        lie_mem := fun {x m} hm ↦ by
          obtain ⟨w, _, rfl⟩ := hm; change ⁅x, w.val⁆ ∈ _
          rw [← lie_skew, twoStep_central h2 w.property x, neg_zero]; exact Submodule.zero_mem _ }
    have hI_le : I ≤ S := by
      dsimp only [I]; rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lie_le_iff]; intro x _ y _
      exact ⟨⟨⁅x, y⁆, by
        dsimp only [I]; rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial trivial⟩, hbr_mem x y, rfl⟩
    obtain ⟨w, hw, heq⟩ := hI_le hz
    exact (Subtype.ext heq : w = ⟨z, hz⟩) ▸ hw
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi k, card_cochainIdx_eq, Fintype.card_ulift, Fintype.card_fin] at hle
  have h2b := two_mul_choose_two b; linarith

/-- Upper bound `b_2^basic(L) + dim [L, L] ≤ C(b, 2)` for a 2-step nilpotent Lie algebra. -/
private lemma twoStep_basicBetti_two_add_le [Module.Finite k L]
    (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    basicBetti k L 2 + Module.finrank k (LieModule.lowerCentralSeries k L L 1) ≤
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1)).choose 2 := by
  let I := LieModule.lowerCentralSeries k L L 1; let Q := L ⧸ I
  let q := (LieIdeal.mkQ I).toLinearMap; set b := Module.finrank k Q
  let bQ := (Module.finBasis k Q).reindex Equiv.ulift.{u}.symm
  let brQ := twoStepBracket (k' := k) h2
  have : Module.Finite k (cochain k Q k 2) := finite_cochain _
  have : Module.Finite k (cochain k L k 2) := finite_cochain _
  have : Module.Finite k (ceCohomologyQuot k L k 2) := inferInstance
  have hdim_dom : Module.finrank k (cochain k Q k 2) = b.choose 2 := by
    change Module.finrank k (cochain k Q (TrivialLieModule k Q k) 2) = b.choose 2
    rw [Module.finrank_eq_card_basis (cochainBasis bQ 2), card_cochainIdx_eq,
      Fintype.card_ulift, Fintype.card_fin]
  let d1 : (I →ₗ[k] k) →ₗ[k] cochain k Q k 2 :=
    { toFun := fun ψ ↦ ψ.compAlternatingMap brQ
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  have hd1_inj : Function.Injective d1 := by
    rw [injective_iff_map_eq_zero]; intro ψ hψ; apply LinearMap.ext; rintro ⟨z, hz⟩
    let S : LieSubmodule k L L :=
      { carrier := { w : L | ∃ hw : w ∈ I, ψ ⟨w, hw⟩ = 0 }
        add_mem' := fun {a1 b1} ⟨ha, h1⟩ ⟨hb, h2⟩ ↦ ⟨I.add_mem ha hb, by
          have : (⟨a1 + b1, I.add_mem ha hb⟩ : I) = ⟨a1, ha⟩ + ⟨b1, hb⟩ := rfl
          rw [this, map_add, h1, h2, add_zero]⟩
        zero_mem' := ⟨I.zero_mem, map_zero ψ⟩
        smul_mem' := fun r {a1} ⟨ha, h1⟩ ↦ ⟨I.smul_mem r ha, by
          have : (⟨r • a1, I.smul_mem r ha⟩ : I) = r • ⟨a1, ha⟩ := rfl
          rw [this, map_smul, h1, smul_zero]⟩
        lie_mem := fun {x w} ⟨ha, _⟩ ↦ by
          rw [← lie_skew, twoStep_central h2 ha x, neg_zero]; exact ⟨I.zero_mem, map_zero ψ⟩ }
    have hI_le : I ≤ S := by
      dsimp only [I]; rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lie_le_iff]; intro x _ y _
      refine ⟨by dsimp only [I]; rw [LieModule.lowerCentralSeries_succ]
                 exact LieSubmodule.lie_mem_lie trivial trivial, ?_⟩
      have h0 : ψ (brQ ![q x, q y]) = 0 := congrArg (fun α : cochain k Q k 2 ↦ α ![q x, q y]) hψ
      have hwd : brQ ![q x, q y] = ⟨⁅x, y⁆, by
          rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial trivial⟩ :=
        Subtype.ext (twoStep_bracket_eq_of_mkQ_eq h2
          (Submodule.Quotient.mk_surjective _ (q x)).choose_spec
          (Submodule.Quotient.mk_surjective _ (q y)).choose_spec)
      rwa [hwd] at h0
    exact (hI_le hz).2
  have hd1_mem : ∀ ψ : I →ₗ[k] k, d1 ψ ∈ LinearMap.ker (abPullbackMap k L 2) := fun ψ ↦ by
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk
      (p := (ceCoboundaries k L k 2).comap (ceCocycles k L k 2).subtype) _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl I.toSubmodule
    let γ : cochain k L k 1 :=
      { toFun := fun v ↦ -(ψ (I.toSubmodule.projectionOnto C hC (v 0)))
        map_update_add' := fun _ i _ _ ↦ by
          have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi; simp [map_add]; ring
        map_update_smul' := fun _ i _ _ ↦ by
          have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi; simp [map_smul]
        map_eq_zero_of_eq' := fun _ i j _ hne ↦ absurd (Fin.ext (by omega : i.val = j.val)) hne }
    refine ⟨γ, ?_⟩; ext v; rw [ceDifferential_succ_apply_of_isTrivial]
    rw [Finset.sum_eq_single ⟨(0, 1), by decide⟩]
    · have hbr_I : ⁅v 0, v 1⁆ ∈ I := by
        dsimp only [I]; rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial trivial
      change (-1 : ℤ) ^ (0 + 1) • (-(ψ (I.toSubmodule.projectionOnto C hC ⁅v 0, v 1⁆))) =
        ψ (brQ (q ∘ v))
      rw [show I.toSubmodule.projectionOnto C hC ⁅v 0, v 1⁆ = ⟨⁅v 0, v 1⁆, hbr_I⟩ from
        Submodule.projectionOnto_apply_left hC ⟨⁅v 0, v 1⁆, hbr_I⟩,
        pow_one, neg_one_smul, neg_neg]
      exact congrArg ψ (Subtype.ext (twoStep_bracket_eq_of_mkQ_eq h2
        (Submodule.Quotient.mk_surjective _ (q (v 0))).choose_spec.symm
        (Submodule.Quotient.mk_surjective _ (q (v 1))).choose_spec.symm))
    · rintro ⟨⟨a, b1⟩, hab⟩ _ hne; rcases a with ⟨av, ha⟩; rcases b1 with ⟨bv, hb⟩
      have : av = 0 ∧ bv = 1 := by have : av < bv := hab; omega
      exact absurd (Subtype.ext (Prod.ext (Fin.ext this.1) (Fin.ext this.2))) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hker_dim : Module.finrank k I ≤ Module.finrank k (LinearMap.ker (abPullbackMap k L 2)) := by
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict _ d1 hd1_mem) (fun _ _ h ↦ hd1_inj (congrArg Subtype.val h))
    rwa [Subspace.dual_finrank_eq] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (abPullbackMap k L 2)
  rw [hdim_dom] at hrn
  have : basicBetti k L 2 = Module.finrank k (LinearMap.range (abPullbackMap k L 2)) := rfl
  have : Module.finrank k I = Module.finrank k (LieModule.lowerCentralSeries k L L 1) := rfl
  omega

/-- Lower bound `C(α, 2) ≤ b_2^basic(L)` via cup product with complementary `(α - 2)`-forms. -/
private lemma choose_two_le_basicBetti_two [Module.Finite k L] {α : ℕ} (hα2 : 2 ≤ α)
    (bQ : Module.Basis (ULift.{u} (Fin (Module.finrank k
      (L ⧸ LieModule.lowerCentralSeries k L L 1)))) k
      (L ⧸ LieModule.lowerCentralSeries k L L 1))
    (T₀ : CochainIdx (ULift.{u} (Fin (Module.finrank k
      (L ⧸ LieModule.lowerCentralSeries k L L 1)))) α)
    (hT₀ : abPullbackMap k L α (bCochain bQ T₀) ≠ 0) :
    α.choose 2 ≤ basicBetti k L 2 := by
  let Q := L ⧸ LieModule.lowerCentralSeries k L L 1
  let q := (LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)).toLinearMap
  let b := Module.finrank k Q
  let Pairs := { P : Finset (ULift.{u} (Fin b)) // P ⊆ T₀.val ∧ P.card = 2 }
  have hcard_pairs : Fintype.card Pairs = α.choose 2 := by
    rw [Fintype.card_subtype,
      show (Finset.univ.filter fun P : Finset (ULift.{u} (Fin b)) ↦ P ⊆ T₀.val ∧ P.card = 2) =
        T₀.val.powersetCard 2 by ext P; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, T₀.property]
  let emb : (Pairs → k) →ₗ[k] basicCohomology k L 2 :=
    { toFun := fun f ↦ ⟨∑ P, f P • abPullbackMap k L 2 (bCochain bQ ⟨P.val, P.property.2⟩),
        Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ ⟨_, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl)
      map_smul' := fun r f ↦ Subtype.ext (by
        change ∑ P, (r * f P) • _ = r • ∑ P, f P • _
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul r _ _) }
  have hinj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]; intro f hf
    let β₂ : cochain k Q k 2 := ∑ P, f P • bCochain bQ ⟨P.val, P.property.2⟩
    have hcob : β₂.compLinearMap q ∈ ceCoboundaries k L k 2 := by
      have hq : abPullbackMap k L 2 β₂ = 0 := by
        change abPullbackMap k L 2 (∑ P, f P • bCochain bQ ⟨P.val, P.property.2⟩) = 0
        rw [map_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _).trans (congrArg Subtype.val hf)
      have hq' : Submodule.Quotient.mk
          (p := (ceCoboundaries k L k 2).comap (ceCocycles k L k 2).subtype)
          (⟨β₂.compLinearMap q, abPullback_mem_ceCocycles k L 2 β₂⟩ : ceCocycles k L k 2) = 0 := hq
      exact (Submodule.Quotient.mk_eq_zero
        ((ceCoboundaries k L k 2).comap (ceCocycles k L k 2).subtype)).mp hq'
    obtain ⟨γ, hγ⟩ := hcob; funext P₀
    let Q₀ : CochainIdx (ULift.{u} (Fin b)) (α - 2) := ⟨T₀.val \ P₀.val, by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr P₀.property.1, T₀.property, P₀.property.2]⟩
    have hcup_cob : (scalarCup k Q 2 (α - 2) β₂ (bCochain bQ Q₀)).compLinearMap q ∈
        ceCoboundaries k L k (2 + (α - 2)) := by
      rw [scalarCup_compLinearMap q 2 (α - 2) β₂ (bCochain bQ Q₀), ← hγ]
      have hleib := ceDifferential_cupProduct (LinearMap.mul k k)
        (fun _ _ _ ↦ by simp [trivial_lie_zero]) 1 (α - 2) γ ((bCochain bQ Q₀).compLinearMap q)
      have hcoc : ceDifferential k L k (α - 2) ((bCochain bQ Q₀).compLinearMap q) = 0 :=
        abPullback_mem_ceCocycles k L (α - 2) (bCochain bQ Q₀)
      rw [hcoc, map_zero, AlternatingMap.domDomCongr_zero, smul_zero, add_zero] at hleib
      have hEq : (1 + (α - 2)) + 1 = 2 + (α - 2) := by omega
      have hfun : scalarCup k L 2 (α - 2) (ceDifferential k L k 1 γ)
          ((bCochain bQ Q₀).compLinearMap q) =
          (ceDifferential k L k (1 + (α - 2))
            (scalarCup k L 1 (α - 2) γ ((bCochain bQ Q₀).compLinearMap q))).domDomCongr
            (finCongr hEq) := by
        ext v; have hv := congrArg (fun ω : L [⋀^Fin (1 + (α - 2) + 1)]→ₗ[k] k ↦
          ω (v ∘ finCongr hEq)) hleib
        simpa [scalarCup, AlternatingMap.domDomCongr_apply, Function.comp_def] using hv.symm
      rw [hfun]
      exact (by rintro _ _ rfl ω hω; simpa using hω : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂)
        (ω : L [⋀^Fin m₁]→ₗ[k] k), ω ∈ ceCoboundaries k L k m₁ →
        ω.domDomCongr (finCongr h) ∈ ceCoboundaries k L k m₂)
        hEq _ (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    have hcup_eval : abPullbackMap k L (2 + (α - 2))
        (scalarCup k Q 2 (α - 2) β₂ (bCochain bQ Q₀)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hcup_cob
    have hsum_cup : scalarCup k Q 2 (α - 2) β₂ (bCochain bQ Q₀) =
        f P₀ • scalarCup k Q 2 (α - 2) (bCochain bQ ⟨P₀.val, P₀.property.2⟩) (bCochain bQ Q₀) := by
      rw [show β₂ = ∑ P, f P • (bCochain bQ ⟨P.val, P.property.2⟩ : cochain k Q k 2) from rfl,
        map_sum, LinearMap.sum_apply, Finset.sum_eq_single P₀]
      · rw [map_smul, LinearMap.smul_apply]
      · intro P _ hne
        have hnd : ¬Disjoint P.val Q₀.val := fun hd ↦ hne (Subtype.ext (
          Finset.eq_of_subset_of_card_le (fun x hx ↦ by
            by_contra hnot
            exact Finset.disjoint_left.mp hd hx (Finset.mem_sdiff.mpr ⟨P.property.1 hx, hnot⟩))
          (by rw [P₀.property.2, P.property.2])))
        rw [map_smul, LinearMap.smul_apply,
          (scalarCup_bCochain bQ ⟨P.val, P.property.2⟩ Q₀).1 hnd, smul_zero]
      · intro h; exact absurd (Finset.mem_univ P₀) h
    obtain ⟨s, hs⟩ := (scalarCup_bCochain bQ ⟨P₀.val, P₀.property.2⟩ Q₀).2 Finset.disjoint_sdiff
    have hT_eq : (⟨P₀.val ∪ Q₀.val, by
        rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, P₀.property.2, Q₀.property]⟩ :
        CochainIdx (ULift.{u} (Fin b)) (2 + (α - 2))) = ⟨T₀.val, by rw [T₀.property]; omega⟩ :=
      Subtype.ext (Finset.union_sdiff_of_subset P₀.property.1)
    rw [hsum_cup, hs, hT_eq, map_smul, map_smul] at hcup_eval
    have hs_ne : (s : k) ≠ 0 := by rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
    have hT₀' : abPullbackMap k L (2 + (α - 2))
        (bCochain bQ ⟨T₀.val, by rw [T₀.property]; omega⟩) ≠ 0 := by
      have hEq : 2 + (α - 2) = α := by omega
      have haux : ∀ (m : ℕ) (h : m = α) (hc : T₀.val.card = m),
          abPullbackMap k L m (bCochain bQ ⟨T₀.val, hc⟩) ≠ 0 := by
        intro m h hc; subst h; exact fun hz ↦ hT₀ (by
          rw [show T₀ = ⟨T₀.val, hc⟩ from Subtype.ext rfl]; exact hz)
      exact haux (2 + (α - 2)) hEq (by rw [T₀.property]; omega)
    exact (smul_eq_zero.mp hcup_eval).resolve_right (smul_ne_zero hs_ne hT₀')
  have : Module.Finite k (cochain k L k 2) := finite_cochain _
  have : Module.Finite k (ceCohomologyQuot k L k 2) := inferInstance
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi k, hcard_pairs] at hle

/-- For any finite-dimensional 2-step nilpotent Lie algebra `L` over any field `k` with
`d = dim_k L` and `b = dim_k (L ⧸ [L, L]) = b_1(L)`,
`α(L)^2 - α(L) ≤ b^2 + b - 2d` (AGGHK 2026b, Theorem 27). -/
theorem lieIndepNum_sq_sub_le [Module.Finite k L]
    (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    ((lieIndepNum k L : ℤ) ^ 2 - (lieIndepNum k L : ℤ)) ≤
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℤ) ^ 2 +
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℤ) -
      2 * (Module.finrank k L : ℤ) := by
  let I := LieModule.lowerCentralSeries k L L 1; let Q := L ⧸ I
  have hdim_I : Module.finrank k I + Module.finrank k Q = Module.finrank k L := by
    have h := Submodule.finrank_quotient_add_finrank I.toSubmodule; rw [add_comm] at h; exact h
  set α := lieIndepNum k L; set b := Module.finrank k Q
  set d := Module.finrank k L; set c := Module.finrank k I
  have h2c_le : 2 * c ≤ b * (b - 1) := twoStep_two_mul_derived_le k L h2
  by_cases hα : α ≤ 1
  · have hα0 : (α : ℤ) ^ 2 - (α : ℤ) = 0 := by interval_cases α <;> norm_num
    rw [hα0, show (b : ℤ) ^ 2 + (b : ℤ) - 2 * (d : ℤ) = (b : ℤ) * ((b : ℤ) - 1) - 2 * (c : ℤ) by
      have : (d : ℤ) = (c : ℤ) + (b : ℤ) := by exact_mod_cast hdim_I.symm
      rw [this]; ring]
    have : 2 * (c : ℤ) ≤ (b : ℤ) * ((b : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos b with hb0 | hbpos
      · have h0' : c = 0 := by have := h2c_le; rw [hb0] at this; simpa using this
        rw [hb0, h0']; norm_num
      · have h' : (2 * c : ℤ) ≤ (b * (b - 1) : ℕ) := by exact_mod_cast h2c_le
        rwa [Nat.cast_mul, Nat.cast_sub hbpos] at h'
    linarith
  · have hα2 : 2 ≤ α := by omega
    let bQ := (Module.finBasis k Q).reindex Equiv.ulift.{u}.symm
    have _ : Nontrivial (basicCohomology k L α) :=
      Module.nontrivial_of_finrank_pos (basicBetti_lieIndepNum_pos k L)
    obtain ⟨⟨_, ⟨β, rfl⟩⟩, hne⟩ := exists_ne (0 : basicCohomology k L α)
    obtain ⟨T₀, hT₀⟩ : ∃ T : CochainIdx (ULift.{u} (Fin b)) α,
        abPullbackMap k L α (bCochain bQ T) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne; apply Subtype.ext; change abPullbackMap k L α β = 0
      rw [cochain_eq_sum_bCochain bQ β, map_sum]
      exact Finset.sum_eq_zero fun T _ ↦ by rw [map_smul, hall T, smul_zero]
    have hb2_upper := twoStep_basicBetti_two_add_le k L h2
    have hchoose_le := choose_two_le_basicBetti_two k L hα2 bQ T₀ hT₀
    have h2b := two_mul_choose_two α; have h2b' := two_mul_choose_two b
    have hbc : b = Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) ∧
        c = Module.finrank k (LieModule.lowerCentralSeries k L L 1) := ⟨rfl, rfl⟩
    have hnat : α * (α - 1) + 2 * c ≤ b * (b - 1) := by
      rw [← hbc.1, ← hbc.2] at hb2_upper; omega
    have hb_ge1 : 1 ≤ b := by
      have := Finset.card_le_univ T₀.val
      rw [T₀.property, Fintype.card_ulift, Fintype.card_fin] at this; omega
    have hd_eq : (d : ℤ) = (c : ℤ) + (b : ℤ) := by exact_mod_cast hdim_I.symm
    have hnat_z : (α : ℤ) * ((α : ℤ) - 1) + 2 * (c : ℤ) ≤ (b : ℤ) * ((b : ℤ) - 1) := by
      have h' : ((α * (α - 1) + 2 * c : ℕ) : ℤ) ≤ ((b * (b - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ α), Nat.cast_sub hb_ge1] at h'
      exact h'
    linarith

/-- **AGGHK (2026b), Theorem 27** (real form): `α(L) ≤ 1/2 + √(1/4 + b^2 + b - 2d)`. -/
theorem lieIndepNum_real_upper_bound [Module.Finite k L]
    (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    (lieIndepNum k L : ℝ) ≤ (1 : ℝ) / 2 + Real.sqrt ((1 : ℝ) / 4 +
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) ^ 2 +
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) -
      2 * (Module.finrank k L : ℝ)) := by
  have hr : (lieIndepNum k L : ℝ) ^ 2 - (lieIndepNum k L : ℝ) ≤
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) ^ 2 +
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) -
      2 * (Module.finrank k L : ℝ) := by exact_mod_cast lieIndepNum_sq_sub_le k L h2
  linarith [Real.le_sqrt_of_sq_le (show ((lieIndepNum k L : ℝ) - (1 : ℝ) / 2) ^ 2 ≤
    (1 : ℝ) / 4 + (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) ^ 2 +
    (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) -
    2 * (Module.finrank k L : ℝ) by linarith)]

/-- **AGGHK (2026b), Corollary 28**: for every abelian subalgebra `H` of a finite-dimensional
2-step nilpotent `L`, `dim_k H ≤ 1/2 + √(1/4 + b^2 + b - 2d) + d - b`. -/
theorem finrank_abelianSubalgebra_real_upper_bound [Module.Finite k L]
    (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0)
    (H : LieSubalgebra k L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    (Module.finrank k H : ℝ) ≤ (1 : ℝ) / 2 + Real.sqrt ((1 : ℝ) / 4 +
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) ^ 2 +
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) -
      2 * (Module.finrank k L : ℝ)) +
      (Module.finrank k L : ℝ) -
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) := by
  have h1 := finrank_abelianSubalgebra_le_lieIndepNum_add k L H hH
  have h2' := lieIndepNum_real_upper_bound k L h2
  have hble : Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) ≤ Module.finrank k L :=
    Nat.le_of_add_right_le (Submodule.finrank_quotient_add_finrank
      (LieModule.lowerCentralSeries k L L 1).toSubmodule).le
  have hr : (Module.finrank k H : ℝ) +
      (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) : ℝ) ≤
      (lieIndepNum k L : ℝ) + (Module.finrank k L : ℝ) := by
    exact_mod_cast (by
      have h1' := Nat.add_le_add_right h1
        (Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1))
      rwa [Nat.sub_add_cancel (hble.trans (Nat.le_add_left _ _))] at h1' :
      Module.finrank k H + Module.finrank k (L ⧸ LieModule.lowerCentralSeries k L L 1) ≤
      lieIndepNum k L + Module.finrank k L)
  linarith
end AGGHKBounds
end DaniMainkar
