/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CupProduct

/-!
# The Chevalley–Eilenberg cohomology ring

Descends the cochain-level cup product `cupProduct` and `scalarCup` to cohomology
`ceCohomology R L M n` over any commutative ring `R`, proving graded-commutativity,
associativity, and naturality under Lie algebra homomorphisms:

* `LieModule.Cohomology.ceCohomologyEquivQuotient`: `H^n(L, M) ≃ₗ[R] ker d_n ⧸ im d_{n-1}`.
* `LieModule.Cohomology.ceCohomologyCongr`: degree-equality transport.
* `LieModule.Cohomology.ceCohomologyCup`: pairing cup product on cohomology.
* `LieModule.Cohomology.ceCohomologyScalarCup`: scalar-coefficient cup product on cohomology.
* `LieModule.Cohomology.ceCohomologyScalarCup_comm`: graded-commutativity.
* `LieModule.Cohomology.ceCohomologyScalarCup_assoc`: associativity.
* `LieModule.Cohomology.ceCohomologyScalarCup_pullback`: naturality under `pullbackHom`.
-/

@[expose] public section

universe u v

namespace LieModule.Cohomology

section QuotientModel

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type v) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Coboundary submodule `im d_{n-1} ≤ C^n(L, M)` (with `im d_{-1} = ⊥`). -/
def ceCoboundaries : ∀ n : ℕ, Submodule R (cochain R L M n)
  | 0 => ⊥
  | m + 1 => LinearMap.range (ceDifferential R L M m)

/-- Cocycle submodule `ker d_n ≤ C^n(L, M)`. -/
def ceCocycles (n : ℕ) : Submodule R (cochain R L M n) :=
  LinearMap.ker (ceDifferential R L M n)

/-- Concrete quotient model `H^n(L, M) := ker d_n ⧸ im d_{n-1}` over any `CommRing R`. -/
abbrev ceCohomologyQuot (n : ℕ) : Type _ :=
  ceCocycles R L M n ⧸ (ceCoboundaries R L M n).comap (ceCocycles R L M n).subtype

/-- Identification `ceCohomology R L M n ≃ₗ[R] ker d_n ⧸ im d_{n-1}` over any `CommRing R`. -/
noncomputable def ceCohomologyEquivQuotient (n : ℕ) :
    ceCohomology R L M n ≃ₗ[R] ceCohomologyQuot R L M n := by
  let K := ceCochainComplex R L M
  cases n with
  | zero =>
    let Sc := K.sc' ((ComplexShape.up ℕ).prev 0) 0 1
    let e1 : K.homology 0 ≃ₗ[R]
        (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) :=
      (CategoryTheory.ShortComplex.homologyMapIso
        (K.isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl
          ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
        Sc.moduleCatHomologyIso).toLinearEquiv
    have hker : LinearMap.ker Sc.g.hom = ceCocycles R L M 0 := by
      ext α; change (K.d 0 1).hom α = 0 ↔ ceDifferential R L M 0 α = 0
      rw [ceCochainComplex_d]; rfl
    have hr : LinearMap.range Sc.moduleCatToCycles = ⊥ := by
      have hprev : ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
        intro h; have : (ComplexShape.up ℕ).prev 0 + 1 = 0 := h; omega
      apply Submodule.ext; rintro ⟨z, hz⟩
      simp only [LinearMap.mem_range, Submodule.mem_bot]
      constructor
      · rintro ⟨x, hx⟩; apply Subtype.ext
        have hx' : (K.d ((ComplexShape.up ℕ).prev 0) 0).hom x = z :=
          congrArg Subtype.val hx
        rw [K.shape _ _ hprev] at hx'; exact hx'.symm
      · intro h0; exact ⟨0, Subtype.ext (by rw [map_zero]; exact (congrArg Subtype.val h0).symm)⟩
    have hr2 : (ceCoboundaries R L M 0).comap (ceCocycles R L M 0).subtype = ⊥ := by
      apply Submodule.ext; rintro ⟨z, _⟩; simp [ceCoboundaries]
    let fwd : LinearMap.ker Sc.g.hom →ₗ[R] ceCocycles R L M 0 :=
      { toFun := fun x ↦ ⟨x.val, hker ▸ x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let bwd : ceCocycles R L M 0 →ₗ[R] LinearMap.ker Sc.g.hom :=
      { toFun := fun x ↦ ⟨x.val, hker.symm ▸ x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eqv : (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) ≃ₗ[R]
        ceCohomologyQuot R L M 0 :=
      { toFun := Submodule.liftQ _
          ((Submodule.mkQ _).comp fwd) fun x hx ↦ by
            rw [hr, Submodule.mem_bot] at hx; subst hx; simp
        invFun := Submodule.liftQ _
          ((Submodule.mkQ _).comp bwd) fun x hx ↦ by
            rw [hr2, Submodule.mem_bot] at hx; subst hx; simp
        left_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
        right_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
        map_add' := fun x y ↦ by
          induction x using Quotient.inductionOn
          induction y using Quotient.inductionOn; rfl
        map_smul' := fun r x ↦ by induction x using Quotient.inductionOn; rfl }
    exact e1 ≪≫ₗ eqv
  | succ m =>
    let Sc := K.sc' m (m + 1) (m + 2)
    let e1 : K.homology (m + 1) ≃ₗ[R]
        (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) :=
      (CategoryTheory.ShortComplex.homologyMapIso
        (K.isoSc' m (m + 1) (m + 2) ((ComplexShape.up ℕ).prev_eq' rfl)
          ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫ Sc.moduleCatHomologyIso).toLinearEquiv
    have hker : LinearMap.ker Sc.g.hom = ceCocycles R L M (m + 1) := by
      ext α; change (K.d (m + 1) (m + 2)).hom α = 0 ↔ ceDifferential R L M (m + 1) α = 0
      rw [ceCochainComplex_d]; rfl
    have hcob : ∀ z : cochain R L M (m + 1),
        (∃ x, (K.d m (m + 1)).hom x = z) ↔ z ∈ ceCoboundaries R L M (m + 1) := fun z ↦ by
      change (∃ x, (K.d m (m + 1)).hom x = z) ↔ ∃ x, ceDifferential R L M m x = z
      rw [ceCochainComplex_d]; rfl
    let fwd : LinearMap.ker Sc.g.hom →ₗ[R] ceCocycles R L M (m + 1) :=
      { toFun := fun x ↦ ⟨x.val, hker ▸ x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let bwd : ceCocycles R L M (m + 1) →ₗ[R] LinearMap.ker Sc.g.hom :=
      { toFun := fun x ↦ ⟨x.val, hker.symm ▸ x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eqv : (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) ≃ₗ[R]
        ceCohomologyQuot R L M (m + 1) :=
      { toFun := Submodule.liftQ _
          ((Submodule.mkQ _).comp fwd) fun x hx ↦ by
            obtain ⟨y, hy⟩ := hx
            change Submodule.Quotient.mk (fwd x) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact (hcob x.val).mp ⟨y, congrArg Subtype.val hy⟩
        invFun := Submodule.liftQ _
          ((Submodule.mkQ _).comp bwd) fun x hx ↦ by
            obtain ⟨y, hy⟩ := (hcob x.val).mpr hx
            change Submodule.Quotient.mk (bwd x) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨y, Subtype.ext hy⟩
        left_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
        right_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
        map_add' := fun x y ↦ by
          induction x using Quotient.inductionOn
          induction y using Quotient.inductionOn; rfl
        map_smul' := fun r x ↦ by induction x using Quotient.inductionOn; rfl }
    exact e1 ≪≫ₗ eqv

/-- Helper: `domDomCongr (finCongr h)` commutes with `ceDifferential`. -/
lemma ceDifferential_domDomCongr_finCongr {p q : ℕ} (h : p = q)
    (α : cochain R L M p) :
    ceDifferential R L M q (α.domDomCongr (finCongr h)) =
      (ceDifferential R L M p α).domDomCongr (finCongr (congrArg (· + 1) h)) := by
  subst h; ext v; rfl

/-- Degree-equality transport on `ceCohomologyQuot`. -/
def ceCohomologyQuotCongr {p q : ℕ} (h : p = q) :
    ceCohomologyQuot R L M p ≃ₗ[R] ceCohomologyQuot R L M q := by
  subst h; exact LinearEquiv.refl R _

/-- Degree-equality transport on `ceCohomology`. -/
noncomputable def ceCohomologyCongr {p q : ℕ} (h : p = q) :
    ceCohomology R L M p ≃ₗ[R] ceCohomology R L M q :=
  ceCohomologyEquivQuotient R L M p ≪≫ₗ ceCohomologyQuotCongr R L M h ≪≫ₗ
    (ceCohomologyEquivQuotient R L M q).symm

/-- Action of `ceCohomologyQuotCongr` on a cocycle class. -/
lemma ceCohomologyQuotCongr_mk {p q : ℕ} (h : p = q) (α : ceCocycles R L M p) :
    ceCohomologyQuotCongr R L M h (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk
        ⟨α.val.domDomCongr (finCongr h), by
          change ceDifferential R L M q _ = 0
          rw [ceDifferential_domDomCongr_finCongr, α.property]
          ext v; rfl⟩ := by
  subst h
  change Submodule.Quotient.mk α = _
  congr 1

end QuotientModel

section CupOnCohomology

variable (R : Type v) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Helper: `cupProduct` of two cocycles is a cocycle. -/
lemma cupProduct_mem_cocycles
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ)
    (p q : ℕ) (α : ceCocycles R L M₁ p) (β : ceCocycles R L M₂ q) :
    cupProduct R L μ p q α.val β.val ∈ ceCocycles R L M₃ (p + q) := by
  change ceDifferential R L M₃ (p + q) (cupProduct R L μ p q α.val β.val) = 0
  rw [ceDifferential_cupProduct μ hμ p q α.val β.val, α.property, β.property,
    map_zero, LinearMap.zero_apply, map_zero]
  ext v; simp

/-- Helper: `cupProduct` of a coboundary and a cocycle is a coboundary. -/
private lemma cupProduct_mem_coboundaries_left
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ)
    (p q : ℕ) (α : cochain R L M₁ p) (hα : α ∈ ceCoboundaries R L M₁ p)
    (β : ceCocycles R L M₂ q) :
    cupProduct R L μ p q α β.val ∈ ceCoboundaries R L M₃ (p + q) := by
  cases p with
  | zero =>
    rw [ceCoboundaries, Submodule.mem_bot] at hα
    subst hα; rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨γ, rfl⟩ := hα
    have hleib := ceDifferential_cupProduct μ hμ m q γ β.val
    rw [β.property, map_zero] at hleib
    have hmem_cob : ∀ {a b : ℕ} (h : a = b) (x : cochain R L M₃ a),
        x ∈ ceCoboundaries R L M₃ a → x.domDomCongr (finCongr h) ∈ ceCoboundaries R L M₃ b :=
      fun h x hx ↦ by subst h; simpa using hx
    have hmem : ceDifferential R L M₃ (m + q) (cupProduct R L μ m q γ β.val) ∈
        ceCoboundaries R L M₃ (m + q + 1) := ⟨cupProduct R L μ m q γ β.val, rfl⟩
    have htr := hmem_cob (by omega : m + q + 1 = m + 1 + q) _ hmem
    have heq : (ceDifferential R L M₃ (m + q) (cupProduct R L μ m q γ β.val)).domDomCongr
        (finCongr (by omega : m + q + 1 = m + 1 + q)) =
        cupProduct R L μ (m + 1) q (ceDifferential R L M₁ m γ) β.val := by
      rw [hleib]; ext v
      simp only [AlternatingMap.domDomCongr_apply, add_apply, smul_apply,
        zero_apply, smul_zero, add_zero]
      exact congrArg _ (funext fun k ↦ by simp)
    exact heq ▸ htr

/-- Helper: `cupProduct` of a cocycle and a coboundary is a coboundary. -/
private lemma cupProduct_mem_coboundaries_right
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ)
    (p q : ℕ) (α : ceCocycles R L M₁ p)
    (β : cochain R L M₂ q) (hβ : β ∈ ceCoboundaries R L M₂ q) :
    cupProduct R L μ p q α.val β ∈ ceCoboundaries R L M₃ (p + q) := by
  cases q with
  | zero =>
    rw [ceCoboundaries, Submodule.mem_bot] at hβ
    subst hβ; rw [map_zero]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨γ, rfl⟩ := hβ
    have hleib := ceDifferential_cupProduct μ hμ p m α.val γ
    rw [α.property, map_zero, LinearMap.zero_apply] at hleib
    refine ⟨(-1 : ℤ) ^ p • cupProduct R L μ p m α.val γ, ?_⟩
    change ceDifferential R L M₃ (p + m) ((-1 : ℤ) ^ p • cupProduct R L μ p m α.val γ) = _
    rw [map_zsmul, hleib]
    ext v
    simp only [smul_apply, add_apply, AlternatingMap.domDomCongr_apply, zero_apply, zero_add]
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow,
      one_smul]
    exact congrArg _ (funext fun k ↦ by simp)

/-- Inner map `β ↦ [α ⌣ β]` for a fixed cocycle `α`. -/
def ceCohomologyQuotCupLeft
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ) (p q : ℕ)
    (α : ceCocycles R L M₁ p) :
    ceCohomologyQuot R L M₂ q →ₗ[R] ceCohomologyQuot R L M₃ (p + q) :=
  Submodule.liftQ _
    { toFun := fun β ↦
        Submodule.Quotient.mk ⟨cupProduct R L μ p q α.val β.val,
          cupProduct_mem_cocycles R L μ hμ p q α β⟩
      map_add' := fun β₁ β₂ ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun r β ↦ by
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul _ _ _ }
    (fun β hβ ↦ by
      change Submodule.Quotient.mk
        (⟨cupProduct R L μ p q α.val β.val,
          cupProduct_mem_cocycles R L μ hμ p q α β⟩ : ceCocycles R L M₃ (p + q)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact cupProduct_mem_coboundaries_right R L μ hμ p q α β.val hβ)

@[simp]
lemma ceCohomologyQuotCupLeft_mk
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ) (p q : ℕ)
    (α : ceCocycles R L M₁ p) (β : ceCocycles R L M₂ q) :
    ceCohomologyQuotCupLeft R L μ hμ p q α (Submodule.Quotient.mk β) =
      Submodule.Quotient.mk ⟨cupProduct R L μ p q α.val β.val,
        cupProduct_mem_cocycles R L μ hμ p q α β⟩ := rfl

/-- Cup product on quotient cohomology `ceCohomologyQuot` for an `L`-equivariant pairing `μ`. -/
def ceCohomologyQuotCup
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ) (p q : ℕ) :
    ceCohomologyQuot R L M₁ p →ₗ[R] ceCohomologyQuot R L M₂ q →ₗ[R]
      ceCohomologyQuot R L M₃ (p + q) :=
  Submodule.liftQ _
    { toFun := ceCohomologyQuotCupLeft R L μ hμ p q
      map_add' := fun α₁ α₂ ↦ by
        apply LinearMap.ext; intro y; induction y using Quotient.inductionOn with | _ β
        change ceCohomologyQuotCupLeft R L μ hμ p q (α₁ + α₂) (Submodule.Quotient.mk β) =
          ceCohomologyQuotCupLeft R L μ hμ p q α₁ (Submodule.Quotient.mk β) +
          ceCohomologyQuotCupLeft R L μ hμ p q α₂ (Submodule.Quotient.mk β)
        simp only [ceCohomologyQuotCupLeft_mk]
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext
        exact congrArg (fun f ↦ f β.val) (map_add (cupProduct R L μ p q) α₁.val α₂.val)
      map_smul' := fun r α ↦ by
        apply LinearMap.ext; intro y; induction y using Quotient.inductionOn with | _ β
        change ceCohomologyQuotCupLeft R L μ hμ p q (r • α) (Submodule.Quotient.mk β) =
          r • ceCohomologyQuotCupLeft R L μ hμ p q α (Submodule.Quotient.mk β)
        simp only [ceCohomologyQuotCupLeft_mk]
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        exact congrArg (fun f ↦ f β.val) (map_smul (cupProduct R L μ p q) r α.val) }
    (fun α hα ↦ by
      apply LinearMap.ext; intro y; induction y using Quotient.inductionOn with | _ β
      change ceCohomologyQuotCupLeft R L μ hμ p q α (Submodule.Quotient.mk β) = 0
      rw [ceCohomologyQuotCupLeft_mk, Submodule.Quotient.mk_eq_zero]
      exact cupProduct_mem_coboundaries_left R L μ hμ p q α.val hα β)

@[simp]
lemma ceCohomologyQuotCup_mk
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ) (p q : ℕ)
    (α : ceCocycles R L M₁ p) (β : ceCocycles R L M₂ q) :
    ceCohomologyQuotCup R L μ hμ p q (Submodule.Quotient.mk α) (Submodule.Quotient.mk β) =
      Submodule.Quotient.mk ⟨cupProduct R L μ p q α.val β.val,
        cupProduct_mem_cocycles R L μ hμ p q α β⟩ := rfl

/-- Cup product on `ceCohomology R L M` for any `L`-equivariant pairing `μ`. -/
noncomputable def ceCohomologyCup
    {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ) (p q : ℕ) :
    ceCohomology R L M₁ p →ₗ[R] ceCohomology R L M₂ q →ₗ[R]
      ceCohomology R L M₃ (p + q) :=
  (LinearMap.compl₂ (ceCohomologyQuotCup R L μ hμ p q)
      (ceCohomologyEquivQuotient R L M₂ q).toLinearMap).comp
    (ceCohomologyEquivQuotient R L M₁ p).toLinearMap |>.compr₂
    (ceCohomologyEquivQuotient R L M₃ (p + q)).symm.toLinearMap

section ScalarCup

variable (R : Type v) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable [LieRingModule L R] [LieModule R L R] [LieModule.IsTrivial L R]

omit [LieAlgebra R L] [LieModule R L R] in
lemma mul_isEquivariantPairing :
    IsEquivariantPairing L (LinearMap.mul R R) := by
  intro x a b
  simp [trivial_lie_zero]

/-- Scalar cup product `H^p(L, R) →ₗ[R] H^q(L, R) →ₗ[R] H^{p+q}(L, R)` over any `CommRing R`. -/
def ceCohomologyQuotScalarCup (p q : ℕ) :
    ceCohomologyQuot R L R p →ₗ[R] ceCohomologyQuot R L R q →ₗ[R]
      ceCohomologyQuot R L R (p + q) :=
  ceCohomologyQuotCup R L (LinearMap.mul R R) (mul_isEquivariantPairing R L) p q

/-- Scalar cup product on `ceCohomology R L R` over any `CommRing R`. -/
noncomputable def ceCohomologyScalarCup (p q : ℕ) :
    ceCohomology R L R p →ₗ[R] ceCohomology R L R q →ₗ[R]
      ceCohomology R L R (p + q) :=
  ceCohomologyCup R L (LinearMap.mul R R) (mul_isEquivariantPairing R L) p q

/-- Graded-commutativity of the scalar cup product on `ceCohomologyQuot`. -/
theorem ceCohomologyQuotScalarCup_comm (p q : ℕ)
    (x : ceCohomologyQuot R L R p) (y : ceCohomologyQuot R L R q) :
    ceCohomologyQuotScalarCup R L p q x y =
      (-1 : ℤ) ^ (p * q) •
        ceCohomologyQuotCongr R L R (Nat.add_comm q p)
          (ceCohomologyQuotScalarCup R L q p y x) := by
  induction x using Quotient.inductionOn with | _ α
  induction y using Quotient.inductionOn with | _ β
  change ceCohomologyQuotCup R L (LinearMap.mul R R) (mul_isEquivariantPairing R L) p q
      (Submodule.Quotient.mk α) (Submodule.Quotient.mk β) =
    (-1 : ℤ) ^ (p * q) • ceCohomologyQuotCongr R L R (Nat.add_comm q p)
      (ceCohomologyQuotCup R L (LinearMap.mul R R) (mul_isEquivariantPairing R L) q p
        (Submodule.Quotient.mk β) (Submodule.Quotient.mk α))
  simp only [ceCohomologyQuotCup_mk, ceCohomologyQuotCongr_mk]
  rw [← Submodule.Quotient.mk_smul]
  congr 1; apply Subtype.ext
  exact scalarCup_comm p q α.val β.val

/-- Graded-commutativity of the scalar cup product on `ceCohomology R L R`. -/
theorem ceCohomologyScalarCup_comm (p q : ℕ)
    (x : ceCohomology R L R p) (y : ceCohomology R L R q) :
    ceCohomologyScalarCup R L p q x y =
      (-1 : ℤ) ^ (p * q) •
        ceCohomologyCongr R L R (Nat.add_comm q p)
          (ceCohomologyScalarCup R L q p y x) := by
  apply (ceCohomologyEquivQuotient R L R (p + q)).injective
  simp only [ceCohomologyScalarCup, ceCohomologyCup, ceCohomologyCongr,
    LinearEquiv.trans_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    map_zsmul]
  exact ceCohomologyQuotScalarCup_comm R L p q _ _

/-- Associativity of the scalar cup product on `ceCohomologyQuot`. -/
theorem ceCohomologyQuotScalarCup_assoc (p q r : ℕ)
    (x : ceCohomologyQuot R L R p) (y : ceCohomologyQuot R L R q)
    (z : ceCohomologyQuot R L R r) :
    ceCohomologyQuotCongr R L R (Nat.add_assoc p q r)
      (ceCohomologyQuotScalarCup R L (p + q) r
        (ceCohomologyQuotScalarCup R L p q x y) z) =
      ceCohomologyQuotScalarCup R L p (q + r) x
        (ceCohomologyQuotScalarCup R L q r y z) := by
  induction x using Quotient.inductionOn with | _ α
  induction y using Quotient.inductionOn with | _ β
  induction z using Quotient.inductionOn with | _ γ
  change ceCohomologyQuotCongr R L R (Nat.add_assoc p q r)
      (ceCohomologyQuotCup R L _ _ (p + q) r
        (ceCohomologyQuotCup R L _ _ p q (Submodule.Quotient.mk α) (Submodule.Quotient.mk β))
        (Submodule.Quotient.mk γ)) =
    ceCohomologyQuotCup R L _ _ p (q + r) (Submodule.Quotient.mk α)
      (ceCohomologyQuotCup R L _ _ q r (Submodule.Quotient.mk β) (Submodule.Quotient.mk γ))
  simp only [ceCohomologyQuotCup_mk, ceCohomologyQuotCongr_mk]
  congr 1; apply Subtype.ext
  exact scalarCup_assoc p q r α.val β.val γ.val

/-- Associativity of the scalar cup product on `ceCohomology R L R`. -/
theorem ceCohomologyScalarCup_assoc (p q r : ℕ)
    (x : ceCohomology R L R p) (y : ceCohomology R L R q)
    (z : ceCohomology R L R r) :
    ceCohomologyCongr R L R (Nat.add_assoc p q r)
      (ceCohomologyScalarCup R L (p + q) r
        (ceCohomologyScalarCup R L p q x y) z) =
      ceCohomologyScalarCup R L p (q + r) x
        (ceCohomologyScalarCup R L q r y z) := by
  apply (ceCohomologyEquivQuotient R L R (p + (q + r))).injective
  simp only [ceCohomologyScalarCup, ceCohomologyCup, ceCohomologyCongr,
    LinearEquiv.trans_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact ceCohomologyQuotScalarCup_assoc R L p q r _ _ _

end ScalarCup

end CupOnCohomology

section PullbackNaturality

variable (R : Type v) [CommRing R]

/-- Pullback of `scalarCup` along a Lie algebra homomorphism `f : L₁ →ₗ⁅R⁆ L₂`. -/
lemma scalarCup_compLinearMap {L₁ L₂ : Type v} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (p q : ℕ)
    (α : cochain R L₂ R p) (β : cochain R L₂ R q) :
    (scalarCup R L₂ p q α β).compLinearMap f.toLinearMap =
      scalarCup R L₁ p q (α.compLinearMap f.toLinearMap) (β.compLinearMap f.toLinearMap) := by
  ext v
  simp only [scalarCup, AlternatingMap.compLinearMap_apply, cupProduct, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
  change TensorProduct.lift (LinearMap.mul R R)
      ((α.domCoprod β).toMultilinearMap ((f ∘ v) ∘ finSumFinEquiv)) =
    TensorProduct.lift (LinearMap.mul R R)
      (((α.compLinearMap f.toLinearMap).domCoprod
        (β.compLinearMap f.toLinearMap)).toMultilinearMap (v ∘ finSumFinEquiv))
  rw [AlternatingMap.domCoprod_coe, AlternatingMap.domCoprod_coe, sum_apply, sum_apply,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | _ τ
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, Function.comp_apply,
    AlternatingMap.compLinearMap_apply]
  rfl

/-- Pullback map on `ceCohomologyQuot` induced by a Lie algebra homomorphism `f : L₁ →ₗ⁅R⁆ L₂`. -/
def ceCohomologyQuotPullback {L₁ L₂ : Type v} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂]
    [LieRingModule L₁ R] [LieModule R L₁ R] [LieModule.IsTrivial L₁ R]
    [LieRingModule L₂ R] [LieModule R L₂ R] [LieModule.IsTrivial L₂ R]
    (f : L₁ →ₗ⁅R⁆ L₂) (n : ℕ) :
    ceCohomologyQuot R L₂ R n →ₗ[R] ceCohomologyQuot R L₁ R n :=
  have hd : ∀ (m : ℕ) (α : cochain R L₂ R m),
      ceDifferential R L₁ R m (α.compLinearMap f.toLinearMap) =
        (ceDifferential R L₂ R m α).compLinearMap f.toLinearMap := by
    intro m α
    ext v
    cases m with
    | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
    | succ k =>
      simp only [ceDifferential_succ_apply_of_isTrivial, AlternatingMap.compLinearMap_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 2; funext j; cases j using Fin.cases with
      | zero => exact f.map_lie (v p.val.1) (v p.val.2)
      | succ l => rfl
  Submodule.liftQ _
    { toFun := fun α ↦ Submodule.Quotient.mk ⟨α.val.compLinearMap f.toLinearMap, by
        change ceDifferential R L₁ R n _ = 0
        rw [hd, α.property]; ext v; rfl⟩
      map_add' := fun α₁ α₂ ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]; congr 1
      map_smul' := fun r α ↦ by
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]; congr 1 }
    (fun α hα ↦ by
      change Submodule.Quotient.mk
        (⟨α.val.compLinearMap f.toLinearMap, _⟩ : ceCocycles R L₁ R n) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases n with
      | zero =>
        change α.val = 0 at hα
        change α.val.compLinearMap f.toLinearMap = 0
        rw [hα]; ext v; rfl
      | succ m =>
        obtain ⟨γ, hγ⟩ := hα
        refine ⟨γ.compLinearMap f.toLinearMap, ?_⟩
        rw [hd, hγ]; rfl)

/-- Naturality of the scalar cup product on `ceCohomologyQuot` under Lie algebra homomorphisms. -/
theorem ceCohomologyQuotScalarCup_pullback {L₁ L₂ : Type v} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂]
    [LieRingModule L₁ R] [LieModule R L₁ R] [LieModule.IsTrivial L₁ R]
    [LieRingModule L₂ R] [LieModule R L₂ R] [LieModule.IsTrivial L₂ R]
    (f : L₁ →ₗ⁅R⁆ L₂) (p q : ℕ)
    (x : ceCohomologyQuot R L₂ R p) (y : ceCohomologyQuot R L₂ R q) :
    ceCohomologyQuotPullback R f (p + q) (ceCohomologyQuotScalarCup R L₂ p q x y) =
      ceCohomologyQuotScalarCup R L₁ p q
        (ceCohomologyQuotPullback R f p x)
        (ceCohomologyQuotPullback R f q y) := by
  induction x using Quotient.inductionOn with | _ α
  induction y using Quotient.inductionOn with | _ β
  change ceCohomologyQuotPullback R f (p + q)
      (ceCohomologyQuotCup R L₂ _ _ p q (Submodule.Quotient.mk α) (Submodule.Quotient.mk β)) =
    ceCohomologyQuotCup R L₁ _ _ p q
      (ceCohomologyQuotPullback R f p (Submodule.Quotient.mk α))
      (ceCohomologyQuotPullback R f q (Submodule.Quotient.mk β))
  rw [ceCohomologyQuotCup_mk]
  change Submodule.Quotient.mk _ =
    ceCohomologyQuotCup R L₁ _ _ p q (Submodule.Quotient.mk _) (Submodule.Quotient.mk _)
  rw [ceCohomologyQuotCup_mk]
  congr 1; apply Subtype.ext
  exact scalarCup_compLinearMap R f p q α.val β.val

end PullbackNaturality

end LieModule.Cohomology
