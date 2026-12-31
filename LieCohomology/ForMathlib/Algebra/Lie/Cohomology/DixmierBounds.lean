/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Dixmier
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.PoincareDuality
public import Mathlib.Algebra.Lie.AdjointAction.Basic

/-!
# Dixmier's lower bounds for nilpotent Lie algebra cohomology

Proves Dixmier's theorem (1955, Theorem 1) over an arbitrary field `k` (no characteristic
assumption needed): for every finite-dimensional nilpotent Lie algebra `L` of dimension `d ≥ 2`
and every `1 ≤ p < d`,

`2 ≤ Module.finrank k (ceCohomology k L k p)`.

The proof inducts on `dim L` via a codimension-1 ideal `I ◁ L` containing `[L, L]`, applying the
Dixmier long exact sequence (`dixmierShortExact`, `dixmier_connecting_eq_lieDeriv`) together with
the fact that any nilpotent endomorphism of a nonzero finite-dimensional vector space has both
nonzero kernel and nonzero cokernel.

## Main results

* `LieModule.Cohomology.exists_codimOne_ideal_of_isNilpotent`
* `LieModule.Cohomology.isNilpotent_lieDerivIdeal`
* `LieModule.Cohomology.isNilpotent_lieDerivIdeal_homology`
* `LieModule.Cohomology.dixmier_finrank_eq`
* `LieModule.Cohomology.dixmier_betti_ge_two`
* `LieModule.Cohomology.dixmier_totalBetti_ge`
-/

@[expose] public section

universe u

namespace LieModule.Cohomology

section DixmierBounds

variable {k : Type u} [Field k]

/-- Every nonzero finite-dimensional nilpotent Lie algebra has a codimension-1 ideal with a
`CodimOneSplitting`. -/
theorem exists_codimOne_ideal_of_isNilpotent (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [LieRing.IsNilpotent L]
    (hpos : 0 < Module.finrank k L) :
    ∃ (I : LieIdeal k L) (_ : CodimOneSplitting I),
      Module.finrank k I + 1 = Module.finrank k L := by
  have hlt : LieModule.lowerCentralSeries k L L 1 < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hall : ∀ n : ℕ, LieModule.lowerCentralSeries k L L n = ⊤ := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [LieModule.lowerCentralSeries_succ, ih]
        exact htop
    obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent k L L
    have hbot : (⊤ : LieSubmodule k L L) = ⊥ := (hall N).symm.trans hN
    have : Subsingleton L := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ (⊥ : LieSubmodule k L L) := hbot ▸ trivial
      have hy : y ∈ (⊥ : LieSubmodule k L L) := hbot ▸ trivial
      exact (show x = 0 from hx).trans (show y = 0 from hy).symm
    have h0 := Module.finrank_zero_of_subsingleton (R := k) (M := L)
    omega
  have hsub_lt : (LieModule.lowerCentralSeries k L L 1).toSubmodule < ⊤ := hlt
  obtain ⟨X, _, hXnot⟩ := exists_mem_notMem_of_lt hsub_lt
  let D := (LieModule.lowerCentralSeries k L L 1).toSubmodule
  have hXne : D.mkQ X ≠ 0 := fun hz ↦ hXnot ((Submodule.Quotient.mk_eq_zero D).mp hz)
  let bQ := Module.finBasis k (L ⧸ D)
  have hex : ∃ i, bQ.repr (D.mkQ X) i ≠ 0 := by
    by_contra h; push Not at h
    exact hXne (bQ.repr.injective (by ext i; simpa using h i))
  obtain ⟨i₀, hi₀⟩ := hex
  let ψ : (L ⧸ D) →ₗ[k] k := bQ.coord i₀
  have hψ : ψ (D.mkQ X) ≠ 0 := hi₀
  let φ : L →ₗ[k] k := ((ψ (D.mkQ X))⁻¹ • ψ).comp D.mkQ
  have hφX : φ X = 1 := by
    change (ψ (D.mkQ X))⁻¹ * ψ (D.mkQ X) = 1
    exact inv_mul_cancel₀ hψ
  have hD_le : D ≤ LinearMap.ker φ := fun y hy ↦ by
    change (ψ (D.mkQ X))⁻¹ * ψ (Submodule.Quotient.mk y) = 0
    rw [(Submodule.Quotient.mk_eq_zero D).mpr hy, map_zero, mul_zero]
  let I : LieIdeal k L :=
    { carrier := LinearMap.ker φ
      add_mem' := (LinearMap.ker φ).add_mem
      zero_mem' := (LinearMap.ker φ).zero_mem
      smul_mem' := fun r x hx ↦ (LinearMap.ker φ).smul_mem r hx
      lie_mem := fun {x y} _ ↦ hD_le (by
        change ⁅x, y⁆ ∈ LieModule.lowerCentralSeries k L L 1
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial trivial) }
  let s : CodimOneSplitting I :=
    { X := X
      φ := φ
      φ_X := hφX
      ker_φ := rfl }
  have hsurj : Function.Surjective φ := fun r ↦ ⟨r • X, by rw [map_smul, hφX, smul_eq_mul, mul_one]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
  exact ⟨I, s, by change Module.finrank k (LinearMap.ker φ) + 1 = _; omega⟩

/-- The induced Lie derivative `lieDerivIdeal k s p` is nilpotent whenever `ad s.X` is nilpotent
on `I`. -/
theorem isNilpotent_lieDerivIdeal {L : Type u} [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    {I : LieIdeal k L} (s : CodimOneSplitting I)
    (hX : _root_.IsNilpotent (LieAlgebra.ad k L s.X)) (p : ℕ) :
    _root_.IsNilpotent (lieDerivIdeal (R := k) (L := L) k s p) := by
  let adI : I →ₗ[k] I :=
    { toFun := fun y ↦ ⟨⁅s.X, (y : L)⁆, I.lie_mem y.property⟩
      map_add' := fun a b ↦ Subtype.ext (lie_add s.X a.val b.val)
      map_smul' := fun r a ↦ Subtype.ext (lie_smul r s.X a.val) }
  obtain ⟨N, hN⟩ := hX
  have hadI_pow : adI ^ N = 0 := by
    refine LinearMap.ext fun y ↦ Subtype.ext ?_
    have hcoe : ∀ m : ℕ, ((adI ^ m) y : L) = ((LieAlgebra.ad k L s.X) ^ m) y.val := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ']
        change ⁅s.X, ((adI ^ m) y : L)⁆ =
          (LieAlgebra.ad k L s.X) (((LieAlgebra.ad k L s.X) ^ m) y.val)
        rw [ih]; rfl
    rw [hcoe N, hN]; rfl
  let MType := MultilinearMap (RingHom.id k) (fun _ : Fin p ↦ ↥I) k
  let slotDeriv (i : Fin p) : Module.End k MType :=
    { toFun := fun f ↦
        { toFun := fun v ↦ f (Function.update v i (adI (v i)))
          map_update_add' := @fun inst v j x y ↦ by
            have : inst = instDecidableEqFin p := Subsingleton.elim _ _; subst this
            by_cases hij : j = i
            · subst hij
              simp only [Function.update_self, Function.update_idem, map_add]
              exact f.map_update_add v j (adI x) (adI y)
            · rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hij),
                Function.update_of_ne (Ne.symm hij), Function.update_comm hij,
                Function.update_comm hij, Function.update_comm hij, f.map_update_add]
          map_update_smul' := @fun inst v j r x ↦ by
            have : inst = instDecidableEqFin p := Subsingleton.elim _ _; subst this
            by_cases hij : j = i
            · subst hij
              simp only [Function.update_self, Function.update_idem, map_smul]
              exact f.map_update_smul v j r (adI x)
            · rw [Function.update_comm hij, Function.update_comm hij,
                Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hij),
                f.map_update_smul] }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hslot_pow : ∀ (i : Fin p) (m : ℕ) (f : MType)
      (v : Fin p → I), ((slotDeriv i ^ m) f) v = f (Function.update v i ((adI ^ m) (v i))) := by
    intro i m; induction m with
    | zero => intro f v; simp
    | succ m ih =>
      intro f v
      change ((slotDeriv i ^ m) (slotDeriv i f)) v = _
      rw [ih]
      change f (Function.update (Function.update v i ((adI ^ m) (v i))) i
        (adI (Function.update v i ((adI ^ m) (v i)) i))) = _
      simp only [Function.update_self, Function.update_idem]
      rw [pow_succ']
      rfl
  have hslot_nil : ∀ i : Fin p, _root_.IsNilpotent (slotDeriv i) := fun i ↦
    ⟨N, LinearMap.ext fun f ↦ MultilinearMap.ext fun v ↦ by
      rw [hslot_pow, hadI_pow, LinearMap.zero_apply,
        f.map_coord_zero i (Function.update_self i 0 v)]
      rfl⟩
  have hcomm : ∀ i j : Fin p, Commute (slotDeriv i) (slotDeriv j) := fun i j ↦ by
    apply LinearMap.ext; intro f; apply MultilinearMap.ext; intro v
    by_cases hij : i = j
    · subst hij; rfl
    · change (slotDeriv i (slotDeriv j f)) v = (slotDeriv j (slotDeriv i f)) v
      change f (Function.update (Function.update v i (adI (v i))) j
          (adI (Function.update v i (adI (v i)) j))) =
        f (Function.update (Function.update v j (adI (v j))) i
          (adI (Function.update v j (adI (v j)) i)))
      rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij, Function.update_comm hij]
  let totalD : Module.End k MType := ∑ i : Fin p, slotDeriv i
  have hsum_nil : ∀ (t : Finset (Fin p)),
      _root_.IsNilpotent (∑ i ∈ t, slotDeriv i) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp [IsNilpotent.zero]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have hc : Commute (slotDeriv a) (∑ i ∈ t, slotDeriv i) :=
        Commute.sum_right _ _ _ fun i _ ↦ hcomm a i
      exact hc.isNilpotent_add (hslot_nil a) ih
  obtain ⟨M, hM⟩ := hsum_nil Finset.univ
  refine ⟨M, LinearMap.ext fun β ↦ AlternatingMap.ext fun v ↦ ?_⟩
  have hstep : ∀ (m : ℕ) (γ : cochain k I k p) (w : Fin p → I),
      ((lieDerivIdeal (R := k) (L := L) k s p ^ m) γ) w =
        (-1 : k) ^ m * ((totalD ^ m) γ.toMultilinearMap) w := by
    intro m; induction m with
    | zero => intro γ w; simp; rfl
    | succ m ih =>
      intro γ w
      change ((lieDerivIdeal (R := k) (L := L) k s p ^ m)
        (lieDerivIdeal (R := k) (L := L) k s p γ)) w = _
      rw [ih]
      have h1 : (lieDerivIdeal (R := k) (L := L) k s p γ).toMultilinearMap =
          (-1 : k) • totalD γ.toMultilinearMap := by
        apply MultilinearMap.ext; intro u
        have hrhs : ((-1 : k) • totalD γ.toMultilinearMap) u =
            (-1 : k) * ∑ i : Fin p, γ (Function.update u i (adI (u i))) := by
          simp only [totalD, smul_apply, LinearMap.sum_apply, sum_apply, smul_eq_mul]
          rfl
        rw [hrhs]
        change (lieDeriv s.X (γ.compLinearMap s.projI)) (I.incl ∘ u) = _
        rw [lieDeriv_apply, trivial_lie_zero, zero_sub, neg_one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change γ (s.projI ∘ Function.update (I.incl ∘ u) i ⁅s.X, (u i : L)⁆) = _
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.comp_apply, Function.update_self]
          exact s.projI_coe_mem (adI (u j))
        · simp only [Function.comp_apply, Function.update_of_ne hj]
          exact s.projI_coe_mem (u j)
      rw [h1, map_smul, smul_apply, smul_eq_mul, pow_succ]
      change (-1 : k) ^ m * ((-1 : k) * (totalD ^ (m + 1)) γ.toMultilinearMap w) = _
      ring
  rw [hstep M β v, hM]; simp

open CategoryTheory in
/-- The induced endomorphism of `H^p(I, k)` in the Dixmier sequence is nilpotent when `ad s.X`
is nilpotent. -/
theorem isNilpotent_lieDerivIdeal_homology {L : Type u} [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    {I : LieIdeal k L} (s : CodimOneSplitting I)
    (hX : _root_.IsNilpotent (LieAlgebra.ad k L s.X)) (p : ℕ) :
    _root_.IsNilpotent (HomologicalComplex.homologyMap
      (lieDerivIdealMap (R := k) (L := L) k s) p).hom := by
  obtain ⟨M, hM⟩ := isNilpotent_lieDerivIdeal s hX p
  refine ⟨M, ?_⟩
  let φ := lieDerivIdealMap (R := k) (L := L) k s
  let φPow : ℕ → (ceCochainComplex k I k ⟶ ceCochainComplex k I k) :=
    Nat.rec (𝟙 _) fun _ prev ↦ prev ≫ φ
  have hpow : ∀ m : ℕ,
      ((HomologicalComplex.homologyMap φ p).hom) ^ m =
      (HomologicalComplex.homologyMap (φPow m) p).hom := by
    intro m; induction m with
    | zero =>
      ext x
      have hid : HomologicalComplex.homologyMap (𝟙 (ceCochainComplex k I k)) p =
          𝟙 (ceCohomology k I k p) := HomologicalComplex.homologyMap_id _ p
      exact (congrArg (fun f ↦ f.hom x) hid).symm
    | succ m ih =>
      have hmul := HomologicalComplex.homologyMap_comp (φPow m) φ p
      have hcomp : HomologicalComplex.homologyMap (φPow m) p ≫
          HomologicalComplex.homologyMap φ p =
          HomologicalComplex.homologyMap (φPow (m + 1)) p := by
        change _ = HomologicalComplex.homologyMap (φPow m ≫ φ) p
        exact hmul.symm
      rw [pow_succ', ih]
      exact congrArg ModuleCat.Hom.hom hcomp
  rw [hpow M]
  have hzero : (φPow M).f p = 0 := by
    have hf : ∀ m : ℕ, (φPow m).f p =
        ModuleCat.ofHom ((lieDerivIdeal (R := k) (L := L) k s p) ^ m) := by
      intro m; induction m with
      | zero => ext x; rfl
      | succ m ih =>
        change (φPow m ≫ φ).f p = _
        rw [HomologicalComplex.comp_f, ih, pow_succ']
        ext x; rfl
    rw [hf M, hM]; ext x; rfl
  have hmap0 : HomologicalComplex.homologyMap (φPow M) p = 0 := by
    apply (cancel_epi ((ceCochainComplex k I k).homologyπ p)).mp
    rw [HomologicalComplex.homologyπ_naturality, Limits.comp_zero]
    have hc : HomologicalComplex.cyclesMap (φPow M) p = 0 := by
      apply (cancel_mono ((ceCochainComplex k I k).iCycles p)).mp
      rw [HomologicalComplex.cyclesMap_i, hzero, Limits.comp_zero, Limits.zero_comp]
    rw [hc, Limits.zero_comp]
  rw [hmap0]; rfl

/-- A nilpotent endomorphism of a nonzero finite-dimensional vector space has nonzero kernel. -/
lemma finrank_ker_pos_of_isNilpotent {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (f : V →ₗ[k] V) (hf : _root_.IsNilpotent f)
    (hV : 0 < Module.finrank k V) :
    0 < Module.finrank k (LinearMap.ker f) := by
  by_contra h
  have hker0 : Module.finrank k (LinearMap.ker f) = 0 := by omega
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  obtain ⟨N, hN⟩ := hf
  have hinjN : ∀ m : ℕ, Function.Injective (f ^ m) := by
    intro m; induction m with
    | zero => exact Function.injective_id
    | succ m ih => exact ih.comp hinj
  have h0 := hinjN N
  rw [hN] at h0
  have : Subsingleton V := ⟨fun x y ↦ h0 (by simp)⟩
  have := Module.finrank_zero_of_subsingleton (R := k) (M := V)
  omega

/-- A nilpotent endomorphism of a nonzero finite-dimensional vector space has nonzero cokernel. -/
lemma finrank_coker_pos_of_isNilpotent {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (f : V →ₗ[k] V) (hf : _root_.IsNilpotent f)
    (hV : 0 < Module.finrank k V) :
    0 < Module.finrank k (V ⧸ LinearMap.range f) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have hkp := finrank_ker_pos_of_isNilpotent f hf hV
  omega

/-- Dimension identity from the Dixmier long exact sequence:
`dim H^{p+1}(L, k) = dim coker(L_X|_{H^p(I, k)}) + dim ker(L_X|_{H^{p+1}(I, k)})`. -/
theorem dixmier_finrank_eq {L : Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k]
    {I : LieIdeal k L} (s : CodimOneSplitting I) (p : ℕ) :
    let δ (q : ℕ) : ceCohomology k I k q →ₗ[k] ceCohomology k I k q :=
      (HomologicalComplex.homologyMap (lieDerivIdealMap (R := k) (L := L) k s) q).hom
    Module.finrank k (ceCohomology k L k (p + 1)) =
      Module.finrank k (ceCohomology k I k p ⧸ LinearMap.range (δ p)) +
        Module.finrank k (LinearMap.ker (δ (p + 1))) := by
  intro δ
  let hS := dixmierShortExact (R := k) (L := L) k s
  let S := dixmierShortComplex (R := k) (L := L) k s
  have : Module.Finite k (cochain k L k (p + 1)) := finite_cochain _
  have : ∀ q, Module.Finite k (cochain k I k q) := fun q ↦ finite_cochain _
  have : ∀ q, Module.Finite k (ceCohomology k I k q) := fun q ↦
    Module.Finite.equiv (ceCohomologyEquivQuotient k I k q).symm
  have : Module.Finite k (ceCohomology k L k (p + 1)) :=
    Module.Finite.equiv (ceCohomologyEquivQuotient k L k (p + 1)).symm
  let fMap : (shiftedIdealComplex k I).homology (p + 1) →ₗ[k] ceCohomology k L k (p + 1) :=
    (HomologicalComplex.homologyMap S.f (p + 1)).hom
  let gMap : ceCohomology k L k (p + 1) →ₗ[k] ceCohomology k I k (p + 1) :=
    (HomologicalComplex.homologyMap S.g (p + 1)).hom
  let dPrev : ceCohomology k I k p →ₗ[k] (shiftedIdealComplex k I).homology (p + 1) :=
    (hS.δ p (p + 1) rfl).hom
  let dNext : ceCohomology k I k (p + 1) →ₗ[k] (shiftedIdealComplex k I).homology (p + 2) :=
    (hS.δ (p + 1) (p + 2) rfl).hom
  have hex1 : LinearMap.range dPrev = LinearMap.ker fMap :=
    (hS.homology_exact₁ p (p + 1) rfl).moduleCat_range_eq_ker
  have hex2 : LinearMap.range fMap = LinearMap.ker gMap :=
    (hS.homology_exact₂ (p + 1)).moduleCat_range_eq_ker
  have hex3 : LinearMap.range gMap = LinearMap.ker dNext :=
    (hS.homology_exact₃ (p + 1) (p + 2) rfl).moduleCat_range_eq_ker
  have hshift_prev : (shiftedHomologyIso k I p).toLinearEquiv.toLinearMap.comp dPrev = δ p := by
    ext x
    exact congrArg (fun φ ↦ φ.hom x) (dixmier_connecting_eq_lieDeriv k s p)
  have hshift_next :
      (shiftedHomologyIso k I (p + 1)).toLinearEquiv.toLinearMap.comp dNext = δ (p + 1) := by
    ext x
    exact congrArg (fun φ ↦ φ.hom x) (dixmier_connecting_eq_lieDeriv k s (p + 1))
  have hker_next : LinearMap.ker dNext = LinearMap.ker (δ (p + 1)) := by
    rw [← hshift_next]; ext x
    simp only [LinearMap.mem_ker]
    exact ((shiftedHomologyIso k I (p + 1)).toLinearEquiv.map_eq_zero_iff).symm
  have hrng_prev : Module.finrank k (LinearMap.range dPrev) =
      Module.finrank k (LinearMap.range (δ p)) := by
    rw [← hshift_prev, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _
      (shiftedHomologyIso k I p).toLinearEquiv.injective _).finrank_eq
  have hdim_shift : Module.finrank k ((shiftedIdealComplex k I).homology (p + 1)) =
      Module.finrank k (ceCohomology k I k p) :=
    (shiftedHomologyIso k I p).toLinearEquiv.finrank_eq
  have : Module.Finite k ((shiftedIdealComplex k I).homology (p + 1)) :=
    Module.Finite.equiv (shiftedHomologyIso k I p).toLinearEquiv.symm
  have hrn_L := LinearMap.finrank_range_add_finrank_ker gMap
  have hrn_f := LinearMap.finrank_range_add_finrank_ker fMap
  have hq_I := Submodule.finrank_quotient_add_finrank (LinearMap.range (δ p))
  rw [hex3, hker_next, ← hex2] at hrn_L
  rw [← hex1, hrng_prev, hdim_shift] at hrn_f
  omega

/-- Dixmier's theorem (1955, Theorem 1): for every finite-dimensional nilpotent Lie algebra `L` of
dimension `d ≥ 2` over any field `k` and every `1 ≤ p < d`, `dim_k H^p(L, k) ≥ 2`. -/
theorem dixmier_betti_ge_two : ∀ (d : ℕ) (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [LieRing.IsNilpotent L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k],
    Module.finrank k L = d → 2 ≤ d → ∀ p : ℕ, 1 ≤ p → p < d →
    2 ≤ Module.finrank k (ceCohomology k L k p) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro L _ _ _ _ _ _ _ hdim hm p hp1 hplt
    obtain ⟨I, s, hI_dim⟩ := exists_codimOne_ideal_of_isNilpotent (k := k) L (by omega)
    have hIm : Module.finrank k I = m := by omega
    have : LieRing.IsNilpotent I :=
      (LieAlgebra.isNilpotent_iff_forall (R := k) (L := I)).mpr fun x ↦
        LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad I.toLieSubalgebra
          ((LieAlgebra.isNilpotent_iff_forall (R := k) (L := L)).mp inferInstance x.val)
    have : Module.Finite k I := Module.Finite.of_injective I.toSubmodule.subtype
      Subtype.val_injective
    have : LieModule.IsTrivial I k := ⟨fun x m ↦ trivial_lie_zero (L := L) (M := k) (x : L) m⟩
    have hX : _root_.IsNilpotent (LieAlgebra.ad k L s.X) :=
      (LieAlgebra.isNilpotent_iff_forall (R := k) (L := L)).mp inferInstance s.X
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hdix := dixmier_finrank_eq (k := k) s q
    dsimp only at hdix
    have hnil_q := isNilpotent_lieDerivIdeal_homology s hX q
    have hnil_q1 := isNilpotent_lieDerivIdeal_homology s hX (q + 1)
    have : ∀ j, Module.Finite k (cochain k I k j) := fun j ↦ finite_cochain _
    have : ∀ j, Module.Finite k (ceCohomology k I k j) := fun j ↦
      Module.Finite.equiv (ceCohomologyEquivQuotient k I k j).symm
    have hpos_q : 0 < Module.finrank k (ceCohomology k I k q) := by
      by_cases hq0 : q = 0
      · subst hq0
        have := finrank_ceCohomology_zero_eq_one k I
        exact this ▸ Nat.one_pos
      · have := ih I hIm (by omega) q (by omega) (by omega); omega
    have hpos_q1 : 0 < Module.finrank k (ceCohomology k I k (q + 1)) := by
      by_cases hqm : q + 1 = m
      · have := (finrank_ceCohomology_top_eq_one_iff_isUnimodular k I).mpr
            (isUnimodular_of_isNilpotent k I)
        rw [hqm, ← hIm]; exact this ▸ Nat.one_pos
      · have := ih I hIm (by omega) (q + 1) (by omega) (by omega); omega
    have hfin_q : Module.Finite k (ceCohomology k I k q) :=
      Module.Finite.equiv (ceCohomologyEquivQuotient k I k q).symm
    have hfin_q1 : Module.Finite k (ceCohomology k I k (q + 1)) :=
      Module.Finite.equiv (ceCohomologyEquivQuotient k I k (q + 1)).symm
    have hcoker := @finrank_coker_pos_of_isNilpotent k _ (ceCohomology k I k q) _ _ hfin_q _
      hnil_q hpos_q
    have hker := @finrank_ker_pos_of_isNilpotent k _ (ceCohomology k I k (q + 1)) _ _ hfin_q1 _
      hnil_q1 hpos_q1
    exact (by omega : 2 ≤ Module.finrank k (ceCohomology k L k (q + 1)))

/-- Total Betti lower bound for finite-dimensional nilpotent Lie algebras (corollary of Dixmier's
theorem and unimodular top cohomology): `2 * dim L ≤ ∑_{p=0}^{dim L} dim H^p(L, k)`. -/
theorem dixmier_totalBetti_ge (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [LieRing.IsNilpotent L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    (h2 : 2 ≤ Module.finrank k L) :
    2 * Module.finrank k L ≤
      ∑ p ∈ Finset.range (Module.finrank k L + 1), Module.finrank k (ceCohomology k L k p) := by
  let d := Module.finrank k L
  have hsum : 2 * (d - 1) + 1 + 1 ≤
      ∑ p ∈ Finset.range (d + 1), Module.finrank k (ceCohomology k L k p) := by
    have h0 : Module.finrank k (ceCohomology k L k 0) = 1 :=
      finrank_ceCohomology_zero_eq_one k L
    have hd : Module.finrank k (ceCohomology k L k d) = 1 :=
      (finrank_ceCohomology_top_eq_one_iff_isUnimodular k L).mpr (isUnimodular_of_isNilpotent k L)
    have hmid : ∑ p ∈ Finset.range (d - 1), 2 ≤
        ∑ p ∈ Finset.range (d - 1), Module.finrank k (ceCohomology k L k (p + 1)) :=
      Finset.sum_le_sum fun p hp ↦
        dixmier_betti_ge_two d L rfl h2 (p + 1) (by omega)
          (by have := Finset.mem_range.mp hp; omega)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hmid
    have hsplit : ∑ p ∈ Finset.range (d + 1), Module.finrank k (ceCohomology k L k p) =
        Module.finrank k (ceCohomology k L k 0) +
          (∑ p ∈ Finset.range (d - 1), Module.finrank k (ceCohomology k L k (p + 1))) +
          Module.finrank k (ceCohomology k L k d) := by
      have hd1 : d = (d - 1) + 1 := by omega
      rw [Finset.sum_range_succ]
      congr 1
      conv_lhs => rw [hd1]
      rw [Finset.sum_range_succ', add_comm]
    rw [hsplit, h0, hd]; omega
  change 2 * d ≤ ∑ p ∈ Finset.range (d + 1), Module.finrank k (ceCohomology k L k p)
  omega

end DixmierBounds

end LieModule.Cohomology
