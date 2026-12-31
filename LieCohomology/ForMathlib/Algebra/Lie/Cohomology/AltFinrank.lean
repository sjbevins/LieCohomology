/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Dixmier
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension and finiteness of alternating linear maps

Proves that the space of alternating `p`-forms on `Fin d → k` over a field `k` is finite
dimensional of dimension `Nat.choose d p`, together with the corresponding finiteness lemma for
scalar Chevalley–Eilenberg cochains.

## Main results

* `LieModule.Cohomology.finite_alternating`: `Module.Finite k ((Fin d → k) [⋀^Fin p]→ₗ[k] k)`.
* `LieModule.Cohomology.finite_cochain`: `Module.Finite k (cochain k L k p)`.
* `LieModule.Cohomology.finrank_alternating_eq_choose`:
  `Module.finrank k ((Fin d → k) [⋀^Fin p]→ₗ[k] k) = Nat.choose d p`.
-/

@[expose] public section

universe u

namespace LieModule.Cohomology

section AltDimension

variable {k : Type u} [Field k]

/-- Wedge with the last coordinate functional `v ↦ v (Fin.last d)` on `Fin (d + 1) → k`. -/
private def wedgeLast {d q : ℕ} (γ : (Fin d → k) [⋀^Fin q]→ₗ[k] k) :
    (Fin (d + 1) → k) [⋀^Fin (q + 1)]→ₗ[k] k :=
  let prj : (Fin (d + 1) → k) →ₗ[k] (Fin d → k) :=
    { toFun := fun v i ↦ v i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toFun := fun v ↦
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ i.val • (v i (Fin.last d) * γ (prj ∘ i.removeNth v))
    map_update_add' := @fun inst v j x y ↦ by
      have : inst = instDecidableEqFin (q + 1) := Subsingleton.elim _ _; subst this
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst i
        have hrm : ∀ z, j.removeNth (Function.update v j z) = j.removeNth v := fun z ↦
          funext fun t ↦ by
            change Function.update v j z (j.succAbove t) = v (j.succAbove t)
            exact Function.update_of_ne (j.succAbove_ne t) z v
        simp only [Function.update_self, hrm, Pi.add_apply, add_mul, smul_add]
      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        have hrm : ∀ z, prj ∘ i.removeNth (Function.update v j z) =
            Function.update (prj ∘ i.removeNth v) j' (prj z) := fun z ↦ by
          funext t; change prj (Function.update v j z (i.succAbove t)) = _
          by_cases ht : t = j'
          · subst t; rw [hj', Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (hj' ▸ i.succAbove_right_injective.ne ht),
              Function.update_of_ne ht]; rfl
        rw [Function.update_of_ne hij, Function.update_of_ne hij,
          Function.update_of_ne hij, hrm (x + y), hrm x, hrm y, map_add,
          γ.map_update_add, mul_add, smul_add]
    map_update_smul' := @fun inst v j r x ↦ by
      have : inst = instDecidableEqFin (q + 1) := Subsingleton.elim _ _; subst this
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst i
        have hrm : ∀ z, j.removeNth (Function.update v j z) = j.removeNth v := fun z ↦
          funext fun t ↦ by
            change Function.update v j z (j.succAbove t) = v (j.succAbove t)
            exact Function.update_of_ne (j.succAbove_ne t) z v
        simp only [Function.update_self, hrm, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, zsmul_eq_mul]
        ring
      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        have hrm : ∀ z, prj ∘ i.removeNth (Function.update v j z) =
            Function.update (prj ∘ i.removeNth v) j' (prj z) := fun z ↦ by
          funext t; change prj (Function.update v j z (i.succAbove t)) = _
          by_cases ht : t = j'
          · subst t; rw [hj', Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (hj' ▸ i.succAbove_right_injective.ne ht),
              Function.update_of_ne ht]; rfl
        rw [Function.update_of_ne hij, Function.update_of_ne hij,
          hrm (r • x), hrm x, map_smul, γ.map_update_smul, RingHom.id_apply,
          smul_eq_mul, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
        ring
    map_eq_zero_of_eq' := fun v a b hv hab ↦ by
      have hzero : ∀ i : Fin (q + 1), i ≠ a → i ≠ b → γ (prj ∘ i.removeNth v) = 0 :=
        fun i hia hib ↦ by
          obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hia.symm
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hib.symm
          exact γ.map_eq_zero_of_eq _ (by
            change prj (v (i.succAbove a')) = prj (v (i.succAbove b'))
            rw [ha', hb', hv]) (fun h ↦ hab (by rw [← ha', ← hb', h]))
      have hpair : ∀ x y : Fin (q + 1), x < y → v x = v y →
          γ (prj ∘ x.removeNth v) =
            (-1 : ℤ) ^ (y.val - x.val - 1) • γ (prj ∘ y.removeNth v) :=
        fun _ _ hxy hveq ↦ alternating_removeNth_pair (γ.compLinearMap prj) v hxy hveq
      calc ∑ i : Fin (q + 1), (-1 : ℤ) ^ i.val •
              (v i (Fin.last d) * γ (prj ∘ i.removeNth v))
          = ∑ i ∈ ({a, b} : Finset (Fin (q + 1))), (-1 : ℤ) ^ i.val •
              (v i (Fin.last d) * γ (prj ∘ i.removeNth v)) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hzero i hi.1 hi.2]
        _ = (-1 : ℤ) ^ a.val • (v a (Fin.last d) * γ (prj ∘ a.removeNth v)) +
            (-1 : ℤ) ^ b.val • (v b (Fin.last d) * γ (prj ∘ b.removeNth v)) :=
            Finset.sum_pair hab
        _ = 0 := by
          have hsign : ∀ x y : ℕ, x < y →
              (-1 : k) ^ x * (-1 : k) ^ (y - x - 1) = -((-1 : k) ^ y) :=
            fun x y hxy ↦ by
              rw [← pow_add]
              calc (-1 : k) ^ (x + (y - x - 1))
                  = -((-1 : k) ^ (x + (y - x - 1) + 1)) := by rw [pow_succ]; ring
                _ = -((-1 : k) ^ y) := by rw [show x + (y - x - 1) + 1 = y by omega]
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · rw [hpair a b hlt hv, hv, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
            push_cast
            calc (-1 : k) ^ a.val *
                    (v b (Fin.last d) * ((-1 : k) ^ (b.val - a.val - 1) *
                      γ (prj ∘ b.removeNth v))) +
                  (-1 : k) ^ b.val * (v b (Fin.last d) * γ (prj ∘ b.removeNth v))
                = ((-1 : k) ^ a.val * (-1 : k) ^ (b.val - a.val - 1) + (-1 : k) ^ b.val) *
                  (v b (Fin.last d) * γ (prj ∘ b.removeNth v)) := by ring
              _ = 0 := by rw [hsign a.val b.val hlt, neg_add_cancel, zero_mul]
          · rw [hpair b a hgt hv.symm, ← hv, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
            push_cast
            calc (-1 : k) ^ a.val * (v a (Fin.last d) * γ (prj ∘ a.removeNth v)) +
                  (-1 : k) ^ b.val *
                    (v a (Fin.last d) * ((-1 : k) ^ (a.val - b.val - 1) *
                      γ (prj ∘ a.removeNth v)))
                = ((-1 : k) ^ b.val * (-1 : k) ^ (a.val - b.val - 1) + (-1 : k) ^ a.val) *
                  (v a (Fin.last d) * γ (prj ∘ a.removeNth v)) := by ring
              _ = 0 := by rw [hsign b.val a.val hgt, neg_add_cancel, zero_mul] }

/-- Finiteness of the alternating space `(Fin d → k) [⋀^Fin p]→ₗ[k] k`. -/
lemma finite_alternating (d p : ℕ) :
    Module.Finite k ((Fin d → k) [⋀^Fin p]→ₗ[k] k) := by
  let eval : ((Fin d → k) [⋀^Fin p]→ₗ[k] k) →ₗ[k] ((Fin p → Fin d) → k) :=
    { toFun := fun α f ↦ α (fun i ↦ Pi.single (f i) 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective eval ?_
  rw [injective_iff_map_eq_zero]
  intro α hα
  have hstep : ∀ (m : ℕ) (w : Fin p → Fin d → k),
      (∀ i : Fin p, m ≤ i.val → ∃ j : Fin d, w i = Pi.single j 1) → α w = 0 := by
    intro m; induction m with
    | zero =>
      intro w hw
      have hall : ∀ i : Fin p, ∃ j : Fin d, w i = Pi.single j 1 := fun i ↦ hw i (Nat.zero_le _)
      choose f hf using hall
      rw [show w = fun i ↦ Pi.single (f i) 1 from funext hf]
      exact congrFun hα f
    | succ m ih =>
      intro w hw
      by_cases hm : m < p
      · let idx : Fin p := ⟨m, hm⟩
        have hdecomp : w idx = ∑ j : Fin d, w idx j • Pi.single j (1 : k) := by
          ext l; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [(Function.update_eq_self idx w).symm, hdecomp]
        rw [α.map_update_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [α.map_update_smul, ih _ fun i hi ↦ ?_, smul_zero]
        by_cases he : i = idx
        · subst he; exact ⟨j, by simp⟩
        · rw [Function.update_of_ne he]
          exact hw i (by have : i.val ≠ m := fun h ↦ he (Fin.ext h); omega)
      · exact ih w fun i hi ↦ hw i (by omega)
  ext w; exact hstep p w fun i hi ↦ by have := i.isLt; omega

/-- Finiteness of scalar cochains on a finite-dimensional Lie algebra. -/
lemma finite_cochain {L : Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    (p : ℕ) : Module.Finite k (cochain k L k p) := by
  let e : L ≃ₗ[k] (Fin (Module.finrank k L) → k) := (Module.finBasis k L).equivFun
  let ec : ((Fin (Module.finrank k L) → k) [⋀^Fin p]→ₗ[k] k) ≃ₗ[k] cochain k L k p :=
    { toFun := fun β ↦ β.compLinearMap e.toLinearMap
      invFun := fun α ↦ α.compLinearMap e.symm.toLinearMap
      left_inv := fun β ↦ by ext v; simp
      right_inv := fun α ↦ by ext v; simp
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  have := finite_alternating (k := k) (Module.finrank k L) p
  exact Module.Finite.equiv ec

/-- Dimension of the alternating space `(Fin d → k) [⋀^Fin p]→ₗ[k] k` is `Nat.choose d p`. -/
theorem finrank_alternating_eq_choose (d p : ℕ) :
    Module.finrank k ((Fin d → k) [⋀^Fin p]→ₗ[k] k) = Nat.choose d p := by
  induction d generalizing p with
  | zero =>
    cases p with
    | zero =>
      let e : ((Fin 0 → k) [⋀^Fin 0]→ₗ[k] k) ≃ₗ[k] k :=
        { toFun := fun α ↦ α Fin.elim0
          invFun := fun r ↦ AlternatingMap.constOfIsEmpty k (Fin 0 → k) (Fin 0) r
          left_inv := fun α ↦ by ext v; exact congrArg α (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [e.finrank_eq, Module.finrank_self]; simp
    | succ q =>
      have : Subsingleton ((Fin 0 → k) [⋀^Fin (q + 1)]→ₗ[k] k) :=
        ⟨fun α β ↦ by
          ext v
          have hv : v = 0 := funext fun _ ↦ funext fun i ↦ i.elim0
          rw [hv, α.map_coord_zero 0 rfl, β.map_coord_zero 0 rfl]⟩
      simp [Module.finrank_zero_of_subsingleton]
  | succ d ih =>
    cases p with
    | zero =>
      let e : ((Fin (d + 1) → k) [⋀^Fin 0]→ₗ[k] k) ≃ₗ[k] k :=
        { toFun := fun α ↦ α Fin.elim0
          invFun := fun r ↦ AlternatingMap.constOfIsEmpty k (Fin (d + 1) → k) (Fin 0) r
          left_inv := fun α ↦ by ext v; exact congrArg α (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [e.finrank_eq, Module.finrank_self]; simp
    | succ q =>
      let emb : (Fin d → k) →ₗ[k] (Fin (d + 1) → k) :=
        { toFun := fun v ↦ Fin.lastCases 0 v
          map_add' := fun u v ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp
          map_smul' := fun r v ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp }
      let prj : (Fin (d + 1) → k) →ₗ[k] (Fin d → k) :=
        { toFun := fun v i ↦ v i.castSucc
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let lastVec : Fin (d + 1) → k := Pi.single (Fin.last d) 1
      let res : ((Fin (d + 1) → k) [⋀^Fin (q + 1)]→ₗ[k] k) →ₗ[k]
          ((Fin d → k) [⋀^Fin (q + 1)]→ₗ[k] k) :=
        { toFun := fun α ↦ α.compLinearMap emb
          map_add' := fun _ _ ↦ by ext v; rfl
          map_smul' := fun _ _ ↦ by ext v; rfl }
      have hres_surj : Function.Surjective res := fun β ↦
        ⟨β.compLinearMap prj, by
          ext v; change β (prj ∘ emb ∘ v) = β v
          congr 1; funext i; funext j; simp [prj, emb]⟩
      let kerTo : LinearMap.ker res →ₗ[k] ((Fin d → k) [⋀^Fin q]→ₗ[k] k) :=
        { toFun := fun ⟨α, _⟩ ↦ (α.curryLeft lastVec).compLinearMap emb
          map_add' := fun _ _ ↦ by ext v; rfl
          map_smul' := fun _ _ ↦ by ext v; rfl }
      have hsub : ∀ v : Fin (d + 1) → k, v = emb (prj v) + v (Fin.last d) • lastVec := fun v ↦
        funext fun j ↦ by cases j using Fin.lastCases <;> simp [emb, prj, lastVec]
      have hker_inj : Function.Injective kerTo := by
        intro ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ heq
        apply Subtype.ext
        have hzero : ∀ α : (Fin (d + 1) → k) [⋀^Fin (q + 1)]→ₗ[k] k,
            α.compLinearMap emb = 0 → (α.curryLeft lastVec).compLinearMap emb = 0 →
            ∀ w, α w = 0 := fun α hα0 hα1 ↦ by
          have hstep : ∀ (m : ℕ) (w : Fin (q + 1) → Fin (d + 1) → k),
              (∀ i : Fin (q + 1), m ≤ i.val → (∃ u, w i = emb u) ∨ w i = lastVec) →
              α w = 0 := by
            intro m; induction m with
            | zero =>
              intro w hw
              by_cases htwo : ∃ i j : Fin (q + 1), i ≠ j ∧ w i = lastVec ∧ w j = lastVec
              · obtain ⟨i, j, hij, hi, hj⟩ := htwo
                exact α.map_eq_zero_of_eq w (hi.trans hj.symm) hij
              · by_cases hone : ∃ i : Fin (q + 1), w i = lastVec
                · obtain ⟨i, hi⟩ := hone
                  have hrest : ∀ j : Fin q, ∃ u, i.removeNth w j = emb u := fun j ↦ by
                    rcases hw (i.succAbove j) (Nat.zero_le _) with hu | hl
                    · exact hu
                    · exact absurd ⟨i, i.succAbove j, (i.succAbove_ne j).symm, hi, hl⟩ htwo
                  choose u hu using hrest
                  have hmv := alternating_moveRight α (Matrix.vecCons lastVec (emb ∘ u)) 0
                    i.val (by simpa using i.isLt)
                  have he : w = fun t ↦
                      if t.val < 0 then Matrix.vecCons lastVec (emb ∘ u) t
                      else if ht : t.val < 0 + i.val then
                        Matrix.vecCons lastVec (emb ∘ u) ⟨t.val + 1, by omega⟩
                      else if t.val = 0 + i.val then
                        Matrix.vecCons lastVec (emb ∘ u) ⟨0, by omega⟩
                      else Matrix.vecCons lastVec (emb ∘ u) t := by
                    funext t; simp only [Nat.zero_add, Nat.not_lt_zero, ↓reduceIte]
                    by_cases ht : t.val < i.val
                    · rw [dite_eq_left ht]
                      have h1 := hu ⟨t.val, by omega⟩
                      have hsa : i.succAbove ⟨t.val, by omega⟩ = t := by
                        ext; unfold Fin.succAbove
                        rw [ite_eq_left (by change t.val < i.val; exact ht)]; rfl
                      change w t = Matrix.vecCons lastVec (emb ∘ u) (⟨t.val, by omega⟩ : Fin q).succ
                      rw [Matrix.cons_val_succ]
                      simpa [Fin.removeNth, hsa] using h1
                    · rw [dite_eq_right ht]
                      by_cases hte : t.val = i.val
                      · rw [ite_eq_left hte]; have : t = i := Fin.ext hte; subst this; exact hi
                      · rw [ite_eq_right hte]
                        have h1 := hu ⟨t.val - 1, by omega⟩
                        have hsa : i.succAbove ⟨t.val - 1, by omega⟩ = t := by
                          ext; unfold Fin.succAbove
                          rw [ite_eq_right (by change ¬t.val - 1 < i.val; omega)]
                          change t.val - 1 + 1 = t.val; omega
                        have ht0 : t = (⟨t.val - 1, by omega⟩ : Fin q).succ := by
                          ext; simp; omega
                        rw [ht0, Matrix.cons_val_succ]
                        rw [← ht0]
                        simpa [Fin.removeNth, hsa] using h1
                  rw [he, hmv, show α (Matrix.vecCons lastVec (emb ∘ u)) = 0 from
                    congrFun (congrArg DFunLike.coe hα1) u, smul_zero]
                · have hall : ∀ i : Fin (q + 1), ∃ u, w i = emb u := fun i ↦
                    (hw i (Nat.zero_le _)).resolve_right fun hl ↦ hone ⟨i, hl⟩
                  choose u hu using hall
                  rw [show w = emb ∘ u from funext hu]
                  exact congrFun (congrArg DFunLike.coe hα0) u
            | succ m ih =>
              intro w hw
              by_cases hm : m < q + 1
              · let idx : Fin (q + 1) := ⟨m, hm⟩
                conv_lhs => rw [(Function.update_eq_self idx w).symm, hsub (w idx)]
                rw [α.map_update_add, α.map_update_smul]
                have htail : ∀ (x : Fin (d + 1) → k), (∃ u, x = emb u) ∨ x = lastVec →
                    ∀ i : Fin (q + 1), m ≤ i.val →
                      (∃ u, Function.update w idx x i = emb u) ∨
                        Function.update w idx x i = lastVec := fun x hx i hi ↦ by
                  by_cases he : i = idx
                  · subst he; simpa using hx
                  · rw [Function.update_of_ne he]
                    exact hw i (by have : i.val ≠ m := fun h ↦ he (Fin.ext h); omega)
                rw [ih _ (htail _ (Or.inl ⟨prj (w idx), rfl⟩)),
                  ih _ (htail _ (Or.inr rfl)), smul_zero, add_zero]
              · exact ih w fun i hi ↦ hw i (by omega)
          exact fun w ↦ hstep (q + 1) w (fun i hi ↦ by have := i.isLt; omega)
        ext w
        have hd := hzero (α₁ - α₂)
          (by
            ext u
            simp only [AlternatingMap.compLinearMap_apply, sub_apply, zero_apply]
            exact sub_eq_zero.mpr (congrFun (congrArg DFunLike.coe (h₁.trans h₂.symm)) u))
          (by
            ext u
            have := congrFun (congrArg DFunLike.coe heq) u
            exact sub_eq_zero.mpr this) w
        exact sub_eq_zero.mp hd
      have hker_surj : Function.Surjective kerTo := fun γ ↦
        ⟨⟨wedgeLast γ, by
          ext v
          change ∑ i : Fin (q + 1), (-1 : ℤ) ^ i.val •
            ((emb (v i)) (Fin.last d) * γ (prj ∘ i.removeNth (emb ∘ v))) = 0
          exact Finset.sum_eq_zero fun i _ ↦ by simp [emb]⟩, by
          ext u
          dsimp only [kerTo, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.compLinearMap_apply,
            AlternatingMap.curryLeft_apply_apply]
          change ∑ i : Fin (q + 1), (-1 : ℤ) ^ i.val •
              ((Matrix.vecCons lastVec (emb ∘ u) i) (Fin.last d) *
              γ (prj ∘ i.removeNth (Matrix.vecCons lastVec (emb ∘ u)))) = γ u
          rw [Fin.sum_univ_succ]
          rw [Finset.sum_eq_zero fun j _ ↦ by simp [emb], add_zero]
          simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, lastVec,
            Pi.single_eq_same, one_mul, Fin.removeNth_zero]
          congr 1; funext j; funext l; simp [prj, emb]⟩
      have := finite_alternating (k := k) (d + 1) (q + 1)
      have hrn := LinearMap.finrank_range_add_finrank_ker res
      rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top,
        (LinearEquiv.ofBijective kerTo ⟨hker_inj, hker_surj⟩).finrank_eq, ih (q + 1), ih q] at hrn
      rw [← hrn, Nat.choose_succ_succ, add_comm]

end AltDimension

end LieModule.Cohomology
