/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Symplectic criterion for Dani–Mainkar Lie algebras

Proves `DaniMainkar.hasSymplecticForm_iff` (Pouseele–Tirao 2009; Aldi–Bevins 2024, Thm. 13) over
every field `k` (including characteristic 2): `L(G)` admits a symplectic form iff `|V| + |E|` is
even and `G` admits a system of distinct representatives (`HasSystemOfDistinctReps G`).
-/

@[expose] public section

universe u v

namespace DaniMainkar

open LieCohomology.Compute

section Symplectic

/-- Every finite-dimensional vector space over any field carrying a non-degenerate alternating
bilinear form has even dimension (works in characteristic 2 as well). -/
private lemma even_finrank_of_nondegenerate_alt {k : Type*} [Field k]
    {E : Type v} [AddCommGroup E] [Module k E] [Module.Finite k E]
    (ω : E [⋀^Fin 2]→ₗ[k] k)
    (hnd : ∀ x : E, (∀ y : E, ω ![x, y] = 0) → x = 0) :
    Even (Module.finrank k E) := by
  have haux : ∀ n : ℕ, ∀ (F : Type v) [AddCommGroup F] [Module k F] [Module.Finite k F],
      Module.finrank k F = n →
      ∀ (η : F [⋀^Fin 2]→ₗ[k] k),
      (∀ x : F, (∀ y : F, η ![x, y] = 0) → x = 0) → Even n := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F _ _ _ hn η hndη
      by_cases h0 : n = 0
      · exact h0 ▸ ⟨0, rfl⟩
      · have _ : Nontrivial F := Module.nontrivial_of_finrank_pos (by rw [hn]; omega)
        obtain ⟨x, hx⟩ := exists_ne (0 : F)
        obtain ⟨y₀, hy₀⟩ : ∃ y : F, η ![x, y] ≠ 0 := by
          by_contra h; push Not at h; exact hx (hndη x h)
        let y : F := (η ![x, y₀])⁻¹ • y₀
        have hswap : ∀ a b : F, η ![a, b] = -η ![b, a] := fun a b ↦ by
          have := η.map_swap ![a, b] (by decide : (0 : Fin 2) ≠ 1)
          have harg : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
            funext i; fin_cases i <;> rfl
          rw [harg] at this; exact neg_eq_iff_eq_neg.mp this.symm
        have halt : ∀ a : F, η ![a, a] = 0 := fun a ↦
          η.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)
        have hadd_r : ∀ a b c : F, η ![a, b + c] = η ![a, b] + η ![a, c] := fun a b c ↦ by
          have := η.map_update_add ![a, b] 1 b c
          have h1 : Function.update ![a, b] 1 (b + c) = ![a, b + c] := by
            funext i; fin_cases i <;> rfl
          have h2 : Function.update ![a, b] 1 b = ![a, b] := by funext i; fin_cases i <;> rfl
          have h3 : Function.update ![a, b] 1 c = ![a, c] := by funext i; fin_cases i <;> rfl
          rw [h1, h2, h3] at this; exact this
        have hsmul_r : ∀ (r : k) (a b : F), η ![a, r • b] = r * η ![a, b] := fun r a b ↦ by
          have := η.map_update_smul ![a, b] 1 r b
          have h1 : Function.update ![a, b] 1 (r • b) = ![a, r • b] := by
            funext i; fin_cases i <;> rfl
          have h2 : Function.update ![a, b] 1 b = ![a, b] := by funext i; fin_cases i <;> rfl
          rw [h1, h2] at this; exact this
        have hxy : η ![x, y] = 1 := by rw [hsmul_r, inv_mul_cancel₀ hy₀]
        have hyx : η ![y, x] = -1 := by rw [hswap, hxy]
        let W : Submodule k F :=
          { carrier := { z : F | η ![x, z] = 0 ∧ η ![y, z] = 0 }
            add_mem' := fun {a b} ha hb ↦
              ⟨by rw [hadd_r, ha.1, hb.1, add_zero], by rw [hadd_r, ha.2, hb.2, add_zero]⟩
            zero_mem' := ⟨by simpa using hsmul_r 0 x 0, by simpa using hsmul_r 0 y 0⟩
            smul_mem' := fun r a ha ↦
              ⟨by rw [hsmul_r, ha.1, mul_zero], by rw [hsmul_r, ha.2, mul_zero]⟩ }
        let P : Submodule k F := Submodule.span k {x, y}
        have hcompl : IsCompl P W := by
          refine ⟨?_, ?_⟩
          · rw [disjoint_iff]; ext z; simp only [Submodule.mem_inf, Submodule.mem_bot]
            constructor
            · rintro ⟨hzP, hzW⟩
              obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hzP
              have h1 : η ![x, a • x + b • y] = 0 := hzW.1
              have h2 : η ![y, a • x + b • y] = 0 := hzW.2
              rw [hadd_r, hsmul_r, hsmul_r, halt, hxy] at h1
              rw [hadd_r, hsmul_r, hsmul_r, halt, hyx] at h2
              have hb : b = 0 := by simpa using h1
              have ha : a = 0 := by simpa using h2
              simp [ha, hb]
            · rintro rfl; exact ⟨P.zero_mem, W.zero_mem⟩
          · rw [codisjoint_iff, eq_top_iff]; intro z _
            let a : k := η ![z, y]; let b : k := η ![x, z]
            let p : F := a • x + b • y
            have hpP : p ∈ P := Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
            have hzwW : z - p ∈ W := ⟨by
              show η ![x, z - p] = 0; rw [sub_eq_add_neg, ← neg_one_smul k p]
              rw [hadd_r, hsmul_r, hadd_r, hsmul_r, hsmul_r, halt, hxy]; dsimp only [b]; ring, by
              show η ![y, z - p] = 0; rw [sub_eq_add_neg, ← neg_one_smul k p]
              rw [hadd_r, hsmul_r, hadd_r, hsmul_r, hsmul_r, halt, hyx]
              dsimp only [a]; rw [hswap z y]; ring⟩
            rw [show z = p + (z - p) by abel]; exact Submodule.add_mem_sup hpP hzwW
        have hPdim : Module.finrank k P = 2 := by
          have hli : LinearIndependent k ![x, y] := by
            rw [Fintype.linearIndependent_iff]; intro c hc
            have hsum : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
            have h1 : η ![x, c 0 • x + c 1 • y] = 0 := by rw [hsum]; simpa using hsmul_r 0 x 0
            have h2 : η ![y, c 0 • x + c 1 • y] = 0 := by rw [hsum]; simpa using hsmul_r 0 y 0
            rw [hadd_r, hsmul_r, hsmul_r, halt, hxy] at h1
            rw [hadd_r, hsmul_r, hsmul_r, halt, hyx] at h2
            intro i; fin_cases i
            · have h2' : -(c 0) = 0 := by simpa using h2
              exact neg_eq_zero.mp h2'
            · simpa using h1
          have hsp : P = Submodule.span k (Set.range ![x, y]) := by
            dsimp only [P]; congr 1; ext z
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
            exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩],
              by rintro ⟨i, rfl⟩; match i with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl⟩
          rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
        have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq P W
        rw [hcompl.sup_eq_top, finrank_top, hcompl.inf_eq_bot, finrank_bot, add_zero, hPdim,
          hn] at hdim_sum
        have hndW : ∀ w : W, (∀ w' : W, (η.compLinearMap W.subtype) ![w, w'] = 0) → w = 0 := by
          intro w hw; apply Subtype.ext; apply hndη w.val; intro z
          obtain ⟨p, hp, w', hw', rfl⟩ :=
            Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top (x := z))
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
          have hww' : η ![w.val, w'] = 0 := by
            have := hw ⟨w', hw'⟩
            change η (W.subtype ∘ ![w, ⟨w', hw'⟩]) = 0 at this
            have hcomp : W.subtype ∘ ![w, ⟨w', hw'⟩] = ![w.val, w'] := by
              funext i; fin_cases i <;> rfl
            rwa [hcomp] at this
          rw [hadd_r, hadd_r, hsmul_r, hsmul_r, hswap w.val x, hswap w.val y,
            w.property.1, w.property.2, hww']
          ring
        obtain ⟨m, hm⟩ := ih (Module.finrank k W) (by omega) W rfl (η.compLinearMap W.subtype) hndW
        exact ⟨m + 1, by omega⟩
  exact haux (Module.finrank k E) E rfl ω hnd

/-- Unpack closedness of a 2-cochain into the 3-term cocycle rule. -/
private lemma cocycle_three_eq {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleGraph V}
    (ω : LieModule.Cohomology.cochain k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) 2)
    (hclosed : LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) 2 ω = 0)
    (x y z : DaniMainkar k G) :
    let toK : TrivialLieModule k (DaniMainkar k G) k →ₗ[k] k :=
      { toFun := fun a ↦ a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ω' := toK.compAlternatingMap ω
    ω' ![⁅x, y⁆, z] - ω' ![⁅x, z⁆, y] + ω' ![⁅y, z⁆, x] = 0 := by
  intro toK ω'
  have h0 := congrArg (fun β ↦ toK (β ![x, y, z])) hclosed
  rw [LieModule.Cohomology.ceDifferential_succ_apply_of_isTrivial] at h0
  let q01 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
  let q02 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 2), by decide⟩
  let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(1, 2), by decide⟩
  have h3 : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) = {q01, q02, q12} := by
    ext ⟨⟨a, c⟩, hac⟩
    fin_cases a <;> fin_cases c <;>
      first | exact absurd hac (by decide)
            | exact iff_of_true (Finset.mem_univ _) (by simp [q01, q02, q12])
  rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h0
  have hr01 : Matrix.vecCons ⁅x, y⁆
      (LieModule.Cohomology.removeTwo (0 : Fin 3) 1 (by decide) ![x, y, z]) = ![⁅x, y⁆, z] := by
    funext i; fin_cases i <;> rfl
  have hr02 : Matrix.vecCons ⁅x, z⁆
      (LieModule.Cohomology.removeTwo (0 : Fin 3) 2 (by decide) ![x, y, z]) = ![⁅x, z⁆, y] := by
    funext i; fin_cases i <;> rfl
  have hr12 : Matrix.vecCons ⁅y, z⁆
      (LieModule.Cohomology.removeTwo (1 : Fin 3) 2 (by decide) ![x, y, z]) = ![⁅y, z⁆, x] := by
    funext i; fin_cases i <;> rfl
  have h0' : ((-1 : ℤ) ^ (0 + 1) • ω' (Matrix.vecCons ⁅x, y⁆
        (LieModule.Cohomology.removeTwo (0 : Fin 3) 1 (by decide) ![x, y, z])) +
      ((-1 : ℤ) ^ (0 + 2) • ω' (Matrix.vecCons ⁅x, z⁆
        (LieModule.Cohomology.removeTwo (0 : Fin 3) 2 (by decide) ![x, y, z])) +
       (-1 : ℤ) ^ (1 + 2) • ω' (Matrix.vecCons ⁅y, z⁆
        (LieModule.Cohomology.removeTwo (1 : Fin 3) 2 (by decide) ![x, y, z])))) = 0 := by
    simpa [toK, ω', q01, q02, q12] using h0
  rw [hr01, hr02, hr12] at h0'
  simp only [show (0 + 1 : ℕ) = 1 from rfl, show (0 + 2 : ℕ) = 2 from rfl,
    show (1 + 2 : ℕ) = 3 from rfl, pow_one, neg_one_sq, one_smul, neg_one_smul,
    show (-1 : ℤ) ^ 3 = -1 by decide] at h0'
  calc ω' ![⁅x, y⁆, z] - ω' ![⁅x, z⁆, y] + ω' ![⁅y, z⁆, x]
      = -(-ω' ![⁅x, y⁆, z] + (ω' ![⁅x, z⁆, y] + -ω' ![⁅y, z⁆, x])) := by ring
    _ = 0 := by rw [h0', neg_zero]

/-- Forward direction of `hasSymplecticForm_iff` via Hall's marriage theorem. -/
private lemma hasSymplecticForm_mp (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : HasSymplecticForm k G) :
    Even (Fintype.card V + Fintype.card (OrderedEdge G)) ∧ HasSystemOfDistinctReps G := by
  obtain ⟨ω, hclosed, hnd⟩ := h
  let toK : TrivialLieModule k (DaniMainkar k G) k →ₗ[k] k :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ω' : DaniMainkar k G [⋀^Fin 2]→ₗ[k] k := toK.compAlternatingMap ω
  have heven : Even (Fintype.card V + Fintype.card (OrderedEdge G)) := by
    have _ : Module.Finite k (DaniMainkar k G) := Module.Finite.of_basis (basis k G)
    have hcard : Module.finrank k (DaniMainkar k G) =
        Fintype.card V + Fintype.card (OrderedEdge G) := by
      rw [Module.finrank_eq_card_basis (basis k G), Fintype.card_sum]
    exact hcard ▸ even_finrank_of_nondegenerate_alt ω' fun x hx ↦ hnd x hx
  have hcocycle : ∀ x y z : DaniMainkar k G,
      ω' ![⁅x, y⁆, z] - ω' ![⁅x, z⁆, y] + ω' ![⁅y, z⁆, x] = 0 :=
    cocycle_three_eq ω hclosed
  have hiso : ∀ e e' : OrderedEdge G, ω' ![edgeGen k G e, edgeGen k G e'] = 0 := fun e e' ↦ by
    have hc := hcocycle (vertGen k G e.val.1) (vertGen k G e.val.2) (edgeGen k G e')
    rw [bracket_vertGen, dite_eq_left e.property, bracket_edgeGen_right,
      bracket_edgeGen_right] at hc
    have h0 : ∀ x : DaniMainkar k G, ω' ![0, x] = 0 := fun _ ↦ ω'.map_coord_zero 0 (by simp)
    rw [h0, h0] at hc; simpa using hc
  let φ : OrderedEdge G → (V → k) := fun e v ↦ ω' ![edgeGen k G e, vertGen k G v]
  let mkR (x : DaniMainkar k G) : DaniMainkar k G →ₗ[k] k :=
    { toFun := fun z ↦ ω' ![x, z]
      map_add' := fun a b ↦ by
        have := ω'.map_update_add ![x, a] 1 a b
        have h1 : Function.update ![x, a] 1 (a + b) = ![x, a + b] := by
          funext i; fin_cases i <;> rfl
        have h2 : Function.update ![x, a] 1 a = ![x, a] := by funext i; fin_cases i <;> rfl
        have h3 : Function.update ![x, a] 1 b = ![x, b] := by funext i; fin_cases i <;> rfl
        rw [h1, h2, h3] at this; exact this
      map_smul' := fun r a ↦ by
        have := ω'.map_update_smul ![x, a] 1 r a
        have h1 : Function.update ![x, a] 1 (r • a) = ![x, r • a] := by
          funext i; fin_cases i <;> rfl
        have h2 : Function.update ![x, a] 1 a = ![x, a] := by funext i; fin_cases i <;> rfl
        rw [h1, h2] at this; exact this }
  let mkL (z : DaniMainkar k G) : DaniMainkar k G →ₗ[k] k :=
    { toFun := fun u ↦ ω' ![u, z]
      map_add' := fun a b ↦ by
        have := ω'.map_update_add ![a, z] 0 a b
        have h1 : Function.update ![a, z] 0 (a + b) = ![a + b, z] := by
          funext i; fin_cases i <;> rfl
        have h2 : Function.update ![a, z] 0 a = ![a, z] := by funext i; fin_cases i <;> rfl
        have h3 : Function.update ![a, z] 0 b = ![b, z] := by funext i; fin_cases i <;> rfl
        rw [h1, h2, h3] at this; exact this
      map_smul' := fun r a ↦ by
        have := ω'.map_update_smul ![a, z] 0 r a
        have h1 : Function.update ![a, z] 0 (r • a) = ![r • a, z] := by
          funext i; fin_cases i <;> rfl
        have h2 : Function.update ![a, z] 0 a = ![a, z] := by funext i; fin_cases i <;> rfl
        rw [h1, h2] at this; exact this }
  have hli : LinearIndependent k φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let x : DaniMainkar k G := ∑ e : OrderedEdge G, c e • edgeGen k G e
    have hx0 : x = 0 := hnd x fun y ↦ by
      have hy_eq : y = ∑ v : V, y.vert v • vertGen k G v +
          ∑ e' : OrderedEdge G, y.edge e' • edgeGen k G e' := by
        have hsum_v : ∀ (s : Finset V) (g : V → DaniMainkar k G),
            (∑ v ∈ s, g v).vert = ∑ v ∈ s, (g v).vert := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, add_vert, ih, Finset.sum_insert ha]
        have hsum_ve : ∀ (s : Finset (OrderedEdge G)) (g : OrderedEdge G → DaniMainkar k G),
            (∑ e' ∈ s, g e').vert = ∑ e' ∈ s, (g e').vert := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, add_vert, ih, Finset.sum_insert ha]
        have hsum_ev : ∀ (s : Finset V) (g : V → DaniMainkar k G),
            (∑ v ∈ s, g v).edge = ∑ v ∈ s, (g v).edge := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, add_edge, ih, Finset.sum_insert ha]
        have hsum_ee : ∀ (s : Finset (OrderedEdge G)) (g : OrderedEdge G → DaniMainkar k G),
            (∑ e' ∈ s, g e').edge = ∑ e' ∈ s, (g e').edge := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, add_edge, ih, Finset.sum_insert ha]
        ext i
        · rw [add_vert, Pi.add_apply, hsum_v, hsum_ve]; simp [vertGen, edgeGen, Pi.single_apply]
        · rw [add_edge, Pi.add_apply, hsum_ev, hsum_ee]; simp [vertGen, edgeGen, Pi.single_apply]
      change mkR x y = 0
      rw [hy_eq, map_add, map_sum, map_sum]
      have h1 : ∑ v : V, mkR x (y.vert v • vertGen k G v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          rw [map_smul]
          have : mkR x (vertGen k G v) = ∑ e : OrderedEdge G, c e * φ e v := by
            change mkL (vertGen k G v) x = _; dsimp only [x]; rw [map_sum]
            exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul]; rfl
          rw [this, show ∑ e : OrderedEdge G, c e * φ e v = 0 by
            simpa [Finset.sum_apply] using congrFun hc v, smul_zero]
      have h2 : ∑ e' : OrderedEdge G, mkR x (y.edge e' • edgeGen k G e') = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by
          rw [map_smul]
          have : mkR x (edgeGen k G e') = 0 := by
            change mkL (edgeGen k G e') x = _; dsimp only [x]; rw [map_sum]
            exact Finset.sum_eq_zero fun e _ ↦ by
              rw [map_smul]; change c e * ω' ![edgeGen k G e, edgeGen k G e'] = 0
              rw [hiso, mul_zero]
          rw [this, smul_zero]
      rw [h1, h2, add_zero]
    intro e
    have hce := congrArg (fun z : DaniMainkar k G ↦ z.edge e) hx0
    have hsum_e : ∀ (s : Finset (OrderedEdge G)) (g : OrderedEdge G → DaniMainkar k G),
        (∑ e' ∈ s, g e').edge e = ∑ e' ∈ s, (g e').edge e := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_edge, Pi.add_apply, ih, Finset.sum_insert ha]
    dsimp only [x] at hce
    rw [hsum_e] at hce
    simpa [edgeGen, Pi.single_apply] using hce
  let t : OrderedEdge G → Finset V := fun e ↦ {e.val.1, e.val.2}
  have hhall : ∀ A : Finset (OrderedEdge G), A.card ≤ (A.biUnion t).card := by
    by_contra hnot; push Not at hnot
    let bad := Finset.univ.filter fun A : Finset (OrderedEdge G) ↦ (A.biUnion t).card < A.card
    obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image bad Finset.card
      (let ⟨A, hA⟩ := hnot; ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩⟩)
    have hAlt : (A.biUnion t).card < A.card := (Finset.mem_filter.mp hAmem).2
    obtain ⟨e, heA, v, hv_not, hφnz⟩ : ∃ e ∈ A, ∃ v ∉ A.biUnion t, φ e v ≠ 0 := by
      by_contra hall; push Not at hall
      let res : A → (A.biUnion t → k) := fun e v ↦ φ e.val v.val
      have hli_res : LinearIndependent k res := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hsum0 : ∑ e : A, c e • φ e.val = 0 := funext fun v ↦ by
          by_cases hv : v ∈ A.biUnion t
          · simpa [res, Finset.sum_apply] using congrFun hc ⟨v, hv⟩
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            exact Finset.sum_eq_zero fun e _ ↦ by rw [hall e.val e.property v hv, mul_zero]
        have hlin := Fintype.linearIndependent_iff.mp hli
          (fun e ↦ if h : e ∈ A then c ⟨e, h⟩ else 0) (by
            rw [← Finset.sum_subset (Finset.subset_univ A) fun e _ he ↦ by simp [he]]
            have h2 : ∑ e ∈ A, (if h : e ∈ A then c ⟨e, h⟩ else 0) • φ e =
                ∑ e : A, c e • φ e.val := by
              rw [← Finset.sum_coe_sort A]
              exact Finset.sum_congr rfl fun e _ ↦ by simp [e.property]
            rw [h2, hsum0])
        intro e; simpa [e.property] using hlin e.val
      have hle := hli_res.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_pi k, Fintype.card_coe] at hle; omega
    have hc := hcocycle (vertGen k G v) (vertGen k G e.val.1) (vertGen k G e.val.2)
    have h23 : ⁅vertGen k G e.val.1, vertGen k G e.val.2⁆ = edgeGen k G e := by
      rw [bracket_vertGen, dite_eq_left e.property]
    rw [h23] at hc
    have h_adj : G.Adj v e.val.1 ∨ G.Adj v e.val.2 := by
      by_contra hna; push Not at hna
      have h12 : ⁅vertGen k G v, vertGen k G e.val.1⁆ = 0 := by
        rw [bracket_vertGen]; split_ifs with h1 h2
        · exact absurd h1.2 hna.1
        · exact absurd h2.2.symm hna.1
        · rfl
      have h13 : ⁅vertGen k G v, vertGen k G e.val.2⁆ = 0 := by
        rw [bracket_vertGen]; split_ifs with h1 h2
        · exact absurd h1.2 hna.2
        · exact absurd h2.2.symm hna.2
        · rfl
      rw [h12, h13] at hc
      have h0 : ∀ x : DaniMainkar k G, ω' ![0, x] = 0 := fun _ ↦ ω'.map_coord_zero 0 (by simp)
      rw [h0, h0, sub_zero, zero_add] at hc; exact hφnz hc
    have hstep : ∀ u ∈ t e, G.Adj v u → False := fun u hu hadj ↦ by
      have hv_ne_u : v ≠ u := fun h ↦ G.loopless.irrefl v (h ▸ hadj)
      let e' : OrderedEdge G :=
        if hlt : v < u then ⟨(v, u), hlt, hadj⟩
        else ⟨(u, v), lt_of_le_of_ne (not_lt.mp hlt) hv_ne_u.symm, hadj.symm⟩
      have ht_e' : t e' = {v, u} := by dsimp only [e', t]; split_ifs <;> simp [Finset.pair_comm]
      have he'_not : e' ∉ A := fun h ↦
        hv_not (Finset.mem_biUnion.mpr ⟨e', h, by rw [ht_e']; simp⟩)
      have hbi_eq : (insert e' A).biUnion t = insert v (A.biUnion t) := by
        rw [Finset.biUnion_insert, ht_e']
        ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | hw)
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_biUnion.mpr ⟨e, heA, hu⟩)
          · exact Or.inr hw
        · rintro (rfl | hw)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hw
      have hmax := hAmax (insert e' A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hbi_eq, Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem he'_not]
        omega⟩)
      rw [Finset.card_insert_of_notMem he'_not] at hmax; omega
    exact h_adj.elim (hstep e.val.1 (by simp [t])) (hstep e.val.2 (by simp [t]))
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨heven, f, hfinj, fun e ↦ by simpa [t] using hfmem e⟩

/-- Alternating 2-cochain from an SDR `f` and an even pairing `s` of leftover vertices. -/
private def mkSymplecticCochain {k : Type u} [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (f : OrderedEdge G → V) (s : Fin (2 * m) ↪o V) :
    LieModule.Cohomology.cochain k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) 2 :=
  let ωFun (v : Fin 2 → DaniMainkar k G) : k :=
    (∑ e : OrderedEdge G, ((v 0).edge e * (v 1).vert (f e) - (v 1).edge e * (v 0).vert (f e))) +
    (∑ i : Fin m,
      ((v 0).vert (s ⟨2 * i.val, by omega⟩) * (v 1).vert (s ⟨2 * i.val + 1, by omega⟩) -
       (v 1).vert (s ⟨2 * i.val, by omega⟩) * (v 0).vert (s ⟨2 * i.val + 1, by omega⟩)))
  { toFun := ωFun
    map_update_add' := @fun inst v j x y ↦ by
      have : inst = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
      change ωFun (Function.update v j (x + y)) =
        ωFun (Function.update v j x) + ωFun (Function.update v j y)
      fin_cases j
      · simp only [ωFun, Fin.zero_eta, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), add_vert, add_edge, Pi.add_apply]
        rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [ωFun, Fin.mk_one, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), add_vert, add_edge, Pi.add_apply]
        rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    map_update_smul' := @fun inst v j r x ↦ by
      have : inst = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
      change ωFun (Function.update v j (r • x)) = r * ωFun (Function.update v j x)
      fin_cases j
      · simp only [ωFun, Fin.zero_eta, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          smul_vert, smul_edge, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [ωFun, Fin.mk_one, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          smul_vert, smul_edge, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    map_eq_zero_of_eq' := fun v i j hij _ ↦ by
      have hv : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
      change ωFun v = 0; simp [ωFun, hv] }

/-- Converse direction of `hasSymplecticForm_iff`: explicit closed non-degenerate 2-cochain. -/
private lemma hasSymplecticForm_mpr (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V + Fintype.card (OrderedEdge G)))
    (hsdr : HasSystemOfDistinctReps G) :
    HasSymplecticForm k G := by
  classical
  obtain ⟨f, hfinj, hfmem⟩ := hsdr
  let S : Finset V := Finset.univ \ Finset.univ.image f
  have hScard : S.card = Fintype.card V - Fintype.card (OrderedEdge G) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  have hEleV : Fintype.card (OrderedEdge G) ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective f hfinj
  obtain ⟨m, hm⟩ : Even S.card := by
    obtain ⟨t, ht⟩ := heven; exact ⟨t - Fintype.card (OrderedEdge G), by omega⟩
  let s := S.orderEmbOfFin (by omega : S.card = 2 * m)
  let ωFun (v : Fin 2 → DaniMainkar k G) : k :=
    (∑ e : OrderedEdge G, ((v 0).edge e * (v 1).vert (f e) - (v 1).edge e * (v 0).vert (f e))) +
    (∑ i : Fin m,
      ((v 0).vert (s ⟨2 * i.val, by omega⟩) * (v 1).vert (s ⟨2 * i.val + 1, by omega⟩) -
       (v 1).vert (s ⟨2 * i.val, by omega⟩) * (v 0).vert (s ⟨2 * i.val + 1, by omega⟩)))
  let ω := mkSymplecticCochain (k := k) (G := G) f s
  refine ⟨ω, ?_, ?_⟩
  · ext v
    rw [LieModule.Cohomology.ceDifferential_succ_apply_of_isTrivial]
    let q01 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
    let q02 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 2), by decide⟩
    let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(1, 2), by decide⟩
    have h3 : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) = {q01, q02, q12} := by
      ext ⟨⟨a, c⟩, hac⟩
      fin_cases a <;> fin_cases c <;>
        first | exact absurd hac (by decide)
              | exact iff_of_true (Finset.mem_univ _) (by simp [q01, q02, q12])
    rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hr01 : Matrix.vecCons ⁅v 0, v 1⁆
        (LieModule.Cohomology.removeTwo (0 : Fin 3) 1 (by decide) v) = ![⁅v 0, v 1⁆, v 2] := by
      funext i; fin_cases i <;> rfl
    have hr02 : Matrix.vecCons ⁅v 0, v 2⁆
        (LieModule.Cohomology.removeTwo (0 : Fin 3) 2 (by decide) v) = ![⁅v 0, v 2⁆, v 1] := by
      funext i; fin_cases i <;> rfl
    have hr12 : Matrix.vecCons ⁅v 1, v 2⁆
        (LieModule.Cohomology.removeTwo (1 : Fin 3) 2 (by decide) v) = ![⁅v 1, v 2⁆, v 0] := by
      funext i; fin_cases i <;> rfl
    dsimp only [q01, q02, q12]
    rw [hr01, hr02, hr12]
    change ((-1 : ℤ) ^ 1 • ωFun ![⁅v 0, v 1⁆, v 2] +
      ((-1 : ℤ) ^ 2 • ωFun ![⁅v 0, v 2⁆, v 1] +
       (-1 : ℤ) ^ 3 • ωFun ![⁅v 1, v 2⁆, v 0])) = (0 : k)
    have hval : ∀ x y z : DaniMainkar k G,
        ωFun ![⁅x, y⁆, z] = ∑ e : OrderedEdge G,
          (x.vert e.val.1 * y.vert e.val.2 - x.vert e.val.2 * y.vert e.val.1) * z.vert (f e) :=
      fun x y z ↦ by simp [ωFun]
    rw [hval, hval, hval]
    simp only [pow_one, neg_one_smul, neg_one_sq, one_smul, show (-1 : ℤ) ^ 3 = -1 by decide]
    change -(∑ e : OrderedEdge G, _) +
      ((∑ e : OrderedEdge G, _) + -(∑ e : OrderedEdge G, _)) = 0
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun e _ ↦ by rcases hfmem e with hfe | hfe <;> (rw [hfe]; ring)
  · intro x hx
    have hxe : ∀ e : OrderedEdge G, x.edge e = 0 := fun e ↦ by
      have h := hx (vertGen k G (f e))
      change ωFun ![x, vertGen k G (f e)] = 0 at h
      have h1 : ∀ (i : Fin m), s ⟨2 * i.val, by omega⟩ ≠ f e := fun i h1 ↦
        (Finset.mem_sdiff.mp (h1 ▸ Finset.orderEmbOfFin_mem S (by omega : S.card = 2 * m)
          ⟨2 * i.val, by omega⟩)).2 (Finset.mem_image_of_mem f (Finset.mem_univ e))
      have h2 : ∀ (i : Fin m), s ⟨2 * i.val + 1, by omega⟩ ≠ f e := fun i h2 ↦
        (Finset.mem_sdiff.mp (h2 ▸ Finset.orderEmbOfFin_mem S (by omega : S.card = 2 * m)
          ⟨2 * i.val + 1, by omega⟩)).2 (Finset.mem_image_of_mem f (Finset.mem_univ e))
      simp only [ωFun, Matrix.cons_val_zero, Matrix.cons_val_one, vertGen_vert, vertGen_edge,
        Pi.zero_apply, zero_mul, sub_zero, Pi.single_apply, mul_ite, mul_one, mul_zero] at h
      have hs0 : (∑ i : Fin m,
          ((if s ⟨2 * i.val, by omega⟩ = f e then x.vert (s ⟨2 * i.val, by omega⟩) else 0) *
            (if s ⟨2 * i.val + 1, by omega⟩ = f e then 1 else 0) -
           (if s ⟨2 * i.val + 1, by omega⟩ = f e then 1 else 0) *
            x.vert (s ⟨2 * i.val, by omega⟩))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [ite_eq_right (h1 i), ite_eq_right (h2 i)]; ring
      have he0 : ∀ e' : OrderedEdge G, e' ≠ e →
          (if f e' = f e then x.edge e' else 0) = 0 := fun e' hne ↦
        ite_eq_right fun heq ↦ hne (hfinj heq)
      have h' : (∑ e' : OrderedEdge G, if f e' = f e then x.edge e' else 0) +
          (∑ i : Fin m,
            ((if s ⟨2 * i.val, by omega⟩ = f e then x.vert (s ⟨2 * i.val, by omega⟩) else 0) *
              (if s ⟨2 * i.val + 1, by omega⟩ = f e then 1 else 0) -
             (if s ⟨2 * i.val + 1, by omega⟩ = f e then 1 else 0) *
              x.vert (s ⟨2 * i.val, by omega⟩))) = 0 := by
        simpa [Pi.single_apply, mul_ite, h1, h2] using h
      rw [hs0, add_zero,
        Finset.sum_eq_single e (fun e' _ hne ↦ he0 e' hne)
          (fun hm' ↦ absurd (Finset.mem_univ e) hm'), ite_eq_left rfl] at h'
      exact h'
    have hxv : ∀ v : V, x.vert v = 0 := fun v ↦ by
      by_cases hfv : ∃ e : OrderedEdge G, f e = v
      · obtain ⟨e, rfl⟩ := hfv
        have h := hx (edgeGen k G e); change ωFun ![x, edgeGen k G e] = 0 at h
        simp only [ωFun, Matrix.cons_val_zero, Matrix.cons_val_one, edgeGen_vert, edgeGen_edge,
          Pi.zero_apply, mul_zero, zero_sub, sub_self, Finset.sum_const_zero, add_zero,
          Pi.single_apply, ite_mul, one_mul, zero_mul] at h
        rw [Finset.sum_eq_single e (fun _ _ hne ↦ by simp [hne])
          (fun hm' ↦ absurd (Finset.mem_univ e) hm')] at h
        simpa using h
      · have hvS : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hm' ↦ by
          obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm'; exact hfv ⟨e, he⟩⟩
        obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S (by omega : S.card = 2 * m) ▸ hvS :
          v ∈ Set.range s)
        let i : Fin m := ⟨j.val / 2, by omega⟩
        by_cases hevj : j.val % 2 = 0
        · have h := hx (vertGen k G (s ⟨2 * i.val + 1, by omega⟩))
          change ωFun ![x, vertGen k G (s ⟨2 * i.val + 1, by omega⟩)] = 0 at h
          have he_zero : ∑ e : OrderedEdge G,
              (x.edge e * (vertGen k G (s ⟨2 * i.val + 1, by omega⟩)).vert (f e) -
               (vertGen k G (s ⟨2 * i.val + 1, by omega⟩)).edge e * x.vert (f e)) = 0 :=
            Finset.sum_eq_zero fun e _ ↦ by simp [hxe e, vertGen_edge]
          dsimp only [ωFun, Matrix.cons_val_zero, Matrix.cons_val_one] at h
          rw [he_zero, zero_add] at h
          have hterm_zero : ∀ i' : Fin m, i' ≠ i →
              (x.vert (s ⟨2 * i'.val, by omega⟩) *
                (vertGen k G (s ⟨2 * i.val + 1, by omega⟩)).vert (s ⟨2 * i'.val + 1, by omega⟩) -
               (vertGen k G (s ⟨2 * i.val + 1, by omega⟩)).vert (s ⟨2 * i'.val, by omega⟩) *
                x.vert (s ⟨2 * i'.val + 1, by omega⟩)) = 0 := fun i' hne ↦ by
            have hne' : i'.val ≠ i.val := fun heq ↦ hne (Fin.ext heq)
            have h1 : s ⟨2 * i'.val, by omega⟩ ≠ s ⟨2 * i.val + 1, by omega⟩ :=
              fun heq ↦ by
                have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            have h2 : s ⟨2 * i'.val + 1, by omega⟩ ≠ s ⟨2 * i.val + 1, by omega⟩ :=
              fun heq ↦ by
                have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            simp only [vertGen_vert, Pi.single_apply, ite_eq_right h1, ite_eq_right h2,
              mul_zero, zero_mul, sub_self]
          rw [Finset.sum_eq_single i (fun i' _ hne ↦ hterm_zero i' hne)
            (fun hm' ↦ absurd (Finset.mem_univ i) hm')] at h
          have hne' : s ⟨2 * i.val, by omega⟩ ≠ s ⟨2 * i.val + 1, by omega⟩ :=
            fun heq ↦ by
              have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
          simp only [vertGen_vert, Pi.single_apply, ite_eq_right hne', ↓reduceIte,
            mul_one, zero_mul, sub_zero] at h
          rw [show (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = j from Fin.ext (by dsimp [i]; omega),
            hj] at h; exact h
        · have h := hx (vertGen k G (s ⟨2 * i.val, by omega⟩))
          change ωFun ![x, vertGen k G (s ⟨2 * i.val, by omega⟩)] = 0 at h
          have he_zero : ∑ e : OrderedEdge G,
              (x.edge e * (vertGen k G (s ⟨2 * i.val, by omega⟩)).vert (f e) -
               (vertGen k G (s ⟨2 * i.val, by omega⟩)).edge e * x.vert (f e)) = 0 :=
            Finset.sum_eq_zero fun e _ ↦ by simp [hxe e, vertGen_edge]
          dsimp only [ωFun, Matrix.cons_val_zero, Matrix.cons_val_one] at h
          rw [he_zero, zero_add] at h
          have hterm_zero : ∀ i' : Fin m, i' ≠ i →
              (x.vert (s ⟨2 * i'.val, by omega⟩) *
                (vertGen k G (s ⟨2 * i.val, by omega⟩)).vert (s ⟨2 * i'.val + 1, by omega⟩) -
               (vertGen k G (s ⟨2 * i.val, by omega⟩)).vert (s ⟨2 * i'.val, by omega⟩) *
                x.vert (s ⟨2 * i'.val + 1, by omega⟩)) = 0 := fun i' hne ↦ by
            have hne' : i'.val ≠ i.val := fun heq ↦ hne (Fin.ext heq)
            have h1 : s ⟨2 * i'.val, by omega⟩ ≠ s ⟨2 * i.val, by omega⟩ :=
              fun heq ↦ by
                have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            have h2 : s ⟨2 * i'.val + 1, by omega⟩ ≠ s ⟨2 * i.val, by omega⟩ :=
              fun heq ↦ by
                have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            simp only [vertGen_vert, Pi.single_apply, ite_eq_right h1, ite_eq_right h2,
              mul_zero, zero_mul, sub_self]
          rw [Finset.sum_eq_single i (fun i' _ hne ↦ hterm_zero i' hne)
            (fun hm' ↦ absurd (Finset.mem_univ i) hm')] at h
          have hne' : s ⟨2 * i.val + 1, by omega⟩ ≠ s ⟨2 * i.val, by omega⟩ :=
            fun heq ↦ by
              have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
          simp only [vertGen_vert, Pi.single_apply, ite_eq_right hne', ↓reduceIte,
            one_mul, mul_zero, zero_sub, neg_eq_zero] at h
          rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = j from Fin.ext (by dsimp [i]; omega),
            hj] at h; exact h
    ext i <;> [exact hxv i; exact hxe i]

/-- Symplectic criterion for Dani–Mainkar Lie algebras (Pouseele–Tirao 2009; Aldi–Bevins 2024,
Thm. 13): `L(G)` is symplectic iff `|V| + |E|` is even and `G` admits a system of distinct
representatives (equivalently, `|E(C)| ≤ |V(C)|` on each connected component `C`). -/
theorem hasSymplecticForm_iff (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasSymplecticForm k G ↔
      Even (Fintype.card V + Fintype.card (OrderedEdge G)) ∧ HasSystemOfDistinctReps G :=
  ⟨hasSymplecticForm_mp k G, fun ⟨heven, hsdr⟩ ↦ hasSymplecticForm_mpr k G heven hsdr⟩

end Symplectic

end DaniMainkar
