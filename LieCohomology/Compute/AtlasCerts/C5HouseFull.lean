/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.AtlasCerts.C5HouseEssCerts
public import LieCohomology.Compute.AtlasCerts.Families

/-!
# Verified Betti vectors for C₅ and House (completing the 23-graph Atlas)

Combines the kernel-verified essential rank certificates from `C5HouseEssCerts` with
induced-subgraph Möbius inversion, `LowDegree`, `betti_euler_zero`, and Poincaré duality to prove
exact Betti vectors over any `[Field k] [CharZero k]`:

* `bettiNumber_c5`: `[1, 5, 20, 41, 70, 90, 70, 41, 20, 5, 1]`
* `bettiNumber_house`: `[1, 5, 24, 59, 105, 156, 156, 105, 59, 24, 5, 1]`

## Complete 23-graph Atlas index

* `Families.lean` (16 graphs): `bettiNumber_k1`, `bettiNumber_2k1`, `bettiNumber_3k1`,
  `bettiNumber_4k1`, `bettiNumber_p2`, `bettiNumber_p3`, `bettiNumber_p4`, `bettiNumber_p5`,
  `bettiNumber_p6`, `bettiNumber_s3`, `bettiNumber_s4`, `bettiNumber_p2_k1`,
  `bettiNumber_p2_2k1`, `bettiNumber_2p2`, `bettiNumber_p3_k1`, `bettiNumber_k3_k1`.
* `SmallCerts.lean` (4 graphs): `bettiNumber_k3`, `bettiNumber_paw`, `bettiNumber_c4`,
  `bettiNumber_diamond`.
* `K4Cert.lean` (1 graph): `bettiNumber_k4`.
* `C5HouseFull.lean` (2 graphs): `bettiNumber_c5`, `bettiNumber_house`.
-/

@[expose] public section

namespace LieCohomology.Compute.AtlasCerts

open DaniMainkar DaniMainkar.Literature LieCohomology.Compute

/-! ### Induced-subgraph isomorphism helper -/

private lemma ess_induce_eq_of_map {n m : ℕ} (k : Type) [Field k]
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (S : Finset (Fin n)) (f : Fin m → Fin n)
    (hmem : ∀ i, f i ∈ S) (hinj : Function.Injective f) (hcard : S.card = m)
    (hadj : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) (p : ℕ) :
    essentialBetti k (G.induce (S : Set (Fin n))) p = essentialBetti k H p := by
  classical
  let g : Fin m → S := fun i ↦ ⟨f i, hmem i⟩
  have hginj : Function.Injective g := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have hcard' : Fintype.card (Fin m) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe, hcard]
  let e : Fin m ≃ S := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hginj, hcard'⟩)
  let iso : H ≃g G.induce (S : Set (Fin n)) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ (hadj a b).symm }
  exact essentialBetti_congr (k := k) _ _ iso.symm p

private lemma ess_induce_univ_eq {n : ℕ} (k : Type) [Field k]
    (G : SimpleGraph (Fin n)) (p : ℕ) :
    essentialBetti k (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) p =
      essentialBetti k G p :=
  ess_induce_eq_of_map k G G Finset.univ id (fun _ ↦ Finset.mem_univ _) Function.injective_id
    (by simp) (fun _ _ ↦ Iff.rfl) p

private lemma betti_split_proper {n : ℕ} (k : Type) [Field k]
    (G : SimpleGraph (Fin n)) (p : ℕ) :
    bettiNumber k G p =
      essentialBetti k G p +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase Finset.univ,
          essentialBetti k (G.induce (S : Set (Fin n))) p := by
  classical
  rw [bettiNumber_eq_sum_essential k G p, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ),
    ess_induce_univ_eq]

private lemma ess_bot0 (k : Type) [Field k] (p : ℕ) :
    essentialBetti k (⊥ : SimpleGraph (Fin 0)) p = if p = 0 then 1 else 0 := by
  rw [essentialBetti_bot k 0 p]; by_cases hp : p = 0 <;> simp [hp, Ne.symm]

private lemma ess_bot1 (k : Type) [Field k] (p : ℕ) :
    essentialBetti k (⊥ : SimpleGraph (Fin 1)) p = if p = 1 then 1 else 0 := by
  rw [essentialBetti_bot k 1 p]; by_cases hp : p = 1 <;> simp [hp, Ne.symm]

private lemma ess_bot2 (k : Type) [Field k] (p : ℕ) :
    essentialBetti k (⊥ : SimpleGraph (Fin 2)) p = if p = 2 then 1 else 0 := by
  rw [essentialBetti_bot k 2 p]; by_cases hp : p = 2 <;> simp [hp, Ne.symm]

private abbrev p2Graph : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
private abbrev p3Graph : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
private abbrev p4Graph : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
private abbrev p2k1Graph : SimpleGraph (Fin 3) := graphOfEdges 3 [(0, 1)]

private lemma ess_p2 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    essentialBetti k p2Graph p = [0, 0, 2, 1].getD p 0 := by
  have hiso : p2Graph ≃g starGraph 1 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by decide }
  refine (essentialBetti_congr (k := k) _ _ hiso p).trans ?_
  change essentialBetti k (starGraph 1) p = _
  rw [essentialBetti_starGraph k 1 p]
  match p with
  | 0 | 1 | 2 | 3 => decide
  | p + 4 => simp [starEssFormula, show 2 * 1 + 1 < p + 4 by omega]

private lemma ess_p3 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    essentialBetti k p3Graph p = [0, 0, 1, 4, 3, 1].getD p 0 := by
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 0, 2], invFun := ![1, 0, 2], left_inv := by decide, right_inv := by decide }
  have hiso : p3Graph ≃g starGraph 2 :=
    { toEquiv := e
      map_rel_iff' := by decide }
  refine (essentialBetti_congr (k := k) _ _ hiso p).trans ?_
  change essentialBetti k (starGraph 2) p = _
  rw [essentialBetti_starGraph k 2 p]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | p + 6 => simp [starEssFormula, show 2 * 2 + 1 < p + 6 by omega]

private lemma ess_p2k1 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    essentialBetti k p2k1Graph p = [0, 0, 0, 2, 1].getD p 0 := by
  let f : Fin 2 ⊕ₗ Fin 1 ≃ Fin 3 :=
    { toFun := fun x ↦ match ofLex x with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2
      invFun := fun i ↦ match i with
        | 0 => toLex (Sum.inl 0) | 1 => toLex (Sum.inl 1) | 2 => toLex (Sum.inr 0)
      left_inv := fun x ↦ by
        cases hx : ofLex x with
        | inl a =>
          fin_cases a <;> (dsimp only; rw [hx, ← toLex_ofLex x, hx]; rfl)
        | inr b =>
          fin_cases b; (dsimp only; rw [hx, ← toLex_ofLex x, hx]; rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hiso : sumGraph p2Graph (⊥ : SimpleGraph (Fin 1)) ≃g p2k1Graph :=
    { toEquiv := f
      map_rel_iff' := fun {a b} ↦ by
        cases ha : ofLex a with
        | inl x => cases hb : ofLex b with
          | inl y =>
            have ha' : a = toLex (Sum.inl x) := (toLex_ofLex a).symm.trans (congrArg toLex ha)
            have hb' : b = toLex (Sum.inl y) := (toLex_ofLex b).symm.trans (congrArg toLex hb)
            subst ha'; subst hb'; fin_cases x <;> fin_cases y <;> decide
          | inr y =>
            have ha' : a = toLex (Sum.inl x) := (toLex_ofLex a).symm.trans (congrArg toLex ha)
            have hb' : b = toLex (Sum.inr y) := (toLex_ofLex b).symm.trans (congrArg toLex hb)
            subst ha'; subst hb'; fin_cases x <;> fin_cases y <;> decide
        | inr x => cases hb : ofLex b with
          | inl y =>
            have ha' : a = toLex (Sum.inr x) := (toLex_ofLex a).symm.trans (congrArg toLex ha)
            have hb' : b = toLex (Sum.inl y) := (toLex_ofLex b).symm.trans (congrArg toLex hb)
            subst ha'; subst hb'; fin_cases x; fin_cases y <;> decide
          | inr y =>
            have ha' : a = toLex (Sum.inr x) := (toLex_ofLex a).symm.trans (congrArg toLex ha)
            have hb' : b = toLex (Sum.inr y) := (toLex_ofLex b).symm.trans (congrArg toLex hb)
            subst ha'; subst hb'; fin_cases x; fin_cases y; decide }
  refine (essentialBetti_congr (k := k) _ _ hiso.symm p).trans ?_
  change essentialBetti k (sumGraph p2Graph (⊥ : SimpleGraph (Fin 1))) p = _
  rw [essentialBetti_sumGraph k _ _ p]
  simp_rw [ess_p2, ess_bot1]
  match p with
  | 0 | 1 | 2 | 3 | 4 => decide
  | p + 5 =>
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    by_cases h4 : 4 ≤ i
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using h4 : [0, 0, 2, 1].length ≤ i)]
    · simp [show p + 5 - i ≠ 1 by omega]

private lemma ess_k3 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    p ∈ ({3, 4, 5} : Set ℕ) →
    essentialBetti k k3Graph p = [0, 0, 2, 9, 8, 3, 1].getD p 0 := by
  intro hp
  have hsp := betti_split_proper k k3Graph p
  have hlist : (Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by decide
  rw [hlist] at hsp
  repeat rw [Finset.sum_insert (by decide)] at hsp
  rw [Finset.sum_singleton] at hsp
  rw [ess_induce_eq_of_map k k3Graph (⊥ : SimpleGraph (Fin 0)) ∅ (fun i ↦ i.elim0)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) p,
      ess_induce_eq_of_map k k3Graph (⊥ : SimpleGraph (Fin 1)) {0} ![0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k k3Graph (⊥ : SimpleGraph (Fin 1)) {1} ![1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k k3Graph (⊥ : SimpleGraph (Fin 1)) {2} ![2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k k3Graph p2Graph {0, 1} ![0, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k k3Graph p2Graph {0, 2} ![0, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k k3Graph p2Graph {1, 2} ![1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      bettiNumber_k3, ess_bot0, ess_bot1, ess_p2] at hsp
  rcases hp with rfl | rfl | rfl <;> (norm_num at hsp ⊢; omega)

/-! ### Essential Betti numbers of `P₄`, `Paw`, and `C₄` at `p = 3, 4, 5` -/

private lemma ess_p4 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    p ∈ ({3, 4, 5} : Set ℕ) →
    essentialBetti k p4Graph p = [0, 0, 0, 1, 8, 9, 4, 1].getD p 0 := by
  intro hp
  have hsp := betti_split_proper k p4Graph p
  have hlist : (Finset.univ : Finset (Finset (Fin 4))).erase Finset.univ =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [hlist] at hsp
  repeat rw [Finset.sum_insert (by decide)] at hsp
  rw [Finset.sum_singleton] at hsp
  rw [ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 0)) ∅ (fun i ↦ i.elim0)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) p,
      ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 1)) {0} ![0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 1)) {1} ![1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 1)) {2} ![2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 1)) {3} ![3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph p2Graph {0, 1} ![0, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 2)) {0, 2} ![0, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 2)) {0, 3} ![0, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph p2Graph {1, 2} ![1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph (⊥ : SimpleGraph (Fin 2)) {1, 3} ![1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph p2Graph {2, 3} ![2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph p3Graph {0, 1, 2} ![0, 1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph p2k1Graph {0, 1, 3} ![0, 1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph p2k1Graph {0, 2, 3} ![2, 3, 0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k p4Graph p3Graph {1, 2, 3} ![1, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      bettiNumber_p4, ess_bot0, ess_bot1, ess_bot2, ess_p2, ess_p3, ess_p2k1] at hsp
  rcases hp with rfl | rfl | rfl <;> (norm_num at hsp ⊢; omega)

private lemma ess_paw (k : Type) [Field k] [CharZero k] (p : ℕ) :
    p ∈ ({3, 4, 5} : Set ℕ) →
    essentialBetti k pawGraph p = [0, 0, 0, 3, 15, 21, 13, 4, 1].getD p 0 := by
  intro hp
  have hsp := betti_split_proper k pawGraph p
  have hlist : (Finset.univ : Finset (Finset (Fin 4))).erase Finset.univ =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [hlist] at hsp
  repeat rw [Finset.sum_insert (by decide)] at hsp
  rw [Finset.sum_singleton] at hsp
  rw [ess_induce_eq_of_map k pawGraph (⊥ : SimpleGraph (Fin 0)) ∅ (fun i ↦ i.elim0)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) p,
      ess_induce_eq_of_map k pawGraph (⊥ : SimpleGraph (Fin 1)) {0} ![0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph (⊥ : SimpleGraph (Fin 1)) {1} ![1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph (⊥ : SimpleGraph (Fin 1)) {2} ![2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph (⊥ : SimpleGraph (Fin 1)) {3} ![3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph p2Graph {0, 1} ![0, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph p2Graph {0, 2} ![0, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph (⊥ : SimpleGraph (Fin 2)) {0, 3} ![0, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph p2Graph {1, 2} ![1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph (⊥ : SimpleGraph (Fin 2)) {1, 3} ![1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph p2Graph {2, 3} ![2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph k3Graph {0, 1, 2} ![0, 1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph p2k1Graph {0, 1, 3} ![0, 1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph p3Graph {0, 2, 3} ![0, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k pawGraph p3Graph {1, 2, 3} ![1, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      bettiNumber_paw, ess_bot0, ess_bot1, ess_bot2, ess_p2, ess_p3, ess_p2k1,
      ess_k3 k p hp] at hsp
  rcases hp with rfl | rfl | rfl <;> (norm_num at hsp ⊢; omega)

private lemma ess_c4 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    p ∈ ({3, 4, 5} : Set ℕ) →
    essentialBetti k c4Graph p = [0, 0, 0, 5, 16, 21, 14, 4, 1].getD p 0 := by
  intro hp
  have hsp := betti_split_proper k c4Graph p
  have hlist : (Finset.univ : Finset (Finset (Fin 4))).erase Finset.univ =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [hlist] at hsp
  repeat rw [Finset.sum_insert (by decide)] at hsp
  rw [Finset.sum_singleton] at hsp
  rw [ess_induce_eq_of_map k c4Graph (⊥ : SimpleGraph (Fin 0)) ∅ (fun i ↦ i.elim0)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) p,
      ess_induce_eq_of_map k c4Graph (⊥ : SimpleGraph (Fin 1)) {0} ![0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph (⊥ : SimpleGraph (Fin 1)) {1} ![1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph (⊥ : SimpleGraph (Fin 1)) {2} ![2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph (⊥ : SimpleGraph (Fin 1)) {3} ![3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p2Graph {0, 1} ![0, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph (⊥ : SimpleGraph (Fin 2)) {0, 2} ![0, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p2Graph {0, 3} ![0, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p2Graph {1, 2} ![1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph (⊥ : SimpleGraph (Fin 2)) {1, 3} ![1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p2Graph {2, 3} ![2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p3Graph {0, 1, 2} ![0, 1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p3Graph {0, 1, 3} ![1, 0, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p3Graph {0, 2, 3} ![0, 3, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c4Graph p3Graph {1, 2, 3} ![1, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      bettiNumber_c4, ess_bot0, ess_bot1, ess_bot2, ess_p2, ess_p3] at hsp
  rcases hp with rfl | rfl | rfl <;> (norm_num at hsp ⊢; omega)

/-! ### Full Betti vector of `C₅` -/

private lemma c5_proper_sum (k : Type) [Field k] [CharZero k] (p : ℕ)
    (hp : p ∈ ({3, 4} : Set ℕ)) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ,
      essentialBetti k (c5Graph.induce (S : Set (Fin 5))) p =
    if p = 3 then 40 else 60 := by
  have hp345 : p ∈ ({3, 4, 5} : Set ℕ) := by rcases hp with rfl | rfl <;> simp
  have hlist : (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ =
      {∅, {0}, {1}, {2}, {3}, {4},
       {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4},
       {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
       {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4},
       {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} := by decide
  rw [hlist]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 0)) ∅ (fun i ↦ i.elim0)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 1)) {0} ![0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 1)) {1} ![1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 1)) {2} ![2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 1)) {3} ![3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 1)) {4} ![4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2Graph {0, 1} ![0, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 2)) {0, 2} ![0, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 2)) {0, 3} ![0, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2Graph {0, 4} ![0, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2Graph {1, 2} ![1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 2)) {1, 3} ![1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 2)) {1, 4} ![1, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2Graph {2, 3} ![2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph (⊥ : SimpleGraph (Fin 2)) {2, 4} ![2, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2Graph {3, 4} ![3, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p3Graph {0, 1, 2} ![0, 1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2k1Graph {0, 1, 3} ![0, 1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p3Graph {0, 1, 4} ![1, 0, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2k1Graph {0, 2, 3} ![2, 3, 0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2k1Graph {0, 2, 4} ![0, 4, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p3Graph {0, 3, 4} ![0, 4, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p3Graph {1, 2, 3} ![1, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2k1Graph {1, 2, 4} ![1, 2, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p2k1Graph {1, 3, 4} ![3, 4, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p3Graph {2, 3, 4} ![2, 3, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p4Graph {0, 1, 2, 3} ![0, 1, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p4Graph {0, 1, 2, 4} ![2, 1, 0, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p4Graph {0, 1, 3, 4} ![1, 0, 4, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p4Graph {0, 2, 3, 4} ![0, 4, 3, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k c5Graph p4Graph {1, 2, 3, 4} ![1, 2, 3, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_bot0, ess_bot1, ess_bot2, ess_p2, ess_p3, ess_p2k1, ess_p4 k p hp345]
  rcases hp with rfl | rfl <;> norm_num

/-- Exact Betti vector of `C₅`: `[1, 5, 20, 41, 70, 90, 70, 41, 20, 5, 1]`. -/
theorem bettiNumber_c5 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k c5Graph p = [1, 5, 20, 41, 70, 90, 70, 41, 20, 5, 1].getD p 0 := by
  have hb0 : bettiNumber k c5Graph 0 = 1 := bettiNumber_zero k c5Graph
  have hb1 : bettiNumber k c5Graph 1 = 5 := by simpa using bettiNumber_one k c5Graph
  have hb2 : bettiNumber k c5Graph 2 = 20 := by
    have h := bettiNumber_two k c5Graph
    have ht : (c5Graph.cliqueFinset 3).card = 0 := by decide
    have hdeg : ∑ v : Fin 5, (c5Graph.degree v) ^ 2 = 20 := by decide
    rw [Fintype.card_fin, ht, hdeg] at h; omega
  have hb3 : bettiNumber k c5Graph 3 = 41 := by
    rw [betti_split_proper k c5Graph 3, essentialBetti_c5_three k,
      c5_proper_sum k 3 (by simp)]
    norm_num
  have hb4 : bettiNumber k c5Graph 4 = 70 := by
    rw [betti_split_proper k c5Graph 4, essentialBetti_c5_four k,
      c5_proper_sum k 4 (by simp)]
    norm_num
  have hb10 : bettiNumber k c5Graph 10 = 1 :=
    (bettiNumber_dual_graphOfEdges k check_c5Edges (p := 0) (by decide)).trans hb0
  have hb9 : bettiNumber k c5Graph 9 = 5 :=
    (bettiNumber_dual_graphOfEdges k check_c5Edges (p := 1) (by decide)).trans hb1
  have hb8 : bettiNumber k c5Graph 8 = 20 :=
    (bettiNumber_dual_graphOfEdges k check_c5Edges (p := 2) (by decide)).trans hb2
  have hb7 : bettiNumber k c5Graph 7 = 41 :=
    (bettiNumber_dual_graphOfEdges k check_c5Edges (p := 3) (by decide)).trans hb3
  have hb6 : bettiNumber k c5Graph 6 = 70 :=
    (bettiNumber_dual_graphOfEdges k check_c5Edges (p := 4) (by decide)).trans hb4
  have hb5 : bettiNumber k c5Graph 5 = 90 := by
    have he := betti_euler_zero k check_c5Edges
    have he' : ∑ p ∈ Finset.range 11, ((-1 : ℤ) ^ p * (bettiNumber k c5Graph p : ℤ)) = 0 := by
      rw [show (5 + c5Edges.length + 1) = 11 from rfl] at he; exact he
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he'
    rw [hb0, hb1, hb2, hb3, hb4, hb6, hb7, hb8, hb9, hb10] at he'
    norm_num at he'; omega
  match p with
  | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3 | 4 => exact hb4
  | 5 => exact hb5 | 6 => exact hb6 | 7 => exact hb7 | 8 => exact hb8 | 9 => exact hb9
  | 10 => exact hb10
  | p + 11 =>
    have h0 := bettiNumber_eq_zero_of_lt k c5Graph (p := p + 11) (by
      rw [Fintype.card_fin, show Fintype.card (OrderedEdge c5Graph) = 5 from by
        rw [Fintype.card_congr (edgeOrderIso c5Graph c5Edges
          (edgesMatchGraph_of_check check_c5Edges)).symm, Fintype.card_fin]; rfl]; omega)
    simp [h0]

/-! ### Full Betti vector of `House` -/

private lemma house_proper_sum (k : Type) [Field k] [CharZero k] (p : ℕ)
    (hp : p ∈ ({3, 4, 5} : Set ℕ)) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ,
      essentialBetti k (houseGraph.induce (S : Set (Fin 5))) p =
    if p = 3 then 58 else if p = 4 then 91 else 90 := by
  have hlist : (Finset.univ : Finset (Finset (Fin 5))).erase Finset.univ =
      {∅, {0}, {1}, {2}, {3}, {4},
       {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4},
       {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
       {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4},
       {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} := by decide
  rw [hlist]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 0)) ∅ (fun i ↦ i.elim0)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 1)) {0} ![0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 1)) {1} ![1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 1)) {2} ![2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 1)) {3} ![3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 1)) {4} ![4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2Graph {0, 1} ![0, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 2)) {0, 2} ![0, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2Graph {0, 3} ![0, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 2)) {0, 4} ![0, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2Graph {1, 2} ![1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 2)) {1, 3} ![1, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph (⊥ : SimpleGraph (Fin 2)) {1, 4} ![1, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2Graph {2, 3} ![2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2Graph {2, 4} ![2, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2Graph {3, 4} ![3, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p3Graph {0, 1, 2} ![0, 1, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p3Graph {0, 1, 3} ![1, 0, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2k1Graph {0, 1, 4} ![0, 1, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p3Graph {0, 2, 3} ![0, 3, 2]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2k1Graph {0, 2, 4} ![2, 4, 0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p3Graph {0, 3, 4} ![0, 3, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p3Graph {1, 2, 3} ![1, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p3Graph {1, 2, 4} ![1, 2, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p2k1Graph {1, 3, 4} ![3, 4, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph k3Graph {2, 3, 4} ![2, 3, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph c4Graph {0, 1, 2, 3} ![0, 1, 2, 3]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p4Graph {0, 1, 2, 4} ![0, 1, 2, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph p4Graph {0, 1, 3, 4} ![1, 0, 3, 4]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph pawGraph {0, 2, 3, 4} ![2, 4, 3, 0]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_induce_eq_of_map k houseGraph pawGraph {1, 2, 3, 4} ![3, 4, 2, 1]
        (by decide) (by decide) (by decide) (by decide) p,
      ess_bot0, ess_bot1, ess_bot2, ess_p2, ess_p3, ess_p2k1,
      ess_k3 k p hp, ess_c4 k p hp, ess_p4 k p hp, ess_paw k p hp]
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- Exact Betti vector of `House`: `[1, 5, 24, 59, 105, 156, 156, 105, 59, 24, 5, 1]`. -/
theorem bettiNumber_house (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k houseGraph p =
      [1, 5, 24, 59, 105, 156, 156, 105, 59, 24, 5, 1].getD p 0 := by
  have hb0 : bettiNumber k houseGraph 0 = 1 := bettiNumber_zero k houseGraph
  have hb1 : bettiNumber k houseGraph 1 = 5 := by simpa using bettiNumber_one k houseGraph
  have hb2 : bettiNumber k houseGraph 2 = 24 := by
    have h := bettiNumber_two k houseGraph
    have ht : (houseGraph.cliqueFinset 3).card = 1 := by decide
    have hdeg : ∑ v : Fin 5, (houseGraph.degree v) ^ 2 = 30 := by decide
    rw [Fintype.card_fin, ht, hdeg] at h; omega
  have hb3 : bettiNumber k houseGraph 3 = 59 := by
    rw [betti_split_proper k houseGraph 3, essentialBetti_house_three k,
      house_proper_sum k 3 (by simp)]
    norm_num
  have hb4 : bettiNumber k houseGraph 4 = 105 := by
    rw [betti_split_proper k houseGraph 4, essentialBetti_house_four k,
      house_proper_sum k 4 (by simp)]
    norm_num
  have hb5 : bettiNumber k houseGraph 5 = 156 := by
    rw [betti_split_proper k houseGraph 5, essentialBetti_house_five k,
      house_proper_sum k 5 (by simp)]
    norm_num
  have hb11 : bettiNumber k houseGraph 11 = 1 :=
    (bettiNumber_dual_graphOfEdges k check_houseEdges (p := 0) (by decide)).trans hb0
  have hb10 : bettiNumber k houseGraph 10 = 5 :=
    (bettiNumber_dual_graphOfEdges k check_houseEdges (p := 1) (by decide)).trans hb1
  have hb9 : bettiNumber k houseGraph 9 = 24 :=
    (bettiNumber_dual_graphOfEdges k check_houseEdges (p := 2) (by decide)).trans hb2
  have hb8 : bettiNumber k houseGraph 8 = 59 :=
    (bettiNumber_dual_graphOfEdges k check_houseEdges (p := 3) (by decide)).trans hb3
  have hb7 : bettiNumber k houseGraph 7 = 105 :=
    (bettiNumber_dual_graphOfEdges k check_houseEdges (p := 4) (by decide)).trans hb4
  have hb6 : bettiNumber k houseGraph 6 = 156 :=
    (bettiNumber_dual_graphOfEdges k check_houseEdges (p := 5) (by decide)).trans hb5
  match p with
  | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3 | 4 => exact hb4
  | 5 => exact hb5 | 6 => exact hb6 | 7 => exact hb7 | 8 => exact hb8 | 9 => exact hb9
  | 10 => exact hb10 | 11 => exact hb11
  | p + 12 =>
    have h0 := bettiNumber_eq_zero_of_lt k houseGraph (p := p + 12) (by
      rw [Fintype.card_fin, show Fintype.card (OrderedEdge houseGraph) = 6 from by
        rw [Fintype.card_congr (edgeOrderIso houseGraph houseEdges
          (edgesMatchGraph_of_check check_houseEdges)).symm, Fintype.card_fin]; rfl]; omega)
    simp [h0]

end LieCohomology.Compute.AtlasCerts
