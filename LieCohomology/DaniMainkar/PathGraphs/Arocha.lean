/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.TotalPoly

/-!
# Arocha (1984) independent sets and composition formula for path graphs

Proves Arocha's count of independent sets of cardinality `m` in `P_n` and the
sum-of-compositions formula for `b_n(x)` (`arXiv:2611.17014v2`, Proposition 5.1) over an
arbitrary field `k`:

* `DaniMainkar.pathIndepSets`
* `DaniMainkar.card_indepSet_pathGraph` (Arocha 1984)
* `DaniMainkar.validPathComps`
* `DaniMainkar.pathPoincarePoly_eq_sum_runs` (Proposition 5.1)
-/

@[expose] public section

namespace DaniMainkar

/-! ### Arocha (1984) independent sets of path graphs -/

/-- The finset of independent sets of cardinality `m` in `P_n`. -/
def pathIndepSets (n m : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ S.card = m ∧ (SimpleGraph.pathGraph n).IsIndepSet (S : Set (Fin n))

private lemma isIndepSet_pathGraph_iff {n : ℕ} (S : Finset (Fin n)) :
    (SimpleGraph.pathGraph n).IsIndepSet (S : Set (Fin n)) ↔
      ∀ a ∈ S, ∀ b ∈ S, a.val + 1 ≠ b.val := by
  constructor
  · intro h a ha b hb hab
    exact h ha hb (by intro he; have := congrArg Fin.val he; omega)
      (SimpleGraph.pathGraph_adj.mpr (Or.inl hab))
  · intro h a ha b hb _ hadj
    rcases SimpleGraph.pathGraph_adj.mp hadj with hab | hba
    · exact h a ha b hb hab
    · exact h b hb a ha hba

/-- Arocha's formula (1984): the number of independent sets of size `m` in `P_n` is
`Nat.choose (n + 1 - m) m` (matching `Nat.choose (n - m + 1) m` whenever `m ≤ n + 1`). -/
theorem card_indepSet_pathGraph (n m : ℕ) :
    (pathIndepSets n m).card = Nat.choose (n + 1 - m) m := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    cases m with
    | zero =>
      have : pathIndepSets n 0 = {∅} := by
        ext S; simp only [pathIndepSets, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_eq_zero, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, by subst h; intro x hx; simp at hx⟩⟩
      simp [this]
    | succ m =>
      match n with
      | 0 =>
        have : pathIndepSets 0 (m + 1) = ∅ := by
          ext S; simp only [pathIndepSets, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hcard; have hle := S.card_le_univ; rw [Fintype.card_fin] at hle; omega
        simp [this]
      | 1 =>
        cases m with
        | zero =>
          have : pathIndepSets 1 1 = {{0}} := by
            ext S; simp only [pathIndepSets, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hcard, _⟩
              obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
              fin_cases x; rfl
            · rintro rfl; exact ⟨by simp, by rw [isIndepSet_pathGraph_iff]; simp⟩
          simp [this]
        | succ m' =>
          have : pathIndepSets 1 (m' + 2) = ∅ := by
            ext S; simp only [pathIndepSets, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hcard; have := S.card_le_univ; simp at this; omega
          simp [this]
      | n' + 2 =>
        let last : Fin (n' + 2) := Fin.last (n' + 1)
        let A := (pathIndepSets (n' + 2) (m + 1)).filter fun S ↦ last ∉ S
        let B := (pathIndepSets (n' + 2) (m + 1)).filter fun S ↦ last ∈ S
        have hpart : (pathIndepSets (n' + 2) (m + 1)).card = A.card + B.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext S; simp [A, B]; tauto
          · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
        have hA : A.card = (pathIndepSets (n' + 1) (m + 1)).card := by
          let emb : Fin (n' + 1) ↪ Fin (n' + 2) := Fin.castSuccEmb
          refine Finset.card_bij (fun S _ ↦ Finset.univ.filter fun i : Fin (n' + 1) ↦ emb i ∈ S)
            ?_ ?_ ?_
          · intro S hS
            obtain ⟨hSi, hnot⟩ := Finset.mem_filter.mp hS
            obtain ⟨hcard, hind⟩ := (Finset.mem_filter.mp hSi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · have heq : (Finset.univ.filter fun i : Fin (n' + 1) ↦ emb i ∈ S).map emb = S := by
                ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
                constructor
                · rintro ⟨i, hi, rfl⟩; exact hi
                · intro hx
                  have hne : x ≠ last := fun he ↦ hnot (he ▸ hx)
                  have hlt : x.val < n' + 1 := by
                    have := x.isLt; have : x.val ≠ n' + 1 := fun h ↦ hne (Fin.ext h); omega
                  exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
              rw [← Finset.card_map emb, heq, hcard]
            · rw [isIndepSet_pathGraph_iff] at hind ⊢
              intro a ha b hb hab
              exact hind (emb a) (Finset.mem_filter.mp ha).2 (emb b)
                (Finset.mem_filter.mp hb).2 (by simpa [emb] using hab)
          · intro S₁ hS₁ S₂ hS₂ heq
            have hn1 := (Finset.mem_filter.mp hS₁).2
            have hn2 := (Finset.mem_filter.mp hS₂).2
            ext x
            by_cases hx : x = last
            · subst hx; simp [hn1, hn2]
            · have hlt : x.val < n' + 1 := by
                have := x.isLt; have : x.val ≠ n' + 1 := fun h ↦ hx (Fin.ext h); omega
              have hm := Finset.ext_iff.mp heq ⟨x.val, hlt⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              have hfx : emb ⟨x.val, hlt⟩ = x := Fin.ext rfl
              rwa [hfx] at hm
          · intro T hT
            obtain ⟨hcard, hind⟩ := (Finset.mem_filter.mp hT).2
            refine ⟨T.map emb, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [Finset.card_map, hcard], ?_⟩, ?_⟩, ?_⟩
            · rw [isIndepSet_pathGraph_iff] at hind ⊢
              intro a ha b hb hab
              obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
              obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
              exact hind a' ha' b' hb' (by simpa [emb] using hab)
            · simp only [Finset.mem_map, not_exists, not_and]
              intro i _ he; have := congrArg Fin.val he; simp [emb, last] at this; omega
            · ext i; simp [emb]
        have hB : B.card = (pathIndepSets n' m).card := by
          let emb : Fin n' ↪ Fin (n' + 2) := ⟨fun i ↦ ⟨i.val, by omega⟩,
            fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩
          refine Finset.card_bij (fun S _ ↦ Finset.univ.filter fun i : Fin n' ↦ emb i ∈ S)
            ?_ ?_ ?_
          · intro S hS
            obtain ⟨hSi, hmem⟩ := Finset.mem_filter.mp hS
            obtain ⟨hcard, hind⟩ := (Finset.mem_filter.mp hSi).2
            have hpenult : (⟨n', by omega⟩ : Fin (n' + 2)) ∉ S := fun hp ↦
              (isIndepSet_pathGraph_iff S).mp hind ⟨n', by omega⟩ hp last hmem (by simp [last])
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · have heq : insert last
                  ((Finset.univ.filter fun i : Fin n' ↦ emb i ∈ S).map emb) = S := by
                ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, emb]
                constructor
                · rintro (rfl | ⟨i, hi, rfl⟩)
                  · exact hmem
                  · exact hi
                · intro hx
                  by_cases hxl : x = last
                  · left; exact hxl
                  · right
                    have hxp : x.val ≠ n' := fun h ↦
                      hpenult ((show x = ⟨n', by omega⟩ from Fin.ext h) ▸ hx)
                    have hxl' : x.val ≠ n' + 1 := fun h ↦ hxl (Fin.ext h)
                    have hlt : x.val < n' := by have := x.isLt; omega
                    exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
              have hnot_map : last ∉ (Finset.univ.filter fun i : Fin n' ↦ emb i ∈ S).map emb := by
                simp only [Finset.mem_map, not_exists, not_and]
                intro i _ he
                have hv : i.val = n' + 1 := congrArg Fin.val he
                have := i.isLt; omega
              have hcs := congrArg Finset.card heq
              rw [Finset.card_insert_of_notMem hnot_map, Finset.card_map, hcard] at hcs
              omega
            · rw [isIndepSet_pathGraph_iff] at hind ⊢
              intro a ha b hb hab
              exact hind (emb a) (Finset.mem_filter.mp ha).2 (emb b)
                (Finset.mem_filter.mp hb).2 (by exact hab)
          · intro S₁ hS₁ S₂ hS₂ heq
            obtain ⟨h1i, hm1⟩ := Finset.mem_filter.mp hS₁
            obtain ⟨h2i, hm2⟩ := Finset.mem_filter.mp hS₂
            have hp1 : (⟨n', by omega⟩ : Fin (n' + 2)) ∉ S₁ := fun hp ↦
              (isIndepSet_pathGraph_iff S₁).mp (Finset.mem_filter.mp h1i).2.2 _ hp last hm1
                (by simp [last])
            have hp2 : (⟨n', by omega⟩ : Fin (n' + 2)) ∉ S₂ := fun hp ↦
              (isIndepSet_pathGraph_iff S₂).mp (Finset.mem_filter.mp h2i).2.2 _ hp last hm2
                (by simp [last])
            ext x
            by_cases hx : x = last
            · subst hx; simp [hm1, hm2]
            · by_cases hp : x.val = n'
              · have hxe : x = ⟨n', by omega⟩ := Fin.ext hp
                rw [hxe]; simp [hp1, hp2]
              · have hxl' : x.val ≠ n' + 1 := fun h ↦ hx (Fin.ext h)
                have hlt : x.val < n' := by have := x.isLt; omega
                have hm := Finset.ext_iff.mp heq ⟨x.val, hlt⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                have hfx : emb ⟨x.val, hlt⟩ = x := Fin.ext rfl
                rwa [hfx] at hm
          · intro T hT
            obtain ⟨hcard, hind⟩ := (Finset.mem_filter.mp hT).2
            have hnot_map : last ∉ T.map emb := by
              simp only [Finset.mem_map, not_exists, not_and]
              intro i _ he
              have hv : i.val = n' + 1 := congrArg Fin.val he
              have := i.isLt; omega
            refine ⟨insert last (T.map emb), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [Finset.card_insert_of_notMem hnot_map, Finset.card_map, hcard], ?_⟩,
                Finset.mem_insert_self _ _⟩, ?_⟩
            · rw [isIndepSet_pathGraph_iff] at hind ⊢
              intro a ha b hb hab
              simp only [Finset.mem_insert, Finset.mem_map] at ha hb
              rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
              · simp [last] at hab
              · change (n' + 1) + 1 = b'.val at hab; omega
              · change a'.val + 1 = n' + 1 at hab; have := a'.isLt; omega
              · exact hind a' ha' b' hb' (by exact hab)
            · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_map]
              constructor
              · rintro (he | ⟨j, hj, hje⟩)
                · have hv : i.val = n' + 1 := congrArg Fin.val he
                  have := i.isLt; omega
                · exact emb.injective hje ▸ hj
              · intro hi; right; exact ⟨i, hi, rfl⟩
        rw [hpart, hA, hB, ih (n' + 1) (by omega) (m + 1), ih n' (by omega) m]
        by_cases hle : m ≤ n' + 1
        · rw [show n' + 2 + 1 - (m + 1) = (n' + 1 - m) + 1 by omega,
            show n' + 1 + 1 - (m + 1) = n' + 1 - m by omega,
            show n' + 1 - m = n' + 1 - m by rfl,
            Nat.choose_succ_succ, add_comm]
        · have h1 : n' + 2 - m < m + 1 := by omega
          have h2 : n' + 1 - m < m + 1 := by omega
          have h3 : n' + 1 - m < m := by omega
          rw [show n' + 2 + 1 - (m + 1) = n' + 2 - m by omega,
            show n' + 1 + 1 - (m + 1) = n' + 1 - m by omega,
            Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2,
            Nat.choose_eq_zero_of_lt h3]

/-! ### Proposition 5.1 — Composition decomposition of `b_n(x)` -/

/-- Valid ordered lists of positive component lengths for induced subgraphs of `P_n`. -/
def validPathComps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
    validPathComps n ∪
    (Finset.Icc 1 (n + 1)).biUnion fun m ↦
      if m = n + 1 then {[m]}
      else (validPathComps (n - m)).image fun rest ↦ rest ++ [m]

private lemma mem_validPathComps_iff (n : ℕ) (L : List ℕ) :
    L ∈ validPathComps n ↔ (∀ m ∈ L, 1 ≤ m) ∧ L.sum + (L.length - 1) ≤ n := by
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [validPathComps, Finset.mem_singleton, Nat.le_zero]
      constructor
      · rintro rfl; simp
      · rintro ⟨hpos, hsum⟩
        cases L with
        | nil => rfl
        | cons m rest => have := hpos m (by simp); simp at hsum; omega
    | n' + 1 =>
      simp only [validPathComps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro (h | ⟨m, ⟨hm1, hmn⟩, hmem⟩)
        · obtain ⟨hpos, hsum⟩ := (ih n' (by omega) L).mp h
          exact ⟨hpos, by omega⟩
        · by_cases heq : m = n' + 1
          · rw [ite_eq_left heq, Finset.mem_singleton] at hmem
            subst hmem; exact ⟨by simp; omega, by simp; omega⟩
          · rw [ite_eq_right heq, Finset.mem_image] at hmem
            obtain ⟨rest, hrest, rfl⟩ := hmem
            obtain ⟨hpos, hsum⟩ := (ih (n' - m) (by omega) rest).mp hrest
            refine ⟨fun x hx ↦ ?_, ?_⟩
            · rcases List.mem_append.mp hx with hx' | hx'
              · exact hpos x hx'
              · simp only [List.mem_singleton] at hx'; subst hx'; exact hm1
            · rw [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton]
              cases rest with
              | nil => simp; omega
              | cons r rs => simp only [List.length_cons, Nat.add_sub_cancel] at hsum ⊢; omega
      · rintro ⟨hpos, hsum⟩
        cases Leq : L.reverse with
        | nil =>
          have : L = [] := List.reverse_eq_nil_iff.mp Leq
          subst this; left; exact (ih n' (by omega) []).mpr (by simp)
        | cons m rrev =>
          have hL : L = rrev.reverse ++ [m] := by
            have := congrArg List.reverse Leq; simpa using this
          set rest := rrev.reverse
          rw [hL] at hpos hsum ⊢
          have hm1 : 1 ≤ m := hpos m (by simp)
          have hmn : m ≤ n' + 1 := by
            rw [List.sum_append, List.sum_singleton, List.length_append,
              List.length_singleton] at hsum; omega
          by_cases hle : rest.sum + m + (rest.length + 1 - 1) ≤ n'
          · left; exact (ih n' (by omega) (rest ++ [m])).mpr ⟨hpos, by
              rw [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton]
              exact hle⟩
          · right
            refine ⟨m, ⟨hm1, hmn⟩, ?_⟩
            by_cases heq : m = n' + 1
            · rw [ite_eq_left heq, Finset.mem_singleton]
              have hrest_nil : rest = [] := by
                rw [List.sum_append, List.sum_singleton, List.length_append,
                  List.length_singleton] at hsum
                cases hrest : rest with
                | nil => rfl
                | cons r rs =>
                  have := hpos r (by simp [hrest])
                  simp only [hrest, List.sum_cons, List.length_cons] at hsum; omega
              simp [hrest_nil]
            · rw [ite_eq_right heq, Finset.mem_image]
              refine ⟨rest, (ih (n' - m) (by omega) rest).mpr
                ⟨fun x hx ↦ hpos x (List.mem_append_left [m] hx), ?_⟩, rfl⟩
              rw [List.sum_append, List.sum_singleton, List.length_append,
                List.length_singleton] at hsum
              cases hr : rest with
              | nil => simp
              | cons r rs =>
                have hr1 : 1 ≤ r := hpos r (by rw [hr]; simp)
                rw [hr] at hsum
                simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel] at hsum ⊢
                omega

private lemma sum_validPathComps_step (k : Type) [Field k] (n' : ℕ) :
    let β (m : ℕ) : Polynomial ℕ := essentialPoincarePoly k (SimpleGraph.pathGraph m)
    let P (L : List ℕ) : Polynomial ℕ := (L.map β).prod
    (∑ L ∈ validPathComps (n' + 1),
        Polynomial.C (Nat.choose (n' + 2 - L.sum) L.length) * P L) =
    (∑ L ∈ validPathComps n', Polynomial.C (Nat.choose (n' + 1 - L.sum) L.length) * P L) +
    ∑ m ∈ Finset.Icc 1 (n' + 1),
      β m * (if m = n' + 1 then 1
        else ∑ rest ∈ validPathComps (n' - m),
          Polynomial.C (Nat.choose (n' - m + 1 - rest.sum) rest.length) * P rest) := by
  intro β P
  let T := validPathComps (n' + 1)
  have hsplit_term : ∀ L ∈ T,
      Nat.choose (n' + 2 - L.sum) L.length =
        Nat.choose (n' + 1 - L.sum) L.length +
        (match L.reverse with
          | [] => 0
          | m :: rrev => Nat.choose (n' + 1 - (rrev.reverse.sum + m)) rrev.length) := by
    intro L hL
    have ⟨hpos, hsum⟩ := (mem_validPathComps_iff (n' + 1) L).mp hL
    cases Leq : L.reverse with
    | nil =>
      have : L = [] := List.reverse_eq_nil_iff.mp Leq
      subst this; simp
    | cons m rrev =>
      have hL' : L = rrev.reverse ++ [m] := by
        have := congrArg List.reverse Leq; simpa using this
      have hlen : L.length = rrev.length + 1 := by
        rw [hL', List.length_append, List.length_singleton, List.length_reverse]
      have hsumL : L.sum = rrev.reverse.sum + m := by
        rw [hL', List.sum_append, List.sum_singleton]
      have hle : L.sum ≤ n' + 1 := by omega
      rw [hlen, hsumL]
      rw [show n' + 2 - (rrev.reverse.sum + m) = (n' + 1 - (rrev.reverse.sum + m)) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
  have h1 : (∑ L ∈ T, Polynomial.C (Nat.choose (n' + 1 - L.sum) L.length) * P L) =
      ∑ L ∈ validPathComps n', Polynomial.C (Nat.choose (n' + 1 - L.sum) L.length) * P L := by
    symm
    refine Finset.sum_subset (fun L hL ↦ by
      rw [mem_validPathComps_iff] at hL ⊢; exact ⟨hL.1, by omega⟩) fun L hLT hLn ↦ ?_
    have ⟨hpos, hsum⟩ := (mem_validPathComps_iff (n' + 1) L).mp hLT
    have hgt : ¬(L.sum + (L.length - 1) ≤ n') := fun h ↦
      hLn ((mem_validPathComps_iff n' L).mpr ⟨hpos, h⟩)
    have hlt : n' + 1 - L.sum < L.length := by
      cases L with
      | nil => simp at hgt
      | cons m rs => simp at hgt ⊢; omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  have h2 : (∑ L ∈ T, Polynomial.C (match L.reverse with
          | [] => 0
          | m :: rrev => Nat.choose (n' + 1 - (rrev.reverse.sum + m)) rrev.length) * P L) =
      ∑ m ∈ Finset.Icc 1 (n' + 1),
        β m * (if m = n' + 1 then 1
          else ∑ rest ∈ validPathComps (n' - m),
            Polynomial.C (Nat.choose (n' - m + 1 - rest.sum) rest.length) * P rest) := by
    let S2 := (Finset.Icc 1 (n' + 1)).biUnion fun m ↦
      if m = n' + 1 then {[m]}
      else (validPathComps (n' - m)).image fun rest ↦ rest ++ [m]
    have hS2_sub : S2 ⊆ T := fun L hL ↦ by
      dsimp only [T]; rw [validPathComps]; exact Finset.mem_union_right _ hL
    have hred : ∑ L ∈ T, Polynomial.C (match L.reverse with
          | [] => 0
          | m :: rrev => Nat.choose (n' + 1 - (rrev.reverse.sum + m)) rrev.length) * P L =
        ∑ L ∈ S2, Polynomial.C (match L.reverse with
          | [] => 0
          | m :: rrev => Nat.choose (n' + 1 - (rrev.reverse.sum + m)) rrev.length) * P L := by
      symm
      refine Finset.sum_subset hS2_sub fun L hLT hLS2 ↦ ?_
      have ⟨hpos, hsum⟩ := (mem_validPathComps_iff (n' + 1) L).mp hLT
      cases Leq : L.reverse with
      | nil => simp
      | cons m rrev =>
        have hL' : L = rrev.reverse ++ [m] := by
          have := congrArg List.reverse Leq; simpa using this
        set rest := rrev.reverse
        have hm1 : 1 ≤ m := hpos m (by rw [hL']; simp)
        have hsumL : L.sum = rest.sum + m := by rw [hL', List.sum_append, List.sum_singleton]
        have hlenL : L.length = rest.length + 1 := by
          rw [hL', List.length_append, List.length_singleton]
        have hmn : m ≤ n' + 1 := by omega
        have hlt : n' + 1 - (rest.sum + m) < rrev.length := by
          by_contra hge
          apply hLS2
          simp only [S2, Finset.mem_biUnion, Finset.mem_Icc]
          refine ⟨m, ⟨hm1, hmn⟩, ?_⟩
          by_cases heq : m = n' + 1
          · rw [ite_eq_left heq, Finset.mem_singleton]
            have hrnil : rest = [] := by
              cases h : rest with
              | nil => rfl
              | cons r rs =>
                have := hpos r (by rw [hL', h]; simp)
                simp only [h, List.sum_cons] at hsumL hge hsum; omega
            simp [hL', hrnil, heq]
          · rw [ite_eq_right heq, Finset.mem_image]
            refine ⟨rest, (mem_validPathComps_iff (n' - m) rest).mpr
              ⟨fun x hx ↦ hpos x (by rw [hL']; exact List.mem_append_left [m] hx), ?_⟩, hL'.symm⟩
            have hrlen : rest.length = rrev.length := List.length_reverse
            have hrle : rest.sum + (rest.length - 1) ≤ n' - m := by
              cases h : rest with
              | nil => simp
              | cons r rs =>
                have := hpos r (by rw [hL', h]; simp)
                simp only [h, List.sum_cons, List.length_cons] at hsumL hlenL hge hsum hrlen ⊢
                omega
            omega
        have hrev_sum : rrev.reverse.sum = rest.sum := rfl
        dsimp only
        rw [hrev_sum, Nat.choose_eq_zero_of_lt hlt]; simp
    rw [hred]
    have hdisj : (Finset.Icc 1 (n' + 1) : Set ℕ).PairwiseDisjoint fun m ↦
        if m = n' + 1 then {[m]}
        else (validPathComps (n' - m)).image fun rest ↦ rest ++ [m] := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun L h1 h2 ↦ ?_
      have hlast : ∀ m, L ∈ (if m = n' + 1 then {[m]}
          else (validPathComps (n' - m)).image fun rest ↦ rest ++ [m]) →
          L.reverse.head? = some m := fun m hm ↦ by
        by_cases he : m = n' + 1
        · rw [ite_eq_left he, Finset.mem_singleton] at hm; simp [hm]
        · rw [ite_eq_right he, Finset.mem_image] at hm
          obtain ⟨rest, _, rfl⟩ := hm; simp
      have := (hlast m₁ h1).symm.trans (hlast m₂ h2)
      exact hne (Option.some.inj this)
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    by_cases heq : m = n' + 1
    · simp [heq, P]
    · rw [ite_eq_right heq, ite_eq_right heq,
        Finset.sum_image (fun a _ b _ h ↦ List.append_inj_left' h rfl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      have hrev : (rest ++ [m]).reverse = m :: rest.reverse := by simp
      have hP : P (rest ++ [m]) = P rest * β m := by
        simp [P, List.map_append, List.prod_append]
      rw [hrev, hP]
      simp only [List.reverse_reverse, List.length_reverse]
      have hmn : m ≤ n' + 1 := (Finset.mem_Icc.mp hm).2
      rw [show n' + 1 - (rest.sum + m) = n' - m + 1 - rest.sum by omega]
      ring
  have hsum_add : ∑ L ∈ T, Polynomial.C (Nat.choose (n' + 2 - L.sum) L.length) * P L =
      (∑ L ∈ T, Polynomial.C (Nat.choose (n' + 1 - L.sum) L.length) * P L) +
      (∑ L ∈ T, Polynomial.C (match L.reverse with
          | [] => 0
          | m :: rrev => Nat.choose (n' + 1 - (rrev.reverse.sum + m)) rrev.length) * P L) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [hsplit_term L hL, map_add, add_mul]
  rw [hsum_add, h1, h2]

/-- Sum-of-compositions formula for the Poincaré polynomial of `P_n` (`arXiv:2611.17014v2`,
Proposition 5.1), using Arocha's binomial count `Nat.choose (n + 1 - L.sum) L.length` for each
ordered sequence `L` of component path lengths. -/
theorem pathPoincarePoly_eq_sum_runs (k : Type) [Field k] (n : ℕ) :
    poincarePoly k (SimpleGraph.pathGraph n) =
      ∑ L ∈ validPathComps n,
        Polynomial.C (Nat.choose (n + 1 - L.sum) L.length) *
          (L.map fun m ↦ essentialPoincarePoly k (SimpleGraph.pathGraph m)).prod := by
  let β (m : ℕ) : Polynomial ℕ := essentialPoincarePoly k (SimpleGraph.pathGraph m)
  let P (L : List ℕ) : Polynomial ℕ := (L.map β).prod
  change poincarePoly k (SimpleGraph.pathGraph n) =
    ∑ L ∈ validPathComps n, Polynomial.C (Nat.choose (n + 1 - L.sum) L.length) * P L
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [validPathComps, Finset.sum_singleton]
      have h0 : poincarePoly k (SimpleGraph.pathGraph 0) = 1 := by
        rw [poincarePoly_pathGraph_eq_rec k 0, pathPolyRec]
      simp [h0, P]
    | 1 =>
      rw [poincarePoly_pathGraph_eq_rec k 1, pathPolyRec]
      have hvc : validPathComps 1 = {[], [1]} := by
        ext L; rw [mem_validPathComps_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hpos, hsum⟩
          cases L with
          | nil => left; rfl
          | cons m rs =>
            have hm := hpos m (by simp)
            cases rs with
            | nil => right; simp at hsum; exact congrArg (· :: []) (by omega)
            | cons r rs' => have := hpos r (by simp); simp at hsum; omega
        · rintro (rfl | rfl) <;> simp
      rw [hvc, Finset.sum_pair (by decide)]
      have hβ1 : β 1 = Polynomial.X := by
        dsimp only [β]; rw [essentialPoincarePoly_pathGraph_eq_rec k 1, pathEssPolyRec]
      simp [P, hβ1]
    | n' + 2 =>
      rw [sum_validPathComps_step k (n' + 1), ← ih (n' + 1) (by omega)]
      have hconv := pathPoincarePoly_convolution k (n' + 2) (by omega)
      rw [hconv]
      have hsum_split : ∑ j ∈ Finset.Icc 1 (n' + 2),
            essentialPoincarePoly k (SimpleGraph.pathGraph (n' + 2 - j)) *
              poincarePoly k (SimpleGraph.pathGraph (j - 1)) =
          poincarePoly k (SimpleGraph.pathGraph (n' + 1)) +
          ∑ m ∈ Finset.Icc 1 (n' + 1),
            β m * poincarePoly k (SimpleGraph.pathGraph (n' + 1 - m)) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
        rw [show n' + 2 - (n' + 2) = 0 by omega, show n' + 2 - 1 = n' + 1 by omega]
        have hβ0 : essentialPoincarePoly k (SimpleGraph.pathGraph 0) = 1 := by
          rw [essentialPoincarePoly_pathGraph_eq_rec k 0, pathEssPolyRec]
        rw [hβ0, one_mul, add_comm]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ n' + 2 - j)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ he ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun m hm ↦ ⟨n' + 2 - m, by rw [Finset.mem_Icc] at hm ⊢; omega,
            by rw [Finset.mem_Icc] at hm; omega⟩)
          (fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            exact congrArg (β (n' + 2 - j) * ·)
              (congrArg (fun t ↦ poincarePoly k (SimpleGraph.pathGraph t)) (by omega)))
      have hsum2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ n' + 2)
        (fun m ↦ β m * (if m = n' + 2 then 1
          else ∑ rest ∈ validPathComps (n' + 1 - m),
            Polynomial.C (Nat.choose (n' + 1 - m + 1 - rest.sum) rest.length) * P rest))
      rw [hsum2]
      simp only [ite_true, mul_one]
      rw [hsum_split, add_assoc]
      have hmid :
          ∑ m ∈ Finset.Icc 1 (n' + 1),
            β m * poincarePoly k (SimpleGraph.pathGraph (n' + 1 - m)) =
          ∑ m ∈ Finset.Icc 1 (n' + 1),
            β m * (if m = n' + 2 then 1
              else ∑ rest ∈ validPathComps (n' + 1 - m),
                Polynomial.C (Nat.choose (n' + 1 - m + 1 - rest.sum) rest.length) * P rest) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmlt : m ≠ n' + 2 := by rw [Finset.mem_Icc] at hm; omega
        rw [ite_eq_right hmlt]
        refine congrArg (β m * ·) ?_
        exact ih (n' + 1 - m) (by rw [Finset.mem_Icc] at hm; omega)
      rw [hmid]
      change β (n' + 2) + (poincarePoly k (SimpleGraph.pathGraph (n' + 1)) + _) =
        poincarePoly k (SimpleGraph.pathGraph (n' + 1)) + (_ + β (n' + 2))
      abel

end DaniMainkar
