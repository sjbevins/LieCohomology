/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Symplectic
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Per-component symplectic criterion via Hall's Marriage Theorem

Proves the graph-theoretic equivalence between admitting a system of distinct representatives
(SDR) from edges to incident vertices and the per-component inequality `|E(C)| ≤ |V(C)|` on
every connected component `C` of a finite simple graph `G` (Pouseele–Tirao 2009), yielding the
component form of the symplectic criterion:

* `DaniMainkar.hasSystemOfDistinctReps_iff_card_edges_le_verts`
* `DaniMainkar.hasSymplecticForm_iff_components`
-/

@[expose] public section

universe u

namespace DaniMainkar

namespace SymplecticHall

variable {V : Type u} [LinearOrder V]

/-- The two endpoints of an ordered edge as a `Finset`. -/
private def edgeEnds {G : SimpleGraph V} (e : OrderedEdge G) : Finset V :=
  {e.val.1, e.val.2}

/-- Helper: if `S` is a nonempty subset of vertices of a connected component `c` of `G` and `E`
consists of edges inside `S`, then `E.card + Vc.card ≤ S.card + Ec.card`. -/
private lemma absorb_component_edges {V : Type u} [LinearOrder V]
    {G : SimpleGraph V} (c : G.ConnectedComponent)
    (Vc : Finset V) (Ec : Finset (OrderedEdge G))
    (hVc : ∀ v, v ∈ Vc ↔ v ∈ c.supp)
    (hEc : ∀ e, e ∈ Ec ↔ e.val.1 ∈ c.supp ∧ e.val.2 ∈ c.supp)
    (S : Finset V) (E : Finset (OrderedEdge G))
    (hSV : S ⊆ Vc) (hEE : E ⊆ Ec) (hSne : S.Nonempty)
    (hES : ∀ e ∈ E, e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    E.card + Vc.card ≤ S.card + Ec.card := by
  classical
  have hsub : ∀ k, (Vc \ S).card = k → E.card + Vc.card ≤ S.card + Ec.card := by
    intro k
    induction k generalizing S E with
    | zero =>
      intro hk
      have hSeq : S = Vc := Finset.Subset.antisymm hSV
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk))
      have hEle : E.card ≤ Ec.card := Finset.card_le_card hEE
      rw [hSeq]; omega
    | succ k ih =>
      intro hk
      have hdiff_ne : (Vc \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s₀, hs₀⟩ := hSne
      obtain ⟨t₀, ht₀⟩ := hdiff_ne
      have hr : G.Reachable s₀ t₀ :=
        SimpleGraph.ConnectedComponent.exact
          (((hVc s₀).mp (hSV hs₀)).trans
            ((hVc t₀).mp (Finset.mem_sdiff.mp ht₀).1).symm)
      obtain ⟨w⟩ := hr
      have hex_step : ∃ u ∈ S, ∃ v ∈ Vc \ S, G.Adj u v := by
        clear ih hk hEE hES
        induction w with
        | nil => exact (Finset.mem_sdiff.mp ht₀).2 hs₀ |>.elim
        | @cons a b c' hab rest ihw =>
          by_cases hb : b ∈ S
          · exact ihw hb ht₀
          · have hbV : b ∈ Vc := (hVc b).mpr (by
              have haV : a ∈ c.supp := (hVc a).mp (hSV hs₀)
              change G.connectedComponentMk b = c
              rw [← haV]
              exact SimpleGraph.ConnectedComponent.sound hab.symm.reachable)
            exact ⟨a, hs₀, b, Finset.mem_sdiff.mpr ⟨hbV, hb⟩, hab⟩
      obtain ⟨u, huS, v, hvdiff, huv⟩ := hex_step
      let e : OrderedEdge G :=
        if hlt : u < v then ⟨(u, v), hlt, huv⟩
        else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj huv).symm, huv.symm⟩
      have he_in_Ec : e ∈ Ec := (hEc e).mpr <| by
        by_cases hlt : u < v <;> simp only [e, hlt, ↓reduceDIte]
        · exact ⟨(hVc u).mp (hSV huS), (hVc v).mp (Finset.mem_sdiff.mp hvdiff).1⟩
        · exact ⟨(hVc v).mp (Finset.mem_sdiff.mp hvdiff).1, (hVc u).mp (hSV huS)⟩
      have he_not_E : e ∉ E := fun hmem ↦ by
        have ⟨h1, h2⟩ := hES e hmem
        by_cases hlt : u < v <;> simp only [e, hlt, ↓reduceDIte] at h1 h2
        · exact (Finset.mem_sdiff.mp hvdiff).2 h2
        · exact (Finset.mem_sdiff.mp hvdiff).2 h1
      have hS'sub : insert v S ⊆ Vc :=
        Finset.insert_subset (Finset.mem_sdiff.mp hvdiff).1 hSV
      have hE'sub : insert e E ⊆ Ec := Finset.insert_subset he_in_Ec hEE
      have hE'S' : ∀ e' ∈ insert e E, e'.val.1 ∈ insert v S ∧ e'.val.2 ∈ insert v S := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | hmem
        · by_cases hlt : u < v <;> simp only [e, hlt, ↓reduceDIte]
          · exact ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self v S⟩
          · exact ⟨Finset.mem_insert_self v S, Finset.mem_insert_of_mem huS⟩
        · exact ⟨Finset.mem_insert_of_mem (hES e' hmem).1,
            Finset.mem_insert_of_mem (hES e' hmem).2⟩
      have hcard_diff : (Vc \ insert v S).card = k := by
        rw [show Vc \ insert v S = (Vc \ S).erase v from by
          ext x; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto,
          Finset.card_erase_of_mem hvdiff, hk]
        omega
      have hih := ih (insert v S) (insert e E) hS'sub hE'sub
        ⟨v, Finset.mem_insert_self v S⟩ hE'S' hcard_diff
      rw [Finset.card_insert_of_notMem he_not_E,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hvdiff).2] at hih
      omega
  exact hsub (Vc \ S).card rfl

/-- Helper: every subset `A` of edges has at least `#A` incident vertices when every connected
component of `G` satisfies `|E(C)| ≤ |V(C)|`. -/
private lemma card_edges_le_card_incident [Finite V] {G : SimpleGraph V}
    (hcomp : ∀ c : G.ConnectedComponent,
      Nat.card (OrderedEdge (G.induce c.supp)) ≤ Nat.card c.supp)
    (A : Finset (OrderedEdge G)) :
    A.card ≤ (A.biUnion edgeEnds).card := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ e ∈ A, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)
      symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
      loopless := ⟨fun u ⟨e, _, h⟩ ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (ne_of_lt e.property.1) (h1.trans h2.symm)
        · exact (ne_of_lt e.property.1) (h1.trans h2.symm)⟩ }
  have hH_le_G : ∀ u v, H.Adj u v → G.Adj u v := fun u v ⟨e, _, h⟩ ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.property.2
    · exact e.property.2.symm
  let U : Finset V := A.biUnion edgeEnds
  let eComp (e : OrderedEdge G) : H.ConnectedComponent := H.connectedComponentMk e.val.1
  have hU_mem_comp : ∀ v ∈ U, H.connectedComponentMk v ∈ A.image eComp := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    simp only [edgeEnds, Finset.mem_insert, Finset.mem_singleton] at hve
    refine Finset.mem_image.mpr ⟨e, he, ?_⟩
    rcases hve with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
  have hcomp_bound : ∀ d : H.ConnectedComponent,
      (A.filter fun e ↦ eComp e = d).card ≤
        (U.filter fun v ↦ H.connectedComponentMk v = d).card := by
    intro d
    let Ad := A.filter fun e ↦ eComp e = d
    let Ud := U.filter fun v ↦ H.connectedComponentMk v = d
    by_cases hne : Ad.Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      let c : G.ConnectedComponent := G.connectedComponentMk e₀.val.1
      have hAd_in_c : ∀ e ∈ Ad, e.val.1 ∈ c.supp ∧ e.val.2 ∈ c.supp := by
        intro e he
        have hrG : G.Reachable e₀.val.1 e.val.1 :=
          (SimpleGraph.ConnectedComponent.exact
            ((Finset.mem_filter.mp he₀).2.trans (Finset.mem_filter.mp he).2.symm)).mono
            (fun _ _ h ↦ hH_le_G _ _ h)
        exact ⟨SimpleGraph.ConnectedComponent.sound hrG.symm,
          SimpleGraph.ConnectedComponent.sound (e.property.2.symm.reachable.trans hrG.symm)⟩
      have hUd_in_c : ∀ v ∈ Ud, v ∈ c.supp := by
        intro v hv
        have hrG : G.Reachable e₀.val.1 v :=
          (SimpleGraph.ConnectedComponent.exact
            ((Finset.mem_filter.mp he₀).2.trans (Finset.mem_filter.mp hv).2.symm)).mono
            (fun _ _ h ↦ hH_le_G _ _ h)
        exact SimpleGraph.ConnectedComponent.sound hrG.symm
      let Ec : Finset (OrderedEdge G) :=
        Finset.univ.filter fun e ↦ e.val.1 ∈ c.supp ∧ e.val.2 ∈ c.supp
      let Vc : Finset V := Finset.univ.filter fun v ↦ v ∈ c.supp
      have hc_le : Ec.card ≤ Vc.card := by
        have hVeq : Vc.card = Nat.card c.supp := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨v, hv⟩ ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩
              invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        have hEeq : Ec.card = Nat.card (OrderedEdge (G.induce c.supp)) := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨e, he⟩ ↦
                ⟨(⟨e.val.1, (Finset.mem_filter.mp he).2.1⟩,
                  ⟨e.val.2, (Finset.mem_filter.mp he).2.2⟩), e.property.1, e.property.2⟩
              invFun := fun e' ↦
                ⟨⟨(e'.val.1.val, e'.val.2.val), e'.property.1, e'.property.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.val.1.property, e'.val.2.property⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hEeq, hVeq]; exact hcomp c
      have hUd_ne : Ud.Nonempty := ⟨e₀.val.1, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, by simp [edgeEnds]⟩,
         (Finset.mem_filter.mp he₀).2⟩⟩
      have hUd_sub : Ud ⊆ Vc := fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUd_in_c v hv⟩
      have hAd_sub : Ad ⊆ Ec := fun e he ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAd_in_c e he⟩
      have hAd_in_Ud : ∀ e ∈ Ad, e.val.1 ∈ Ud ∧ e.val.2 ∈ Ud := by
        intro e he
        obtain ⟨heA, hed⟩ := Finset.mem_filter.mp he
        exact ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨e, heA, by simp [edgeEnds]⟩, hed⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨e, heA, by simp [edgeEnds]⟩, by
              rw [← hed]
              exact SimpleGraph.ConnectedComponent.sound
                (SimpleGraph.Adj.reachable ⟨e, heA, Or.inr ⟨rfl, rfl⟩⟩)⟩⟩
      have hfinal := absorb_component_edges c Vc Ec
        (fun v ↦ by simp [Vc]) (fun e ↦ by simp [Ec]) Ud Ad hUd_sub hAd_sub hUd_ne hAd_in_Ud
      exact show Ad.card ≤ Ud.card by omega
    · rw [show (A.filter fun e ↦ eComp e = d) = ∅ from Finset.not_nonempty_iff_eq_empty.mp hne,
        Finset.card_empty]
      exact Nat.zero_le _
  let D : Finset H.ConnectedComponent := A.image eComp
  have hsumA : A.card = ∑ d ∈ D, (A.filter fun e ↦ eComp e = d).card := by
    have hEq : A = D.biUnion fun d ↦ A.filter fun e ↦ eComp e = d := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, D, Finset.mem_image]
      exact ⟨fun he ↦ ⟨eComp e, ⟨e, he, rfl⟩, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
    conv_lhs => rw [hEq]
    rw [Finset.card_biUnion]
    intro d₁ _ d₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsumU : U.card = ∑ d ∈ D, (U.filter fun v ↦ H.connectedComponentMk v = d).card := by
    have hEq : U = D.biUnion fun d ↦ U.filter fun v ↦ H.connectedComponentMk v = d := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hv ↦ ⟨H.connectedComponentMk v, hU_mem_comp v hv, hv, rfl⟩,
        fun ⟨_, _, hv, _⟩ ↦ hv⟩
    conv_lhs => rw [hEq]
    rw [Finset.card_biUnion]
    intro d₁ _ d₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hsumA, hsumU]
  exact Finset.sum_le_sum fun d _ ↦ hcomp_bound d

end SymplecticHall

/-- Equivalence between admitting an edge-to-vertex system of distinct representatives (SDR) and
the per-component inequality `|E(C)| ≤ |V(C)|` on every connected component `C` of `G`
(Pouseele–Tirao 2009), proved via Hall's Marriage Theorem. -/
theorem hasSystemOfDistinctReps_iff_card_edges_le_verts {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) :
    HasSystemOfDistinctReps G ↔
      ∀ c : G.ConnectedComponent,
        Nat.card (OrderedEdge (G.induce c.supp)) ≤ Nat.card c.supp := by
  constructor
  · rintro ⟨f, hfinj, hfmem⟩ c
    let g : OrderedEdge (G.induce c.supp) → c.supp := fun e ↦
      let eG : OrderedEdge G := ⟨(e.val.1.val, e.val.2.val), e.property.1, e.property.2⟩
      ⟨f eG, by
        rcases hfmem eG with h1 | h2
        · rw [h1]; exact e.val.1.property
        · rw [h2]; exact e.val.2.property⟩
    have hginj : Function.Injective g := fun e₁ e₂ h ↦ by
      have hf := hfinj (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext
        (Subtype.ext (congrArg (fun x : OrderedEdge G ↦ x.val.1) hf))
        (Subtype.ext (congrArg (fun x : OrderedEdge G ↦ x.val.2) hf)))
    exact Nat.card_le_card_of_injective g hginj
  · intro hcomp
    classical
    let : Fintype V := Fintype.ofFinite V
    have hhall : ∀ A : Finset (OrderedEdge G),
        A.card ≤ (A.biUnion SymplecticHall.edgeEnds).card :=
      SymplecticHall.card_edges_le_card_incident hcomp
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' SymplecticHall.edgeEnds).mp hhall
    refine ⟨f, hfinj, fun e ↦ ?_⟩
    simpa [SymplecticHall.edgeEnds] using hfmem e

/-- Per-component form of the Pouseele–Tirao symplectic criterion over any field `k`:
`L(G)` admits a symplectic form iff `|V| + |E|` is even and `|E(C)| ≤ |V(C)|` on every connected
component `C` of `G`. -/
theorem hasSymplecticForm_iff_components (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasSymplecticForm k G ↔
      Even (Fintype.card V + Fintype.card (OrderedEdge G)) ∧
      ∀ c : G.ConnectedComponent,
        Nat.card (OrderedEdge (G.induce c.supp)) ≤ Nat.card c.supp := by
  rw [hasSymplecticForm_iff k G, hasSystemOfDistinctReps_iff_card_edges_le_verts G]

end DaniMainkar
