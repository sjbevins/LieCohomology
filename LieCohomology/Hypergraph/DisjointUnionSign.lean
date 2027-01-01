/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.LowDegree
public import Mathlib.Order.Sum.Order

/-!
# Disjoint union of simple hypergraphs and sign lemmas

Helper definitions and Koszul-sign identities supporting
`LieCohomology.Hypergraph.DisjointUnion`:

* `Hypergraph.SimpleHypergraph.disjointUnion`: disjoint union `G₁ + G₂` on `V₁ ⊕ₗ V₂`.
* `Hypergraph.disjointUnionEdgeEquiv`: edge bijection `(G₁ + G₂).Edge ≃ G₁.Edge ⊕ G₂.Edge`.
* `Hypergraph.mergeMonomial`, `Hypergraph.evenEdgeCard`, `Hypergraph.sign_match_inl`,
  `Hypergraph.sign_match_inr`.
-/

@[expose] public section

universe u

namespace Hypergraph

/-! ### 1. Disjoint union of simple hypergraphs -/


section DisjointUnionDef

variable {V₁ V₂ : Type u}

/-- Embedding `V₁ ↪ V₁ ⊕ₗ V₂` via `Sum.inl`. -/
def inlEmb : V₁ ↪ V₁ ⊕ₗ V₂ :=
  ⟨fun v ↦ toLex (Sum.inl v), fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)⟩

/-- Embedding `V₂ ↪ V₁ ⊕ₗ V₂` via `Sum.inr`. -/
def inrEmb : V₂ ↪ V₁ ⊕ₗ V₂ :=
  ⟨fun v ↦ toLex (Sum.inr v), fun _ _ h ↦ Sum.inr.inj (congrArg ofLex h)⟩

@[simp] lemma inlEmb_apply (v : V₁) : inlEmb (V₂ := V₂) v = toLex (Sum.inl v) := rfl
@[simp] lemma inrEmb_apply (v : V₂) : inrEmb (V₁ := V₁) v = toLex (Sum.inr v) := rfl

/-- Embed a finset of `V₁` into `V₁ ⊕ₗ V₂` via `Sum.inl`. -/
def inlFinset (s : Finset V₁) : Finset (V₁ ⊕ₗ V₂) := s.map inlEmb

/-- Embed a finset of `V₂` into `V₁ ⊕ₗ V₂` via `Sum.inr`. -/
def inrFinset (s : Finset V₂) : Finset (V₁ ⊕ₗ V₂) := s.map inrEmb

@[simp] lemma mem_inlFinset_inl {s : Finset V₁} {v : V₁} :
    toLex (Sum.inl v : V₁ ⊕ V₂) ∈ inlFinset s ↔ v ∈ s := by
  simp [inlFinset]

@[simp] lemma not_mem_inlFinset_inr {s : Finset V₁} {v : V₂} :
    toLex (Sum.inr v : V₁ ⊕ V₂) ∉ inlFinset s := by
  simp [inlFinset]

@[simp] lemma mem_inrFinset_inr {s : Finset V₂} {v : V₂} :
    toLex (Sum.inr v : V₁ ⊕ V₂) ∈ inrFinset s ↔ v ∈ s := by
  simp [inrFinset]

@[simp] lemma not_mem_inrFinset_inl {s : Finset V₂} {v : V₁} :
    toLex (Sum.inl v : V₁ ⊕ V₂) ∉ inrFinset s := by
  simp [inrFinset]

lemma card_inlFinset (s : Finset V₁) : (inlFinset (V₂ := V₂) s).card = s.card :=
  Finset.card_map _

lemma card_inrFinset (s : Finset V₂) : (inrFinset (V₁ := V₁) s).card = s.card :=
  Finset.card_map _

lemma disjoint_inlFinset_inrFinset (s₁ : Finset V₁) (s₂ : Finset V₂) :
    Disjoint (inlFinset s₁) (inrFinset s₂) :=
  Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
    exact not_mem_inrFinset_inl h2

lemma inlFinset_injective : Function.Injective (inlFinset (V₁ := V₁) (V₂ := V₂)) := fun s t h ↦ by
  ext v; simpa using Finset.ext_iff.mp h (toLex (Sum.inl v))

lemma inrFinset_injective : Function.Injective (inrFinset (V₁ := V₁) (V₂ := V₂)) := fun s t h ↦ by
  ext v; simpa using Finset.ext_iff.mp h (toLex (Sum.inr v))

lemma inlFinset_ne_inrFinset {s₁ : Finset V₁} {s₂ : Finset V₂} (h₁ : s₁.Nonempty) :
    inlFinset s₁ ≠ inrFinset s₂ := fun hEq ↦ by
  obtain ⟨v, hv⟩ := h₁
  exact not_mem_inrFinset_inl (hEq ▸ (mem_inlFinset_inl.mpr hv))

/-- Disjoint union `G₁ + G₂` of two simple hypergraphs on the lexicographically ordered sum
`V₁ ⊕ₗ V₂`. -/
noncomputable def SimpleHypergraph.disjointUnion
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂) : SimpleHypergraph (V₁ ⊕ₗ V₂) where
  edges := by
    classical
    exact (G₁.edges.image inlFinset) ∪ (G₂.edges.image inrFinset)
  nonempty_of_mem := by
    classical
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v, hv⟩ := G₁.nonempty_of_mem e₁ he₁
      exact ⟨toLex (Sum.inl v), mem_inlFinset_inl.mpr hv⟩
    · obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨v, hv⟩ := G₂.nonempty_of_mem e₂ he₂
      exact ⟨toLex (Sum.inr v), mem_inrFinset_inr.mpr hv⟩

/-- Disjoint union preserves absence of `1`-edges. -/
lemma SimpleHypergraph.disjointUnion_no_singleton {G₁ : SimpleHypergraph V₁}
    {G₂ : SimpleHypergraph V₂} (h₁ : ∀ e ∈ G₁.edges, 2 ≤ e.card)
    (h₂ : ∀ e ∈ G₂.edges, 2 ≤ e.card) :
    ∀ e ∈ (G₁.disjointUnion G₂).edges, 2 ≤ e.card := by
  classical
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h; rw [card_inlFinset]; exact h₁ e₁ he₁
  · obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h; rw [card_inrFinset]; exact h₂ e₂ he₂

/-- Edge equivalence `(G₁.disjointUnion G₂).Edge ≃ G₁.Edge ⊕ G₂.Edge`. -/
noncomputable def disjointUnionEdgeEquiv (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂) :
    (G₁.disjointUnion G₂).Edge ≃ G₁.Edge ⊕ G₂.Edge :=
  let invF : G₁.Edge ⊕ G₂.Edge → (G₁.disjointUnion G₂).Edge := fun
    | Sum.inl e₁ => ⟨inlFinset e₁.val, by
        classical exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e₁.val, e₁.property, rfl⟩)⟩
    | Sum.inr e₂ => ⟨inrFinset e₂.val, by
        classical exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂.val, e₂.property, rfl⟩)⟩
  have hinj : Function.Injective invF := by
    rintro (e₁ | e₂) (f₁ | f₂) h
    · exact congrArg Sum.inl (Subtype.ext (inlFinset_injective (congrArg Subtype.val h)))
    · exact absurd (congrArg Subtype.val h)
        (inlFinset_ne_inrFinset (G₁.nonempty_of_mem e₁.val e₁.property))
    · exact absurd (congrArg Subtype.val h).symm
        (inlFinset_ne_inrFinset (G₁.nonempty_of_mem f₁.val f₁.property))
    · exact congrArg Sum.inr (Subtype.ext (inrFinset_injective (congrArg Subtype.val h)))
  have hsurj : Function.Surjective invF := by
    classical
    rintro ⟨e, he⟩
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1; exact ⟨Sum.inl ⟨e₁, he₁⟩, rfl⟩
    · obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2; exact ⟨Sum.inr ⟨e₂, he₂⟩, rfl⟩
  (Equiv.ofBijective invF ⟨hinj, hsurj⟩).symm

/-- disjointUnionEdgeEquiv.symm (Sum.inl e₁) has underlying finset inlFinset e₁.val. -/
@[simp] lemma disjointUnionEdgeEquiv_symm_inl
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂) (e₁ : G₁.Edge) :
    ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁)).val = inlFinset e₁.val := rfl

/-- disjointUnionEdgeEquiv.symm (Sum.inr e₂) has underlying finset inrFinset e₂.val. -/
@[simp] lemma disjointUnionEdgeEquiv_symm_inr
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂) (e₂ : G₂.Edge) :
    ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂)).val = inrFinset e₂.val := rfl

end DisjointUnionDef

/-! ### 2. Ordering, monomials, and parity helpers -/

section Helpers

variable {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]

private lemma sort_map_eq {α β : Type u} [LinearOrder α] [LinearOrder β]
    (s : Finset α) (f : α → β) (hf : StrictMono f) :
    (s.map ⟨f, hf.injective⟩).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hp : ((s.map ⟨f, hf.injective⟩).sort (· ≤ ·)).Perm ((s.sort (· ≤ ·)).map f) :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).map hf.injective)).mpr fun x ↦ by
      simp [Finset.mem_sort]
  refine hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) ?_
  rw [List.pairwise_map]
  exact (Finset.pairwise_sort _ _).imp fun hab ↦ hf.monotone hab

private lemma edgeLt_inl_inr {s₁ : Finset V₁} {s₂ : Finset V₂}
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) :
    edgeLt (inlFinset s₁) (inrFinset s₂) := by
  unfold edgeLt
  have hn1 : (inlFinset (V₂ := V₂) s₁).sort (· ≤ ·) ≠ [] := fun h ↦ by
    obtain ⟨v, hv⟩ := h₁
    have hm : toLex (Sum.inl v : V₁ ⊕ V₂) ∈ (inlFinset s₁).sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (mem_inlFinset_inl.mpr hv)
    rw [h] at hm; exact List.not_mem_nil hm
  have hn2 : (inrFinset (V₁ := V₁) s₂).sort (· ≤ ·) ≠ [] := fun h ↦ by
    obtain ⟨v, hv⟩ := h₂
    have hm : toLex (Sum.inr v : V₁ ⊕ V₂) ∈ (inrFinset s₂).sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (mem_inrFinset_inr.mpr hv)
    rw [h] at hm; exact List.not_mem_nil hm
  obtain ⟨a, l₁, h1⟩ := List.exists_cons_of_ne_nil hn1
  obtain ⟨b, l₂, h2⟩ := List.exists_cons_of_ne_nil hn2
  rw [h1, h2]
  obtain ⟨va, _, rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort _).mp (h1 ▸ List.mem_cons_self))
  obtain ⟨vb, _, rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort _).mp (h2 ▸ List.mem_cons_self))
  exact List.Lex.rel (by change Sum.Lex (· < ·) (· < ·) (Sum.inl va) (Sum.inr vb)
                         exact Sum.Lex.sep va vb)

private lemma list_lex_map_iff {α β : Type u} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) :
    ∀ (l₁ l₂ : List α), l₁.map f < l₂.map f ↔ l₁ < l₂ := by
  intro l₁; induction l₁ with
  | nil => intro l₂; cases l₂ <;> simp
  | cons a l₁ ih =>
    intro l₂; cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.map_cons]
      have hiff : ∀ {γ : Type u} [LinearOrder γ] (x y : γ) (xs ys : List γ),
          List.Lex (· < ·) (x :: xs) (y :: ys) ↔ x < y ∨ (x = y ∧ List.Lex (· < ·) xs ys) :=
        fun x y xs ys ↦
          ⟨fun h ↦ by cases h with | rel hr => exact Or.inl hr | cons hr => exact Or.inr ⟨rfl, hr⟩,
           fun h ↦ by rcases h with hr | ⟨rfl, hr⟩
                      · exact List.Lex.rel hr
                      · exact List.Lex.cons hr⟩
      change List.Lex (· < ·) (f a :: l₁.map f) (f b :: l₂.map f) ↔
        List.Lex (· < ·) (a :: l₁) (b :: l₂)
      rw [hiff, hiff, hf.lt_iff_lt, hf.injective.eq_iff]
      exact or_congr_right (and_congr_right fun _ ↦ ih l₂)

private lemma edgeLt_inl_inl_iff (s₁ t₁ : Finset V₁) :
    edgeLt (inlFinset (V₂ := V₂) s₁) (inlFinset t₁) ↔ edgeLt s₁ t₁ := by
  have hm : StrictMono (fun v : V₁ ↦ (toLex (Sum.inl v) : V₁ ⊕ₗ V₂)) :=
    fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.mpr h
  unfold edgeLt
  change (s₁.map ⟨_, hm.injective⟩).sort (· ≤ ·) < (t₁.map ⟨_, hm.injective⟩).sort (· ≤ ·) ↔ _
  rw [sort_map_eq s₁ _ hm, sort_map_eq t₁ _ hm]
  exact list_lex_map_iff _ hm _ _

private lemma edgeLt_inr_inr_iff (s₂ t₂ : Finset V₂) :
    edgeLt (inrFinset (V₁ := V₁) s₂) (inrFinset t₂) ↔ edgeLt s₂ t₂ := by
  have hm : StrictMono (fun v : V₂ ↦ (toLex (Sum.inr v) : V₁ ⊕ₗ V₂)) :=
    fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.mpr h
  unfold edgeLt
  change (s₂.map ⟨_, hm.injective⟩).sort (· ≤ ·) < (t₂.map ⟨_, hm.injective⟩).sort (· ≤ ·) ↔ _
  rw [sort_map_eq s₂ _ hm, sort_map_eq t₂ _ hm]
  exact list_lex_map_iff _ hm _ _

/-- Number of even-cardinality edges in the support of a monomial's edge multiset. -/
noncomputable def evenEdgeCard {V : Type u} {G : SimpleHypergraph V}
    (μ : G.Edge →₀ ℕ) : ℕ := by
  classical exact (μ.support.filter fun e ↦ Even e.val.card).card

private lemma evenEdgeCard_edgeDec {V : Type u} {G : SimpleHypergraph V}
    (m : MCMonomial G) (e : G.Edge) (he : e ∈ m.edges.support) :
    evenEdgeCard (edgeDec m.edges e) =
      if Even e.val.card then evenEdgeCard m.edges - 1 else evenEdgeCard m.edges := by
  classical
  unfold evenEdgeCard
  by_cases hev : Even e.val.card
  · rw [ite_eq_left hev]
    have hsub0 : edgeDec m.edges e e = 0 := by
      have := m.even_le_one e hev; rw [edgeDec_apply, Finsupp.single_eq_same]; omega
    have hfilt : ((edgeDec m.edges e).support.filter fun e' ↦ Even e'.val.card) =
        (m.edges.support.filter fun e' ↦ Even e'.val.card).erase e := by
      ext e'; simp only [Finset.mem_filter, Finset.mem_erase, Finsupp.mem_support_iff]
      by_cases h : e' = e
      · subst h; simp [hsub0]
      · simp [h, edgeDec_apply, Finsupp.single_eq_of_ne h]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hev⟩)]
  · rw [ite_eq_right hev]; congr 1; ext e'
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, edgeDec_apply]
    by_cases h : e' = e
    · subst h; simp [hev]
    · simp [Finsupp.single_eq_of_ne h]

private lemma neg_one_pow_deg {k : Type u} [Field k] {V : Type u} {G : SimpleHypergraph V}
    (m : MCMonomial G) :
    (-1 : k) ^ m.deg = (-1 : k) ^ (m.verts.card + evenEdgeCard m.edges) := by
  classical
  have hsum : (-1 : k) ^ (m.edges.sum fun e c ↦ c * (e.val.card - 1)) =
      (-1 : k) ^ evenEdgeCard m.edges := by
    unfold Finsupp.sum evenEdgeCard
    suffices h : ∀ s : Finset G.Edge, (∀ e ∈ s, e ∈ m.edges.support) →
        (-1 : k) ^ (∑ e ∈ s, m.edges e * (e.val.card - 1)) =
        (-1 : k) ^ (s.filter fun e ↦ Even e.val.card).card from h m.edges.support fun _ h ↦ h
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert, pow_add,
        ih (fun e he ↦ hs e (Finset.mem_insert_of_mem he))]
      by_cases hev : Even a.val.card
      · have hle := m.even_le_one a hev
        have hpos := Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp (hs a (Finset.mem_insert_self a s)))
        have ha1 : m.edges a = 1 := by omega
        obtain ⟨t, ht⟩ := hev
        have h1 : 1 ≤ a.val.card := Finset.card_pos.mpr (G.nonempty_of_mem a.val a.property)
        have hodd : Odd (a.val.card - 1) := ⟨t - 1, by omega⟩
        rw [ite_eq_left ⟨t, ht⟩, Finset.card_insert_of_notMem (by simp [ha]), pow_succ,
          ha1, one_mul, hodd.neg_one_pow, mul_comm]
      · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev
        have hev' : Even (a.val.card - 1) := ⟨t, by omega⟩
        rw [ite_eq_right hev, (hev'.mul_left (m.edges a)).neg_one_pow, one_mul]
  rw [MCMonomial.deg, pow_add, hsum, pow_add]

private lemma invCount_map_eq {α β : Type u} [LinearOrder α] [LinearOrder β]
    (s t : Finset α) (f : α → β) (hf : StrictMono f) :
    invCount (s.map ⟨f, hf.injective⟩) (t.map ⟨f, hf.injective⟩) = invCount s t := by
  unfold invCount
  refine (Finset.card_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_).symm
  · rintro ⟨a, b⟩ hp
    have ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_map_of_mem _ ha, Finset.mem_map_of_mem _ hb⟩,
        hf (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    exact Prod.ext (hf.injective (congrArg Prod.fst heq)) (hf.injective (congrArg Prod.snd heq))
  · rintro ⟨a, b⟩ hp
    have ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨va, hva, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨vb, hvb, rfl⟩ := Finset.mem_map.mp hb
    exact ⟨(va, vb), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hva, hvb⟩, hf.lt_iff_lt.mp (Finset.mem_filter.mp hp).2⟩, rfl⟩

private lemma invCount_inl_union (S₁ : Finset V₁) (S₂ : Finset V₂) (t₁ : Finset V₁) :
    invCount (inlFinset S₁ ∪ inrFinset S₂) (inlFinset t₁) =
      invCount S₁ t₁ + S₂.card * t₁.card := by
  have hm : StrictMono (fun v : V₁ ↦ (toLex (Sum.inl v) : V₁ ⊕ₗ V₂)) :=
    fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.mpr h
  have hunion : invCount (inlFinset (V₂ := V₂) S₁ ∪ inrFinset (V₁ := V₁) S₂) (inlFinset t₁) =
      invCount (inlFinset (V₂ := V₂) S₁) (inlFinset t₁) +
      invCount (inrFinset (V₁ := V₁) S₂) (inlFinset t₁) := by
    unfold invCount
    rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 ↦
      Finset.disjoint_left.mp (disjoint_inlFinset_inrFinset S₁ S₂)
        (Finset.mem_product.mp (Finset.mem_filter.mp hx1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hx2).1).1
  rw [hunion]
  congr 1
  · exact invCount_map_eq S₁ t₁ _ hm
  · unfold invCount
    rw [Finset.filter_eq_self.mpr]
    · rw [Finset.card_product, card_inrFinset, card_inlFinset]
    · rintro ⟨a, b⟩ hab
      obtain ⟨va, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_product.mp hab).1
      obtain ⟨vb, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_product.mp hab).2
      change Sum.Lex (· < ·) (· < ·) (Sum.inl vb) (Sum.inr va); exact Sum.Lex.sep vb va

private lemma invCount_inr_union (S₁ : Finset V₁) (S₂ t₂ : Finset V₂) :
    invCount (inlFinset S₁ ∪ inrFinset S₂) (inrFinset t₂) = invCount S₂ t₂ := by
  have hm : StrictMono (fun v : V₂ ↦ (toLex (Sum.inr v) : V₁ ⊕ₗ V₂)) :=
    fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.mpr h
  have hunion : invCount (inlFinset (V₂ := V₂) S₁ ∪ inrFinset (V₁ := V₁) S₂) (inrFinset t₂) =
      invCount (inlFinset (V₂ := V₂) S₁) (inrFinset t₂) +
      invCount (inrFinset (V₁ := V₁) S₂) (inrFinset t₂) := by
    unfold invCount
    rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 ↦
      Finset.disjoint_left.mp (disjoint_inlFinset_inrFinset S₁ S₂)
        (Finset.mem_product.mp (Finset.mem_filter.mp hx1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hx2).1).1
  rw [hunion]
  have h0 : invCount (inlFinset S₁) (inrFinset t₂) = 0 := by
    unfold invCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab
    obtain ⟨va, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_product.mp hab).1
    obtain ⟨vb, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_product.mp hab).2
    intro hlt; change Sum.Lex (· < ·) (· < ·) (Sum.inr vb) (Sum.inl va) at hlt; cases hlt
  rw [h0, zero_add]; exact invCount_map_eq S₂ t₂ _ hm

/-- Merge a monomial on G₁ and a monomial on G₂ into a monomial on G₁ + G₂. -/
noncomputable def mergeMonomial (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) : MCMonomial (G₁.disjointUnion G₂) where
  verts := inlFinset m₁.verts ∪ inrFinset m₂.verts
  edges :=
    Finsupp.onFinset
      ((m₁.edges.support.image fun e₁ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁)) ∪
       (m₂.edges.support.image fun e₂ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂)))
      (fun e ↦ match disjointUnionEdgeEquiv G₁ G₂ e with
        | Sum.inl e₁ => m₁.edges e₁ | Sum.inr e₂ => m₂.edges e₂)
      (by
        classical
        intro e he
        cases hd : disjointUnionEdgeEquiv G₁ G₂ e with
        | inl e₁ =>
          rw [hd] at he
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e₁, Finsupp.mem_support_iff.mpr he,
            (disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm⟩)
        | inr e₂ =>
          rw [hd] at he
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂, Finsupp.mem_support_iff.mpr he,
            (disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm⟩))
  even_le_one e hev := by
    change (match disjointUnionEdgeEquiv G₁ G₂ e with
      | Sum.inl e₁ => m₁.edges e₁ | Sum.inr e₂ => m₂.edges e₂) ≤ 1
    cases hd : disjointUnionEdgeEquiv G₁ G₂ e with
    | inl e₁ =>
      have hc : e₁.val.card = e.val.card := by
        have := congrArg (fun x : (G₁.disjointUnion G₂).Edge ↦ x.val.card)
          ((disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm)
        simpa [card_inlFinset] using this
      exact m₁.even_le_one e₁ (hc.symm ▸ hev)
    | inr e₂ =>
      have hc : e₂.val.card = e.val.card := by
        have := congrArg (fun x : (G₁.disjointUnion G₂).Edge ↦ x.val.card)
          ((disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm)
        simpa [card_inrFinset] using this
      exact m₂.even_le_one e₂ (hc.symm ▸ hev)

/-- Support of the merged edge multiset is the union of the embedded supports. -/
lemma mergeEdges_support (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) :
    let φ₁ : G₁.Edge → (G₁.disjointUnion G₂).Edge :=
      fun e₁ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁)
    let φ₂ : G₂.Edge → (G₁.disjointUnion G₂).Edge :=
      fun e₂ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂)
    (mergeMonomial G₁ G₂ m₁ m₂).edges.support =
      (m₁.edges.support.image φ₁) ∪ (m₂.edges.support.image φ₂) := by
  classical
  intro φ₁ φ₂; ext e
  simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image, φ₁, φ₂]
  constructor
  · intro he
    cases hd : disjointUnionEdgeEquiv G₁ G₂ e with
    | inl a =>
      have : m₁.edges a ≠ 0 := by
        change (match disjointUnionEdgeEquiv G₁ G₂ e with
          | Sum.inl x => m₁.edges x | Sum.inr x => m₂.edges x) ≠ 0 at he
        rwa [hd] at he
      exact Or.inl ⟨a, this, (disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm⟩
    | inr a =>
      have : m₂.edges a ≠ 0 := by
        change (match disjointUnionEdgeEquiv G₁ G₂ e with
          | Sum.inl x => m₁.edges x | Sum.inr x => m₂.edges x) ≠ 0 at he
        rwa [hd] at he
      exact Or.inr ⟨a, this, (disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · change (match disjointUnionEdgeEquiv G₁ G₂
        ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl a)) with
        | Sum.inl x => m₁.edges x | Sum.inr x => m₂.edges x) ≠ 0; simpa using ha
    · change (match disjointUnionEdgeEquiv G₁ G₂
        ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr a)) with
        | Sum.inl x => m₁.edges x | Sum.inr x => m₂.edges x) ≠ 0; simpa using ha

/-- Degree is additive under mergeMonomial. -/
lemma deg_mergeMonomial (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) :
    (mergeMonomial G₁ G₂ m₁ m₂).deg = m₁.deg + m₂.deg := by
  classical
  dsimp only [MCMonomial.deg]
  have hV : (mergeMonomial G₁ G₂ m₁ m₂).verts.card = m₁.verts.card + m₂.verts.card := by
    dsimp only [mergeMonomial]
    rw [Finset.card_union_of_disjoint (disjoint_inlFinset_inrFinset _ _),
      card_inlFinset, card_inrFinset]
  let φ₁ : G₁.Edge → (G₁.disjointUnion G₂).Edge :=
    fun e₁ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁)
  let φ₂ : G₂.Edge → (G₁.disjointUnion G₂).Edge :=
    fun e₂ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂)
  have hdisj : Disjoint (m₁.edges.support.image φ₁) (m₂.edges.support.image φ₂) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, hEq⟩ := Finset.mem_image.mp h2
      have := congrArg (disjointUnionEdgeEquiv G₁ G₂) hEq; simp [φ₁, φ₂] at this
  have hsum : (mergeMonomial G₁ G₂ m₁ m₂).edges.sum (fun e c ↦ c * (e.val.card - 1)) =
      m₁.edges.sum (fun e c ↦ c * (e.val.card - 1)) +
      m₂.edges.sum (fun e c ↦ c * (e.val.card - 1)) := by
    rw [Finsupp.sum, mergeEdges_support, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj
        ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h)),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj
        ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h))]
    congr 1
    · refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      change (match disjointUnionEdgeEquiv G₁ G₂ (φ₁ e₁) with
        | Sum.inl a => m₁.edges a | Sum.inr a => m₂.edges a) * ((φ₁ e₁).val.card - 1) = _
      simp [φ₁, card_inlFinset]
    · refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      change (match disjointUnionEdgeEquiv G₁ G₂ (φ₂ e₂) with
        | Sum.inl a => m₁.edges a | Sum.inr a => m₂.edges a) * ((φ₂ e₂).val.card - 1) = _
      simp [φ₂, card_inrFinset]
  omega

private lemma evenLtCount_merge_inl (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) (e₁ : G₁.Edge) :
    evenLtCount (mergeMonomial G₁ G₂ m₁ m₂).edges
        ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁)) =
      evenLtCount m₁.edges e₁ := by
  classical
  let φ₁ : G₁.Edge → (G₁.disjointUnion G₂).Edge :=
    fun a ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl a)
  unfold evenLtCount
  have hfilt : ((mergeMonomial G₁ G₂ m₁ m₂).edges.support.filter
      fun e ↦ Even e.val.card ∧ edgeLt e.val (φ₁ e₁).val) =
      (m₁.edges.support.filter fun a ↦ Even a.val.card ∧ edgeLt a.val e₁.val).image φ₁ := by
    rw [mergeEdges_support]; ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, _, rfl⟩, hcard, hlt⟩
      · exact ⟨a, ⟨ha, by simpa [card_inlFinset] using hcard,
          (edgeLt_inl_inl_iff _ _).mp hlt⟩, rfl⟩
      · exact absurd hlt (lt_asymm (edgeLt_inl_inr (G₁.nonempty_of_mem e₁.val e₁.property)
          (G₂.nonempty_of_mem b.val b.property)))
    · rintro ⟨a, ⟨ha, hcard, hlt⟩, rfl⟩
      exact ⟨Or.inl ⟨a, ha, rfl⟩, by simpa [φ₁, card_inlFinset] using hcard,
        (edgeLt_inl_inl_iff _ _).mpr hlt⟩
  rw [hfilt, Finset.card_image_of_injective _
    (fun _ _ h ↦ Sum.inl.inj ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h))]

private lemma evenLtCount_merge_inr (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) (e₂ : G₂.Edge) :
    evenLtCount (mergeMonomial G₁ G₂ m₁ m₂).edges
        ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂)) =
      evenEdgeCard m₁.edges + evenLtCount m₂.edges e₂ := by
  classical
  let φ₁ : G₁.Edge → (G₁.disjointUnion G₂).Edge :=
    fun a ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl a)
  let φ₂ : G₂.Edge → (G₁.disjointUnion G₂).Edge :=
    fun a ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr a)
  unfold evenLtCount evenEdgeCard
  have hfilt : ((mergeMonomial G₁ G₂ m₁ m₂).edges.support.filter
      fun e ↦ Even e.val.card ∧ edgeLt e.val (φ₂ e₂).val) =
      ((m₁.edges.support.filter fun a ↦ Even a.val.card).image φ₁) ∪
      ((m₂.edges.support.filter fun a ↦ Even a.val.card ∧ edgeLt a.val e₂.val).image φ₂) := by
    rw [mergeEdges_support]; ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hcard, hlt⟩
      · exact Or.inl ⟨a, ⟨ha, by simpa [card_inlFinset] using hcard⟩, rfl⟩
      · exact Or.inr ⟨b, ⟨hb, by simpa [card_inrFinset] using hcard,
          (edgeLt_inr_inr_iff _ _).mp hlt⟩, rfl⟩
    · rintro (⟨a, ⟨ha, hcard⟩, rfl⟩ | ⟨b, ⟨hb, hcard, hlt⟩, rfl⟩)
      · exact ⟨Or.inl ⟨a, ha, rfl⟩, by simpa [φ₁, card_inlFinset] using hcard,
          edgeLt_inl_inr (G₁.nonempty_of_mem a.val a.property)
            (G₂.nonempty_of_mem e₂.val e₂.property)⟩
      · exact ⟨Or.inr ⟨b, hb, rfl⟩, by simpa [φ₂, card_inrFinset] using hcard,
          (edgeLt_inr_inr_iff _ _).mpr hlt⟩
  have hdisj : Disjoint ((m₁.edges.support.filter fun a ↦ Even a.val.card).image φ₁)
      ((m₂.edges.support.filter fun a ↦ Even a.val.card ∧ edgeLt a.val e₂.val).image φ₂) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp h2
      have := congrArg (disjointUnionEdgeEquiv G₁ G₂) hEq; simp [φ₁, φ₂] at this
  rw [hfilt, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _
      (fun _ _ h ↦ Sum.inl.inj ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h)),
    Finset.card_image_of_injective _
      (fun _ _ h ↦ Sum.inr.inj ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h))]

/-- Koszul sign identity for a differential step on an edge from G₁. -/
lemma sign_match_inl {k : Type u} [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) (e₁ : G₁.Edge) (he₁ : e₁ ∈ m₁.edges.support) :
    (-1 : k) ^ diffSignExp m₁ e₁ *
      (-1 : k) ^ (m₂.verts.card * evenEdgeCard (edgeDec m₁.edges e₁)) =
    (-1 : k) ^ (m₂.verts.card * evenEdgeCard m₁.edges) *
      (-1 : k) ^ diffSignExp (mergeMonomial G₁ G₂ m₁ m₂)
        ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁)) := by
  have hsq : ∀ x : ℕ, (-1 : k) ^ (x + x) = 1 := fun x ↦ by rw [← two_mul, pow_mul]; norm_num
  have hV : (mergeMonomial G₁ G₂ m₁ m₂).verts.card = m₁.verts.card + m₂.verts.card := by
    dsimp only [mergeMonomial]
    rw [Finset.card_union_of_disjoint (disjoint_inlFinset_inrFinset _ _),
      card_inlFinset, card_inrFinset]
  have hE := evenLtCount_merge_inl G₁ G₂ m₁ m₂ e₁
  dsimp only [mergeMonomial] at hE
  dsimp only [diffSignExp]
  rw [hV]; dsimp only [mergeMonomial]
  rw [disjointUnionEdgeEquiv_symm_inl, invCount_inl_union,
    evenEdgeCard_edgeDec m₁ e₁ he₁, hE, card_inlFinset]
  by_cases hev : Even e₁.val.card
  · have hpos : 1 ≤ evenEdgeCard m₁.edges :=
      Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁, hev⟩⟩
    simp only [hev, ↓reduceIte]
    obtain ⟨t, ht⟩ := hev
    have hmul_eq : m₂.verts.card * evenEdgeCard m₁.edges =
        m₂.verts.card * (evenEdgeCard m₁.edges - 1) + m₂.verts.card := by
      conv_lhs => rw [show evenEdgeCard m₁.edges = (evenEdgeCard m₁.edges - 1) + 1 by omega]
      ring
    rw [hmul_eq, ht, ← pow_add, ← pow_add]
    have hmul : (-1 : k) ^ (m₂.verts.card + m₂.verts.card) *
        (-1 : k) ^ (m₂.verts.card * t + m₂.verts.card * t) = 1 := by rw [hsq, hsq, mul_one]
    calc (-1 : k) ^ (m₁.verts.card + invCount m₁.verts e₁.val + evenLtCount m₁.edges e₁ +
            m₂.verts.card * (evenEdgeCard m₁.edges - 1))
        = (-1 : k) ^ (m₁.verts.card + invCount m₁.verts e₁.val + evenLtCount m₁.edges e₁ +
            m₂.verts.card * (evenEdgeCard m₁.edges - 1)) *
          ((-1 : k) ^ (m₂.verts.card + m₂.verts.card) *
            (-1 : k) ^ (m₂.verts.card * t + m₂.verts.card * t)) := by rw [hmul, mul_one]
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  · simp only [hev, ↓reduceIte]
    obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev
    rw [ht, ← pow_add, ← pow_add]
    have hmul : (-1 : k) ^ (m₂.verts.card + m₂.verts.card) *
        (-1 : k) ^ (m₂.verts.card * t + m₂.verts.card * t) = 1 := by rw [hsq, hsq, mul_one]
    calc (-1 : k) ^ (m₁.verts.card + invCount m₁.verts e₁.val + 0 +
            m₂.verts.card * evenEdgeCard m₁.edges)
        = (-1 : k) ^ (m₁.verts.card + invCount m₁.verts e₁.val + 0 +
            m₂.verts.card * evenEdgeCard m₁.edges) *
          ((-1 : k) ^ (m₂.verts.card + m₂.verts.card) *
            (-1 : k) ^ (m₂.verts.card * t + m₂.verts.card * t)) := by rw [hmul, mul_one]
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

/-- Koszul sign identity for a differential step on an edge from G₂. -/
lemma sign_match_inr {k : Type u} [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) (e₂ : G₂.Edge) (hd : Disjoint m₂.verts e₂.val) :
    (-1 : k) ^ m₁.deg * (-1 : k) ^ diffSignExp m₂ e₂ *
      (-1 : k) ^ ((m₂.verts ∪ e₂.val).card * evenEdgeCard m₁.edges) =
    (-1 : k) ^ (m₂.verts.card * evenEdgeCard m₁.edges) *
      (-1 : k) ^ diffSignExp (mergeMonomial G₁ G₂ m₁ m₂)
        ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂)) := by
  have hsq : ∀ x : ℕ, (-1 : k) ^ (x + x) = 1 := fun x ↦ by rw [← two_mul, pow_mul]; norm_num
  have hV : (mergeMonomial G₁ G₂ m₁ m₂).verts.card = m₁.verts.card + m₂.verts.card := by
    dsimp only [mergeMonomial]
    rw [Finset.card_union_of_disjoint (disjoint_inlFinset_inrFinset _ _),
      card_inlFinset, card_inrFinset]
  have hE := evenLtCount_merge_inr G₁ G₂ m₁ m₂ e₂
  dsimp only [mergeMonomial] at hE
  dsimp only [diffSignExp]
  rw [neg_one_pow_deg, hV]; dsimp only [mergeMonomial]
  rw [disjointUnionEdgeEquiv_symm_inr, invCount_inr_union,
    Finset.card_union_of_disjoint hd, hE, card_inrFinset]
  by_cases hev : Even e₂.val.card
  · simp only [hev, ↓reduceIte]
    obtain ⟨t, ht⟩ := hev
    rw [ht, ← pow_add, ← pow_add, ← pow_add]
    have hgoal : (-1 : k) ^ (m₂.verts.card * evenEdgeCard m₁.edges +
          (m₁.verts.card + m₂.verts.card + invCount m₂.verts e₂.val +
            (evenEdgeCard m₁.edges + evenLtCount m₂.edges e₂))) *
        (-1 : k) ^ (t * evenEdgeCard m₁.edges + t * evenEdgeCard m₁.edges) =
        (-1 : k) ^ (m₂.verts.card * evenEdgeCard m₁.edges +
          (m₁.verts.card + m₂.verts.card + invCount m₂.verts e₂.val +
            (evenEdgeCard m₁.edges + evenLtCount m₂.edges e₂))) := by rw [hsq, mul_one]
    rw [← hgoal, ← pow_add]; congr 1; ring
  · simp only [hev, ↓reduceIte]
    obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev
    rw [ht, ← pow_add, ← pow_add, ← pow_add]
    have hmul : (-1 : k) ^ (evenEdgeCard m₁.edges + evenEdgeCard m₁.edges) *
        (-1 : k) ^ (evenEdgeCard m₁.edges * t + evenEdgeCard m₁.edges * t) = 1 := by
      rw [hsq, hsq, mul_one]
    have hgoal : (-1 : k) ^ (m₂.verts.card * evenEdgeCard m₁.edges +
          (m₁.verts.card + m₂.verts.card + invCount m₂.verts e₂.val + 0)) *
        ((-1 : k) ^ (evenEdgeCard m₁.edges + evenEdgeCard m₁.edges) *
          (-1 : k) ^ (evenEdgeCard m₁.edges * t + evenEdgeCard m₁.edges * t)) =
        (-1 : k) ^ (m₂.verts.card * evenEdgeCard m₁.edges +
          (m₁.verts.card + m₂.verts.card + invCount m₂.verts e₂.val + 0)) := by rw [hmul, mul_one]
    rw [← hgoal, ← pow_add, ← pow_add]; congr 1; ring

end Helpers

end Hypergraph
