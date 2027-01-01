/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common

/-!
# Contact structures on Dani–Mainkar Lie algebras (Pouseele–Tirao 2009)

Classifies finite simple graphs whose Dani–Mainkar Lie algebra `DaniMainkar k G` admits a contact
form (over an arbitrary field `k`, including characteristic `2`):

* `DaniMainkar.HasContactForm`: existence of a `1`-form `α : L →ₗ[k] k` on a finite-dimensional
  Lie algebra of odd dimension `2p + 1 ≥ 3` such that the alternating bilinear form
  `(x, y) ↦ α ⁅x, y⁆` is nondegenerate on `ker α` (equivalently `α ∧ (dα)^p ≠ 0`).
* `DaniMainkar.hasContactForm_daniMainkar_iff`: `DaniMainkar k G` admits a contact form iff
  `|V| = 2` and `|E| = 1` (i.e., `G ≅ K₂` and `L(G) ≅ h₁`, the 3-dimensional Heisenberg algebra).
-/

@[expose] public section

universe u

namespace DaniMainkar

section Contact

/-- A finite-dimensional Lie algebra `L` over a field `k` admits a *contact form* if its dimension
is an odd integer `2p + 1 ≥ 3` and there exists a linear functional `α : L →ₗ[k] k` such that
`(x, y) ↦ α ⁅x, y⁆` is nondegenerate on `LinearMap.ker α` (equivalently `α ∧ (dα)^p ≠ 0`). -/
def HasContactForm (k : Type u) [Field k] (L : Type u) [LieRing L] [LieAlgebra k L] : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ Module.finrank k L = 2 * p + 1 ∧
    ∃ α : L →ₗ[k] k,
      ∀ x ∈ LinearMap.ker α, (∀ y ∈ LinearMap.ker α, α ⁅x, y⁆ = 0) → x = 0

/-- Every element of `DaniMainkar k G` that commutes with all elements has zero coefficient on
every non-isolated vertex. -/
private lemma vert_eq_zero_of_central (k : Type u) [Field k]
    {V : Type u} [LinearOrder V] (G : SimpleGraph V)
    (x : DaniMainkar k G) (hx : ∀ y : DaniMainkar k G, ⁅x, y⁆ = 0)
    (v : V) (hv : ∃ w : V, G.Adj v w) : x.vert v = 0 := by
  obtain ⟨w, hvw⟩ := hv
  have h0 := hx (vertGen k G w)
  by_cases hlt : v < w
  · let e : OrderedEdge G := ⟨(v, w), hlt, hvw⟩
    have he := congrFun (congrArg DaniMainkar.edge h0) e
    have hne : v ≠ w := ne_of_lt hlt
    change x.vert v * (vertGen k G w).vert w - x.vert w * (vertGen k G w).vert v = 0 at he
    simpa [vertGen, Pi.single_apply, hne] using he
  · have hgt : w < v := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ G.loopless.irrefl v (h ▸ hvw))
    let e : OrderedEdge G := ⟨(w, v), hgt, hvw.symm⟩
    have he := congrFun (congrArg DaniMainkar.edge h0) e
    have hne : w ≠ v := ne_of_lt hgt
    change x.vert w * (vertGen k G w).vert v - x.vert v * (vertGen k G w).vert w = 0 at he
    simpa [vertGen, Pi.single_apply, hne.symm] using he

/-- Classification of contact Dani–Mainkar Lie algebras (Pouseele–Tirao 2009): over an arbitrary
field `k`, `DaniMainkar k G` admits a contact form if and only if `|V| = 2` and `|E| = 1`
(i.e., `G` is `K₂` and `L(G)` is the 3-dimensional Heisenberg Lie algebra). -/
theorem hasContactForm_daniMainkar_iff (k : Type u) [Field k]
    {V : Type u} [Finite V] [LinearOrder V] (G : SimpleGraph V) :
    HasContactForm k (DaniMainkar k G) ↔
      Nat.card V = 2 ∧ Nat.card (OrderedEdge G) = 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (OrderedEdge G) := Fintype.ofFinite (OrderedEdge G)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let L := DaniMainkar k G
  constructor
  · rintro ⟨p, hp, hdim, α, hnd⟩
    let Z : Submodule k L :=
      { carrier := { x : L | ∀ y : L, ⁅x, y⁆ = 0 }
        add_mem' := fun {a b} ha hb y ↦ by rw [add_lie, ha y, hb y, add_zero]
        zero_mem' := fun y ↦ zero_lie y
        smul_mem' := fun r {a} ha y ↦ by rw [smul_lie, ha y, smul_zero] }
    have hZker : Z ⊓ LinearMap.ker α = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxZ, hxα⟩
      exact hnd x hxα fun y _ ↦ by rw [hxZ y, map_zero]
    have hdimZ : Module.finrank k Z ≤ 1 := by
      have : Module.Finite k L := Module.Finite.of_basis (basis k G)
      have hfin := LinearMap.finrank_range_add_finrank_ker (α.comp Z.subtype)
      have hker0 : LinearMap.ker (α.comp Z.subtype) = ⊥ := by
        rw [eq_bot_iff]; rintro ⟨x, hxZ⟩ hxα
        have : x ∈ Z ⊓ LinearMap.ker α := ⟨hxZ, hxα⟩
        rw [hZker] at this; exact Subtype.ext this
      have hrange : Module.finrank k (LinearMap.range (α.comp Z.subtype)) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (α.comp Z.subtype))
      rw [hker0, finrank_bot, add_zero] at hfin
      omega
    have hE_le_Z : ∀ e : OrderedEdge G, edgeGen k G e ∈ Z := fun e y ↦ by
      ext i
      · exact congrFun (bracket_vert _ _) i
      · change (edgeGen k G e).vert i.val.1 * y.vert i.val.2 -
            (edgeGen k G e).vert i.val.2 * y.vert i.val.1 = 0
        simp [edgeGen_vert]
    have hcardE_ge : 1 ≤ Fintype.card (OrderedEdge G) := by
      by_contra h0
      have hemp : IsEmpty (OrderedEdge G) := Fintype.card_eq_zero_iff.mp (by omega)
      have hbr0 : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
        ext i
        · exact congrFun (bracket_vert x y) i
        · exact hemp.elim i
      have : Module.Finite k L := Module.Finite.of_basis (basis k G)
      have hker_pos : 0 < Module.finrank k (LinearMap.ker α) := by
        have hfin := LinearMap.finrank_range_add_finrank_ker α
        have hrange : Module.finrank k (LinearMap.range α) ≤ 1 := by
          simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range α)
        omega
      have _ : Nontrivial (LinearMap.ker α) := Module.nontrivial_of_finrank_pos hker_pos
      obtain ⟨⟨x, hxα⟩, hxne⟩ := exists_ne (0 : LinearMap.ker α)
      exact hxne (Subtype.ext (hnd x hxα fun y _ ↦ by rw [hbr0 x y, map_zero]))
    have hcardE_le : Fintype.card (OrderedEdge G) ≤ 1 := by
      let emb : (OrderedEdge G → k) →ₗ[k] Z :=
        { toFun := fun f ↦ ⟨∑ e : OrderedEdge G, f e • edgeGen k G e,
            Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (hE_le_Z e)⟩
          map_add' := fun f g ↦ Subtype.ext (by
            change ∑ e : OrderedEdge G, (f e + g e) • edgeGen k G e =
              (∑ e : OrderedEdge G, f e • edgeGen k G e) + ∑ e : OrderedEdge G, g e • edgeGen k G e
            simp_rw [add_smul, Finset.sum_add_distrib])
          map_smul' := fun r f ↦ Subtype.ext (by
            simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl) }
      have hinj : Function.Injective emb := by
        rw [injective_iff_map_eq_zero]
        intro f hf; funext e
        have h := congrFun (congrArg DaniMainkar.edge (congrArg Subtype.val hf)) e
        have hsum : ∀ (s : Finset (OrderedEdge G)) (g : OrderedEdge G → L),
            (∑ i ∈ s, g i).edge e = ∑ i ∈ s, (g i).edge e := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (g a).edge e + (∑ i ∈ s, g i).edge e = _
            rw [ih]
        change (∑ i : OrderedEdge G, f i • edgeGen k G i).edge e = 0 at h
        rw [hsum] at h
        simpa [edgeGen, Pi.single_apply] using h
      have : Module.Finite k L := Module.Finite.of_basis (basis k G)
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_pi k] at hle
      exact hle.trans hdimZ
    have hcardE : Fintype.card (OrderedEdge G) = 1 := le_antisymm hcardE_le hcardE_ge
    obtain ⟨e, he_uniq⟩ := Fintype.card_eq_one_iff.mp hcardE
    have hno_iso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
      by_contra hni
      push Not at hni
      have hvZ : vertGen k G v ∈ Z := fun y ↦ by
        ext i
        · exact congrFun (bracket_vert _ _) i
        · change (vertGen k G v).vert i.val.1 * y.vert i.val.2 -
              (vertGen k G v).vert i.val.2 * y.vert i.val.1 = 0
          have h1 : i.val.1 ≠ v := fun h ↦ hni i.val.2 (h ▸ i.property.2)
          have h2 : i.val.2 ≠ v := fun h ↦ hni i.val.1 (h ▸ i.property.2.symm)
          simp [vertGen, h1, h2]
      let emb2 : (Fin 2 → k) →ₗ[k] Z :=
        { toFun := fun c ↦ ⟨c 0 • vertGen k G v + c 1 • edgeGen k G e,
            Z.add_mem (Z.smul_mem _ hvZ) (Z.smul_mem _ (hE_le_Z e))⟩
          map_add' := fun a b ↦ Subtype.ext (by
            change (a 0 + b 0) • vertGen k G v + (a 1 + b 1) • edgeGen k G e =
              (a 0 • vertGen k G v + a 1 • edgeGen k G e) +
              (b 0 • vertGen k G v + b 1 • edgeGen k G e)
            simp only [add_smul]; abel)
          map_smul' := fun r a ↦ Subtype.ext (by
            change (r * a 0) • vertGen k G v + (r * a 1) • edgeGen k G e =
              r • (a 0 • vertGen k G v + a 1 • edgeGen k G e)
            simp only [mul_smul, smul_add]) }
      have hinj2 : Function.Injective emb2 := by
        rw [injective_iff_map_eq_zero]; intro c hc
        have hval : c 0 • vertGen k G v + c 1 • edgeGen k G e = 0 := congrArg Subtype.val hc
        have hc0 : c 0 = 0 := by
          have := congrFun (congrArg DaniMainkar.vert hval) v
          simpa [vertGen, edgeGen, Pi.single_apply] using this
        have hc1 : c 1 = 0 := by
          have := congrFun (congrArg DaniMainkar.edge hval) e
          simpa [vertGen, edgeGen, Pi.single_apply] using this
        funext i; fin_cases i <;> assumption
      have : Module.Finite k L := Module.Finite.of_basis (basis k G)
      have hle2 := LinearMap.finrank_le_finrank_of_injective hinj2
      rw [Module.finrank_pi k, Fintype.card_fin] at hle2
      omega
    have hV_sub : ∀ v : V, v = e.val.1 ∨ v = e.val.2 := fun v ↦ by
      obtain ⟨w, hvw⟩ := hno_iso v
      by_cases hlt : v < w
      · have := he_uniq ⟨(v, w), hlt, hvw⟩
        exact Or.inl (congrArg (fun x : OrderedEdge G ↦ x.val.1) this)
      · have hgt : w < v := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ G.loopless.irrefl v (h ▸ hvw))
        have := he_uniq ⟨(w, v), hgt, hvw.symm⟩
        exact Or.inr (congrArg (fun x : OrderedEdge G ↦ x.val.2) this)
    have hcardV : Fintype.card V = 2 := by
      have huniv : (Finset.univ : Finset V) = {e.val.1, e.val.2} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hV_sub v
      rw [← Finset.card_univ, huniv, Finset.card_pair (ne_of_lt e.property.1)]
    exact ⟨hcardV, hcardE⟩
  · rintro ⟨hV, hE⟩
    obtain ⟨e, he_uniq⟩ := Fintype.card_eq_one_iff.mp hE
    have hdim : Module.finrank k L = 3 := by
      rw [Module.finrank_eq_card_basis (basis k G), Fintype.card_sum, hV, hE]
    refine ⟨1, le_rfl, hdim,
      { toFun := fun x ↦ x.edge e
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }, ?_⟩
    intro x hxα hxy
    have hveq : ∀ v : V, v = e.val.1 ∨ v = e.val.2 := fun v ↦ by
      by_contra hnot; push Not at hnot
      have huniv : ({e.val.1, e.val.2, v} : Finset V).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      have hcard3 : ({e.val.1, e.val.2, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hnot.2.symm]
        simp [ne_of_lt e.property.1, hnot.1.symm]
      omega
    let α : L →ₗ[k] k :=
      { toFun := fun z ↦ z.edge e
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r z ↦ rfl }
    have hv1 : x.vert e.val.1 = 0 := by
      have hy : vertGen k G e.val.2 ∈ LinearMap.ker α := by simp [α, vertGen]
      have h0 := hxy (vertGen k G e.val.2) hy
      have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
      change x.vert e.val.1 * (vertGen k G e.val.2).vert e.val.2 -
          x.vert e.val.2 * (vertGen k G e.val.2).vert e.val.1 = 0 at h0
      simpa [vertGen, Pi.single_apply, hne] using h0
    have hv2 : x.vert e.val.2 = 0 := by
      have hy : vertGen k G e.val.1 ∈ LinearMap.ker α := by simp [α, vertGen]
      have h0 := hxy (vertGen k G e.val.1) hy
      have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
      change x.vert e.val.1 * (vertGen k G e.val.1).vert e.val.2 -
          x.vert e.val.2 * (vertGen k G e.val.1).vert e.val.1 = 0 at h0
      simpa [vertGen, Pi.single_apply, hne.symm] using h0
    ext i
    · rcases hveq i with rfl | rfl <;> assumption
    · rw [he_uniq i]; exact hxα

end Contact

end DaniMainkar
