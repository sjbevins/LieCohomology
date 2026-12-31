/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.Basic
public import LieCohomology.DaniMainkar.Literature.RigidityDeriv

/-!
# Hypergraph vicinal preorder, `L_∞`-derivations, and block projection

Extends the pure linear-algebraic derivation-algebra method of
`LieCohomology.DaniMainkar.Literature.RigidityDeriv` from simple graphs to arbitrary finite simple
hypergraphs (including `1`-edges), over every field `k` (no characteristic-zero assumption and no
algebraic groups).
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

/-- Vicinal preorder on vertices of a hypergraph `G`: `a ≼ b` iff replacing `a` by `b` in any
hyperedge containing `a` (and not `b`) yields a hyperedge. -/
def hyperVicinalLE {V : Type u} (G : SimpleHypergraph V) (a b : V) : Prop :=
  open scoped Classical in
  ∀ S : Finset V, a ∉ S → b ∉ S → insert a S ∈ G.edges → insert b S ∈ G.edges

/-- Reflexivity of `hyperVicinalLE`. -/
lemma hyperVicinalLE_refl {V : Type u} (G : SimpleHypergraph V) (a : V) :
    hyperVicinalLE G a a :=
  fun _ _ _ h ↦ h

/-- Transitivity of `hyperVicinalLE`. -/
lemma hyperVicinalLE_trans {V : Type u} (G : SimpleHypergraph V) {a b c : V}
    (hab : hyperVicinalLE G a b) (hbc : hyperVicinalLE G b c) : hyperVicinalLE G a c := by
  classical
  intro S ha hc hmem
  by_cases hac : a = c
  · subst hac; exact hmem
  · by_cases hb : b ∈ S
    · let T : Finset V := S.erase b
      have hST : S = insert b T := (Finset.insert_erase hb).symm
      have haT : a ∉ T := fun h ↦ ha (Finset.mem_of_mem_erase h)
      have hbT : b ∉ T := Finset.notMem_erase b S
      have hcT : c ∉ T := fun h ↦ hc (Finset.mem_of_mem_erase h)
      have hab_ne : a ≠ b := fun h ↦ ha (h ▸ hb)
      have hbc_ne : b ≠ c := fun h ↦ hc (h ▸ hb)
      have h1 : insert b (insert a T) ∈ G.edges := by
        rw [Finset.insert_comm, ← hST]; exact hmem
      have h2 : insert c (insert a T) ∈ G.edges :=
        hbc (insert a T) (by simp [hab_ne.symm, hbT]) (by simp [Ne.symm hac, hcT]) h1
      have h3 : insert a (insert c T) ∈ G.edges := by
        rw [Finset.insert_comm]; exact h2
      have h4 : insert b (insert c T) ∈ G.edges :=
        hab (insert c T) (by simp [hac, haT]) (by simp [hbc_ne, hbT]) h3
      rwa [Finset.insert_comm, ← hST] at h4
    · exact hbc S hb hc (hab S ha hb hmem)

/-- Twin equivalence relation induced by `hyperVicinalLE G`. -/
def hyperTwinSetoid {V : Type u} (G : SimpleHypergraph V) : Setoid V where
  r a b := hyperVicinalLE G a b ∧ hyperVicinalLE G b a
  iseqv :=
    ⟨fun a ↦ ⟨hyperVicinalLE_refl G a, hyperVicinalLE_refl G a⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
     fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨hyperVicinalLE_trans G h1 h3, hyperVicinalLE_trans G h4 h2⟩⟩

/-- Equivalence classes of vertices of `G` under `hyperTwinSetoid G`. -/
abbrev HyperTwinClass {V : Type u} (G : SimpleHypergraph V) := Quotient (hyperTwinSetoid G)

/-- Partial order on twin classes induced by `hyperVicinalLE G`. -/
instance hyperTwinClassPartialOrder {V : Type u} (G : SimpleHypergraph V) :
    PartialOrder (HyperTwinClass G) where
  le := Quotient.lift₂ (hyperVicinalLE G) fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ hyperVicinalLE_trans G (hyperVicinalLE_trans G ha.2 h) hb.1,
     fun h ↦ hyperVicinalLE_trans G (hyperVicinalLE_trans G ha.1 h) hb.2⟩
  le_refl := Quotient.ind fun a ↦ hyperVicinalLE_refl G a
  le_trans := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ h1 h2 ↦ hyperVicinalLE_trans G h1 h2
  le_antisymm := Quotient.ind₂ fun _ _ h1 h2 ↦ Quotient.sound ⟨h1, h2⟩

/-- Hyperedge membership depends only on the multiplicity of each twin class. -/
lemma mem_edges_of_twin_card_eq {V : Type u} [Finite V] (G : SimpleHypergraph V)
    {S T : Finset V} (hS : S ∈ G.edges)
    (hcnt : ∀ C : HyperTwinClass G,
      (open scoped Classical in (S.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C).card) =
      (open scoped Classical in (T.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C).card)) :
    T ∈ G.edges := by
  let _ := Fintype.ofFinite V
  classical
  have haux : ∀ d : ℕ, ∀ A : Finset V, (A \ T).card = d → A ∈ G.edges →
      (∀ C : HyperTwinClass G,
        (A.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C).card =
        (T.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C).card) →
      T ∈ G.edges := by
    intro d; induction d with
    | zero =>
      intro A hd hA hAc
      have hsub : A ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
      let _ : Fintype (HyperTwinClass G) := Fintype.ofFinite _
      have hcard_eq : ∀ X : Finset V,
          X.card = ∑ C : HyperTwinClass G,
            (X.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C).card := fun X ↦ by
        rw [← Finset.card_biUnion]
        · congr 1; ext v; simp
        · intro C₁ _ C₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hAT : A.card = T.card := by
        rw [hcard_eq A, hcard_eq T]
        exact Finset.sum_congr rfl fun C _ ↦ hAc C
      have hEq : A = T := Finset.eq_of_subset_of_card_le hsub hAT.ge
      rwa [← hEq]
    | succ d ih =>
      intro A hd hA hAc
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A \ T).card)
      obtain ⟨haA, haT⟩ := Finset.mem_sdiff.mp ha
      let C := Quotient.mk (hyperTwinSetoid G) a
      have haF : a ∈ A.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C :=
        Finset.mem_filter.mpr ⟨haA, rfl⟩
      have hne_sdiff : ((T.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) \
          (A.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C)).Nonempty := by
        by_contra hemp
        have hsub : (T.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) ⊆
            (A.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
        have hEq : (T.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) =
            (A.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) :=
          Finset.eq_of_subset_of_card_le hsub (hAc C).le
        have := (Finset.mem_filter.mp (hEq ▸ haF)).1
        exact haT this
      obtain ⟨b, hb⟩ := hne_sdiff
      obtain ⟨hbF, hbnF⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hbT, hbC⟩ := Finset.mem_filter.mp hbF
      have hbA : b ∉ A := fun h ↦ hbnF (Finset.mem_filter.mpr ⟨h, hbC⟩)
      have hab : (hyperTwinSetoid G).r a b := Quotient.exact hbC.symm
      let A' : Finset V := insert b (A.erase a)
      have hA'_mem : A' ∈ G.edges :=
        hab.1 (A.erase a) (Finset.notMem_erase a A) (fun h ↦ hbA (Finset.mem_of_mem_erase h))
          (by rwa [Finset.insert_erase haA])
      have hA'_cnt : ∀ C' : HyperTwinClass G,
          (A'.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C').card =
          (T.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C').card := fun C' ↦ by
        rw [← hAc C']
        by_cases hCC : C' = C
        · subst hCC
          have hb_not : b ∉ (A.erase a).filter fun v ↦
              Quotient.mk (hyperTwinSetoid G) v = C := fun h ↦
            hbA (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
          have h1 : A'.filter (fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) =
              insert b ((A.erase a).filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) := by
            ext v; simp only [A', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h, hC⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h, hC⟩
            · rintro (rfl | ⟨h, hC⟩)
              · exact ⟨Or.inl rfl, hbC⟩
              · exact ⟨Or.inr h, hC⟩
          have h2 : (A.erase a).filter (fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C) =
              (A.filter fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C).erase a := by
            ext v; simp [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [h1, Finset.card_insert_of_notMem hb_not, h2,
            Finset.card_erase_of_mem haF, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, haF⟩)]
        · have hEq : A'.filter (fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C') =
              A.filter (fun v ↦ Quotient.mk (hyperTwinSetoid G) v = C') := by
            ext v; simp only [A', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨_, hvA⟩, hvC⟩
              · exact (hCC (hvC.symm.trans hbC)).elim
              · exact ⟨hvA, hvC⟩
            · rintro ⟨hvA, hvC⟩
              exact ⟨Or.inr ⟨fun h ↦ hCC (hvC.symm.trans (h ▸ rfl)), hvA⟩, hvC⟩
          rw [hEq]
      have hdiff_eq : A' \ T = (A \ T).erase a := by
        ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hva, hvA⟩, hvT⟩
          · exact (hvT hbT).elim
          · exact ⟨hva, hvA, hvT⟩
        · rintro ⟨hva, hvA, hvT⟩; exact ⟨Or.inr ⟨hva, hvA⟩, hvT⟩
      refine ih A' ?_ hA'_mem hA'_cnt
      rw [hdiff_eq, Finset.card_erase_of_mem ha, hd]; omega
  exact haux (S \ T).card S rfl hS hcnt

/-- Derivation predicate on `Module.End k (V → k)` for the hypergraph `L_∞`-algebra `L(G)`. -/
def IsHyperDeriv (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleHypergraph V) (D : Module.End k (V → k)) : Prop :=
  ∀ m : ℕ, ∃ Dm : edgeSubmodule k G →ₗ[k] edgeSubmodule k G,
    ∀ x : Fin m → DaniMainkarHypergraph k G,
      (Dm ⟨bracket k G m x, bracket_mem_edgeSubmodule m x⟩).val =
        ∑ r : Fin m, bracket k G m (Function.update x r ⟨D (x r).vert, 0⟩)

/-- A hypergraph `L_∞`-derivation only maps `b` to `a` when `hyperVicinalLE G a b`. -/
lemma isHyperDeriv_mp {k : Type u} [Field k] {V : Type u} [Finite V] [LinearOrder V]
    {G : SimpleHypergraph V} {D : Module.End k (V → k)} (hD : IsHyperDeriv k G D)
    (a b : V) (hnz : D (Pi.single b 1) a ≠ 0) : hyperVicinalLE G a b := by
  let _ := Fintype.ofFinite V
  classical
  by_cases hab : a = b
  · subst hab; exact hyperVicinalLE_refl G a
  intro S ha hb hmem; by_contra hnb
  let e : G.Edge := ⟨insert a S, by convert hmem⟩
  let m : ℕ := e.val.card
  obtain ⟨Dm, hDm⟩ := hD m
  have ha_rng : a ∈ Set.range (e.val.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self a S
  obtain ⟨ja, hja⟩ := ha_rng
  let x : Fin m → DaniMainkarHypergraph k G := fun i ↦
    if i = ja then vertGen k G b else vertGen k G (e.val.orderEmbOfFin rfl i)
  have hbr0 : bracket k G m x = 0 := by
    ext v
    · rfl
    · by_cases hv : v.val.card = m
      · rw [bracket_edge_of_card_eq m x v hv]
        have hnot : ¬(v.val ⊆ insert b S) := fun hsub ↦ hnb <| by
          have hcard : (insert b S).card = m := by
            rw [Finset.card_insert_of_notMem hb]
            have := Finset.card_insert_of_notMem ha; change e.val.card = _ at this; omega
          have hEq : v.val = insert b S := Finset.eq_of_subset_of_card_le hsub (by rw [hv, hcard])
          have : v.val ∈ G.edges := v.property
          rw [hEq] at this; convert this
        obtain ⟨w, hwv, hwn⟩ := Finset.not_subset.mp hnot
        have hw_rng : w ∈ Set.range (v.val.orderEmbOfFin hv) := by
          rw [Finset.range_orderEmbOfFin]; exact hwv
        obtain ⟨j, hj⟩ := hw_rng
        refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
        simp only [x]
        by_cases hi : i = ja
        · rw [ite_eq_left hi, vertGen_vert, ite_eq_right]
          intro heq; exact hwn (by rw [← hj, heq]; exact Finset.mem_insert_self b S)
        · rw [ite_eq_right hi, vertGen_vert, ite_eq_right]
          intro heq; apply hwn; rw [← hj, heq]
          have hmem' := Finset.orderEmbOfFin_mem e.val rfl i
          rcases Finset.mem_insert.mp hmem' with h1 | h2
          · exact (hi ((e.val.orderEmbOfFin rfl).injective (h1.trans hja.symm))).elim
          · exact Finset.mem_insert_of_mem h2
      · exact bracket_edge_of_card_ne m x v hv
  have h0 := congrArg (fun z : DaniMainkarHypergraph k G ↦ z.edge e) (hDm x)
  have hlhs : (Dm ⟨bracket k G m x, bracket_mem_edgeSubmodule m x⟩).val.edge e = 0 := by
    have : (⟨bracket k G m x, bracket_mem_edgeSubmodule m x⟩ : edgeSubmodule k G) = 0 :=
      Subtype.ext hbr0
    rw [this, map_zero]; rfl
  rw [hlhs, sum_edge, Finset.sum_apply] at h0
  rw [Finset.sum_eq_single ja] at h0
  · rw [bracket_edge_of_card_eq m _ e rfl] at h0
    let row : Fin m → k := fun q ↦ D (Pi.single b 1) (e.val.orderEmbOfFin rfl q)
    have hmat : Matrix.of (fun i q : Fin m ↦
        (Function.update x ja ⟨D (x ja).vert, 0⟩ i).vert (e.val.orderEmbOfFin rfl q)) =
        Matrix.updateRow (1 : Matrix (Fin m) (Fin m) k) ja row := by
      ext i q; simp only [Matrix.of_apply]
      by_cases hi : i = ja
      · subst hi
        have hxv : (x i).vert = Pi.single b 1 := by
          ext w; simp [x, Pi.single_apply]
        rw [Function.update_self, hxv, Matrix.updateRow_self]
      · rw [Function.update_of_ne hi, Matrix.updateRow_ne hi, Matrix.one_apply]
        have hxne : x i = vertGen k G (e.val.orderEmbOfFin rfl i) := by
          dsimp only [x]; exact ite_eq_right hi
        rw [hxne, vertGen_vert]
        by_cases hiq : i = q
        · subst hiq; simp
        · rw [ite_eq_right hiq, ite_eq_right]
          exact fun heq ↦ hiq ((e.val.orderEmbOfFin rfl).injective heq.symm)
    change 0 = (Matrix.of fun i q : Fin m ↦
      (Function.update x ja ⟨D (x ja).vert, 0⟩ i).vert (e.val.orderEmbOfFin rfl q)).det at h0
    rw [hmat, show (Matrix.updateRow (1 : Matrix (Fin m) (Fin m) k) ja row).det = row ja by
      rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
      · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
        rw [Finset.prod_eq_single ja]
        · simp [Matrix.updateRow_self]
        · intro i _ hi; simp [Matrix.updateRow_ne hi]
        · intro h; exact absurd (Finset.mem_univ ja) h
      · intro π _ hne
        have ⟨i, hi_ja, hi_fix⟩ : ∃ i : Fin m, π i ≠ ja ∧ π i ≠ i := by
          have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, π i₀ ≠ i₀ := by
            by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
          by_cases hpi₀ : π i₀ = ja
          · exact ⟨ja, fun h ↦ hi₀ (by
              have : i₀ = ja := π.injective (hpi₀.trans h.symm)
              rw [this, h]), fun h ↦ hi₀ (by
              have : i₀ = ja := π.injective (hpi₀.trans h.symm)
              rw [this, h])⟩
          · exact ⟨i₀, hpi₀, hi₀⟩
        have hzero_entry : Matrix.updateRow (1 : Matrix (Fin m) (Fin m) k) ja row (π i) i = 0 := by
          rw [Matrix.updateRow_ne hi_ja, Matrix.one_apply, ite_eq_right hi_fix]
        have hprod : ∏ r : Fin m, Matrix.updateRow (1 : Matrix (Fin m) (Fin m) k) ja row (π r) r =
            0 :=
          Finset.prod_eq_zero (f := fun r ↦
            Matrix.updateRow (1 : Matrix (Fin m) (Fin m) k) ja row (π r) r)
            (Finset.mem_univ i) hzero_entry
        rw [hprod, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h] at h0
    have hrowja : row ja = D (Pi.single b 1) a := by simp [row, hja]
    rw [hrowja] at h0
    exact hnz h0.symm
  · intro r _ hr
    rw [bracket_edge_of_card_eq m _ e rfl]
    refine Matrix.det_eq_zero_of_row_eq_zero ja fun q ↦ ?_
    simp only [Function.update_of_ne hr.symm, x, ↓reduceIte, vertGen_vert]
    refine ite_eq_right fun heq ↦ ?_
    have hmb : b ∈ e.val := heq ▸ Finset.orderEmbOfFin_mem e.val rfl q
    rcases Finset.mem_insert.mp hmb with hba | hbS
    · exact hab hba.symm
    · exact hb hbS
  · intro h; exact absurd (Finset.mem_univ ja) h

/-- Matrix determinant helper: swapping two equal rows of `updateRow` cancels in pairs. -/
private lemma det_deriv_dup_zero {k : Type u} [Field k] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) k) (D : Fin m → Fin m → k) (i j : Fin m)
    (hij : i ≠ j) (hrow : M i = M j) (hdrow : D i = D j) :
    ∑ r : Fin m, (Matrix.updateRow M r (D r)).det = 0 := by
  have hother : ∀ r : Fin m, r ≠ i → r ≠ j → (Matrix.updateRow M r (D r)).det = 0 :=
    fun r hri hrj ↦ Matrix.det_zero_of_row_eq hij (by
      rw [Matrix.updateRow_ne hri.symm, Matrix.updateRow_ne hrj.symm, hrow])
  rw [show (Finset.univ : Finset (Fin m)).sum (fun r ↦ (Matrix.updateRow M r (D r)).det) =
      (Matrix.updateRow M i (D i)).det + (Matrix.updateRow M j (D j)).det by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j})
      (fun r _ hr ↦ hother r (fun h ↦ hr (by simp [h])) (fun h ↦ hr (by simp [h]))),
      Finset.sum_pair hij]]
  have hswap : (Matrix.updateRow M i (D i)).submatrix (Equiv.swap i j) id =
      Matrix.updateRow M j (D j) := by
    ext p q; simp only [Matrix.submatrix_apply, id_eq]
    by_cases hp1 : p = i
    · subst hp1
      rw [Equiv.swap_apply_left, Matrix.updateRow_ne hij.symm, Matrix.updateRow_ne hij, ← hrow]
    · by_cases hp2 : p = j
      · subst hp2
        rw [Equiv.swap_apply_right, Matrix.updateRow_self, Matrix.updateRow_self, hdrow]
      · rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2, Matrix.updateRow_ne hp1, Matrix.updateRow_ne hp2]
  have hdet := Matrix.det_permute (Equiv.swap i j) (Matrix.updateRow M i (D i))
  rw [Equiv.Perm.sign_swap hij] at hdet
  have hswap' : (Matrix.updateRow M j (D j)).det = -(Matrix.updateRow M i (D i)).det := by
    rw [← hswap]; simpa using hdet
  rw [hswap', add_neg_cancel]

/-- Right-hand side of the derivation identity, as a function of the vertex coordinates. -/
private noncomputable def derivRhs (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleHypergraph V) (D : Module.End k (V → k)) (m : ℕ) (x : Fin m → V → k) :
    DaniMainkarHypergraph k G :=
  ∑ r : Fin m, bracket k G m
    (Function.update (fun i ↦ (⟨x i, 0⟩ : DaniMainkarHypergraph k G)) r ⟨D (x r), 0⟩)

/-- `derivRhs` vanishes on an injective vertex tuple whose image is not a hyperedge. -/
private lemma derivRhs_nonEdge {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleHypergraph V} {D : Module.End k (V → k)}
    (hvic : ∀ a b : V, D (Pi.single b 1) a ≠ 0 → hyperVicinalLE G a b) {m : ℕ}
    (u : Fin m → V) (hu : Function.Injective u) (hnon : Finset.univ.image u ∉ G.edges) :
    derivRhs k G D m (fun i ↦ Pi.single (u i) 1) = 0 := by
  unfold derivRhs
  ext e
  · rw [sum_vert]; simp
  · rw [sum_edge, Finset.sum_apply]
    by_cases he : e.val.card = m
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [bracket_edge_of_card_eq m _ e he]
      let T := Finset.univ.image u
      have hTcard : T.card = m := by rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
      let S := T.erase (u r)
      have hScard : S.card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem u (Finset.mem_univ r)), hTcard]
      by_cases hsub : S ⊆ e.val
      · have hcard_diff : (e.val \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, he, hScard]
          have : 1 ≤ m := by
            have := Finset.card_pos.mpr (G.nonempty_of_mem e.val e.property); omega
          omega
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_diff
        have ha_mem : a ∈ e.val \ S := by rw [ha_eq]; simp
        obtain ⟨hae, haS⟩ := Finset.mem_sdiff.mp ha_mem
        have he_eq : e.val = insert a S := by
          ext w; by_cases hw : w ∈ S
          · simp [hw, hsub hw]
          · simp only [Finset.mem_insert, hw, or_false]
            constructor
            · intro hwe; exact Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨hwe, hw⟩)
            · rintro rfl; exact hae
        have ha_rng : a ∈ Set.range (e.val.orderEmbOfFin he) := by
          rw [Finset.range_orderEmbOfFin]; exact hae
        obtain ⟨ja, hja⟩ := ha_rng
        refine Matrix.det_eq_zero_of_column_eq_zero ja fun i ↦ ?_
        simp only
        by_cases hi : i = r
        · subst hi; rw [Function.update_self, hja]
          by_contra hnz
          have hT_mem : T ∈ G.edges := by
            have hT_eq : T = insert (u i) S :=
              (Finset.insert_erase (Finset.mem_image_of_mem u (Finset.mem_univ i))).symm
            rw [hT_eq]
            convert hvic a (u i) hnz S haS
              (Finset.notMem_erase (u i) T) (by
                have h := e.property; rw [he_eq] at h; convert h)
          exact hnon hT_mem
        · rw [Function.update_of_ne hi, hja]
          change Pi.single (M := fun _ : V ↦ k) (u i) 1 a = 0
          rw [Pi.single_eq_of_ne]
          intro heq; exact haS (Finset.mem_erase.mpr
            ⟨fun h ↦ hi (hu (heq.symm.trans h)),
              heq ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)⟩)
      · obtain ⟨s, hsS, hse⟩ := Finset.not_subset.mp hsub
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hsS)
        have hir : i ≠ r := fun h ↦ (Finset.mem_erase.mp hsS).1 (hi ▸ h ▸ rfl)
        refine Matrix.det_eq_zero_of_row_eq_zero i fun q ↦ ?_
        simp only [Function.update_of_ne hir]
        change Pi.single (M := fun _ : V ↦ k) (u i) 1 (e.val.orderEmbOfFin he q) = 0
        rw [Pi.single_eq_of_ne]
        exact fun heq ↦ hse (by rw [← hi, ← heq]; exact Finset.orderEmbOfFin_mem e.val he q)
    · exact Finset.sum_eq_zero fun r _ ↦ bracket_edge_of_card_ne m _ e he

/-- `derivRhs` vanishes on a vertex tuple with a repeated vertex. -/
private lemma derivRhs_of_dup {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleHypergraph V} (D : Module.End k (V → k)) {m : ℕ} (u : Fin m → V) {i j : Fin m}
    (hij : i ≠ j) (huij : u i = u j) : derivRhs k G D m (fun i ↦ Pi.single (u i) 1) = 0 := by
  unfold derivRhs
  ext e
  · rw [sum_vert]; simp
  · rw [sum_edge, Finset.sum_apply]
    by_cases he : e.val.card = m
    · simp_rw [bracket_edge_of_card_eq m _ e he]
      let M : Matrix (Fin m) (Fin m) k := Matrix.of fun p q ↦
        (Pi.single (u p) (1 : k) : V → k) (e.val.orderEmbOfFin he q)
      let Dv : Fin m → Fin m → k := fun p q ↦
        D (Pi.single (u p) 1) (e.val.orderEmbOfFin he q)
      have hM : ∀ r : Fin m, Matrix.of (fun p q : Fin m ↦
          (Function.update (fun i ↦ (⟨Pi.single (u i) 1, 0⟩ : DaniMainkarHypergraph k G)) r
            ⟨D (Pi.single (u r) 1), 0⟩ p).vert (e.val.orderEmbOfFin he q)) =
          Matrix.updateRow M r (Dv r) := fun r ↦ by
        ext p q; simp only [Matrix.of_apply]
        by_cases hp : p = r
        · subst hp; rw [Function.update_self, Matrix.updateRow_self]
        · rw [Function.update_of_ne hp, Matrix.updateRow_ne hp]; rfl
      change ∑ r : Fin m, (Matrix.of fun p q : Fin m ↦
        (Function.update (fun i ↦ (⟨Pi.single (u i) 1, 0⟩ : DaniMainkarHypergraph k G)) r
          ⟨D (Pi.single (u r) 1), 0⟩ p).vert (e.val.orderEmbOfFin he q)).det = 0
      simp_rw [hM]
      exact det_deriv_dup_zero M Dv i j hij
        (funext fun q ↦ by simp [M, huij]) (funext fun q ↦ by simp [Dv, huij])
    · exact Finset.sum_eq_zero fun r _ ↦ bracket_edge_of_card_ne m _ e he

/-- Converse of `isHyperDeriv_mp`: an endomorphism supported on vicinal pairs is a derivation. -/
private lemma isHyperDeriv_mpr {k : Type u} [Field k] {V : Type u} [Finite V] [LinearOrder V]
    {G : SimpleHypergraph V} {D : Module.End k (V → k)}
    (hvic : ∀ a b : V, D (Pi.single b 1) a ≠ 0 → hyperVicinalLE G a b) :
    IsHyperDeriv k G D := by
  let _ := Fintype.ofFinite V
  classical
  intro m
  let rhs := derivRhs k G D m
  let DmFun (z : edgeSubmodule k G) : DaniMainkarHypergraph k G :=
    ∑ e : G.Edge, if h : e.val.card = m then
      z.val.edge e • rhs (fun i ↦ Pi.single (e.val.orderEmbOfFin h i) 1) else 0
  have hDm_vert : ∀ z, (DmFun z).vert = 0 := fun z ↦ by
    ext v; rw [sum_vert, Finset.sum_apply]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs <;> simp [rhs, derivRhs, sum_vert]
  let Dm : edgeSubmodule k G →ₗ[k] edgeSubmodule k G :=
    { toFun := fun z ↦ ⟨DmFun z, hDm_vert z⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        simp only [DmFun, Submodule.coe_add, add_edge, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp [add_smul]
      map_smul' := fun r a ↦ Subtype.ext <| by
        simp only [DmFun, SetLike.val_smul, smul_edge, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp [mul_smul] }
  have hbasis_all : ∀ u : Fin m → V,
      (Dm ⟨bracket k G m (fun i ↦ vertGen k G (u i)), bracket_mem_edgeSubmodule _ _⟩).val =
        rhs (fun i ↦ Pi.single (u i) 1) := fun u ↦ by
    by_cases hu : Function.Injective u
    · let T := Finset.univ.image u
      have hTcard : T.card = m := by rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
      by_cases hT : T ∈ G.edges
      · let e₀ : G.Edge := ⟨T, hT⟩
        have hmem_emb : ∀ i : Fin m, u i ∈ Set.range (e₀.val.orderEmbOfFin hTcard) := fun i ↦ by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem u (Finset.mem_univ i)
        let fπ : Fin m → Fin m := fun i ↦ (hmem_emb i).choose
        have hfπ_spec : ∀ i : Fin m, e₀.val.orderEmbOfFin hTcard (fπ i) = u i :=
          fun i ↦ (hmem_emb i).choose_spec
        have hfπ_inj : Function.Injective fπ := fun i j h ↦
          hu (by rw [← hfπ_spec i, ← hfπ_spec j, h])
        let π : Equiv.Perm (Fin m) := Equiv.ofBijective fπ
          ((Fintype.bijective_iff_injective_and_card fπ).mpr ⟨hfπ_inj, rfl⟩)
        have hbr_eq : bracket k G m (fun i ↦ vertGen k G (u i)) =
            ((Equiv.Perm.sign π : ℤ) : k) • edgeGen k G e₀ := by
          have h1 : (fun i : Fin m ↦ vertGen k G (u i)) =
              (fun j : Fin m ↦ vertGen k G (e₀.val.orderEmbOfFin hTcard j)) ∘ π := by
            funext i; exact congrArg (vertGen k G) (hfπ_spec i).symm
          rw [h1, (bracket k G m).map_perm, bracket_vertGen_orderEmb e₀ hTcard]
          rw [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
        have hlhs : (Dm ⟨bracket k G m (fun i ↦ vertGen k G (u i)),
            bracket_mem_edgeSubmodule _ _⟩).val =
            ((Equiv.Perm.sign π : ℤ) : k) •
              rhs (fun i ↦ Pi.single (e₀.val.orderEmbOfFin hTcard i) 1) := by
          change DmFun _ = _
          simp only [DmFun, hbr_eq, smul_edge, Pi.smul_apply, smul_eq_mul, edgeGen_edge]
          rw [Finset.sum_eq_single e₀ (fun e' _ _ ↦ by split_ifs <;> simp)
            (fun h ↦ absurd (Finset.mem_univ e₀) h)]
          have hcond : (e₀.val.card = m) := hTcard
          rw [dite_eq_left hcond]
          simp only [↓reduceIte, mul_one]
        rw [hlhs]
        symm
        let v0 : Fin m → V → k := fun j ↦ Pi.single (e₀.val.orderEmbOfFin hTcard j) 1
        have hsum_perm : rhs (fun i ↦ Pi.single (u i) 1) =
            ∑ r : Fin m, bracket k G m ((Function.update (fun j ↦ (⟨v0 j, 0⟩ :
              DaniMainkarHypergraph k G)) (π r) ⟨D (v0 (π r)), 0⟩) ∘ π) := by
          dsimp only [rhs, derivRhs]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1; funext i
          by_cases hi : i = r
          · subst hi; simp [v0, π, hfπ_spec]
          · dsimp only [Function.comp_apply]
            rw [Function.update_of_ne hi, Function.update_of_ne (π.injective.ne hi)]
            simp [v0, π, hfπ_spec]
        rw [hsum_perm]
        have hstep_perm : ∀ r : Fin m,
            bracket k G m ((Function.update (fun j ↦ (⟨v0 j, 0⟩ :
              DaniMainkarHypergraph k G)) (π r) ⟨D (v0 (π r)), 0⟩) ∘ π) =
            ((Equiv.Perm.sign π : ℤ) : k) • bracket k G m
              (Function.update (fun j ↦ (⟨v0 j, 0⟩ :
                DaniMainkarHypergraph k G)) (π r) ⟨D (v0 (π r)), 0⟩) := fun r ↦ by
          rw [(bracket k G m).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul k]
        calc ∑ r : Fin m, bracket k G m ((Function.update (fun j ↦ (⟨v0 j, 0⟩ :
                DaniMainkarHypergraph k G)) (π r) ⟨D (v0 (π r)), 0⟩) ∘ π)
            = ∑ r : Fin m, ((Equiv.Perm.sign π : ℤ) : k) • bracket k G m
                (Function.update (fun j ↦ (⟨v0 j, 0⟩ :
                  DaniMainkarHypergraph k G)) (π r) ⟨D (v0 (π r)), 0⟩) :=
              Finset.sum_congr rfl fun r _ ↦ hstep_perm r
          _ = ((Equiv.Perm.sign π : ℤ) : k) • ∑ r : Fin m, bracket k G m
                (Function.update (fun j ↦ (⟨v0 j, 0⟩ :
                  DaniMainkarHypergraph k G)) (π r) ⟨D (v0 (π r)), 0⟩) :=
              (Finset.smul_sum).symm
          _ = ((Equiv.Perm.sign π : ℤ) : k) • rhs v0 := by
              congr 1; exact Equiv.sum_comp π fun s ↦ bracket k G m
                (Function.update (fun j ↦ (⟨v0 j, 0⟩ :
                  DaniMainkarHypergraph k G)) s ⟨D (v0 s), 0⟩)
      · have hbr0 : bracket k G m (fun i ↦ vertGen k G (u i)) = 0 := by
          ext e
          · rfl
          · by_cases he : e.val.card = m
            · rw [bracket_edge_of_card_eq m _ e he]
              have hnot : ¬(e.val ⊆ T) := fun hsub ↦
                hT (Finset.eq_of_subset_of_card_le hsub (by rw [he, hTcard]) ▸ e.property)
              obtain ⟨w, hwe, hwnT⟩ := Finset.not_subset.mp hnot
              have hw_rng : w ∈ Set.range (e.val.orderEmbOfFin he) := by
                rw [Finset.range_orderEmbOfFin]; exact hwe
              obtain ⟨j, hj⟩ := hw_rng
              refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
              simp only [vertGen_vert]
              exact ite_eq_right fun heq ↦
                hwnT (by rw [← hj, heq]; exact Finset.mem_image_of_mem u (Finset.mem_univ i))
            · exact bracket_edge_of_card_ne m _ e he
        have : (⟨bracket k G m (fun i ↦ vertGen k G (u i)),
            bracket_mem_edgeSubmodule _ _⟩ : edgeSubmodule k G) = 0 := Subtype.ext hbr0
        rw [this, map_zero]; exact (derivRhs_nonEdge hvic u hu hT).symm
    · obtain ⟨i, j, huij, hij⟩ := Function.not_injective_iff.mp hu
      have : (⟨bracket k G m (fun r ↦ vertGen k G (u r)),
          bracket_mem_edgeSubmodule _ _⟩ : edgeSubmodule k G) = 0 :=
        Subtype.ext ((bracket k G m).map_eq_zero_of_eq _ (congrArg (vertGen k G) huij) hij)
      rw [this, map_zero]; exact (derivRhs_of_dup D u hij huij).symm
  refine ⟨Dm, fun x ↦ ?_⟩
  -- Both sides are multilinear in the vertex coordinates and agree on basis vectors.
  have hbr_vert : ∀ y : Fin m → DaniMainkarHypergraph k G,
      bracket k G m y = bracket k G m (fun i ↦ ⟨(y i).vert, 0⟩) := fun y ↦ by
    ext e
    · rfl
    · by_cases he : e.val.card = m
      · rw [bracket_edge_of_card_eq m _ e he, bracket_edge_of_card_eq m _ e he]
      · rw [bracket_edge_of_card_ne m _ e he, bracket_edge_of_card_ne m _ e he]
  let ι : (V → k) →ₗ[k] DaniMainkarHypergraph k G :=
    { toFun := fun v ↦ ⟨v, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let B := (bracket k G m).toMultilinearMap
  let R : (Π _ : Fin m, V → k) →ₘₗ[k] DaniMainkarHypergraph k G :=
    ∑ r : Fin m, B.compLinearMap fun i ↦ if i = r then ι ∘ₗ D else ι
  let L : (Π _ : Fin m, V → k) →ₘₗ[k] DaniMainkarHypergraph k G :=
    ((edgeSubmodule k G).subtype ∘ₗ Dm).compMultilinearMap
      ((B.compLinearMap fun _ ↦ ι).codRestrict _ fun _ ↦ bracket_mem_edgeSubmodule _ _)
  have hR : ∀ y, R y = rhs y := fun y ↦ by
    simp only [R, rhs, derivRhs, sum_apply, MultilinearMap.compLinearMap_apply]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg B (funext fun j ↦ ?_)
    by_cases hj : j = r
    · subst hj; simp [ι]
    · simp [hj, ι]
  have hLR : L = R := Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun k V) fun u ↦ by
    have hv : ∀ v, ι (Pi.single v 1) = vertGen k G v := fun v ↦ by
      ext w
      · simp [ι, Pi.single_apply]
      · rfl
    simp only [Pi.basisFun_apply]
    rw [hR, ← hbasis_all u]
    change (Dm ⟨B fun i ↦ ι (Pi.single (u i) 1), bracket_mem_edgeSubmodule _ _⟩).val = _
    simp only [B, AlternatingMap.coe_multilinearMap, hv]
  have hfin : L (fun i ↦ (x i).vert) = rhs (fun i ↦ (x i).vert) := by rw [hLR, hR]
  have hsub_eq : (⟨bracket k G m x, bracket_mem_edgeSubmodule m x⟩ : edgeSubmodule k G) =
      ⟨bracket k G m (fun i ↦ ⟨(x i).vert, 0⟩), bracket_mem_edgeSubmodule m _⟩ :=
    Subtype.ext (hbr_vert x)
  rw [hsub_eq]
  refine hfin.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [hbr_vert (Function.update x r ⟨D (x r).vert, 0⟩)]
  congr 1; funext j; by_cases hj : j = r <;> simp [hj]

/-- Characterization of hypergraph `L_∞`-derivations via `hyperVicinalLE`. -/
lemma isHyperDeriv_iff (k : Type u) [Field k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleHypergraph V) (D : Module.End k (V → k)) :
    IsHyperDeriv k G D ↔ ∀ a b : V, D (Pi.single b 1) a ≠ 0 → hyperVicinalLE G a b :=
  ⟨isHyperDeriv_mp, isHyperDeriv_mpr⟩

/-- The `L_∞`-derivation subalgebra of `Module.End k (V → k)`. -/
def hyperDerivAlg (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleHypergraph V) : Subalgebra k (Module.End k (V → k)) where
  carrier := { D | IsHyperDeriv k G D }
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change IsHyperDeriv k G D₁ at h₁; change IsHyperDeriv k G D₂ at h₂
    change IsHyperDeriv k G (D₁ * D₂); rw [isHyperDeriv_iff] at h₁ h₂ ⊢
    intro a b hnz
    have hex : ∃ c : V, D₁ (Pi.single c 1) a ≠ 0 ∧ D₂ (Pi.single b 1) c ≠ 0 := by
      by_contra h; push Not at h; apply hnz
      have hdec : D₂ (Pi.single b 1) = ∑ c : V, D₂ (Pi.single b 1) c • Pi.single c (1 : k) := by
        ext v; simp [Pi.single_apply]
      change D₁ (D₂ (Pi.single b 1)) a = 0
      rw [hdec, map_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases h1 : D₁ (Pi.single c 1) a = 0
        · rw [h1, mul_zero]
        · rw [h c h1, zero_mul]
    obtain ⟨c, hc1, hc2⟩ := hex
    exact hyperVicinalLE_trans G (h₁ a c hc1) (h₂ c b hc2)
  one_mem' := (isHyperDeriv_iff k G 1).mpr fun a b hnz ↦ by
    have : a = b := by by_contra h; exact hnz (by simp [h])
    subst this; exact hyperVicinalLE_refl G a
  add_mem' {D₁ D₂} h₁ h₂ := by
    change IsHyperDeriv k G D₁ at h₁; change IsHyperDeriv k G D₂ at h₂
    change IsHyperDeriv k G (D₁ + D₂); rw [isHyperDeriv_iff] at h₁ h₂ ⊢
    intro a b hnz
    by_cases h : D₁ (Pi.single b 1) a ≠ 0
    · exact h₁ a b h
    · push Not at h; exact h₂ a b fun h0 ↦ hnz (by simp [h, h0])
  zero_mem' := (isHyperDeriv_iff k G 0).mpr fun _ _ h ↦ absurd rfl h
  algebraMap_mem' r := (isHyperDeriv_iff k G (algebraMap k _ r)).mpr fun a b hnz ↦ by
    have : a = b := by
      by_contra h; apply hnz
      change r * (Pi.single b (1 : k) : V → k) a = 0; simp [h]
    subst this; exact hyperVicinalLE_refl G a

/-- Fiber (twin class block) of vertices belonging to `C`. -/
abbrev HyperTwinBlk {V : Type u} (G : SimpleHypergraph V) (C : HyperTwinClass G) :=
  { v : V // Quotient.mk (hyperTwinSetoid G) v = C }

/-- Product of endomorphism algebras over all hypergraph twin classes of `G`. -/
abbrev HyperBlockAlg (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V) :=
  ∀ C : HyperTwinClass G, Module.End k (HyperTwinBlk G C → k)

/-- Coordinate projection of `V → k` onto the twin class `C`. -/
noncomputable def mkHyperTwinProj (k : Type u) [Field k] {V : Type u}
    (G : SimpleHypergraph V) (C : HyperTwinClass G) : Module.End k (V → k) := by
  classical
  exact { toFun := fun x a ↦ if Quotient.mk (hyperTwinSetoid G) a = C then x a else 0
          map_add' := fun _ _ ↦ funext fun a ↦ by
            by_cases h : Quotient.mk (hyperTwinSetoid G) a = C <;> simp [h]
          map_smul' := fun _ _ ↦ funext fun a ↦ by
            by_cases h : Quotient.mk (hyperTwinSetoid G) a = C <;> simp [h] }

/-- `mkHyperTwinProj k G C` is a hypergraph derivation. -/
lemma mkHyperTwinProj_mem (k : Type u) [Field k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleHypergraph V) (C : HyperTwinClass G) :
    IsHyperDeriv k G (mkHyperTwinProj k G C) := by
  classical
  refine (isHyperDeriv_iff k G _).mpr fun a b hnz ↦ ?_
  have hab : a = b := by
    by_contra h; exact hnz (by dsimp [mkHyperTwinProj]; split_ifs <;> simp [h])
  subst hab; exact hyperVicinalLE_refl G a

/-- Algebra homomorphism projecting `hyperDerivAlg k G` onto diagonal twin-class blocks. -/
noncomputable def hyperBlockProj (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleHypergraph V) : hyperDerivAlg k G →ₐ[k] HyperBlockAlg k G := by
  classical
  refine
    { toFun := fun D C ↦
        { toFun := fun v a ↦
            D.val (fun x ↦ if hx : Quotient.mk (hyperTwinSetoid G) x = C then v ⟨x, hx⟩
              else 0) a.val
          map_add' := fun u v ↦ by
            ext a
            have : (fun x ↦ if hx : Quotient.mk (hyperTwinSetoid G) x = C then (u + v) ⟨x, hx⟩
                else 0) =
              (fun x ↦ if hx : Quotient.mk (hyperTwinSetoid G) x = C then u ⟨x, hx⟩ else 0) +
              (fun x ↦ if hx : Quotient.mk (hyperTwinSetoid G) x = C then v ⟨x, hx⟩ else 0) :=
              funext fun x ↦ by by_cases h : Quotient.mk (hyperTwinSetoid G) x = C <;> simp [h]
            rw [this, map_add]; rfl
          map_smul' := fun r v ↦ by
            ext a
            have : (fun x ↦ if hx : Quotient.mk (hyperTwinSetoid G) x = C then (r • v) ⟨x, hx⟩
                else 0) =
              r • (fun x ↦ if hx : Quotient.mk (hyperTwinSetoid G) x = C then v ⟨x, hx⟩ else 0) :=
              funext fun x ↦ by by_cases h : Quotient.mk (hyperTwinSetoid G) x = C <;> simp [h]
            rw [this, map_smul]; rfl }
      map_one' := funext fun C ↦ LinearMap.ext fun v ↦ funext fun a ↦ by
        change (if ha : Quotient.mk (hyperTwinSetoid G) a.val = C then v ⟨a.val, ha⟩ else 0) = v a
        simp [a.property]
      map_mul' := fun D₁ D₂ ↦ funext fun C ↦ LinearMap.ext fun v ↦ funext fun a ↦ by
        let w := D₂.val (fun x ↦ if hx : Quotient.mk (hyperTwinSetoid G) x = C then v ⟨x, hx⟩
          else 0)
        have hdec : ∀ u : V → k, D₁.val u a.val =
            ∑ b : V, u b * D₁.val (Pi.single b 1) a.val := fun u ↦ by
          have hu : u = ∑ b : V, u b • Pi.single b (1 : k) := by ext x; simp [Pi.single_apply]
          conv_lhs => rw [hu]
          rw [map_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
        change D₁.val w a.val =
          D₁.val (fun y ↦ if hy : Quotient.mk (hyperTwinSetoid G) y = C then w y else 0) a.val
        rw [hdec w, hdec]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : Quotient.mk (hyperTwinSetoid G) b = C
        · simp [hb]
        · simp only [hb, ↓reduceDIte, zero_mul]
          by_cases h1 : D₁.val (Pi.single b 1) a.val = 0
          · rw [h1, mul_zero]
          · have hle1 : C ≤ Quotient.mk (hyperTwinSetoid G) b := by
              rw [← a.property]; exact isHyperDeriv_mp D₁.property a.val b h1
            have hwb : w b = 0 := by
              have hdec2 : w b = ∑ c : V,
                  (if hc : Quotient.mk (hyperTwinSetoid G) c = C then v ⟨c, hc⟩ else 0) *
                  D₂.val (Pi.single c 1) b := by
                have h := congrArg (fun g ↦ g b) (show D₂.val (∑ c : V,
                    (if hc : Quotient.mk (hyperTwinSetoid G) c = C then v ⟨c, hc⟩ else 0) •
                    Pi.single c (1 : k)) = w from by
                  congr 1; funext x; rw [Finset.sum_apply, Finset.sum_eq_single x]
                  · split_ifs <;> simp
                  · intro c _ hne; simp [hne.symm]
                  · intro hx; exact absurd (Finset.mem_univ x) hx)
                rw [← h, map_sum, Finset.sum_apply]
                exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
              rw [hdec2]; refine Finset.sum_eq_zero fun c _ ↦ ?_
              by_cases hc : Quotient.mk (hyperTwinSetoid G) c = C
              · by_cases h2 : D₂.val (Pi.single c 1) b = 0
                · rw [h2, mul_zero]
                · have hle2 : Quotient.mk (hyperTwinSetoid G) b ≤ C := by
                    rw [← hc]; exact isHyperDeriv_mp D₂.property b c h2
                  exact absurd (le_antisymm hle2 hle1) hb
              · simp [hc]
            rw [hwb, zero_mul]
      map_zero' := by ext C v a; rfl
      map_add' := fun _ _ ↦ by ext C v a; rfl
      commutes' := fun r ↦ by ext C v a; simp [a.property] }

/-- `hyperBlockProj k G` is surjective onto `HyperBlockAlg k G`. -/
lemma hyperBlockProj_surj (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleHypergraph V) : Function.Surjective (hyperBlockProj k G) := by
  classical
  intro M
  let D : Module.End k (V → k) :=
    { toFun := fun x a ↦ M (Quotient.mk (hyperTwinSetoid G) a) (fun b ↦ x b.val) ⟨a, rfl⟩
      map_add' := fun x y ↦ by
        ext a; change M _ ((fun b ↦ x b.val) + (fun b ↦ y b.val)) _ = _; rw [map_add]; rfl
      map_smul' := fun r x ↦ by
        ext a; change M _ (r • (fun b ↦ x b.val)) _ = _; rw [map_smul]; rfl }
  have hD : IsHyperDeriv k G D := (isHyperDeriv_iff k G D).mpr fun a b hnz ↦ by
    by_cases hcls : Quotient.mk (hyperTwinSetoid G) b = Quotient.mk (hyperTwinSetoid G) a
    · exact (Quotient.exact hcls).2
    · exfalso; apply hnz
      have h0 : (fun c : HyperTwinBlk G (Quotient.mk (hyperTwinSetoid G) a) ↦
          (Pi.single b (1 : k) : V → k) c.val) = 0 := by
        ext ⟨c, hc⟩; simp [show c ≠ b from fun h ↦ hcls (h ▸ hc)]
      change M _ _ _ = 0; rw [h0, map_zero]; rfl
  refine ⟨⟨D, hD⟩, funext fun C ↦ LinearMap.ext fun v ↦ funext fun ⟨a, ha⟩ ↦ ?_⟩
  subst ha
  have harg : (fun b : HyperTwinBlk G (Quotient.mk (hyperTwinSetoid G) a) ↦
      if hb : Quotient.mk (hyperTwinSetoid G) b.val = Quotient.mk (hyperTwinSetoid G) a
      then v ⟨b.val, hb⟩ else 0) = v := funext fun ⟨_, hb⟩ ↦ by simp [hb]
  change M _ _ _ = M _ v _
  rw [harg]

/-- The kernel of `hyperBlockProj k G` is the nilpotent radical. -/
lemma hyperBlockProj_ker_iff_nil (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleHypergraph V) (D : hyperDerivAlg k G) :
    hyperBlockProj k G D = 0 ↔ ∀ Y : hyperDerivAlg k G, ∃ m : ℕ, 1 ≤ m ∧ (D * Y) ^ m = 0 := by
  classical
  constructor
  · intro h0 Y
    have hstrict : ∀ a b : V, (D * Y).val (Pi.single b 1) a ≠ 0 →
        Quotient.mk (hyperTwinSetoid G) a < Quotient.mk (hyperTwinSetoid G) b := fun a b hnz ↦ by
      refine lt_of_le_of_ne (isHyperDeriv_mp (D * Y).property a b hnz) fun heq ↦ hnz ?_
      have hblk0 : hyperBlockProj k G (D * Y) = 0 := by rw [map_mul, h0, zero_mul]
      have hval := congrArg (fun M ↦ M (Quotient.mk (hyperTwinSetoid G) b)
        (Pi.single (⟨b, rfl⟩ : HyperTwinBlk G (Quotient.mk (hyperTwinSetoid G) b)) (1 : k))
          ⟨a, heq⟩) hblk0
      have harg : (fun x : V ↦ if hx : Quotient.mk (hyperTwinSetoid G) x =
          Quotient.mk (hyperTwinSetoid G) b then
          (Pi.single (⟨b, rfl⟩ : HyperTwinBlk G (Quotient.mk (hyperTwinSetoid G) b)) (1 : k) :
            HyperTwinBlk G (Quotient.mk (hyperTwinSetoid G) b) → k) ⟨x, hx⟩
          else 0) = (Pi.single b (1 : k) : V → k) := by
        ext x; by_cases hxb : x = b
        · subst hxb; simp
        · split_ifs <;> simp [hxb, Subtype.ext_iff]
      simpa [hyperBlockProj, harg] using hval
    have hpow : ∀ m : ℕ, ∀ a b : V, ((D * Y) ^ m).val (Pi.single b 1) a ≠ 0 →
        m ≤ (Finset.univ.filter (fun C : HyperTwinClass G ↦
            C ≤ Quotient.mk (hyperTwinSetoid G) b)).card -
          (Finset.univ.filter (fun C : HyperTwinClass G ↦
            C ≤ Quotient.mk (hyperTwinSetoid G) a)).card := by
      intro m; induction m with
      | zero => intro _ _ _; omega
      | succ m ih =>
        intro a b hnz
        obtain ⟨c, hc1, hc2⟩ : ∃ c : V, ((D * Y) ^ m).val (Pi.single c 1) a ≠ 0 ∧
            (D * Y).val (Pi.single b 1) c ≠ 0 := by
          by_contra h; push Not at h; apply hnz
          have hdec : (D * Y).val (Pi.single b 1) =
              ∑ c : V, (D * Y).val (Pi.single b 1) c • Pi.single c (1 : k) := by
            ext x; simp [Pi.single_apply]
          change ((D * Y) ^ m).val ((D * Y).val (Pi.single b 1)) a = 0
          rw [hdec, map_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun c _ ↦ by
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
            by_cases h1 : ((D * Y) ^ m).val (Pi.single c 1) a = 0
            · rw [h1, mul_zero]
            · rw [h c h1, zero_mul]
        have hlt := hstrict c b hc2
        have hcard_lt : (Finset.univ.filter (fun C : HyperTwinClass G ↦
            C ≤ Quotient.mk (hyperTwinSetoid G) c)).card <
            (Finset.univ.filter (fun C : HyperTwinClass G ↦
            C ≤ Quotient.mk (hyperTwinSetoid G) b)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                le_trans (Finset.mem_filter.mp hC).2 hlt.le⟩,
             fun heq ↦ by
              have hm : Quotient.mk (hyperTwinSetoid G) b ∈ Finset.univ.filter
                  (fun C : HyperTwinClass G ↦ C ≤ Quotient.mk (hyperTwinSetoid G) c) := by
                rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
              exact not_lt_of_ge (Finset.mem_filter.mp hm).2 hlt⟩)
        have hle_ac : (Finset.univ.filter (fun C : HyperTwinClass G ↦
            C ≤ Quotient.mk (hyperTwinSetoid G) a)).card ≤
            (Finset.univ.filter (fun C : HyperTwinClass G ↦
            C ≤ Quotient.mk (hyperTwinSetoid G) c)).card :=
          Finset.card_le_card fun C hC ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hC).2
              (isHyperDeriv_mp ((D * Y) ^ m).property a c hc1)⟩
        have h1 := ih a c hc1; omega
    refine ⟨Fintype.card (HyperTwinClass G) + 1, by omega, Subtype.ext (LinearMap.ext fun v ↦
      funext fun a ↦ ?_)⟩
    have hv : v = ∑ b : V, v b • Pi.single b (1 : k) := by ext x; simp [Pi.single_apply]
    rw [hv, map_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hz : ((D * Y) ^ (Fintype.card (HyperTwinClass G) + 1)).val (Pi.single b 1) a = 0
      · rw [hz, mul_zero]
      · have hbd := hpow (Fintype.card (HyperTwinClass G) + 1) a b hz
        have hle := Finset.card_le_univ
          (Finset.univ.filter (fun C : HyperTwinClass G ↦ C ≤ Quotient.mk (hyperTwinSetoid G) b))
        omega
  · intro hnil; by_contra hne
    obtain ⟨C, hC⟩ : ∃ C : HyperTwinClass G, hyperBlockProj k G D C ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i, j, hij⟩ : ∃ i j : HyperTwinBlk G C, hyperBlockProj k G D C (Pi.single j 1) i ≠ 0 :=
      by
        by_contra h; push Not at h; apply hC
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        have hv : v = ∑ j, v j • Pi.single j (1 : k) := by ext x; simp [Pi.single_apply]
        rw [hv, map_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, h i j, mul_zero]
    let Eij : Module.End k (HyperTwinBlk G C → k) :=
      { toFun := fun v ↦ v i • Pi.single j 1
        map_add' := fun _ _ ↦ by ext; simp [add_mul]
        map_smul' := fun _ _ ↦ by ext; simp [mul_assoc] }
    obtain ⟨Y, hY⟩ := hyperBlockProj_surj k G (Pi.single C Eij)
    obtain ⟨m, hm1, hm0⟩ := hnil Y
    have hproj0 : (hyperBlockProj k G D * hyperBlockProj k G Y) ^ m = 0 := by
      rw [← map_mul, ← map_pow, hm0, map_zero]
    have hfac : ∀ u : HyperTwinBlk G C → k,
        ((hyperBlockProj k G D * hyperBlockProj k G Y) C u) i =
          u i * hyperBlockProj k G D C (Pi.single j 1) i := fun u ↦ by
      rw [Pi.mul_apply, hY, Pi.single_eq_same]
      dsimp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Eij, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (((hyperBlockProj k G D * hyperBlockProj k G Y) ^ n) C (Pi.single i 1)) i =
          (hyperBlockProj k G D C (Pi.single j 1) i) ^ n := fun n hn ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      induction r with
      | zero => simpa [pow_one] using hfac (Pi.single i 1)
      | succ r ih =>
        rw [show ((hyperBlockProj k G D * hyperBlockProj k G Y) ^ (r + 1 + 1)) C =
            (hyperBlockProj k G D * hyperBlockProj k G Y) C *
              ((hyperBlockProj k G D * hyperBlockProj k G Y) ^ (r + 1)) C from by
          rw [← Pi.mul_apply, ← pow_succ']]
        change ((hyperBlockProj k G D * hyperBlockProj k G Y) C
          (((hyperBlockProj k G D * hyperBlockProj k G Y) ^ (r + 1)) C (Pi.single i 1))) i = _
        rw [hfac, ih (Nat.succ_pos r), ← pow_succ]
    have hval := hstep m hm1; rw [hproj0] at hval
    exact pow_ne_zero m hij (by simpa using hval.symm)

end Hypergraph
