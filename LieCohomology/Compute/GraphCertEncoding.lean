/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.GraphCert

/-!
# Encoding equivalence for pure `ℕ`/`ℤ` Dani–Mainkar graph certificates

Relates strictly lexicographically sorted edge lists and generator index lists to `OrderedEdge G`,
`Fin n ⊕ₗ OrderedEdge G`, `CochainIdx`, `subsetMultideg`, and `dmLtCount`.
-/

@[expose] public section

universe u

namespace LieCohomology.Compute

open DaniMainkar DaniMainkar.Literature

/-- Compatibility predicate linking a concrete `SimpleGraph (Fin n)` with its strictly
lexicographically sorted edge list `edges : List (ℕ × ℕ)`. -/
def EdgesMatchGraph {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) : Prop :=
  checkEdges n edges = true ∧
    ∀ u v : Fin n, u < v → (G.Adj u v ↔ (u.val, v.val) ∈ edges)

lemma edgeLt_iff {a b : ℕ × ℕ} :
    edgeLt a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  simp [edgeLt]

lemma edgeLt_trans {a b c : ℕ × ℕ} (h1 : edgeLt a b = true) (h2 : edgeLt b c = true) :
    edgeLt a c = true := by
  rw [edgeLt_iff] at h1 h2 ⊢; omega

lemma edgeLt_asymm {a b : ℕ × ℕ} (h1 : edgeLt a b = true) (h2 : edgeLt b a = true) : False := by
  rw [edgeLt_iff] at h1 h2; omega

lemma checkEdges_bounds {n : ℕ} {edges : List (ℕ × ℕ)} (h : checkEdges n edges = true)
    {e : ℕ × ℕ} (he : e ∈ edges) : e.1 < e.2 ∧ e.2 < n := by
  unfold checkEdges at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  simpa [Bool.and_eq_true] using h.1 e he

lemma checkEdges_pairwise {n : ℕ} {edges : List (ℕ × ℕ)} (h : checkEdges n edges = true) :
    edges.Pairwise (fun a b ↦ edgeLt a b = true) := by
  unfold checkEdges at h
  simp only [Bool.and_eq_true] at h
  have hchain : edges.IsChain (fun a b ↦ edgeLt a b = true) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hmem : (edges[i], edges[i + 1]) ∈ edges.zip edges.tail := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩
    exact List.all_eq_true.mp h.2 _ hmem
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    have hstep : ∀ d (hd : i + d + 1 < edges.length),
        edgeLt edges[i] (edges[i + d + 1]'hd) = true := fun d ↦ by
      induction d with
      | zero => intro _; exact (List.isChain_iff_getElem.mp hchain) i (by omega)
      | succ d ih =>
        intro hd
        exact edgeLt_trans (ih (by omega))
          ((List.isChain_iff_getElem.mp hchain) (i + d + 1) (by omega))
    simpa [show i + (j - i - 1) + 1 = j by omega] using hstep (j - i - 1) (by omega)

lemma checkEdges_nodup {n : ℕ} {edges : List (ℕ × ℕ)} (h : checkEdges n edges = true) :
    edges.Nodup :=
  (checkEdges_pairwise h).imp fun {_ _} hab heq ↦ by
    subst heq; exact edgeLt_asymm hab hab

/-- Canonical equivalence `Fin edges.length ≃ OrderedEdge G` induced by `EdgesMatchGraph`,
strictly monotone with respect to `orderedEdgeLinearOrder G`. -/
noncomputable def edgeOrderIso {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) : Fin edges.length ≃ OrderedEdge G := by
  let toF (i : Fin edges.length) : OrderedEdge G :=
    let e := edges[i.val]
    let hb := checkEdges_bounds h.1 (List.getElem_mem i.isLt)
    let u : Fin n := ⟨e.1, lt_trans hb.1 hb.2⟩
    let v : Fin n := ⟨e.2, hb.2⟩
    have huv : u < v := hb.1
    ⟨(u, v), huv, (h.2 u v huv).mpr (by simp [u, v, e])⟩
  have hmono : ∀ i j : Fin edges.length, i < j → toLex (toF i).val < toLex (toF j).val :=
    fun i j hij ↦ by
      have hp := List.pairwise_iff_getElem.mp
        (checkEdges_pairwise h.1) i.val j.val i.isLt j.isLt hij
      rw [edgeLt_iff] at hp
      rw [Prod.Lex.lt_iff]
      rcases hp with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Fin.ext h1, h2⟩
  have hinj : Function.Injective toF := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := hmono i j hlt; rw [hij] at hm; exact lt_irrefl _ hm
    · have hm := hmono j i hgt; rw [hij] at hm; exact lt_irrefl _ hm
  have hsurj : Function.Surjective toF := fun e ↦ by
    have hmem : (e.val.1.val, e.val.2.val) ∈ edges :=
      (h.2 e.val.1 e.val.2 e.property.1).mp e.property.2
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨i, hi⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Fin.ext (congrArg Prod.fst heq)
    · exact Fin.ext (congrArg Prod.snd heq)
  let eqv := Equiv.ofBijective toF ⟨hinj, hsurj⟩
  exact ⟨toF, eqv.symm, eqv.left_inv, eqv.right_inv⟩

lemma edgeOrderIso_apply_val {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (i : Fin edges.length) :
    ((edgeOrderIso G edges h i).val.1.val, (edgeOrderIso G edges h i).val.2.val) = edges[i.val] :=
  rfl

lemma edgeOrderIso_strictMono {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) {i j : Fin edges.length} (hij : i < j) :
    toLex (edgeOrderIso G edges h i).val < toLex (edgeOrderIso G edges h j).val := by
  have hp := List.pairwise_iff_getElem.mp
    (checkEdges_pairwise h.1) i.val j.val i.isLt j.isLt hij
  rw [edgeLt_iff] at hp
  rw [Prod.Lex.lt_iff]
  rcases hp with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Fin.ext h1, h2⟩

/-- Canonical equivalence `Fin (n + edges.length) ≃ (Fin n ⊕ₗ OrderedEdge G)`, strictly monotone
with respect to `inferInstance : LinearOrder (Fin n ⊕ₗ OrderedEdge G)`. -/
noncomputable def genOrderIso {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) :
    Fin (n + edges.length) ≃ (Fin n ⊕ₗ OrderedEdge G) := by
  let eo := edgeOrderIso G edges h
  let toF (i : Fin (n + edges.length)) : Fin n ⊕ₗ OrderedEdge G :=
    if hi : i.val < n then
      toLex (Sum.inl ⟨i.val, hi⟩)
    else
      toLex (Sum.inr (eo ⟨i.val - n, by omega⟩))
  let invF (x : Fin n ⊕ₗ OrderedEdge G) : Fin (n + edges.length) :=
    match ofLex x with
    | Sum.inl v => ⟨v.val, by omega⟩
    | Sum.inr e => ⟨n + (eo.symm e).val, by have := (eo.symm e).isLt; omega⟩
  have hli : Function.LeftInverse invF toF := fun i ↦ by
    dsimp only [toF, invF]
    split_ifs with hi
    · rfl
    · apply Fin.ext; simp only [ofLex_toLex, Equiv.symm_apply_apply]; omega
  have hri : Function.RightInverse invF toF := fun x ↦ by
    cases hx : ofLex x with
    | inl v =>
      have : toF (invF x) = toLex (Sum.inl v) := by simp [toF, invF, hx, v.isLt]
      rw [this, ← hx, toLex_ofLex]
    | inr e =>
      have hge : ¬(n + (eo.symm e).val < n) := by omega
      have : toF (invF x) = toLex (Sum.inr e) := by simp [toF, invF, hx, hge]
      rw [this, ← hx, toLex_ofLex]
  exact ⟨toF, invF, hli, hri⟩

lemma genOrderIso_lt_of_lt {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) {i j : Fin (n + edges.length)} (hij : i < j) :
    let lo : LinearOrder (Fin n ⊕ₗ OrderedEdge G) := inferInstance
    @LT.lt _ lo.toLT (genOrderIso G edges h i) (genOrderIso G edges h j) := by
  dsimp only [genOrderIso, Equiv.coe_fn_mk]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte]
    exact Sum.Lex.inl hij
  · simp only [hi, hj, ↓reduceDIte]
    exact Sum.Lex.sep _ _
  · omega
  · simp only [hi, hj, ↓reduceDIte]
    exact Sum.Lex.inr (edgeOrderIso_strictMono G edges h
      (by change i.val - n < j.val - n; omega))

lemma incListAt_length (l : List ℕ) (i : ℕ) : (incListAt l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => simp [incListAt, ih]

lemma incListAt_getElem (l : List ℕ) (i j : ℕ) (hj : j < l.length) :
    (incListAt l i)[j]'(by rw [incListAt_length]; exact hj) =
      l[j] + if j = i then 1 else 0 := by
  induction l generalizing i j with
  | nil => cases hj
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [incListAt]
      | succ j => simp [incListAt]
    | succ i =>
      cases j with
      | zero => simp [incListAt]
      | succ j => simp [incListAt, ih i j (Nat.lt_of_succ_lt_succ hj)]

/-- Map a list `s : List ℕ` (with all entries `< n + edges.length`) to a `Finset` in
`Fin n ⊕ₗ OrderedEdge G`. -/
noncomputable def listToGenFinset {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (s : List ℕ) (hs : ∀ x ∈ s, x < n + edges.length) :
    Finset (Fin n ⊕ₗ OrderedEdge G) :=
  s.toFinset.attach.image fun x ↦
    genOrderIso G edges h ⟨x.val, hs x.val (List.mem_toFinset.mp x.property)⟩

lemma mem_listToGenFinset {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (s : List ℕ) (hs : ∀ x ∈ s, x < n + edges.length)
    (x : Fin (n + edges.length)) :
    genOrderIso G edges h x ∈ listToGenFinset G edges h s hs ↔ x.val ∈ s := by
  simp only [listToGenFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hax : a = x.val := congrArg Fin.val ((genOrderIso G edges h).injective heq)
    exact hax ▸ List.mem_toFinset.mp ha
  · intro hx
    exact ⟨x.val, List.mem_toFinset.mpr hx, rfl⟩

lemma card_listToGenFinset {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (s : List ℕ) (hnd : s.Nodup)
    (hs : ∀ x ∈ s, x < n + edges.length) :
    (listToGenFinset G edges h s hs).card = s.length := by
  unfold listToGenFinset
  rw [Finset.card_image_of_injective _ (fun a b hab ↦
    Subtype.ext (congrArg Fin.val ((genOrderIso G edges h).injective hab))),
    Finset.card_attach, List.toFinset_card_of_nodup hnd]

private lemma list_sum_genMultideg {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (v : Fin n) (s : List ℕ) (hnd : s.Nodup)
    (hs : ∀ x ∈ s, x < n + edges.length) :
    (s.map (fun x ↦ if hx : x < n + edges.length then
      genMultideg G (genOrderIso G edges h ⟨x, hx⟩) v else 0)).sum =
    subsetMultideg G (listToGenFinset G edges h s hs) v := by
  let f (x : ℕ) : ℕ :=
    if hx : x < n + edges.length then genMultideg G (genOrderIso G edges h ⟨x, hx⟩) v else 0
  have h1 : (s.map f).sum = s.toFinset.sum f := by
    induction s with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1),
        ih hnd.2 (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))]
  have h2 : s.toFinset.sum f = subsetMultideg G (listToGenFinset G edges h s hs) v := by
    unfold subsetMultideg
    refine Finset.sum_bij
      (fun x hx ↦ genOrderIso G edges h ⟨x, hs x (List.mem_toFinset.mp hx)⟩)
      (fun x hx ↦ (mem_listToGenFinset G edges h s hs _).mpr (List.mem_toFinset.mp hx))
      (fun _ _ _ _ heq ↦ congrArg Fin.val ((genOrderIso G edges h).injective heq))
      (fun y hy ↦ by
        let j := (genOrderIso G edges h).symm y
        have hj : genOrderIso G edges h j = y := (genOrderIso G edges h).apply_symm_apply y
        have hjm : j.val ∈ s := (mem_listToGenFinset G edges h s hs j).mp (hj.symm ▸ hy)
        exact ⟨j.val, List.mem_toFinset.mpr hjm, by simpa using hj⟩)
      (fun x hx ↦ by simp [hs x (List.mem_toFinset.mp hx)])
  exact h1.trans h2

lemma natMdeg_eq_ofFn {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (s : List ℕ) (hnd : s.Nodup)
    (hs : ∀ x ∈ s, x < n + edges.length) :
    natMdeg n edges s =
      List.ofFn (fun v : Fin n ↦ subsetMultideg G (listToGenFinset G edges h s hs) v) := by
  have hgen : ∀ (acc : List ℕ) (hlen : acc.length = n) (t : List ℕ)
      (ht : ∀ x ∈ t, x < n + edges.length),
      let res := t.foldl (fun a x ↦
        if x < n then incListAt a x
        else match edges[x - n]? with
          | some (u, v) => incListAt (incListAt a u) v
          | none => a) acc
      ∃ hrl : res.length = n, ∀ (v : Fin n),
        res[v.val]'(hrl.symm ▸ v.isLt) = acc[v.val]'(hlen.symm ▸ v.isLt) +
          (t.map (fun x ↦ if hx : x < n + edges.length then
            genMultideg G (genOrderIso G edges h ⟨x, hx⟩) v else 0)).sum := by
    intro acc hlen t
    induction t generalizing acc with
    | nil => intro _; exact ⟨hlen, fun _ ↦ by simp⟩
    | cons x xs ih =>
      intro ht
      have hx : x < n + edges.length := ht x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, y < n + edges.length := fun y hy ↦ ht y (List.mem_cons_of_mem _ hy)
      let step (a : List ℕ) :=
        if x < n then incListAt a x
        else match edges[x - n]? with
          | some (u, v) => incListAt (incListAt a u) v
          | none => a
      have hstep_len : (step acc).length = n := by
        dsimp only [step]
        split_ifs
        · rw [incListAt_length, hlen]
        · split
          · rw [incListAt_length, incListAt_length, hlen]
          · exact hlen
      have hstep_get : ∀ v : Fin n,
          (step acc)[v.val]'(hstep_len.symm ▸ v.isLt) = acc[v.val]'(hlen.symm ▸ v.isLt) +
            genMultideg G (genOrderIso G edges h ⟨x, hx⟩) v := fun v ↦ by
        dsimp only [step, genMultideg]
        by_cases hxn : x < n
        · have he : ofLex (genOrderIso G edges h ⟨x, hx⟩) = Sum.inl ⟨x, hxn⟩ := by
            simp [genOrderIso, hxn]
          simp only [hxn, ↓reduceIte, he, incListAt_getElem acc x v.val (hlen.symm ▸ v.isLt)]
          congr 1; simp [Fin.ext_iff, eq_comm]
        · have hei : x - n < edges.length := by omega
          have he : ofLex (genOrderIso G edges h ⟨x, hx⟩) =
              Sum.inr (edgeOrderIso G edges h ⟨x - n, hei⟩) := by
            simp [genOrderIso, hxn]
          simp only [hxn, ↓reduceIte, he, List.getElem?_eq_getElem hei]
          have hpair := edgeOrderIso_apply_val G edges h ⟨x - n, hei⟩
          have hu : edges[x - n].1 = (edgeOrderIso G edges h ⟨x - n, hei⟩).val.1.val :=
            (congrArg Prod.fst hpair).symm
          have hw : edges[x - n].2 = (edgeOrderIso G edges h ⟨x - n, hei⟩).val.2.val :=
            (congrArg Prod.snd hpair).symm
          rw [incListAt_getElem _ edges[x - n].2 v.val
              (by rw [incListAt_length, hlen]; exact v.isLt),
            incListAt_getElem _ edges[x - n].1 v.val (hlen.symm ▸ v.isLt)]
          have h1 : (v.val = edges[x - n].1) ↔
              ((edgeOrderIso G edges h ⟨x - n, hei⟩).val.1 = v) := by
            rw [hu]; exact Fin.ext_iff.symm.trans eq_comm
          have h2 : (v.val = edges[x - n].2) ↔
              ((edgeOrderIso G edges h ⟨x - n, hei⟩).val.2 = v) := by
            rw [hw]; exact Fin.ext_iff.symm.trans eq_comm
          simp only [h1, h2, add_assoc]
      obtain ⟨hres_len, hres_get⟩ := ih (step acc) hstep_len hxs
      refine ⟨hres_len, fun v ↦ ?_⟩
      change (xs.foldl _ (step acc))[v.val]'(hres_len.symm ▸ v.isLt) = _
      rw [hres_get v, hstep_get v]
      simp [hx, add_assoc]
  obtain ⟨hres_len, hres_get⟩ := hgen (List.replicate n 0) (by simp) s hs
  apply List.ext_getElem (by rw [List.length_ofFn]; exact hres_len)
  intro i hi1 hi2
  have hin : i < n := by rw [List.length_ofFn] at hi2; exact hi2
  rw [List.getElem_ofFn]
  refine (hres_get ⟨i, hin⟩).trans ?_
  simp only [List.getElem_replicate, zero_add]
  exact list_sum_genMultideg G edges h ⟨i, hin⟩ s hnd hs

lemma ess_iff_natMdeg_pos {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (s : List ℕ) (hnd : s.Nodup)
    (hs : ∀ x ∈ s, x < n + edges.length) :
    (natMdeg n edges s).all (· ≥ 1) = true ↔
      (listToGenFinset G edges h s hs).biUnion (fun x ↦ genSupport G (ofLex x)) = Finset.univ := by
  rw [natMdeg_eq_ofFn G edges h s hnd hs, List.all_eq_true]
  simp only [List.mem_ofFn, decide_eq_true_eq, Finset.ext_iff, Finset.mem_biUnion,
    Finset.mem_univ, iff_true]
  constructor
  · intro hpos v
    have hv : 1 ≤ subsetMultideg G (listToGenFinset G edges h s hs) v := hpos _ ⟨v, rfl⟩
    unfold subsetMultideg at hv
    obtain ⟨x, hx, hxn⟩ : ∃ x ∈ listToGenFinset G edges h s hs, genMultideg G x v ≠ 0 := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero hall; omega
    refine ⟨x, hx, ?_⟩
    cases hx' : ofLex x with
    | inl u =>
      simp only [genMultideg, hx'] at hxn
      split_ifs at hxn with huv
      · simp [genSupport, huv]
      · exact absurd rfl hxn
    | inr e =>
      simp only [genMultideg, hx'] at hxn
      simp only [genSupport, Finset.mem_insert, Finset.mem_singleton]
      by_contra hne; push Not at hne
      simp [hne.1.symm, hne.2.symm] at hxn
  · rintro hall _ ⟨v, rfl⟩
    obtain ⟨x, hx, hv⟩ := hall v
    have hge : 1 ≤ genMultideg G x v := by
      cases hx' : ofLex x with
      | inl u =>
        simp only [genSupport, hx', Finset.mem_singleton] at hv
        simp [genMultideg, hx', hv.symm]
      | inr e =>
        simp only [genSupport, hx', Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [genMultideg, hx']
        rcases hv with rfl | rfl <;> split_ifs <;> omega
    exact hge.trans (Finset.single_le_sum (f := fun y ↦ genMultideg G y v)
      (fun _ _ ↦ Nat.zero_le _) hx)

lemma dmLtCount_listToGenFinset {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (s : List ℕ) (hpw : s.Pairwise (· < ·))
    (hs : ∀ x ∈ s, x < n + edges.length) (i : ℕ) (hi : i < s.length) :
    dmLtCount (listToGenFinset G edges h s hs)
      (genOrderIso G edges h ⟨s[i], hs s[i] (List.getElem_mem hi)⟩) = i := by
  let eo := genOrderIso G edges h
  let lo : LinearOrder (Fin n ⊕ₗ OrderedEdge G) := inferInstance
  let x := s[i]
  have hxlt : x < n + edges.length := hs x (List.getElem_mem hi)
  have hnd : s.Nodup := hpw.imp fun hlt ↦ ne_of_lt hlt
  have heq : @Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (eo ⟨x, hxlt⟩))
      (Classical.decPred _) (listToGenFinset G edges h s hs) =
      (Finset.univ.filter (fun j : Fin s.length ↦ j.val < i)).image
        (fun j ↦ eo ⟨s[j.val], hs s[j.val] (List.getElem_mem j.isLt)⟩) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, hlt⟩
      have hmem : (eo.symm y).val ∈ s :=
        (mem_listToGenFinset G edges h s hs (eo.symm y)).mp (by
          change eo (eo.symm y) ∈ _; rwa [eo.apply_symm_apply])
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hye : eo ⟨s[j], hs s[j] (List.getElem_mem hj)⟩ = y := by
        have : (⟨s[j], hs s[j] (List.getElem_mem hj)⟩ : Fin (n + edges.length)) = eo.symm y :=
          Fin.ext hjeq
        rw [this, eo.apply_symm_apply]
      have hji : j < i := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt'
        · exact @lt_irrefl _ lo.toPreorder y (hye ▸ hlt)
        · have hlt_f : (⟨x, hxlt⟩ : Fin (n + edges.length)) <
              ⟨s[j], hs s[j] (List.getElem_mem hj)⟩ :=
            List.pairwise_iff_getElem.mp hpw i j hi hj hlt'
          have hlt_e : @LT.lt _ lo.toLT (eo ⟨x, hxlt⟩) y := by
            rw [← hye]; exact genOrderIso_lt_of_lt G edges h hlt_f
          exact @lt_asymm _ lo.toPreorder _ _ hlt hlt_e
      exact ⟨⟨j, hj⟩, hji, hye⟩
    · rintro ⟨⟨j, hj⟩, hji, rfl⟩
      refine ⟨(mem_listToGenFinset G edges h s hs _).mpr (List.getElem_mem hj), ?_⟩
      have hlt_f : (⟨s[j], hs s[j] (List.getElem_mem hj)⟩ : Fin (n + edges.length)) <
          ⟨x, hxlt⟩ := List.pairwise_iff_getElem.mp hpw j i hj hi hji
      exact genOrderIso_lt_of_lt G edges h hlt_f
  change (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (eo ⟨x, hxlt⟩))
      (Classical.decPred _) (listToGenFinset G edges h s hs)).card = i
  rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val (eo.injective hab))))]
  refine (Finset.card_bij (fun (j : Fin s.length) _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ he ↦ Fin.ext he)
    (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans ?_
  simp

lemma sort_pairwise_lt (finS : Finset ℕ) : (finS.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort finS (· ≤ ·)
  have hnd := Finset.sort_nodup finS (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij)
    (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (ne_of_lt hij))

/-- Equivalence between strictly sorted sublists of length `p` in `List.range (n + edges.length)`
and `CochainIdx (Fin n ⊕ₗ OrderedEdge G) p`. -/
noncomputable def listSubEquivCochainIdx {n : ℕ} (G : SimpleGraph (Fin n))
    (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges) (p : ℕ) :
    { s : List ℕ // s ∈ natSublistsLen p (List.range (n + edges.length)) } ≃
      CochainIdx (Fin n ⊕ₗ OrderedEdge G) p where
  toFun s :=
    let hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
    let hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
    ⟨listToGenFinset G edges h s.val hsb, by
      rw [card_listToGenFinset G edges h s.val (hsp.2.1.imp fun hlt ↦ ne_of_lt hlt) hsb, hsp.1]⟩
  invFun S :=
    let eo := genOrderIso G edges h
    let finS : Finset ℕ := S.val.image fun x ↦ (eo.symm x).val
    ⟨finS.sort (· ≤ ·), (mem_natSublistsLen List.pairwise_lt_range).mpr ⟨by
        rw [Finset.length_sort, Finset.card_image_of_injective _ (fun a b hab ↦
          eo.symm.injective (Fin.ext hab)), S.property],
      sort_pairwise_lt finS,
      fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hx)
        exact List.mem_range.mpr (eo.symm y).isLt⟩⟩
  left_inv s := by
    apply Subtype.ext
    have hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
    have hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
    have hnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
    let eo := genOrderIso G edges h
    let finS : Finset ℕ := (listToGenFinset G edges h s.val hsb).image fun x ↦ (eo.symm x).val
    have hperm : (finS.sort (· ≤ ·)).Perm s.val :=
      (List.perm_ext_iff_of_nodup (Finset.sort_nodup finS (· ≤ ·)) hnd).mpr fun z ↦ by
        rw [Finset.mem_sort]; simp only [finS, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact (mem_listToGenFinset G edges h s.val hsb (eo.symm y)).mp
            (by change eo (eo.symm y) ∈ _; rwa [eo.apply_symm_apply])
        · intro hz
          exact ⟨eo ⟨z, hsb z hz⟩, (mem_listToGenFinset G edges h s.val hsb _).mpr hz, by simp⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
      ((sort_pairwise_lt finS).imp le_of_lt) (hsp.2.1.imp le_of_lt)
  right_inv S := by
    apply Subtype.ext; ext x
    let eo := genOrderIso G edges h
    have hmem : (eo.symm x).val ∈
        (S.val.image fun y ↦ (eo.symm y).val).sort (· ≤ ·) ↔ x ∈ S.val := by
      rw [Finset.mem_sort, Finset.mem_image]
      exact ⟨fun ⟨y, hy, heq⟩ ↦ (eo.symm.injective (Fin.ext heq)) ▸ hy,
        fun hx ↦ ⟨x, hx, rfl⟩⟩
    have := mem_listToGenFinset G edges h
      ((S.val.image fun y ↦ (eo.symm y).val).sort (· ≤ ·))
      (fun z hz ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hz)
        exact (eo.symm y).isLt)
      (eo.symm x)
    rw [eo.apply_symm_apply] at this
    exact this.trans hmem

end LieCohomology.Compute
