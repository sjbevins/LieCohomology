/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.GraphCertEncoding

/-!
# Differential-entry soundness for pure `ℕ`/`ℤ` Dani–Mainkar graph certificates

Proves `natDiffEntry_eq_dmDiffMatrix`: the integer entry computed by
`LieCohomology.Compute.natDiffEntry` agrees with `ceDiffMatrix (dmStructConst k G) p`
under the encoding `listToGenFinset`.
-/

@[expose] public section

universe u

namespace LieCohomology.Compute

open DaniMainkar DaniMainkar.Literature

lemma foldl_add_list_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (acc : ℤ) :
    l.foldl (fun a x ↦ a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma list_range_map_sum_eq (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

lemma removeTwoIdx_mem {t : List ℕ} {ia ib : ℕ} (hnd : t.Nodup) {x : ℕ} :
    x ∈ removeTwoIdx t ia ib ↔
      x ∈ t ∧ (∀ h : ia < t.length, x ≠ t[ia]) ∧ (∀ h : ib < t.length, x ≠ t[ib]) := by
  unfold removeTwoIdx
  simp only [List.mem_filterMap, Option.ite_none_left_eq_some, Option.some.injEq,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨y, idx⟩, hmem, hne, rfl⟩
    have hy : t[idx]? = some y := by
      simpa using (List.mem_zipIdx_iff_getElem?.mp hmem)
    obtain ⟨hlt, hyt⟩ := List.getElem?_eq_some_iff.mp hy
    refine ⟨hyt ▸ List.getElem_mem hlt, ?_, ?_⟩
    · intro hia heq; exact hne (Or.inl ((List.Nodup.getElem_inj_iff hnd).mp (hyt.trans heq)))
    · intro hib heq; exact hne (Or.inr ((List.Nodup.getElem_inj_iff hnd).mp (hyt.trans heq)))
  · rintro ⟨hx, hna, hnb⟩
    obtain ⟨idx, hidx, htx⟩ := List.mem_iff_getElem.mp hx
    refine ⟨(x, idx), List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hidx, htx]),
      ?_, rfl⟩
    rintro (rfl | rfl)
    · exact hna hidx htx.symm
    · exact hnb hidx htx.symm

lemma removeTwoIdx_mem_of_lt {t : List ℕ} {ia ib : ℕ} (hnd : t.Nodup) {x : ℕ}
    (hia : ia < t.length) (hib : ib < t.length) :
    x ∈ removeTwoIdx t ia ib ↔ x ∈ t ∧ x ≠ t[ia] ∧ x ≠ t[ib] := by
  rw [removeTwoIdx_mem hnd]
  exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1 hia, h2 hib⟩,
    fun ⟨hx, h1, h2⟩ ↦ ⟨hx, fun _ ↦ h1, fun _ ↦ h2⟩⟩

lemma removeTwoIdx_pairwise {t : List ℕ} {ia ib : ℕ} (hpw : t.Pairwise (· < ·)) :
    (removeTwoIdx t ia ib).Pairwise (· < ·) := by
  unfold removeTwoIdx
  have h1 : t.zipIdx.Pairwise (fun a b ↦ a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < t.length := by simpa using hi
    have hj' : j < t.length := by simpa using hj
    simpa [List.getElem_zipIdx] using List.pairwise_iff_getElem.mp hpw i j hi' hj' hij
  exact List.Pairwise.filterMap _ (by
    intro a b hab c hc d hd
    have h1 := Option.ite_none_left_eq_some.mp (Option.mem_def.mp hc)
    have h2 := Option.ite_none_left_eq_some.mp (Option.mem_def.mp hd)
    rw [← Option.some.inj h1.2, ← Option.some.inj h2.2]
    exact hab) h1

lemma insertSorted_spec (x : ℕ) (xs : List ℕ) (hpw : xs.Pairwise (· < ·)) :
    match insertSorted x xs with
    | none => x ∈ xs
    | some (pos, ys) =>
      x ∉ xs ∧ ys.Pairwise (· < ·) ∧
      (∀ z, z ∈ ys ↔ z = x ∨ z ∈ xs) ∧
      pos = (xs.filter (· < x)).length := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hy_lt : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp hpw).1
    have ih' := ih hpw.of_cons
    unfold insertSorted
    split_ifs with hxy heq
    · refine ⟨fun h ↦ (List.mem_cons.mp h).elim
          (fun he ↦ absurd (he ▸ hxy) (lt_irrefl _))
          (fun hx' ↦ absurd (lt_trans hxy (hy_lt x hx')) (lt_irrefl _)),
        List.pairwise_cons.mpr ⟨fun z hz ↦
          (List.mem_cons.mp hz).elim (· ▸ hxy) (fun hz' ↦ lt_trans hxy (hy_lt z hz')), hpw⟩,
        fun z ↦ by simp,
        by
          have : (y :: ys).filter (· < x) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · simp [not_lt_of_gt hxy]
            · simp [not_lt_of_gt (lt_trans hxy (hy_lt z hz'))]
          simp [this]⟩
    · have : x = y := by simpa using heq
      subst this; exact List.mem_cons_self ..
    · have hx_ne : x ≠ y := by simpa using heq
      have hyx : y < x := by omega
      cases hres : insertSorted x ys with
      | none =>
        rw [hres] at ih'
        simpa [hres] using List.mem_cons_of_mem y ih'
      | some p =>
        obtain ⟨pos, zs⟩ := p
        rw [hres] at ih'
        obtain ⟨hxnot, hzpw, hzmem, hpos⟩ := ih'
        refine ⟨fun h ↦ (List.mem_cons.mp h).elim hx_ne hxnot,
          List.pairwise_cons.mpr ⟨fun z hz ↦ by
            rcases (hzmem z).mp hz with rfl | hz'
            · exact hyx
            · exact hy_lt z hz', hzpw⟩,
          fun z ↦ by simp only [List.mem_cons, hzmem]; tauto,
          by simp [hyx, hpos]⟩

lemma natSublistsLen_nodup (k : ℕ) (xs : List ℕ) (hnd : xs.Pairwise (· < ·)) :
    (natSublistsLen k xs).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [natSublistsLen]
  | cons y ys ih =>
    have hys := hnd.of_cons
    have hy_lt : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp hnd).1
    cases k with
    | zero => simp [natSublistsLen]
    | succ k =>
      simp only [natSublistsLen, List.nodup_append]
      refine ⟨(ih k hys).map List.cons_injective, ih (k + 1) hys, ?_⟩
      rintro l1 hl1 l2 hl2 rfl
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl1
      have hy_mem := ((mem_natSublistsLen hys).mp hl2).2.2 y (List.mem_cons_self ..)
      exact lt_irrefl y (hy_lt y hy_mem)

lemma list_filter_lt_getElem_eq_take :
    ∀ (l : List ℕ) (j : ℕ) (hj : j < l.length) (_ : l.Pairwise (· < ·)),
      l.filter (· < l[j]) = l.take j
  | [], _, hj, _ => nomatch hj
  | a :: as, 0, _, hpw => by
    simp only [List.getElem_cons_zero, List.take_zero]
    rw [List.filter_eq_nil_iff]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp
    · simp [not_lt_of_gt ((List.pairwise_cons.mp hpw).1 z hz')]
  | a :: as, j + 1, hj, hpw => by
    have hj' : j < as.length := Nat.lt_of_succ_lt_succ hj
    have hlt := (List.pairwise_cons.mp hpw).1 as[j] (List.getElem_mem hj')
    simp only [List.getElem_cons_succ, List.filter_cons, List.take_succ_cons,
      hlt, decide_true, ↓reduceIte]
    congr 1
    exact list_filter_lt_getElem_eq_take as j hj' hpw.of_cons

/-- Single `(ia, ib)` summand of `natDiffEntry`. -/
def natDiffTerm (n : ℕ) (edges : List (ℕ × ℕ)) (t s : List ℕ) (ia ib : ℕ) : ℤ :=
  if ia < ib then
    match t[ia]?, t[ib]? with
    | some a, some b =>
      if a < n && b < n then
        match edges.findIdx? (fun e ↦ e == (a, b)) with
        | some ei =>
          if ei < edges.length then
            match insertSorted (n + ei) (removeTwoIdx t ia ib) with
            | some (pos, cand) =>
              if cand == s then (if (ia + ib + pos) % 2 == 0 then 1 else -1) else 0
            | none => 0
          else 0
        | none => 0
      else 0
    | _, _ => 0
  else 0

lemma natDiffEntry_eq_sum_term (n : ℕ) (edges : List (ℕ × ℕ)) (t s : List ℕ) :
    natDiffEntry n edges t s =
      ∑ ia ∈ Finset.range t.length, ∑ ib ∈ Finset.range t.length,
        natDiffTerm n edges t s ia ib := by
  unfold natDiffEntry
  dsimp only
  have hinner : ∀ (ia : ℕ) (acc : ℤ),
      (List.range t.length).foldl (fun acc' ib ↦
        if ia < ib then
          match t[ia]?, t[ib]? with
          | some a, some b =>
            if a < n && b < n then
              match edges.findIdx? (fun e ↦ e == (a, b)) with
              | some ei =>
                if ei < edges.length then
                  match insertSorted (n + ei) (removeTwoIdx t ia ib) with
                  | some (pos, cand) =>
                    if cand == s then acc' + (if (ia + ib + pos) % 2 == 0 then 1 else -1)
                    else acc'
                  | none => acc'
                else acc'
              | none => acc'
            else acc'
          | _, _ => acc'
        else acc') acc = acc + ∑ ib ∈ Finset.range t.length, natDiffTerm n edges t s ia ib := by
    intro ia acc
    have hrw : ∀ (a' : ℤ) (ib : ℕ),
        (if ia < ib then
          match t[ia]?, t[ib]? with
          | some a, some b =>
            if a < n && b < n then
              match edges.findIdx? (fun e ↦ e == (a, b)) with
              | some ei =>
                if ei < edges.length then
                  match insertSorted (n + ei) (removeTwoIdx t ia ib) with
                  | some (pos, cand) =>
                    if cand == s then a' + (if (ia + ib + pos) % 2 == 0 then 1 else -1)
                    else a'
                  | none => a'
                else a'
              | none => a'
            else a'
          | _, _ => a'
        else a') = a' + natDiffTerm n edges t s ia ib := fun a' ib ↦ by
      dsimp only [natDiffTerm]
      by_cases hlt : ia < ib
      · simp only [hlt, ↓reduceIte]
        cases t[ia]? with
        | none => simp
        | some a =>
          cases t[ib]? with
          | none => simp
          | some b =>
            by_cases hab : a < n && b < n
            · simp only [hab, ↓reduceIte]
              cases edges.findIdx? (fun e ↦ e == (a, b)) with
              | none => simp
              | some ei =>
                by_cases hei : ei < edges.length
                · simp only [hei, ↓reduceIte]
                  cases insertSorted (n + ei) (removeTwoIdx t ia ib) with
                  | none => simp
                  | some pr =>
                    by_cases hcs : pr.2 = s <;> simp [hcs]
                · simp [hei]
            · simp [hab]
      · simp [hlt]
    simp_rw [hrw]
    rw [foldl_add_list_eq_sum, list_range_map_sum_eq]
  refine (congrArg (fun f ↦ (List.range t.length).foldl f 0)
    (funext fun acc ↦ funext fun ia ↦ hinner ia acc)).trans ?_
  rw [foldl_add_list_eq_sum, zero_add, list_range_map_sum_eq]

/-- Eliminator extracting the matching edge and index witness from a nonzero `natDiffTerm`. -/
lemma natDiffTerm_ne_zero_spec {n : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) {p : ℕ} {t s : List ℕ}
    (htpw : t.Pairwise (· < ·))
    (htb : ∀ x ∈ t, x < n + edges.length) (hsb : ∀ x ∈ s, x < n + edges.length)
    (_htlen : t.length = p + 1) (hslen : s.length = p)
    {ia ib : ℕ} (hia : ia < t.length) (hib : ib < t.length)
    (hnz : natDiffTerm n edges t s ia ib ≠ 0) :
    ∃ (ei : ℕ) (hei : ei < edges.length) (pos : ℕ),
      ia < ib ∧ t[ia] < n ∧ t[ib] < n ∧ edges[ei] = (t[ia], t[ib]) ∧
      insertSorted (n + ei) (removeTwoIdx t ia ib) = some (pos, s) ∧
      pos = ((removeTwoIdx t ia ib).filter (· < n + ei)).length ∧
      natDiffTerm n edges t s ia ib = (if (ia + ib + pos) % 2 == 0 then 1 else -1) ∧
      (let e := edgeOrderIso G edges h ⟨ei, hei⟩
       let _htnd := htpw.imp fun hlt ↦ ne_of_lt hlt
       toLex (Sum.inl e.val.1) ∈ listToGenFinset G edges h t htb ∧
       toLex (Sum.inl e.val.2) ∈ listToGenFinset G edges h t htb ∧
       toLex (Sum.inr e) ∈ listToGenFinset G edges h s hsb ∧
       ∀ x, (x ∈ listToGenFinset G edges h t htb ∧
             x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
            (x ∈ listToGenFinset G edges h s hsb ∧ x ≠ toLex (Sum.inr e))) := by
  have htnd : t.Nodup := htpw.imp fun hlt ↦ ne_of_lt hlt
  let eo := genOrderIso G edges h
  dsimp only [natDiffTerm] at hnz
  by_cases hiab : ia < ib
  · simp only [hiab, ↓reduceIte, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib] at hnz
    by_cases habn : t[ia] < n ∧ t[ib] < n
    · simp only [habn.1, habn.2, decide_true, Bool.and_self, ↓reduceIte] at hnz
      cases hfi : edges.findIdx? (fun e ↦ e == (t[ia], t[ib])) with
      | none => simp [hfi] at hnz
      | some ei =>
        simp only [hfi] at hnz
        by_cases hei : ei < edges.length
        · simp only [hei, ↓reduceIte] at hnz
          have heq_e : edges[ei] = (t[ia], t[ib]) := by
            have hfi' := List.findIdx?_eq_some_iff_findIdx_eq.mp hfi
            have hget := List.findIdx_getElem (xs := edges) (p := fun e ↦ e == (t[ia], t[ib]))
              (w := by rw [hfi'.2]; exact hei)
            have : edges[ei] == (t[ia], t[ib]) := by simpa [hfi'.2] using hget
            exact beq_iff_eq.mp this
          have his := insertSorted_spec (n + ei) (removeTwoIdx t ia ib)
            (removeTwoIdx_pairwise htpw)
          cases hins : insertSorted (n + ei) (removeTwoIdx t ia ib) with
          | none => simp [hins] at hnz
          | some pr =>
            obtain ⟨pos, cand⟩ := pr
            simp only [hins] at hnz his
            by_cases hcs : cand = s
            · subst hcs
              obtain ⟨hnotr, _, hzmem, hpos⟩ := his
              have hv := edgeOrderIso_apply_val G edges h ⟨ei, hei⟩
              rw [heq_e] at hv
              have hv1 : (edgeOrderIso G edges h ⟨ei, hei⟩).val.1.val = t[ia] :=
                congrArg Prod.fst hv
              have hv2 : (edgeOrderIso G edges h ⟨ei, hei⟩).val.2.val = t[ib] :=
                congrArg Prod.snd hv
              have hteq1 : toLex (Sum.inl (edgeOrderIso G edges h ⟨ei, hei⟩).val.1) =
                  genOrderIso G edges h ⟨t[ia], htb _ (List.getElem_mem hia)⟩ := by
                simp only [genOrderIso, Equiv.coe_fn_mk, habn.1, ↓reduceDIte]
                exact congrArg (toLex ∘ Sum.inl) (Fin.ext hv1)
              have hteq2 : toLex (Sum.inl (edgeOrderIso G edges h ⟨ei, hei⟩).val.2) =
                  genOrderIso G edges h ⟨t[ib], htb _ (List.getElem_mem hib)⟩ := by
                simp only [genOrderIso, Equiv.coe_fn_mk, habn.2, ↓reduceDIte]
                exact congrArg (toLex ∘ Sum.inl) (Fin.ext hv2)
              have hteqe : toLex (Sum.inr (edgeOrderIso G edges h ⟨ei, hei⟩)) =
                  genOrderIso G edges h ⟨n + ei, hsb _ ((hzmem (n + ei)).mpr (Or.inl rfl))⟩ := by
                simp [genOrderIso, show ¬(n + ei < n) by omega]
              refine ⟨ei, hei, pos, hiab, habn.1, habn.2, heq_e, hins, hpos, ?_, ?_⟩
              · dsimp only [natDiffTerm]
                simp [hiab, hia, hib, habn.1, habn.2, hfi, hei, hins]
              · refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hteq1]
                  exact (mem_listToGenFinset G edges h t htb _).mpr (List.getElem_mem hia)
                · rw [hteq2]
                  exact (mem_listToGenFinset G edges h t htb _).mpr (List.getElem_mem hib)
                · rw [hteqe]
                  exact (mem_listToGenFinset G edges h cand hsb _).mpr
                    ((hzmem (n + ei)).mpr (Or.inl rfl))
                · intro x
                  let j := (genOrderIso G edges h).symm x
                  have hxe : genOrderIso G edges h j = x :=
                    (genOrderIso G edges h).apply_symm_apply x
                  rw [← hxe, hteq1, hteq2, hteqe,
                    mem_listToGenFinset G edges h t htb j,
                    mem_listToGenFinset G edges h cand hsb j]
                  simp only [ne_eq, (genOrderIso G edges h).injective.eq_iff, Fin.ext_iff]
                  rw [hzmem j.val, removeTwoIdx_mem_of_lt htnd hia hib]
                  constructor
                  · rintro ⟨hjt, h1, h2⟩
                    refine ⟨Or.inr ⟨hjt, h1, h2⟩, ?_⟩
                    intro heq
                    exact hnotr ((removeTwoIdx_mem_of_lt htnd hia hib).mpr
                      (heq ▸ ⟨hjt, h1, h2⟩))
                  · rintro ⟨hzc, hne⟩
                    exact hzc.elim (fun heq ↦ absurd heq hne) id
            · simp [beq_iff_eq, hcs] at hnz
        · simp [hei] at hnz
    · exfalso
      have hbf : (decide (t[ia] < n) && decide (t[ib] < n)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.mp habn
      simp [hbf] at hnz
  · simp [hiab] at hnz

lemma natDiffTerm_exists_of_dmDiffMatrix_ne_zero {k : Type} [Field k] {n : ℕ}
    (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges)
    {p : ℕ} {t s : List ℕ} (htpw : t.Pairwise (· < ·)) (hspw : s.Pairwise (· < ·))
    (htb : ∀ x ∈ t, x < n + edges.length) (hsb : ∀ x ∈ s, x < n + edges.length)
    (T : CochainIdx (Fin n ⊕ₗ OrderedEdge G) (p + 1)) (hT : T.val = listToGenFinset G edges h t htb)
    (S : CochainIdx (Fin n ⊕ₗ OrderedEdge G) p) (hS : S.val = listToGenFinset G edges h s hsb)
    (hdm : ceDiffMatrix (dmStructConst k G) p T S ≠ 0) :
    ∃ ia ∈ Finset.range t.length, ∃ ib ∈ Finset.range t.length,
      natDiffTerm n edges t s ia ib ≠ 0 := by
  have htnd := htpw.imp fun hlt ↦ ne_of_lt hlt
  have hsnd := hspw.imp fun hlt ↦ ne_of_lt hlt
  let eo := genOrderIso G edges h
  obtain ⟨e, h1, h2, he, hrest⟩ := (dmDiffMatrix_ne_zero_iff G p T S).mp hdm
  rw [hT] at h1 h2; rw [hS] at he
  let ei := ((edgeOrderIso G edges h).symm e).val
  have hei : ei < edges.length := ((edgeOrderIso G edges h).symm e).isLt
  have he_eq : edgeOrderIso G edges h ⟨ei, hei⟩ = e :=
    (edgeOrderIso G edges h).apply_symm_apply e
  have hpair := edgeOrderIso_apply_val G edges h ⟨ei, hei⟩
  rw [he_eq] at hpair
  have ha_mem : e.val.1.val ∈ t :=
    (mem_listToGenFinset G edges h t htb ⟨e.val.1.val, by omega⟩).mp
      (by simpa [eo, genOrderIso, e.val.1.isLt] using h1)
  have hb_mem : e.val.2.val ∈ t :=
    (mem_listToGenFinset G edges h t htb ⟨e.val.2.val, by omega⟩).mp
      (by simpa [eo, genOrderIso, e.val.2.isLt] using h2)
  obtain ⟨ia, hia, hta⟩ := List.mem_iff_getElem.mp ha_mem
  obtain ⟨ib, hib, htb'⟩ := List.mem_iff_getElem.mp hb_mem
  have hiab : ia < ib := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
    · exact ne_of_lt e.property.1 (Fin.ext (hta.symm.trans htb'))
    · have := List.pairwise_iff_getElem.mp htpw ib ia hib hia hlt
      rw [hta, htb'] at this; exact lt_asymm e.property.1 this
  refine ⟨ia, Finset.mem_range.mpr hia, ib, Finset.mem_range.mpr hib, ?_⟩
  dsimp only [natDiffTerm]
  simp only [hiab, ↓reduceIte, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib,
    hta, htb', e.val.1.isLt, e.val.2.isLt, decide_true, Bool.and_self]
  have hfi : edges.findIdx? (fun f ↦ f == (e.val.1.val, e.val.2.val)) = some ei := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hei, by rw [hpair]; simp, fun j hj ↦ ?_⟩
    simp only [beq_iff_eq]; intro heq
    have hje : j = ei := (List.Nodup.getElem_inj_iff (checkEdges_nodup h.1)).mp (heq.trans hpair)
    exact lt_irrefl ei (hje ▸ hj)
  simp only [hfi, hei, ↓reduceIte]
  have hnotr : n + ei ∉ removeTwoIdx t ia ib := fun hmem ↦ by
    have htmem := ((removeTwoIdx_mem_of_lt htnd hia hib).mp hmem).1
    have hmemT : toLex (Sum.inr e) ∈ T.val := by
      rw [hT]
      have : eo ⟨n + ei, htb _ htmem⟩ = toLex (Sum.inr e) := by
        simp [eo, genOrderIso, show ¬(n + ei < n) by omega, he_eq]
      exact this ▸ (mem_listToGenFinset G edges h t htb _).mpr htmem
    exact ((hrest (toLex (Sum.inr e))).mp ⟨hmemT,
      fun h' ↦ by have := congrArg ofLex h'; simp at this,
      fun h' ↦ by have := congrArg ofLex h'; simp at this⟩).2 rfl
  have his := insertSorted_spec (n + ei) (removeTwoIdx t ia ib) (removeTwoIdx_pairwise htpw)
  cases hins : insertSorted (n + ei) (removeTwoIdx t ia ib) with
  | none => rw [hins] at his; exact absurd his hnotr
  | some pr =>
    obtain ⟨pos, cand⟩ := pr
    rw [hins] at his
    obtain ⟨_, hcpw, hzmem, _⟩ := his
    have hcs : cand = s := by
      have hperm : cand.Perm s :=
        (List.perm_ext_iff_of_nodup (hcpw.imp fun h' ↦ ne_of_lt h') hsnd).mpr fun z ↦ by
          rw [hzmem z]
          by_cases hzb : z < n + edges.length
          · have hr := hrest (eo ⟨z, hzb⟩)
            rw [hT, hS] at hr
            have h1' : eo ⟨z, hzb⟩ = toLex (Sum.inl e.val.1) ↔ z = e.val.1.val := by
              rw [← (show eo ⟨e.val.1.val, by omega⟩ = toLex (Sum.inl e.val.1) by
                simp [eo, genOrderIso, e.val.1.isLt]), eo.injective.eq_iff, Fin.ext_iff]
            have h2' : eo ⟨z, hzb⟩ = toLex (Sum.inl e.val.2) ↔ z = e.val.2.val := by
              rw [← (show eo ⟨e.val.2.val, by omega⟩ = toLex (Sum.inl e.val.2) by
                simp [eo, genOrderIso, e.val.2.isLt]), eo.injective.eq_iff, Fin.ext_iff]
            have he' : eo ⟨z, hzb⟩ = toLex (Sum.inr e) ↔ z = n + ei := by
              rw [← (show eo ⟨n + ei, by omega⟩ = toLex (Sum.inr e) by
                simp [eo, genOrderIso, show ¬(n + ei < n) by omega, he_eq]),
                eo.injective.eq_iff, Fin.ext_iff]
            rw [mem_listToGenFinset G edges h t htb ⟨z, hzb⟩,
              mem_listToGenFinset G edges h s hsb ⟨z, hzb⟩] at hr
            simp only [ne_eq, h1', h2', he'] at hr
            rw [removeTwoIdx_mem_of_lt htnd hia hib, hta, htb']
            constructor
            · rintro (rfl | ⟨hzt, hz1, hz2⟩)
              · have : eo ⟨n + ei, hzb⟩ = toLex (Sum.inr e) := by
                  simp [eo, genOrderIso, show ¬(n + ei < n) by omega, he_eq]
                exact (mem_listToGenFinset G edges h s hsb _).mp (this ▸ he)
              · exact (hr.mp ⟨hzt, hz1, hz2⟩).1
            · intro hzs
              by_cases hze : z = n + ei
              · exact Or.inl hze
              · exact Or.inr (hr.mpr ⟨hzs, hze⟩)
          · constructor
            · rintro (rfl | hrm)
              · omega
              · exact absurd (htb z ((removeTwoIdx_mem_of_lt htnd hia hib).mp hrm).1) hzb
            · intro hzs; exact absurd (hsb z hzs) hzb
      exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
        (hcpw.imp le_of_lt) (hspw.imp le_of_lt)
    rw [hcs]; simp only [beq_self_eq_true, ↓reduceIte]; split_ifs <;> decide

/-- Soundness of `natDiffEntry`: cast to any `[Field k]`, it equals
`ceDiffMatrix (dmStructConst k G) p T S`. -/
theorem natDiffEntry_eq_dmDiffMatrix {k : Type} [Field k] {n : ℕ}
    (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges)
    (p : ℕ) (t s : List ℕ)
    (ht : t ∈ natSublistsLen (p + 1) (List.range (n + edges.length)))
    (hs : s ∈ natSublistsLen p (List.range (n + edges.length))) :
    ((natDiffEntry n edges t s : ℤ) : k) =
      ceDiffMatrix (dmStructConst k G) p
        (listSubEquivCochainIdx G edges h (p + 1) ⟨t, ht⟩)
        (listSubEquivCochainIdx G edges h p ⟨s, hs⟩) := by
  have htp := (mem_natSublistsLen List.pairwise_lt_range).mp ht
  have hsp := (mem_natSublistsLen List.pairwise_lt_range).mp hs
  have htb := fun x hx ↦ List.mem_range.mp (htp.2.2 x hx)
  have hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
  have htnd := htp.2.1.imp fun hlt ↦ ne_of_lt hlt
  have hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
  let T := listSubEquivCochainIdx G edges h (p + 1) ⟨t, ht⟩
  let S := listSubEquivCochainIdx G edges h p ⟨s, hs⟩
  let eo := genOrderIso G edges h
  rw [natDiffEntry_eq_sum_term]
  by_cases hdm : ceDiffMatrix (dmStructConst k G) p T S = 0
  · rw [hdm, Finset.sum_eq_zero fun ia hia ↦ Finset.sum_eq_zero fun ib hib ↦ by
      by_contra hnz
      obtain ⟨ei, hei, _, _, _, _, _, _, _, _, hwit⟩ :=
        natDiffTerm_ne_zero_spec G edges h htp.2.1 htb hsb htp.1 hsp.1
          (Finset.mem_range.mp hia) (Finset.mem_range.mp hib) hnz
      exact ((dmDiffMatrix_ne_zero_iff G p T S).mpr ⟨_, hwit⟩) hdm]
    simp
  · obtain ⟨ia₀, hia₀, ib₀, hib₀, hnz₀⟩ :=
      natDiffTerm_exists_of_dmDiffMatrix_ne_zero G edges h htp.2.1 hsp.2.1 htb hsb T rfl S rfl hdm
    obtain ⟨ei₀, hei₀, pos₀, hiab₀, ha₀n, hb₀n, heq₀, hins₀, hpos₀, hval₀, hwit₀⟩ :=
      natDiffTerm_ne_zero_spec G edges h htp.2.1 htb hsb htp.1 hsp.1
        (Finset.mem_range.mp hia₀) (Finset.mem_range.mp hib₀) hnz₀
    have huniq : ∀ ia ∈ Finset.range t.length, ∀ ib ∈ Finset.range t.length,
        natDiffTerm n edges t s ia ib ≠ 0 → ia = ia₀ ∧ ib = ib₀ := by
      intro ia hia ib hib hnz
      obtain ⟨ei, _, _, hiab, _, _, heq_e, hins, _, _, _⟩ :=
        natDiffTerm_ne_zero_spec G edges h htp.2.1 htb hsb htp.1 hsp.1
          (Finset.mem_range.mp hia) (Finset.mem_range.mp hib) hnz
      have his := insertSorted_spec (n + ei) (removeTwoIdx t ia ib) (removeTwoIdx_pairwise htp.2.1)
      have his₀ := insertSorted_spec (n + ei₀) (removeTwoIdx t ia₀ ib₀)
        (removeTwoIdx_pairwise htp.2.1)
      rw [hins] at his; rw [hins₀] at his₀
      have he_eq : ei = ei₀ := by
        by_contra hne
        have hnotT : n + ei ∉ t := fun htmem ↦
          his.1 ((removeTwoIdx_mem_of_lt htnd (Finset.mem_range.mp hia)
            (Finset.mem_range.mp hib)).mpr ⟨htmem, by omega, by omega⟩)
        have hmem_rm : n + ei ∈ removeTwoIdx t ia₀ ib₀ := by
          rcases (his₀.2.2.1 (n + ei)).mp ((his.2.2.1 (n + ei)).mpr (Or.inl rfl)) with heq | hrm
          · exact absurd (by omega : ei = ei₀) hne
          · exact hrm
        exact hnotT ((removeTwoIdx_mem_of_lt htnd (Finset.mem_range.mp hia₀)
          (Finset.mem_range.mp hib₀)).mp hmem_rm).1
      subst he_eq
      have hpeq := heq_e.symm.trans heq₀
      exact ⟨(List.Nodup.getElem_inj_iff htnd).mp (congrArg Prod.fst hpeq),
        (List.Nodup.getElem_inj_iff htnd).mp (congrArg Prod.snd hpeq)⟩
    rw [Finset.sum_eq_single ia₀
        (fun ia hia hne ↦ Finset.sum_eq_zero fun ib hib ↦ by
          by_contra hnz; exact hne (huniq ia hia ib hib hnz).1)
        (fun h' ↦ absurd hia₀ h'),
      Finset.sum_eq_single ib₀
        (fun ib hib hne ↦ by
          by_contra hnz; exact hne (huniq ia₀ hia₀ ib hib hnz).2)
        (fun h' ↦ absurd hib₀ h'),
      hval₀]
    let e₀ := edgeOrderIso G edges h ⟨ei₀, hei₀⟩
    rw [dmDiffMatrix_apply_eq G p T S e₀ hwit₀.1 hwit₀.2.1 hwit₀.2.2.1 hwit₀.2.2.2]
    have hv₀ := edgeOrderIso_apply_val G edges h ⟨ei₀, hei₀⟩; rw [heq₀] at hv₀
    have hlt_a : dmLtCount T.val (toLex (Sum.inl e₀.val.1)) = ia₀ := by
      have hv1 : e₀.val.1.val = t[ia₀]'(Finset.mem_range.mp hia₀) := congrArg Prod.fst hv₀
      have : toLex (Sum.inl e₀.val.1) =
          eo ⟨t[ia₀]'(Finset.mem_range.mp hia₀),
            htb _ (List.getElem_mem (Finset.mem_range.mp hia₀))⟩ := by
        simp only [eo, genOrderIso, Equiv.coe_fn_mk, ha₀n, ↓reduceDIte]
        exact congrArg (toLex ∘ Sum.inl) (Fin.ext hv1)
      rw [this]
      exact dmLtCount_listToGenFinset G edges h t htp.2.1 htb ia₀ (Finset.mem_range.mp hia₀)
    have hlt_b : dmLtCount T.val (toLex (Sum.inl e₀.val.2)) = ib₀ := by
      have hv2 : e₀.val.2.val = t[ib₀]'(Finset.mem_range.mp hib₀) := congrArg Prod.snd hv₀
      have : toLex (Sum.inl e₀.val.2) =
          eo ⟨t[ib₀]'(Finset.mem_range.mp hib₀),
            htb _ (List.getElem_mem (Finset.mem_range.mp hib₀))⟩ := by
        simp only [eo, genOrderIso, Equiv.coe_fn_mk, hb₀n, ↓reduceDIte]
        exact congrArg (toLex ∘ Sum.inl) (Fin.ext hv2)
      rw [this]
      exact dmLtCount_listToGenFinset G edges h t htp.2.1 htb ib₀ (Finset.mem_range.mp hib₀)
    have hlt_e : dmLtCount S.val (toLex (Sum.inr e₀)) = pos₀ := by
      have his₀ := insertSorted_spec (n + ei₀) (removeTwoIdx t ia₀ ib₀)
        (removeTwoIdx_pairwise htp.2.1)
      rw [hins₀] at his₀
      obtain ⟨je, hje, hjeq⟩ := List.mem_iff_getElem.mp ((his₀.2.2.1 (n + ei₀)).mpr (Or.inl rfl))
      have : toLex (Sum.inr e₀) =
          genOrderIso G edges h ⟨s[je], hsb _ (List.getElem_mem hje)⟩ := by
        simp [genOrderIso, show ¬(n + ei₀ < n) by omega, hjeq, e₀]
      rw [this]
      change dmLtCount (listToGenFinset G edges h s hsb)
        (genOrderIso G edges h ⟨s[je], hsb _ (List.getElem_mem hje)⟩) = pos₀
      rw [dmLtCount_listToGenFinset G edges h s hsp.2.1 hsb je hje]
      have hje_len : je = (s.filter (· < n + ei₀)).length := by
        have hflt := list_filter_lt_getElem_eq_take s je hje hsp.2.1
        rw [hjeq] at hflt
        rw [hflt, List.length_take_of_le (le_of_lt hje)]
      have hperm : (s.filter (· < n + ei₀)).Perm
          ((removeTwoIdx t ia₀ ib₀).filter (· < n + ei₀)) :=
        (List.perm_ext_iff_of_nodup (hsnd.filter _)
          (((removeTwoIdx_pairwise htp.2.1).imp fun h' ↦ ne_of_lt h').filter _)).mpr fun z ↦ by
          simp only [List.mem_filter, his₀.2.2.1 z]
          exact ⟨fun ⟨hz, hl⟩ ↦ hz.elim (fun heq ↦ absurd (heq ▸ hl) (by simp)) (⟨·, hl⟩),
            fun ⟨hr, hl⟩ ↦ ⟨Or.inr hr, hl⟩⟩
      rw [hje_len, hperm.length_eq, hpos₀]
    rw [hlt_a, hlt_b, hlt_e]
    split_ifs with hev
    · rw [Even.neg_one_pow (Nat.even_iff.mpr (by simpa [beq_iff_eq] using hev))]; norm_num
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by simp only [beq_iff_eq] at hev; omega))]; norm_num

end LieCohomology.Compute
