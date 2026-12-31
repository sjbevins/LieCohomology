/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.GraphCertDiff

/-!
# Soundness of pure `ℕ`/`ℤ` Dani–Mainkar degree certificates

Connects the computable boolean verifier `LieCohomology.Compute.verifyGraphDegreeCerts` to the
matrix rank of `ceDiffMatrix (dmStructConst k G) p` and
`essDiffMatrixOf G Equiv.refl (dmStructConst k G) p` over any `[Field k] [CharZero k]`.

Main theorems:

* `DaniMainkar.rank_dmDiffMatrix_eq_of_natCerts`
* `DaniMainkar.rank_essDiffMatrix_eq_of_natCerts`
-/

@[expose] public section

namespace LieCohomology.Compute

open DaniMainkar DaniMainkar.Literature

private lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (f : α → ℕ) : (l.map f).sum = l.toFinset.sum f := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), ih hnd.2]

private lemma rank_eq_zero_of_isEmpty_row {k : Type} [Field k] {m n : Type}
    [IsEmpty m] [Finite n] (M : Matrix m n k) : M.rank = 0 := by
  let _ := Fintype.ofFinite n
  have h0 : M = 0 := by ext i; exact IsEmpty.elim ‹_› i
  rw [h0, Matrix.rank_zero]

private lemma rank_eq_zero_of_isEmpty_col {k : Type} [Field k] {m n : Type}
    [Finite m] [Finite n] [IsEmpty n] (M : Matrix m n k) : M.rank = 0 := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have h0 : M = 0 := by ext _ j; exact IsEmpty.elim ‹_› j
  rw [h0, Matrix.rank_zero]

lemma bucketInsert_spec (md : List ℕ) (s : List ℕ) (bs : List (List ℕ × List (List ℕ)))
    (hkeys : (bs.map Prod.fst).Nodup) :
    ((bucketInsert md s bs).map Prod.fst).Nodup ∧
    (∀ k, (∃ vs, (k, vs) ∈ bucketInsert md s bs) ↔ k = md ∨ ∃ vs, (k, vs) ∈ bs) ∧
    (∀ k vs, (k, vs) ∈ bucketInsert md s bs →
      (if k = md then (∀ x, x ∈ vs ↔ x = s ∨ ∃ vs₀, (k, vs₀) ∈ bs ∧ x ∈ vs₀)
       else (k, vs) ∈ bs)) := by
  induction bs with
  | nil =>
    refine ⟨by simp [bucketInsert], fun k ↦ by simp [bucketInsert], fun k vs hmem ↦ ?_⟩
    simp only [bucketInsert, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem; simp
  | cons p rest ih =>
    obtain ⟨k0, vs0⟩ := p
    rw [List.map_cons, List.nodup_cons] at hkeys
    unfold bucketInsert
    by_cases hkm : k0 = md
    · subst hkm
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨hkeys, fun k ↦ by
        simp only [List.mem_cons, Prod.mk.injEq]
        exact ⟨fun ⟨vs, hv⟩ ↦ hv.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr ⟨vs, Or.inr h⟩),
          fun h ↦ h.elim (fun hk ↦ ⟨s :: vs0, Or.inl ⟨hk, rfl⟩⟩)
            (fun ⟨vs, hv⟩ ↦ hv.elim (fun h' ↦ ⟨s :: vs0, Or.inl ⟨h'.1, rfl⟩⟩)
              (fun h' ↦ ⟨vs, Or.inr h'⟩))⟩,
        fun k vs hmem ↦ ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmem'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [↓reduceIte, List.mem_cons]
        intro x; constructor
        · intro hx
          exact hx.elim Or.inl (fun h' ↦ Or.inr ⟨vs0, Or.inl rfl, h'⟩)
        · rintro (rfl | ⟨vs', hv', hx⟩)
          · exact Or.inl rfl
          · rcases hv' with heq' | hv''
            · exact Or.inr ((Prod.mk.inj heq').2 ▸ hx)
            · exact absurd (List.mem_map_of_mem (f := Prod.fst) hv'') hkeys.1
      · by_cases hk : k = k0
        · subst hk; exact absurd (List.mem_map_of_mem (f := Prod.fst) hmem') hkeys.1
        · simp [hk, List.mem_cons_of_mem _ hmem']
    · have hbf : (k0 == md) = false := beq_false_of_ne hkm
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hnd', hex', hget'⟩ := ih hkeys.2
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hnd'⟩
        obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
        have hq1 : q.1 = k0 := hqf
        have hq' : (k0, q.2) ∈ bucketInsert md s rest := by rwa [← hq1]
        rcases (hex' k0).mp ⟨q.2, hq'⟩ with heq | ⟨vs', hvs'⟩
        · exact hkm heq
        · exact hkeys.1 (List.mem_map.mpr ⟨(k0, vs'), hvs', rfl⟩)
      · intro k; constructor
        · rintro ⟨vs, hvs⟩
          rcases List.mem_cons.mp hvs with heq | hvs'
          · exact Or.inr ⟨vs0, (Prod.mk.inj heq).1 ▸ List.mem_cons_self ..⟩
          · rcases (hex' k).mp ⟨vs, hvs'⟩ with rfl | ⟨vs', hvs''⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨vs', List.mem_cons_of_mem _ hvs''⟩
        · rintro (rfl | ⟨vs, hvs⟩)
          · obtain ⟨vs', hvs'⟩ := (hex' k).mpr (Or.inl rfl)
            exact ⟨vs', List.mem_cons_of_mem _ hvs'⟩
          · rcases List.mem_cons.mp hvs with heq | hvs'
            · exact ⟨vs0, (Prod.mk.inj heq).1 ▸ List.mem_cons_self ..⟩
            · obtain ⟨vs', hvs''⟩ := (hex' k).mpr (Or.inr ⟨vs, hvs'⟩)
              exact ⟨vs', List.mem_cons_of_mem _ hvs''⟩
      · intro k vs hmem
        rcases List.mem_cons.mp hmem with heq | hmem'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp [hkm]
        · have hg := hget' k vs hmem'
          split_ifs at hg ⊢ with hk
          · intro x; rw [hg x]; constructor
            · rintro (rfl | ⟨vs', hv', hx⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨vs', List.mem_cons_of_mem _ hv', hx⟩
            · rintro (rfl | ⟨vs', hv', hx⟩)
              · exact Or.inl rfl
              · rcases List.mem_cons.mp hv' with heq' | hv''
                · exact absurd ((Prod.mk.inj heq').1.symm.trans hk) hkm
                · exact Or.inr ⟨vs', hv'', hx⟩
          · exact List.mem_cons_of_mem _ hg

private lemma bucketInsert_nodup (md : List ℕ) (s : List ℕ)
    (bs : List (List ℕ × List (List ℕ)))
    (hinv : ∀ m vs, (m, vs) ∈ bs → vs.Nodup ∧ s ∉ vs) :
    ∀ m vs, (m, vs) ∈ bucketInsert md s bs → vs.Nodup := by
  induction bs with
  | nil =>
    intro m vs hmem
    simp only [bucketInsert, List.mem_singleton, Prod.mk.injEq] at hmem
    rw [hmem.2]; exact List.nodup_singleton s
  | cons p rest ih =>
    obtain ⟨k0, vs0⟩ := p
    intro m vs hmem
    unfold bucketInsert at hmem
    by_cases hkm : k0 = md
    · subst hkm; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · rw [(Prod.mk.inj heq).2, List.nodup_cons]
        have h0 := hinv k0 vs0 (List.mem_cons_self ..)
        exact ⟨h0.2, h0.1⟩
      · exact (hinv m vs (List.mem_cons_of_mem _ hmem')).1
    · have hbf : (k0 == md) = false := beq_false_of_ne hkm
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · rw [(Prod.mk.inj heq).2]; exact (hinv k0 vs0 (List.mem_cons_self ..)).1
      · exact ih (fun m' vs' hm' ↦ hinv m' vs' (List.mem_cons_of_mem _ hm')) m vs hmem'

lemma groupByMdeg_spec (n : ℕ) (edges : List (ℕ × ℕ)) (ss : List (List ℕ)) (hnd : ss.Nodup) :
    let bs := groupByMdeg n edges ss
    (bs.map Prod.fst).Nodup ∧
    (∀ md, (∃ vs, (md, vs) ∈ bs) ↔ ∃ s ∈ ss, natMdeg n edges s = md) ∧
    (∀ md vs, (md, vs) ∈ bs → vs.Nodup ∧ ∀ s, s ∈ vs ↔ s ∈ ss ∧ natMdeg n edges s = md) := by
  induction ss with
  | nil => simp [groupByMdeg]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hkeys, hex, hget⟩ := ih hnd.2
    obtain ⟨hkeys', hex', hget'⟩ := bucketInsert_spec (natMdeg n edges a) a
      (groupByMdeg n edges as) hkeys
    refine ⟨hkeys', fun md ↦ ?_, fun md vs hmem ↦ ?_⟩
    · change (∃ vs, (md, vs) ∈ bucketInsert (natMdeg n edges a) a (groupByMdeg n edges as)) ↔ _
      rw [hex' md, hex md]
      exact ⟨fun h ↦ h.elim (fun hm ↦ ⟨a, List.mem_cons_self .., hm.symm⟩)
          (fun ⟨s, hs, hm⟩ ↦ ⟨s, List.mem_cons_of_mem _ hs, hm⟩),
        fun ⟨s, hs, hm⟩ ↦ (List.mem_cons.mp hs).elim
          (fun heq ↦ Or.inl (hm.symm.trans (congrArg _ heq)))
          (fun hs' ↦ Or.inr ⟨s, hs', hm⟩)⟩
    · have hg := hget' md vs hmem
      have hvsnd : vs.Nodup := bucketInsert_nodup (natMdeg n edges a) a (groupByMdeg n edges as)
        (fun m vs' hm' ↦ ⟨(hget m vs' hm').1, fun ha ↦
          hnd.1 ((hget m vs' hm').2 a |>.mp ha).1⟩) md vs hmem
      by_cases hmd : md = natMdeg n edges a
      · subst hmd; simp only [↓reduceIte] at hg
        refine ⟨hvsnd, fun s ↦ by
          rw [hg s]; constructor
          · rintro (rfl | ⟨vs0, hv0, hx⟩)
            · exact ⟨List.mem_cons_self .., rfl⟩
            · exact ⟨List.mem_cons_of_mem _ ((hget _ vs0 hv0).2 s |>.mp hx).1,
                ((hget _ vs0 hv0).2 s |>.mp hx).2⟩
          · rintro ⟨hs', hm'⟩
            rcases List.mem_cons.mp hs' with rfl | hs''
            · exact Or.inl rfl
            · obtain ⟨vs0, hv0⟩ := (hex _).mpr ⟨s, hs'', hm'⟩
              exact Or.inr ⟨vs0, hv0, (hget _ vs0 hv0).2 s |>.mpr ⟨hs'', hm'⟩⟩⟩
      · simp only [hmd, ↓reduceIte] at hg
        obtain ⟨_, hvsmem⟩ := hget md vs hg
        refine ⟨hvsnd, fun s ↦ by
          rw [hvsmem s]; constructor
          · rintro ⟨hs', hm'⟩; exact ⟨List.mem_cons_of_mem _ hs', hm'⟩
          · rintro ⟨hs', hm'⟩
            exact (List.mem_cons.mp hs').elim
              (fun heq ↦ absurd (heq ▸ hm').symm hmd) (⟨·, hm'⟩)⟩

lemma list_find?_fst_mem {α β : Type*} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α) :
    match l.find? (fun p ↦ p.1 == a) with
    | some p => p ∈ l ∧ p.1 = a
    | none => ∀ p ∈ l, p.1 ≠ a := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.find?_cons]
    by_cases h : hd.1 = a
    · simp [h]
    · have hbf : (hd.1 == a) = false := beq_false_of_ne h
      simp only [hbf]
      cases hres : tl.find? (fun p ↦ p.1 == a) with
      | none =>
        rw [hres] at ih; intro p hp
        exact (List.mem_cons.mp hp).elim (· ▸ h) (ih p)
      | some p =>
        rw [hres] at ih; exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩

lemma checkDistinctMds_nodup {l : List (List ℕ)} (h : checkDistinctMds l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    unfold checkDistinctMds at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private def finLengthEquivMem {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (hnd : l.Nodup) :
    Fin l.length ≃ { x // x ∈ l } where
  toFun i := ⟨l[i.val], List.getElem_mem i.isLt⟩
  invFun x := ⟨l.idxOf x.val, List.idxOf_lt_length_iff.mpr x.property⟩
  left_inv i := Fin.ext (hnd.idxOf_getElem i.val i.isLt)
  right_inv x := Subtype.ext (List.getElem_idxOf _)

private lemma verifyBucket_rank_eq {k : Type} [Field k] [CharZero k] {n : ℕ}
    (edges : List (ℕ × ℕ)) (certs : List BlockCert)
    (rBuckets : List (List ℕ × List (List ℕ))) (hrKeys : (rBuckets.map Prod.fst).Nodup)
    (md : List ℕ) (cList rList : List (List ℕ)) (hrb : (md, rList) ∈ rBuckets)
    (hvb : verifyBucket n edges certs rBuckets md cList = true) :
    ((listToMatrix rList.length cList.length
      (rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s)).map
        (Int.cast : ℤ → k)).rank =
      match certs.find? (fun c ↦ c.md == md) with
      | some c => c.r
      | none => 0 := by
  unfold verifyBucket at hvb
  have hfind_r := list_find?_fst_mem rBuckets md
  cases hfr : rBuckets.find? (fun p ↦ p.1 == md) with
  | none => rw [hfr] at hfind_r; exact absurd rfl (hfind_r (md, rList) hrb)
  | some p0 =>
    rw [hfr] at hfind_r hvb; dsimp only at hvb
    obtain ⟨hp0_mem, hp0_eq⟩ := hfind_r
    have hp0_eq' : p0 = (md, rList) := by
      have hmem1 : (md, p0.2) ∈ rBuckets := hp0_eq ▸ hp0_mem
      obtain ⟨i1, hi1, h1⟩ := List.mem_iff_getElem.mp hmem1
      obtain ⟨i2, hi2, h2⟩ := List.mem_iff_getElem.mp hrb
      have hi12 : i1 = i2 := (List.Nodup.getElem_inj_iff hrKeys).mp (by
        have ha : (rBuckets.map Prod.fst)[i1]'(by simp [hi1]) = md := by simp [h1]
        have hb : (rBuckets.map Prod.fst)[i2]'(by simp [hi2]) = md := by simp [h2]
        exact ha.trans hb.symm)
      subst hi12
      have heq : (md, p0.2) = (md, rList) := h1.symm.trans h2
      exact Prod.ext hp0_eq (Prod.mk.inj heq).2
    subst hp0_eq'
    cases hfc : certs.find? (fun c ↦ c.md == md) with
    | none =>
      rw [hfc] at hvb; simp only [List.all_eq_true, beq_iff_eq] at hvb
      have hzero : ((listToMatrix rList.length cList.length
          (rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s)).map
          (Int.cast : ℤ → k)) = 0 := by
        ext i j
        have hval := hvb _ (List.mem_map_of_mem (List.getElem_mem i.isLt))
          _ (List.mem_map_of_mem (List.getElem_mem j.isLt))
        have h0 : i.val <
            (rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s).length := by
          simp [i.isLt]
        have h1 : j.val < (cList.map fun s ↦ natDiffEntry n edges rList[i.val] s).length := by
          simp [j.isLt]
        simp only [listToMatrix, Matrix.map_apply, List.getD, List.getElem?_eq_getElem h0,
          List.getElem_map, List.getElem?_eq_getElem h1, Option.getD_some, hval,
          Int.cast_zero, Matrix.zero_apply]
      rw [hzero, Matrix.rank_zero]
    | some c =>
      rw [hfc] at hvb
      exact rank_eq_of_checkIntCert rList.length cList.length c.r c.d₁ c.d₂ _
        c.L c.R c.U c.V hvb

private lemma find?_beq_eq {certs : List BlockCert} {md : List ℕ} {c : BlockCert}
    (h : certs.find? (fun (c' : BlockCert) ↦ c'.md == md) = some c) : c.md = md :=
  beq_iff_eq.mp (List.find?_some (p := fun (c' : BlockCert) ↦ c'.md == md) h)

private lemma cert_find_none_of_not_mem {certs : List BlockCert} {md : List ℕ}
    (h : ∀ c ∈ certs, c.md ≠ md) : certs.find? (fun c ↦ c.md == md) = none := by
  cases hfc : certs.find? (fun c ↦ c.md == md) with
  | none => rfl
  | some c => exact absurd (find?_beq_eq hfc) (h c (List.mem_of_find?_eq_some hfc))

private noncomputable def bucketEquivFull {n : ℕ} (G : SimpleGraph (Fin n))
    (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges) (q : ℕ)
    (μ : Fin n → ℕ) (l : List (List ℕ)) (hnd : l.Nodup)
    (hmem : ∀ s, s ∈ l ↔ s ∈ natSublistsLen q (List.range (n + edges.length)) ∧
      natMdeg n edges s = List.ofFn μ) :
    Fin l.length ≃
      { S : CochainIdx (Fin n ⊕ₗ OrderedEdge G) q // ∀ v, subsetMultideg G S.val v = μ v } :=
  (finLengthEquivMem l hnd).trans
    { toFun := fun ⟨s, hs⟩ ↦
        let ⟨hsl, hsm⟩ := (hmem s).mp hs
        let hsp := (mem_natSublistsLen List.pairwise_lt_range).mp hsl
        let hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        let hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
        ⟨listSubEquivCochainIdx G edges h q ⟨s, hsl⟩, fun v ↦ by
          have hm := natMdeg_eq_ofFn G edges h s hsnd hsb
          rw [hsm] at hm
          simpa [listSubEquivCochainIdx, v.isLt] using (congrArg (fun u ↦ u[v.val]?) hm).symm⟩
      invFun := fun ⟨S, hS⟩ ↦
        let s := (listSubEquivCochainIdx G edges h q).symm S
        let hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
        let hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        let hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
        have heqS : listToGenFinset G edges h s.val hsb = S.val :=
          congrArg Subtype.val ((listSubEquivCochainIdx G edges h q).apply_symm_apply S)
        ⟨s.val, (hmem s.val).mpr ⟨s.property, by
          rw [natMdeg_eq_ofFn G edges h s.val hsnd hsb]; simp_rw [heqS, hS]⟩⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val ((listSubEquivCochainIdx G edges h q).symm_apply_apply
          ⟨s, ((hmem s).mp hs).1⟩)
      right_inv := fun ⟨S, _⟩ ↦ by
        apply Subtype.ext; dsimp only
        exact (listSubEquivCochainIdx G edges h q).apply_symm_apply S }

private noncomputable def bucketEquivEss {n : ℕ} (G : SimpleGraph (Fin n))
    (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges) (q : ℕ)
    (μ : Fin n → ℕ) (l : List (List ℕ)) (hnd : l.Nodup)
    (hmem : ∀ s, s ∈ l ↔
      (s ∈ natSublistsLen q (List.range (n + edges.length)) ∧
        (natMdeg n edges s).all (· ≥ 1) = true) ∧
      natMdeg n edges s = List.ofFn μ) :
    Fin l.length ≃
      { S : EssIdxOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) q //
        ∀ v, subsetMultideg G S.val.val v = μ v } :=
  (finLengthEquivMem l hnd).trans
    { toFun := fun ⟨s, hs⟩ ↦
        let ⟨⟨hsl, hse⟩, hsm⟩ := (hmem s).mp hs
        let hsp := (mem_natSublistsLen List.pairwise_lt_range).mp hsl
        let hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        let hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
        ⟨⟨listSubEquivCochainIdx G edges h q ⟨s, hsl⟩,
          (ess_iff_natMdeg_pos G edges h s hsnd hsb).mp hse⟩, fun v ↦ by
          have hm := natMdeg_eq_ofFn G edges h s hsnd hsb
          rw [hsm] at hm
          simpa [listSubEquivCochainIdx, v.isLt] using (congrArg (fun u ↦ u[v.val]?) hm).symm⟩
      invFun := fun ⟨S, hS⟩ ↦
        let s := (listSubEquivCochainIdx G edges h q).symm S.val
        let hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
        let hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        let hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
        have heqS : listToGenFinset G edges h s.val hsb = S.val.val :=
          congrArg Subtype.val ((listSubEquivCochainIdx G edges h q).apply_symm_apply S.val)
        ⟨s.val, (hmem s.val).mpr ⟨⟨s.property,
            (ess_iff_natMdeg_pos G edges h s.val hsnd hsb).mpr (by rw [heqS]; exact S.property)⟩,
          by rw [natMdeg_eq_ofFn G edges h s.val hsnd hsb]; simp_rw [heqS, hS]⟩⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val ((listSubEquivCochainIdx G edges h q).symm_apply_apply
          ⟨s, ((hmem s).mp hs).1.1⟩)
      right_inv := fun ⟨S, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        exact (listSubEquivCochainIdx G edges h q).apply_symm_apply S.val }

private lemma sum_certs_eq_sum_multideg {n p : ℕ} (certs : List BlockCert)
    (hcerts_nd : (certs.map (·.md)).Nodup)
    (hcert_bound : ∀ c ∈ certs, c.md.length = n ∧ ∀ x ∈ c.md, x < p + 2) :
    (∑ μ : Fin n → Fin (p + 2),
      match certs.find? (fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val)) with
      | some c => c.r
      | none => 0) = (certs.map (·.r)).sum := by
  classical
  rw [list_sum_map_eq_finset_sum certs (hcerts_nd.of_map _) (·.r)]
  have hsub : (Finset.univ.filter fun μ : Fin n → Fin (p + 2) ↦
      (certs.find? fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val)).isSome).sum
        (fun μ ↦ match certs.find? fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val) with
          | some c => c.r | none => 0) =
      ∑ μ : Fin n → Fin (p + 2),
        match certs.find? fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val) with
        | some c => c.r | none => 0 :=
    Finset.sum_subset (Finset.subset_univ _) fun μ _ hnot ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
        not_exists] at hnot
      cases hfc : certs.find? fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val) with
      | none => rfl
      | some c => exact absurd hfc (hnot c)
  rw [← hsub]
  refine Finset.sum_bij (fun μ hμ ↦ (certs.find? fun c ↦
      c.md == List.ofFn (fun v ↦ (μ v).val)).get (Finset.mem_filter.mp hμ).2)
    (fun μ hμ ↦ List.mem_toFinset.mpr (List.mem_of_find?_eq_some (Option.some_get _).symm))
    (fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ by
      have h1 := find?_beq_eq (Option.some_get (Finset.mem_filter.mp hμ₁).2).symm
      have h2 := find?_beq_eq (Option.some_get (Finset.mem_filter.mp hμ₂).2).symm
      rw [heq] at h1
      funext v; apply Fin.ext
      simpa [v.isLt] using congrArg (fun l ↦ l[v.val]?) (h1.symm.trans h2))
    (fun c hc ↦ by
      obtain ⟨hlen, hbd⟩ := hcert_bound c (List.mem_toFinset.mp hc)
      let μ : Fin n → Fin (p + 2) := fun v ↦
        ⟨c.md[v.val]'(by omega), hbd _ (List.getElem_mem (by omega))⟩
      have hof : List.ofFn (fun v : Fin n ↦ (μ v).val) = c.md := by
        apply List.ext_getElem (by rw [List.length_ofFn, hlen]); intro i _ _; simp [μ]
      have hfc : certs.find? (fun c' ↦ c'.md == List.ofFn (fun v ↦ (μ v).val)) = some c := by
        rw [hof]
        cases hres : certs.find? (fun c' ↦ c'.md == c.md) with
        | none =>
          have hnone := List.find?_eq_none.mp hres
          exact absurd (beq_self_eq_true c.md) (hnone c (List.mem_toFinset.mp hc))
        | some c' =>
          have hc'_eq := find?_beq_eq hres
          obtain ⟨i1, hi1, h1⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hres)
          obtain ⟨i2, hi2, h2⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
          have hi12 : i1 = i2 := (List.Nodup.getElem_inj_iff hcerts_nd).mp (by
            have ha : (certs.map (·.md))[i1]'(by simp [hi1]) = c.md := by simp [h1, hc'_eq]
            have hb : (certs.map (·.md))[i2]'(by simp [hi2]) = c.md := by simp [h2]
            exact ha.trans hb.symm)
          subst hi12; rw [h1.symm.trans h2]
      exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, by simp [hfc]⟩, by simp [hfc]⟩)
    (fun μ hμ ↦ by
      have hs : (certs.find? fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val)).isSome = true :=
        (Finset.mem_filter.mp hμ).2
      have hget := Option.some_get hs
      conv_lhs => rw [← hget])

private lemma cert_bound_of_rBuckets {n p : ℕ} (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ))
    (h : EdgesMatchGraph G edges) (certs : List BlockCert) (rows : List (List ℕ))
    (hrEx : ∀ md, (∃ vs, (md, vs) ∈ groupByMdeg n edges rows) ↔
      ∃ s ∈ rows, natMdeg n edges s = md)
    (hrows_sub : ∀ s ∈ rows, s ∈ natSublistsLen (p + 1) (List.range (n + edges.length)))
    (hcerts_mem : ∀ c ∈ certs, ∃ b ∈ groupByMdeg n edges rows, b.1 = c.md) :
    ∀ c ∈ certs, c.md.length = n ∧ ∀ x ∈ c.md, x < p + 2 := by
  intro c hc
  obtain ⟨b, hb, hbeq⟩ := hcerts_mem c hc
  obtain ⟨t, ht, htm⟩ := (hrEx b.1).mp ⟨b.2, hb⟩
  have htp := (mem_natSublistsLen List.pairwise_lt_range).mp (hrows_sub t ht)
  have htb := fun x hx ↦ List.mem_range.mp (htp.2.2 x hx)
  have htnd := htp.2.1.imp fun hlt ↦ ne_of_lt hlt
  have hm_eq : c.md = List.ofFn (fun v : Fin n ↦
      subsetMultideg G (listToGenFinset G edges h t htb) v) := by
    rw [← hbeq, ← htm, natMdeg_eq_ofFn G edges h t htnd htb]
  rw [hm_eq]
  refine ⟨List.length_ofFn, fun x hx ↦ ?_⟩
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hx
  have hle : subsetMultideg G (listToGenFinset G edges h t htb) v ≤ p + 1 := by
    calc (listToGenFinset G edges h t htb).sum (fun y ↦ genMultideg G y v)
        ≤ (listToGenFinset G edges h t htb).sum (fun _ ↦ 1) := Finset.sum_le_sum fun y _ ↦ by
          cases hy : ofLex y with
          | inl u => simp only [genMultideg, hy]; split_ifs <;> omega
          | inr e =>
            simp only [genMultideg, hy]
            have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
            split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hne
            · omega
            · omega
            · omega
      _ = p + 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            card_listToGenFinset G edges h t htnd htb, htp.1]
  omega

private lemma block_rank_full_eq {k : Type} [Field k] [CharZero k] {n : ℕ}
    (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges)
    (p : ℕ) (certs : List BlockCert) (targetRank : ℕ)
    (hv : verifyGraphDegreeCerts n edges p false certs targetRank = true) :
    (∑ μ : Fin n → Fin (p + 2),
      ((ceDiffMatrix (dmStructConst k G) p).submatrix
        (Subtype.val : { T : CochainIdx (Fin n ⊕ₗ OrderedEdge G) (p + 1) //
          ∀ v, subsetMultideg G T.val v = (μ v).val } → _)
        (Subtype.val : { S : CochainIdx (Fin n ⊕ₗ OrderedEdge G) p //
          ∀ v, subsetMultideg G S.val v = (μ v).val } → _)).rank) = targetRank := by
  classical
  let cols := natSublistsLen p (List.range (n + edges.length))
  let rows := natSublistsLen (p + 1) (List.range (n + edges.length))
  unfold verifyGraphDegreeCerts at hv
  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_true, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨_, hdist⟩, hcerts_mem⟩, hbuckets_ok⟩, hsum_eq⟩ := hv
  obtain ⟨_, hcEx, hcGet⟩ := groupByMdeg_spec n edges cols
    (natSublistsLen_nodup p _ List.pairwise_lt_range)
  obtain ⟨hrKeys, hrEx, hrGet⟩ := groupByMdeg_spec n edges rows
    (natSublistsLen_nodup (p + 1) _ List.pairwise_lt_range)
  have hcerts_nd := checkDistinctMds_nodup hdist
  have hcb_eq : ∀ μ : Fin n → Fin (p + 2),
      ((ceDiffMatrix (dmStructConst k G) p).submatrix
        (Subtype.val : { T : CochainIdx (Fin n ⊕ₗ OrderedEdge G) (p + 1) //
          ∀ v, subsetMultideg G T.val v = (μ v).val } → _)
        (Subtype.val : { S : CochainIdx (Fin n ⊕ₗ OrderedEdge G) p //
          ∀ v, subsetMultideg G S.val v = (μ v).val } → _)).rank =
      match certs.find? (fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val)) with
      | some c => c.r | none => 0 := by
    intro μ
    let md := List.ofFn (fun v : Fin n ↦ (μ v).val)
    by_cases hcb_ex : ∃ cList, (md, cList) ∈ groupByMdeg n edges cols
    · obtain ⟨cList, hcb⟩ := hcb_ex
      by_cases hrb_ex : ∃ rList, (md, rList) ∈ groupByMdeg n edges rows
      · obtain ⟨rList, hrb⟩ := hrb_ex
        have hmrk := verifyBucket_rank_eq (k := k) edges certs (groupByMdeg n edges rows)
          hrKeys md cList rList hrb (hbuckets_ok (md, cList) hcb)
        let eR := bucketEquivFull G edges h (p + 1) (fun v ↦ (μ v).val) rList
          (hrGet md rList hrb).1 (hrGet md rList hrb).2
        let eC := bucketEquivFull G edges h p (fun v ↦ (μ v).val) cList
          (hcGet md cList hcb).1 (hcGet md cList hcb).2
        rw [← rank_submatrix_equiv_eq _ eR eC, ← hmrk]
        congr 1; ext i j
        have hti := ((hrGet md rList hrb).2 rList[i.val] |>.mp (List.getElem_mem i.isLt)).1
        have hsj := ((hcGet md cList hcb).2 cList[j.val] |>.mp (List.getElem_mem j.isLt)).1
        change ceDiffMatrix (dmStructConst k G) p
            (listSubEquivCochainIdx G edges h (p + 1) ⟨rList[i.val], hti⟩)
            (listSubEquivCochainIdx G edges h p ⟨cList[j.val], hsj⟩) =
          (((rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s).getD i.val []).getD
            j.val 0 : k)
        have h0 : i.val <
            (rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s).length := by
          simp [i.isLt]
        have h1 : j.val < (cList.map fun s ↦ natDiffEntry n edges rList[i.val] s).length := by
          simp [j.isLt]
        simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem_map,
          List.getElem?_eq_getElem h1, Option.getD_some]
        exact (natDiffEntry_eq_dmDiffMatrix (k := k) G edges h p rList[i.val] cList[j.val]
          hti hsj).symm
      · rw [cert_find_none_of_not_mem fun c hc heq ↦ by
          obtain ⟨_, ⟨b, hb, hbeq⟩⟩ := hcerts_mem c hc
          exact hrb_ex ⟨b.2, by rwa [show md = b.1 from heq.symm.trans hbeq.symm]⟩]
        have : IsEmpty { T : CochainIdx (Fin n ⊕ₗ OrderedEdge G) (p + 1) //
            ∀ v, subsetMultideg G T.val v = (μ v).val } := ⟨fun ⟨T, hT⟩ ↦ by
          let s := (listSubEquivCochainIdx G edges h (p + 1)).symm T
          have hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
          have hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
          have heqT : listToGenFinset G edges h s.val hsb = T.val :=
            congrArg Subtype.val ((listSubEquivCochainIdx G edges h (p + 1)).apply_symm_apply T)
          exact hrb_ex ((hrEx md).mpr ⟨s.val, s.property, by
            rw [natMdeg_eq_ofFn G edges h s.val (hsp.2.1.imp fun h' ↦ ne_of_lt h') hsb]
            simp_rw [heqT, hT]; rfl⟩)⟩
        exact rank_eq_zero_of_isEmpty_row _
    · rw [cert_find_none_of_not_mem fun c hc heq ↦ by
        obtain ⟨⟨b, hb, hbeq⟩, _⟩ := hcerts_mem c hc
        exact hcb_ex ⟨b.2, by rwa [show md = b.1 from heq.symm.trans hbeq.symm]⟩]
      have : IsEmpty { S : CochainIdx (Fin n ⊕ₗ OrderedEdge G) p //
          ∀ v, subsetMultideg G S.val v = (μ v).val } := ⟨fun ⟨S, hS⟩ ↦ by
        let s := (listSubEquivCochainIdx G edges h p).symm S
        have hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
        have hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        have heqS : listToGenFinset G edges h s.val hsb = S.val :=
          congrArg Subtype.val ((listSubEquivCochainIdx G edges h p).apply_symm_apply S)
        exact hcb_ex ((hcEx md).mpr ⟨s.val, s.property, by
          rw [natMdeg_eq_ofFn G edges h s.val (hsp.2.1.imp fun h' ↦ ne_of_lt h') hsb]
          simp_rw [heqS, hS]; rfl⟩)⟩
      exact rank_eq_zero_of_isEmpty_col _
  simp_rw [hcb_eq]
  rw [sum_certs_eq_sum_multideg certs hcerts_nd
    (cert_bound_of_rBuckets G edges h certs rows hrEx (fun _ hs ↦ hs)
      (fun c hc ↦ (hcerts_mem c hc).2)), hsum_eq]

private lemma block_rank_ess_eq {k : Type} [Field k] [CharZero k] {n : ℕ}
    (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges)
    (p : ℕ) (certs : List BlockCert) (targetRank : ℕ)
    (hv : verifyGraphDegreeCerts n edges p true certs targetRank = true) :
    (∑ μ : Fin n → Fin (p + 2),
      ((essDiffMatrixOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) (dmStructConst k G) p).submatrix
        (Subtype.val : { T : EssIdxOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) (p + 1) //
          ∀ v, subsetMultideg G T.val.val v = (μ v).val } → _)
        (Subtype.val : { S : EssIdxOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) p //
          ∀ v, subsetMultideg G S.val.val v = (μ v).val } → _)).rank) = targetRank := by
  classical
  let filterEss (s : List ℕ) : Bool := (natMdeg n edges s).all (· ≥ 1)
  let cols := (natSublistsLen p (List.range (n + edges.length))).filter filterEss
  let rows := (natSublistsLen (p + 1) (List.range (n + edges.length))).filter filterEss
  unfold verifyGraphDegreeCerts at hv
  simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨_, hdist⟩, hcerts_mem⟩, hbuckets_ok⟩, hsum_eq⟩ := hv
  obtain ⟨_, hcEx, hcGet⟩ := groupByMdeg_spec n edges cols
    ((natSublistsLen_nodup p _ List.pairwise_lt_range).filter _)
  obtain ⟨hrKeys, hrEx, hrGet⟩ := groupByMdeg_spec n edges rows
    ((natSublistsLen_nodup (p + 1) _ List.pairwise_lt_range).filter _)
  have hcerts_nd := checkDistinctMds_nodup hdist
  have hcb_eq : ∀ μ : Fin n → Fin (p + 2),
      ((essDiffMatrixOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) (dmStructConst k G) p).submatrix
        (Subtype.val : { T : EssIdxOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) (p + 1) //
          ∀ v, subsetMultideg G T.val.val v = (μ v).val } → _)
        (Subtype.val : { S : EssIdxOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) p //
          ∀ v, subsetMultideg G S.val.val v = (μ v).val } → _)).rank =
      match certs.find? (fun c ↦ c.md == List.ofFn (fun v ↦ (μ v).val)) with
      | some c => c.r | none => 0 := by
    intro μ
    let md := List.ofFn (fun v : Fin n ↦ (μ v).val)
    by_cases hcb_ex : ∃ cList, (md, cList) ∈ groupByMdeg n edges cols
    · obtain ⟨cList, hcb⟩ := hcb_ex
      by_cases hrb_ex : ∃ rList, (md, rList) ∈ groupByMdeg n edges rows
      · obtain ⟨rList, hrb⟩ := hrb_ex
        have hmrk := verifyBucket_rank_eq (k := k) edges certs (groupByMdeg n edges rows)
          hrKeys md cList rList hrb (hbuckets_ok (md, cList) hcb)
        let eR := bucketEquivEss G edges h (p + 1) (fun v ↦ (μ v).val) rList
          (hrGet md rList hrb).1 (fun s ↦ by
            simpa [rows, filterEss, md] using (hrGet md rList hrb).2 s)
        let eC := bucketEquivEss G edges h p (fun v ↦ (μ v).val) cList
          (hcGet md cList hcb).1 (fun s ↦ by
            simpa [cols, filterEss, md] using (hcGet md cList hcb).2 s)
        rw [← rank_submatrix_equiv_eq _ eR eC, ← hmrk]
        congr 1; ext i j
        have hti := (List.mem_filter.mp
          ((hrGet md rList hrb).2 rList[i.val] |>.mp (List.getElem_mem i.isLt)).1).1
        have hsj := (List.mem_filter.mp
          ((hcGet md cList hcb).2 cList[j.val] |>.mp (List.getElem_mem j.isLt)).1).1
        change ceDiffMatrix (dmStructConst k G) p
            (listSubEquivCochainIdx G edges h (p + 1) ⟨rList[i.val], hti⟩)
            (listSubEquivCochainIdx G edges h p ⟨cList[j.val], hsj⟩) =
          (((rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s).getD i.val []).getD
            j.val 0 : k)
        have h0 : i.val <
            (rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s).length := by
          simp [i.isLt]
        have h1 : j.val < (cList.map fun s ↦ natDiffEntry n edges rList[i.val] s).length := by
          simp [j.isLt]
        simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem_map,
          List.getElem?_eq_getElem h1, Option.getD_some]
        exact (natDiffEntry_eq_dmDiffMatrix (k := k) G edges h p rList[i.val] cList[j.val]
          hti hsj).symm
      · rw [cert_find_none_of_not_mem fun c hc heq ↦ by
          obtain ⟨_, ⟨b, hb, hbeq⟩⟩ := hcerts_mem c hc
          exact hrb_ex ⟨b.2, by rwa [show md = b.1 from heq.symm.trans hbeq.symm]⟩]
        have : IsEmpty { T : EssIdxOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) (p + 1) //
            ∀ v, subsetMultideg G T.val.val v = (μ v).val } := ⟨fun ⟨T, hT⟩ ↦ by
          let s := (listSubEquivCochainIdx G edges h (p + 1)).symm T.val
          have hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
          have hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
          have hsnd := hsp.2.1.imp fun h' ↦ ne_of_lt h'
          have heqT : listToGenFinset G edges h s.val hsb = T.val.val :=
            congrArg Subtype.val
              ((listSubEquivCochainIdx G edges h (p + 1)).apply_symm_apply T.val)
          exact hrb_ex ((hrEx md).mpr ⟨s.val,
            List.mem_filter.mpr ⟨s.property,
              (ess_iff_natMdeg_pos G edges h s.val hsnd hsb).mpr (by rw [heqT]; exact T.property)⟩,
            by rw [natMdeg_eq_ofFn G edges h s.val hsnd hsb]; simp_rw [heqT, hT]; rfl⟩)⟩
        exact rank_eq_zero_of_isEmpty_row _
    · rw [cert_find_none_of_not_mem fun c hc heq ↦ by
        obtain ⟨⟨b, hb, hbeq⟩, _⟩ := hcerts_mem c hc
        exact hcb_ex ⟨b.2, by rwa [show md = b.1 from heq.symm.trans hbeq.symm]⟩]
      have : IsEmpty { S : EssIdxOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) p //
          ∀ v, subsetMultideg G S.val.val v = (μ v).val } := ⟨fun ⟨S, hS⟩ ↦ by
        let s := (listSubEquivCochainIdx G edges h p).symm S.val
        have hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
        have hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        have hsnd := hsp.2.1.imp fun h' ↦ ne_of_lt h'
        have heqS : listToGenFinset G edges h s.val hsb = S.val.val :=
          congrArg Subtype.val ((listSubEquivCochainIdx G edges h p).apply_symm_apply S.val)
        exact hcb_ex ((hcEx md).mpr ⟨s.val,
          List.mem_filter.mpr ⟨s.property,
            (ess_iff_natMdeg_pos G edges h s.val hsnd hsb).mpr (by rw [heqS]; exact S.property)⟩,
          by rw [natMdeg_eq_ofFn G edges h s.val hsnd hsb]; simp_rw [heqS, hS]; rfl⟩)⟩
      exact rank_eq_zero_of_isEmpty_col _
  simp_rw [hcb_eq]
  rw [sum_certs_eq_sum_multideg certs hcerts_nd
    (cert_bound_of_rBuckets G edges h certs rows hrEx
      (fun _ hs ↦ (List.mem_filter.mp hs).1)
      (fun c hc ↦ (hcerts_mem c hc).2)), hsum_eq]

end LieCohomology.Compute

namespace DaniMainkar

open LieCohomology.Compute DaniMainkar.Literature

/-- Soundness of `verifyGraphDegreeCerts` for the full Chevalley–Eilenberg differential matrix
`ceDiffMatrix (dmStructConst k G) p` over any `[Field k] [CharZero k]`. -/
theorem rank_dmDiffMatrix_eq_of_natCerts {k : Type} [Field k] [CharZero k] {n : ℕ}
    (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges)
    (p : ℕ) (certs : List BlockCert) (targetRank : ℕ)
    (hv : verifyGraphDegreeCerts n edges p false certs targetRank = true) :
    (ceDiffMatrix (dmStructConst k G) p).rank = targetRank := by
  rw [rank_dmDiffMatrix_eq_sum_multideg k G p]
  exact LieCohomology.Compute.block_rank_full_eq G edges h p certs targetRank hv

/-- Soundness of `verifyGraphDegreeCerts` for the essential differential matrix
`essDiffMatrixOf G Equiv.refl (dmStructConst k G) p` over any `[Field k] [CharZero k]`. -/
theorem rank_essDiffMatrix_eq_of_natCerts {k : Type} [Field k] [CharZero k] {n : ℕ}
    (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) (h : EdgesMatchGraph G edges)
    (p : ℕ) (certs : List BlockCert) (targetRank : ℕ)
    (hv : verifyGraphDegreeCerts n edges p true certs targetRank = true) :
    (essDiffMatrixOf G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) (dmStructConst k G) p).rank =
      targetRank := by
  rw [rank_essDiffMatrix_eq_sum_multideg k G p]
  exact LieCohomology.Compute.block_rank_ess_eq G edges h p certs targetRank hv

end DaniMainkar
