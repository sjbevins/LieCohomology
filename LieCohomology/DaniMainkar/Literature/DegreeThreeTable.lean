/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.AtlasCerts.Helper
public import LieCohomology.DaniMainkar.Literature.DegreeThreeCertsSmall
public import LieCohomology.DaniMainkar.Literature.DegreeThreeCerts5P0
public import LieCohomology.DaniMainkar.Literature.DegreeThreeCerts5P1

/-!
# Kernel-verified classification of `β₃(H)` for all graphs on `≤ 5` vertices

Discharges all isomorphism lookup tables and pure-`ℤ` essential rank certificates from
`DegreeThreeData`, `DegreeThreeCertsSmall`, `DegreeThreeCerts5P0`, and `DegreeThreeCerts5P1`
using `decide +kernel` (zero extra axioms), establishing the exact value of
`essentialBetti k G 3` for every finite simple graph `G : SimpleGraph (Fin n)` with `n ≤ 5`
over any characteristic-zero field `k : Type`.
-/

@[expose] public section

namespace DaniMainkar.Literature.DegreeThreeTable

open DaniMainkar DaniMainkar.Literature LieCohomology.Compute
open LieCohomology.Compute.AtlasCerts
open DaniMainkar.Literature.DegreeThreeData

/-! ### Complete list of 34 `Fin 5` certificate entries -/

/-- Essential degree-3 certificates for all 34 canonical `Fin 5` graph classes. -/
def deg3Entries5 : List Deg3Entry :=
  [deg3N5C0, deg3N5C1, deg3N5C2, deg3N5C3, deg3N5C4, deg3N5C5, deg3N5C6, deg3N5C7,
   deg3N5C8, deg3N5C9, deg3N5C10, deg3N5C11, deg3N5C12, deg3N5C13, deg3N5C14, deg3N5C15,
   deg3N5C16, deg3N5C17, deg3N5C18, deg3N5C19, deg3N5C20, deg3N5C21, deg3N5C22, deg3N5C23,
   deg3N5C24, deg3N5C25, deg3N5C26, deg3N5C27, deg3N5C28, deg3N5C29, deg3N5C30, deg3N5C31,
   deg3N5C32, deg3N5C33]

/-! ### Kernel-verified isomorphism lookup tables -/

theorem isoTable3_ok : checkIsoTable 3 canonEdges3 isoTable3 = true := by decide +kernel

theorem isoTable4_ok : checkIsoTable 4 canonEdges4 isoTable4 = true := by decide +kernel

theorem isoTable5_ok : checkIsoTable5 canonEdges5 isoTable5Packed = true := by decide +kernel

/-! ### Kernel-verified essential degree-3 certificates -/

theorem deg3Entries2_ok : checkAllDeg3 2 canonEdges2 canonBeta3V2 deg3Entries2 = true := by
  decide +kernel

theorem deg3Entries3_ok : checkAllDeg3 3 canonEdges3 canonBeta3V3 deg3Entries3 = true := by
  decide +kernel

theorem deg3Entries4_ok : checkAllDeg3 4 canonEdges4 canonBeta3V4 deg3Entries4 = true := by
  decide +kernel

/-- Verify a contiguous slice `[lo, hi)` of canonical `Fin 5` certificate entries. -/
def checkDeg3Slice (canonList : List (List (ℕ × ℕ))) (betas : List ℕ)
    (entries : List Deg3Entry) (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun d ↦
    let i := lo + d
    match canonList[i]?, betas[i]?, entries[i]? with
    | some edges, some b3, some e => e.idx == i && checkDeg3Entry 5 edges b3 e
    | _, _, _ => false

theorem deg3Entries5_a_ok : checkDeg3Slice canonEdges5 canonBeta3V5 deg3Entries5 0 18 = true := by
  decide +kernel

theorem deg3Entries5_b_ok : checkDeg3Slice canonEdges5 canonBeta3V5 deg3Entries5 18 28 = true := by
  decide +kernel

theorem deg3Entries5_c_ok : checkDeg3Slice canonEdges5 canonBeta3V5 deg3Entries5 28 34 = true := by
  decide +kernel

theorem deg3Entries5_ok : checkAllDeg3 5 canonEdges5 canonBeta3V5 deg3Entries5 = true := by
  unfold checkAllDeg3
  have ha := deg3Entries5_a_ok
  have hb := deg3Entries5_b_ok
  have hc := deg3Entries5_c_ok
  simp only [checkDeg3Slice, List.all_eq_true, List.mem_range] at ha hb hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨by decide, by decide⟩, fun i hi ↦ ?_⟩
  have hlen : canonEdges5.length = 34 := by decide
  rw [hlen] at hi
  by_cases h1 : i < 18
  · have h := ha i h1; rw [show 0 + i = i by omega] at h; exact h
  · by_cases h2 : i < 28
    · have h := hb (i - 18) (by omega); rw [show 18 + (i - 18) = i by omega] at h; exact h
    · have h := hc (i - 28) (by omega); rw [show 28 + (i - 28) = i by omega] at h; exact h

/-! ### Soundness of `checkDeg3Entry` and `checkIsoEntry` -/

/-- Exact `essentialBetti` value at degree 3 derived from a verified `Deg3Entry`. -/
lemma essentialBetti_three_of_check {k : Type} [Field k] [CharZero k]
    {n : ℕ} {edges : List (ℕ × ℕ)} {b3 : ℕ} {e : Deg3Entry}
    (hc : checkDeg3Entry n edges b3 e = true) :
    essentialBetti k (graphOfEdges n edges) 3 = b3 := by
  unfold checkDeg3Entry at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hce, hv2⟩, hv3⟩, hess, hsub⟩ := hc
  rw [essentialBetti_eq_ess_ranks k hce 3]
  have hm := edgesMatchGraph_of_check hce
  have hr3 : (essDiffMatrixOf (graphOfEdges n edges)
      (Equiv.refl (Fin n ⊕ₗ OrderedEdge (graphOfEdges n edges)))
      (dmStructConst k (graphOfEdges n edges)) 3).rank = e.r3 :=
    rank_essDiffMatrix_eq_of_natCerts (graphOfEdges n edges) edges hm 3 e.certs3 e.r3 hv3
  have hr2 : (essDiffMatrixOf (graphOfEdges n edges)
      (Equiv.refl (Fin n ⊕ₗ OrderedEdge (graphOfEdges n edges)))
      (dmStructConst k (graphOfEdges n edges)) 2).rank = e.r2 :=
    rank_essDiffMatrix_eq_of_natCerts (graphOfEdges n edges) edges hm 2 e.certs2 e.r2 hv2
  rw [← hess, hr3]
  dsimp only
  rw [hr2, hess, hsub]

/-- Soundness of `checkIsoEntry`: produces a graph isomorphism `G ≃g graphOfEdges n target`
when `G` matches the edge mask `mask`. -/
lemma iso_of_checkIsoEntry {n mask : ℕ} {canonList : List (List (ℕ × ℕ))}
    {cls : ℕ} {perm : List ℕ}
    (G : SimpleGraph (Fin n))
    (hcanon_lt : ∀ edges ∈ canonList, ∀ p ∈ edges, p.1 < p.2)
    (hmask : ∀ (i j : Fin n), i.val < j.val →
      (G.Adj i j ↔ hasEdge (edgesOfMask n mask) i.val j.val = true))
    (hc : checkIsoEntry n mask canonList cls perm = true) :
    ∃ (edges : List (ℕ × ℕ)),
      canonList[cls]? = some edges ∧ Nonempty (G ≃g graphOfEdges n edges) := by
  unfold checkIsoEntry at hc
  cases hget : canonList[cls]? with
  | none => simp [hget] at hc
  | some target =>
    refine ⟨target, rfl, ?_⟩
    have hlt_t : ∀ p ∈ target, p.1 < p.2 :=
      hcanon_lt target (List.mem_of_getElem? hget)
    simp only [hget, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      List.contains_iff_mem] at hc
    obtain ⟨⟨hplen, hsurj⟩, hadj⟩ := hc
    have hlt : ∀ i : Fin n, perm.getD i.val 0 < n := fun i ↦ by
      have hsub : (List.range n).toFinset ⊆ perm.toFinset := fun x hx ↦
        List.mem_toFinset.mpr (hsurj x (List.mem_range.mp (List.mem_toFinset.mp hx)))
      have heq_s : perm.toFinset = (List.range n).toFinset :=
        (Finset.eq_of_subset_of_card_le hsub (by
          rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
          exact (List.toFinset_card_le perm).trans (by rw [hplen]))).symm
      have hmem : perm.getD i.val 0 ∈ perm := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < perm.length)]
        exact List.getElem_mem (by omega)
      exact List.mem_range.mp (List.mem_toFinset.mp (heq_s ▸ List.mem_toFinset.mpr hmem))
    let f : Fin n → Fin n := fun i ↦ ⟨perm.getD i.val 0, hlt i⟩
    have hf_surj : Function.Surjective f := fun y ↦ by
      obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp (hsurj y.val y.isLt)
      refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
      simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hval]
    let e : Fin n ≃ Fin n := Equiv.ofBijective f
      ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, rfl⟩)
    have hpair_mem : ∀ a b : ℕ, a < b → b < n → (a, b) ∈ allPairs n := fun a b hab hbn ↦ by
      simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨a, by omega, b, ⟨hbn, hab⟩, rfl⟩
    have hgraph_adj : ∀ (u v : Fin n), u ≠ v →
        ((graphOfEdges n target).Adj (e u) (e v) ↔
          hasEdge target (e u).val (e v).val = true) := fun u v huv ↦ by
      have hne : e u ≠ e v := e.injective.ne huv
      have hvne : (e u).val ≠ (e v).val := fun h ↦ hne (Fin.ext h)
      unfold hasEdge graphOfEdges
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, hm | hm⟩
        · have hlt' : (e u).val < (e v).val := hlt_t _ hm
          exact ⟨((e u).val, (e v).val), hm, by simp [hlt'.le], by simp [hlt'.le]⟩
        · have hgt' : (e v).val < (e u).val := hlt_t _ hm
          exact ⟨((e v).val, (e u).val), hm, by simp [hgt'.le], by simp [hgt'.le]⟩
      · rintro ⟨p, hp, h1, h2⟩
        rcases lt_or_gt_of_ne hvne with hlt' | hgt'
        · have hp' : p = ((e u).val, (e v).val) :=
            Prod.ext (by simpa [Nat.min_eq_left hlt'.le] using h1)
              (by simpa [Nat.max_eq_right hlt'.le] using h2)
          exact ⟨hne, Or.inl (hp' ▸ hp)⟩
        · have hp' : p = ((e v).val, (e u).val) :=
            Prod.ext (by simpa [Nat.min_eq_right hgt'.le] using h1)
              (by simpa [Nat.max_eq_left hgt'.le] using h2)
          exact ⟨hne, Or.inr (hp' ▸ hp)⟩
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    by_cases heq : u = v
    · subst heq; simp
    · rw [hgraph_adj u v heq]
      have hne : u.val ≠ v.val := fun h ↦ heq (Fin.ext h)
      rcases lt_or_gt_of_ne hne with huv | hvu
      · have hst := hadj (u.val, v.val) (hpair_mem u.val v.val huv v.isLt)
        rw [hmask u v huv]
        have hst' : hasEdge (edgesOfMask n mask) u.val v.val =
            hasEdge target (e u).val (e v).val := by simpa [e, f] using hst
        exact hst'.symm ▸ Iff.rfl
      · have hst := hadj (v.val, u.val) (hpair_mem v.val u.val hvu u.isLt)
        have hsym_t : hasEdge target (e u).val (e v).val = hasEdge target (e v).val (e u).val := by
          simp [hasEdge, Nat.min_comm, Nat.max_comm]
        have hst' : hasEdge (edgesOfMask n mask) v.val u.val =
            hasEdge target (e v).val (e u).val := by simpa [e, f] using hst
        rw [hsym_t, G.adj_comm, hmask v u hvu]
        exact hst'.symm ▸ Iff.rfl

/-- Bit contribution of pair `p.1` at index `p.2` in `graphMask`. -/
def maskTerm (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : (ℕ × ℕ) × ℕ) : ℕ :=
  if h : p.1.1 < n ∧ p.1.2 < n then
    if G.Adj ⟨p.1.1, h.1⟩ ⟨p.1.2, h.2⟩ then 1 <<< p.2 else 0
  else 0

/-- Bitmask of a graph `G : SimpleGraph (Fin n)` over `allPairs n`. -/
def graphMask (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ((allPairs n).zipIdx.map (maskTerm n G)).sum

private lemma sum_zipIdx_testBit (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : List (ℕ × ℕ)) (off k : ℕ) (hle : off ≤ k) :
    (((l.zipIdx off).map (maskTerm n G)).sum).testBit k =
    if hk' : k - off < l.length then
      let e := l[k - off]
      if h : e.1 < n ∧ e.2 < n then decide (G.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩) else false
    else false := by
  have hmul : ∀ (xs : List (ℕ × ℕ)) (s u : ℕ), s ≤ u →
      ∃ q : ℕ, ((xs.zipIdx u).map (maskTerm n G)).sum = 2 ^ s * q := by
    intro xs
    induction xs with
    | nil => intro s u _; exact ⟨0, by simp⟩
    | cons a as iha =>
      intro s u hsu
      obtain ⟨q, hq⟩ := iha s (u + 1) (by omega)
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, hq, maskTerm]
      by_cases ha : a.1 < n ∧ a.2 < n
      · by_cases hadj : G.Adj ⟨a.1, ha.1⟩ ⟨a.2, ha.2⟩
        · refine ⟨2 ^ (u - s) + q, ?_⟩
          rw [dite_eq_left ha, ite_eq_left hadj, Nat.shiftLeft_eq, one_mul,
            mul_add, ← pow_add, show s + (u - s) = u by omega]
        · exact ⟨q, by simp [ha, hadj]⟩
      · exact ⟨q, by simp [ha]⟩
  induction l generalizing off with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    obtain ⟨q, hq⟩ := hmul tl (off + 1) (off + 1) le_rfl
    rw [hq]
    by_cases heq : k = off
    · subst heq
      have hsub : k - k = 0 := Nat.sub_self k
      simp only [hsub, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      have htb : ∀ b : Bool,
          ((if b then 1 <<< k else 0) + 2 ^ (k + 1) * q).testBit k = b := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.testBit,
            Nat.shiftRight_eq_div_pow, pow_succ, mul_assoc,
            Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
          simp
        · simp only [↓reduceIte, Nat.shiftLeft_eq, one_mul, Nat.testBit,
            Nat.shiftRight_eq_div_pow, pow_succ, mul_assoc]
          rw [show 2 ^ k + 2 ^ k * (2 * q) = 2 ^ k * (1 + 2 * q) by ring,
            Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
          simp
      by_cases hhd : hd.1 < n ∧ hd.2 < n
      · by_cases ha : G.Adj ⟨hd.1, hhd.1⟩ ⟨hd.2, hhd.2⟩
        · have := htb true; unfold maskTerm; dsimp only
          rw [dite_eq_left hhd, ite_eq_left ha]; simpa [hhd, ha] using this
        · have := htb false; unfold maskTerm; dsimp only
          rw [dite_eq_left hhd, ite_eq_right ha]; simpa [hhd, ha] using this
      · have := htb false; unfold maskTerm; dsimp only
        rw [dite_eq_right hhd]; simpa [hhd] using this
    · have hlow : ∀ v : ℕ, v < 2 ^ (off + 1) →
          (v + 2 ^ (off + 1) * q).testBit k = (2 ^ (off + 1) * q).testBit k := fun v hv ↦ by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        congr 1
        have hp : 2 ^ k = 2 ^ (off + 1) * 2 ^ (k - (off + 1)) := by
          rw [← pow_add, show off + 1 + (k - (off + 1)) = k by omega]
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (off + 1)), Nat.div_eq_of_lt hv, zero_add,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos (off + 1))]
      have hhv : maskTerm n G (hd, off) < 2 ^ (off + 1) := by
        unfold maskTerm; dsimp only
        split_ifs
        · simp only [Nat.shiftLeft_eq, one_mul, pow_succ]
          have := Nat.two_pow_pos off; omega
        · exact Nat.two_pow_pos (off + 1)
        · exact Nat.two_pow_pos (off + 1)
      rw [hlow _ hhv, ← hq, ih (off + 1) (by omega)]
      have hidx : k - off = (k - (off + 1)) + 1 := by omega
      simp only [hidx, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

private lemma mem_zipIdx_zero_iff {α : Type*} (l : List α) (x : α) (k : ℕ) :
    (x, k) ∈ l.zipIdx 0 ↔ ∃ hk : k < l.length, l[k] = x := by
  have hgen : ∀ (xs : List α) (off : ℕ),
      (x, k) ∈ xs.zipIdx off ↔ ∃ hk : k - off < xs.length, off ≤ k ∧ xs[k - off] = x := by
    intro xs
    induction xs with
    | nil => intro off; simp
    | cons hd tl ih =>
      intro off
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, ih (off + 1)]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hk, hle, heq⟩)
        · exact ⟨by simp, le_rfl, by simp⟩
        · exact ⟨by simp; omega, by omega, by
            have : k - off = (k - (off + 1)) + 1 := by omega
            simp [this, heq]⟩
      · rintro ⟨hk, hle, heq⟩
        by_cases h0 : k = off
        · subst h0; exact Or.inl ⟨by simpa using heq.symm, rfl⟩
        · refine Or.inr ⟨by simp at hk; omega, by omega, ?_⟩
          have : k - off = (k - (off + 1)) + 1 := by omega
          simpa [this] using heq
  simpa using hgen l 0

/-- For `i < j < n`, `G.Adj i j` iff `(i, j)` appears in `edgesOfMask n (graphMask n G)`. -/
lemma graphMask_adj_iff (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) (hij : i.val < j.val) :
    G.Adj i j ↔ hasEdge (edgesOfMask n (graphMask n G)) i.val j.val = true := by
  have hlt_all : ∀ e ∈ allPairs n, e.1 < e.2 ∧ e.1 < n ∧ e.2 < n := fun e he ↦ by
    simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at he
    obtain ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩ := he
    exact ⟨hab, ha, hb⟩
  have hbit : ∀ k (hk : k < (allPairs n).length),
      (((graphMask n G >>> k) &&& 1) == 1) =
        let e := (allPairs n)[k]
        if h : e.1 < n ∧ e.2 < n then decide (G.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩) else false := by
    intro k hk
    have ht := sum_zipIdx_testBit n G (allPairs n) 0 k (Nat.zero_le k)
    simp only [Nat.sub_zero, hk, ↓reduceDIte] at ht
    have hbmod : ∀ x : ℕ, ((x >>> k &&& 1) == 1) = x.testBit k := fun x ↦ by
      simp only [Nat.testBit, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]
    unfold graphMask
    rw [hbmod]
    exact ht
  unfold hasEdge edgesOfMask
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_filterMap,
    Nat.min_eq_left hij.le, Nat.max_eq_right hij.le]
  constructor
  · intro hadj
    have hmem : (i.val, j.val) ∈ allPairs n := by
      simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨i.val, i.isLt, j.val, ⟨j.isLt, hij⟩, rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨(i.val, j.val), ⟨((i.val, j.val), k), (mem_zipIdx_zero_iff _ _ _).mpr ⟨hk, hget⟩, ?_⟩,
      rfl, rfl⟩
    have hb := hbit k hk
    simp only [hget, i.isLt, j.isLt, and_self, ↓reduceDIte, decide_eq_true hadj,
      beq_iff_eq] at hb
    rw [ite_eq_left hb]
  · rintro ⟨e, ⟨⟨e', k⟩, hmem, hcond⟩, h1, h2⟩
    obtain ⟨hk, hget⟩ := (mem_zipIdx_zero_iff _ _ _).mp hmem
    by_cases hc : (graphMask n G >>> k &&& 1) = 1
    · rw [ite_eq_left hc] at hcond
      have hee : e' = e := Option.some.inj hcond
      have hlt' := hlt_all e' (hget ▸ List.getElem_mem hk)
      have he_eq : e' = (i.val, j.val) := by
        rw [hee] at hlt' ⊢; exact Prod.ext h1 h2
      have hb := hbit k hk
      rw [hget, he_eq] at hb
      simp only [i.isLt, j.isLt, and_self, ↓reduceDIte] at hb
      exact of_decide_eq_true (hb.symm.trans (beq_iff_eq.mpr hc))
    · rw [ite_eq_right hc] at hcond; cases hcond

/-! ### Universal `essentialBetti` classification for `n ≤ 5` -/

/-- For `n = 0`, `essentialBetti k G 3 = 0`. -/
theorem essentialBetti_three_fin0 (k : Type) [Field k] (G : SimpleGraph (Fin 0)) :
    essentialBetti k G 3 = 0 := by
  classical
  exact essentialBetti_eq_zero_of_lt k G (p := 3) (by
    have he : IsEmpty (OrderedEdge G) := ⟨fun e ↦ e.val.1.elim0⟩
    rw [Fintype.card_fin, @Fintype.card_eq_zero _ _ he]; omega)

/-- For `n = 1`, `essentialBetti k G 3 = 0`. -/
theorem essentialBetti_three_fin1 (k : Type) [Field k] (G : SimpleGraph (Fin 1)) :
    essentialBetti k G 3 = 0 := by
  classical
  exact essentialBetti_eq_zero_of_lt k G (p := 3) (by
    have he : IsEmpty (OrderedEdge G) := ⟨fun e ↦ by
      have := e.property.1; omega⟩
    rw [Fintype.card_fin, @Fintype.card_eq_zero _ _ he]; omega)

/-- For any `G : SimpleGraph (Fin 2)`, `β₃(G) = 1` if `G` has an edge and `0` otherwise. -/
theorem essentialBetti_three_fin2 (k : Type) [Field k] [CharZero k]
    (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] :
    essentialBetti k G 3 = if G.Adj 0 1 then 1 else 0 := by
  by_cases h : G.Adj 0 1
  · rw [ite_eq_left h]
    have hiso : G ≃g graphOfEdges 2 [(0, 1)] :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          fin_cases a <;> fin_cases b
          · simp [graphOfEdges]
          · simp [graphOfEdges, h]
          · simp [graphOfEdges, h.symm]
          · simp [graphOfEdges] }
    refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
    have hc : checkDeg3Entry 2 [(0, 1)] 1 deg3N2C1 = true := by
      have hok := deg3Entries2_ok
      unfold checkAllDeg3 at hok
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
      have h1 := hok.2 1 (by decide)
      change (deg3N2C1.idx == 1 && checkDeg3Entry 2 [(0, 1)] 1 deg3N2C1) = true at h1
      rw [Bool.and_eq_true] at h1
      exact h1.2
    exact essentialBetti_three_of_check hc
  · rw [ite_eq_right h]
    have hiso : G ≃g graphOfEdges 2 [] :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          fin_cases a <;> fin_cases b
          · simp [graphOfEdges]
          · simp [graphOfEdges, h]
          · simp [graphOfEdges, show ¬G.Adj 1 0 from fun h' ↦ h h'.symm]
          · simp [graphOfEdges] }
    refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
    have hc : checkDeg3Entry 2 [] 0 deg3N2C0 = true := by
      have hok := deg3Entries2_ok
      unfold checkAllDeg3 at hok
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
      have h0 := hok.2 0 (by decide)
      change (deg3N2C0.idx == 0 && checkDeg3Entry 2 [] 0 deg3N2C0) = true at h0
      rw [Bool.and_eq_true] at h0
      exact h0.2
    exact essentialBetti_three_of_check hc

private lemma graphMask_lt (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphMask n G < 1 <<< (allPairs n).length := by
  have hgen : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
      ((l.zipIdx off).map (maskTerm n G)).sum + 2 ^ off ≤ 2 ^ (off + l.length) := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons hd tl ih =>
      intro off
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
      have hhd : maskTerm n G (hd, off) ≤ 2 ^ off := by
        unfold maskTerm; dsimp only
        split_ifs
        · simp [Nat.shiftLeft_eq]
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      have hih := ih (off + 1)
      have hpow : off + (tl.length + 1) = off + 1 + tl.length := by omega
      rw [hpow]
      have h2 : 2 ^ (off + 1) = 2 ^ off + 2 ^ off := by rw [pow_succ]; omega
      omega
  have := hgen (allPairs n) 0
  have hpos : 0 < 2 ^ (allPairs n).length := Nat.two_pow_pos _
  unfold graphMask
  simp only [pow_zero, zero_add] at this
  rw [Nat.shiftLeft_eq, one_mul]
  omega

/-- Universal classification of `β₃(G)` for all graphs on `Fin 3`. -/
theorem essentialBetti_three_fin3 (k : Type) [Field k] [CharZero k]
    (G : SimpleGraph (Fin 3)) :
    ∃ (cls : ℕ) (edges : List (ℕ × ℕ)),
      cls < canonEdges3.length ∧ canonEdges3[cls]? = some edges ∧
      Nonempty (G ≃g graphOfEdges 3 edges) ∧
      essentialBetti k G 3 = canonBeta3V3.getD cls 0 := by
  classical
  let mask := graphMask 3 G
  have hlt : mask < isoTable3.length := by
    have := graphMask_lt 3 G
    have hlen : isoTable3.length = 1 <<< (allPairs 3).length := by decide
    omega
  have hok := isoTable3_ok
  simp only [checkIsoTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have hmem : (isoTable3[mask], mask) ∈ isoTable3.zipIdx 0 :=
    (mem_zipIdx_zero_iff _ _ _).mpr ⟨hlt, rfl⟩
  have hci := hok.2 _ hmem
  have hclt3 : ∀ edges ∈ canonEdges3, ∀ p ∈ edges, p.1 < p.2 := by decide
  obtain ⟨edges, hget, ⟨hiso⟩⟩ :=
    iso_of_checkIsoEntry G hclt3 (graphMask_adj_iff 3 G) hci
  have hcls : isoTable3[mask].1 < canonEdges3.length :=
    (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨isoTable3[mask].1, edges, hcls, hget, ⟨hiso⟩, ?_⟩
  refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
  have hall := deg3Entries3_ok
  simp only [checkAllDeg3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hall
  have hc := hall.2 isoTable3[mask].1 hcls
  cases he : deg3Entries3[isoTable3[mask].1]? with
  | none => simp [hget, he] at hc
  | some ent =>
    have hblt : isoTable3[mask].1 < canonBeta3V3.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblt, Option.getD_some]
    rw [hget, List.getElem?_eq_getElem hblt, he] at hc
    dsimp only at hc
    rw [Bool.and_eq_true] at hc
    exact essentialBetti_three_of_check hc.2

/-- Universal classification of `β₃(G)` for all graphs on `Fin 4`. -/
theorem essentialBetti_three_fin4 (k : Type) [Field k] [CharZero k]
    (G : SimpleGraph (Fin 4)) :
    ∃ (cls : ℕ) (edges : List (ℕ × ℕ)),
      cls < canonEdges4.length ∧ canonEdges4[cls]? = some edges ∧
      Nonempty (G ≃g graphOfEdges 4 edges) ∧
      essentialBetti k G 3 = canonBeta3V4.getD cls 0 := by
  classical
  let mask := graphMask 4 G
  have hlt : mask < isoTable4.length := by
    have := graphMask_lt 4 G
    have hlen : isoTable4.length = 1 <<< (allPairs 4).length := by decide
    omega
  have hok := isoTable4_ok
  simp only [checkIsoTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have hmem : (isoTable4[mask], mask) ∈ isoTable4.zipIdx 0 :=
    (mem_zipIdx_zero_iff _ _ _).mpr ⟨hlt, rfl⟩
  have hci := hok.2 _ hmem
  have hclt4 : ∀ edges ∈ canonEdges4, ∀ p ∈ edges, p.1 < p.2 := by decide
  obtain ⟨edges, hget, ⟨hiso⟩⟩ :=
    iso_of_checkIsoEntry G hclt4 (graphMask_adj_iff 4 G) hci
  have hcls : isoTable4[mask].1 < canonEdges4.length :=
    (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨isoTable4[mask].1, edges, hcls, hget, ⟨hiso⟩, ?_⟩
  refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
  have hall := deg3Entries4_ok
  simp only [checkAllDeg3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hall
  have hc := hall.2 isoTable4[mask].1 hcls
  cases he : deg3Entries4[isoTable4[mask].1]? with
  | none => simp [hget, he] at hc
  | some ent =>
    have hblt : isoTable4[mask].1 < canonBeta3V4.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblt, Option.getD_some]
    rw [hget, List.getElem?_eq_getElem hblt, he] at hc
    dsimp only at hc
    rw [Bool.and_eq_true] at hc
    exact essentialBetti_three_of_check hc.2

/-- Universal classification of `β₃(G)` for all graphs on `Fin 5`. -/
theorem essentialBetti_three_fin5 (k : Type) [Field k] [CharZero k]
    (G : SimpleGraph (Fin 5)) :
    ∃ (cls : ℕ) (edges : List (ℕ × ℕ)),
      cls < canonEdges5.length ∧ canonEdges5[cls]? = some edges ∧
      Nonempty (G ≃g graphOfEdges 5 edges) ∧
      essentialBetti k G 3 = canonBeta3V5.getD cls 0 := by
  classical
  let mask := graphMask 5 G
  have hlt : mask < isoTable5Packed.length := by
    have := graphMask_lt 5 G
    have hlen : isoTable5Packed.length = 1 <<< (allPairs 5).length := by decide +kernel
    omega
  have hok := isoTable5_ok
  simp only [checkIsoTable5, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have hmem : (isoTable5Packed[mask], mask) ∈ isoTable5Packed.zipIdx 0 :=
    (mem_zipIdx_zero_iff _ _ _).mpr ⟨hlt, rfl⟩
  have hci := hok.2 _ hmem
  let cls := isoTable5Packed[mask] / 3125
  have hclt5 : ∀ edges ∈ canonEdges5, ∀ p ∈ edges, p.1 < p.2 := by decide
  obtain ⟨edges, hget, ⟨hiso⟩⟩ :=
    iso_of_checkIsoEntry G hclt5 (graphMask_adj_iff 5 G) hci
  have hcls : cls < canonEdges5.length :=
    (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨cls, edges, hcls, hget, ⟨hiso⟩, ?_⟩
  refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
  have hall := deg3Entries5_ok
  simp only [checkAllDeg3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hall
  have hc := hall.2 cls hcls
  cases he : deg3Entries5[cls]? with
  | none => simp [he] at hc
  | some ent =>
    have hblt : cls < canonBeta3V5.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblt, Option.getD_some]
    rw [hget, List.getElem?_eq_getElem hblt, he] at hc
    dsimp only at hc
    rw [Bool.and_eq_true] at hc
    exact essentialBetti_three_of_check hc.2

/-! ### Complete-graph essential degree-3 values (`K₂, K₃, K₄, K₅`) -/

/-- `β₃(K₂) = 1`. -/
theorem essentialBetti_three_top_two (k : Type) [Field k] [CharZero k] :
    essentialBetti k (⊤ : SimpleGraph (Fin 2)) 3 = 1 := by
  classical
  simpa using essentialBetti_three_fin2 k (⊤ : SimpleGraph (Fin 2))

/-- `β₃(K₃) = 9`. -/
theorem essentialBetti_three_top_three (k : Type) [Field k] [CharZero k] :
    essentialBetti k (⊤ : SimpleGraph (Fin 3)) 3 = 9 := by
  have hiso : (⊤ : SimpleGraph (Fin 3)) ≃g graphOfEdges 3 [(0, 1), (0, 2), (1, 2)] :=
    { toEquiv := Equiv.refl _, map_rel_iff' := by decide }
  refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
  have hc : checkDeg3Entry 3 [(0, 1), (0, 2), (1, 2)] 9 deg3N3C3 = true := by
    have hok := deg3Entries3_ok
    unfold checkAllDeg3 at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    have h3 := hok.2 3 (by decide)
    change (deg3N3C3.idx == 3 &&
      checkDeg3Entry 3 [(0, 1), (0, 2), (1, 2)] 9 deg3N3C3) = true at h3
    rw [Bool.and_eq_true] at h3
    exact h3.2
  exact essentialBetti_three_of_check hc

/-- `β₃(K₄) = 14` (correcting the typo `26` in ABGGLP 2025, line 911). -/
theorem essentialBetti_three_top_four (k : Type) [Field k] [CharZero k] :
    essentialBetti k (⊤ : SimpleGraph (Fin 4)) 3 = 14 := by
  have hiso : (⊤ : SimpleGraph (Fin 4)) ≃g
      graphOfEdges 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] :=
    { toEquiv := Equiv.refl _, map_rel_iff' := by decide }
  refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
  have hc : checkDeg3Entry 4
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 14 deg3N4C10 = true := by
    have hok := deg3Entries4_ok
    unfold checkAllDeg3 at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    have h10 := hok.2 10 (by decide)
    change (deg3N4C10.idx == 10 &&
      checkDeg3Entry 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        14 deg3N4C10) = true at h10
    rw [Bool.and_eq_true] at h10
    exact h10.2
  exact essentialBetti_three_of_check hc

/-- `β₃(K₅) = 6`. -/
theorem essentialBetti_three_top_five (k : Type) [Field k] [CharZero k] :
    essentialBetti k (⊤ : SimpleGraph (Fin 5)) 3 = 6 := by
  have hiso : (⊤ : SimpleGraph (Fin 5)) ≃g
      graphOfEdges 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
        (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] :=
    { toEquiv := Equiv.refl _, map_rel_iff' := by decide }
  refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
  have hc : checkDeg3Entry 5
      [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
      6 deg3N5C33 = true := by
    have hok := deg3Entries5_ok
    unfold checkAllDeg3 at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    have h33 := hok.2 33 (by decide)
    change (deg3N5C33.idx == 33 && checkDeg3Entry 5
      [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
      6 deg3N5C33) = true at h33
    rw [Bool.and_eq_true] at h33
    exact h33.2
  exact essentialBetti_three_of_check hc

end DaniMainkar.Literature.DegreeThreeTable
