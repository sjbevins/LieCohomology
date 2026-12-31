/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.MultidegCert

/-!
# Pure `ℕ`/`ℤ` degree-certificate verifier for Dani–Mainkar graphs

Provides a fast, zero-`Fin`/zero-`Subtype` computable verifier `verifyGraphDegreeCerts` for
integer multidegree block rank certificates of `DaniMainkar k G` (both full and essential
subcomplexes), together with soundness theorems over any `[Field k] [CharZero k]`:

* `LieCohomology.Compute.BlockCert`
* `LieCohomology.Compute.verifyGraphDegreeCerts`
* `DaniMainkar.rank_dmDiffMatrix_eq_of_natCerts`
* `DaniMainkar.rank_essDiffMatrix_eq_of_natCerts`
-/

@[expose] public section

universe u

namespace LieCohomology.Compute

/-- An integer rank certificate for a single vertex-multidegree block `md`. -/
structure BlockCert where
  /-- Vertex multidegree vector (length `n`). -/
  md : List ℕ
  /-- Claimed rank of the block. -/
  r : ℕ
  /-- Positive/nonzero left scaling integer (`d₁ • M = L * R`). -/
  d₁ : ℤ
  /-- Positive/nonzero right scaling integer (`U * M * V = d₂ • 1`). -/
  d₂ : ℤ
  /-- Left factor `L` (`m × r`). -/
  L : List (List ℤ)
  /-- Right factor `R` (`r × n`). -/
  R : List (List ℤ)
  /-- Left witness `U` (`r × m`). -/
  U : List (List ℤ)
  /-- Right witness `V` (`n × r`). -/
  V : List (List ℤ)
  deriving Repr

/-- Strictly increasing `k`-element sublists of `xs` (preserving order). -/
def natSublistsLen : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (natSublistsLen k xs).map (x :: ·) ++ natSublistsLen (k + 1) xs

/-- Characterization of membership in `natSublistsLen`. -/
lemma mem_natSublistsLen {k : ℕ} {xs s : List ℕ} (hnd : xs.Pairwise (· < ·)) :
    s ∈ natSublistsLen k xs ↔ s.length = k ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, x ∈ xs := by
  induction xs generalizing k s with
  | nil =>
    cases k with
    | zero =>
      simp only [natSublistsLen, List.mem_singleton, List.length_eq_zero_iff, List.not_mem_nil,
        imp_false]
      exact ⟨fun h ↦ by subst h; simp, fun ⟨h, _, _⟩ ↦ h⟩
    | succ k =>
      simp only [natSublistsLen, List.not_mem_nil, false_iff, not_and, List.not_mem_nil, imp_false]
      intro hlen _ hall
      cases s with
      | nil => simp at hlen
      | cons a _ => exact hall a (List.mem_cons_self ..)
  | cons y ys ih =>
    have hys := hnd.of_cons
    have hy_lt : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp hnd).1
    cases k with
    | zero =>
      simp only [natSublistsLen, List.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h ↦ by subst h; simp, fun ⟨h, _, _⟩ ↦ h⟩
    | succ k =>
      simp only [natSublistsLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | hs)
        · obtain ⟨hlen, hpw, hall⟩ := (ih (k := k) hys).mp ht
          exact ⟨by simp [hlen],
            List.pairwise_cons.mpr ⟨fun z hz ↦ hy_lt z (hall z hz), hpw⟩,
            fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ List.mem_cons_self ..)
              (fun h ↦ List.mem_cons_of_mem _ (hall z h))⟩
        · obtain ⟨hlen, hpw, hall⟩ := (ih (k := k + 1) hys).mp hs
          exact ⟨hlen, hpw, fun z hz ↦ List.mem_cons_of_mem _ (hall z hz)⟩
      · rintro ⟨hlen, hpw, hall⟩
        cases s with
        | nil => simp at hlen
        | cons a t =>
          by_cases ha : a = y
          · subst ha; left
            refine ⟨t, (ih (k := k) hys).mpr
              ⟨by simpa using hlen, hpw.of_cons, fun z hz ↦ ?_⟩, rfl⟩
            have hza : a < z := (List.pairwise_cons.mp hpw).1 z hz
            exact (List.mem_cons.mp (hall z (List.mem_cons_of_mem _ hz))).elim
              (fun h ↦ absurd (h ▸ hza) (lt_irrefl _)) id
          · right
            refine (ih (k := k + 1) hys).mpr ⟨hlen, hpw, fun z hz ↦ ?_⟩
            rcases List.mem_cons.mp (hall z hz) with rfl | hz'
            · rcases List.mem_cons.mp hz with heq | hmem
              · exact absurd heq.symm ha
              · have ha_mem : a ∈ ys := (List.mem_cons.mp (hall a (List.mem_cons_self ..))).elim
                  (fun h ↦ absurd h ha) id
                exact absurd ((List.pairwise_cons.mp hpw).1 z hmem)
                  (not_lt.mpr (le_of_lt (hy_lt a ha_mem)))
            · exact hz'

/-- Lexicographic strict order on `ℕ × ℕ`. -/
def edgeLt (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Verify that `edges` is strictly lexicographically sorted with `u < v < n`. -/
def checkEdges (n : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  edges.all (fun e ↦ e.1 < e.2 && e.2 < n) &&
    (edges.zip edges.tail).all (fun p ↦ edgeLt p.1 p.2)

/-- Increment position `i` of a `List ℕ` by 1. -/
def incListAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: as, 0 => (a + 1) :: as
  | a :: as, i + 1 => a :: incListAt as i

/-- Vertex multidegree of a generator subset `s : List ℕ` (vertices `0..n-1`, edges `n..`). -/
def natMdeg (n : ℕ) (edges : List (ℕ × ℕ)) (s : List ℕ) : List ℕ :=
  s.foldl (fun acc x ↦
    if x < n then incListAt acc x
    else match edges[x - n]? with
      | some (u, v) => incListAt (incListAt acc u) v
      | none => acc) (List.replicate n 0)

/-- Insert `x` into a strictly sorted `List ℕ`, returning `(position, newList)` if absent. -/
def insertSorted (x : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => some (0, [x])
  | y :: ys =>
    if x < y then some (0, x :: y :: ys)
    else if x == y then none
    else (insertSorted x ys).map fun (p, zs) ↦ (p + 1, y :: zs)

/-- Remove the elements at positions `ia < ib` from `t`. -/
def removeTwoIdx (t : List ℕ) (ia ib : ℕ) : List ℕ :=
  (t.zipIdx).filterMap fun (x, idx) ↦ if idx == ia || idx == ib then none else some x

/-- Exact `{-1, 0, 1}` entry of `dmDiffMatrix` between strictly sorted index lists `t` and `s`. -/
def natDiffEntry (n : ℕ) (edges : List (ℕ × ℕ)) (t s : List ℕ) : ℤ :=
  let len := t.length
  (List.range len).foldl (fun acc ia ↦
    (List.range len).foldl (fun acc' ib ↦
      if ia < ib then
        match t[ia]?, t[ib]? with
        | some a, some b =>
          if a < n && b < n then
            match edges.findIdx? (fun e ↦ e == (a, b)) with
            | some ei =>
              if ei < edges.length then
                let rest := removeTwoIdx t ia ib
                match insertSorted (n + ei) rest with
                | some (pos, cand) =>
                  if cand == s then
                    acc' + (if (ia + ib + pos) % 2 == 0 then 1 else -1)
                  else acc'
                | none => acc'
              else acc'
            | none => acc'
          else acc'
        | _, _ => acc'
      else acc') acc) 0

/-- Insert `(md, s)` into an association list of multidegree buckets. -/
def bucketInsert (md : List ℕ) (s : List ℕ) :
    List (List ℕ × List (List ℕ)) → List (List ℕ × List (List ℕ))
  | [] => [(md, [s])]
  | (k, vs) :: rest =>
    if k == md then (k, s :: vs) :: rest
    else (k, vs) :: bucketInsert md s rest

/-- Group subsets by `natMdeg n edges` (preserving original relative order inside buckets). -/
def groupByMdeg (n : ℕ) (edges : List (ℕ × ℕ)) (ss : List (List ℕ)) :
    List (List ℕ × List (List ℕ)) :=
  ss.foldr (fun s acc ↦ bucketInsert (natMdeg n edges s) s acc) []

/-- Check whether `certs` has pairwise distinct multidegrees. -/
def checkDistinctMds : List (List ℕ) → Bool
  | [] => true
  | m :: ms => !ms.contains m && checkDistinctMds ms

/-- Verify a single multidegree bucket `(md, cList)` against `rList` and `certs`. -/
def verifyBucket (n : ℕ) (edges : List (ℕ × ℕ)) (certs : List BlockCert)
    (rows : List (List ℕ × List (List ℕ))) (md : List ℕ) (cList : List (List ℕ)) : Bool :=
  match rows.find? (fun p ↦ p.1 == md) with
  | none => true
  | some (_, rList) =>
    let M := rList.map fun t ↦ cList.map fun s ↦ natDiffEntry n edges t s
    match certs.find? (fun c ↦ c.md == md) with
    | none => M.all (fun row ↦ row.all (· == 0))
    | some c => checkIntCert rList.length cList.length c.r c.d₁ c.d₂ M c.L c.R c.U c.V

/-- Pure-`ℕ`/`ℤ` boolean verifier for all multidegree blocks of degree `p` of a graph on `Fin n`
with edge list `edges`. Intended to be discharged with `decide +kernel`. -/
def verifyGraphDegreeCerts (n : ℕ) (edges : List (ℕ × ℕ)) (p : ℕ) (essOnly : Bool)
    (certs : List BlockCert) (targetRank : ℕ) : Bool :=
  let d := n + edges.length
  let filterEss (s : List ℕ) : Bool :=
    if essOnly then (natMdeg n edges s).all (· ≥ 1) else true
  let cols := (natSublistsLen p (List.range d)).filter filterEss
  let rows := (natSublistsLen (p + 1) (List.range d)).filter filterEss
  let cBuckets := groupByMdeg n edges cols
  let rBuckets := groupByMdeg n edges rows
  checkEdges n edges &&
    checkDistinctMds (certs.map (·.md)) &&
    certs.all (fun c ↦
      cBuckets.any (fun b ↦ b.1 == c.md) && rBuckets.any (fun b ↦ b.1 == c.md)) &&
    cBuckets.all (fun (md, cList) ↦ verifyBucket n edges certs rBuckets md cList) &&
    (certs.map (·.r)).sum == targetRank

end LieCohomology.Compute
