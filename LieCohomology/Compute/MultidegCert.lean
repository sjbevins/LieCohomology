/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common
public import LieCohomology.ForMathlib.LinearAlgebra.Matrix.RankCert
public import Mathlib.Data.Matrix.Basic

/-!
# Integer rank certificates and vertex-multidegree block decomposition

Provides:

1. `Matrix.rank_eq_of_int_cert`: zero-extra-axiom rank certificate over any `[Field k] [CharZero k]`
   verified purely over `ℤ` (`d₁ • M = L * R` and `U * M * V = d₂ • 1` with `d₁, d₂ ≠ 0`).
2. `LieCohomology.Compute.checkIntCert`: fast computable `Bool` verifier for `ℤ` rank certificates
   encoded as row-major `List (List ℤ)` matrices (usable with `decide +kernel`).
3. `DaniMainkar.subsetMultideg`: vertex multidegree on basis subsets of `DaniMainkar k G`,
   preservation under `ceDifferential`, and block-sum rank reduction
   `DaniMainkar.rank_dmDiffMatrix_eq_sum_multideg` and
   `DaniMainkar.rank_essDiffMatrix_eq_sum_multideg`.
-/

@[expose] public section

universe u

namespace Matrix

/-- Zero-extra-axiom integer rank certificate over any characteristic-zero field `k`:
if `d₁ • M = L * R` (inner dimension `r`) and `U * M * V = d₂ • 1` with `d₁, d₂ ≠ 0`,
then `(M.map (Int.cast : ℤ → k)).rank = r`. -/
theorem rank_eq_of_int_cert {m n : Type*} [Fintype m] [Fintype n]
    {k : Type*} [Field k] [CharZero k]
    (M : Matrix m n ℤ) (r : ℕ)
    (L : Matrix m (Fin r) ℤ) (R : Matrix (Fin r) n ℤ) (d₁ : ℤ) (hd₁ : d₁ ≠ 0)
    (hLR : d₁ • M = L * R)
    (U : Matrix (Fin r) m ℤ) (V : Matrix n (Fin r) ℤ) (d₂ : ℤ) (hd₂ : d₂ ≠ 0)
    (hUDV : U * M * V = d₂ • (1 : Matrix (Fin r) (Fin r) ℤ)) :
    (M.map (Int.cast : ℤ → k)).rank = r := by
  have hd₁k : (d₁ : k) ≠ 0 := Int.cast_ne_zero.mpr hd₁
  have hd₂k : (d₂ : k) ≠ 0 := Int.cast_ne_zero.mpr hd₂
  refine Matrix.rank_eq_of_cert (M.map (Int.cast : ℤ → k)) r
    ((d₁ : k)⁻¹ • L.map (Int.cast : ℤ → k))
    (R.map (Int.cast : ℤ → k)) ?_
    ((d₂ : k)⁻¹ • U.map (Int.cast : ℤ → k))
    (V.map (Int.cast : ℤ → k)) ?_
  · ext i j
    have hij := congrArg (fun A : Matrix m n ℤ ↦ (A i j : k)) hLR
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Matrix.mul_apply, Int.cast_sum] at hij
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (∑ x : Fin r, (d₁ : k)⁻¹ * (L i x : k) * (R x j : k)) =
        (d₁ : k)⁻¹ * ∑ x : Fin r, (L i x : k) * (R x j : k) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring]
    rw [← hij, inv_mul_cancel_left₀ hd₁k]
  · ext i j
    have hij := congrArg (fun A : Matrix (Fin r) (Fin r) ℤ ↦ (A i j : k)) hUDV
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := k)), Int.cast_one, Int.cast_zero] at hij
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.one_apply]
    have hpull : (∑ x : n, (∑ y : m, (d₂ : k)⁻¹ * (U i y : k) * (M y x : k)) * (V x j : k)) =
        (d₂ : k)⁻¹ * ∑ x : n, (∑ y : m, (U i y : k) * (M y x : k)) * (V x j : k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hpull, hij]
    split_ifs <;> simp [inv_mul_cancel₀ hd₂k]

end Matrix

namespace LieCohomology.Compute

/-- Convert a row-major `List (List ℤ)` into a `Matrix (Fin m) (Fin n) ℤ`. -/
def listToMatrix (m n : ℕ) (rows : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j ↦ (rows.getD i.val []).getD j.val 0

/-- Dot product of two integer lists (padding shorter tail with zeros). -/
def dotList : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

/-- Entry `(i, j)` of the product of two `List (List ℤ)` matrices of inner dimension `k`. -/
def listMatMulEntry (k : ℕ) (A B : List (List ℤ)) (i j : ℕ) : ℤ :=
  let row := A.getD i []
  (List.range k).foldl (fun acc t ↦ acc + row.getD t 0 * (B.getD t []).getD j 0) 0

/-- Helper: `foldl` summation over `List.range k` equals `Finset.sum` over `Finset.range k`. -/
private lemma foldl_add_range_eq_sum (k : ℕ) (f : ℕ → ℤ) :
    (List.range k).foldl (fun acc t ↦ acc + f t) 0 = ∑ t ∈ Finset.range k, f t := by
  have hfold : ∀ (l : List ℕ) (acc : ℤ),
      l.foldl (fun a t ↦ a + f t) acc = acc + (l.map f).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons h tl ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; omega
  rw [hfold, zero_add]
  have hr : ∀ n : ℕ, ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  exact hr k

/-- Soundness of `listMatMulEntry`: it equals `(listToMatrix m k A * listToMatrix k n B) i j`. -/
lemma listMatMulEntry_eq {m k n : ℕ} (A B : List (List ℤ)) (i : Fin m) (j : Fin n) :
    listMatMulEntry k A B i.val j.val = (listToMatrix m k A * listToMatrix k n B) i j := by
  unfold listMatMulEntry
  dsimp only
  rw [Matrix.mul_apply,
    show (∑ t : Fin k, listToMatrix m k A i t * listToMatrix k n B t j) =
      ∑ t : Fin k, (A.getD i.val []).getD t.val 0 * (B.getD t.val []).getD j.val 0 from rfl,
    Fin.sum_univ_eq_sum_range
      (fun t ↦ (A.getD i.val []).getD t 0 * (B.getD t []).getD j.val 0) k]
  exact foldl_add_range_eq_sum k _

/-- Check `d₁ • M = L * R` for row-major `List (List ℤ)` matrices. -/
def checkScaleEqMul (m n r : ℕ) (d₁ : ℤ) (M L R : List (List ℤ)) : Bool :=
  (List.range m).all fun i ↦
    (List.range n).all fun j ↦
      d₁ * (M.getD i []).getD j 0 == listMatMulEntry r L R i j

/-- Check `U * M * V = d₂ • 1` for row-major `List (List ℤ)` matrices. -/
def checkMulEqScaleId (m n r : ℕ) (d₂ : ℤ) (U M V : List (List ℤ)) : Bool :=
  (List.range r).all fun i ↦
    (List.range r).all fun j ↦
      let lhs := (List.range n).foldl (fun acc t ↦
        acc + listMatMulEntry m U M i t * (V.getD t []).getD j 0) 0
      lhs == if i == j then d₂ else 0

/-- Full boolean checker for an integer rank certificate `(r, d₁, d₂, L, R, U, V)`. -/
def checkIntCert (m n r : ℕ) (d₁ d₂ : ℤ) (M L R U V : List (List ℤ)) : Bool :=
  (d₁ != 0) && (d₂ != 0) &&
    checkScaleEqMul m n r d₁ M L R &&
    checkMulEqScaleId m n r d₂ U M V

/-- Soundness of `checkIntCert` over any characteristic-zero field `k`. -/
theorem rank_eq_of_checkIntCert {k : Type*} [Field k] [CharZero k]
    (m n r : ℕ) (d₁ d₂ : ℤ) (M L R U V : List (List ℤ))
    (h : checkIntCert m n r d₁ d₂ M L R U V = true) :
    ((listToMatrix m n M).map (Int.cast : ℤ → k)).rank = r := by
  unfold checkIntCert at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨hd₁, hd₂⟩, hLRb⟩, hUDVb⟩ := h
  refine Matrix.rank_eq_of_int_cert (listToMatrix m n M) r
    (listToMatrix m r L) (listToMatrix r n R) d₁ hd₁ ?_
    (listToMatrix r m U) (listToMatrix n r V) d₂ hd₂ ?_
  · ext i j
    unfold checkScaleEqMul at hLRb
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hLRb
    have hij := hLRb i.val i.isLt j.val j.isLt
    rw [listMatMulEntry_eq (m := m) (k := r) (n := n) L R i j] at hij
    simpa [listToMatrix, Matrix.smul_apply, smul_eq_mul] using hij
  · ext i j
    unfold checkMulEqScaleId at hUDVb
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hUDVb
    have hij := hUDVb i.val i.isLt j.val j.isLt
    rw [foldl_add_range_eq_sum] at hij
    have hlhs : (listToMatrix r m U * listToMatrix m n M * listToMatrix n r V) i j =
        ∑ t ∈ Finset.range n,
          listMatMulEntry m U M i.val t * (V.getD t []).getD j.val 0 := by
      rw [Matrix.mul_apply,
        show (∑ x : Fin n, (listToMatrix r m U * listToMatrix m n M) i x * listToMatrix n r V x j) =
          ∑ x : Fin n, listMatMulEntry m U M i.val x.val * (V.getD x.val []).getD j.val 0 from
          Finset.sum_congr rfl fun x _ ↦ by
            rw [← listMatMulEntry_eq (m := r) (k := m) (n := n) U M i x]; rfl,
        Fin.sum_univ_eq_sum_range
          (fun t ↦ listMatMulEntry m U M i.val t * (V.getD t []).getD j.val 0) n]
    rw [hlhs, hij]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> simp

end LieCohomology.Compute

namespace DaniMainkar

open LieCohomology.Compute DaniMainkar.Literature

/-- Vertex multidegree of a basis generator `x : V ⊕ₗ OrderedEdge G`. -/
def genMultideg {V : Type u} [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
    (x : V ⊕ₗ OrderedEdge G) (v : V) : ℕ :=
  match ofLex x with
  | Sum.inl u => if u = v then 1 else 0
  | Sum.inr e => (if e.val.1 = v then 1 else 0) + (if e.val.2 = v then 1 else 0)

/-- Vertex multidegree of a finite subset of basis generators. -/
def subsetMultideg {V : Type u} [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
    (S : Finset (V ⊕ₗ OrderedEdge G)) (v : V) : ℕ :=
  S.sum (fun x ↦ genMultideg G x v)

/-- The Chevalley–Eilenberg differential matrix preserves vertex multidegree. -/
lemma dmDiffMatrix_eq_zero_of_multideg_ne (k : Type u) [Field k] {V : Type u}
    [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) (p : ℕ)
    (T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1))
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) p)
    (hne : subsetMultideg G T.val ≠ subsetMultideg G S.val) :
    ceDiffMatrix (dmStructConst k G) p T S = 0 := by
  by_contra hnz
  apply hne
  obtain ⟨e, h1, h2, he, hrest⟩ := (dmDiffMatrix_ne_zero_iff G p T S).mp hnz
  funext v
  unfold subsetMultideg
  let a : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e.val.1)
  let b : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e.val.2)
  let l : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e)
  have hab : a ≠ b := fun h ↦ ne_of_lt e.property.1 (Sum.inl.inj (congrArg ofLex h))
  let R := S.val.erase l
  have hS_eq : S.val = insert l R := (Finset.insert_erase he).symm
  have haR : a ∉ R := fun h ↦
    ((hrest a).mpr ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩).2.1 rfl
  have hbR : b ∉ R := fun h ↦
    ((hrest b).mpr ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩).2.2 rfl
  have hT_eq : T.val = insert a (insert b R) := by
    ext x; simp only [R, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxT
      by_cases hx1 : x = a; · exact Or.inl hx1
      · by_cases hx2 : x = b; · exact Or.inr (Or.inl hx2)
        · exact Or.inr (Or.inr ((hrest x).mp ⟨hxT, hx1, hx2⟩).symm)
    · rintro (rfl | rfl | ⟨hxl, hxS⟩)
      · exact h1
      · exact h2
      · exact ((hrest x).mpr ⟨hxS, hxl⟩).1
  rw [hT_eq, hS_eq, Finset.sum_insert (by simp [hab, haR]), Finset.sum_insert hbR,
    Finset.sum_insert (Finset.notMem_erase l S.val)]
  simp only [genMultideg, a, b, l, ofLex_toLex, R]
  omega

/-- Block-sum rank reduction of `ceDiffMatrix (dmStructConst k G) p` by vertex multidegree. -/
theorem rank_dmDiffMatrix_eq_sum_multideg (k : Type u) [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (p : ℕ) :
    (ceDiffMatrix (dmStructConst k G) p).rank =
      ∑ μ : V → Fin (p + 2),
        ((ceDiffMatrix (dmStructConst k G) p).submatrix
          (Subtype.val : { T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1) //
            ∀ v, subsetMultideg G T.val v = (μ v).val } → _)
          (Subtype.val : { S : CochainIdx (V ⊕ₗ OrderedEdge G) p //
            ∀ v, subsetMultideg G S.val v = (μ v).val } → _)).rank := by
  classical
  have hbound : ∀ {q : ℕ} (S : CochainIdx (V ⊕ₗ OrderedEdge G) q) (v : V),
      subsetMultideg G S.val v ≤ q := fun {q} S v ↦ by
    calc S.val.sum (fun x ↦ genMultideg G x v)
        ≤ S.val.sum (fun _ ↦ 1) := Finset.sum_le_sum fun x _ ↦ by
          cases hx : ofLex x with
          | inl u => simp only [genMultideg, hx]; split_ifs <;> omega
          | inr e =>
            simp only [genMultideg, hx]
            have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
            split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hne
            · omega
            · omega
            · omega
      _ = q := by rw [Finset.sum_const, smul_eq_mul, mul_one, S.property]
  let fR (T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1)) : V → Fin (p + 2) :=
    fun v ↦ ⟨subsetMultideg G T.val v, Nat.lt_succ_of_le (hbound T v)⟩
  let fC (S : CochainIdx (V ⊕ₗ OrderedEdge G) p) : V → Fin (p + 2) :=
    fun v ↦ ⟨subsetMultideg G S.val v, Nat.lt_succ_of_le ((hbound S v).trans (Nat.le_succ p))⟩
  have hblk := rank_eq_sum_blocks (ceDiffMatrix (dmStructConst k G) p) fR fC fun T S hne ↦
    dmDiffMatrix_eq_zero_of_multideg_ne k G p T S fun heq ↦
      hne (funext fun v ↦ Fin.ext (congrFun heq v))
  refine hblk.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
  let eR : { T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1) // fR T = μ } ≃
      { T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1) //
        ∀ v, subsetMultideg G T.val v = (μ v).val } :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T, fun v ↦ congrArg Fin.val (congrFun hT v)⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T, funext fun v ↦ Fin.ext (hT v)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eC : { S : CochainIdx (V ⊕ₗ OrderedEdge G) p // fC S = μ } ≃
      { S : CochainIdx (V ⊕ₗ OrderedEdge G) p //
        ∀ v, subsetMultideg G S.val v = (μ v).val } :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, fun v ↦ congrArg Fin.val (congrFun hS v)⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, funext fun v ↦ Fin.ext (hS v)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (rank_submatrix_equiv_eq _ eR.symm eC.symm).symm

/-- Block-sum rank reduction of `essDiffMatrixOf G Equiv.refl (dmStructConst k G) p` by vertex
multidegree. -/
theorem rank_essDiffMatrix_eq_sum_multideg (k : Type u) [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (p : ℕ) :
    (essDiffMatrixOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) (dmStructConst k G) p).rank =
      ∑ μ : V → Fin (p + 2),
        ((essDiffMatrixOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) (dmStructConst k G) p).submatrix
          (Subtype.val : { T : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) (p + 1) //
            ∀ v, subsetMultideg G T.val.val v = (μ v).val } → _)
          (Subtype.val : { S : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) p //
            ∀ v, subsetMultideg G S.val.val v = (μ v).val } → _)).rank := by
  classical
  have hbound : ∀ {q : ℕ} (S : CochainIdx (V ⊕ₗ OrderedEdge G) q) (v : V),
      subsetMultideg G S.val v ≤ q := fun {q} S v ↦ by
    calc S.val.sum (fun x ↦ genMultideg G x v)
        ≤ S.val.sum (fun _ ↦ 1) := Finset.sum_le_sum fun x _ ↦ by
          cases hx : ofLex x with
          | inl u => simp only [genMultideg, hx]; split_ifs <;> omega
          | inr e =>
            simp only [genMultideg, hx]
            have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
            split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hne
            · omega
            · omega
            · omega
      _ = q := by rw [Finset.sum_const, smul_eq_mul, mul_one, S.property]
  let fR (T : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) (p + 1)) : V → Fin (p + 2) :=
    fun v ↦ ⟨subsetMultideg G T.val.val v, Nat.lt_succ_of_le (hbound T.val v)⟩
  let fC (S : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) p) : V → Fin (p + 2) :=
    fun v ↦ ⟨subsetMultideg G S.val.val v,
      Nat.lt_succ_of_le ((hbound S.val v).trans (Nat.le_succ p))⟩
  have hblk := rank_eq_sum_blocks
    (essDiffMatrixOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) (dmStructConst k G) p)
    fR fC fun T S hne ↦
      dmDiffMatrix_eq_zero_of_multideg_ne k G p T.val S.val fun heq ↦
        hne (funext fun v ↦ Fin.ext (congrFun heq v))
  refine hblk.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
  let eR : { T : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) (p + 1) // fR T = μ } ≃
      { T : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) (p + 1) //
        ∀ v, subsetMultideg G T.val.val v = (μ v).val } :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T, fun v ↦ congrArg Fin.val (congrFun hT v)⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T, funext fun v ↦ Fin.ext (hT v)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eC : { S : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) p // fC S = μ } ≃
      { S : EssIdxOf G (Equiv.refl (V ⊕ₗ OrderedEdge G)) p //
        ∀ v, subsetMultideg G S.val.val v = (μ v).val } :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, fun v ↦ congrArg Fin.val (congrFun hS v)⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, funext fun v ↦ Fin.ext (hS v)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (rank_submatrix_equiv_eq _ eR.symm eC.symm).symm

end DaniMainkar
