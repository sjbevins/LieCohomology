/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology of `ℕ`-graded cochain complexes of vector spaces

A lightweight interface for the cohomology `H^n = ker d_n / im d_{n-1}` of a family of
`k`-modules `X n` with linear maps `dX n : X n →ₗ[k] X (n + 1)`, used to transport cohomology
along chain isomorphisms in the vertex-deletion arguments of Aldi–Bevins (2024), §4.

* `gradedCoboundaries dX n`: `⊥` in degree `0` and `range (dX m)` in degree `m + 1`.
* `GradedCohom dX n`: the quotient `ker (dX n) ⧸ B^n`.
* `GradedCohom.congr`: a family of linear equivalences commuting with the differentials induces
  linear equivalences in cohomology.
-/

@[expose] public section

universe u v

namespace Hypergraph

variable {k : Type u} [Field k] {X Y : ℕ → Type v} [∀ n, AddCommGroup (X n)]
  [∀ n, Module k (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]

/-- Coboundaries `B^n` of a `ℕ`-graded cochain complex `(X, dX)`: `⊥` in degree `0` and the range
of `dX m` in degree `m + 1`. -/
def gradedCoboundaries (dX : ∀ n, X n →ₗ[k] X (n + 1)) : ∀ n, Submodule k (X n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (dX n)

@[simp] lemma gradedCoboundaries_zero (dX : ∀ n, X n →ₗ[k] X (n + 1)) :
    gradedCoboundaries dX 0 = ⊥ := rfl

@[simp] lemma gradedCoboundaries_succ (dX : ∀ n, X n →ₗ[k] X (n + 1)) (n : ℕ) :
    gradedCoboundaries dX (n + 1) = LinearMap.range (dX n) := rfl

/-- The cohomology `H^n(X, dX) = ker (dX n) ⧸ B^n` of a `ℕ`-graded cochain complex. -/
abbrev GradedCohom (dX : ∀ n, X n →ₗ[k] X (n + 1)) (n : ℕ) : Type v :=
  LinearMap.ker (dX n) ⧸ (gradedCoboundaries dX n).comap (LinearMap.ker (dX n)).subtype

/-- A chain isomorphism maps cocycles onto cocycles. -/
lemma map_ker_eq_ker (dX : ∀ n, X n →ₗ[k] X (n + 1)) (dY : ∀ n, Y n →ₗ[k] Y (n + 1))
    (e : ∀ n, X n ≃ₗ[k] Y n) (he : ∀ n x, e (n + 1) (dX n x) = dY n (e n x)) (n : ℕ) :
    (LinearMap.ker (dX n)).map (e n : X n →ₗ[k] Y n) = LinearMap.ker (dY n) := by
  ext y
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have := he n ((e n).symm y)
    rw [h, map_zero, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  · intro h
    have := he n ((e n).symm y)
    rw [LinearEquiv.apply_symm_apply, h] at this
    exact (e (n + 1)).map_eq_zero_iff.mp this

/-- A chain isomorphism maps coboundaries onto coboundaries. -/
lemma map_coboundaries_eq (dX : ∀ n, X n →ₗ[k] X (n + 1)) (dY : ∀ n, Y n →ₗ[k] Y (n + 1))
    (e : ∀ n, X n ≃ₗ[k] Y n) (he : ∀ n x, e (n + 1) (dX n x) = dY n (e n x)) (n : ℕ) :
    (gradedCoboundaries dX n).map (e n : X n →ₗ[k] Y n) = gradedCoboundaries dY n := by
  cases n with
  | zero => simp
  | succ m =>
    ext y
    simp only [gradedCoboundaries_succ, Submodule.mem_map_equiv, LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e m x, by rw [← he, hx, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(e m).symm x, by
        rw [eq_comm, LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]⟩

/-- Chain isomorphisms induce linear equivalences in cohomology. -/
noncomputable def GradedCohom.congr (dX : ∀ n, X n →ₗ[k] X (n + 1))
    (dY : ∀ n, Y n →ₗ[k] Y (n + 1)) (e : ∀ n, X n ≃ₗ[k] Y n)
    (he : ∀ n x, e (n + 1) (dX n x) = dY n (e n x)) (n : ℕ) :
    GradedCohom dX n ≃ₗ[k] GradedCohom dY n :=
  let f : LinearMap.ker (dX n) ≃ₗ[k] LinearMap.ker (dY n) :=
    (e n).ofSubmodules _ _ (map_ker_eq_ker dX dY e he n)
  Submodule.Quotient.equiv _ _ f <| by
    ext ⟨y, hy⟩
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
      Submodule.subtype_apply, ← map_coboundaries_eq dX dY e he n, Submodule.mem_map_equiv]
    rfl

end Hypergraph
