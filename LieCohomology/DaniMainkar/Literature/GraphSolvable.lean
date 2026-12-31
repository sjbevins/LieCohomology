/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.LowDegree
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CohomologyRing
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Kunneth
public import Mathlib.Algebra.Lie.Prod

/-!
# Grantcharov–Grantcharov–Iliev solvable graph Lie algebras (ABGGLP 2025, §2.2 & §5)

Formalizes the solvable graph Lie algebra `GGISolvable R G σ` (often denoted `L(G, Σ)`) associated
to a finite simple graph `G` and a family of vertex subsets `σ : Fin s → Finset V` (including any
collection of cliques of `G`, following Grantcharov–Grantcharov–Iliev 2017 and ABGGLP 2025),
together with its residual graph `G̃` and split Lie algebra homomorphisms:

* `DaniMainkar.diagDeriv`: the diagonal derivation attached to a vertex subset `S : Finset V`.
* `DaniMainkar.GGISolvable`: the solvable extension `DaniMainkar R G × DaniMainkar R (⊥ : Fin s)`.
* `DaniMainkar.ggiResidualGraph`: the residual induced graph `G̃`.
* `DaniMainkar.ggiRestrIncl`, `DaniMainkar.ggiRestrProj`: split Lie algebra inclusion/projection.
* `DaniMainkar.ggiIdealChain`: ascending codimension-1 ideal chain (ABGGLP Prop. 10).
-/

@[expose] public section

universe u

namespace DaniMainkar

variable {R : Type u} [CommRing R] {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- The abelian torus Lie algebra of dimension `s`, modeled as `DaniMainkar R ⊥`. -/
abbrev AbelianTorus (R : Type u) (s : ℕ) :=
  DaniMainkar R (⊥ : SimpleGraph (Fin s))

/-- The diagonal derivation on `DaniMainkar R G` attached to a vertex subset `S : Finset V`. -/
def diagDeriv (S : Finset V) : DaniMainkar R G →ₗ[R] DaniMainkar R G where
  toFun x :=
    { vert := fun v ↦ (if v ∈ S then (1 : R) else 0) * x.vert v
      edge := fun e ↦
        ((if e.val.1 ∈ S then (1 : R) else 0) + (if e.val.2 ∈ S then (1 : R) else 0)) * x.edge e }
  map_add' x y := by
    ext v
    · simp [mul_add]
    · simp [mul_add]
  map_smul' r x := by
    ext v
    · simp [mul_left_comm]
    · simp [mul_left_comm]

/-- `diagDeriv G S` satisfies the Leibniz rule for the Dani–Mainkar Lie bracket. -/
lemma diagDeriv_lie (S : Finset V) (x y : DaniMainkar R G) :
    diagDeriv (R := R) G S ⁅x, y⁆ =
      ⁅diagDeriv (R := R) G S x, y⁆ + ⁅x, diagDeriv (R := R) G S y⁆ := by
  ext v
  · change _ * (0 : R) = 0 + 0; simp
  · change ((if v.val.1 ∈ S then (1 : R) else 0) + (if v.val.2 ∈ S then (1 : R) else 0)) *
        (x.vert v.val.1 * y.vert v.val.2 - x.vert v.val.2 * y.vert v.val.1) =
      (((if v.val.1 ∈ S then (1 : R) else 0) * x.vert v.val.1) * y.vert v.val.2 -
        ((if v.val.2 ∈ S then (1 : R) else 0) * x.vert v.val.2) * y.vert v.val.1) +
      (x.vert v.val.1 * ((if v.val.2 ∈ S then (1 : R) else 0) * y.vert v.val.2) -
        x.vert v.val.2 * ((if v.val.1 ∈ S then (1 : R) else 0) * y.vert v.val.1))
    ring

/-- Diagonal derivations attached to any two subsets commute. -/
lemma diagDeriv_comm (S T : Finset V) (x : DaniMainkar R G) :
    diagDeriv (R := R) G S (diagDeriv (R := R) G T x) =
      diagDeriv (R := R) G T (diagDeriv (R := R) G S x) := by
  ext v
  · change (if v ∈ S then (1 : R) else 0) * ((if v ∈ T then (1 : R) else 0) * x.vert v) =
      (if v ∈ T then (1 : R) else 0) * ((if v ∈ S then (1 : R) else 0) * x.vert v)
    ring
  · change ((if v.val.1 ∈ S then (1 : R) else 0) + (if v.val.2 ∈ S then (1 : R) else 0)) *
        (((if v.val.1 ∈ T then (1 : R) else 0) + (if v.val.2 ∈ T then (1 : R) else 0)) *
          x.edge v) =
      ((if v.val.1 ∈ T then (1 : R) else 0) + (if v.val.2 ∈ T then (1 : R) else 0)) *
        (((if v.val.1 ∈ S then (1 : R) else 0) + (if v.val.2 ∈ S then (1 : R) else 0)) *
          x.edge v)
    ring

/-- The Grantcharov–Grantcharov–Iliev solvable graph Lie algebra `L(G, σ)` over `R`,
modeled on `DaniMainkar R G × AbelianTorus R s` with
`⁅(x, 0), (0, e_k)⁆ = (diagDeriv G (σ k) x, 0)`. -/
@[ext]
structure GGISolvable (R : Type u) [CommRing R] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) {s : ℕ} (σ : Fin s → Finset V) where
  /-- Component in the nilpotent ideal `DaniMainkar R G`. -/
  nil : DaniMainkar R G
  /-- Component in the abelian derivation torus `AbelianTorus R s`. -/
  tor : AbelianTorus R s

section Instances

variable {s : ℕ} {σ : Fin s → Finset V}

instance : AddCommGroup (GGISolvable R G σ) where
  add x y := ⟨x.nil + y.nil, x.tor + y.tor⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.nil, -x.tor⟩
  sub x y := ⟨x.nil - y.nil, x.tor - y.tor⟩
  nsmul n x := ⟨n • x.nil, n • x.tor⟩
  zsmul n x := ⟨n • x.nil, n • x.tor⟩
  add_assoc a b c := GGISolvable.ext (add_assoc a.nil b.nil c.nil) (add_assoc a.tor b.tor c.tor)
  zero_add a := GGISolvable.ext (zero_add a.nil) (zero_add a.tor)
  add_zero a := GGISolvable.ext (add_zero a.nil) (add_zero a.tor)
  add_comm a b := GGISolvable.ext (add_comm a.nil b.nil) (add_comm a.tor b.tor)
  neg_add_cancel a := GGISolvable.ext (neg_add_cancel a.nil) (neg_add_cancel a.tor)
  sub_eq_add_neg a b :=
    GGISolvable.ext (sub_eq_add_neg a.nil b.nil) (sub_eq_add_neg a.tor b.tor)
  nsmul_zero a := GGISolvable.ext (zero_nsmul a.nil) (zero_nsmul a.tor)
  nsmul_succ n a := GGISolvable.ext (succ_nsmul a.nil n) (succ_nsmul a.tor n)
  zsmul_zero' a := GGISolvable.ext (zero_zsmul a.nil) (zero_zsmul a.tor)
  zsmul_succ' n a := GGISolvable.ext (SubNegMonoid.zsmul_succ' n a.nil)
    (SubNegMonoid.zsmul_succ' n a.tor)
  zsmul_neg' n a := GGISolvable.ext (SubNegMonoid.zsmul_neg' n a.nil)
    (SubNegMonoid.zsmul_neg' n a.tor)

instance : Module R (GGISolvable R G σ) where
  smul r x := ⟨r • x.nil, r • x.tor⟩
  one_smul a := GGISolvable.ext (one_smul R a.nil) (one_smul R a.tor)
  mul_smul r t a := GGISolvable.ext (mul_smul r t a.nil) (mul_smul r t a.tor)
  smul_zero r := GGISolvable.ext (smul_zero r) (smul_zero r)
  smul_add r a b := GGISolvable.ext (smul_add r a.nil b.nil) (smul_add r a.tor b.tor)
  add_smul r t a := GGISolvable.ext (add_smul r t a.nil) (add_smul r t a.tor)
  zero_smul a := GGISolvable.ext (zero_smul R a.nil) (zero_smul R a.tor)

instance : Bracket (GGISolvable R G σ) (GGISolvable R G σ) where
  bracket x y :=
    ⟨⁅x.nil, y.nil⁆ + ∑ k : Fin s,
        (y.tor.vert k • diagDeriv (R := R) G (σ k) x.nil -
         x.tor.vert k • diagDeriv (R := R) G (σ k) y.nil),
     0⟩

lemma ggi_bracket_def (x y : GGISolvable R G σ) :
    ⁅x, y⁆ =
      ⟨⁅x.nil, y.nil⁆ + ∑ k : Fin s,
          (y.tor.vert k • diagDeriv (R := R) G (σ k) x.nil -
           x.tor.vert k • diagDeriv (R := R) G (σ k) y.nil),
       0⟩ := rfl

/-- Helper: `(x + y).nil = x.nil + y.nil`. -/
@[simp] lemma ggi_add_nil (x y : GGISolvable R G σ) : (x + y).nil = x.nil + y.nil := rfl
@[simp] lemma ggi_add_tor (x y : GGISolvable R G σ) : (x + y).tor = x.tor + y.tor := rfl
@[simp] lemma ggi_smul_nil (r : R) (x : GGISolvable R G σ) : (r • x).nil = r • x.nil := rfl
@[simp] lemma ggi_smul_tor (r : R) (x : GGISolvable R G σ) : (r • x).tor = r • x.tor := rfl
@[simp] lemma ggi_zero_nil : (0 : GGISolvable R G σ).nil = 0 := rfl
@[simp] lemma ggi_zero_tor : (0 : GGISolvable R G σ).tor = 0 := rfl

instance : LieRing (GGISolvable R G σ) where
  add_lie x y z := by
    apply GGISolvable.ext _ (by simp [ggi_bracket_def])
    simp only [ggi_bracket_def, ggi_add_nil, ggi_add_tor, add_lie, map_add, smul_add]
    have hsum : ∑ k : Fin s,
          (z.tor.vert k • (diagDeriv G (σ k) x.nil + diagDeriv G (σ k) y.nil) -
           (x.tor.vert k + y.tor.vert k) • diagDeriv G (σ k) z.nil) =
        ∑ k : Fin s,
          (z.tor.vert k • diagDeriv G (σ k) x.nil - x.tor.vert k • diagDeriv G (σ k) z.nil) +
        ∑ k : Fin s,
          (z.tor.vert k • diagDeriv G (σ k) y.nil - y.tor.vert k • diagDeriv G (σ k) z.nil) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_add, add_smul]; abel
    have hadd_tor : ∀ k, (x.tor + y.tor).vert k = x.tor.vert k + y.tor.vert k := fun _ ↦ rfl
    change ⁅x.nil, z.nil⁆ + ⁅y.nil, z.nil⁆ + ∑ k : Fin s,
        (z.tor.vert k • diagDeriv G (σ k) x.nil + z.tor.vert k • diagDeriv G (σ k) y.nil -
         (x.tor + y.tor).vert k • diagDeriv G (σ k) z.nil) = _
    simp only [← smul_add, hadd_tor, hsum]
    abel
  lie_add x y z := by
    apply GGISolvable.ext _ (by simp [ggi_bracket_def])
    simp only [ggi_bracket_def, ggi_add_nil, ggi_add_tor, lie_add, map_add, smul_add]
    have hsum : ∑ k : Fin s,
          ((y.tor.vert k + z.tor.vert k) • diagDeriv G (σ k) x.nil -
           x.tor.vert k • (diagDeriv G (σ k) y.nil + diagDeriv G (σ k) z.nil)) =
        ∑ k : Fin s,
          (y.tor.vert k • diagDeriv G (σ k) x.nil - x.tor.vert k • diagDeriv G (σ k) y.nil) +
        ∑ k : Fin s,
          (z.tor.vert k • diagDeriv G (σ k) x.nil - x.tor.vert k • diagDeriv G (σ k) z.nil) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_add, add_smul]; abel
    have hadd_tor : ∀ k, (y.tor + z.tor).vert k = y.tor.vert k + z.tor.vert k := fun _ ↦ rfl
    change ⁅x.nil, y.nil⁆ + ⁅x.nil, z.nil⁆ + ∑ k : Fin s,
        ((y.tor + z.tor).vert k • diagDeriv G (σ k) x.nil -
         (x.tor.vert k • diagDeriv G (σ k) y.nil + x.tor.vert k • diagDeriv G (σ k) z.nil)) = _
    simp only [← smul_add, hadd_tor, hsum]
    abel
  lie_self x := by
    apply GGISolvable.ext _ (by simp [ggi_bracket_def])
    simp [ggi_bracket_def]
  leibniz_lie x y z := by
    apply GGISolvable.ext _ (by simp [ggi_bracket_def])
    have hsum_term : ∀ (u : DaniMainkar R G) (a : Fin s → R),
        ∑ k : Fin s, (a k • diagDeriv (R := R) G (σ k) u -
          (0 : R) • diagDeriv (R := R) G (σ k) u) =
        ∑ k : Fin s, a k • diagDeriv (R := R) G (σ k) u := fun _ _ ↦ by simp
    have hsw : ∀ (a b : Fin s → R) (u : DaniMainkar R G),
        ∑ k : Fin s, ∑ j : Fin s,
          a k • b j • diagDeriv (R := R) G (σ k) (diagDeriv (R := R) G (σ j) u) =
        ∑ k : Fin s, ∑ j : Fin s,
          b k • a j • diagDeriv (R := R) G (σ k) (diagDeriv (R := R) G (σ j) u) :=
      fun a b u ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_comm, diagDeriv_comm]
    let D (k : Fin s) := diagDeriv (R := R) G (σ k)
    let ax := x.tor.vert; let ay := y.tor.vert; let az := z.tor.vert
    have hL : ⁅x, ⁅y, z⁆⁆.nil =
        ⁅x.nil, ⁅y.nil, z.nil⁆⁆ +
        ∑ k, az k • ⁅x.nil, D k y.nil⁆ - ∑ k, ay k • ⁅x.nil, D k z.nil⁆ -
        ∑ k, ax k • (⁅D k y.nil, z.nil⁆ + ⁅y.nil, D k z.nil⁆) -
        ∑ k, ∑ j, ax k • az j • D k (D j y.nil) +
        ∑ k, ∑ j, ax k • ay j • D k (D j z.nil) := by
      have hz0 : ∀ k, (0 : AbelianTorus R s).vert k = 0 := fun _ ↦ rfl
      simp only [ggi_bracket_def, D, ax, ay, az, hz0, zero_smul, zero_sub, lie_add, lie_sum,
        lie_sub, lie_smul, map_add, map_sum, map_sub, map_smul, diagDeriv_lie,
        smul_add, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      abel
    have hR1 : ⁅⁅x, y⁆, z⁆.nil =
        ⁅⁅x.nil, y.nil⁆, z.nil⁆ +
        ∑ k, ay k • ⁅D k x.nil, z.nil⁆ - ∑ k, ax k • ⁅D k y.nil, z.nil⁆ +
        ∑ k, az k • (⁅D k x.nil, y.nil⁆ + ⁅x.nil, D k y.nil⁆) +
        ∑ k, ∑ j, az k • ay j • D k (D j x.nil) -
        ∑ k, ∑ j, az k • ax j • D k (D j y.nil) := by
      have hz0 : ∀ k, (0 : AbelianTorus R s).vert k = 0 := fun _ ↦ rfl
      simp only [ggi_bracket_def, D, ax, ay, az, hz0, zero_smul, sub_zero, add_lie, sum_lie,
        sub_lie, smul_lie, map_add, map_sum, map_sub, map_smul, diagDeriv_lie,
        smul_add, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    have hR2 : ⁅y, ⁅x, z⁆⁆.nil =
        ⁅y.nil, ⁅x.nil, z.nil⁆⁆ +
        ∑ k, az k • ⁅y.nil, D k x.nil⁆ - ∑ k, ax k • ⁅y.nil, D k z.nil⁆ -
        ∑ k, ay k • (⁅D k x.nil, z.nil⁆ + ⁅x.nil, D k z.nil⁆) -
        ∑ k, ∑ j, ay k • az j • D k (D j x.nil) +
        ∑ k, ∑ j, ay k • ax j • D k (D j z.nil) := by
      have hz0 : ∀ k, (0 : AbelianTorus R s).vert k = 0 := fun _ ↦ rfl
      simp only [ggi_bracket_def, D, ax, ay, az, hz0, zero_smul, zero_sub, lie_add, lie_sum,
        lie_sub, lie_smul, map_add, map_sum, map_sub, map_smul, diagDeriv_lie,
        smul_add, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      abel
    have hcancel : ∀ (k : Fin s), ⁅D k x.nil, y.nil⁆ + ⁅y.nil, D k x.nil⁆ = 0 := fun k ↦ by
      rw [← lie_skew y.nil (D k x.nil), add_neg_cancel]
    have hsum0 : ∑ k : Fin s, az k • ⁅D k x.nil, y.nil⁆ +
        ∑ k : Fin s, az k • ⁅y.nil, D k x.nil⁆ = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [← smul_add, hcancel k, smul_zero]
    have hdiff :
        ⁅x, ⁅y, z⁆⁆.nil - (⁅⁅x, y⁆, z⁆.nil + ⁅y, ⁅x, z⁆⁆.nil) =
          -((∑ k : Fin s, az k • ⁅D k x.nil, y.nil⁆) +
            (∑ k : Fin s, az k • ⁅y.nil, D k x.nil⁆)) := by
      rw [hL, hR1, hR2, leibniz_lie x.nil y.nil z.nil]
      simp only [smul_add, Finset.sum_add_distrib]
      have h1 := hsw ax az y.nil
      have h2 := hsw ax ay z.nil
      have h3 := hsw az ay x.nil
      change _ = _ at h1 h2 h3
      simp only [D] at *
      rw [h1, h2, h3]
      abel
    rw [hsum0, neg_zero] at hdiff
    rw [ggi_add_nil]
    exact sub_eq_zero.mp hdiff

instance : LieAlgebra R (GGISolvable R G σ) where
  lie_smul r x y := by
    apply GGISolvable.ext _ (by simp [ggi_bracket_def])
    rw [ggi_bracket_def, ggi_smul_nil, ggi_bracket_def]
    change ⁅x.nil, r • y.nil⁆ + ∑ k : Fin s,
        ((r • y.tor).vert k • diagDeriv G (σ k) x.nil -
         x.tor.vert k • diagDeriv G (σ k) (r • y.nil)) =
      r • (⁅x.nil, y.nil⁆ + ∑ k : Fin s,
        (y.tor.vert k • diagDeriv G (σ k) x.nil - x.tor.vert k • diagDeriv G (σ k) y.nil))
    have hsm : ∀ k, (r • y.tor).vert k = r * y.tor.vert k := fun _ ↦ rfl
    simp only [hsm, lie_smul, map_smul, smul_add, smul_sub, Finset.smul_sum, mul_smul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm r (x.tor.vert k)]

/-- The residual vertex set `V \ ⋃ k, σ k`. -/
def residualVerts [Fintype V] (σ : Fin s → Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ k : Fin s, v ∉ σ k

/-- The residual induced graph `G̃` on vertices not belonging to any `σ k`
(ABGGLP 2025, Thm. `isothm`). -/
def ggiResidualGraph [Fintype V] (G : SimpleGraph V) (σ : Fin s → Finset V) :
    SimpleGraph (residualVerts σ) :=
  G.induce (residualVerts σ : Set V)

/-- Lie algebra inclusion `DaniMainkar R G̃ × AbelianTorus R s →ₗ⁅R⁆ GGISolvable R G σ`. -/
def ggiRestrIncl [Fintype V] (σ : Fin s → Finset V) :
    (DaniMainkar R (ggiResidualGraph G σ) × AbelianTorus R s) →ₗ⁅R⁆ GGISolvable R G σ where
  toFun := fun ⟨x, a⟩ ↦
    ⟨{ vert := fun v ↦ if h : v ∈ residualVerts σ then x.vert ⟨v, h⟩ else 0
       edge := fun e ↦
         if h : e.val.1 ∈ residualVerts σ ∧ e.val.2 ∈ residualVerts σ then
           x.edge ⟨(⟨e.val.1, h.1⟩, ⟨e.val.2, h.2⟩), e.property.1, e.property.2⟩
         else 0 },
     a⟩
  map_add' := fun ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ ↦ by
    refine GGISolvable.ext ?_ (by rfl)
    ext v
    · change (if h : v ∈ residualVerts σ then x₁.vert ⟨v, h⟩ + x₂.vert ⟨v, h⟩ else 0) =
        (if h : v ∈ residualVerts σ then x₁.vert ⟨v, h⟩ else 0) +
        (if h : v ∈ residualVerts σ then x₂.vert ⟨v, h⟩ else 0)
      by_cases hv : v ∈ residualVerts σ <;> simp [hv]
    · change (if h : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ then
          x₁.edge ⟨(⟨v.val.1, h.1⟩, ⟨v.val.2, h.2⟩), v.property.1, v.property.2⟩ +
          x₂.edge ⟨(⟨v.val.1, h.1⟩, ⟨v.val.2, h.2⟩), v.property.1, v.property.2⟩ else 0) =
        (if h : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ then
          x₁.edge ⟨(⟨v.val.1, h.1⟩, ⟨v.val.2, h.2⟩), v.property.1, v.property.2⟩ else 0) +
        (if h : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ then
          x₂.edge ⟨(⟨v.val.1, h.1⟩, ⟨v.val.2, h.2⟩), v.property.1, v.property.2⟩ else 0)
      by_cases hv : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ <;> simp [hv]
  map_smul' := fun r ⟨x, a⟩ ↦ by
    refine GGISolvable.ext ?_ (by simp)
    ext v
    · change (if h : v ∈ residualVerts σ then r * x.vert ⟨v, h⟩ else 0) =
        r * (if h : v ∈ residualVerts σ then x.vert ⟨v, h⟩ else 0)
      by_cases hv : v ∈ residualVerts σ <;> simp [hv]
    · change (if h : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ then
          r * x.edge ⟨(⟨v.val.1, h.1⟩, ⟨v.val.2, h.2⟩), v.property.1, v.property.2⟩ else 0) =
        r * (if h : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ then
          x.edge ⟨(⟨v.val.1, h.1⟩, ⟨v.val.2, h.2⟩), v.property.1, v.property.2⟩ else 0)
      by_cases hv : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ <;> simp [hv]
  map_lie' := fun {p₁ p₂} ↦ by
    rcases p₁ with ⟨x₁, a₁⟩; rcases p₂ with ⟨x₂, a₂⟩
    have hdiag : ∀ (x : DaniMainkar R (ggiResidualGraph G σ)) (k : Fin s),
        diagDeriv (R := R) G (σ k)
          ({ vert := fun v ↦ if h : v ∈ residualVerts σ then x.vert ⟨v, h⟩ else 0
             edge := fun e ↦
               if h : e.val.1 ∈ residualVerts σ ∧ e.val.2 ∈ residualVerts σ then
                 x.edge ⟨(⟨e.val.1, h.1⟩, ⟨e.val.2, h.2⟩), e.property.1, e.property.2⟩
               else 0 } : DaniMainkar R G) = 0 := fun x k ↦ by
      ext v
      · dsimp only [diagDeriv, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h1 h2
        · exact absurd h1 ((Finset.mem_filter.mp h2).2 k)
        · simp
        · simp
        · simp
      · dsimp only [diagDeriv, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h1 : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ
        · rw [dite_eq_left h1,
            ite_eq_right ((Finset.mem_filter.mp h1.1).2 k),
            ite_eq_right ((Finset.mem_filter.mp h1.2).2 k), add_zero, zero_mul]
          rfl
        · rw [dite_eq_right h1, mul_zero]
          rfl
    · apply GGISolvable.ext
      · simp only [ggi_bracket_def, hdiag, smul_zero, sub_self, Finset.sum_const_zero, add_zero]
        ext v
        · change (if h : v ∈ residualVerts σ then (0 : R) else 0) = 0; split_ifs <;> rfl
        · change (if h : v.val.1 ∈ residualVerts σ ∧ v.val.2 ∈ residualVerts σ then
              x₁.vert ⟨v.val.1, h.1⟩ * x₂.vert ⟨v.val.2, h.2⟩ -
              x₁.vert ⟨v.val.2, h.2⟩ * x₂.vert ⟨v.val.1, h.1⟩ else 0) =
            (if h1 : v.val.1 ∈ residualVerts σ then x₁.vert ⟨v.val.1, h1⟩ else 0) *
              (if h2 : v.val.2 ∈ residualVerts σ then x₂.vert ⟨v.val.2, h2⟩ else 0) -
            (if h2 : v.val.2 ∈ residualVerts σ then x₁.vert ⟨v.val.2, h2⟩ else 0) *
              (if h1 : v.val.1 ∈ residualVerts σ then x₂.vert ⟨v.val.1, h1⟩ else 0)
          by_cases h1 : v.val.1 ∈ residualVerts σ <;> by_cases h2 : v.val.2 ∈ residualVerts σ <;>
            simp [h1, h2]
      · apply DaniMainkar.ext
        · funext v; rfl
        · funext e; exact e.property.2.elim

/-- Lie algebra projection `GGISolvable R G σ →ₗ⁅R⁆ DaniMainkar R G̃ × AbelianTorus R s`. -/
def ggiRestrProj [Fintype V] (σ : Fin s → Finset V) :
    GGISolvable R G σ →ₗ⁅R⁆ (DaniMainkar R (ggiResidualGraph G σ) × AbelianTorus R s) where
  toFun x :=
    ({ vert := fun v ↦ x.nil.vert v.val
       edge := fun e ↦ x.nil.edge ⟨(e.val.1.val, e.val.2.val), e.property.1, e.property.2⟩ },
     x.tor)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {x y} ↦ by
    have hsum_v : ∀ (f : Fin s → DaniMainkar R G) (u : V),
        (∑ k : Fin s, f k).vert u = ∑ k : Fin s, (f k).vert u := fun f u ↦ by
      induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
      | empty => rfl
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (f a).vert u + (∑ x ∈ t, f x).vert u = (f a).vert u + ∑ x ∈ t, (f x).vert u
        rw [ih]
    have hsum_e : ∀ (f : Fin s → DaniMainkar R G) (e : OrderedEdge G),
        (∑ k : Fin s, f k).edge e = ∑ k : Fin s, (f k).edge e := fun f e ↦ by
      induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
      | empty => rfl
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (f a).edge e + (∑ x ∈ t, f x).edge e = (f a).edge e + ∑ x ∈ t, (f x).edge e
        rw [ih]
    let dterm (k : Fin s) : DaniMainkar R G :=
      y.tor.vert k • diagDeriv G (σ k) x.nil - x.tor.vert k • diagDeriv G (σ k) y.nil
    apply Prod.ext
    · ext v
      · have hv := (Finset.mem_filter.mp v.property).2
        simp only [ggi_bracket_def]
        change (⁅x.nil, y.nil⁆).vert v.val + (∑ k : Fin s, dterm k).vert v.val = 0
        rw [hsum_v]
        change (0 : R) + ∑ k : Fin s,
            (y.tor.vert k * ((if v.val ∈ σ k then (1 : R) else 0) * x.nil.vert v.val) -
             x.tor.vert k * ((if v.val ∈ σ k then (1 : R) else 0) * y.nil.vert v.val)) = 0
        simp [hv]
      · have h1 := (Finset.mem_filter.mp v.val.1.property).2
        have h2 := (Finset.mem_filter.mp v.val.2.property).2
        simp only [ggi_bracket_def]
        change (⁅x.nil, y.nil⁆).edge ⟨(v.val.1.val, v.val.2.val), v.property.1, v.property.2⟩ +
            (∑ k : Fin s, dterm k).edge ⟨(v.val.1.val, v.val.2.val), v.property.1, v.property.2⟩ = _
        rw [hsum_e]
        change (x.nil.vert v.val.1.val * y.nil.vert v.val.2.val -
              x.nil.vert v.val.2.val * y.nil.vert v.val.1.val) +
            ∑ k : Fin s,
              (y.tor.vert k * (((if v.val.1.val ∈ σ k then (1 : R) else 0) +
                  (if v.val.2.val ∈ σ k then (1 : R) else 0)) *
                  x.nil.edge ⟨(v.val.1.val, v.val.2.val), v.property.1, v.property.2⟩) -
               x.tor.vert k * (((if v.val.1.val ∈ σ k then (1 : R) else 0) +
                  (if v.val.2.val ∈ σ k then (1 : R) else 0)) *
                  y.nil.edge ⟨(v.val.1.val, v.val.2.val), v.property.1, v.property.2⟩)) =
            x.nil.vert v.val.1.val * y.nil.vert v.val.2.val -
              x.nil.vert v.val.2.val * y.nil.vert v.val.1.val
        simp [h1, h2]
    · apply DaniMainkar.ext
      · funext v; rfl
      · funext e; exact e.property.2.elim

lemma ggiRestrProj_comp_incl [Fintype V] (σ : Fin s → Finset V)
    (p : DaniMainkar R (ggiResidualGraph G σ) × AbelianTorus R s) :
    ggiRestrProj G σ (ggiRestrIncl G σ p) = p := by
  rcases p with ⟨x, a⟩
  apply Prod.ext
  · ext v
    · simp [ggiRestrProj, ggiRestrIncl]
    · simp [ggiRestrProj, ggiRestrIncl]
  · rfl

/-- The `m`-th ideal in the ascending codimension-1 chain from `DaniMainkar R G` to
`GGISolvable R G σ` (ABGGLP 2025, Prop. 10). -/
def ggiIdeal (σ : Fin s → Finset V) (m : ℕ) : LieIdeal R (GGISolvable R G σ) where
  carrier := {x | ∀ k : Fin s, m ≤ k.val → x.tor.vert k = 0}
  add_mem' {x y} hx hy k hk := by
    have h := hx k hk; have h' := hy k hk
    change x.tor.vert k + y.tor.vert k = 0; rw [h, h', add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r x hx k hk := by
    have h := hx k hk
    change r * x.tor.vert k = 0; rw [h, mul_zero]
  lie_mem := fun {_ _} _ _ _ ↦ rfl

end Instances

end DaniMainkar
