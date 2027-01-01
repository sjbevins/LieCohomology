/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.AGGHK
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.Sigma

/-!
# Gadget-free dictionary between 2-local QSAT and basic cohomology (Aldi–Gharibian–Rudolph 2026)

Formalizes the algebraic core of Theorem 11 (Dictionary Theorem) of Aldi–Gharibian–Rudolph
(`arXiv:2612.20269v1`, December 12, 2026) over an arbitrary field `k`:

* `DaniMainkar.TwoLocalQSAT`: a strictly 2-local rank-1 constraint system on `n` qudits of
  local dimensions `d : Fin n → ℕ`.
* `DaniMainkar.QuditState`, `DaniMainkar.satisfyingSubspace`: the `n`-qudit state space and the
  common kernel of all 2-local constraint functionals.
* `DaniMainkar.QsatLieAlg`: the explicit 2-step nilpotent Lie algebra `g_I` with vertex space
  `V = Σ l, Fin (d l)` and central space `Z = cliqueEdges ⊕ clauses`, with `LieRing`,
  `LieAlgebra k`, and `2`-step nilpotency instances.
* `DaniMainkar.qsatBasicCohomDualEquivSatisfying`: canonical linear isomorphism between the dual
  of the degree-`n` basic cohomology `(H_B^n(g_I))^*` and `satisfyingSubspace I` (hence
  `Module.finrank k (qsatBasicCohom I) = Module.finrank k (satisfyingSubspace I)` and
  `qsatBasicCohom I` is linearly isomorphic to `satisfyingSubspace I`, and nontrivial iff `I` is
  satisfiable).
* `DaniMainkar.qsatCliqueQuotEquiv`: quotienting `QsatLieAlg I` by the clause generators yields
  the Dani–Mainkar Lie algebra of the disjoint union of cliques `K_{d_1} + … + K_{d_n}`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieModule.Cohomology

/-! ### 1. Strictly 2-local QSAT instances -/

/-- A strictly 2-local rank-1 QSAT instance on `n` qudits of local dimensions `d l ≥ 2`, with
`numClauses` constraints acting on distinct pairs `p₁ c < p₂ c` via amplitudes `amp c i j`. -/
structure TwoLocalQSAT (k : Type u) [Field k] where
  /-- Number of qudits. -/
  n : ℕ
  /-- Local dimension of each qudit. -/
  d : Fin n → ℕ
  /-- Every qudit has dimension at least `2`. -/
  two_le_d : ∀ l : Fin n, 2 ≤ d l
  /-- Number of rank-1 2-local constraint terms. -/
  numClauses : ℕ
  /-- First qudit index of each constraint. -/
  p₁ : Fin numClauses → Fin n
  /-- Second qudit index of each constraint. -/
  p₂ : Fin numClauses → Fin n
  /-- Constraints act on strictly ordered pairs of distinct qudits. -/
  p₁_lt_p₂ : ∀ c : Fin numClauses, p₁ c < p₂ c
  /-- Amplitude matrix of each rank-1 2-local constraint. -/
  amp : ∀ c : Fin numClauses, Fin (d (p₁ c)) → Fin (d (p₂ c)) → k

/-- The computational-basis vertex index type `Σ l, Fin (I.d l)`. -/
abbrev QsatVert {k : Type u} [Field k] (I : TwoLocalQSAT k) : Type :=
  Σ l : Fin I.n, Fin (I.d l)

/-- Intra-qudit clique-edge index type `Σ l, {(i, j) | i < j}`. -/
abbrev QsatCliqueEdge {k : Type u} [Field k] (I : TwoLocalQSAT k) : Type :=
  Σ l : Fin I.n, { p : Fin (I.d l) × Fin (I.d l) // p.1 < p.2 }

/-- The `n`-qudit state space `(∀ l, Fin (I.d l)) → k`. -/
abbrev QuditState {k : Type u} [Field k] (I : TwoLocalQSAT k) : Type u :=
  (∀ l : Fin I.n, Fin (I.d l)) → k

/-- The subspace of satisfying (zero-energy) states annihilated by every 2-local constraint
functional (Aldi–Gharibian–Rudolph `2612.20269v1`, Thm. 11). -/
def satisfyingSubspace {k : Type u} [Field k] (I : TwoLocalQSAT k) :
    Submodule k (QuditState I) where
  carrier := { Ψ | ∀ (c : Fin I.numClauses) (s : ∀ l : Fin I.n, Fin (I.d l)),
    ∑ i : Fin (I.d (I.p₁ c)), ∑ j : Fin (I.d (I.p₂ c)),
      I.amp c i j * Ψ (Function.update (Function.update s (I.p₁ c) i) (I.p₂ c) j) = 0 }
  add_mem' {Ψ₁ Ψ₂} h₁ h₂ c s := by
    change ∑ i, ∑ j, I.amp c i j * (Ψ₁ _ + Ψ₂ _) = 0
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h₁ c s, h₂ c s, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' r {Ψ} h c s := by
    change ∑ i, ∑ j, I.amp c i j * (r * Ψ _) = 0
    have heq : ∑ i, ∑ j, I.amp c i j * (r * Ψ (Function.update (Function.update s (I.p₁ c) i)
          (I.p₂ c) j)) =
        r * ∑ i, ∑ j, I.amp c i j * Ψ (Function.update (Function.update s (I.p₁ c) i)
          (I.p₂ c) j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, h c s, mul_zero]

/-! ### 2. The 2-step nilpotent Lie algebra `g_I` -/

/-- Underlying vector space of the 2-step nilpotent Lie algebra `g_I` attached to a 2-local QSAT
instance `I` (Aldi–Gharibian–Rudolph `2612.20269v1`, eq. (7)). -/
@[ext]
structure QsatLieAlg {k : Type u} [Field k] (I : TwoLocalQSAT k) : Type u where
  /-- Vertex coordinates (one per qudit computational-basis state). -/
  vert : QsatVert I → k
  /-- Intra-qudit clique-edge coordinates. -/
  clique : QsatCliqueEdge I → k
  /-- Cross-qudit clause-generator coordinates. -/
  clause : Fin I.numClauses → k

namespace QsatLieAlg

variable {k : Type u} [Field k] {I : TwoLocalQSAT k}

instance : Zero (QsatLieAlg I) := ⟨⟨0, 0, 0⟩⟩
instance : Add (QsatLieAlg I) := ⟨fun x y ↦ ⟨x.vert + y.vert, x.clique + y.clique,
  x.clause + y.clause⟩⟩
instance : Neg (QsatLieAlg I) := ⟨fun x ↦ ⟨-x.vert, -x.clique, -x.clause⟩⟩
instance : Sub (QsatLieAlg I) := ⟨fun x y ↦ ⟨x.vert - y.vert, x.clique - y.clique,
  x.clause - y.clause⟩⟩
instance : SMul ℕ (QsatLieAlg I) := ⟨fun m x ↦ ⟨m • x.vert, m • x.clique, m • x.clause⟩⟩
instance : SMul ℤ (QsatLieAlg I) := ⟨fun m x ↦ ⟨m • x.vert, m • x.clique, m • x.clause⟩⟩
instance : SMul k (QsatLieAlg I) := ⟨fun r x ↦ ⟨r • x.vert, r • x.clique, r • x.clause⟩⟩

instance : AddCommGroup (QsatLieAlg I) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ m a := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' m a := by ext <;> exact SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m a := by ext <;> exact SubNegMonoid.zsmul_neg' m _

instance : Module k (QsatLieAlg I) where
  one_smul a := by ext <;> exact one_smul k _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul k _

/-- The 2-step nilpotent Lie bracket of `QsatLieAlg I`. -/
def qsatBracket (x y : QsatLieAlg I) : QsatLieAlg I where
  vert := 0
  clique e := x.vert ⟨e.1, e.2.val.1⟩ * y.vert ⟨e.1, e.2.val.2⟩ -
    x.vert ⟨e.1, e.2.val.2⟩ * y.vert ⟨e.1, e.2.val.1⟩
  clause c := ∑ i : Fin (I.d (I.p₁ c)), ∑ j : Fin (I.d (I.p₂ c)),
    I.amp c i j * (x.vert ⟨I.p₁ c, i⟩ * y.vert ⟨I.p₂ c, j⟩ -
      x.vert ⟨I.p₂ c, j⟩ * y.vert ⟨I.p₁ c, i⟩)

instance : Bracket (QsatLieAlg I) (QsatLieAlg I) := ⟨qsatBracket⟩

instance : LieRing (QsatLieAlg I) where
  add_lie x y z := by
    ext e
    · exact (add_zero 0).symm
    · change (x.vert _ + y.vert _) * z.vert _ - (x.vert _ + y.vert _) * z.vert _ =
        (x.vert _ * z.vert _ - x.vert _ * z.vert _) + (y.vert _ * z.vert _ - y.vert _ * z.vert _)
      ring
    · change ∑ i, ∑ j, I.amp _ i j * ((x.vert _ + y.vert _) * z.vert _ -
        (x.vert _ + y.vert _) * z.vert _) =
        (∑ i, ∑ j, I.amp _ i j * _) + (∑ i, ∑ j, I.amp _ i j * _)
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_add x y z := by
    ext e
    · exact (add_zero 0).symm
    · change x.vert _ * (y.vert _ + z.vert _) - x.vert _ * (y.vert _ + z.vert _) =
        (x.vert _ * y.vert _ - x.vert _ * y.vert _) + (x.vert _ * z.vert _ - x.vert _ * z.vert _)
      ring
    · change ∑ i, ∑ j, I.amp _ i j * (x.vert _ * (y.vert _ + z.vert _) -
        x.vert _ * (y.vert _ + z.vert _)) =
        (∑ i, ∑ j, I.amp _ i j * _) + (∑ i, ∑ j, I.amp _ i j * _)
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_self x := by
    ext
    · rfl
    · change x.vert _ * x.vert _ - x.vert _ * x.vert _ = 0; ring
    · change ∑ i, ∑ j, I.amp _ i j * (x.vert _ * x.vert _ - x.vert _ * x.vert _) = 0
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring
  leibniz_lie x y z := by
    have h0' : ∀ a b c : QsatLieAlg I, ⁅a, ⁅b, c⁆⁆ = 0 := fun a b c ↦ by
      ext <;> simp [Bracket.bracket, qsatBracket] <;> rfl
    have h0'' : ∀ a b c : QsatLieAlg I, ⁅⁅a, b⁆, c⁆ = 0 := fun a b c ↦ by
      ext <;> simp [Bracket.bracket, qsatBracket] <;> rfl
    rw [h0' x y z, h0'' x y z, h0' y x z, add_zero]

instance : LieAlgebra k (QsatLieAlg I) where
  lie_smul r x y := by
    ext e
    · change (0 : k) = r * 0; ring
    · change x.vert _ * (r * y.vert _) - x.vert _ * (r * y.vert _) =
        r * (x.vert _ * y.vert _ - x.vert _ * y.vert _)
      ring
    · change ∑ i, ∑ j, I.amp _ i j * (x.vert _ * (r * y.vert _) -
        x.vert _ * (r * y.vert _)) = r * ∑ i, ∑ j, I.amp _ i j * _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `QsatLieAlg I` is 2-step nilpotent: every triple bracket vanishes. -/
theorem bracket_bracket_eq_zero (x y z : QsatLieAlg I) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  ext <;> simp [Bracket.bracket, qsatBracket] <;> rfl

/-- Disjoint union of cliques `K_{d_1} + … + K_{d_n}` on `QsatVert I` with lexicographic order. -/
def cliqueUnionGraph (I : TwoLocalQSAT k) : SimpleGraph (Lex (QsatVert I)) where
  Adj u v := u ≠ v ∧ (ofLex u).1 = (ofLex v).1
  symm := ⟨fun _ _ ⟨hne, h1⟩ ↦ ⟨hne.symm, h1.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The clause ideal `{x ∈ g_I | x.vert = 0 ∧ x.clique = 0}` inside the center of `g_I`. -/
def clauseIdeal (I : TwoLocalQSAT k) : LieIdeal k (QsatLieAlg I) where
  carrier := { x | x.vert = 0 ∧ x.clique = 0 }
  add_mem' {a b} ha hb :=
    ⟨by change a.vert + b.vert = 0; rw [ha.1, hb.1, add_zero],
     by change a.clique + b.clique = 0; rw [ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {a} ha :=
    ⟨by change r • a.vert = 0; rw [ha.1, smul_zero],
     by change r • a.clique = 0; rw [ha.2, smul_zero]⟩
  lie_mem {_ b} hb :=
    ⟨rfl, funext fun e ↦ by
      change _ * b.vert _ - _ * b.vert _ = 0
      rw [hb.1]; simp⟩

/-- Ordered edge correspondence between `QsatCliqueEdge I` and
`OrderedEdge (cliqueUnionGraph I)`. -/
noncomputable def cliqueEdgeEquiv (I : TwoLocalQSAT k) :
    QsatCliqueEdge I ≃ OrderedEdge (cliqueUnionGraph I) :=
  let toF : QsatCliqueEdge I → OrderedEdge (cliqueUnionGraph I) :=
    fun e ↦ ⟨(toLex (⟨e.1, e.2.val.1⟩ : QsatVert I), toLex (⟨e.1, e.2.val.2⟩ : QsatVert I)),
      ⟨@Sigma.Lex.right (Fin I.n) (fun l ↦ Fin (I.d l)) (· < ·) (fun _ x₁ x₂ ↦ x₁ < x₂)
        e.1 e.2.val.1 e.2.val.2 e.2.property,
       ⟨fun h ↦ ne_of_lt e.2.property (eq_of_heq (Sigma.mk.inj (congrArg ofLex h)).2), rfl⟩⟩⟩
  have hinj : Function.Injective toF := by
    rintro ⟨l₁, ⟨⟨a₁, b₁⟩, h₁⟩⟩ ⟨l₂, ⟨⟨a₂, b₂⟩, h₂⟩⟩ heq
    have hp := congrArg Subtype.val heq
    have h1 := congrArg ofLex (congrArg Prod.fst hp)
    have h2 := congrArg ofLex (congrArg Prod.snd hp)
    have hl : l₁ = l₂ := (Sigma.mk.inj h1).1
    subst hl
    have ha : a₁ = a₂ := eq_of_heq (Sigma.mk.inj h1).2
    have hb : b₁ = b₂ := eq_of_heq (Sigma.mk.inj h2).2
    subst ha; subst hb; rfl
  have hsurj : Function.Surjective toF := by
    rintro ⟨⟨u, v⟩, huv, hadj⟩
    rcases hu : ofLex u with ⟨l₁, i₁⟩
    rcases hv : ofLex v with ⟨l₂, i₂⟩
    have hl : l₁ = l₂ := by simpa [hu, hv] using hadj.2
    subst hl
    have hlt : i₁ < i₂ := by
      change Sigma.Lex (· < ·) (fun _ x₁ x₂ ↦ x₁ < x₂) (ofLex u) (ofLex v) at huv
      rw [hu, hv] at huv
      cases huv with
      | left _ _ h => exact absurd h (lt_irrefl _)
      | right _ _ h => exact h
    refine ⟨⟨l₁, ⟨(i₁, i₂), hlt⟩⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (congrArg toLex hu.symm).trans (toLex_ofLex u)
    · exact (congrArg toLex hv.symm).trans (toLex_ofLex v)
  Equiv.ofBijective toF ⟨hinj, hsurj⟩

/-- Quotienting `QsatLieAlg I` by `clauseIdeal I` recovers the Dani–Mainkar Lie algebra of the
disjoint union of cliques `K_{d_1} + … + K_{d_n}` (clique partition property of
Aldi–Gharibian–Rudolph `2612.20269v1`, Def. 10 & Thm. 11). -/
noncomputable def qsatCliqueQuotEquiv (I : TwoLocalQSAT k) :
    (QsatLieAlg I ⧸ clauseIdeal I) ≃ₗ⁅k⁆ DaniMainkar k (cliqueUnionGraph I) := by
  let f : QsatLieAlg I →ₗ⁅k⁆ DaniMainkar k (cliqueUnionGraph I) :=
    { toFun := fun x ↦
        { vert := fun u ↦ x.vert (ofLex u)
          edge := fun e ↦ x.clique ((cliqueEdgeEquiv I).symm e) }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {x y} ↦ by
        ext t
        · rfl
        · rcases t with ⟨⟨u, v⟩, huv, hadj⟩
          rcases hu : ofLex u with ⟨l₁, i₁⟩
          rcases hv : ofLex v with ⟨l₂, i₂⟩
          have hl : l₁ = l₂ := by simpa [hu, hv] using hadj.2
          subst hl
          have hlt : i₁ < i₂ := by
            change Sigma.Lex (· < ·) (fun _ x₁ x₂ ↦ x₁ < x₂) (ofLex u) (ofLex v) at huv
            rw [hu, hv] at huv
            cases huv with
            | left _ _ h => exact absurd h (lt_irrefl _)
            | right _ _ h => exact h
          let e₀ : QsatCliqueEdge I := ⟨l₁, ⟨(i₁, i₂), hlt⟩⟩
          have heq : cliqueEdgeEquiv I e₀ = ⟨(u, v), huv, hadj⟩ := by
            apply Subtype.ext; apply Prod.ext
            · simp only [cliqueEdgeEquiv, e₀]
              exact (congrArg toLex hu.symm).trans (toLex_ofLex u)
            · simp only [cliqueEdgeEquiv, e₀]
              exact (congrArg toLex hv.symm).trans (toLex_ofLex v)
          have hsym : (cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩ = e₀ :=
            (cliqueEdgeEquiv I).symm_apply_eq.mpr heq.symm
          change x.vert ⟨((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).1,
              ((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).2.val.1⟩ *
            y.vert ⟨((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).1,
              ((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).2.val.2⟩ -
            x.vert ⟨((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).1,
              ((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).2.val.2⟩ *
            y.vert ⟨((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).1,
              ((cliqueEdgeEquiv I).symm ⟨(u, v), huv, hadj⟩).2.val.1⟩ =
            x.vert (ofLex u) * y.vert (ofLex v) - x.vert (ofLex v) * y.vert (ofLex u)
          rw [hsym, hu, hv] }
  have hker : f.ker = clauseIdeal I := by
    ext x
    simp only [LieHom.mem_ker]
    constructor
    · intro h0
      refine ⟨funext fun u ↦ ?_, funext fun e ↦ ?_⟩
      · exact congrFun (congrArg DaniMainkar.vert h0) (toLex u)
      · have := congrFun (congrArg DaniMainkar.edge h0) (cliqueEdgeEquiv I e)
        simpa [f] using this
    · rintro ⟨hv, hc⟩
      apply DaniMainkar.ext
      · funext u; exact congrFun hv (ofLex u)
      · funext e; exact congrFun hc ((cliqueEdgeEquiv I).symm e)
  have hsurj : Function.Surjective f := fun y ↦
    ⟨⟨fun u ↦ y.vert (toLex u), fun e ↦ y.edge (cliqueEdgeEquiv I e), 0⟩, by
      apply DaniMainkar.ext
      · rfl
      · funext e; simp [f]⟩
  let g : (QsatLieAlg I ⧸ clauseIdeal I) →ₗ⁅k⁆ DaniMainkar k (cliqueUnionGraph I) :=
    { toFun := (clauseIdeal I).toSubmodule.liftQ f.toLinearMap
        (fun x hx ↦ by
          change f x = 0
          exact (LieHom.mem_ker).mp (hker.symm ▸ hx))
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r a ↦ map_smul _ r a
      map_lie' := fun {a b} ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        exact f.map_lie x y }
  exact LieEquiv.ofBijective g ⟨by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [eq_comm, Submodule.Quotient.eq]
    have hx : f (x₂ - x₁) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (Eq.symm hq)
    exact hker ▸ hx,
    fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩

end QsatLieAlg

/-! ### 3. Dictionary theorem: basic cohomology dual ≅ satisfying states -/

section Dictionary

variable {k : Type u} [Field k] (I : TwoLocalQSAT k)

/-- Index of basis `n`-forms in `Λ^n V*`: `n`-element subsets of `QsatVert I`. -/
abbrev QsatVertIdx (I : TwoLocalQSAT k) : Type :=
  { s : Finset (Lex (QsatVert I)) // s.card = I.n }

/-- The `n`-element vertex subset corresponding to a computational basis state `s`. -/
def stateToIdx (s : ∀ l : Fin I.n, Fin (I.d l)) : QsatVertIdx I :=
  ⟨Finset.univ.image fun l : Fin I.n ↦ toLex (⟨l, s l⟩ : QsatVert I), by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by
      exact congrArg Sigma.fst (congrArg ofLex h), Finset.card_univ, Fintype.card_fin]⟩

lemma stateToIdx_injective : Function.Injective (stateToIdx I) := by
  intro s₁ s₂ h
  funext l
  have hm : toLex (⟨l, s₁ l⟩ : QsatVert I) ∈ (stateToIdx I s₂).val := by
    rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
  obtain ⟨l', _, hl'⟩ := Finset.mem_image.mp hm
  have heq := congrArg ofLex hl'
  have hl_eq : l' = l := congrArg Sigma.fst heq
  subst hl_eq
  exact (eq_of_heq (Sigma.mk.inj heq).2).symm

/-- A vertex `n`-subset comes from a computational basis state iff it contains no clique edge. -/
lemma mem_range_stateToIdx_iff (T : QsatVertIdx I) :
    (∃ s, stateToIdx I s = T) ↔
      ∀ e : QsatCliqueEdge I,
        ¬(toLex ⟨e.1, e.2.val.1⟩ ∈ T.val ∧ toLex ⟨e.1, e.2.val.2⟩ ∈ T.val) := by
  constructor
  · rintro ⟨s, rfl⟩ e ⟨h1, h2⟩
    rcases e with ⟨l, ⟨⟨i, j⟩, hij⟩⟩
    obtain ⟨l₁, _, hl₁⟩ := Finset.mem_image.mp h1
    obtain ⟨l₂, _, hl₂⟩ := Finset.mem_image.mp h2
    have he1' : (⟨l₁, s l₁⟩ : QsatVert I) = ⟨l, i⟩ := congrArg ofLex hl₁
    have he2' : (⟨l₂, s l₂⟩ : QsatVert I) = ⟨l, j⟩ := congrArg ofLex hl₂
    have hneq : (⟨l, i⟩ : QsatVert I) ≠ ⟨l, j⟩ := fun h ↦
      ne_of_lt hij (eq_of_heq (Sigma.mk.inj h).2)
    have hl_eq : l₁ = l₂ := (congrArg Sigma.fst he1').trans (congrArg Sigma.fst he2').symm
    exact hneq (he1'.symm.trans (by subst hl_eq; exact he2'))
  · intro hnocliq
    have hproj_inj : Set.InjOn (fun u : Lex (QsatVert I) ↦ (ofLex u).1) (T.val : Set _) := by
      intro u hu v hv heq
      rcases hou : ofLex u with ⟨l₁, i₁⟩
      rcases hov : ofLex v with ⟨l₂, i₂⟩
      have hl : l₁ = l₂ := by simpa [hou, hov] using heq
      subst hl
      have hu' : toLex (⟨l₁, i₁⟩ : QsatVert I) ∈ T.val := by
        have := congrArg toLex hou; rw [toLex_ofLex] at this; exact this ▸ hu
      have hv' : toLex (⟨l₁, i₂⟩ : QsatVert I) ∈ T.val := by
        have := congrArg toLex hov; rw [toLex_ofLex] at this; exact this ▸ hv
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact (hnocliq ⟨l₁, ⟨(i₁, i₂), hlt⟩⟩ ⟨hu', hv'⟩).elim
      · exact (toLex_ofLex u).symm.trans
          ((congrArg toLex (hou.trans hov.symm)).trans (toLex_ofLex v))
      · exact (hnocliq ⟨l₁, ⟨(i₂, i₁), hgt⟩⟩ ⟨hv', hu'⟩).elim
    have hsurj : (T.val.image fun u ↦ (ofLex u).1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn hproj_inj, T.property, Fintype.card_fin])
    have hex : ∀ l : Fin I.n, ∃ i : Fin (I.d l), toLex (⟨l, i⟩ : QsatVert I) ∈ T.val := fun l ↦ by
      have hm : l ∈ T.val.image (fun u ↦ (ofLex u).1) := hsurj ▸ Finset.mem_univ l
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨(ofLex u).2, by simpa using hu⟩
    choose s hs using hex
    have hcard_eq : (stateToIdx I s).val.card = T.val.card := by
      rw [T.property, (stateToIdx I s).property]
    refine ⟨s, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ hcard_eq.ge)⟩
    intro u hu
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
    exact hs l

/-- Sign factor `(-1)^{|{x ∈ T | x < a}|}` used in exterior algebra multiplication. -/
private def qsatLtCount (T : Finset (Lex (QsatVert I))) (a : Lex (QsatVert I)) : ℕ :=
  (T.filter (· < a)).card

/-- The coboundary image inside `QsatVertIdx I → k` generated by clique edges and 2-local
constraints (the image of `d : Z* ⊗ Λ^{n-2} V* → Λ^n V*`). -/
def qsatBasicCoboundaries (I : TwoLocalQSAT k) : Submodule k (QsatVertIdx I → k) :=
  Submodule.span k
    ({ f | ∃ e : QsatCliqueEdge I, ∃ T : QsatVertIdx I,
        toLex ⟨e.1, e.2.val.1⟩ ∈ T.val ∧ toLex ⟨e.1, e.2.val.2⟩ ∈ T.val ∧
        f = Pi.single T (1 : k) } ∪
     { f | ∃ (c : Fin I.numClauses) (s : ∀ l : Fin I.n, Fin (I.d l)),
        f = fun T ↦
          ∑ i : Fin (I.d (I.p₁ c)), ∑ j : Fin (I.d (I.p₂ c)),
            if stateToIdx I (Function.update (Function.update s (I.p₁ c) i) (I.p₂ c) j) = T then
              I.amp c i j
            else 0 })

/-- The degree-`n` basic cohomology space `H_B^n(g_I) = Λ^n V* / im(d|_{Z* ∧ Λ^{n-2} V*})`. -/
abbrev qsatBasicCohom (I : TwoLocalQSAT k) : Type u :=
  (QsatVertIdx I → k) ⧸ qsatBasicCoboundaries I

/-- **Dictionary Theorem (Aldi–Gharibian–Rudolph `2612.20269v1`, Theorem 11)**:
The dual of the degree-`n` basic cohomology of `g_I` is canonically linearly isomorphic to the
space of satisfying states of the 2-local QSAT instance `I`. -/
def qsatBasicCohomDualEquivSatisfying (I : TwoLocalQSAT k) :
    Module.Dual k (qsatBasicCohom I) ≃ₗ[k] satisfyingSubspace I where
  toFun φ :=
    ⟨fun s ↦ φ (Submodule.Quotient.mk (Pi.single (stateToIdx I s) (1 : k))),
     fun c s ↦ by
      let g : QsatVertIdx I → k := fun T ↦
        ∑ i : Fin (I.d (I.p₁ c)), ∑ j : Fin (I.d (I.p₂ c)),
          if stateToIdx I (Function.update (Function.update s (I.p₁ c) i) (I.p₂ c) j) = T then
            I.amp c i j
          else 0
      have hg_mem : g ∈ qsatBasicCoboundaries I :=
        Submodule.subset_span (Or.inr ⟨c, s, rfl⟩)
      have hφ0 : φ (Submodule.Quotient.mk g) = 0 := by
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hg_mem, map_zero]
      have hg_eq : g = ∑ i : Fin (I.d (I.p₁ c)), ∑ j : Fin (I.d (I.p₂ c)),
          I.amp c i j • Pi.single
            (stateToIdx I (Function.update (Function.update s (I.p₁ c) i) (I.p₂ c) j)) (1 : k) := by
        funext T
        simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero, eq_comm]
      rw [hg_eq, show Submodule.Quotient.mk (p := qsatBasicCoboundaries I) _ =
          (qsatBasicCoboundaries I).mkQ _ from rfl, map_sum, map_sum] at hφ0
      simp_rw [map_sum, map_smul, smul_eq_mul] at hφ0
      exact hφ0⟩
  invFun Ψ :=
    (qsatBasicCoboundaries I).liftQ
      { toFun := fun f ↦ ∑ s : (∀ l : Fin I.n, Fin (I.d l)), f (stateToIdx I s) * Ψ.val s
        map_add' := fun f g ↦ by
          simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r f ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      (Submodule.span_le.mpr fun f hf ↦ by
          change ∑ s, f (stateToIdx I s) * Ψ.val s = 0
          rcases hf with ⟨e, T, h1, h2, rfl⟩ | ⟨c, s, rfl⟩
          · refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hne : stateToIdx I s ≠ T := fun hEq ↦
              (mem_range_stateToIdx_iff I T).mp ⟨s, hEq⟩ e ⟨h1, h2⟩
            simp [hne.symm]
          · have hrew : ∑ t : (∀ l : Fin I.n, Fin (I.d l)),
                (∑ i, ∑ j,
                  if stateToIdx I (Function.update (Function.update s (I.p₁ c) i) (I.p₂ c) j) =
                      stateToIdx I t
                  then I.amp c i j else 0) * Ψ.val t =
                ∑ i, ∑ j, I.amp c i j *
                  Ψ.val (Function.update (Function.update s (I.p₁ c) i) (I.p₂ c) j) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              let target := Function.update (Function.update s (I.p₁ c) i) (I.p₂ c) j
              rw [Finset.sum_eq_single target]
              · simp [target]
              · intro t _ hne
                have hne' : stateToIdx I target ≠ stateToIdx I t :=
                  (stateToIdx_injective I).ne hne.symm
                simp [target, hne']
              · intro h; exact absurd (Finset.mem_univ target) h
            rw [hrew]; exact Ψ.property c s)
  left_inv φ := by
    apply LinearMap.ext; intro q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hf : f = ∑ T : QsatVertIdx I, f T • Pi.single T (1 : k) := by
      funext T'; simp [Finset.sum_apply, Pi.single_apply]
    change ∑ s : (∀ l : Fin I.n, Fin (I.d l)),
        f (stateToIdx I s) * φ (Submodule.Quotient.mk (Pi.single (stateToIdx I s) (1 : k))) =
      φ (Submodule.Quotient.mk f)
    conv_rhs => rw [hf]
    change _ = φ ((qsatBasicCoboundaries I).mkQ (∑ T : QsatVertIdx I, f T • Pi.single T (1 : k)))
    rw [map_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    symm
    have hfilt : ∑ T : QsatVertIdx I, f T * φ (Submodule.Quotient.mk (Pi.single T (1 : k))) =
        ∑ T ∈ Finset.univ.filter (fun T : QsatVertIdx I ↦ ∃ s, stateToIdx I s = T),
          f T * φ (Submodule.Quotient.mk (Pi.single T (1 : k))) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
      have hnot : ¬∃ s, stateToIdx I s = T := by simpa [Finset.mem_filter] using hT
      have hcliq : ∃ e : QsatCliqueEdge I,
          toLex ⟨e.1, e.2.val.1⟩ ∈ T.val ∧ toLex ⟨e.1, e.2.val.2⟩ ∈ T.val := by
        by_contra hc
        exact hnot ((mem_range_stateToIdx_iff I T).mpr fun e he ↦ hc ⟨e, he⟩)
      obtain ⟨e, h1, h2⟩ := hcliq
      have hmem : Pi.single T (1 : k) ∈ qsatBasicCoboundaries I :=
        Submodule.subset_span (Or.inl ⟨e, T, h1, h2, rfl⟩)
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun T _ ↦ rfl).trans (hfilt.trans ?_)
    refine Finset.sum_bij
      (fun (T : QsatVertIdx I) hT ↦ (Finset.mem_filter.mp hT).2.choose)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun T₁ h₁ T₂ h₂ hEq ↦ by
        rw [← (Finset.mem_filter.mp h₁).2.choose_spec,
            ← (Finset.mem_filter.mp h₂).2.choose_spec, hEq])
      (fun s _ ↦ by
        have hmem : stateToIdx I s ∈
            Finset.univ.filter (fun T : QsatVertIdx I ↦ ∃ t, stateToIdx I t = T) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, rfl⟩
        exact ⟨stateToIdx I s, hmem,
          stateToIdx_injective I (Finset.mem_filter.mp hmem).2.choose_spec⟩)
      (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2.choose_spec])
  right_inv Ψ := Subtype.ext (funext fun s ↦ by
    change ∑ t : (∀ l : Fin I.n, Fin (I.d l)),
        (Pi.single (stateToIdx I s) (1 : k) : QsatVertIdx I → k) (stateToIdx I t) * Ψ.val t =
      Ψ.val s
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hne
      simp [(stateToIdx_injective I).ne hne]
    · intro h; exact absurd (Finset.mem_univ s) h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension equality of the Dictionary Theorem: `dim_k H_B^n(g_I) = dim_k ker(H_I)`. -/
theorem finrank_qsatBasicCohom_eq_finrank_satisfying (I : TwoLocalQSAT k) :
    Module.finrank k (qsatBasicCohom I) = Module.finrank k (satisfyingSubspace I) := by
  have _ : Module.Finite k (qsatBasicCohom I) := inferInstance
  rw [← (qsatBasicCohomDualEquivSatisfying I).finrank_eq, Subspace.dual_finrank_eq]

/-- A strictly 2-local QSAT instance `I` is satisfiable (has a nonzero satisfying state) if and
only if the degree-`n` basic cohomology of `g_I` is nontrivial. -/
theorem qsatBasicCohom_nontrivial_iff_satisfiable (I : TwoLocalQSAT k) :
    Nontrivial (qsatBasicCohom I) ↔ ∃ Ψ : satisfyingSubspace I, Ψ ≠ 0 := by
  have _ : Module.Finite k (qsatBasicCohom I) := inferInstance
  have hdim := finrank_qsatBasicCohom_eq_finrank_satisfying I
  constructor
  · intro h
    have hpos : 0 < Module.finrank k (satisfyingSubspace I) := hdim ▸ Module.finrank_pos
    have _ : Nontrivial (satisfyingSubspace I) := Module.nontrivial_of_finrank_pos hpos
    exact exists_ne 0
  · rintro ⟨Ψ, hΨ⟩
    have _ : Nontrivial (satisfyingSubspace I) := ⟨⟨Ψ, 0, hΨ⟩⟩
    exact Module.nontrivial_of_finrank_pos (hdim.symm ▸ Module.finrank_pos)

end Dictionary

end DaniMainkar
