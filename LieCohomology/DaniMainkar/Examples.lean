/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Example Dani–Mainkar Lie algebras

Convenient aliases for standard graph families (paths, complete graphs, and cycles) and small
concrete examples (`P_3`, `K_3`, `C_4`).
-/

@[expose] public section

universe u

namespace DaniMainkar

/-- The Dani–Mainkar Lie algebra of the path graph `P_n`. -/
abbrev pathGraphAlg (R : Type u) (n : ℕ) : Type u := DaniMainkar R (SimpleGraph.pathGraph n)

/-- The Dani–Mainkar Lie algebra of the complete graph `K_n` (free 2-step nilpotent on `n`
generators). -/
abbrev completeGraphAlg (R : Type u) (n : ℕ) : Type u :=
  DaniMainkar R (⊤ : SimpleGraph (Fin n))

/-- The Dani–Mainkar Lie algebra of the cycle graph `C_n`. -/
abbrev cycleGraphAlg (R : Type u) (n : ℕ) : Type u := DaniMainkar R (SimpleGraph.cycleGraph n)

/-- The Dani–Mainkar Lie algebra of the path graph `P_3` (dimension `5`). -/
abbrev pathThree (R : Type u) : Type u := pathGraphAlg R 3

/-- The Dani–Mainkar Lie algebra of the complete graph `K_3` (free 2-step nilpotent on `3`
generators, dimension `6`). -/
abbrev completeThree (R : Type u) : Type u := completeGraphAlg R 3

/-- The Dani–Mainkar Lie algebra of the 4-cycle `C_4` (dimension `8`). -/
abbrev cycleFour (R : Type u) : Type u := cycleGraphAlg R 4

end DaniMainkar
