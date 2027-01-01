/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorBase.RootSystem.FormB

@[expose] public section

/-!
# The first two levels of the almost positive roots

HAND PROOF. By the definition of the levels, the level `0` has the negative simple roots `-α_j` with
`j` white, and the level `1` has the simple roots `α_j` with `j` black. The factor of a root `a` at
the level `n` is the reflection of `a` if `a` is in this level, and `1` if not. All four statements
unfold these definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F16

namespace RkVertex

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Level 0 is `-Π_w` (D5 at `i = 0`). -/
theorem mem_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 0 ↔ ∃ j, χ.colour j = false ∧ a = -simpleRoot j := by
  simp [lev]

/-- Level 1 is `Π_b` (D5 at `i = 1`). -/
theorem mem_lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 1 ↔ ∃ j, χ.colour j = true ∧ a = simpleRoot j := by
  simp [lev]

/-- `f_(n)` of the singleton face `{a}` when `a` lies in level `n`. -/
theorem lvlFactor_of_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) (n : ℕ)
    (h : a ∈ lev χ n) : lvlFactor χ a n = rootRefl cs a := by
  unfold lvlFactor
  rw [ite_eq_left h]

/-- `f_(n)` of the singleton face `{a}` when `a` is not in level `n`. -/
theorem lvlFactor_of_not_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ)
    (n : ℕ) (h : a ∉ lev χ n) : lvlFactor χ a n = 1 := by
  unfold lvlFactor
  rw [ite_eq_right h]

variable [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}

end Internal

end RkVertex

end F16
