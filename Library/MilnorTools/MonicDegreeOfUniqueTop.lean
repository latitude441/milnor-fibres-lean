/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts
public import Library.MilnorTools.PCEqInterHOfIsComp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The characteristic polynomial of a flat

HAND PROOF. For a flat `X` of the reflection arrangement, `chiPoly` is the polynomial `∑ μ(X, Y) t^(dim Y)`, where the sum is over the flats `Y ⊆ X`. There are finitely many flats, so the set of the `Y` is finite and the sum is an ordinary finite sum. `chiPoly_eval`: evaluation is a ring homomorphism, so the value at an
integer `t` is the integer `∑ μ(X, Y) t^(dim Y)`, term by term.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P2PF

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- `χ(X, t) = ∑_{Y ⊆ X} μ(X, Y) t^(dim Y)` as a polynomial in `t` with complex coefficients (the sum over the flats `Y ⊆ X`);
its value at an integer `t` is `P2T1.chiX cs μ X t`. -/
noncomputable def chiPoly (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (X : Submodule ℝ (B →₀ ℝ)) : Polynomial ℂ :=
  ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y ∧ Y ≤ X),
    Polynomial.C ((μ X Y : ℤ) : ℂ) * Polynomial.X ^ Module.finrank ℝ Y

end Defs

end P2PF

namespace HXP2C2PFAux

open P2PF P2L1F

section Flats

variable {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

private theorem finite_flats_below (X : Space) : {Y | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite :=
  (HXP2L1FAux.finite_flats cs).subset (fun _ h => h.1)

theorem chiPoly_eval (μ : Space → Space → ℤ) (X : Space) (t : ℤ) :
    (chiPoly cs μ X).eval (t : ℂ) = (P2T1.chiX cs μ X t : ℂ) := by
  classical
  let s : Set Space := {Y | P2T1.IsFlat cs Y ∧ Y ≤ X}
  have hs : s.Finite := finite_flats_below cs X
  change (∑ᶠ Y ∈ s, Polynomial.C (μ X Y : ℂ) * Polynomial.X ^ Module.finrank ℝ Y).eval (t : ℂ) =
    ((∑ᶠ Y ∈ s, μ X Y * t ^ Module.finrank ℝ Y : ℤ) : ℂ)
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  simp [Polynomial.eval_finsetSum]

variable [Fintype B]

end Flats

end HXP2C2PFAux
