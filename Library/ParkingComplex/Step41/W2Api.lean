/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step41.Bridge

@[expose] public section

/-!
# The vectors `x_a` for the simple roots and their negatives

HAND PROOF. The vector `x_a` is the only solution of `y - c_b c_w y = a`, so it is enough to put the
claimed vector into this equation. The computation uses `c_e ω_i = ω_i - 2 α_i` for `i` of colour
`e` and `c_e ω_i = ω_i` for the other colour. For `i` black, `y = (1/2) ω_i` gives `y - c_b y =
α_i`. For `i` white, `y = (1/2) ω_i` gives `y - c_b(y - α_i) = c_b α_i`, and `y = -(1/2) c_w ω_i`
gives `-(1/2)(ω_i - 2 α_i) + (1/2) ω_i = α_i`. The formulas for `-α_i` are from an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F41

namespace W2Api

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_simpleRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = true →
      xv χ (simpleRoot i) = (1 / 2 : ℝ) • ω i ∧ xv χ (-simpleRoot i) = -((1 / 2 : ℝ) • ω i)) ∧
      ∀ i, χ.colour i = false →
        xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) = (1 / 2 : ℝ) • ω i ∧
          xv χ (simpleRoot i) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) ∧
          xv χ (-simpleRoot i) = CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) := by
  refine ⟨fun i hi => ⟨?_, Bridge.xv_negSimple_black cs χ ω hω i hi⟩, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · have hi' : χ.colour i ≠ false := by rw [hi]; decide
    rw [Bridge.xv_eq_iff]
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul,
      Bridge.prod_omega_other cs χ ω hω i false hi', Bridge.prod_omega_same cs χ ω hω i true hi]
    module
  · have hi' : χ.colour i ≠ true := by rw [hi]; decide
    rw [Bridge.xv_eq_iff]
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul, map_sub,
      Bridge.prod_omega_same cs χ ω hω i false hi, Bridge.prod_omega_other cs χ ω hω i true hi']
    module
  · have hi' : χ.colour i ≠ true := by rw [hi]; decide
    rw [Bridge.xv_eq_iff]
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul, map_sub, map_neg,
      Bridge.prod_omega_same cs χ ω hω i false hi, Bridge.prod_omega_other cs χ ω hω i true hi',
      Bridge.prod_simpleRoot_self cs χ hi]
    module
  · rw [Bridge.xv_negSimple_white cs χ ω hω i hi, map_smul]

end Exports

end W2Api

end F41
