/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step41.Bridge
public import Library.ParkingComplex.Step41.WsApi
public import Library.ParkingComplex.Step41.W2Api

@[expose] public section

/-!
# How `S` acts on the vectors `x_a`

HAND PROOF. `xv_Sphi`: if `S a = c_b a`, then `x_(S a) = -c_w x_a`; this includes `a = ±α_i` for `i`
black. `xv_simpleRoot`: for `i` black `x_(α_i) = (1/2) ω_i` and `x_(-α_i) = -(1/2) ω_i`; for `i`
white `x_(c_b α_i) = (1/2) ω_i`, `x_(α_i) = -(1/2) c_w ω_i` and `x_(-α_i) = (1/2) c_w ω_i`. Here
`ω_i` are the fundamental weights. The proofs are in the files `WsApi` and `W2Api` of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F41

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section KitVec

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_Sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) ∧
      ∀ i, χ.colour i = true → ∀ a, (a = simpleRoot i ∨ a = -simpleRoot i) →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) := by
  exact WsApi.xv_Sphi cs χ

theorem xv_simpleRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = true →
      xv χ (simpleRoot i) = (1 / 2 : ℝ) • ω i ∧ xv χ (-simpleRoot i) = -((1 / 2 : ℝ) • ω i)) ∧
      ∀ i, χ.colour i = false →
        xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) = (1 / 2 : ℝ) • ω i ∧
          xv χ (simpleRoot i) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) ∧
          xv χ (-simpleRoot i) = CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) := by
  exact W2Api.xv_simpleRoot cs χ ω hω

end KitVec

end F41
