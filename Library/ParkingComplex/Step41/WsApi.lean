/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step41.Bridge

@[expose] public section

/-!
# How `S` acts on the vectors `x_a`: the proof

HAND PROOF. If `S a = c_b a`, then `x_(S a) = x_(c_b a) = -c_w x_a`, by the formula for `x_(c_b v)`.
The map `S` is `c_b` on each root that is not the negative of a white simple root. The roots `±α_i`
with `i` black are not of that form: compare the coordinate `i`. So the formula holds for them.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F41

namespace WsApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_Sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) ∧
      ∀ i, χ.colour i = true → ∀ a, (a = simpleRoot i ∨ a = -simpleRoot i) →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) := by
  refine ⟨fun a _ h => by rw [h, Bridge.xv_cb], ?_⟩
  intro i hi a ha
  have hS : Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
    apply Bridge.Sphi_of_not_negWhite cs χ a
    rintro ⟨j, hj, haj⟩
    rcases ha with rfl | rfl
    · have h1 : (simpleRoot i) i = (-simpleRoot j) i := by rw [haj]
      rw [Bridge.simpleRoot_apply_self] at h1
      by_cases hij : i = j
      · subst hij
        rw [Bridge.neg_simpleRoot_apply_self] at h1
        norm_num at h1
      · rw [Finsupp.neg_apply, Bridge.simpleRoot_apply_of_ne hij] at h1
        norm_num at h1
    · have hij := Bridge.neg_simpleRoot_inj haj
      subst hij
      rw [hi] at hj
      exact absurd hj (by decide)
  rw [hS, Bridge.xv_cb]

end Exports

end WsApi

end F41
