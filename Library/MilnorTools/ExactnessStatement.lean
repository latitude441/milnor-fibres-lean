/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# A surjection from the dual of a lattice onto the lattice is bijective

HAND PROOF. Let `L` be a free abelian group of finite rank. A basis of `L` gives an isomorphism of the dual of `L` with `L`. So a surjection from the dual onto
`L` gives a surjective endomorphism of a finitely generated module over a noetherian ring, and such a map is injective.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace P6THA

def UNIT_P6THA : Prop :=
  ∀ (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (Φ : Module.Dual ℤ L →ₗ[ℤ] L), Function.Surjective Φ → Function.Bijective Φ

end P6THA

theorem P6THA.unitProof_P6THA : P6THA.UNIT_P6THA := by
  intro L _ _ _ Φ hΦ
  let e : Module.Dual ℤ L ≃ₗ[ℤ] L := (Module.Free.chooseBasis ℤ L).toDualEquiv.symm
  exact OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap Φ e.injective hΦ
