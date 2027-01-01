/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemStratumCons

@[expose] public section

/-!
# The type of a subspace does not change under the group

HAND PROOF. If `uZ = vX` then `Z = (u⁻¹v)X`, and if `Z = vX` then `uZ = (uv)X`. So `X` and `uZ` are in one orbit if and only if `X` and `Z` are.

FIDELITY. This is a support file; it states no printed result.
-/

namespace HXP2L6BSAux

open P2L1F F16

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)

/-- The orbit of `X` is carried to itself by every `u`. -/
theorem st_tr (X Z : S) (u : W) : P2L2.SameType cs X (HXP2L6AAux.tr cs u Z) ↔ P2L2.SameType cs X Z := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨u⁻¹ * v, ?_⟩
    have h := congrArg (HXP2L6AAux.tr cs u⁻¹) hv
    rw [HXP2L6AAux.tr_inv_tr] at h
    rw [h]
    exact (HXP2L6AAux.tr_mul cs u⁻¹ v X).symm
  · rintro ⟨v, hv⟩
    refine ⟨u * v, ?_⟩
    rw [hv]
    exact (HXP2L6AAux.tr_mul cs u v X).symm

end HXP2L6BSAux
