/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step59.BaseApi
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step44.Orth
public import Library.ParkingComplex.Step41.Main

@[expose] public section

/-!
# The Coxeter element is not the identity

HAND PROOF. The only statement, `order_ge_two`, says that the order `h` of the bipartite Coxeter element `c` of an irreducible factor is at least `2`.
The factor has a node `u`, and `x - c x = α_u` for `x = x_(α_u)`. If `c = 1`, the left side is `0`, but `α_u ≠ 0`. So `c ≠ 1`, and the order is not
`1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F59.Orb

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Helper: `h ≥ 2` (`c ≠ 1`: otherwise `x - c x = a` forces `a = 0`). -/
theorem order_ge_two (Q : CoxFactor) : 2 ≤ Q.chi.order := by
  have hne : Q.chi.prod true * Q.chi.prod false ≠ 1 := by
    intro h1
    obtain ⟨u⟩ := Q.irr.1
    have h2 := F44.Bridge.xv_sub Q.cs Q.chi (F16.simpleRoot u)
    rw [h1, F16.Glue.geometricRepresentation_one_apply, sub_self] at h2
    exact F16.Glue.simpleRoot_ne_zero u h2.symm
  have hpos : 0 < orderOf (Q.chi.prod true * Q.chi.prod false) := orderOf_pos _
  have hne1 : orderOf (Q.chi.prod true * Q.chi.prod false) ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
  show 2 ≤ orderOf (Q.chi.prod true * Q.chi.prod false)
  omega

end Exports

end F59.Orb
