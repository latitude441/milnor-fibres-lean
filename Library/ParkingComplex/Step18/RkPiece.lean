/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.RkModel
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorBase.RootSystem.FormB

@[expose] public section

/-!
# The trivial diagram map

HAND PROOF. The diagram map `δ = 1` acts as the identity on the vertices. So the map `F ∘ u ∘ δ`
with `δ = 1` is the map `F ∘ u`, and the complex of its invariant faces is `K(F, u)`. The proofs
unfold the definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F18

namespace RkPiece

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- The diagram action of `δ = 1` is the identity (`Finsupp.mapDomain_id`). -/
theorem dact_one {B : Type} : dact (1 : Equiv.Perm B) = id := by
  funext v
  simp only [dact, Equiv.Perm.coe_one, Finsupp.mapDomain_id, id]

/-- `T = F ∘ u ∘ 1 = Tmap χ F u` for `F = some _`. -/
theorem pieceT_some_one (Q : CoxFactor) (F : F16.Refl) (u : Q.G) :
    pieceT Q (some F) u 1 = Tmap Q.chi F u := by
  funext v
  simp only [pieceT, FxO, dact_one, Function.comp_apply, id, Tmap]

/-- `piece Q (some F) u 1 = K(F, u)` of the factor's own system. -/
theorem piece_some_one (Q : CoxFactor) (F : F16.Refl) (u : Q.G) :
    piece Q (some F) u 1 = Kfw Q.cs Q.chi F u := by
  simp only [piece, Kfw, pieceT_some_one]

end RkPiece

end F18
