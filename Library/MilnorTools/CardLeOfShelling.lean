/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ShellingOrder
public import Library.ParkingComplex.Step2.Basic

@[expose] public section

namespace REDJ

open F1 F2 SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The vertex map of a join that acts as `T` on the first factor and as `T'` on the second:
`T ⊔ T'` on the lexicographic sum `V ⊕ₗ V'`. -/
def sumMap {V V' : Type*} (T : V → V) (T' : V' → V') : V ⊕ₗ V' → V ⊕ₗ V' :=
  fun z => toLex (Sum.map T T' (ofLex z))

inductive Red : (V : Type) → LinearOrder V → Finset (Finset V) → (V → V) → Prop
  | base (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (F : F16.Refl) (w : W) :
      Red (F16.CPFVtx B) (F16.CPFVtx.linearOrder B) (F16.cpf cs χ) (F16.Tmap χ F w)
  | join (V V' : Type) (o : LinearOrder V) (o' : LinearOrder V') (Y : Finset (Finset V)) (Z : Finset (Finset V'))
      (T : V → V) (T' : V' → V') :
      Red V o Y T → Red V' o' Z T' →
      Red (V ⊕ₗ V') (@Sum.Lex.linearOrder V V' o o') (@join V V' o o' Y Z) (sumMap T T')

end REDJ
