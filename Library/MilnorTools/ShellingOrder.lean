/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.CoordZeroOfSplit

@[expose] public section

/-!
# The orbit complexes `K(F, w)` are shellable

HAND PROOF. Let `W` be finite and irreducible with a two-colouring, `F` one of the two maps of the library that are built from the rotation, and `w ∈ W`. The library has a function on the facets of `K(F, w)` that serves as an order (`ORDF.unitProof_ORDF`), and the property of the stars of the faces for this order (`STF.unitProof_STF`, applied to `SHX.cf91`). `SHEND.unitProof_SHEND` says that such an order function
with the star property gives a shelling. So `K(F, w)` is shellable, and a shellable complex is Cohen-Macaulay over `ℤ` (`F16.MainTheorem`). This is `unitProof_SHFIN`. The file has no other argument; the work is in the four theorems that it applies.

FIDELITY. This is a support file. It states no result that is printed in the paper. There is no hypothesis on the type of `W`.
-/

namespace SHFIN

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

def UNIT_SHFIN : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (F : Refl) (w : W), SHL.Shellable (Kfw cs χ F w)) ∧ F16.MainTheorem

end SHFIN

section SHFINproof

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem SHFIN.unitProof_SHFIN : SHFIN.UNIT_SHFIN :=
  SHEND.unitProof_SHEND ORDF.unitProof_ORDF (STF.unitProof_STF SHX.cf91)

end SHFINproof
