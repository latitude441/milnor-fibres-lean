/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SphereNotContr
public import Library.MilnorTools.MilnorOrlikCount

@[expose] public section

/-!
# The theorem of Milnor and Orlik on the Milnor number, without a hypothesis

HAND PROOF. The function `grad g` has the components `eval x (pderiv i g)`, so the hypothesis of `MilnorOrlik` is the hypothesis of `MilnorOrlikCount.count`, and `milnorNumber g` is the dimension in that theorem, by definition.

FIDELITY. `milnorOrlik` is the statement `CRGFIB.MilnorOrlik` of `Library/MilnorTools/SphereNotContr.lean` as it stands (Milnor and Orlik 1970, Theorem 1, for the polynomial ring). The statement `CRGFIB.MilnorBouquet` of the same file is proved in `Library/PlaneBouquet/Plane.lean` (`WLevel.milnorBouquet`).
-/

section

namespace CRGFIB

/-- **Milnor-Orlik 1970, Theorem 1**, proved. -/
theorem milnorOrlik : MilnorOrlik := fun _ _ _ _ _ hw hg h0 =>
  MilnorOrlikCount.count hw hg fun x => ⟨fun h => (h0 x).mp (funext h), fun h i => congrFun ((h0 x).mpr h) i⟩

end CRGFIB

end
