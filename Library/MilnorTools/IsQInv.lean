/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ValZeroInv

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- the inclusion of `D` into the homotopy category -/
noncomputable abbrev inD : DQ Q ⥤ Ho (gam Q) := (FinCoh (gam Q) ⊓ KProj (gam Q)).ι

/-- step 1: `G` commutes with the shifts and is triangulated -/
def TRI (i : Q) : Prop := ∃ _ : (GI i).CommShift ℤ, (GI i).IsTriangulated

/-- step 7 for `P_i`: `G` is bijective on the maps `P_i → F[n]`, for each `F` in `D` -/
def FFPD (i : Q) : Prop := ∀ F : DQ Q, FFP i i F.obj

/-- `Φ` is a triangulated and linear quasi-inverse of `G` on `D` -/
def IsQInv (i : Q) (Φ : DQ Q ⥤ DQ Q) : Prop :=
  Φ.IsEquivalence ∧ (∃ _ : Φ.Additive, Φ.Linear ℂ) ∧ (∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated) ∧ Nonempty (Φ ⋙ inD Q ⋙ GI i ≅ inD Q)

variable (Q) in
/-- what the other parts give for a quiver without oriented circle -/
def INPUT : Prop := (∀ i : Q, IsEmpty (i ⟶ i) → TRI i) ∧ BASIS Q ∧ KEYS Q ∧ GENS Q ∧ STAB Q ∧ ESS Q ∧ ∀ i : Q, IsEmpty (i ⟶ i) → FFD i

end Quiver

end TWIST

end
