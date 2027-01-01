/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step11.Defs
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Iso
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step2.Main

@[expose] public section

/-!
# Simplicial isomorphisms: symmetry, transitivity, homology, Cohen-Macaulay

HAND PROOF. Four consequences of the file on isomorphisms in this folder: a simplicial isomorphism
has an inverse, two of them compose, isomorphic complexes have the same dimension and isomorphic
homology in each degree, and one of them is Cohen-Macaulay exactly when the other is. In each case
the isomorphism is a relabelling of the vertices, and these properties do not depend on the names or
the order of the vertices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F11

open F1

attribute [local instance high] Finset.decidableDforallFinset

section SI

variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]

theorem simpIso_symm (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    SimpIso Y X := by
  exact Iso.siFacts.symm V W X Y h

theorem simpIso_trans (X : Finset (Finset V)) (Y : Finset (Finset W)) (Z : Finset (Finset U))
    (h₁ : SimpIso X Y) (h₂ : SimpIso Y Z) : SimpIso X Z := by
  exact Iso.siFacts.trans V W U X Y Z h₁ h₂

theorem simpIso_homIso (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    HomIso X Y := by
  exact Iso.siFacts.homIso V W X Y h

theorem simpIso_isCM (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    IsCM X ↔ IsCM Y := by
  exact Iso.siFacts.isCM V W X Y h

end SI

end F11
