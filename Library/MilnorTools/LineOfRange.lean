/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ForkAltProdZero
public import Library.ParkingComplex.Step74.Main
public import Library.ParkingComplex.Step74.Act
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step1.Glue
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step11.Iso
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step78.Main
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.ConnectedGraph

@[expose] public section

namespace DimC

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

open F16 F74 Module

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "β" => CoxeterMatrix.geometricForm

section E7

/-- the Cartan matrix of `E_7` -/
def C7 : Matrix (Fin 7) (Fin 7) ℤ := !![2, 0, -1, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0; 0, -1, -1, 2, -1, 0, 0; 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, -1, 2]

variable {W : Type} [Group W] [Finite W]

end E7

end DimC
