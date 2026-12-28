/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.ForkAltProdZero
import Library.ParkingComplex.Step74.Main
import Library.ParkingComplex.Step74.Act
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step1.Glue
import Library.ParkingComplex.Step10.Stellar
import Library.ParkingComplex.Step11.Main
import Library.ParkingComplex.Step11.Iso
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step44.OptApi
import Library.ParkingComplex.Step78.Main
import Library.ParkingComplex.Step1.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Card
import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Sum.Order
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Library.ParkingComplex.Step2.Basic
import Library.ParkingComplex.Step6.Basic
import Library.ParkingComplex.Step10.Basic
import Library.ParkingComplex.Step11.Basic
import Library.ParkingComplex.Step1.Sphere
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step5.CC
import Library.ParkingComplex.Step10.PureConn
import Library.ParkingComplex.Step10.Main
import Library.MilnorBase.RootSystem.FormABridge
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.PureMinusOne
import Library.MilnorTools.ConnectedGraph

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
