/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.ParkingComplex.Step30.Basic
import Library.ParkingComplex.Step20.Main
import Library.ParkingComplex.Step20.Basic
import Library.ParkingComplex.Step20.Glue
import Library.ParkingComplex.Step20.TauApi
import Library.ParkingComplex.Step20.L0Api
import Library.ParkingComplex.Step20.PathApi
import Library.ParkingComplex.Step20.OrbApi
import Library.ParkingComplex.Step20.VecApi
import Library.ParkingComplex.Step16.MainOpt
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step19.Main
import Library.ParkingComplex.Step22.Basic
import Library.ParkingComplex.Step13.Main
import Library.ParkingComplex.Step16.CpfApi
import Library.ParkingComplex.Step16.OrbitApi
import Library.ParkingComplex.Step1.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
import Library.MilnorBase.RootSystem.Main
import Library.ParkingComplex.Step19.Glue
import Library.ParkingComplex.Step19.TProd
import Library.ParkingComplex.Step26.Main
import Library.ParkingComplex.Step9.Main

/-!
# Class products and `x_a`: the statements that this folder uses

HAND PROOF. The file repeats, for the definitions of this folder: `x_(c_b v) = -c_w x_v`, `x_(c_w v)
= -c⁻¹ c_w x_v`, and `c_e` is an involution. The proof identifies the copies of the definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F30

namespace Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

end Bridges

section Layers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) :=
  F20.VecApi.xv_cb cs (toF20 χ) v

theorem xv_cw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹ * χ.prod false) (xv χ v) :=
  F20.VecApi.xv_cw cs (toF20 χ) v

end Layers

section GlueFacts

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A class product is an involution: `c_b c_b = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F20.Glue.prod_mul_self cs (toF20 χ) b

end GlueFacts

end Glue

end F30
