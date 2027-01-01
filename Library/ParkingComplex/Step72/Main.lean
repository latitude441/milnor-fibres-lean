/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Basic
public import Library.ParkingComplex.Step72.Prim
public import Library.ParkingComplex.Step72.Points
public import Library.ParkingComplex.Step72.Par
public import Library.ParkingComplex.Step72.Rot
public import Library.ParkingComplex.Step72.Wit
public import Library.ParkingComplex.Step72.Time
public import Library.ParkingComplex.Step72.PosFace
public import Library.ParkingComplex.Step72.FullFace

@[expose] public section

/-!
# Points and fixed spaces of faces: collected statements

HAND PROOF. This file collects two results of the files of this folder; each proof is one reference. `point_ids`: for the root `ρ_i = R(-α_i)` the
vector `x_(ρ_i)` has product `1/2` with `α_i` and `0` with the other simple roots, so it is half of a fundamental weight; and `x_(-α_i)` is `-x_(ρ_i)`
for `i` black and `c_w x_(ρ_i)` for `i` white, with `c_w` the product of the white reflections. `full_face_fix`: for a face `f` of the cluster complex
the vectors `x_a`, `a ∈ f`, are linearly independent, and their span is the fixed space of a group element.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72

open F1 F16

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem point_ids [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    Rphi χ (-simpleRoot i) = rhoLev χ i ∧
      (∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (rhoLev χ i)) = if j = i then 1 / 2 else 0) ∧
      xv χ (-simpleRoot i) =
        if χ.colour i = true then -xv χ (rhoLev χ i)
        else F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (rhoLev χ i)) := by
  exact F72.Points.point_ids cs χ i

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem full_face_fix [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) :
    LinearIndependent ℝ (fun a : f => xv χ (a : B →₀ ℝ)) ∧
      ∃ z : W, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs z - 1) =
        Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ))) := by
  exact F72.FullFace.full_face_fix cs hirr χ f hf

end CORE2

end F72
