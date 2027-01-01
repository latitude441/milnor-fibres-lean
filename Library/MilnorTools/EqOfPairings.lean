/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.FacePointsNotOpposite
public import Library.MilnorTools.WeightImageEqIffCosetEq
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.LevNegWhite
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step18.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step22.Basic
public import Library.ParkingComplex.Step13.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.TProd
public import Library.MilnorTools.MemFix
public import Library.ParkingComplex.Step20.VecApi
public import Library.ParkingComplex.Step62.Exch
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.ParSuccNe

@[expose] public section

/-!
# The opposition map

HAND PROOF. The opposition map is `opp0 ξ = - w₀ ξ`, with `w₀` the longest element. As `w₀² = 1`, it is an involution (`w0_sq`). `w₀` keeps the invariant form
and is an involution, so `opp0` is self-adjoint for the form (`opp0_form`). `w₀` takes each simple root `α_i` to `-α_(i*)` for a permutation `i ↦ i*` of the
nodes, so `opp0` permutes the simple roots (`opp0_simple`).

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace P5T427

open F16 Classical

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `-w₀ ξ` -/
noncomputable def opp0 (cs : CoxeterSystem M W) (ξ : B →₀ ℝ) : B →₀ ℝ :=
  -CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) ξ

variable [Finite W]

end Defs

end P5T427

namespace HXP5T427Aux

open F16 P5T427 Classical

set_option maxHeartbeats 1000000

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

section Plus

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem w0_sq (x : B →₀ ℝ) : σ (longest cs Set.univ) (σ (longest cs Set.univ) x) = x := by
  have h : longest cs Set.univ * longest cs Set.univ = 1 := F9.Glue.longest_mul_self cs
  rw [← HXRNCVX.act_mul, h, Glue.geometricRepresentation_one_apply]

theorem opp0_form (x y : B →₀ ℝ) : G (opp0 cs x) y = G x (opp0 cs y) := by
  unfold opp0
  rw [map_neg, LinearMap.neg_apply, map_neg]
  congr 1
  rw [← HXRNCVX.isom (cs := cs) (longest cs Set.univ) (σ (longest cs Set.univ) x) y, w0_sq]

theorem opp0_simple (i : B) : opp0 cs (simpleRoot i) = simpleRoot (F16.opp cs Set.univ i) := by
  have h : σ (longest cs Set.univ) (simpleRoot i) = -simpleRoot (F16.opp cs Set.univ i) := F9.longest_simpleRoot cs i
  unfold opp0; rw [h, neg_neg]

end Plus

end HXP5T427Aux
