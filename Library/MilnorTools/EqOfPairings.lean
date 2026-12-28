/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.MilnorTools.FacePointsNotOpposite
import Library.MilnorTools.WeightImageEqIffCosetEq
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.LevNegWhite
import Library.ParkingComplex.Step16.Main
import Library.ParkingComplex.Step44.Bridge
import Library.ParkingComplex.Step18.Basic
import Library.ParkingComplex.Step44.MainOpt
import Library.ParkingComplex.Step47.Main
import Library.ParkingComplex.Step47.MainOpt
import Library.ParkingComplex.Step20.Main
import Library.ParkingComplex.Step20.Glue
import Library.ParkingComplex.Step18.Main
import Library.MilnorBase.RootSystem.FormABridge
import Library.MilnorBase.RootSystem.Main
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step18.MainOpt
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step18.OptApi
import Library.ParkingComplex.Step16.Opt
import Library.ParkingComplex.Step1.Sphere
import Library.ParkingComplex.Step50.Faith
import Library.ParkingComplex.Step50.Schur
import Library.ParkingComplex.Step50.LemmaD
import Library.ParkingComplex.Step59.Basic
import Library.ParkingComplex.Step22.Basic
import Library.ParkingComplex.Step13.Main
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step16.MainOpt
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
import Library.ParkingComplex.Step19.Main
import Library.ParkingComplex.Step19.Glue
import Library.ParkingComplex.Step19.TProd
import Library.MilnorTools.MemFix
import Library.ParkingComplex.Step20.VecApi
import Library.ParkingComplex.Step62.Exch
import Library.MilnorTools.TauImageLabels
import Library.MilnorTools.ParSuccNe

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
