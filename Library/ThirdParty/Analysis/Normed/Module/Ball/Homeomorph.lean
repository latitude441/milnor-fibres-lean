/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.UnitInterval

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Analysis/Normed/Module/Ball/Homeomorph.lean). -/

public section

noncomputable section

open Metric Set Topology

variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

variable {P : Type*} [PseudoMetricSpace P] [NormedAddTorsor W P]

namespace ContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E ≃L[ℝ] F)

/-- The homeomorphism `E ≃ₜ F` obtained from a continuous linear equivalence `L : E ≃L[ℝ] F` by
rescaling each ray through the origin so that the image `L '' closedBall 0 1` of the closed unit
ball of `E` lands on the closed unit ball of `F` (`gaugeRescaleHomeomorph`). -/
def unitBallHomeomorph : E ≃ₜ F :=
  L.toHomeomorph.trans <| gaugeRescaleHomeomorph (L '' closedBall 0 1) (closedBall 0 1)
    ((convex_closedBall 0 1).linear_image L.toLinearMap)
    (by simpa using
      L.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : E) one_pos))
    ((NormedSpace.isVonNBounded_closedBall ℝ E 1).image L.toContinuousLinearMap)
    (convex_closedBall 0 1) (closedBall_mem_nhds 0 one_pos)
    (NormedSpace.isVonNBounded_closedBall ℝ F 1)

lemma unitBallHomeomorph_apply (x : E) :
    L.unitBallHomeomorph x = gaugeRescale (L '' closedBall 0 1) (closedBall 0 1) (L x) :=
  (rfl)

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` carries the closed unit ball onto the closed unit
ball. -/
@[simp]
theorem image_unitBallHomeomorph_closedBall :
    L.unitBallHomeomorph '' closedBall 0 1 = closedBall 0 1 := by
  have h := image_gaugeRescaleHomeomorph_closure
    (s := L '' closedBall 0 1) (t := closedBall (0 : F) 1)
    ((convex_closedBall 0 1).linear_image L.toLinearMap)
    (by simpa using
      L.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : E) one_pos))
    ((NormedSpace.isVonNBounded_closedBall ℝ E 1).image L.toContinuousLinearMap)
    (convex_closedBall 0 1)
    (closedBall_mem_nhds (0 : F) one_pos) (NormedSpace.isVonNBounded_closedBall ℝ F 1)
  have hcl : IsClosed (L '' closedBall (0 : E) 1) :=
    L.toHomeomorph.isClosedMap _ isClosed_closedBall
  rw [hcl.closure_eq, closure_closedBall] at h
  rw [← h, image_image]
  rfl

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` carries the open unit ball onto the open unit
ball. -/
@[simp]
theorem image_unitBallHomeomorph_ball :
    L.unitBallHomeomorph '' ball 0 1 = ball 0 1 := by
  simpa only [interior_closedBall _ one_ne_zero, image_unitBallHomeomorph_closedBall] using
    L.unitBallHomeomorph.image_interior (closedBall 0 1)

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` carries the unit sphere onto the unit sphere. -/
@[simp]
theorem image_unitBallHomeomorph_sphere :
    L.unitBallHomeomorph '' sphere 0 1 = sphere 0 1 := by
  simpa only [frontier_closedBall _ one_ne_zero, image_unitBallHomeomorph_closedBall] using
    L.unitBallHomeomorph.image_frontier (closedBall 0 1)

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition `‖x‖ ≤ 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_le_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_closedBall (L.unitBallHomeomorph x))).symm

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition `‖x‖ < 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_lt_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ < 1 ↔ ‖x‖ < 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_ball (L.unitBallHomeomorph x))).symm

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition `‖x‖ = 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_eq_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ = 1 ↔ ‖x‖ = 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_sphere (L.unitBallHomeomorph x))).symm

/-- The inverse of `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition
`‖y‖ ≤ 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_symm_le_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  simpa using (L.norm_unitBallHomeomorph_le_one_iff (x := L.unitBallHomeomorph.symm y)).symm

/-- The inverse of `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition
`‖y‖ < 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_symm_lt_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ < 1 ↔ ‖y‖ < 1 := by
  simpa using (L.norm_unitBallHomeomorph_lt_one_iff (x := L.unitBallHomeomorph.symm y)).symm

/-- The inverse of `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition
`‖y‖ = 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_symm_eq_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ = 1 ↔ ‖y‖ = 1 := by
  simpa using (L.norm_unitBallHomeomorph_eq_one_iff (x := L.unitBallHomeomorph.symm y)).symm

end ContinuousLinearEquiv

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

section Cube

open unitInterval

variable (N : Type*) [Fintype N]

/-- The cube `I^N` is the closed unit ball of the sup norm on `N → ℝ`, through the affine
homeomorphism `t ↦ 2 * t - 1` of `I` onto `[-1, 1]` in every coordinate
(`TauCeti.coe_cubeHomeomorphClosedBall_apply`). -/
def cubeHomeomorphClosedBall : (N → I) ≃ₜ closedBall (0 : N → ℝ) 1 :=
  let a : (N → I) ≃ₜ (N → Icc (-1 : ℝ) 1) :=
    Homeomorph.piCongrRight fun _ ↦ (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm
  let b : (N → Icc (-1 : ℝ) 1) ≃ₜ univ.pi (fun _ : N ↦ Icc (-1 : ℝ) 1) :=
    { toEquiv := (Equiv.Set.univPi _).symm
      continuous_toFun := (continuous_pi fun i ↦
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
      continuous_invFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }
  have h : univ.pi (fun _ : N ↦ Icc (-1 : ℝ) 1) = closedBall (0 : N → ℝ) 1 := by
    simp [closedBall_pi _ zero_le_one, Real.closedBall_eq_Icc]
  a.trans <| b.trans <| Homeomorph.setCongr h

variable {N}

@[simp]
theorem coe_cubeHomeomorphClosedBall_apply (y : N → I) (i : N) :
    (cubeHomeomorphClosedBall N y : N → ℝ) i = 2 * (y i : ℝ) - 1 := by
  have h : (cubeHomeomorphClosedBall N y : N → ℝ) i =
      ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm (y i) : ℝ) :=
    rfl
  rw [h, iccHomeoI_symm_apply_coe]
  ring

@[simp]
theorem coe_cubeHomeomorphClosedBall_symm_apply (z : closedBall (0 : N → ℝ) 1) (i : N) :
    (((cubeHomeomorphClosedBall N).symm z i : I) : ℝ) = ((z : N → ℝ) i + 1) / 2 := by
  have h := coe_cubeHomeomorphClosedBall_apply ((cubeHomeomorphClosedBall N).symm z) i
  rw [Homeomorph.apply_symm_apply] at h
  linarith

end Cube

section FinrankEq

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The unit spheres of two finite-dimensional real normed spaces of the same dimension are
homeomorphic, through `ContinuousLinearEquiv.unitBallHomeomorph` applied to
`ContinuousLinearEquiv.ofFinrankEq`. -/
def sphereHomeomorphOfFinrankEq (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hEF
  (L.unitBallHomeomorph.image _).trans (Homeomorph.setCongr L.image_unitBallHomeomorph_sphere)

/-- `TauCeti.sphereHomeomorphOfFinrankEq` is the restriction of
`ContinuousLinearEquiv.unitBallHomeomorph` to the unit sphere. -/
@[simp]
theorem coe_sphereHomeomorphOfFinrankEq_apply (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    (x : sphere (0 : E) 1) :
    (sphereHomeomorphOfFinrankEq hEF x : F) =
      (ContinuousLinearEquiv.ofFinrankEq hEF).unitBallHomeomorph x :=
  (rfl)

/-- The closed unit balls of two finite-dimensional real normed spaces of the same dimension are
homeomorphic, through `ContinuousLinearEquiv.unitBallHomeomorph` applied to
`ContinuousLinearEquiv.ofFinrankEq`. -/
def closedBallHomeomorphOfFinrankEq (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1 :=
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hEF
  (L.unitBallHomeomorph.image _).trans (Homeomorph.setCongr L.image_unitBallHomeomorph_closedBall)

/-- `TauCeti.closedBallHomeomorphOfFinrankEq` is the restriction of
`ContinuousLinearEquiv.unitBallHomeomorph` to the closed unit ball. -/
@[simp]
theorem coe_closedBallHomeomorphOfFinrankEq_apply
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) (x : closedBall (0 : E) 1) :
    (closedBallHomeomorphOfFinrankEq hEF x : F) =
      (ContinuousLinearEquiv.ofFinrankEq hEF).unitBallHomeomorph x :=
  (rfl)

end FinrankEq

end TauCeti
