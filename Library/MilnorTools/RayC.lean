/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PeriodOdd
public import Library.MilnorTools.CopiesBridge
public import Library.MilnorTools.AtOfLnk
public import Library.MilnorTools.RegOff
public import Library.MilnorTools.FixEven
public import Library.MilnorTools.FlipBEx
public import Library.MilnorTools.StcEq
public import Library.MilnorTools.FixIff
public import Library.MilnorTools.OffInt
public import Library.MilnorTools.FctS
public import Library.MilnorTools.LiftMem
public import Library.MilnorTools.LamZero
public import Library.MilnorTools.StarPos
public import Library.MilnorTools.CjRegComm
public import Library.MilnorTools.RegIff
public import Library.MilnorTools.FlatOfCoord
public import Library.MilnorTools.CritChain
public import Library.MilnorTools.JointCard
public import Library.MilnorTools.OverUniq
public import Library.MilnorTools.PlanOddOfOne
public import Library.MilnorTools.KSConvex
public import Library.MilnorTools.PerOfHol
public import Library.MilnorTools.ShWinInj
public import Library.MilnorTools.SinSmall
public import Library.MilnorTools.GermOfGood
public import Library.MilnorTools.PsiW
public import Library.MilnorTools.GoalOddPair
public import Library.MilnorTools.PlanOddRest
public import Library.MilnorTools.SectionEEx
public import Library.MilnorTools.WallNear
public import Library.MilnorTools.SeedAt
public import Library.MilnorTools.ChainPart
public import Library.MilnorTools.ShDnM
public import Library.MilnorTools.SmulSimple
public import Library.MilnorTools.GoalOddOfVertexP
public import Library.MilnorTools.LeOfExt
public import Library.MilnorTools.PlaceVa
public import Library.MilnorTools.InAApply
public import Library.MilnorTools.RegkOf
public import Library.MilnorTools.TwoOfCos
public import Library.MilnorTools.QfFlip
public import Library.MilnorTools.PcMClosed
public import Library.MilnorTools.GoalGeTwo
public import Library.MilnorTools.VrayVa
public import Library.MilnorTools.GoalGeTwoStart
public import Library.MilnorTools.RegBall
public import Library.MilnorTools.LabelValues
public import Library.MilnorTools.NearInv
public import Library.MilnorTools.RegOfTube
public import Library.MilnorTools.WallTrack
public import Library.MilnorTools.ExitPart
public import Library.MilnorTools.StarsCover

@[expose] public section

/-!
# The period map is homogeneous for the positive reals

HAND PROOF of `ray`: `Φ'(t e) = t^κ Φ'(e)` for `t > 0`, with `κ = (mh + 2)/2`.
1. Let `t = exp s`. On the regular points `Φ'` is a flat map, and the dilation law for flat maps (`EXTENDM.dil`) gives `Φ'(exp(s) e) = exp(κ s) Φ'(e)`.
2. Both sides are continuous in `e`, and the regular points are dense. So the equation holds for all `e`.
3. `exp(κ log t) = t^κ`.
`ray_c` is the same statement in the complex coordinates `z_b = x_b + i y_b`, by the linearity of the change of the coordinates over the real numbers.

FIDELITY. This is a support file. It states no printed result. `Φ'` is each map with the clauses `IsHolForm`, not one chosen map.
-/

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

section

open Topology Filter

namespace KEYEXT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

/-- the homeomorphism of `V_ℂ = ℂ^B` (coordinates of the simple roots) of a homeomorphism of `VC cs` -/
noncomputable def PsC {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (Φ' : VC cs ≃ₜ VC cs) : (B → ℂ) ≃ₜ (B → ℂ) := (vcH cs).symm.trans (Φ'.trans (vcH cs))

section Ray

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs}

include hM hm hst in
/-- each map with the clauses of the period theorem is homogeneous of the degree `(mh+2)/2` for the positive reals -/
theorem ray (hH : IsHolForm cs χ st m Φ') {t : ℝ} (ht : 0 < t) (e : VC cs) : Φ' (t • e) = t ^ (((m : ℝ) * χ.order + 2) / 2) • Φ' e := by
  have := vc_t2 (cs := cs)
  obtain ⟨Φ, h1, hP, -, -⟩ := restr hH
  have smv : ∀ (s : ℝ) (e : VC cs), Real.exp s • e = mv cs (s : ℂ) e := fun s e => vc_inj cs (by
    rw [vc_mv]
    funext i
    show ((Real.exp s * e.1 i : ℝ) : ℂ) + ((Real.exp s * e.2 i : ℝ) : ℂ) * Complex.I = Complex.exp (s : ℂ) * ((e.1 i : ℂ) + (e.2 i : ℂ) * Complex.I)
    push_cast; ring)
  have cs1 : ∀ s : ℝ, Continuous fun e : VC cs => Real.exp s • e := fun s => by
    have : (fun e : VC cs => Real.exp s • e) = mvH cs (s : ℂ) := funext fun e => smv s e
    rw [this]; exact Homeomorph.continuous _
  have key : ∀ s : ℝ, ∀ e : VC cs, Φ' (Real.exp s • e) = Real.exp (ka χ m * s) • Φ' e := fun s => by
    refine congrFun (Continuous.ext_on (reg_dense (cs := cs) hM χ) (Φ'.continuous.comp (cs1 s)) ((cs1 _).comp Φ'.continuous) fun e he => ?_)
    show Φ' (Real.exp s • e) = Real.exp (ka χ m * s) • Φ' e
    have h2 := K1.EXTENDM.dil χ hM hm hst hP ⟨e, he⟩ s
    have h3 : Φ' e = (Φ ⟨e, he⟩).1 := h1 ⟨e, he⟩
    have h4 : Φ' (Real.exp s • e) = (Φ (ex (s : ℂ) ⟨e, he⟩)).1 := by rw [smv]; exact h1 (ex (s : ℂ) ⟨e, he⟩)
    have h5 : ∀ e : Reg cs, toVC cs (TT Φ 1 e) = (Φ e).1 := fun e => vc_inj cs (by rw [← mc_apply, mc_TT])
    rw [h3, h4, ← h5, ← h5, h2, map_smul]
  have h2 := key (Real.log t) e
  rw [Real.exp_log ht] at h2
  rw [h2, Real.rpow_def_of_pos ht, mul_comm (Real.log t)]; rfl

include hM hm hst in
/-- the same in the complex coordinates -/
theorem ray_c (hH : IsHolForm cs χ st m Φ') {t : ℝ} (ht : 0 < t) (z : B → ℂ) : PsC Φ' (t • z) = t ^ (((m : ℝ) * χ.order + 2) / 2) • PsC Φ' z := by
  have lin : ∀ (r : ℝ) (e : VC cs), vcH cs (r • e) = r • vcH cs e := fun r e => by
    funext i
    show ((r * e.1 i : ℝ) : ℂ) + ((r * e.2 i : ℝ) : ℂ) * Complex.I = r • ((e.1 i : ℂ) + (e.2 i : ℂ) * Complex.I)
    rw [Complex.real_smul]; push_cast; ring
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  show vcH cs (Φ' ((vcH cs).symm (t • vcH cs e))) = _ • vcH cs (Φ' ((vcH cs).symm (vcH cs e)))
  rw [← lin, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, ray hM χ hm hst hH ht, lin]

end Ray

end KEYEXT

end
