/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.SolEmpty
import Library.MilnorTools.InAApply
import Library.MilnorTools.OmmNonneg
import Library.MilnorTools.BoxCompact

/-!
# Section 3.1: the flat functions in rank one

PRINTED TEXT (Section 3.1): for `n = 1` one has `w = x^m` and `f = x^{m+1}/(m+1)`.

HAND PROOF. For `n = 1` there is one positive root `α`, `⟨α, α⟩ = 1`, and `h = 2`. With the coordinate `x = ⟨α, z⟩` the system `dw = m Σ_u (du/u) ⟨u, w⟩ u` is `dw/dx = m w/x`, and `w = x^m α` solves it for `x ≠ 0`. The function `f = x^{m+1}/(m+1)` has the differential `x^m dx = ⟨w, dx⟩`. As `mh + 2 = 2(m+1)`, it is also `2/(mh+2) ⟨x, w⟩`, the function (3.1) of the flat vector `w`. Each flat function is a multiple of `x^{m+1}` (`PLZ5.sol_one`).

FIDELITY. `B` has one element `l`; the roots have length 1. `IsFlatm cs m w U` is the system (3.1) for vectors, `IsSolm` the one for functions. `m` is any natural number. No cited theorem.

Reader verdicts:
- `rank_one_flat`: SAME, Section 3.1, rank one: w = x^m and f = <x,w>/kappa = x^(m+1)/(m+1), with df = <w,dx>; each solution is locally a multiple of x^(m+1).
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankOneFlat
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open SOLM (IsSolm)
open BOUNDM (Omm IsFlatm)
open LOC6Z (bil)
open CLHREAL (PR mem_PR)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem PR_one [Subsingleton B] (l : B) : PR cs = {(simpleRoot l : B →₀ ℝ)} := by
  have h0 : ∀ b : B →₀ ℝ, b = b l • (simpleRoot l : B →₀ ℝ) := fun b => Finsupp.ext fun i => by
    obtain rfl := Subsingleton.elim i l; simp [simpleRoot]
  have hr : (simpleRoot l : B →₀ ℝ) ∈ roots cs := ⟨1, l, by rw [map_one]; rfl⟩
  ext b
  rw [mem_PR, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := LINEZ.root_one cs h1
    have h4 := LINEZ.root_one cs hr
    rw [h0 b, map_smul, map_smul, LinearMap.smul_apply, h4, smul_eq_mul, smul_eq_mul, mul_one] at h3
    have h5 : 0 ≤ b l := h2 l
    have h6 : b l = 1 := by nlinarith
    rw [h0 b, h6, one_smul]
  · rintro rfl
    exact ⟨hr, fun i => by obtain rfl := Subsingleton.elim i l; simp [simpleRoot]⟩

/-- **Section 3.1, rank one.** Hand proof and fidelity: the head of the file. -/
theorem rank_one_flat [Subsingleton B] (l : B) (χ : Bicolouring cs) (m : ℕ) :
    let x : (B → ℂ) → ℂ := fun z => pr M (simpleRoot l) z
    let w : (B → ℂ) → B → ℂ := fun z => x z ^ m • cv (simpleRoot l)
    χ.order = 2 ∧ (∀ z : B → ℂ, x z = z l) ∧
      -- `w = x^m` solves the system for `x ≠ 0`
      IsFlatm cs m w {z | x z ≠ 0} ∧
      -- `f = x^(m+1)/(m+1)` has the differential `⟨w, dx⟩`, and it is the function (3.1) of `w`
      (∀ z, HasFDerivAt (fun y => x y ^ (m + 1) / ((m : ℂ) + 1)) (bil M (w z)) z) ∧
      (∀ z, 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M z (w z) = x z ^ (m + 1) / ((m : ℂ) + 1)) ∧
      -- each flat function is a multiple of it
      ∀ (f : (B → ℂ) → ℂ) (z : B → ℂ), x z ≠ 0 → IsSolm cs χ m f z → ∃ a : ℂ, f =ᶠ[𝓝 z] fun y => a * x y ^ (m + 1) := by
  intro x w
  have ho : χ.order = 2 := PLZ5.order_one χ l
  have hr : (simpleRoot l : B →₀ ℝ) ∈ roots cs := ⟨1, l, by rw [map_one]; rfl⟩
  have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot l) = 1 := LINEZ.root_one cs hr
  have hu : (Finset.univ : Finset B) = {l} := Finset.ext fun i => by simp [Subsingleton.elim i l]
  have hx : ∀ z : B → ℂ, x z = z l := fun z => by
    show pr M (simpleRoot l) z = z l
    simp [pr, hu, h1]
  have hcv : pr M (simpleRoot l) (cv (simpleRoot l)) = 1 := by rw [LINEZ.pr_cv, h1, Complex.ofReal_one]
  have hc1 : (cv (simpleRoot l) : B → ℂ) l = 1 := by simp [cv, simpleRoot]
  have hbil : ∀ (c : ℂ), bil M (c • cv (simpleRoot l)) = c • pr M (simpleRoot l) := fun c => by
    simp [bil, hu, hc1]
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hd : ∀ (n : ℕ) (z : B → ℂ), HasFDerivAt (fun y => x y ^ n) (((n : ℂ) * x z ^ (n - 1)) • pr M (simpleRoot l)) z := fun n z => by
    simpa [nsmul_eq_mul] using ((pr M (simpleRoot l)).hasFDerivAt (x := z)).pow n
  refine ⟨ho, hx, fun z hz => ?_, fun z => ?_, fun z => ?_, fun f z hz hf => ?_⟩
  · have h2 : HasFDerivAt w ((((m : ℂ) * x z ^ (m - 1)) • pr M (simpleRoot l)).smulRight (cv (simpleRoot l) : B → ℂ)) z := (hd m z).smul_const _
    refine ⟨h2.differentiableAt, fun ξ => ?_⟩
    rw [h2.fderiv]
    show (((m : ℂ) * x z ^ (m - 1)) * pr M (simpleRoot l) ξ) • cv (simpleRoot l) = (m : ℂ) • LINEZ.Om cs z ξ (w z)
    rw [LINEZ.Om_apply, CLHREAL.sum_PR cs (fun b => ((pr M b z)⁻¹ * pr M b ξ * pr M b (w z)) • (cv b : B → ℂ)), PR_one cs l, Finset.sum_singleton, smul_smul]
    congr 1
    rw [show pr M (simpleRoot l) (w z) = x z ^ m by show pr M (simpleRoot l) (x z ^ m • cv (simpleRoot l)) = _; rw [map_smul, hcv, smul_eq_mul, mul_one]]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have h3 : x z ^ m = x z ^ (m - 1) * x z := by rw [← pow_succ, Nat.sub_add_cancel h0]
      have h4 : pr M (simpleRoot l) z ≠ 0 := hz
      rw [h3, show x z = pr M (simpleRoot l) z from rfl]
      field_simp
  · rw [hbil]
    have h2 := (hd (m + 1) z).mul_const ((m : ℂ) + 1)⁻¹
    simp only [div_eq_mul_inv]
    refine h2.congr_fderiv ?_
    rw [smul_smul]; congr 1; push_cast; field_simp
  · have h2 : bil M z (w z) = x z ^ (m + 1) := by
      show bil M z (x z ^ m • cv (simpleRoot l)) = _
      rw [map_smul, smul_eq_mul]
      have : bil M z (cv (simpleRoot l)) = x z := by simp [bil, hu, hcv, hx]
      rw [this, pow_succ]
    rw [h2, ho]
    have h3 : (m : ℂ) * ((2 : ℕ) : ℂ) + 2 ≠ 0 := by
      have : (m : ℂ) * ((2 : ℕ) : ℂ) + 2 = 2 * ((m : ℂ) + 1) := by push_cast; ring
      rw [this]; exact mul_ne_zero two_ne_zero hm1
    field_simp; push_cast; ring
  · exact PLZ5.sol_one χ l hf hz
end MilnorFibres.RankOneFlat
end
#print axioms MilnorFibres.RankOneFlat.rank_one_flat
