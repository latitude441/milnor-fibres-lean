/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Analysis/Normed/Module/Ball/Retraction.lean). -/

public section

open Filter Metric Set

open scoped NNReal

namespace TauCeti

variable {E : Type*} {r : ℝ} {x y : E}

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scale `x` by `min 1 (r / ‖x‖)`. In a normed space and for `0 ≤ r`, this is the
**radial retraction** onto the closed ball of radius `r` centred at the origin. In a seminormed
space it sends every vector of norm zero to zero. For `0 ≤ r`, vectors of positive norm at most
`r` are fixed, and vectors outside the ball are pulled back along their ray to the sphere of
radius `r`. -/
noncomputable def radialRetraction (r : ℝ) (x : E) : E := min 1 (r / ‖x‖) • x

/-- The defining formula of the radial retraction. -/
theorem radialRetraction_def (r : ℝ) (x : E) : radialRetraction r x = min 1 (r / ‖x‖) • x :=
  (rfl)

/-- Translate `radialRetraction r` to centre `x₀`: `x ↦ x₀ + radialRetraction r (x - x₀)`.
In a normed space and for `0 ≤ r`, this is the radial retraction onto the closed ball of radius
`r` centred at `x₀`. -/
noncomputable def centeredRadialRetraction (x₀ : E) (r : ℝ) (x : E) : E :=
  x₀ + radialRetraction r (x - x₀)

/-- The defining formula of the centred radial retraction, as a translate of the radial
retraction about the origin. -/
theorem centeredRadialRetraction_def (x₀ : E) (r : ℝ) (x : E) :
    centeredRadialRetraction x₀ r x = x₀ + radialRetraction r (x - x₀) := (rfl)

/-- The radial retraction centred at the origin is the original radial retraction. -/
@[simp]
theorem centeredRadialRetraction_zero (r : ℝ) :
    centeredRadialRetraction (0 : E) r = radialRetraction r := by
  funext x
  simp [centeredRadialRetraction]

/-- The radial retraction sends every vector of norm zero to zero. -/
@[simp]
theorem radialRetraction_of_norm_eq_zero (hx : ‖x‖ = 0) : radialRetraction r x = 0 := by
  simp [radialRetraction_def, hx]

/-- The centred radial retraction sends every point at distance zero from its centre to the
centre. -/
@[simp]
theorem centeredRadialRetraction_of_dist_eq_zero {x₀ : E} (h : dist x x₀ = 0) :
    centeredRadialRetraction x₀ r x = x₀ := by
  rw [dist_eq_norm] at h
  simp [centeredRadialRetraction_def, h]

/-- A vector of positive norm at most `r` is fixed by the radial retraction. -/
@[simp]
theorem radialRetraction_of_norm_pos_of_norm_le (hx : 0 < ‖x‖) (h : ‖x‖ ≤ r) :
    radialRetraction r x = x := by
  rw [radialRetraction_def, min_eq_left ((le_div_iff₀ hx).2 (by simpa using h)), one_smul]

/-- A point of positive distance at most `r` from the centre is fixed by the centred radial
retraction. -/
@[simp]
theorem centeredRadialRetraction_of_dist_pos_of_dist_le {x₀ : E}
    (hx : 0 < dist x x₀) (h : dist x x₀ ≤ r) : centeredRadialRetraction x₀ r x = x := by
  rw [dist_eq_norm] at hx h
  rw [centeredRadialRetraction_def, radialRetraction_of_norm_pos_of_norm_le hx h]
  abel

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction fixes the closed ball of radius `r`. -/
@[simp]
theorem radialRetraction_of_norm_le (h : ‖x‖ ≤ r) : radialRetraction r x = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact radialRetraction_of_norm_pos_of_norm_le (norm_pos_iff.2 hx) h

/-- The centred radial retraction fixes its closed ball. -/
@[simp]
theorem centeredRadialRetraction_of_mem_closedBall {x₀ : E} (hx : x ∈ closedBall x₀ r) :
    centeredRadialRetraction x₀ r x = x := by
  rw [centeredRadialRetraction, radialRetraction_of_norm_le]
  · abel
  · simpa only [mem_closedBall, dist_eq_norm] using hx

end Normed

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Outside the closed ball of radius `r` the radial retraction scales by `r / ‖x‖`. -/
theorem radialRetraction_of_le_norm (h : r ≤ ‖x‖) :
    radialRetraction r x = (r / ‖x‖) • x := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [radialRetraction, ← hx, div_zero, min_eq_right zero_le_one]
  · rw [radialRetraction, min_eq_right ((div_le_one hx).2 h)]

/-- For nonnegative radius, the radial retraction has norm `min ‖x‖ r`. -/
@[simp]
theorem norm_radialRetraction (hr : 0 ≤ r) (x : E) : ‖radialRetraction r x‖ = min ‖x‖ r := by
  by_cases hx : ‖x‖ = 0
  · simp [hx, hr]
  rw [radialRetraction, norm_smul, Real.norm_of_nonneg (by positivity),
    min_mul_of_nonneg _ _ (norm_nonneg x), one_mul, div_mul_cancel₀ _ hx]

/-- For nonnegative radius, the centred radial retraction is at distance `min (dist x x₀) r`
from its centre. -/
@[simp]
theorem dist_centeredRadialRetraction {x₀ : E} (hr : 0 ≤ r) (x : E) :
    dist (centeredRadialRetraction x₀ r x) x₀ = min (dist x x₀) r := by
  rw [centeredRadialRetraction, dist_eq_norm, add_sub_cancel_left, norm_radialRetraction hr,
    dist_eq_norm]

theorem radialRetraction_mem_closedBall (hr : 0 ≤ r) (x : E) :
    radialRetraction r x ∈ closedBall (0 : E) r := by
  rw [mem_closedBall_zero_iff, norm_radialRetraction hr]
  exact min_le_right _ _

/-- For nonnegative radius `r`, the radial retraction as a map into the closed ball of radius
`r`. -/
noncomputable def radialRetractionToClosedBall (hr : 0 ≤ r) (x : E) : closedBall (0 : E) r :=
  ⟨radialRetraction r x, radialRetraction_mem_closedBall hr x⟩

/-- The radial retraction into the closed ball of radius `r` is the radial retraction. -/
@[simp]
theorem coe_radialRetractionToClosedBall (hr : 0 ≤ r) (x : E) :
    (radialRetractionToClosedBall hr x : E) = radialRetraction r x :=
  (rfl)

/-- The radial retraction distorts distance by at most a factor of two when the points are
ordered by norm. This is the asymmetric half of `TauCeti.lipschitzWith_radialRetraction`. -/
private theorem norm_radialRetraction_sub_le (hr : 0 ≤ r) (hyx : ‖y‖ ≤ ‖x‖) :
    ‖radialRetraction r x - radialRetraction r y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hy0 : ‖y‖ = 0
  ·
    rw [radialRetraction_of_norm_eq_zero hy0, sub_zero, norm_radialRetraction hr]
    exact (min_le_left _ _).trans (by linarith [norm_sub_norm_le x y, norm_nonneg (x - y)])
  have hy0 : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
  have hx0 : 0 < ‖x‖ := hy0.trans_le hyx
  rcases le_total ‖x‖ r with hxr | hrx
  · rw [radialRetraction_of_norm_pos_of_norm_le hx0 hxr,
      radialRetraction_of_norm_pos_of_norm_le hy0 (hyx.trans hxr)]
    linarith [norm_nonneg (x - y)]
  rcases eq_or_lt_of_le hr with hr0 | hr0
  ·
    simp [← hr0, radialRetraction, norm_nonneg]
  rw [radialRetraction_of_le_norm hrx]
  have hxy : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  rcases le_total ‖y‖ r with hyr | hry
  ·
    rw [radialRetraction_of_norm_pos_of_norm_le hy0 hyr]
    have hsplit : (r / ‖x‖) • x - y = ((r / ‖x‖) • x - x) + (x - y) := by abel
    have hmove : ‖(r / ‖x‖) • x - x‖ = ‖x‖ - r := by
      calc
        ‖(r / ‖x‖) • x - x‖ = ‖(r / ‖x‖ - 1) • x‖ := by rw [sub_smul, one_smul]
        _ = ‖x‖ - r := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.2 ((div_le_one hx0).2 hrx)), neg_sub, sub_mul, one_mul,
            div_mul_cancel₀ _ hx0.ne']
    calc ‖(r / ‖x‖) • x - y‖ ≤ ‖(r / ‖x‖) • x - x‖ + ‖x - y‖ := hsplit ▸ norm_add_le _ _
      _ = (‖x‖ - r) + ‖x - y‖ := by rw [hmove]
      _ ≤ 2 * ‖x - y‖ := by linarith
  ·
    rw [radialRetraction_of_le_norm hry]
    have hsplit : (r / ‖x‖) • x - (r / ‖y‖) • y
        = (r / ‖y‖) • (x - y) + (r / ‖x‖ - r / ‖y‖) • x := by
      rw [sub_smul, smul_sub]; abel
    have habs : |r / ‖x‖ - r / ‖y‖| = r / ‖y‖ - r / ‖x‖ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by gcongr))]
    have hcone : (r / ‖y‖ - r / ‖x‖) * ‖x‖ = r / ‖y‖ * (‖x‖ - ‖y‖) := by
      field_simp
    have hle1 : r / ‖y‖ ≤ 1 := (div_le_one hy0).2 hry
    have hnn : (0 : ℝ) ≤ r / ‖y‖ := by positivity
    calc ‖(r / ‖x‖) • x - (r / ‖y‖) • y‖
        ≤ ‖(r / ‖y‖) • (x - y)‖ + ‖(r / ‖x‖ - r / ‖y‖) • x‖ := hsplit ▸ norm_add_le _ _
      _ = r / ‖y‖ * ‖x - y‖ + r / ‖y‖ * (‖x‖ - ‖y‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, habs, hcone,
            abs_of_nonneg hnn]
      _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ := by gcongr
      _ = 2 * ‖x - y‖ := by ring

/-- **The radial retraction onto a closed ball is `2`-Lipschitz.** -/
theorem lipschitzWith_radialRetraction (hr : 0 ≤ r) :
    LipschitzWith 2 (radialRetraction (E := E) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact norm_radialRetraction_sub_le hr h
  · simpa only [norm_sub_rev] using norm_radialRetraction_sub_le hr h

end Seminormed

end TauCeti
