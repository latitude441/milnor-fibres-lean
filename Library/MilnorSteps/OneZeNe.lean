/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorSteps.TwoSubSq

@[expose] public section

/-!
# The first sphere of the model fibre and the points where the dual map is 0 on it

HAND PROOF. (1) `par` is the inverse stereographic projection from the one-point compactification of a real space to the unit sphere of the `(τ, v₁, v')`. It is continuous, also at `∞`, and only the point 0 goes to `(0, 1, 0)` (`par_zero`). (2) For a point of the sphere put `u = 1 + 9/16 (1 - τ²) - (3/2) τ i`, let `S` be the principal root of `u`, `Z = (v₁ S - 1)/2`, `Y_i = (i/2) √(1 - Z) S v'_i` and `K = 3/4 (1 - τ²) - iτ`. The estimates `1 ≤ Re S ≤ 7/4`, `|Im S| ≤ 3/4` give
`Re Z ≤ 3/8` and `|Im Z| ≤ 3/8`. So `1 - Z` and `1 - iZ` have positive real parts, `i + Z ≠ 0`, and `K` is in the domain of the principal logarithm. The equation of the sphere gives the identity `G(Z, Y) = -(1/4)(1 - Z) K²` (`GZ`). (3) Carry `(Z, Y)` by the inverse of the chart `ch` to the point `ze` (`ch_ze`), and define the last coordinate `el` as the exponential of a sum of logarithms divided by `D`. All these functions are continuous by (2), and `el^D G = 1` (`el_G`). So `w0f` is a continuous map of the sphere into the model
fibre. (4) The dual map has the value 0 only at points with `Re Z > 0`, normal coordinates `nf = 0` and the last coordinate on the chosen branch (`q0_zero`). On the sphere `Re Z > 0` and `nf = 0` hold only at the point 0 (`nf_zero`), and there the last coordinate is on the chosen branch (`mf_zero`). So the sphere, rotated by a `D`-th root of unity `w`, meets the value 0 only at the point 0 and only for `w = 1` (`val_one`). (5) `val_two`: the sphere that is moved by the symmetry `c = -i` of order four does not meet the value 0: such a point would give
an equation for `Z` that contradicts the estimates in (2). (6) `val_loc`: near the point 0 the dual map is a negative multiple of the first coordinate and a positive multiple of the others, so the straight homotopy to `(x, y) ↦ (-x, y)` has no zero outside 0.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

namespace PLTOP

open Topology OnePoint Set Filter Complex

section

variable {D m : ℕ}

/-- the square of the Euclidean norm -/
noncomputable def rh (x : Nn m) : ℝ := x.1 ^ 2 + ‖x.2‖ ^ 2

theorem rh_nn (x : Nn m) : 0 ≤ rh x := by unfold rh; positivity

/-- inverse stereographic projection: `(τ, v₁, v')` with `τ² + v₁² + |v'|² = 1` -/
noncomputable def par (v : OnePoint (Nn m)) : ℝ × ℝ × EuclideanSpace ℝ (Fin m) :=
  Option.elim v (0, -1, 0) fun x => (2 / (1 + rh x) * x.1, 2 / (1 + rh x) - 1, (2 / (1 + rh x)) • x.2)

theorem par_infty : par (∞ : OnePoint (Nn m)) = (0, -1, 0) := rfl

theorem par_coe (x : Nn m) : par (x : OnePoint (Nn m)) = (2 / (1 + rh x) * x.1, 2 / (1 + rh x) - 1, (2 / (1 + rh x)) • x.2) := rfl

theorem par_cont : Continuous (par (m := m)) := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [Filter.coclosedCompact_eq_cocompact, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun x : Nn m => 2 / ‖x‖) (cocompact (Nn m)) (𝓝 0) := (tendsto_norm_cocompact_atTop (E := Nn m)).const_div_atTop 2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    refine ((tendsto_norm_cocompact_atTop (E := Nn m)).eventually_ge_atTop 1).mono fun x hx => ?_
    have h2 : ‖x‖ ^ 2 ≤ rh x := by
      rcases max_choice ‖x.1‖ ‖x.2‖ with h | h
      · rw [Prod.norm_def, h, Real.norm_eq_abs, sq_abs]; unfold rh; nlinarith [sq_nonneg ‖x.2‖]
      · rw [Prod.norm_def, h]; unfold rh; nlinarith [sq_nonneg x.1]
    have h3 : 2 / (1 + rh x) * ‖x‖ ≤ 2 / ‖x‖ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [rh_nn x]) (by linarith)]
      nlinarith
    have h4 : 0 ≤ 2 / (1 + rh x) := div_nonneg two_pos.le (by linarith [rh_nn x])
    have h5 : 2 / (1 + rh x) ≤ 2 / ‖x‖ := le_trans (by nlinarith) h3
    rw [par_coe, par_infty]
    refine max_le ?_ (max_le ?_ ?_)
    · change ‖2 / (1 + rh x) * x.1 - 0‖ ≤ _
      rw [sub_zero, norm_mul, Real.norm_of_nonneg h4]
      exact le_trans (by gcongr; exact le_max_left _ _) h3
    · change ‖2 / (1 + rh x) - 1 - -1‖ ≤ _
      rw [sub_neg_eq_add, sub_add_cancel, Real.norm_of_nonneg h4]; exact h5
    · change ‖(2 / (1 + rh x)) • x.2 - 0‖ ≤ _
      rw [sub_zero, norm_smul, Real.norm_of_nonneg h4]
      exact le_trans (by gcongr; exact le_max_right _ _) h3
  · have h1 : Continuous (rh (m := m)) := by unfold rh; fun_prop
    have h2 : Continuous fun x : Nn m => 2 / (1 + rh x) := continuous_const.div (by fun_prop) fun x => by linarith [rh_nn x]
    exact (h2.mul continuous_fst).prodMk ((h2.sub continuous_const).prodMk (h2.smul continuous_snd))

def Ok (t : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : Prop := t.1 ^ 2 + t.2.1 ^ 2 + ‖t.2.2‖ ^ 2 = 1

theorem par_ok (v : OnePoint (Nn m)) : Ok (par v) := by
  rcases v with _ | x
  · change (0 : ℝ) ^ 2 + (-1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 = 1
    simp
  · change (2 / (1 + rh x) * x.1) ^ 2 + (2 / (1 + rh x) - 1) ^ 2 + ‖(2 / (1 + rh x)) • x.2‖ ^ 2 = 1
    have h : (1 + rh x) ≠ 0 := by linarith [rh_nn x]
    rw [norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : (2 / (1 + rh x)) * (1 + rh x) = 2 := div_mul_cancel₀ _ h
    have h3 : rh x = x.1 ^ 2 + ‖x.2‖ ^ 2 := rfl
    linear_combination (2 / (1 + rh x)) * h2 - (2 / (1 + rh x)) ^ 2 * h3

theorem par_zero {v : OnePoint (Nn m)} (h1 : (par v).1 = 0) (h2 : (par v).2.2 = 0) (h3 : 0 < (par v).2.1) : v = ((0 : Nn m) : OnePoint (Nn m)) := by
  rcases v with _ | x
  · have : (0 : ℝ) < -1 := h3
    norm_num at this
  · have h : 2 / (1 + rh x) ≠ 0 := div_ne_zero two_ne_zero (by linarith [rh_nn x])
    have h4 : 2 / (1 + rh x) * x.1 = 0 := h1
    have h5 : (2 / (1 + rh x)) • x.2 = 0 := h2
    refine congrArg OnePoint.some (Prod.ext ?_ ?_)
    · simpa [h] using h4
    · exact (smul_eq_zero.1 h5).resolve_left h

variable (t : ℝ × ℝ × EuclideanSpace ℝ (Fin m))

noncomputable def uS : ℂ := ((1 + 9 / 16 * (1 - t.1 ^ 2) : ℝ) : ℂ) + ((-(3 / 2 * t.1) : ℝ) : ℂ) * I

noncomputable def Sv : ℂ := sq (uS t)

noncomputable def Zv : ℂ := (t.2.1 * Sv t - 1) / 2

noncomputable def Yv (i : Fin m) : ℂ := I / 2 * (sq (1 - Zv t) * Sv t) * t.2.2 i

noncomputable def Kv : ℂ := ((3 / 4 * (1 - t.1 ^ 2) : ℝ) : ℂ) + ((-t.1 : ℝ) : ℂ) * I

variable {t}

theorem ok_le (h : Ok t) : t.1 ^ 2 ≤ 1 ∧ t.2.1 ^ 2 ≤ 1 := by
  unfold Ok at h; constructor <;> nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg ‖t.2.2‖]

theorem uS_re : (uS t).re = 1 + 9 / 16 * (1 - t.1 ^ 2) := by simp only [uS, Complex.re_add_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem uS_im : (uS t).im = -(3 / 2 * t.1) := by simp only [uS, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem uS_pos (h : Ok t) : 1 ≤ (uS t).re := by rw [uS_re]; linarith [(ok_le h).1]

theorem Sv_facts (h : Ok t) : 1 ≤ (Sv t).re ∧ (Sv t).re ≤ 7 / 4 ∧ (Sv t).re * (Sv t).im = -(3 / 4 * t.1) ∧ |(Sv t).im| ≤ 3 / 4 := by
  have h0 := uS_pos h
  have h1 : 0 < (uS t).re := by linarith
  have h2 := sq_sq h1
  have h3 := sq_re h1
  have hr := congrArg Complex.re h2
  have hi := congrArg Complex.im h2
  rw [pow_two, Complex.mul_re] at hr
  rw [pow_two, Complex.mul_im, uS_im] at hi
  change 0 < (Sv t).re at h3
  change (Sv t).re * (Sv t).re - (Sv t).im * (Sv t).im = _ at hr
  change (Sv t).re * (Sv t).im + (Sv t).im * (Sv t).re = _ at hi
  have h4 : 1 ≤ (Sv t).re := by nlinarith [sq_nonneg (Sv t).im]
  have h5 : (Sv t).re * (Sv t).im = -(3 / 4 * t.1) := by linarith
  have h6 : |t.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [(ok_le h).1])
  have h7 : |(Sv t).im| ≤ 3 / 4 := by
    have h8 := congrArg abs h5
    rw [abs_mul, abs_of_pos h3, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h8
    nlinarith [abs_nonneg (Sv t).im]
  refine ⟨h4, ?_, h5, h7⟩
  rw [uS_re] at hr
  have : (Sv t).im * (Sv t).im ≤ 9 / 16 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (Sv t).im]
  nlinarith [sq_nonneg t.1]

theorem Zv_re : (Zv t).re = (t.2.1 * (Sv t).re - 1) / 2 := by
  have : Zv t = ((t.2.1 : ℂ) * Sv t - 1) / ((2 : ℝ) : ℂ) := by rw [Zv]; norm_num
  rw [this, Complex.div_ofReal_re]; simp

theorem Zv_im : (Zv t).im = t.2.1 * (Sv t).im / 2 := by
  have : Zv t = ((t.2.1 : ℂ) * Sv t - 1) / ((2 : ℝ) : ℂ) := by rw [Zv]; norm_num
  rw [this, Complex.div_ofReal_im]; simp

theorem Zv_facts (h : Ok t) : (Zv t).re ≤ 3 / 8 ∧ |(Zv t).im| ≤ 3 / 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := Sv_facts h
  have h5 : |t.2.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [(ok_le h).2])
  constructor
  · rw [Zv_re]; nlinarith [(abs_le.1 h5).2]
  · rw [Zv_im, abs_div, abs_mul, abs_two]
    have : |t.2.1| * |(Sv t).im| ≤ 1 * (3 / 4) := by gcongr
    linarith

theorem oneZ (h : Ok t) : 0 < (1 - Zv t).re := by rw [Complex.sub_re, Complex.one_re]; linarith [(Zv_facts h).1]

theorem oneIZ (h : Ok t) : 0 < (1 - I * Zv t).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  linarith [(abs_le.1 (Zv_facts h).2).1]

theorem IZ_ne (h : Ok t) : I + Zv t ≠ 0 := fun h1 => by
  have h2 := congrArg Complex.im h1
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h2
  linarith [(abs_le.1 (Zv_facts h).2).1]

theorem Kv_slit (h : Ok t) : Kv t ∈ slitPlane := by
  have h1 : (Kv t).re = 3 / 4 * (1 - t.1 ^ 2) := by simp only [Kv, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have h2 : (Kv t).im = -t.1 := by simp only [Kv, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  by_cases h3 : t.1 = 0
  · left; rw [h1, h3]; norm_num
  · right; rw [h2]; exact neg_ne_zero.2 h3

theorem GZ (h : Ok t) : Gf (Zv t, Yv t) = -(1 / 4) * (1 - Zv t) * Kv t ^ 2 := by
  have h1 := sq_sq (lt_of_lt_of_le one_pos (uS_pos h))
  have h2 := sq_sq (oneZ h)
  have h3 : ∑ i, Yv t i ^ 2 = -(1 / 4) * (1 - Zv t) * uS t * ((‖t.2.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, ← h1, ← h2]
    have : sq (1 - sq (1 - Zv t) ^ 2) = sq (1 - sq (1 - Zv t) ^ 2) := rfl
    unfold Yv Sv
    linear_combination (sq (1 - Zv t)) ^ 2 * (sq (uS t)) ^ 2 * (t.2.2 i : ℂ) ^ 2 / 4 * I_sq
  have h4 : ((t.1 ^ 2 + t.2.1 ^ 2 + ‖t.2.2‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := congrArg _ h
  have h5 : Zv t ^ 3 - Zv t = -(1 / 4) * (1 - Zv t) * ((t.2.1 : ℂ) ^ 2 * uS t - 1) := by
    rw [← h1]
    have : (t.2.1 : ℂ) * sq (uS t) = 2 * Zv t + 1 := by unfold Zv Sv; ring
    linear_combination (1 / 4) * (1 - Zv t) * ((t.2.1 : ℂ) * sq (uS t) + 2 * Zv t + 1) * this
  have h6 : uS t * (1 - (t.1 : ℂ) ^ 2) - 1 = Kv t ^ 2 := by
    unfold uS Kv; push_cast
    linear_combination -(t.1 : ℂ) ^ 2 * I_sq
  unfold Gf
  change Zv t ^ 3 - Zv t + ∑ i, Yv t i ^ 2 = _
  rw [h3, h5, ← h6]
  push_cast at h4 ⊢
  linear_combination -(1 / 4) * (1 - Zv t) * uS t * h4

/-- the first two coordinates of the sphere -/
noncomputable def ze (t : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : ℂ × (Fin m → ℂ) := ((I - Zv t) / (I + Zv t), fun i => (2 - 2 * I) / (I + Zv t) ^ 2 * Yv t i)

/-- the last coordinate of the sphere -/
noncomputable def el (D : ℕ) (t : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : ℂ := exp ((-log (2 * I) - log (1 - Zv t) - 2 * log (Kv t) + 4 * log (1 - I * Zv t)) / D)

theorem one_ze (h : Ok t) : 1 + (ze t).1 = 2 * I / (I + Zv t) := by
  have := IZ_ne h
  change 1 + (I - Zv t) / (I + Zv t) = _
  field_simp; ring

theorem one_ze_ne (h : Ok t) : 1 + (ze t).1 ≠ 0 := by rw [one_ze h]; exact div_ne_zero (by simp) (IZ_ne h)

theorem ch_ze (h : Ok t) : ch (ze t) = (Zv t, Yv t) := by
  have h1 := IZ_ne h
  have h2 : 2 * I / (1 + (ze t).1) = I + Zv t := by
    rw [one_ze h, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by simp)]
  refine Prod.ext ?_ (funext fun i => ?_)
  · change 2 * I / (1 + (ze t).1) - I = _
    rw [h2]; ring
  · change (2 * I / (1 + (ze t).1)) ^ 2 / (2 - 2 * I) * ((2 - 2 * I) / (I + Zv t) ^ 2 * Yv t i) = _
    rw [h2, ← mul_assoc, div_mul_div_comm, mul_comm ((I + Zv t) ^ 2), div_self (mul_ne_zero two_sub (pow_ne_zero _ h1)), one_mul]

theorem el_pow (hD : D ≠ 0) (h : Ok t) : el D t ^ D * (2 * I * (1 - Zv t) * Kv t ^ 2) = (1 - I * Zv t) ^ 4 := by
  have h3 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD
  have h4 : (1 - Zv t) ≠ 0 := by intro h'; have := oneZ h; rw [h'] at this; simp at this
  have h5 : (1 - I * Zv t) ≠ 0 := by intro h'; have := oneIZ h; rw [h'] at this; simp at this
  have h6 : Kv t ≠ 0 := slitPlane_ne_zero (Kv_slit h)
  have e1 : exp (-log (2 * I) - log (1 - Zv t) - 2 * log (Kv t) + 4 * log (1 - I * Zv t)) =
      (2 * I)⁻¹ * (1 - Zv t)⁻¹ * (Kv t ^ 2)⁻¹ * (1 - I * Zv t) ^ 4 := by
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub, Complex.exp_neg, Complex.exp_log (by simp), Complex.exp_log h4,
      show (2 : ℂ) * log (Kv t) = ((2 : ℕ) : ℂ) * log (Kv t) by norm_num, Complex.exp_nat_mul, Complex.exp_log h6,
      show (4 : ℂ) * log (1 - I * Zv t) = ((4 : ℕ) : ℂ) * log (1 - I * Zv t) by norm_num, Complex.exp_nat_mul, Complex.exp_log h5]
    rfl
  rw [el, ← Complex.exp_nat_mul, mul_div_cancel₀ _ h3, e1]
  field_simp

theorem el_G (hD : D ≠ 0) (h : Ok t) : el D t ^ D * Gs (ze t) = 1 := by
  have h1 := ch_G (one_ze_ne h)
  rw [ch_ze h, GZ h] at h1
  have h5 : (1 - I * Zv t) ^ 4 ≠ 0 := pow_ne_zero _ (by intro h'; have := oneIZ h; rw [h'] at this; simp at this)
  refine mul_right_cancel₀ h5 ?_
  rw [mul_assoc, h1, one_mul, ← el_pow hD h]; ring

theorem uS_cont : Continuous (uS (m := m)) := by unfold uS; fun_prop

theorem Kv_cont : Continuous (Kv (m := m)) := by unfold Kv; fun_prop

/-- the sphere on the one-point compactification -/
noncomputable def w0f (hD : D ≠ 0) (v : OnePoint (Nn m)) : Mo D m := ⟨(ze (par v), el D (par v)), el_G hD (par_ok v)⟩

theorem Zv_cont : Continuous fun v : OnePoint (Nn m) => Zv (par v) := by
  have h1 : Continuous fun v : OnePoint (Nn m) => Sv (par v) := sq_cont (uS_cont.comp par_cont) fun v => lt_of_lt_of_le one_pos (uS_pos (par_ok v))
  have h2 := par_cont (m := m)
  exact (((Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_snd.comp h2))).mul h1).sub continuous_const).div_const 2

theorem Yv_cont : Continuous fun v : OnePoint (Nn m) => Yv (par v) := by
  have h1 : Continuous fun v : OnePoint (Nn m) => Sv (par v) := sq_cont (uS_cont.comp par_cont) fun v => lt_of_lt_of_le one_pos (uS_pos (par_ok v))
  have h2 := par_cont (m := m)
  have h3 : Continuous fun v : OnePoint (Nn m) => sq (1 - Zv (par v)) := sq_cont (continuous_const.sub Zv_cont) fun v => oneZ (par_ok v)
  have h4 : ∀ i, Continuous fun v : OnePoint (Nn m) => (((par v).2.2 i : ℝ) : ℂ) := fun i => by
    have : Continuous fun v : OnePoint (Nn m) => (par v).2.2 := continuous_snd.comp (continuous_snd.comp h2)
    fun_prop
  exact continuous_pi fun i => (continuous_const.mul (h3.mul h1)).mul (h4 i)

theorem w0_cont (hD : D ≠ 0) : Continuous (w0f (m := m) hD) := by
  have h1 := Zv_cont (m := m)
  have h2 : Continuous fun v : OnePoint (Nn m) => I + Zv (par v) := continuous_const.add h1
  have h3 := Yv_cont (m := m)
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_) _
  · exact (continuous_const.sub h1).div h2 fun v => IZ_ne (par_ok v)
  · exact continuous_pi fun i => (continuous_const.div (h2.pow 2) fun v => pow_ne_zero _ (IZ_ne (par_ok v))).mul ((continuous_apply i).comp h3)
  · refine Complex.continuous_exp.comp (Continuous.div_const (((continuous_const.sub ?_).sub (continuous_const.mul ?_)).add (continuous_const.mul ?_)) _)
    · exact (continuous_const.sub h1).clog fun v => Or.inl (oneZ (par_ok v))
    · exact (Kv_cont.comp par_cont).clog fun v => Kv_slit (par_ok v)
    · exact (continuous_const.sub (continuous_const.mul h1)).clog fun v => Or.inl (oneIZ (par_ok v))

theorem nf_one : (nf (Zv t, Yv t)).1 = t.2.1 * (Sv t).im / 2 := Zv_im

theorem nf_two (i : Fin m) : (nf (Zv t, Yv t)).2 i = 1 / 2 * (sq (1 - Zv t) * Sv t).re * t.2.2 i := by
  change (Yv t i).im = _
  unfold Yv
  have : I / 2 * (sq (1 - Zv t) * Sv t) * (t.2.2 i : ℂ) = ((t.2.2 i / 2 : ℝ) : ℂ) * (I * (sq (1 - Zv t) * Sv t)) := by push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.I_mul_im]; ring

theorem pos_two (h : Ok t) : 0 < (sq (1 - Zv t) * Sv t).re := sq_mul_re (oneZ h) (lt_of_lt_of_le one_pos (uS_pos h))

theorem v1_pos (h : Ok t) (h1 : 0 < (Zv t).re) : 0 < t.2.1 := by
  rw [Zv_re] at h1
  by_contra h2
  nlinarith [(Sv_facts h).1]

/-- the point where the sphere meets the disc -/
theorem nf_zero {v : OnePoint (Nn m)} (h : 0 < (Zv (par v)).re) (h1 : nf (Zv (par v), Yv (par v)) = 0) : v = ((0 : Nn m) : OnePoint (Nn m)) := by
  have hk := par_ok v
  have h2 := v1_pos hk h
  obtain ⟨h3, -, h4, -⟩ := Sv_facts hk
  refine par_zero ?_ ?_ h2
  · have h5 := nf_one (t := par v)
    rw [h1] at h5
    have h6 : (par v).2.1 * (Sv (par v)).im = 0 := by have : (0 : ℝ) = (par v).2.1 * (Sv (par v)).im / 2 := h5; linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 h2.ne'
    · rw [h7, mul_zero] at h4; linarith
  · ext i
    have h5 := nf_two (t := par v) i
    rw [h1] at h5
    have h6 : (0 : ℝ) = 1 / 2 * (sq (1 - Zv (par v)) * Sv (par v)).re * (par v).2.2 i := h5
    rcases mul_eq_zero.1 h6.symm with h7 | h7
    · linarith [pos_two hk]
    · exact h7

/-- the value of the dual map is `0` only on the disc -/
theorem q0_zero {p : Mo D m} (h : q0 D m p = ((0 : Nn m) : OnePoint (Nn m))) : p ∈ Cs D m ∧ 0 < df (ch p.1.1) ∧ nf (ch p.1.1) = 0 := by
  by_cases h1 : p ∈ Cs D m ∧ 0 < df (ch p.1.1)
  · refine ⟨h1.1, h1.2, ?_⟩
    have h2 : (df (ch p.1.1))⁻¹ • nf (ch p.1.1) = 0 := OnePoint.coe_injective ((coll_in h1.1 h1.2).symm.trans h)
    exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero h1.2.ne')
  · exact absurd ((coll_out h1).symm.trans h) (OnePoint.infty_ne_coe _)

/-- rotation of the last coordinate -/
def rot (w : ℂ) (hw : w ^ D = 1) (p : Mo D m) : Mo D m := ⟨(p.1.1, w * p.1.2), by rw [mul_pow, hw, one_mul]; exact p.2⟩

theorem Gs_rho (c : ℂ) (hc : c ^ 4 = 1) (p : ℂ × (Fin m → ℂ)) : Gs (c * p.1, p.2) = Gs p := by unfold Gs; simp only [mul_pow, hc, one_mul]

/-- multiplication of the first coordinate by a fourth root of one -/
def rho (c : ℂ) (hc : c ^ 4 = 1) (p : Mo D m) : Mo D m := ⟨((c * p.1.1.1, p.1.1.2), p.1.2), by rw [Gs_rho c hc p.1.1]; exact p.2⟩

theorem rho_cont (c : ℂ) (hc : c ^ 4 = 1) : Continuous (rho (D := D) (m := m) c hc) := by
  have h : Continuous fun p : Mo D m => p.1 := continuous_subtype_val
  exact Continuous.subtype_mk (by fun_prop) _

/-- the branch of the sphere at the point `0` is one -/
theorem mf_zero (hD : D ≠ 0) : el D (par ((0 : Nn m) : OnePoint (Nn m))) * bf D (Zv (par ((0 : Nn m) : OnePoint (Nn m))), Yv (par ((0 : Nn m) : OnePoint (Nn m)))) = 1 ∧
    Zv (par ((0 : Nn m) : OnePoint (Nn m))) = 1 / 8 ∧ Kv (par ((0 : Nn m) : OnePoint (Nn m))) = 3 / 4 := by
  set t := par ((0 : Nn m) : OnePoint (Nn m)) with ht
  have h1 : t = (0, 1, 0) := by
    rw [ht, par_coe]; simp [rh]; norm_num
  have hk : Ok t := par_ok _
  have h2 : Sv t = 5 / 4 := by
    obtain ⟨a1, a2, a3, a4⟩ := Sv_facts hk
    have a5 : t.1 = 0 := by rw [h1]
    rw [a5, mul_zero, neg_zero] at a3
    have a6 : (Sv t).im = 0 := (mul_eq_zero.1 a3).resolve_left (by linarith)
    have a7 := congrArg Complex.re (sq_sq (lt_of_lt_of_le one_pos (uS_pos hk)))
    change (Sv t ^ 2).re = _ at a7
    rw [uS_re, a5, pow_two, Complex.mul_re, a6] at a7
    have a8 : (Sv t).re = 5 / 4 := by nlinarith
    apply Complex.ext
    · rw [a8]; norm_num
    · rw [a6]; norm_num
  have h3 : Zv t = 1 / 8 := by
    have a5 : t.2.1 = 1 := by rw [h1]
    unfold Zv; rw [h2, a5]; norm_num
  have h4 : Kv t = 3 / 4 := by
    have a5 : t.1 = 0 := by rw [h1]
    unfold Kv; rw [a5]; norm_num
  refine ⟨?_, h3, h4⟩
  unfold el bf
  rw [← Complex.exp_add, GZ hk, h3, h4]
  have l1 : log (8 * I) = ((Real.log 4 : ℝ) : ℂ) + log (2 * I) := by
    rw [← Complex.log_ofReal_mul (by norm_num) (by simp)]; congr 1; push_cast; ring
  have l2 : log (1 - 1 / 8 : ℂ) = ((Real.log (7 / 8) : ℝ) : ℂ) := by rw [Complex.ofReal_log (by norm_num)]; congr 1; norm_num
  have l3 : log (3 / 4 : ℂ) = ((Real.log (3 / 4) : ℝ) : ℂ) := by rw [Complex.ofReal_log (by norm_num)]; congr 1; norm_num
  have l4 : log (-(-(1 / 4) * (1 - 1 / 8) * (3 / 4) ^ 2) : ℂ) = ((Real.log ((7 / 8) * (3 / 4) ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; congr 1; norm_num
  have l5 : Real.log ((7 / 8) * (3 / 4) ^ 2 / 4) = Real.log (7 / 8) + 2 * Real.log (3 / 4) - Real.log 4 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [l1, l2, l3, l4, l5, ← Complex.exp_zero]
  congr 1
  push_cast; ring

/-- the first sphere and its translates meet the first disc only at the point `0` of the first sphere -/
theorem val_one (hD : D ≠ 0) {w : ℂ} (hw : w ^ D = 1) {v : OnePoint (Nn m)} (h : q0 D m (rot w hw (w0f hD v)) = ((0 : Nn m) : OnePoint (Nn m))) : v = ((0 : Nn m) : OnePoint (Nn m)) ∧ w = 1 := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -, h4⟩ := q0_zero h
  have hk := par_ok v
  change ch (ze (par v)) ∈ Kc at h2
  change nf (ch (ze (par v))) = 0 at h4
  change (w * el D (par v)) * bf D (ch (ze (par v))) = 1 at h3
  have h5 := Gf_ne hD _ (ne_of_half h1) (ch_im (ne_of_half h1))
  change Gf (ch (ze (par v))) ≠ 0 at h5
  have h6 := (Kc_strict h2 h5).1
  rw [ch_ze hk] at h3 h4 h6
  have h7 := nf_zero h6 h4
  refine ⟨h7, ?_⟩
  rw [h7, mul_assoc, (mf_zero hD).1, mul_one] at h3
  exact h3

/-- the first sphere and its translates do not meet the second disc -/
theorem val_two (hD : D ≠ 0) {w : ℂ} (hw : w ^ D = 1) (hc : (-I) ^ 4 = 1) (v : OnePoint (Nn m)) : q0 D m (rot w hw (rho (-I) hc (w0f hD v))) ≠ ((0 : Nn m) : OnePoint (Nn m)) := by
  intro h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -, h4⟩ := q0_zero h
  have hk := par_ok v
  have h0 := ne_of_half h1
  have h5 := Gf_ne hD _ h0 (ch_im h0)
  set c := ch (rot w hw (rho (-I) hc (w0f hD v))).1.1 with hcd
  obtain ⟨h6, h7, -⟩ := Kc_strict h2 h5
  have h8 : c.1.im = 0 := congrArg Prod.fst h4
  have e1 : c.1 = 2 * I / (1 + -I * ((I - Zv (par v)) / (I + Zv (par v)))) - I := rfl
  have e2 : (1 + -I * ((I - Zv (par v)) / (I + Zv (par v)))) ≠ 0 := h0
  have e3 := IZ_ne hk
  have e4 : (c.1 + I) * (I + Zv (par v) - I * (I - Zv (par v))) = 2 * I * (I + Zv (par v)) := by
    have : (c.1 + I) * (1 + -I * ((I - Zv (par v)) / (I + Zv (par v)))) = 2 * I := by rw [e1, sub_add_cancel, div_mul_cancel₀ _ e2]
    have e5 : (I - Zv (par v)) / (I + Zv (par v)) * (I + Zv (par v)) = I - Zv (par v) := div_mul_cancel₀ _ e3
    linear_combination (I + Zv (par v)) * this + (c.1 + I) * I * e5
  have e6 : Zv (par v) * (1 - c.1) = 1 + c.1 := by
    have e7 : (1 + I) * (Zv (par v) * (1 - c.1) - (1 + c.1)) = 0 := by linear_combination -e4 + (-1 - c.1 + Zv (par v) - I) * I_sq
    have e8 : (1 + I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 e7).resolve_left e8)
  have e9 := congrArg Complex.re e6
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.one_re, Complex.one_im, h8, sub_zero, mul_zero] at e9
  nlinarith [(Zv_facts hk).1]

/-- near the point `0` the first dual map on the first sphere is a pair of a negative and a positive multiple of the coordinates -/
theorem val_loc (hD : D ≠ 0) : ∃ r > 0, ∃ g : Nn m → Nn m, ContinuousOn g (Metric.closedBall 0 r) ∧ (∀ x : Nn m, ‖x‖ ≤ r → q0 D m (w0f hD (x : OnePoint (Nn m))) = (g x : OnePoint (Nn m))) ∧
    ∀ (s : unitInterval) (x : Nn m), ‖x‖ ≤ r → x ≠ 0 → (1 - (s : ℝ)) • g x + (s : ℝ) • ((-x.1, x.2) : Nn m) ≠ 0 := by
  let z0 : OnePoint (Nn m) := ((0 : Nn m) : OnePoint (Nn m))
  have hc : Continuous fun v : OnePoint (Nn m) => (Zv (par v), Yv (par v)) := Zv_cont.prodMk Yv_cont
  have h0 : w0f hD z0 ∈ Cs D m ∧ 0 < df (ch (w0f (m := m) hD z0).1.1) := by
    have hk : Ok (par z0) := par_ok _
    obtain ⟨h1, h2, h3⟩ := mf_zero (m := m) hD
    have e : ch (ze (par z0)) = (Zv (par z0), Yv (par z0)) := ch_ze hk
    have hG : Gf (Zv (par z0), Yv (par z0)) = ((-(63 / 512) : ℝ) : ℂ) := by rw [GZ hk]; change -(1 / 4) * (1 - Zv (par z0)) * Kv (par z0) ^ 2 = _; rw [h2, h3]; push_cast; norm_num
    have hn : nf (Zv (par z0), Yv (par z0)) = 0 := by
      have a1 : (par z0).2.2 = 0 := by change par ((0 : Nn m) : OnePoint (Nn m)) |>.2.2 = 0; rw [par_coe]; simp
      refine Prod.ext ?_ ?_
      · change (Zv (par z0)).im = 0; rw [h2]; norm_num
      · ext i; rw [nf_two, a1]; simp
    have hd : df (Zv (par z0), Yv (par z0)) = 1 / 100 * (63 / 512) := by
      unfold df; rw [hn, hG, norm_zero, sub_zero, Complex.norm_real]; norm_num
    have hK : (Zv (par z0), Yv (par z0)) ∈ Kc := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change -(1 / 2) ≤ (Zv (par z0)).re; rw [h2]; norm_num
      · change (Zv (par z0)).re ≤ 2; rw [h2]; norm_num
      · rw [hG, Complex.norm_real, Complex.ofReal_re]; norm_num
      · rw [hd]; norm_num
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change 1 / 2 ≤ ‖1 + (ze (par z0)).1‖
      have a3 : ‖I + Zv (par z0)‖ ≤ 2 := (norm_add_le _ _).trans (by change ‖I‖ + ‖Zv (par ((0 : Nn m) : OnePoint (Nn m)))‖ ≤ 2; rw [h2]; norm_num)
      have a4 : 0 < ‖I + Zv (par z0)‖ := norm_pos_iff.2 (IZ_ne hk)
      rw [one_ze hk, norm_div, le_div_iff₀ a4]
      norm_num
      linarith
    · change ch (ze (par z0)) ∈ Kc; rw [e]; exact hK
    · change el D (par z0) * bf D (ch (ze (par z0))) = 1; rw [e]; exact h1
    · change 0 < df (ch (ze (par z0))); rw [e, hd]; norm_num
  have hU : IsOpen {x : Nn m | q0 D m (w0f hD (x : OnePoint (Nn m))) ≠ ∞} :=
    isClosed_singleton.isOpen_compl.preimage ((q0_cont hD).comp ((w0_cont hD).comp OnePoint.continuous_coe))
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hU 0 (by
    change q0 D m (w0f hD z0) ≠ ∞
    rw [q0, coll_in h0.1 h0.2]; exact OnePoint.coe_ne_infty _)
  have h2 : ∀ x : Nn m, ‖x‖ ≤ r / 2 → w0f hD (x : OnePoint (Nn m)) ∈ Cs D m ∧ 0 < df (ch (w0f (m := m) hD (x : OnePoint (Nn m))).1.1) := fun x hx => by
    by_contra h
    exact h1 (mem_ball_zero_iff.2 (by linarith : ‖x‖ < r)) (coll_out h)
  have e : ∀ x : Nn m, ch (w0f (m := m) hD (x : OnePoint (Nn m))).1.1 = (Zv (par (x : OnePoint (Nn m))), Yv (par (x : OnePoint (Nn m)))) := fun x => ch_ze (par_ok _)
  have hc' : Continuous fun x : Nn m => (Zv (par (x : OnePoint (Nn m))), Yv (par (x : OnePoint (Nn m)))) := hc.comp OnePoint.continuous_coe
  refine ⟨r / 2, by positivity, fun x => (df (Zv (par (x : OnePoint (Nn m))), Yv (par (x : OnePoint (Nn m)))))⁻¹ • nf (Zv (par (x : OnePoint (Nn m))), Yv (par (x : OnePoint (Nn m)))), ?_, ?_, ?_⟩
  · refine ContinuousOn.smul (((df_cont.comp hc').continuousOn).inv₀ fun x hx => ?_) (nf_cont.comp hc').continuousOn
    have := (h2 x (mem_closedBall_zero_iff.1 hx)).2
    rw [e] at this; exact this.ne'
  · intro x hx
    rw [q0, coll_in (h2 x hx).1 (h2 x hx).2, e]
  · intro s x hx hx0 h
    obtain ⟨⟨⟨h3, h4⟩, -⟩, h5⟩ := h2 x hx
    have h6 := Gf_ne hD _ (ne_of_half h3) (ch_im (ne_of_half h3))
    have h7 := (Kc_strict h4 h6).1
    rw [e] at h5 h7
    have hk := par_ok (x : OnePoint (Nn m))
    have h8 := v1_pos hk h7
    have h9 := pos_two hk
    obtain ⟨b1, -, b3, -⟩ := Sv_facts hk
    set t := par (x : OnePoint (Nn m)) with ht
    have a0 : 0 < 2 / (1 + rh x) := div_pos two_pos (by linarith [rh_nn x])
    have a1 : t.1 = 2 / (1 + rh x) * x.1 := rfl
    have a2 : ∀ i, t.2.2 i = 2 / (1 + rh x) * x.2 i := fun i => rfl
    set d := (df (Zv t, Yv t))⁻¹ with hd
    have hdp : 0 < d := inv_pos.2 h5
    have hs := s.2
    have pos : ∀ a : ℝ, 0 < a → 0 < (1 - (s : ℝ)) * a + s := fun a ha => by
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]; norm_num
      · have : 0 < (1 - (s : ℝ)) * a := mul_pos (by linarith) ha
        linarith [hs.1]
    apply hx0
    refine Prod.ext ?_ ?_
    · have c1 : (1 - (s : ℝ)) * (d * (nf (Zv t, Yv t)).1) + (s : ℝ) * (-x.1) = 0 := congrArg Prod.fst h
      have c2 : (Sv t).im = -(3 / 4 * t.1) / (Sv t).re := by rw [eq_div_iff (by linarith)]; linarith
      rw [nf_one, c2, a1] at c1
      have c3 := pos (d * (t.2.1 / (Sv t).re * (3 / 8) * (2 / (1 + rh x)))) (mul_pos hdp (mul_pos (mul_pos (div_pos h8 (by linarith)) (by norm_num)) a0))
      have c4 : ((1 - (s : ℝ)) * (d * (t.2.1 / (Sv t).re * (3 / 8) * (2 / (1 + rh x)))) + s) * x.1 = 0 := by linear_combination -c1
      exact (mul_eq_zero.1 c4).resolve_left c3.ne'
    · ext i
      have c1 : (1 - (s : ℝ)) * (d * (nf (Zv t, Yv t)).2 i) + (s : ℝ) * (x.2 i) = 0 := congrArg (fun y : Nn m => y.2 i) h
      rw [nf_two, a2] at c1
      have c3 := pos (d * (1 / 2 * (sq (1 - Zv t) * Sv t).re * (2 / (1 + rh x)))) (mul_pos hdp (mul_pos (mul_pos (by norm_num) h9) a0))
      have c4 : ((1 - (s : ℝ)) * (d * (1 / 2 * (sq (1 - Zv t) * Sv t).re * (2 / (1 + rh x)))) + s) * x.2 i = 0 := by linear_combination c1
      exact (mul_eq_zero.1 c4).resolve_left c3.ne'

end

end PLTOP
