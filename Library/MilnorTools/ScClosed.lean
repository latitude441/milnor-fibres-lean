/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HolFormm
public import Library.MilnorTools.SimpleApply

@[expose] public section

/-!
# Rank one: a piecewise linear homeomorphism of the plane and the flat solution `z^(m+1)`

HAND PROOF. (1) Let `ζ = e^(iπ/(2n))`, and let `Sc` be the closed sector between `1` and `ζ`. The map `s ↦ sⁿ` carries `Sc` to the closed first quadrant, and `x + iy ↦ x + yζ` carries the quadrant back to `Sc`. Let `f` be the composite. Set `Φ(ζ^j s) = ζ^j f(s)` for `s ∈ Sc`. This is well defined, because two points of `Sc` that differ by a
power of `ζ` are equal or are on the two edges (`key`), and `f` keeps the edges. `Φ` is bijective, and it is continuous because it is continuous on finitely many closed sectors that cover the plane. A bound of `|z|ⁿ` by `|Φ(z)|` shows that `Φ` is proper, so it is a homeomorphism (`Ph_homeo`). It commutes with the multiplication by `ζ` and with the conjugation.
`Ph_flat`: on each sector the power `(z/ζ^j)ⁿ` is a linear function of the two coordinates of `Φ(z)`.
(2) If the diagram has one node, the Coxeter number is `2`, the Coxeter element is `-1` and the form is `2uv`. `flat_one` gives the flat coordinates on the star of a facet, for `n = m + 1`. `sol_pow`: `z ↦ c z^(m+1)` is a flat solution of level `m`, by differentiation.

FIDELITY. This is a support file. It states no printed result of the paper. The second part is the case of rank one only.
-/

namespace HOLM
end HOLM


open Topology Filter

namespace RANKONE

section Cpx

open Complex

variable (n : ℕ)

/-- the angle `φ = π/(2n)` -/
noncomputable def ph : ℝ := Real.pi / (2 * n)

/-- `ζ = e^(iφ)` -/
noncomputable def zt : ℂ := Complex.exp (ph n * I)

/-- the closed sector between `1` and `ζ` -/
def Sc : Set ℂ := {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a + b * zt n}

/-- the linear map `x + iy ↦ x + yζ` -/
noncomputable def pl (q : ℂ) : ℂ := (q.re : ℂ) + (q.im : ℂ) * zt n

/-- `f(s) = pl(s^n)` -/
noncomputable def fs (s : ℂ) : ℂ := pl n (s ^ n)

variable {n} (hn : 1 ≤ n)

include hn

theorem ph_pos : 0 < ph n := by unfold ph; have : (0 : ℝ) < n := by exact_mod_cast hn
                                positivity

theorem n_ph : (n : ℝ) * ph n = Real.pi / 2 := by
  unfold ph; have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

theorem ph_le : ph n ≤ Real.pi / 2 := by
  have h1 := n_ph hn; have h2 := ph_pos hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem sin_pos : 0 < Real.sin (ph n) := Real.sin_pos_of_pos_of_lt_pi (ph_pos hn) (by linarith [ph_le hn, Real.pi_pos])

theorem cos_nn : 0 ≤ Real.cos (ph n) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ph_pos hn, Real.pi_pos], ph_le hn⟩

omit hn in
theorem zt_re : (zt n).re = Real.cos (ph n) := by unfold zt; exact Complex.exp_ofReal_mul_I_re _

omit hn in
theorem zt_im : (zt n).im = Real.sin (ph n) := by unfold zt; exact Complex.exp_ofReal_mul_I_im _

omit hn in
theorem zt_norm : ‖zt n‖ = 1 := by unfold zt; exact Complex.norm_exp_ofReal_mul_I _

omit hn in
theorem zt_ne : zt n ≠ 0 := Complex.exp_ne_zero _

theorem zt_pow : zt n ^ n = I := by
  unfold zt
  rw [← Complex.exp_nat_mul]
  have : (n : ℂ) * (ph n * I) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    rw [← n_ph hn]; push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

omit hn in
theorem zt_zpow (j : ℤ) : zt n ^ j = Complex.exp ((j * ph n : ℝ) * I) := by
  unfold zt; rw [← Complex.exp_int_mul]; push_cast; congr 1; ring

omit hn in
theorem zp_norm (j : ℤ) : ‖zt n ^ j‖ = 1 := by rw [norm_zpow, zt_norm, one_zpow]

omit hn in
theorem zp_ne (j : ℤ) : zt n ^ j ≠ 0 := zpow_ne_zero _ zt_ne

omit hn in
theorem comb_re (a b : ℝ) : ((a : ℂ) + b * zt n).re = a + b * Real.cos (ph n) := by simp [zt_re]

omit hn in
theorem comb_im (a b : ℝ) : ((a : ℂ) + b * zt n).im = b * Real.sin (ph n) := by simp [zt_im]

theorem comb_inj {a b a' b' : ℝ} (h : (a : ℂ) + b * zt n = a' + b' * zt n) : a = a' ∧ b = b' := by
  have h1 := congrArg Complex.im h
  rw [comb_im, comb_im] at h1
  have h2 := mul_right_cancel₀ (sin_pos hn).ne' h1
  have h3 := congrArg Complex.re h
  rw [comb_re, comb_re, h2] at h3
  exact ⟨by linarith, h2⟩

theorem comb_all (z : ℂ) : z = ((z.re - z.im * Real.cos (ph n) / Real.sin (ph n) : ℝ) : ℂ) + ((z.im / Real.sin (ph n) : ℝ) : ℂ) * zt n := by
  have := (sin_pos hn).ne'
  apply Complex.ext
  · rw [comb_re]; field_simp; ring
  · rw [comb_im]; field_simp

theorem Sc_iff (z : ℂ) : z ∈ Sc n ↔ 0 ≤ z.re - z.im * Real.cos (ph n) / Real.sin (ph n) ∧ 0 ≤ z.im := by
  have hs := sin_pos hn
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [comb_re, comb_im]
    refine ⟨?_, by positivity⟩
    have : a + b * Real.cos (ph n) - b * Real.sin (ph n) * Real.cos (ph n) / Real.sin (ph n) = a := by field_simp; ring
    rw [this]; exact ha
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, h1, div_nonneg h2 hs.le, comb_all hn z⟩

theorem Sc_closed : IsClosed (Sc n) := by
  have : Sc n = {z : ℂ | 0 ≤ z.re - z.im * Real.cos (ph n) / Real.sin (ph n)} ∩ {z : ℂ | 0 ≤ z.im} := by ext z; exact Sc_iff hn z
  rw [this]
  refine (isClosed_le continuous_const ?_).inter (isClosed_le continuous_const Complex.continuous_im)
  exact Complex.continuous_re.sub ((Complex.continuous_im.mul_const _).div_const _)

/-- polar form of the points of the sector -/
theorem Sc_pol {r θ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ θ) (h1 : θ ≤ ph n) : (r : ℂ) * Complex.exp (θ * I) ∈ Sc n := by
  have hs := sin_pos hn
  have hp := ph_le hn
  have e1 : ((r : ℂ) * Complex.exp (θ * I)).re = r * Real.cos θ := by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have e2 : ((r : ℂ) * Complex.exp (θ * I)).im = r * Real.sin θ := by rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [Sc_iff hn, e1, e2]
  refine ⟨?_, mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))⟩
  have h3 : 0 ≤ Real.sin (ph n - θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at h3
  have : r * Real.cos θ - r * Real.sin θ * Real.cos (ph n) / Real.sin (ph n) = r * (Real.sin (ph n) * Real.cos θ - Real.cos (ph n) * Real.sin θ) / Real.sin (ph n) := by field_simp
  rw [this]; positivity

theorem Sc_arg {z : ℂ} (hz : z ∈ Sc n) : 0 ≤ arg z ∧ arg z ≤ ph n := by
  by_cases h0 : z = 0
  · subst h0; rw [Complex.arg_zero]; exact ⟨le_rfl, (ph_pos hn).le⟩
  have hs := sin_pos hn
  have hp := ph_le hn
  obtain ⟨h1, h2⟩ := (Sc_iff hn z).1 hz
  have h3 := Complex.arg_nonneg_iff.2 h2
  refine ⟨h3, ?_⟩
  by_contra hlt
  push Not at hlt
  have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h4 : 0 < Real.sin (arg z - ph n) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Complex.arg_le_pi z, ph_pos hn])
  rw [Real.sin_sub] at h4
  have e1 : z.re = ‖z‖ * Real.cos (arg z) := (Complex.norm_mul_cos_arg z).symm
  have e2 : z.im = ‖z‖ * Real.sin (arg z) := (Complex.norm_mul_sin_arg z).symm
  rw [e1, e2] at h1
  have : ‖z‖ * Real.cos (arg z) - ‖z‖ * Real.sin (arg z) * Real.cos (ph n) / Real.sin (ph n) = -(‖z‖ * (Real.sin (arg z) * Real.cos (ph n) - Real.cos (arg z) * Real.sin (ph n)) / Real.sin (ph n)) := by field_simp; ring
  rw [this] at h1
  have : 0 < ‖z‖ * (Real.sin (arg z) * Real.cos (ph n) - Real.cos (arg z) * Real.sin (ph n)) / Real.sin (ph n) := by positivity
  linarith

/-- two points of the sector that differ by a power of `ζ` -/
theorem key {a b : ℂ} (ha : a ∈ Sc n) (hb : b ∈ Sc n) (h0 : a ≠ 0) {j : ℤ} (h : zt n ^ j * a = b) :
    zt n ^ j = 1 ∨ (zt n ^ j = zt n ∧ ∃ r : ℝ, 0 < r ∧ a = r ∧ b = r * zt n) ∨ (zt n ^ j = (zt n)⁻¹ ∧ ∃ r : ℝ, 0 < r ∧ b = r ∧ a = r * zt n) := by
  have hφ := ph_pos hn
  have hnn := n_ph hn
  have hab : ‖b‖ = ‖a‖ := by rw [← h, norm_mul, zp_norm, one_mul]
  have hr : 0 < ‖a‖ := norm_pos_iff.2 h0
  have ea := Complex.norm_mul_exp_arg_mul_I a
  have eb := Complex.norm_mul_exp_arg_mul_I b
  rw [hab] at eb
  obtain ⟨a1, a2⟩ := Sc_arg hn ha
  obtain ⟨b1, b2⟩ := Sc_arg hn hb
  have h1 : Complex.exp (((j * ph n + arg a : ℝ) : ℂ) * I) = Complex.exp ((arg b : ℂ) * I) := by
    have h2 : (‖a‖ : ℂ) * Complex.exp (((j * ph n + arg a : ℝ) : ℂ) * I) = ‖a‖ * Complex.exp ((arg b : ℂ) * I) := by
      rw [eb, ← h, zt_zpow]; conv_rhs => rw [← ea]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') h2
  obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hN' : j * ph n + arg a = arg b + N * (2 * Real.pi) := by
    have h3 : ((j * ph n + arg a : ℝ) : ℂ) * I = ((arg b + N * (2 * Real.pi) : ℝ) : ℂ) * I := by rw [hN]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
  have h4 : ((j - N * (4 * n) : ℤ) : ℝ) * ph n = arg b - arg a := by push_cast; linear_combination hN' - 4 * (N : ℝ) * hnn
  have hz : zt n ^ j = zt n ^ (j - N * (4 * n) : ℤ) := by
    have h5 : zt n ^ (4 * n : ℤ) = 1 := by
      have : (4 * n : ℤ) = ((n * 4 : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_natCast, pow_mul, zt_pow hn, Complex.I_pow_four]
    rw [zpow_sub₀ zt_ne, mul_comm N, zpow_mul, h5, one_zpow, div_one]
  rw [hz]
  set i := j - N * (4 * n) with hi
  have i1 : i < 2 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
    nlinarith
  have i2 : -2 < i := by
    by_contra h; push Not at h
    have : (i : ℝ) ≤ -2 := by exact_mod_cast h
    nlinarith
  have i3 : i = 0 ∨ i = 1 ∨ i = -1 := by omega
  rcases i3 with e | e | e
  · left; rw [e, zpow_zero]
  · right; left
    rw [e] at h4 ⊢; push_cast at h4
    have c1 : arg a = 0 := by linarith
    have c2 : arg b = ph n := by linarith
    refine ⟨zpow_one _, ‖a‖, hr, ?_, ?_⟩
    · conv_lhs => rw [← ea, c1]
      simp
    · conv_lhs => rw [← eb, c2]
      rfl
  · right; right
    rw [e] at h4 ⊢; push_cast at h4
    have c1 : arg b = 0 := by linarith
    have c2 : arg a = ph n := by linarith
    refine ⟨zpow_neg_one _, ‖a‖, hr, ?_, ?_⟩
    · conv_lhs => rw [← eb, c1]
      simp
    · conv_lhs => rw [← ea, c2]
      rfl

/-- each number is a power of `ζ` times a point of the sector -/
theorem cov (z : ℂ) : ∃ j : ℤ, ∃ s ∈ Sc n, z = zt n ^ j * s := by
  have hφ := ph_pos hn
  refine ⟨⌊arg z / ph n⌋, ‖z‖ * Complex.exp (((arg z - ⌊arg z / ph n⌋ * ph n : ℝ) : ℂ) * I), Sc_pol hn (norm_nonneg _) ?_ ?_, ?_⟩
  · have := Int.floor_le (arg z / ph n); rw [le_div_iff₀ hφ] at this; linarith
  · have := Int.lt_floor_add_one (arg z / ph n); rw [div_lt_iff₀ hφ] at this; nlinarith
  · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [zt_zpow, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

omit hn in
theorem pl_real (t : ℝ) : pl n (t : ℂ) = t := by unfold pl; simp

omit hn in
theorem pl_I (t : ℝ) : pl n ((t : ℂ) * I) = t * zt n := by unfold pl; simp

theorem pl_inj {q q' : ℂ} (h : pl n q = pl n q') : q = q' := by
  obtain ⟨h1, h2⟩ := comb_inj hn h
  exact Complex.ext h1 h2

omit hn in
theorem fs_real (t : ℝ) : fs n (t : ℂ) = ((t ^ n : ℝ) : ℂ) := by unfold fs; rw [← Complex.ofReal_pow, pl_real]

theorem fs_zt (t : ℝ) : fs n ((t : ℂ) * zt n) = ((t ^ n : ℝ) : ℂ) * zt n := by
  unfold fs; rw [mul_pow, zt_pow hn, ← Complex.ofReal_pow, pl_I]

/-- `s^n` is in the first quadrant -/
theorem pow_arg {s : ℂ} (hs : s ∈ Sc n) (h0 : s ≠ 0) : arg (s ^ n) = n * arg s := by
  obtain ⟨a1, a2⟩ := Sc_arg hn hs
  have hnn := n_ph hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : s ^ n = ((‖s‖ ^ n : ℝ) : ℂ) * (Complex.cos ((n * arg s : ℝ) : ℂ) + Complex.sin ((n * arg s : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I s]
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_mul_I]; push_cast; congr 2; ring
  rw [h1]
  refine Complex.arg_mul_cos_add_sin_mul_I (pow_pos (norm_pos_iff.2 h0) n) ⟨?_, ?_⟩
  · have : 0 ≤ (n : ℝ) * arg s := by positivity
    linarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

theorem pow_quad {s : ℂ} (hs : s ∈ Sc n) : 0 ≤ (s ^ n).re ∧ 0 ≤ (s ^ n).im := by
  by_cases h0 : s = 0
  · subst h0; rw [zero_pow (by omega)]; exact ⟨le_rfl, le_rfl⟩
  have h1 := pow_arg hn hs h0
  obtain ⟨a1, a2⟩ := Sc_arg hn hs
  have hnn := n_ph hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 ≤ arg (s ^ n) := by rw [h1]; positivity
  refine ⟨?_, Complex.arg_nonneg_iff.1 h2⟩
  rw [← Complex.abs_arg_le_pi_div_two_iff, abs_of_nonneg h2, h1]; nlinarith

theorem fs_mem {s : ℂ} (hs : s ∈ Sc n) : fs n s ∈ Sc n := ⟨_, _, (pow_quad hn hs).1, (pow_quad hn hs).2, rfl⟩

theorem fs_norm {s : ℂ} (hs : s ∈ Sc n) : ‖s‖ ^ n ≤ ‖fs n s‖ := by
  obtain ⟨h1, h2⟩ := pow_quad hn hs
  rw [← norm_pow]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  unfold fs pl
  rw [comb_re, comb_im]
  have := cos_nn hn
  have h3 := Real.sin_sq_add_cos_sq (ph n)
  have h4 : 0 ≤ (s ^ n).re * ((s ^ n).im * Real.cos (ph n)) := by positivity
  nlinarith

theorem fs_ne {s : ℂ} (hs : s ∈ Sc n) (h0 : s ≠ 0) : fs n s ≠ 0 := by
  have h1 := fs_norm hn hs
  have h2 : 0 < ‖s‖ ^ n := pow_pos (norm_pos_iff.2 h0) n
  exact norm_pos_iff.1 (h2.trans_le h1)

theorem fs_zero : fs n 0 = 0 := by unfold fs pl; rw [zero_pow (by omega)]; simp

theorem fs_inj {s s' : ℂ} (hs : s ∈ Sc n) (hs' : s' ∈ Sc n) (h : fs n s = fs n s') : s = s' := by
  by_cases h0 : s = 0
  · subst h0
    by_contra hne
    exact fs_ne hn hs' (Ne.symm hne) (by rw [← h, fs_zero hn])
  have h0' : s' ≠ 0 := by rintro rfl; exact fs_ne hn hs h0 (by rw [h, fs_zero hn])
  have h1 : s ^ n = s' ^ n := pl_inj hn h
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2 : arg s = arg s' := by
    have := congrArg arg h1
    rw [pow_arg hn hs h0, pow_arg hn hs' h0'] at this
    exact mul_left_cancel₀ hn0 this
  have h3 : ‖s‖ = ‖s'‖ := by
    have := congrArg norm h1
    rw [norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).1 this
  exact Complex.ext_norm_arg h3 h2

theorem fs_surj {b : ℂ} (hb : b ∈ Sc n) : ∃ s ∈ Sc n, fs n s = b := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hb
  have hφ := ph_pos hn
  have hnn := n_ph hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let q : ℂ := ⟨x, y⟩
  have q0 : 0 ≤ arg q := Complex.arg_nonneg_iff.2 hy
  have q1 : arg q ≤ Real.pi / 2 := (le_abs_self _).trans (Complex.abs_arg_le_pi_div_two_iff.2 hx)
  refine ⟨((‖q‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (((arg q / n : ℝ) : ℂ) * I), Sc_pol hn (Real.rpow_nonneg (norm_nonneg _) _) (by positivity) ?_, ?_⟩
  · rw [div_le_iff₀ hn0]; linarith
  · have h1 : (((‖q‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (((arg q / n : ℝ) : ℂ) * I)) ^ n = q := by
      rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega), ← Complex.exp_nat_mul]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I q]
      have hc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      congr 2; push_cast; rw [← mul_assoc, mul_div_cancel₀ _ hc]
    unfold fs; rw [h1]; rfl

theorem wd {s s' : ℂ} (hs : s ∈ Sc n) (hs' : s' ∈ Sc n) {j j' : ℤ} (h : zt n ^ j * s = zt n ^ j' * s') : zt n ^ j * fs n s = zt n ^ j' * fs n s' := by
  by_cases h0 : s = 0
  · subst h0
    rw [mul_zero] at h
    have : s' = 0 := (mul_eq_zero.1 h.symm).resolve_left (zp_ne j')
    rw [this, fs_zero hn, mul_zero, mul_zero]
  have h1 : zt n ^ (j - j') * s = s' := by
    rw [zpow_sub₀ zt_ne, div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ (zp_ne j')]
  suffices h2 : zt n ^ (j - j') * fs n s = fs n s' by
    rw [← h2, ← mul_assoc, ← zpow_add₀ zt_ne]; congr 2; ring
  rcases key hn hs hs' h0 h1 with e | ⟨e, r, hr, rfl, rfl⟩ | ⟨e, r, hr, rfl, rfl⟩
  · rw [e, one_mul] at h1 ⊢; rw [h1]
  · rw [e, fs_real, fs_zt hn]; ring
  · rw [e, fs_real, fs_zt hn, mul_comm, mul_assoc, mul_inv_cancel₀ zt_ne, mul_one]

theorem wi {s s' : ℂ} (hs : s ∈ Sc n) (hs' : s' ∈ Sc n) {j j' : ℤ} (h : zt n ^ j * fs n s = zt n ^ j' * fs n s') : zt n ^ j * s = zt n ^ j' * s' := by
  by_cases h0 : s = 0
  · subst h0
    rw [fs_zero hn, mul_zero] at h
    have h1 : fs n s' = 0 := (mul_eq_zero.1 h.symm).resolve_left (zp_ne j')
    have : s' = 0 := by by_contra h2; exact fs_ne hn hs' h2 h1
    rw [this, mul_zero, mul_zero]
  have h1 : zt n ^ (j - j') * fs n s = fs n s' := by
    rw [zpow_sub₀ zt_ne, div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ (zp_ne j')]
  have root : ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ t ^ n = r := fun r hr => ⟨r ^ ((n : ℝ)⁻¹), Real.rpow_nonneg hr.le _, Real.rpow_inv_natCast_pow hr.le (by omega)⟩
  have m1 : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ Sc n := fun t ht => ⟨t, 0, ht, le_rfl, by simp⟩
  have m2 : ∀ t : ℝ, 0 ≤ t → (t : ℂ) * zt n ∈ Sc n := fun t ht => ⟨0, t, le_rfl, ht, by simp⟩
  suffices h2 : zt n ^ (j - j') * s = s' by
    rw [← h2, ← mul_assoc, ← zpow_add₀ zt_ne]; congr 2; ring
  rcases key hn (fs_mem hn hs) (fs_mem hn hs') (fs_ne hn hs h0) h1 with e | ⟨e, r, hr, e1, e2⟩ | ⟨e, r, hr, e1, e2⟩
  · rw [e, one_mul] at h1 ⊢; exact fs_inj hn hs hs' h1
  · obtain ⟨t, ht, rfl⟩ := root r hr
    rw [← fs_real] at e1
    rw [← fs_zt hn] at e2
    rw [fs_inj hn hs (m1 t ht) e1, fs_inj hn hs' (m2 t ht) e2, e, mul_comm]
  · obtain ⟨t, ht, rfl⟩ := root r hr
    rw [← fs_real] at e1
    rw [← fs_zt hn] at e2
    rw [fs_inj hn hs' (m1 t ht) e1, fs_inj hn hs (m2 t ht) e2, e, mul_comm, mul_assoc, mul_inv_cancel₀ zt_ne, mul_one]

omit hn in
open Classical in
/-- **the map**: `Φ(ζ^j s) = ζ^j f(s)` for `s` in the sector -/
noncomputable def Ph (n : ℕ) (z : ℂ) : ℂ := if h : ∃ j : ℤ, ∃ s ∈ Sc n, z = zt n ^ j * s then zt n ^ h.choose * fs n h.choose_spec.choose else 0

theorem Ph_eq (j : ℤ) {s : ℂ} (hs : s ∈ Sc n) : Ph n (zt n ^ j * s) = zt n ^ j * fs n s := by
  have h : ∃ j' : ℤ, ∃ s' ∈ Sc n, zt n ^ j * s = zt n ^ j' * s' := ⟨j, s, hs, rfl⟩
  unfold Ph; rw [dif_pos h]
  exact (wd hn hs h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2).symm

theorem Ph_bij : Function.Bijective (Ph n) := by
  constructor
  · intro z z' h
    obtain ⟨j, s, hs, rfl⟩ := cov hn z
    obtain ⟨j', s', hs', rfl⟩ := cov hn z'
    rw [Ph_eq hn j hs, Ph_eq hn j' hs'] at h
    exact wi hn hs hs' h
  · intro w
    obtain ⟨j, b, hb, rfl⟩ := cov hn w
    obtain ⟨s, hs, rfl⟩ := fs_surj hn hb
    exact ⟨_, Ph_eq hn j hs⟩

theorem fs_cont : Continuous (fs n) := by
  unfold fs pl
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_pow n))).add ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_pow n))).mul_const _)

theorem Ph_cont : Continuous (Ph n) := by
  let F : Fin (4 * n) → Set ℂ := fun i => {z | (zt n ^ (i : ℕ))⁻¹ * z ∈ Sc n}
  have h4 : zt n ^ (4 * n) = 1 := by rw [mul_comm, pow_mul, zt_pow hn, Complex.I_pow_four]
  refine (locallyFinite_of_finite F).continuous ?_ (fun i => (Sc_closed hn).preimage (continuous_const.mul continuous_id)) fun i => ?_
  · refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ?_
    obtain ⟨j, s, hs, rfl⟩ := cov hn z
    have hN : (0 : ℤ) < (4 * n : ℕ) := by exact_mod_cast (by omega : 0 < 4 * n)
    refine ⟨⟨(j % (4 * n : ℕ)).toNat, by have := Int.emod_lt_of_pos j hN; omega⟩, ?_⟩
    show (zt n ^ (j % (4 * n : ℕ)).toNat)⁻¹ * (zt n ^ j * s) ∈ Sc n
    have h5 : zt n ^ j = zt n ^ (j % (4 * n : ℕ)).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')]
      conv_lhs => rw [← Int.emod_add_mul_ediv j (4 * n : ℕ)]
      rw [zpow_add₀ zt_ne, zpow_mul, zpow_natCast, h4, one_zpow, mul_one]
    rw [h5, inv_mul_cancel_left₀ (pow_ne_zero _ zt_ne)]; exact hs
  · have h5 : Continuous fun z => zt n ^ (i : ℕ) * fs n ((zt n ^ (i : ℕ))⁻¹ * z) := continuous_const.mul ((fs_cont hn).comp (continuous_const.mul continuous_id))
    refine h5.continuousOn.congr fun z hz => ?_
    have h6 := Ph_eq hn (i : ℕ) hz
    rw [zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ zt_ne)] at h6
    exact h6

theorem Ph_norm (z : ℂ) : ‖z‖ ^ n ≤ ‖Ph n z‖ := by
  obtain ⟨j, s, hs, rfl⟩ := cov hn z
  rw [Ph_eq hn j hs, norm_mul, norm_mul, zp_norm, one_mul, one_mul]; exact fs_norm hn hs

/-- the map is a homeomorphism of the plane -/
theorem Ph_homeo : ∃ H : ℂ ≃ₜ ℂ, ∀ z, H z = Ph n z := by
  have h1 : Tendsto (Ph n) (cocompact ℂ) (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    refine tendsto_atTop_mono (fun z => ?_) ((tendsto_pow_atTop (by omega : n ≠ 0)).comp (tendsto_norm_cocompact_atTop (E := ℂ)))
    rw [dist_zero_right]; exact Ph_norm hn z
  have h2 : IsProperMap (Ph n) := isProperMap_iff_tendsto_cocompact.2 ⟨Ph_cont hn, h1⟩
  exact ⟨(Equiv.ofBijective _ (Ph_bij hn)).toHomeomorphOfContinuousClosed (Ph_cont hn) h2.isClosedMap, fun z => rfl⟩

theorem Ph_zero : Ph n 0 = 0 := by
  have h := Ph_eq hn 0 (s := 0) ⟨0, 0, le_rfl, le_rfl, by simp⟩
  rw [mul_zero, fs_zero hn, mul_zero] at h; exact h

theorem Ph_rot (j : ℤ) (z : ℂ) : Ph n (zt n ^ j * z) = zt n ^ j * Ph n z := by
  obtain ⟨i, s, hs, rfl⟩ := cov hn z
  rw [← mul_assoc, ← zpow_add₀ zt_ne, Ph_eq hn _ hs, Ph_eq hn _ hs, ← mul_assoc, ← zpow_add₀ zt_ne]

theorem zt_neg : zt n ^ (2 * n : ℤ) = -1 := by
  have : (2 * n : ℤ) = ((n * 2 : ℕ) : ℤ) := by push_cast; ring
  rw [this, zpow_natCast, pow_mul, zt_pow hn, Complex.I_sq]

theorem Ph_neg (z : ℂ) : Ph n (-z) = -Ph n z := by
  have := Ph_rot hn (2 * n : ℤ) z
  rwa [zt_neg hn, neg_one_mul, neg_one_mul] at this

omit hn in
theorem conj_zt : (starRingEnd ℂ) (zt n) = (zt n)⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, zt_norm]; simp

theorem Ph_conj (z : ℂ) : Ph n ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Ph n z) := by
  obtain ⟨j, s, hs, rfl⟩ := cov hn z
  have hc : ∀ a b : ℝ, (starRingEnd ℂ) ((a : ℂ) + b * zt n) = zt n ^ (-1 : ℤ) * (b + a * zt n) := fun a b => by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_zt, zpow_neg_one, mul_add, mul_left_comm, inv_mul_cancel₀ zt_ne]; ring
  have h1 : zt n * (starRingEnd ℂ) s ∈ Sc n := by
    obtain ⟨a, b, ha, hb, rfl⟩ := hs
    refine ⟨b, a, hb, ha, ?_⟩
    rw [hc, zpow_neg_one, mul_inv_cancel_left₀ zt_ne]
  have h2 : fs n (zt n * (starRingEnd ℂ) s) = zt n * (starRingEnd ℂ) (fs n s) := by
    unfold fs pl
    rw [hc, zpow_neg_one, mul_inv_cancel_left₀ zt_ne, mul_pow, zt_pow hn, show ((starRingEnd ℂ) s) ^ n = (starRingEnd ℂ) (s ^ n) from (map_pow _ _ _).symm]
    generalize s ^ n = q
    simp
  have h3 : (starRingEnd ℂ) (zt n ^ j * s) = zt n ^ (-j - 1) * (zt n * (starRingEnd ℂ) s) := by
    rw [map_mul, map_zpow₀, conj_zt, ← mul_assoc, ← zpow_add_one₀ zt_ne]; congr 1; rw [inv_zpow', sub_add_cancel]
  rw [h3, Ph_eq hn _ h1, h2, Ph_eq hn _ hs, map_mul, map_zpow₀, conj_zt, ← mul_assoc, ← zpow_add_one₀ zt_ne]; congr 1; rw [inv_zpow', sub_add_cancel]

/-- the positive half line -/
theorem Ph_real (z : ℂ) : (z.im = 0 ∧ 0 < z.re) ↔ ((Ph n z).im = 0 ∧ 0 < (Ph n z).re) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Ph n (t : ℂ) = ((t ^ n : ℝ) : ℂ) := fun t ht => by
    have := Ph_eq hn 0 (s := (t : ℂ)) ⟨t, 0, ht, le_rfl, by simp⟩
    rwa [zpow_zero, one_mul, one_mul, fs_real] at this
  constructor
  · rintro ⟨h2, h3⟩
    have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h2
    rw [this, h1 _ h3.le]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact pow_pos h3 n⟩
  · rintro ⟨h2, h3⟩
    set r := (Ph n z).re with hr
    have h4 : Ph n z = ((r : ℝ) : ℂ) := Complex.ext rfl h2
    have h5 : 0 < r ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos h3 _
    have h6 : z = ((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) := (Ph_bij hn).1 (by rw [h4, h1 _ h5.le, Real.rpow_inv_natCast_pow h3.le (by omega)])
    rw [h6]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact h5⟩

/-- **the flat coordinate**: if `Φ(z) = κ ζ^j (λ + μ ζ^(±1))` with `κ > 0`, `λ, μ ≥ 0`, then `(z / ζ^j)^n = κ (λ ± iμ)` -/
theorem Ph_flat {z : ℂ} {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : Ph n z = κ * zt n ^ j * (a + b * zt n ^ ε)) : (z / zt n ^ j) ^ n = κ * (a + ε * b * I) := by
  have up : ∀ (i : ℤ) (c d : ℝ), 0 ≤ c → 0 ≤ d → Ph n z = zt n ^ i * (c + d * zt n) → (z / zt n ^ i) ^ n = c + d * I := fun i c d hc hd e => by
    obtain ⟨s, hs, h1⟩ := fs_surj hn (b := c + d * zt n) ⟨c, d, hc, hd, rfl⟩
    have h2 : z = zt n ^ i * s := (Ph_bij hn).1 (by rw [e, Ph_eq hn i hs, h1])
    have h3 : pl n (s ^ n) = pl n ((c : ℂ) + d * I) := by
      refine h1.trans ?_
      unfold pl; simp
    rw [h2, mul_div_cancel_left₀ _ (zp_ne i)]; exact pl_inj hn h3
  rcases hε with rfl | rfl
  · rw [up j (κ * a) (κ * b) (by positivity) (by positivity) (by rw [h, zpow_one]; push_cast; ring)]; push_cast; ring
  · have h1 := up (j - 1) (κ * b) (κ * a) (by positivity) (by positivity) (by
      rw [h, zpow_neg_one, zpow_sub_one₀ zt_ne]; push_cast
      have := zt_ne (n := n)
      field_simp; ring)
    have h2 : z / zt n ^ (j - 1) = zt n * (z / zt n ^ j) := by rw [zpow_sub_one₀ zt_ne]; have := zt_ne (n := n); have := zp_ne (n := n) j; field_simp
    rw [h2, mul_pow, zt_pow hn] at h1
    have h3 := congrArg (fun x => -I * x) h1
    simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h3
    rw [h3]; push_cast; linear_combination (-(κ : ℂ) * a) * Complex.I_sq

end Cpx

end RANKONE

namespace RANKONE

section Fan

open Complex F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP HOLM

open VIII11M (bk Lp SL Wn IsPC IsCl Fct Linked Enu IsG rr rv cl sg sg_ne lif)

open FUSSPL (IsPl dv lv sgv shk Fw)

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ} {st : B → B} {b : B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

/-- the complex coordinate of a pair (real part, imaginary part) -/
noncomputable def co (b : B) (p : V × V) : ℂ := (p.1 b : ℂ) + (p.2 b : ℂ) * I

theorem co_add (p q : V × V) : co b (p + q) = co b p + co b q := by unfold co; simp; ring

theorem co_smul (r : ℝ) (p : V × V) : co b (r • p) = r * co b p := by unfold co; simp; ring

theorem co_rot (θ : ℝ) (p : V × V) : co b (ROTCM.rotL B θ p) = Complex.exp (θ * I) * co b p := by
  rw [ROTCM.rotL_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold co; simp
  linear_combination (-(Complex.sin θ * p.2 b) : ℂ) * Complex.I_sq

theorem vc_co (e : VC cs) (i : B) : vc cs e i = co i ((toVC cs).symm e) := rfl

variable (hs : ∀ i : B, i = b)

include hs

theorem bonds : ∀ i j, i ≠ j → M i j = 2 := fun i j h => absurd ((hs i).trans (hs j).symm) h

omit [DecidableEq B] [Fintype B] in
theorem irr : IsIrreducible M := ⟨⟨b⟩, { preconnected := fun i j => by rw [hs i, hs j], nonempty := ⟨b⟩ }⟩

omit [DecidableEq B] [Fintype B] in
theorem ext1 {u v : V} (h : u b = v b) : u = v := Finsupp.ext fun i => by rw [hs i]; exact h

omit [DecidableEq B] in
theorem ip1 (u v : V) : VIII11M.ip M u v = 2 * (u b * v b) := by
  classical
  have hu : u = u b • simpleRoot b := ext1 hs (by simp [simpleRoot])
  rw [VIII11M.ip_gf, hu, map_smul, LinearMap.smul_apply, HOLA1.form_simple (bonds hs)]
  simp [simpleRoot]

theorem gg_neg (v : V) : ρ cs (χ.prod false * χ.prod true) v = -v := by
  refine ext1 hs ?_
  obtain ⟨e0, -, h0⟩ := HOLA1.signs cs (bonds hs) (χ.prod false)
  obtain ⟨e1, -, h1⟩ := HOLA1.signs cs (bonds hs) (χ.prod true)
  have h := congrArg (fun u : V => u b) (HOLA1.cox cs χ (bonds hs) v)
  rw [mul_ap, h1, h0] at h
  rw [mul_ap, h0, h1, ← h]; ring

theorem ord2 : χ.order = 2 := HOLA1.order_two cs χ (bonds hs) b

theorem lv2 (t : ℤ) (i : B) : lv χ (t + 2, i) = -lv χ (t, i) := by
  rw [VIII11M.lv_plus (irr hs) χ (t, i), gg_neg χ hs]

theorem dv1 {a : ℤ × B} (ha : IsPl χ a) : dv χ a = (2 : ℝ) • lv χ a := by
  rw [VIII11M.dl (irr hs) χ ha, gg_neg χ hs, two_smul, sub_neg_eq_add]

theorem lv_ne {a : ℤ × B} (ha : IsPl χ a) : lv χ a b ≠ 0 := by
  intro h
  have h1 := VIII11M.e1 (irr hs) χ (rfl : a.1 = a.1)
  rw [if_pos rfl] at h1
  unfold bk at h1
  rw [ip1 hs, h, mul_zero, mul_zero] at h1
  exact zero_ne_one h1

theorem bk_ne {a a' : ℤ × B} (ha : IsPl χ a) (ha' : IsPl χ a') : bk χ a a' ≠ 0 := by
  unfold bk
  rw [ip1 hs, dv1 χ hs ha, Finsupp.smul_apply, smul_eq_mul]
  have h1 := lv_ne χ hs ha
  have h2 := lv_ne χ hs ha'
  positivity

/-- **the coordinates of the star of a facet in rank one** -/
theorem flat_one (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {A : Set (Set ((ℤ × B) × V))} {x : B → ℤ × B}
    (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ k : ℤ, ∀ z w, FlatCo cs χ st m C y A x z w →
      ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ vc cs z b = κ * zt (m + 1) ^ k * (a + c * zt (m + 1) ^ ε) ∧ w b = a + ε * c * I := by
  have hM := irr (M := M) hs
  have hn : 1 ≤ m + 1 := by omega
  have hsum : ∀ {E : Type} [AddCommMonoid E] (F : B → E), ∑ i, F i = F b := fun F =>
    Finset.sum_eq_single b (fun j _ hj => absurd (hs j) hj) fun h => absurd (Finset.mem_univ _) h
  have hrot : ∀ (β : Bool) (p : ℤ × B) (v : V), co b (rr χ m β (p, v)) = zt (m + 1) ^ (m * p.1 + if β then 1 else 0 : ℤ) * (v b : ℂ) := fun β p v => by
    unfold VIII11M.rr
    rw [co_rot, zt_zpow]
    have e : Real.pi * ((m : ℝ) * (p.1 : ℝ) + if β then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = ((m * p.1 + if β then 1 else 0 : ℤ) : ℝ) * ph (m + 1) := by
      rw [ord2 χ hs]; unfold ph; cases β <;> (push_cast; field_simp)
    dsimp only
    rw [e]; unfold co; simp
  have yne : ∀ a ∈ C, y a b ≠ 0 := fun a ha => by
    have h1 := hA.el a.1 a ((VIII11M.mem_Wn χ).2 ⟨ha, le_rfl, by have := VIII11M.L_pos hM χ (m := m); linarith⟩)
    obtain ⟨e, he, h2⟩ := HOLA1.signs cs (bonds hs) (f a.1)
    rw [h1, h2]
    refine mul_ne_zero ?_ (lv_ne χ hs (hA.clu.1.pl a ha))
    rcases he b with h | h <;> rw [h] <;> norm_num
  have hx0 := hx.1 b
  obtain ⟨k, hk⟩ : ∃ k : ℤ, co b (rr χ m false (x b, y (x b))) = ((|y (x b) b| : ℝ) : ℂ) * zt (m + 1) ^ k := by
    rw [hrot]; simp only [Bool.false_eq_true, if_false, add_zero]
    rcases lt_or_gt_of_ne (yne _ hx0) with h | h
    · refine ⟨m * (x b).1 + 2 * (m + 1 : ℕ), ?_⟩
      rw [abs_of_neg h, zpow_add₀ zt_ne, zt_neg hn]; simp [mul_comm]
    · refine ⟨m * (x b).1, ?_⟩
      rw [abs_of_pos h]; simp [mul_comm]
  refine ⟨|y (x b) b|, abs_pos.2 (yne _ hx0), k, ?_⟩
  rintro z w ⟨D, y', f', A', x', G, lam, mu, hA', hL, hx', hG, hl, hmu, hz, hw⟩
  have hb := hx'.1 b
  set b' := x' b with hb'
  have hwin := VIII11M.lif_win hM χ (st := st) (m := m) (b'.1 - Lp χ m + 1) (x b)
  have ha' := VIII11M.lif_mem hM χ (st := st) hA.clu.1 (b'.1 - Lp χ m + 1) hx0
  set a' := lif χ st m (b'.1 - Lp χ m + 1) (x b) with ha
  have haC : a' ∈ C := ((VIII11M.mem_Wn χ).1 ha').1
  have hyb : y' b' = G a' b' • y a' := by
    rw [VIII11M.G_vec hM χ hm hst hA hA' hL hG hb, VIII11M.sum_Wn hM χ hst hA.clu.1 hx, hsum]
  have hd0 : 0 ≤ b'.1 - a'.1 := by linarith [hwin.2]
  have hd1 : b'.1 - a'.1 ≤ Lp χ m - 1 := by linarith [hwin.1]
  have pa := hA.clu.1.pl _ haC
  have pb := hA'.clu.1.pl _ hb
  obtain ⟨g, g1, g2, g3⟩ := VIII11M.lk_pair hM χ hm hst hA hA' hL haC hb hd0 hd1
  have g4 : b'.1 - a'.1 ≤ 2 := by
    rcases g3 with h | h
    · rw [ord2 χ hs] at h; exact_mod_cast h
    · exact absurd h (bk_ne χ hs pa pb)
  have par : a'.1 % 2 = b'.1 % 2 := by
    unfold IsPl at pa pb
    rw [hs a'.2] at pa; rw [hs b'.2] at pb
    have h := pa.symm.trans pb
    have := decide_eq_decide.1 h
    omega
  have hray : zt (m + 1) ^ (m * a'.1 : ℤ) * (y a' b : ℂ) = ((|y (x b) b| : ℝ) : ℂ) * zt (m + 1) ^ k := by
    rw [← hk]
    have h1 : co b (rr χ m false (a', y a')) = co b (rr χ m false (x b, y (x b))) := by
      obtain ⟨j, hj⟩ := VIII11M.lif_SL χ (st := st) (m := m) (b'.1 - Lp χ m + 1) (x b)
      rw [ha, hj, VIII11M.tw_all hM χ hst hA.clu.1 hA.tw hx0, VIII11M.rr_sh]
    rw [← h1, hrot]; simp
  obtain ⟨ε, hε, hGe, hεr⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ G a' b' = ε ∧ zt (m + 1) ^ (m * b'.1 + 1 : ℤ) * (ε : ℂ) = zt (m + 1) ^ (m * a'.1 : ℤ) * zt (m + 1) ^ ε := by
    have h0 := yne _ haC
    have h1 := congrArg (fun u : V => u b) hyb
    rw [Finsupp.smul_apply, smul_eq_mul] at h1
    have h2 : b'.1 = a'.1 ∨ b'.1 = a'.1 + 2 := by omega
    rcases h2 with h2 | h2
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · have h3 : b' = a' := Prod.ext h2 ((hs _).trans (hs _).symm)
        have h4 : y' b' = y a' := by rw [g1, g2, h3]
        rw [h4] at h1
        push_cast
        exact mul_right_cancel₀ h0 (by linarith)
      · rw [h2, zpow_add₀ zt_ne]; simp
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · have h3 : b' = (a'.1 + 2, a'.2) := Prod.ext h2 ((hs _).trans (hs _).symm)
        have h4 : y' b' = -y a' := by rw [g1, g2, h3, lv2 χ hs, map_neg]
        rw [h4, Finsupp.neg_apply] at h1
        push_cast
        exact mul_right_cancel₀ h0 (by linarith)
      · have h5 : (m * b'.1 + 1 : ℤ) = m * a'.1 + (2 * (m + 1 : ℕ) + -1) := by rw [h2]; push_cast; ring
        rw [h5, zpow_add₀ zt_ne, zpow_add₀ zt_ne, zt_neg hn]; simp
  refine ⟨lam b, mu b, hl b, hmu b, ε, hε, ?_, ?_⟩
  · have h1 : vc cs z b = lam b * co b (rr χ m false (x b, y (x b))) + mu b * co b (rr χ m true (b', y' b')) := by
      rw [vc_co, hz, hsum, hsum, co_add, co_smul, co_smul]
      unfold VIII11M.rf
      rw [Sum.elim_inl, Sum.elim_inr, VIII11M.rv_cl, VIII11M.rv_cl]
    rw [h1, hk, hrot, hyb, Finsupp.smul_apply, smul_eq_mul, hGe]
    rw [if_pos rfl]
    push_cast
    linear_combination (mu b * y a' b : ℂ) * hεr + (mu b * zt (m + 1) ^ ε : ℂ) * hray
  · have h1 : w b = (lam b : ℂ) + ((G a' b' * mu b : ℝ) : ℂ) * I := by
      rw [hw]; unfold cx VIII11M.Gm Matrix.mulVec dotProduct
      rw [hsum]; rfl
    rw [h1, hGe]; push_cast; ring

end Fan

end RANKONE

namespace RANKONE

section Fin1

open Complex F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP HOLM

open SOLM (IsSolm)

open VIII11M (Fct Enu)

open FUSSPL (Fw)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {st : B → B} {b : B}

/-- the derivative of `z ↦ c z_b^n` -/
theorem hasP (c : ℂ) (n : ℕ) (b : B) (z : B → ℂ) : HasFDerivAt (fun z : B → ℂ => c * z b ^ (n + 1)) ((c * ((n + 1 : ℕ) * z b ^ n)) • (ContinuousLinearMap.proj b : (B → ℂ) →L[ℂ] ℂ)) z := by
  have h1 : HasFDerivAt (fun z : B → ℂ => z b) (ContinuousLinearMap.proj b : (B → ℂ) →L[ℂ] ℂ) z := (ContinuousLinearMap.proj b : (B → ℂ) →L[ℂ] ℂ).hasFDerivAt
  refine ((h1.pow (n + 1)).const_mul c).congr_fderiv ?_
  ext w; simp; ring

theorem fdP (c : ℂ) (n : ℕ) (b : B) (z w : B → ℂ) : fderiv ℂ (fun z : B → ℂ => c * z b ^ (n + 1)) z w = c * ((n + 1 : ℕ) * z b ^ n) * w b := by
  rw [(hasP c n b z).fderiv]; simp

variable (hs : ∀ i : B, i = b)

include hs

/-- `z ↦ c z^(m+1)` is a solution of level `m` -/
theorem sol_pow (hm : 1 ≤ m) (c : ℂ) {z₀ : B → ℂ} (hz : z₀ b ≠ 0) : IsSolm cs χ m (fun z => c * z b ^ (m + 1)) z₀ := by
  have h2 := bonds (M := M) hs
  have hsum : ∀ {E : Type} [AddCommMonoid E] (F : B → E), ∑ i, F i = F b := fun F =>
    Finset.sum_eq_single b (fun j _ hj => absurd (hs j) hj) fun h => absurd (Finset.mem_univ _) h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · exact analyticAt_const.mul (((ContinuousLinearMap.proj b : (B → ℂ) →L[ℂ] ℂ).analyticAt z₀).pow _)
  · filter_upwards [(continuous_apply b).continuousAt.eventually_ne hz] with z hz'
    constructor
    · intro ξ η
      have h1 : (fun w => fderiv ℂ (fun z : B → ℂ => c * z b ^ (k + 1 + 1)) w η) = fun w : B → ℂ => (c * (k + 1 + 1 : ℕ) * η b) * w b ^ (k + 1) := by
        funext w; rw [fdP]; ring
      rw [h1, fdP, HOLA1.lbl_sum cs h2, hsum]
      have hp : IsNonneg (HOLA1.pa cs h2 b).1 := fun j => by show 0 ≤ (simpleRoot b : B →₀ ℝ) j; rw [HOLA1.sr]; split_ifs <;> norm_num
      have hn : ¬ IsNonneg (HOLA1.na cs h2 b).1 := fun h => by
        have h3 : 0 ≤ (-simpleRoot b : B →₀ ℝ) b := h b
        rw [Finsupp.neg_apply, HOLA1.sr_self] at h3; linarith
      rw [if_pos hp, if_neg hn, add_zero, fdP]
      have h4 : cv (HOLA1.pa cs h2 b).1 b = 1 := by show (((simpleRoot b : B →₀ ℝ) b : ℝ) : ℂ) = 1; rw [HOLA1.sr_self]; norm_num
      show _ = _ * (pr M (simpleRoot b) ξ * pr M (simpleRoot b) η / pr M (simpleRoot b) z * _)
      rw [HOLA1.pr_two h2, HOLA1.pr_two h2, HOLA1.pr_two h2, h4]
      push_cast; field_simp; ring
    · rw [fdP, ord2 χ hs]; push_cast; ring

end Fin1

end RANKONE
