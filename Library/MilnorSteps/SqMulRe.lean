/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorSteps.TendInfty

@[expose] public section

/-!
# Square roots with positive real part, and the tube round the disc

HAND PROOF. (1) `sq u = exp(log u / 2)` for `Re u > 0` has the square `u`, a positive real part, and `|Im| < Re`, because its square has a positive real part. So the product of two such roots has a positive real part (`sq_mul_re`). (2) Let `G(z, y) = z³ - z + ∑ y_i²`, let `nf` be the imaginary parts of `(z, y)`, and let `df = min(1, |G|)/100 - |nf|`. The closed region `Kc` is given by `-1/2 ≤ Re z ≤ 2`, `|G|/2 ≤ -Re G` and `df ≥ 0`. (3) `real_est`, `Kc_strict`: if `G ≠ 0`, the inequalities on the closed region are strict: write `Re G` and `Im G` in real and imaginary parts. As the imaginary parts are at most
`1/100`, the inequality `Re G < 0` forces `0 < Re z < 1` and `∑ (Re y_i)² ≤ 1`; then `|Im G| ≤ 5u`, where `u ≥ |nf|` is at most `|G|/100`, so `Im G` is small compared with `|G|`, so `|G|/2 < -Re G`. The steps are elementary real inequalities. So a point of `Kc` with `df > 0` is in the open region `Ko` (`Kc_open`). (4) `bf` is a branch, given by logarithms divided by `D`, that is continuous on `Kc ∩ {G ≠ 0}`, because `Re(-G) > 0` and `Re(1 - iz) > 0` there; its `D`-th power is `8i (-G)/(1 - iz)⁴` (`bf_pow`).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

namespace PLTOP

open Topology OnePoint Set Filter Complex

/-- the principal square root -/
noncomputable def sq (u : ℂ) : ℂ := exp (log u / 2)

theorem sq_sq {u : ℂ} (h : 0 < u.re) : sq u ^ 2 = u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at h
  rw [sq, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (two_ne_zero), Complex.exp_log h0]

theorem sq_re {u : ℂ} (h : 0 < u.re) : 0 < (sq u).re := by
  rw [sq, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 : (log u / 2).im = u.arg / 2 := by
    have : (log u / 2) = log u / ((2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.div_ofReal_im, Complex.log_im]
  rw [h1]
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  rw [abs_lt] at h2
  constructor <;> linarith [h2.1, h2.2, Real.pi_pos]

theorem sq_im {u : ℂ} (h : 0 < u.re) : |(sq u).im| < (sq u).re := by
  have h1 := congrArg Complex.re (sq_sq h)
  rw [pow_two, Complex.mul_re] at h1
  exact abs_lt_of_sq_lt_sq (by nlinarith) (sq_re h).le

theorem sq_cont {Z : Type} [TopologicalSpace Z] {f : Z → ℂ} (hf : Continuous f) (h : ∀ z, 0 < (f z).re) : Continuous fun z => sq (f z) :=
  Complex.continuous_exp.comp ((hf.clog fun z => Or.inl (h z)).div_const 2)

/-- the product of two square roots has positive real part -/
theorem sq_mul_re {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) : 0 < (sq u * sq v).re := by
  rw [Complex.mul_re]
  have h1 := sq_im hu
  have h2 := sq_im hv
  have h3 : (sq u).im * (sq v).im ≤ |(sq u).im| * |(sq v).im| := by rw [← abs_mul]; exact le_abs_self _
  have h4 : |(sq u).im| * |(sq v).im| < (sq u).re * (sq v).re := mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
  linarith

variable (m : ℕ)

/-- the normal space of the disc -/
abbrev Nn : Type := ℝ × EuclideanSpace ℝ (Fin m)

variable {m}

/-- the polynomial `z³ - z + Σ y²` -/
noncomputable def Gf (p : ℂ × (Fin m → ℂ)) : ℂ := p.1 ^ 3 - p.1 + ∑ i, p.2 i ^ 2

/-- the normal coordinate -/
noncomputable def nf (p : ℂ × (Fin m → ℂ)) : Nn m := (p.1.im, WithLp.toLp 2 fun i => (p.2 i).im)

/-- the tube function -/
noncomputable def df (p : ℂ × (Fin m → ℂ)) : ℝ := 1 / 100 * min 1 ‖Gf p‖ - ‖nf p‖

theorem Gf_cont : Continuous (Gf (m := m)) := by unfold Gf; fun_prop

theorem nf_cont : Continuous (nf (m := m)) := by unfold nf; fun_prop

theorem df_cont : Continuous (df (m := m)) := (continuous_const.mul (continuous_const.min Gf_cont.norm)).sub nf_cont.norm

/-- the closed region that holds the tube -/
def Kc : Set (ℂ × (Fin m → ℂ)) := {p | -(1 / 2) ≤ p.1.re ∧ p.1.re ≤ 2 ∧ 1 / 2 * ‖Gf p‖ ≤ -(Gf p).re ∧ 0 ≤ df p}

/-- the open region -/
def Ko : Set (ℂ × (Fin m → ℂ)) := {p | -(1 / 2) < p.1.re ∧ p.1.re < 2 ∧ 1 / 2 * ‖Gf p‖ < -(Gf p).re ∧ 0 < df p}

theorem Kc_closed : IsClosed (Kc (m := m)) := by
  have h1 := Gf_cont (m := m); have h2 := df_cont (m := m)
  simp only [Kc, setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem Ko_open : IsOpen (Ko (m := m)) := by
  have h1 := Gf_cont (m := m); have h2 := df_cont (m := m)
  simp only [Ko, setOf_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;> exact isOpen_lt (by fun_prop) (by fun_prop)

/-- the estimate in real numbers -/
theorem real_est {x v A B c g0 u R J : ℝ} (hx : -(1 / 2) ≤ x) (hx' : x ≤ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : c ^ 2 ≤ A * B) (hR : R = x ^ 3 - 3 * x * v ^ 2 - x + A - B)
    (hJ : J = 3 * x ^ 2 * v - v ^ 3 - v + 2 * c) (hg : g0 ^ 2 = R ^ 2 + J ^ 2) (hg0 : 0 < g0) (h1 : 1 / 2 * g0 ≤ -R) (hu : 0 < u) (hu1 : 100 * u ≤ 1) (hu2 : 100 * u ≤ g0) (hv : |v| ≤ u) (hB' : B ≤ u ^ 2) :
    0 < x ∧ x < 1 ∧ A ≤ 1 ∧ 1 / 2 * g0 < -R := by
  have hv2 : v ^ 2 ≤ u ^ 2 := by rw [← sq_abs]; gcongr
  have h2 : x ^ 3 - x + A < 0 := by
    have : 3 * x * v ^ 2 ≤ 6 * u ^ 2 := by nlinarith [sq_nonneg v]
    nlinarith
  have h3 : 0 < x := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (show 0 ≤ 1 - x ^ 2 by nlinarith)]
  have h4 : x < 1 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg h3.le (show 0 ≤ x ^ 2 - 1 by nlinarith)]
  have h5 : A ≤ 1 := by nlinarith [pow_pos h3 3]
  refine ⟨h3, h4, h5, ?_⟩
  have h6 : |c| ≤ u := by
    refine abs_le_of_sq_le_sq (hc.trans ?_) hu.le
    calc A * B ≤ 1 * u ^ 2 := by gcongr
      _ = u ^ 2 := one_mul _
  have h7 : |J| ≤ 5 * u := by
    have h8 : J = v * (3 * x ^ 2 - v ^ 2 - 1) + 2 * c := by rw [hJ]; ring
    have h9 : |3 * x ^ 2 - v ^ 2 - 1| ≤ 3 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg v]
    calc |J| ≤ |v| * |3 * x ^ 2 - v ^ 2 - 1| + 2 * |c| := by
          rw [h8]; refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ u * 3 + 2 * u := by gcongr
      _ = 5 * u := by ring
  have h10 : J ^ 2 ≤ 25 * u ^ 2 := by
    rw [← sq_abs]; calc |J| ^ 2 ≤ (5 * u) ^ 2 := by gcongr
      _ = _ := by ring
  nlinarith

theorem nn_fst (p : ℂ × (Fin m → ℂ)) : |p.1.im| ≤ ‖nf p‖ := le_max_left _ _

theorem nn_snd (p : ℂ × (Fin m → ℂ)) : ∑ i, (p.2 i).im ^ 2 ≤ ‖nf p‖ ^ 2 := by
  have h1 : ‖(nf p).2‖ ≤ ‖nf p‖ := le_max_right _ _
  have h2 : ‖(nf p).2‖ ^ 2 = ∑ i, (p.2 i).im ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [nf]
  rw [← h2]; gcongr

/-- in the closed region the strict inequalities hold -/
theorem Kc_strict {p : ℂ × (Fin m → ℂ)} (hp : p ∈ Kc) (h0 : Gf p ≠ 0) :
    0 < p.1.re ∧ p.1.re < 1 ∧ ∑ i, (p.2 i).re ^ 2 ≤ 1 ∧ 1 / 2 * ‖Gf p‖ < -(Gf p).re ∧ ‖nf p‖ ≤ 1 / 100 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hg : 0 < ‖Gf p‖ := norm_pos_iff.2 h0
  have hu : 0 < 1 / 100 * min 1 ‖Gf p‖ := by positivity
  have hn : ‖nf p‖ ≤ 1 / 100 * min 1 ‖Gf p‖ := sub_nonneg.1 h4
  have hm1 : min 1 ‖Gf p‖ ≤ 1 := min_le_left _ _
  have hm2 : min 1 ‖Gf p‖ ≤ ‖Gf p‖ := min_le_right _ _
  have hR : (Gf p).re = p.1.re ^ 3 - 3 * p.1.re * p.1.im ^ 2 - p.1.re + (∑ i, (p.2 i).re ^ 2) - ∑ i, (p.2 i).im ^ 2 := by
    simp only [Gf, Complex.add_re, Complex.sub_re, Complex.re_sum, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Finset.sum_sub_distrib]
    ring
  have hJ : (Gf p).im = 3 * p.1.re ^ 2 * p.1.im - p.1.im ^ 3 - p.1.im + 2 * ∑ i, (p.2 i).re * (p.2 i).im := by
    simp only [Gf, Complex.add_im, Complex.sub_im, Complex.im_sum, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib, Finset.mul_sum]
    have : ∀ i, (p.2 i).im * (p.2 i).re = (p.2 i).re * (p.2 i).im := fun i => mul_comm _ _
    simp only [this, two_mul, Finset.sum_add_distrib]
    ring
  have := real_est h1 h2 (Finset.sum_nonneg fun i _ => sq_nonneg (p.2 i).re) (Finset.sum_nonneg fun i _ => sq_nonneg (p.2 i).im)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (p.2 i).re) fun i => (p.2 i).im) hR hJ
    (by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring) hg h3 hu (by linarith) (by linarith) ((nn_fst p).trans hn) ((nn_snd p).trans (by gcongr))
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, by linarith⟩

theorem Kc_open {p : ℂ × (Fin m → ℂ)} (hp : p ∈ Kc) (h0 : Gf p ≠ 0) (hd : 0 < df p) : p ∈ Ko := by
  obtain ⟨h1, h2, -, h4, -⟩ := Kc_strict hp h0
  exact ⟨by linarith, by linarith, h4, hd⟩

theorem Ko_sub : Ko (m := m) ⊆ Kc := fun p h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- the factor of the branch -/
noncomputable def bf (D : ℕ) (p : ℂ × (Fin m → ℂ)) : ℂ := exp ((log (8 * I) + log (-Gf p) - 4 * log (1 - I * p.1)) / D)

theorem im_pos {p : ℂ × (Fin m → ℂ)} (h : ‖nf p‖ ≤ 1 / 100) : 0 < (1 - I * p.1).re := by
  have h1 := (nn_fst p).trans h
  rw [abs_le] at h1
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  linarith [h1.1]

theorem bf_cont (D : ℕ) : ContinuousOn (bf (m := m) D) (Kc ∩ {p | Gf p ≠ 0}) := by
  have h1 := Gf_cont (m := m)
  unfold bf
  refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.div_const (ContinuousOn.sub (continuousOn_const.add ?_) (continuousOn_const.mul ?_)) _)
  · refine ContinuousOn.clog h1.neg.continuousOn fun p hp => Or.inl ?_
    have h2 := (Kc_strict hp.1 hp.2).2.2.2.1
    rw [Complex.neg_re]
    exact lt_of_le_of_lt (by positivity) h2
  · exact ContinuousOn.clog (by fun_prop) fun p hp => Or.inl (im_pos (Kc_strict hp.1 hp.2).2.2.2.2)

theorem bf_pow {D : ℕ} (hD : D ≠ 0) {p : ℂ × (Fin m → ℂ)} (h1 : Gf p ≠ 0) (h2 : 1 - I * p.1 ≠ 0) : bf D p ^ D = 8 * I * (-Gf p) / (1 - I * p.1) ^ 4 := by
  have h3 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD
  rw [bf, ← Complex.exp_nat_mul, mul_div_cancel₀ _ h3, Complex.exp_sub, Complex.exp_add, Complex.exp_log (by simp), Complex.exp_log (neg_ne_zero.2 h1)]
  congr 1
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_log h2]

end PLTOP
