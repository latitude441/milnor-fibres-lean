/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Paths with a branch of `√φ`, and the set `Π_{n,m}`

HAND PROOF. (1) `IsPath` is a piecewise `C¹` path with bounded derivative and a continuous branch `g` of `√φ` along it, off the poles and without zeros in the interior; `val` is the integral of `g`. The integrand is bounded and measurable, so it is integrable. The sign of the branch, the reversal and a shift of the parameter change the value in the expected way, and two paths that agree at a point that is no zero can be joined, with the sum of the values (`IsPath.concat`). (2) An affine function of a real variable has a continuous square root (`exists_sqrt_affine`): if its values are
not on one real line through 0 take the principal branch, else use real square roots. (3) `φ_x(p) = p^(-2m) ∏ (p² - x_k²)^m`; it is holomorphic off its pole, which is 0 if no `x_k` is 0. Outside 0 its zeros are the `± x_k`, and 0 is a zero exactly if at least two `x_k` are 0. (4) `exists_root_segment`: along a segment that avoids the pole a branch of `√φ_x` is the product of a power of `p` and of the roots of the affine factors. (5) `exists_path_segment`: start at a zero and take the last zero on the segment. From there to the end the segment is a path in the sense of (1), and its
value is at most the bound of `√|φ|` times the length.

FIDELITY. `PiSet n m` is Definition 8.4, the set `Π_{n,m}`: all integrals of a branch between two zeros of `φ_x` are real. The function and the rule for the pole are those of the paper. The paths are continuous and piecewise `C¹` with bounded derivative. The other statements of the file are support statements.
-/

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Definition 8.4.

FIDELITY STATEMENT

* `PLZ1.PiSet` (Definition 8.4). A path is continuous and piecewise continuously differentiable with a bounded derivative, and it carries a continuous branch of the square root of `φ_x`. The definition is for each `n` and each `m`.
  AI reader verdict: SAME, Definition 8.4: The same function, the pole rule, and the paths between zeros; paths are continuous and piecewise C^1 with bounded derivative. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology

open scoped Interval

/-- `δ` on `[s,t]` is a piecewise `C¹` path that avoids `Pole`, has no zero of `φ` in its interior,
and `g` is a continuous branch of `φ^(1/2)` along it. -/
structure IsPath (φ : ℂ → ℂ) (Pole : Set ℂ) (δ g : ℝ → ℂ) (s t : ℝ) : Prop where
  le : s ≤ t
  cont : ContinuousOn δ (Icc s t)
  pw : ∃ (F : Finset ℝ) (C : ℝ), ∀ τ ∈ Ioo s t, τ ∉ F → ContDiffAt ℝ 1 δ τ ∧ ‖deriv δ τ‖ ≤ C
  gcont : ContinuousOn g (Icc s t)
  root : ∀ τ ∈ Icc s t, g τ ^ 2 = φ (δ τ)
  pole : ∀ τ ∈ Icc s t, δ τ ∉ Pole
  free : ∀ τ ∈ Ioo s t, φ (δ τ) ≠ 0

/-- the integral of the branch `g` along the path -/
noncomputable def val (δ g : ℝ → ℂ) (s t : ℝ) : ℂ := ∫ τ in s..t, g τ * deriv δ τ

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {δ g δ' g' : ℝ → ℂ} {s t r : ℝ}

theorem IsPath.integrable (h : IsPath φ Pole δ g s t) :
    IntervalIntegrable (fun τ => g τ * deriv δ τ) volume s t := by
  obtain ⟨F, C, hF⟩ := h.pw
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.le]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.gcont
  have hfin : IsFiniteMeasure (volume.restrict (Ioo s t)) := ⟨by simp⟩
  refine Integrable.of_bound (C := M * C)
    (((h.gcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (measurable_deriv δ).aestronglyMeasurable) ?_
  have h0 : ∀ᵐ τ ∂(volume.restrict (Ioo s t)), τ ∉ (F : Set ℝ) :=
    ae_restrict_of_ae ((F.countable_toSet).ae_notMem _)
  filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with τ h1 h2
  rw [norm_mul]
  exact mul_le_mul (hM τ (Ioo_subset_Icc_self h2)) (hF τ h2 (by simpa using h1)).2 (norm_nonneg _)
    ((norm_nonneg _).trans (hM τ (Ioo_subset_Icc_self h2)))

theorem IsPath.neg (h : IsPath φ Pole δ g s t) : IsPath φ Pole δ (fun τ => - g τ) s t :=
  ⟨h.le, h.cont, h.pw, h.gcont.neg, fun τ hτ => by rw [neg_sq]; exact h.root τ hτ, h.pole, h.free⟩

theorem val_neg : val δ (fun τ => - g τ) s t = - val δ g s t := by
  simp [val, neg_mul, intervalIntegral.integral_neg]

theorem deriv_comp_neg' (δ : ℝ → ℂ) (τ : ℝ) :
    deriv (fun x => δ (-x)) τ = - deriv δ (-τ) := by
  simpa using deriv_comp_neg δ τ

theorem IsPath.rev (h : IsPath φ Pole δ g s t) :
    IsPath φ Pole (fun τ => δ (-τ)) (fun τ => g (-τ)) (-t) (-s) := by
  have hm : ∀ τ ∈ Icc (-t) (-s), -τ ∈ Icc s t := fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hm' : ∀ τ ∈ Ioo (-t) (-s), -τ ∈ Ioo s t := fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨by linarith [h.le], h.cont.comp continuous_neg.continuousOn hm, ?_,
    h.gcont.comp continuous_neg.continuousOn hm, fun τ hτ => h.root _ (hm τ hτ),
    fun τ hτ => h.pole _ (hm τ hτ), fun τ hτ => h.free _ (hm' τ hτ)⟩
  obtain ⟨F, C, hF⟩ := h.pw
  refine ⟨F.image Neg.neg, C, fun τ hτ hn => ?_⟩
  have h1 := hF (-τ) (hm' τ hτ) (fun hh => hn (Finset.mem_image.2 ⟨-τ, hh, by simp⟩))
  refine ⟨h1.1.comp τ contDiffAt_id.neg, ?_⟩
  rw [deriv_comp_neg', norm_neg]; exact h1.2

theorem val_rev : val (fun τ => δ (-τ)) (fun τ => g (-τ)) (-t) (-s) = - val δ g s t := by
  unfold val
  simp_rw [deriv_comp_neg', mul_neg]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun τ => g τ * deriv δ τ)]
  simp

theorem IsPath.shift (h : IsPath φ Pole δ g s t) (c : ℝ) :
    IsPath φ Pole (fun τ => δ (τ + c)) (fun τ => g (τ + c)) (s - c) (t - c) := by
  have hm : ∀ τ ∈ Icc (s-c) (t-c), τ + c ∈ Icc s t := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hm' : ∀ τ ∈ Ioo (s-c) (t-c), τ + c ∈ Ioo s t := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hc : ContinuousOn (fun τ : ℝ => τ + c) (Icc (s-c) (t-c)) := by fun_prop
  refine ⟨by linarith [h.le], h.cont.comp hc hm, ?_,
    h.gcont.comp hc hm, fun τ hτ => h.root _ (hm τ hτ),
    fun τ hτ => h.pole _ (hm τ hτ), fun τ hτ => h.free _ (hm' τ hτ)⟩
  obtain ⟨F, C, hF⟩ := h.pw
  refine ⟨F.image (fun a => a - c), C, fun τ hτ hn => ?_⟩
  have h1 := hF (τ + c) (hm' τ hτ) (fun hh => hn (Finset.mem_image.2 ⟨τ + c, hh, by simp⟩))
  refine ⟨h1.1.comp τ (contDiffAt_id.add contDiffAt_const), ?_⟩
  rw [deriv_comp_add_const]; exact h1.2

theorem val_shift (c : ℝ) :
    val (fun τ => δ (τ + c)) (fun τ => g (τ + c)) (s - c) (t - c) = val δ g s t := by
  unfold val
  simp_rw [deriv_comp_add_const]
  rw [intervalIntegral.integral_comp_add_right (fun τ => g τ * deriv δ τ)]
  simp

/-- concatenation at a point that is no zero -/
theorem IsPath.concat (h : IsPath φ Pole δ g s t) (h' : IsPath φ Pole δ' g' t r)
    (hδ : δ t = δ' t) (hg : g t = g' t) (h0 : φ (δ t) ≠ 0) :
    IsPath φ Pole (fun τ => if τ ≤ t then δ τ else δ' τ) (fun τ => if τ ≤ t then g τ else g' τ) s r ∧
    val (fun τ => if τ ≤ t then δ τ else δ' τ) (fun τ => if τ ≤ t then g τ else g' τ) s r
      = val δ g s t + val δ' g' t r := by
  have hcat : ∀ (a b : ℝ → ℂ), a t = b t → ContinuousOn a (Icc s t) → ContinuousOn b (Icc t r) →
      ContinuousOn (fun τ => if τ ≤ t then a τ else b τ) (Icc s r) := by
    intro a b hab ha hb
    refine ContinuousOn.if ?_ ?_ ?_
    · intro x hx
      have : x = t := by
        have := frontier_le_subset_eq (continuous_id (X := ℝ)) (continuous_const (y := t)) hx.2
        simpa using this
      rw [this]; exact hab
    · refine ha.mono ?_
      rintro x ⟨hx1, hx2⟩
      have : x ≤ t := by
        have h3 : closure {a : ℝ | a ≤ t} = {a | a ≤ t} := isClosed_Iic.closure_eq
        rw [h3] at hx2; exact hx2
      exact ⟨hx1.1, this⟩
    · refine hb.mono ?_
      rintro x ⟨hx1, hx2⟩
      have : t ≤ x := by
        have h3 : closure {a : ℝ | ¬ a ≤ t} ⊆ {a | t ≤ a} :=
          closure_minimal (fun y hy => (not_le.1 hy).le) isClosed_Ici
        exact h3 hx2
      exact ⟨this, hx1.2⟩
  have e1 : ∀ τ, τ < t → (fun τ => if τ ≤ t then δ τ else δ' τ) =ᶠ[𝓝 τ] δ := fun τ hτ => by
    filter_upwards [Iio_mem_nhds hτ] with y hy
    simp [le_of_lt (mem_Iio.1 hy)]
  have e2 : ∀ τ, t < τ → (fun τ => if τ ≤ t then δ τ else δ' τ) =ᶠ[𝓝 τ] δ' := fun τ hτ => by
    filter_upwards [Ioi_mem_nhds hτ] with y hy
    simp [not_le.2 (mem_Ioi.1 hy)]
  refine ⟨⟨h.le.trans h'.le, hcat _ _ hδ h.cont h'.cont, ?_, hcat _ _ hg h.gcont h'.gcont, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨F, C, hF⟩ := h.pw
    obtain ⟨F', C', hF'⟩ := h'.pw
    refine ⟨insert t (F ∪ F'), max C C', fun τ hτ hn => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn
    rcases lt_or_gt_of_ne hn.1 with h1 | h1
    · have := hF τ ⟨hτ.1, h1⟩ hn.2.1
      refine ⟨this.1.congr_of_eventuallyEq (e1 τ h1), ?_⟩
      rw [(e1 τ h1).deriv_eq]; exact this.2.trans (le_max_left _ _)
    · have := hF' τ ⟨h1, hτ.2⟩ hn.2.2
      refine ⟨this.1.congr_of_eventuallyEq (e2 τ h1), ?_⟩
      rw [(e2 τ h1).deriv_eq]; exact this.2.trans (le_max_right _ _)
  · intro τ hτ
    by_cases h1 : τ ≤ t
    · simp only [h1, ite_true]; exact h.root τ ⟨hτ.1, h1⟩
    · simp only [h1, ite_false]; exact h'.root τ ⟨(not_le.1 h1).le, hτ.2⟩
  · intro τ hτ
    by_cases h1 : τ ≤ t
    · simp only [h1, ite_true]; exact h.pole τ ⟨hτ.1, h1⟩
    · simp only [h1, ite_false]; exact h'.pole τ ⟨(not_le.1 h1).le, hτ.2⟩
  · intro τ hτ
    rcases lt_trichotomy τ t with h1 | h1 | h1
    · simp only [h1.le, ite_true]; exact h.free τ ⟨hτ.1, h1⟩
    · subst h1; simpa using h0
    · simp only [not_le.2 h1, ite_false]; exact h'.free τ ⟨h1, hτ.2⟩
  · unfold val
    have a1 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ι s t → (g τ * deriv δ τ) =
        ((if τ ≤ t then g τ else g' τ) * deriv (fun τ => if τ ≤ t then δ τ else δ' τ) τ) := by
      filter_upwards [(countable_singleton t).ae_notMem volume] with τ h1 h2
      rw [uIoc_of_le h.le] at h2
      have h3 : τ < t := lt_of_le_of_ne h2.2 (by simpa using h1)
      rw [(e1 τ h3).deriv_eq]; simp [h3.le]
    have a2 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ι t r → (g' τ * deriv δ' τ) =
        ((if τ ≤ t then g τ else g' τ) * deriv (fun τ => if τ ≤ t then δ τ else δ' τ) τ) := by
      filter_upwards with τ h2
      rw [uIoc_of_le h'.le] at h2
      rw [(e2 τ h2.1).deriv_eq]; simp [not_le.2 h2.1]
    rw [intervalIntegral.integral_congr_ae a1, intervalIntegral.integral_congr_ae a2,
      intervalIntegral.integral_add_adjacent_intervals]
    · exact h.integrable.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 a1)
    · exact h'.integrable.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 a2)

/-- a continuous square root of an affine function of a real variable -/
theorem exists_sqrt_affine (c d : ℂ) : ∃ f : ℝ → ℂ, Continuous f ∧ ∀ τ : ℝ, f τ ^ 2 = c + τ * d := by
  by_cases hd : d = 0
  · obtain ⟨e, he⟩ := IsSquare.exists_sq c (IsAlgClosed.isSquare c) |>.imp fun _ h => h
    exact ⟨fun _ => e, continuous_const, fun τ => by simp [hd, he]⟩
  obtain ⟨e, he⟩ : ∃ e : ℂ, e ^ 2 = d := IsAlgClosed.exists_pow_nat_eq d two_pos
  have key : ∀ w : ℂ, ∃ f : ℝ → ℂ, Continuous f ∧ ∀ τ : ℝ, f τ ^ 2 = w + τ := by
    intro w
    by_cases hw : w.im = 0
    · refine ⟨fun τ => (Real.sqrt (w.re + τ) : ℂ) + I * (Real.sqrt (-(w.re + τ)) : ℂ), by fun_prop, ?_⟩
      intro τ
      have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
      show ((Real.sqrt (w.re + τ) : ℂ) + I * (Real.sqrt (-(w.re + τ)) : ℂ)) ^ 2 = w + τ
      rcases le_total 0 (w.re + τ) with h | h
      · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : -(w.re + τ) ≤ 0)]
        have := Real.sq_sqrt h
        rw [hw']; simp only [ofReal_re, ofReal_zero, mul_zero, add_zero]
        exact_mod_cast this
      · rw [Real.sqrt_eq_zero_of_nonpos h]
        have := Real.sq_sqrt (by linarith : 0 ≤ -(w.re + τ))
        rw [hw']; simp only [ofReal_re, ofReal_zero, zero_add, mul_pow, I_sq]
        rw [← ofReal_pow, this]; push_cast; ring
    · refine ⟨fun τ => (w + τ) ^ (1/2 : ℂ), ?_, fun τ => ?_⟩
      · refine Continuous.cpow (by fun_prop) continuous_const (fun τ => Or.inr ?_)
        simpa using hw
      · show ((w + τ) ^ (1/2 : ℂ)) ^ 2 = _
        rw [← Complex.cpow_nat_mul]; norm_num
  obtain ⟨f, hf, hf2⟩ := key (c / d)
  refine ⟨fun τ => e * f τ, by fun_prop, fun τ => ?_⟩
  rw [mul_pow, hf2, he]; field_simp

/-- the number of the zero coordinates, `a(x)` in the paper -/
noncomputable def zc {n : ℕ} (x : Fin n → ℂ) : ℕ := (Finset.univ.filter (fun k => x k = 0)).card

/-- `φ_x(p) = p^(-2m) ∏ (p² - x_k²)^m`, with its value at `p = 0` when `0` is not a pole -/
noncomputable def phi {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (p : ℂ) : ℂ :=
  p ^ (2 * (m : ℤ) * ((zc x : ℤ) - 1)) * ∏ k ∈ Finset.univ.filter (fun k => x k ≠ 0), (p ^ 2 - x k ^ 2) ^ m

/-- the pole `0`, if there is one -/
def pole {n : ℕ} (x : Fin n → ℂ) : Set ℂ := {p | p = 0 ∧ zc x = 0}

theorem phi_eq {n : ℕ} (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) :
    phi m x p = p ^ (-(2 * (m : ℤ))) * ∏ k, (p ^ 2 - x k ^ 2) ^ m := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => x k = 0)]
  have : ∏ k ∈ Finset.univ.filter (fun k => x k = 0), (p ^ 2 - x k ^ 2) ^ m
      = p ^ (2 * (m : ℤ) * (zc x : ℤ)) := by
    rw [Finset.prod_congr rfl (g := fun _ => (p ^ (2 * m))), Finset.prod_const]
    · rw [← pow_mul, ← zpow_natCast]; simp [zc]
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hk, pow_mul]; simp
  rw [this, ← mul_assoc, ← zpow_add₀ hp, phi]
  congr 2; ring

theorem phi_differentiableAt {n : ℕ} (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ∉ pole x) :
    DifferentiableAt ℂ (phi m x) p := by
  unfold phi
  refine DifferentiableAt.mul ?_ (by fun_prop)
  rw [differentiableAt_zpow]
  by_cases h : p = 0
  · right
    have : zc x ≠ 0 := fun hh => hp ⟨h, hh⟩
    have : (1 : ℤ) ≤ zc x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    exact mul_nonneg (by positivity) (by linarith)
  · left; exact h

theorem pole_isClosed {n : ℕ} (x : Fin n → ℂ) : IsClosed (pole x) := by
  by_cases h : zc x = 0
  · have : pole x = {0} := by ext; simp [pole, h]
    rw [this]; exact isClosed_singleton
  · have : pole x = ∅ := by ext; simp [pole, h]
    rw [this]; exact isClosed_empty

theorem zc_pos_iff {n : ℕ} (x : Fin n → ℂ) : zc x ≠ 0 ↔ ∃ k, x k = 0 := by
  simp [zc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- zeros of `φ_x` outside `0` -/
theorem phi_eq_zero_iff {n m : ℕ} (hm : m ≠ 0) (x : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) :
    phi m x p = 0 ↔ ∃ k, p ^ 2 = x k ^ 2 := by
  rw [phi_eq m x hp, mul_eq_zero, or_iff_right (zpow_ne_zero _ hp), Finset.prod_eq_zero_iff]
  simp [pow_eq_zero_iff hm, sub_eq_zero]

theorem phi_zero_eq_zero {n m : ℕ} (hm : m ≠ 0) (x : Fin n → ℂ) (h : 2 ≤ zc x) : phi m x 0 = 0 := by
  unfold phi
  rw [zero_zpow, zero_mul]
  have : (2 : ℤ) ≤ zc x := by exact_mod_cast h
  have hm' : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have : 0 < 2 * (m : ℤ) * ((zc x : ℤ) - 1) := by
    apply mul_pos (by linarith) (by linarith)
  exact this.ne'

theorem pow_eq_zero_iff_of_pos' {a : ℂ} {m : ℕ} (h : a ^ m = 0) : a = 0 := by
  by_contra h1; exact pow_ne_zero m h1 h

theorem two_le_zc {n m : ℕ} (x : Fin n → ℂ) (h0 : (0:ℂ) ∉ pole x) (h : phi m x 0 = 0) :
    2 ≤ zc x := by
  have h1 : zc x ≠ 0 := fun hh => h0 ⟨rfl, hh⟩
  by_contra h2
  have h3 : zc x = 1 := by omega
  unfold phi at h
  rw [h3] at h
  simp only [Nat.cast_one, sub_self, mul_zero, zpow_zero, one_mul] at h
  rw [Finset.prod_eq_zero_iff] at h
  obtain ⟨k, hk, hk2⟩ := h
  have := pow_eq_zero_iff_of_pos' hk2
  simp only [Finset.mem_filter] at hk
  apply hk.2
  have h5 : x k ^ 2 = 0 := by linear_combination -this
  exact pow_eq_zero_iff two_ne_zero |>.1 h5

/-- a continuous branch of `φ_x^(1/2)` along a segment that avoids the pole -/
theorem exists_root_segment {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (q p : ℂ)
    (h : ∀ τ ∈ Icc (0:ℝ) 1, q + τ * (p - q) ∉ pole x) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ ∀ τ ∈ Icc (0:ℝ) 1, g τ ^ 2 = phi m x (q + τ * (p - q)) := by
  choose f hf hf2 using fun k => exists_sqrt_affine (q - x k) (p - q)
  choose f' hf' hf2' using fun k => exists_sqrt_affine (q + x k) (p - q)
  refine ⟨fun τ => (q + τ * (p - q)) ^ ((m : ℤ) * ((zc x : ℤ) - 1)) *
    ∏ k ∈ Finset.univ.filter (fun k => x k ≠ 0), (f k τ * f' k τ) ^ m, ?_, ?_⟩
  · refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.zpow₀ (by fun_prop) _ (fun τ hτ => ?_)
    by_cases h1 : q + τ * (p - q) = 0
    · right
      have h2 : zc x ≠ 0 := fun hh => h τ hτ ⟨h1, hh⟩
      have : (1 : ℤ) ≤ zc x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
      exact mul_nonneg (by positivity) (by linarith)
    · left; exact h1
  · intro τ hτ
    unfold phi
    rw [mul_pow, ← Finset.prod_pow, ← zpow_natCast (_ ^ (_ : ℤ)) 2, ← zpow_mul]
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm m 2, pow_mul, mul_pow, hf2, hf2']; congr 1; ring

/-- From a zero `q` along a segment to `p`: a path from some zero on the segment to `p`. -/
theorem exists_path_segment {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (q p : ℂ)
    (h : ∀ τ ∈ Icc (0:ℝ) 1, q + τ * (p - q) ∉ pole x) (hq : phi m x q = 0)
    (M : ℝ) (hM : ∀ τ ∈ Icc (0:ℝ) 1, ‖phi m x (q + τ * (p - q))‖ ≤ M ^ 2) (hM0 : 0 ≤ M) :
    ∃ (a : ℝ) (g : ℝ → ℂ), a ∈ Icc (0:ℝ) 1 ∧ IsPath (phi m x) (pole x) (fun τ => q + τ * (p - q)) g a 1 ∧
      phi m x (q + a * (p - q)) = 0 ∧ ‖val (fun τ => q + τ * (p - q)) g a 1‖ ≤ M * ‖p - q‖ := by
  obtain ⟨g, hg, hg2⟩ := exists_root_segment m x q p h
  have hK : IsCompact {τ ∈ Icc (0:ℝ) 1 | g τ = 0} := by
    have : {τ ∈ Icc (0:ℝ) 1 | g τ = 0} = Icc 0 1 ∩ g ⁻¹' {0} := by ext; simp
    rw [this]
    exact isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hne : {τ ∈ Icc (0:ℝ) 1 | g τ = 0}.Nonempty := by
    refine ⟨0, by simp, ?_⟩
    have := hg2 0 (by simp)
    simp only [ofReal_zero, zero_mul, add_zero, hq] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨a, ⟨ha, ha0⟩, hmax⟩ := hK.exists_isGreatest hne
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => q + τ * (p - q)) (p - q) τ := fun τ => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (p - q)).const_add q
  have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1 le_rfl
  refine ⟨a, g, ha, ⟨ha.2, by fun_prop, ⟨∅, ‖p - q‖, fun τ _ _ => ⟨(contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)), by rw [(hderiv τ).deriv]⟩⟩,
    hg.mono hsub, fun τ hτ => hg2 τ (hsub hτ), fun τ hτ => h τ (hsub hτ), fun τ hτ h0 => ?_⟩, ?_, ?_⟩
  · have h1 := hg2 τ (hsub (Ioo_subset_Icc_self hτ))
    rw [h0] at h1
    have := hmax ⟨hsub (Ioo_subset_Icc_self hτ), pow_eq_zero_iff two_ne_zero |>.1 h1⟩
    linarith [hτ.1]
  · rw [← hg2 a ha, ha0]; simp
  · unfold val
    have : ∀ τ ∈ Ι a 1, ‖g τ * deriv (fun τ : ℝ => q + τ * (p - q)) τ‖ ≤ M * ‖p - q‖ := by
      intro τ hτ
      rw [uIoc_of_le ha.2] at hτ
      have h3 := hsub (Ioc_subset_Icc_self hτ)
      rw [(hderiv τ).deriv, norm_mul]
      gcongr
      have h4 := hM τ h3
      rw [← hg2 τ h3, norm_pow] at h4
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM0 two_ne_zero).1 h4
    refine (intervalIntegral.norm_integral_le_of_norm_le_const this).trans ?_
    rw [abs_of_nonneg (by linarith [ha.2])]
    have : 0 ≤ M * ‖p - q‖ := by positivity
    nlinarith [ha.1]

/-- The set `Π_{n,m}` of the paper. -/
def PiSet (n m : ℕ) : Set (Fin n → ℂ) :=
  {x | ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath (phi m x) (pole x) δ g s t →
    phi m x (δ s) = 0 → phi m x (δ t) = 0 → (val δ g s t).im = 0}

end PLZ1
