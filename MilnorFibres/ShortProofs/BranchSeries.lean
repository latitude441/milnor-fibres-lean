/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.AreaSteps
public import Library.MilnorSteps.TruncEval

@[expose] public section

/-!
# Section 8.2: the branches of `g_x` near the poles as convergent series, and the pole orders of `φ_x dp²`

PRINTED TEXT (Section 8.2, (8.2)): "Near $p=\infty$ and, if $a(x)=0$, near $p=0$ the function $g_x$ is single-valued up to sign. We fix the branches
$$g_\infty=p^N\prod_k(1-x_k^2/p^2)^{m/2}=\sum_{k\le N}b_kp^k,\qquad g_0=\ii^{nm}\Bigl(\prod_kx_k\Bigr)^mp^{-m}\prod_k(1-p^2/x_k^2)^{m/2}=\sum_{k\ge-m}a_kp^k .$$"
PRINTED TEXT (Section 8.2, after (8.5)), for $x\in\Pi_{n,m}\setminus\{0\}$ with $r_1(x)=r_2(x)=0$: "If $0$ is a pole, then $m\ge3$, since for $m=1$ the number $r_1$ is $\ii^n\prod x_k\ne0$. At infinity the quadratic differential $\phi_x\,dp^2$ has a pole of order $2N+4\ge6$, and at a pole $0$ it has one of order $2m\ge6$."

HAND PROOF.
(1) Series. For `|q| < 1` the binomial series of `(1 + q)^(1/2)` converges absolutely to the principal value. Products of absolutely convergent series converge absolutely to the product (Cauchy). The arguments of `1 + q` and `1 - q` are between `-π/2` and `π/2`, so their logarithms add up to the logarithm of `1 - q²`. So the series of `(1 - q²)^(m/2)` converges absolutely to the principal value for `|q| < 1`. Put `q = x_k/p` if `|p| > |x_k|` for all `k`, take the product over `k`, and multiply by `p^N`. This gives the sum of the `b_k p^k`. Put `q = p/x_k` if `0 < |p| < |x_k|` for all `k`, and multiply by `i^(nm) (∏ x_k)^m p^(-m)`. This gives the sum of the `a_k p^k`.
(2) Branches. The square of the principal value of `z^(m/2)` is `z^m`. So `g_∞² = φ_x` and `g_0² = φ_x`, because `(i^(nm))² ∏ (x_k² - p²)^m = ∏ (p² - x_k²)^m`. For `|z| < 1` the number `1 - z²` is not on the negative real axis, so both functions are holomorphic, and they have no zero.
(3) Single-valued up to sign. Let `g` be a continuous function on a connected subset of one of the two regions with `g² = φ_x`. Then the quotient of `g` and the branch is continuous with the square `1`, so it is constantly `1` or constantly `-1`. The regions are connected: they are images under `exp` of convex sets.
(4) Poles. For `p = 1/w` we have `dp² = w^(-4) dw²` and `φ_x(1/w) = w^(-2N) ∏ (1 - x_k² w²)^m`, and the last product is `1` at `w = 0`. So the order at `∞` is `-(2N+4)`, and `N = m(n-1) ≥ 1`. At `0` we have `φ_x(p) = p^(-2m) (i^(nm))² ∏ (x_k² - p²)^m`, and the last product is not `0` at `p = 0` if `a(x) = 0`. If `m = 1`, then `a_{-1} = i^n ∏ x_k ≠ 0`. So `a_{-1} = 0` and `m` odd give `m ≥ 3`.

NO CITED THEOREM.

FIDELITY. `phi m x` is `φ_x`, `zc x` is `a(x)`, `bb m x k` and `aa m x k` are the coefficients `b_k` and `a_k`; the module AreaSteps has the printed formula (8.3) for them. `m * (n - 1)` is `N`.
`ginf m x` and `gzero m x` are the two printed products; the powers with the exponent `m/2` are principal values, which are `1` at `p = ∞` and at `p = 0`.
`Uinf x` is the set of the `p ≠ 0` with `|p| > |x_k|` for all `k`, `Uzero x` the set of the `p ≠ 0` with `|p| < |x_k|` for all `k`. They contain all `p` with `|p| > R` for some `R`, and all `p ≠ 0` with `|p| < r` for some `r > 0`: this is the word "near", with explicit regions.
`branch_infty` and `branch_zero` say: the region is connected; the branch is holomorphic on it with the square `φ_x`; each continuous root of `φ_x` on a connected subset is the branch or its negative ("single-valued up to sign"); the sum over all integers `k` of `b_k p^k` (of `a_k p^k`) converges absolutely, its value is the branch, and `b_k = 0` for `k > N` (`a_k = 0` for `k < -m`). They hold for each `m`, and for `n ≥ 1` at `∞`; the paper has `n ≥ 2` and `m` odd.
`qd φ c w = φ(c(w)) c'(w)²` is the coefficient of `dw²` of the differential `φ dp²` in the coordinate `w` with `p = c(w)`. `pole_orders` uses `c(w) = 1/w` at `∞` and `c(w) = w` at `0`. A pole of the order `d` is the order `-d` of the meromorphic function at `w = 0`. It is for `n ≥ 2` and odd `m`, as in the paper. The bound `2m ≥ 6` has the hypothesis `a_{-1}(x) = r_1(x) = 0`, which the paper has in this place; the other hypotheses of the paper (`x ∈ Π`, `x ≠ 0`, `r_2 = 0`) are not necessary.

AI reader verdicts:
- `MilnorFibres.BranchSeries.branch_infty`: STRONGER than its part of the printed text, (8.2) at infinity: the branch g_infinity, the product formula, the series over k <= N, and g_x single-valued up to sign are all there; also n = 1, all m, the full outer domain and absolute convergence.
- `MilnorFibres.BranchSeries.branch_zero`: STRONGER than its part of the printed text, (8.2) at a pole 0: the branch g_0, the product formula, the series over k >= -m, and g_x single-valued up to sign are all there; also all n and m, the full punctured disc and absolute convergence.
- `MilnorFibres.BranchSeries.pole_orders`: STRONGER than its part of the printed text, the pole orders: exactly 2N+4 >= 6 at infinity, and 2m >= 6 at a pole 0 with r_1 = 0; x in Pi and r_2 = 0 are not needed. The printed reason r_1 = i^n prod x_k for m = 1 is not stated, only that r_1 is not 0; the formula is in `MilnorFibres.AreaSteps.coefficients`.
The reader is a separate AI reader. It read the Lean statements and their definitions without the printed text and without the proofs, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.BranchSeries
open PLZ1 Complex Set
open DNPOS (sq1 ser useries vseries)
variable {n : ℕ}

/-! ### Formal series that converge absolutely at a point -/

/-- the series `F` converges absolutely at `q` and has the sum `s` there -/
def Rep (F : PowerSeries ℂ) (q s : ℂ) : Prop := (Summable fun i => ‖PowerSeries.coeff i F * q ^ i‖) ∧ ∑' i, PowerSeries.coeff i F * q ^ i = s

theorem Rep.mul {F G : PowerSeries ℂ} {q s t : ℂ} (hF : Rep F q s) (hG : Rep G q t) : Rep (F * G) q (s * t) := by
  have e : (fun i => PowerSeries.coeff i (F * G) * q ^ i) = fun i => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal i, (PowerSeries.coeff kl.1 F * q ^ kl.1) * (PowerSeries.coeff kl.2 G * q ^ kl.2) := by
    funext i
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl h => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, pow_add]; ring
  refine ⟨?_, ?_⟩
  · rw [show (fun i => ‖PowerSeries.coeff i (F * G) * q ^ i‖) = fun i => ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal i, (PowerSeries.coeff kl.1 F * q ^ kl.1) * (PowerSeries.coeff kl.2 G * q ^ kl.2)‖ from funext fun i => congrArg _ (congrFun e i)]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun i => PowerSeries.coeff i F * q ^ i) (g := fun i => PowerSeries.coeff i G * q ^ i) hF.1 hG.1
  · rw [e, ← hF.2, ← hG.2]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun i => PowerSeries.coeff i F * q ^ i) (g := fun i => PowerSeries.coeff i G * q ^ i) hF.1 hG.1).symm

theorem Rep.const (c q : ℂ) : Rep (PowerSeries.C c) q c := by
  have h : ∀ i, i ≠ 0 → PowerSeries.coeff i (PowerSeries.C c) * q ^ i = 0 := fun i hi => by rw [PowerSeries.coeff_C, if_neg hi, zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun i hi => ?_, ?_⟩
  · rw [h i (by simpa using hi), norm_zero]
  · rw [tsum_eq_single 0 h]; simp

theorem Rep.pow {F : PowerSeries ℂ} {q s : ℂ} (h : Rep F q s) (m : ℕ) : Rep (F ^ m) q (s ^ m) := by
  induction m with
  | zero => simpa using Rep.const 1 q
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Rep.prod {ι : Type*} (S : Finset ι) {F : ι → PowerSeries ℂ} {q : ℂ} {s : ι → ℂ} (h : ∀ i ∈ S, Rep (F i) q (s i)) : Rep (∏ i ∈ S, F i) q (∏ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Rep.const 1 q
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Rep.rescale {F : PowerSeries ℂ} {a q s : ℂ} (h : Rep F (a * q) s) : Rep (PowerSeries.rescale a F) q s := by
  have e : ∀ i, PowerSeries.coeff i (PowerSeries.rescale a F) * q ^ i = PowerSeries.coeff i F * (a * q) ^ i := fun i => by
    rw [PowerSeries.coeff_rescale, mul_pow]; ring
  unfold Rep; simp only [e]; exact h

/-- the binomial series of `(1 + q)^(1/2)` -/
theorem rep_sq1 {q : ℂ} (hq : ‖q‖ < 1) : Rep sq1 q ((1 + q) ^ (1 / 2 : ℂ)) := by
  have hb : q ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    have := ENNReal.coe_lt_one_iff.2 (show ‖q‖₊ < 1 by exact_mod_cast hq)
    simpa [enorm_eq_nnnorm] using this
  have H := one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))
  have e : ∀ i, (binomialSeries ℂ (1 / 2 : ℂ) i fun _ => q) = PowerSeries.coeff i sq1 * q ^ i := fun i => by
    rw [binomialSeries_apply]
    unfold sq1
    rw [PowerSeries.binomialSeries_coeff, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    congr 1
    have h2 := Ring.map_choose (algebraMap ℚ ℂ) (1 / 2 : ℚ) i
    rw [show (1 / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2 : ℚ) by simp, ← h2]
    rw [Algebra.smul_def, mul_one]
  refine ⟨?_, ?_⟩
  · have h1 := (binomialSeries ℂ (1 / 2 : ℂ)).summable_norm_apply (Metric.eball_subset_eball H.r_le hb)
    simpa only [e] using h1
  · have h1 := (H.hasSum hb).tsum_eq
    simp only [e, zero_add] at h1
    exact h1

/-- the product of the principal roots of `1 + q` and `1 - q` is the principal root of `1 - q²` -/
theorem half_mul {q : ℂ} (hq : ‖q‖ < 1) : (1 + q) ^ (1 / 2 : ℂ) * (1 - q) ^ (1 / 2 : ℂ) = (1 - q ^ 2) ^ (1 / 2 : ℂ) := by
  have hre := abs_lt.1 ((abs_re_le_norm q).trans_lt hq)
  have h1 : 0 < (1 + q).re := by rw [add_re, one_re]; linarith [hre.1]
  have h2 : 0 < (1 - q).re := by rw [sub_re, one_re]; linarith [hre.2]
  have n1 : (1 + q) ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
  have n2 : (1 - q) ≠ 0 := fun h => by rw [h, zero_re] at h2; exact lt_irrefl _ h2
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))
  have hl : log ((1 + q) * (1 - q)) = log (1 + q) + log (1 - q) := (log_mul_eq_add_log_iff n1 n2).2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  rw [show 1 - q ^ 2 = (1 + q) * (1 - q) by ring, cpow_def_of_ne_zero n1, cpow_def_of_ne_zero n2, cpow_def_of_ne_zero (mul_ne_zero n1 n2), ← exp_add, hl, add_mul]

/-- the series `(1 - X²)^(m/2)` of the library converges to `(1 - q²)^(m/2)`, the principal value, for `|q| < 1` -/
theorem rep_ser (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) : Rep (ser m) q ((1 - q ^ 2) ^ ((m : ℂ) / 2)) := by
  have h1 := rep_sq1 hq
  have h2 : Rep (PowerSeries.rescale (-1) sq1) q ((1 - q) ^ (1 / 2 : ℂ)) := by
    have := rep_sq1 (q := -1 * q) (by simpa using hq)
    rw [show 1 + -1 * q = 1 - q by ring] at this
    exact this.rescale
  have h3 := (h1.mul h2).pow m
  rw [half_mul hq, ← cpow_nat_mul, show (m : ℂ) * (1 / 2) = m / 2 by ring] at h3
  exact h3

/-! ### The two branches -/

/-- the printed `g_∞ = p^N ∏ (1 - x_k²/p²)^(m/2)`, `N = m (n - 1)`, with principal powers -/
def ginf (m : ℕ) (x : Fin n → ℂ) (p : ℂ) : ℂ := p ^ (m * (n - 1)) * ∏ k, (1 - x k ^ 2 / p ^ 2) ^ ((m : ℂ) / 2)

/-- the printed `g_0 = i^(nm) (∏ x_k)^m p^(-m) ∏ (1 - p²/x_k²)^(m/2)`, with principal powers -/
def gzero (m : ℕ) (x : Fin n → ℂ) (p : ℂ) : ℂ := I ^ (n * m) * (∏ k, x k) ^ m * p ^ (-(m : ℤ)) * ∏ k, (1 - p ^ 2 / x k ^ 2) ^ ((m : ℂ) / 2)

/-- the neighbourhood of `∞`: all `p` outside the disc that contains the zeros `± x_k` -/
def Uinf (x : Fin n → ℂ) : Set ℂ := {p | p ≠ 0 ∧ ∀ k, ‖x k‖ < ‖p‖}

/-- the punctured neighbourhood of `0`: the punctured disc up to the first zero -/
def Uzero (x : Fin n → ℂ) : Set ℂ := {p | p ≠ 0 ∧ ∀ k, ‖p‖ < ‖x k‖}

theorem small_div {a b : ℂ} (hb : b ≠ 0) (h : ‖a‖ < ‖b‖) : ‖a / b‖ < 1 := by
  rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hb)).2 h

theorem small_sq {z : ℂ} (h : ‖z‖ < 1) : ‖-z ^ 2‖ < 1 := by
  rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero

theorem slit {z : ℂ} (h : ‖z‖ < 1) : 1 - z ^ 2 ∈ slitPlane := by
  rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (small_sq h)

theorem root_sq (m : ℕ) (z : ℂ) : (z ^ ((m : ℂ) / 2)) ^ 2 = z ^ m := by
  rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (m / 2) = m by push_cast; ring, cpow_natCast]

/-- a set `{p ≠ 0 : |p| ∈ T}` with an interval `T` is connected -/
theorem ring_conn {T : Set ℝ} (hT : T.OrdConnected) : IsPreconnected {p : ℂ | p ≠ 0 ∧ ‖p‖ ∈ T} := by
  have h1 : (Real.exp ⁻¹' T).OrdConnected := hT.preimage_mono Real.exp_monotone
  have h2 : Convex ℝ (reLm ⁻¹' (Real.exp ⁻¹' T)) := h1.convex.linear_preimage reLm
  have : {p : ℂ | p ≠ 0 ∧ ‖p‖ ∈ T} = Complex.exp '' (reLm ⁻¹' (Real.exp ⁻¹' T)) := by
    ext p
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨log p, ?_, exp_log h0⟩
      show Real.exp (log p).re ∈ T
      rw [log_re, Real.exp_log (norm_pos_iff.2 h0)]; exact h
    · rintro ⟨z, hz, rfl⟩
      exact ⟨exp_ne_zero z, by rw [norm_exp]; exact hz⟩
  rw [this]
  exact h2.isPreconnected.image _ continuous_exp.continuousOn

theorem Uinf_conn (x : Fin n → ℂ) : IsPreconnected (Uinf x) :=
  ring_conn (T := {r | ∀ k, ‖x k‖ < r}) ⟨fun a ha b hb c hc k => (ha k).trans_le hc.1⟩

theorem Uzero_conn (x : Fin n → ℂ) : IsPreconnected (Uzero x) :=
  ring_conn (T := {r | ∀ k, r < ‖x k‖}) ⟨fun a ha b hb c hc k => hc.2.trans_lt (hb k)⟩

theorem ginf_sq (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) : ginf m x p ^ 2 = phi m x p := by
  rw [phi_inf hn m x hp, DNPOS.eval_Eu, ginf, mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [root_sq, inv_pow, div_eq_mul_inv]

theorem gzero_sq (m : ℕ) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) {p : ℂ} (hp : p ≠ 0) : gzero m x p ^ 2 = phi m x p := by
  have e : (∏ k, (1 - p ^ 2 / x k ^ 2) ^ ((m : ℂ) / 2)) ^ 2 = ∏ k, ((1 - p ^ 2 / x k ^ 2) ^ ((m : ℂ) / 2)) ^ 2 := (Finset.prod_pow _ _ _).symm
  rw [phi_zer m x hp, DNPOS.eval_Ev, gzero, mul_pow _ (∏ k, (1 - p ^ 2 / x k ^ 2) ^ ((m : ℂ) / 2)), e, zpow_neg, zpow_natCast, inv_pow,
    show (I ^ (n * m) * (∏ k, x k) ^ m * (p ^ m)⁻¹) ^ 2 = (I ^ (n * m) * (p ^ m)⁻¹) ^ 2 * ((∏ k, x k) ^ m) ^ 2 by ring, mul_assoc]
  congr 1
  rw [show ((∏ k, x k) ^ m) ^ 2 = ∏ k, (x k ^ 2) ^ m by rw [← pow_mul, mul_comm m 2, pow_mul, ← Finset.prod_pow, ← Finset.prod_pow], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [root_sq, ← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 (hx k))]

theorem ginf_ne (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ∈ Uinf x) : ginf m x p ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ hp.1) (Finset.prod_ne_zero_iff.2 fun k _ => ?_)
  have := slitPlane_ne_zero (slit (small_div hp.1 (hp.2 k)))
  rw [div_pow] at this
  exact fun h => this ((cpow_eq_zero_iff _ _).1 h).1

theorem gzero_ne (m : ℕ) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) {p : ℂ} (hp : p ∈ Uzero x) : gzero m x p ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ I_ne_zero) (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => hx k))) (zpow_ne_zero _ hp.1)) (Finset.prod_ne_zero_iff.2 fun k _ => ?_)
  have := slitPlane_ne_zero (slit (small_div (hx k) (hp.2 k)))
  rw [div_pow] at this
  exact fun h => this ((cpow_eq_zero_iff _ _).1 h).1

theorem ginf_diff (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ∈ Uinf x) : DifferentiableAt ℂ (ginf m x) p := by
  refine (differentiableAt_id.pow _).mul (DifferentiableAt.fun_finsetProd fun k _ => ?_)
  refine DifferentiableAt.cpow_const ((differentiableAt_const _).sub ((differentiableAt_const _).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hp.1))) ?_
  have := slit (small_div hp.1 (hp.2 k))
  rwa [div_pow] at this

theorem gzero_diff (m : ℕ) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) {p : ℂ} (hp : p ∈ Uzero x) : DifferentiableAt ℂ (gzero m x) p := by
  refine ((differentiableAt_const _).mul (differentiableAt_zpow.2 (Or.inl hp.1))).mul (DifferentiableAt.fun_finsetProd fun k _ => ?_)
  refine DifferentiableAt.cpow_const ((differentiableAt_const _).sub ((differentiableAt_id.pow 2).div_const _)) ?_
  have := slit (small_div (hx k) (hp.2 k))
  rwa [div_pow] at this

/-- a sum over `ℕ` as a sum over `ℤ`, absolutely convergent -/
theorem sumZ {f : ℤ → ℂ} {g : ℕ → ℤ} (hg : Function.Injective g) (h0 : ∀ k, k ∉ range g → f k = 0) {F : PowerSeries ℂ} {q s c : ℂ} (h : Rep F q s)
    (e : ∀ i, f (g i) = c * (PowerSeries.coeff i F * q ^ i)) : (Summable fun k => ‖f k‖) ∧ HasSum f (c * s) := by
  have h1 : HasSum (f ∘ g) (c * s) := by
    rw [show f ∘ g = fun i => c * (PowerSeries.coeff i F * q ^ i) from funext e]
    have := h.1.of_norm.hasSum
    rw [h.2] at this
    exact this.mul_left c
  refine ⟨?_, (hg.hasSum_iff h0).1 h1⟩
  refine (hg.summable_iff (f := fun k => ‖f k‖) fun k hk => by rw [h0 k hk, norm_zero]).1 ?_
  rw [show (fun k => ‖f k‖) ∘ g = fun i => ‖c‖ * ‖PowerSeries.coeff i F * q ^ i‖ from funext fun i => by rw [Function.comp_apply, e, norm_mul]]
  exact h.1.mul_left _

theorem ginf_sum (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ∈ Uinf x) :
    (Summable fun k : ℤ => ‖bb m x k * p ^ k‖) ∧ HasSum (fun k : ℤ => bb m x k * p ^ k) (ginf m x p) := by
  have hR : Rep (useries m x) p⁻¹ (∏ k, (1 - x k ^ 2 / p ^ 2) ^ ((m : ℂ) / 2)) := by
    unfold useries
    refine Rep.prod _ fun k _ => Rep.rescale ?_
    rw [← div_eq_mul_inv, ← div_pow]
    exact rep_ser m (small_div hp.1 (hp.2 k))
  refine sumZ (g := fun i : ℕ => ((m * (n - 1) : ℕ) : ℤ) - i) (fun i j h => by simpa using h) (fun k hk => ?_) hR fun i => ?_
  · rw [bb_high m x (lt_of_not_ge fun h => hk ⟨(((m * (n - 1) : ℕ) : ℤ) - k).toNat, by simp only; omega⟩), zero_mul]
  · rw [bb_uc m x _ i (by ring), DNPOS.uc, zpow_sub₀ hp.1, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]; ring

theorem zc_zero {x : Fin n → ℂ} (hx : ∀ k, x k ≠ 0) : zc x = 0 := by
  by_contra h
  obtain ⟨k, hk⟩ := (zc_pos_iff x).1 h
  exact hx k hk

theorem ne_of_zc {x : Fin n → ℂ} (h : zc x = 0) (k : Fin n) : x k ≠ 0 := fun hk => (zc_pos_iff x).2 ⟨k, hk⟩ h

theorem gzero_sum (m : ℕ) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) {p : ℂ} (hp : p ∈ Uzero x) :
    (Summable fun k : ℤ => ‖aa m x k * p ^ k‖) ∧ HasSum (fun k : ℤ => aa m x k * p ^ k) (gzero m x p) := by
  have hR : Rep (vseries m x) p (∏ k, x k ^ m * (1 - p ^ 2 / x k ^ 2) ^ ((m : ℂ) / 2)) := by
    unfold vseries
    refine Rep.prod _ fun k _ => (Rep.const _ _).mul (Rep.rescale ?_)
    rw [← div_eq_inv_mul, ← div_pow]
    exact rep_ser m (small_div (hx k) (hp.2 k))
  have h := sumZ (f := fun k : ℤ => aa m x k * p ^ k) (g := fun i : ℕ => (i : ℤ) - m) (c := I ^ (n * m) * p ^ (-(m : ℤ))) (fun i j h => by simpa using h) (fun k hk => ?_) hR fun i => ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow] at h
    rw [show gzero m x p = I ^ (n * m) * p ^ (-(m : ℤ)) * ((∏ k, x k) ^ m * ∏ k, (1 - p ^ 2 / x k ^ 2) ^ ((m : ℂ) / 2)) by unfold gzero; ring]
    exact h
  · show aa m x k * p ^ k = 0
    rw [aa_low m x (lt_of_not_ge fun h => hk ⟨(k + m).toNat, by simp only; omega⟩), zero_mul]
  · show aa m x ((i : ℤ) - m) * p ^ ((i : ℤ) - m) = _
    unfold aa
    rw [if_pos ⟨by omega, zc_zero hx⟩, show ((i : ℤ) - m + m).toNat = i by omega, sub_eq_neg_add, zpow_add₀ hp.1, zpow_natCast]; ring

/-- two continuous roots of `φ` on a connected set are equal up to one sign -/
theorem up_to_sign {φ G : ℂ → ℂ} {U : Set ℂ} (hG : ContinuousOn G U) (h0 : ∀ p ∈ U, G p ≠ 0) (h2 : ∀ p ∈ U, G p ^ 2 = φ p) {S : Set ℂ} (hS : S ⊆ U) (hc : IsPreconnected S)
    {g : ℂ → ℂ} (hg : ContinuousOn g S) (hgs : ∀ p ∈ S, g p ^ 2 = φ p) : EqOn g G S ∨ EqOn g (-G) S :=
  hc.eq_or_eq_neg_of_sq_eq hg (hG.mono hS) (fun p hp => by simp only [Pi.pow_apply]; rw [hgs p hp, h2 p (hS hp)]) fun hp => h0 _ (hS hp)

/-- **Section 8.2, (8.2) at `∞`.** Outside the disc of the zeros `g_x` is single-valued up to sign, and the branch `g_∞` is the sum of the convergent series `∑_{k ≤ N} b_k p^k`. -/
theorem branch_infty (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) :
    IsPreconnected (Uinf x) ∧ (∃ R : ℝ, ∀ p : ℂ, R < ‖p‖ → p ∈ Uinf x) ∧
    DifferentiableOn ℂ (ginf m x) (Uinf x) ∧ (∀ p ∈ Uinf x, ginf m x p ^ 2 = phi m x p) ∧
    (∀ S ⊆ Uinf x, IsPreconnected S → ∀ g : ℂ → ℂ, ContinuousOn g S → (∀ p ∈ S, g p ^ 2 = phi m x p) → EqOn g (ginf m x) S ∨ EqOn g (-ginf m x) S) ∧
    (∀ k : ℤ, ((m * (n - 1) : ℕ) : ℤ) < k → bb m x k = 0) ∧
    ∀ p ∈ Uinf x, (Summable fun k : ℤ => ‖bb m x k * p ^ k‖) ∧ HasSum (fun k : ℤ => bb m x k * p ^ k) (ginf m x p) := by
  have hd : DifferentiableOn ℂ (ginf m x) (Uinf x) := fun p hp => (ginf_diff m x hp).differentiableWithinAt
  refine ⟨Uinf_conn x, ⟨∑ k, ‖x k‖, fun p hp => ⟨?_, fun k => ?_⟩⟩, hd, fun p hp => ginf_sq hn m x hp.1, fun S hS hc g hg hgs => ?_, fun k hk => bb_high m x hk, fun p hp => ginf_sum m x hp⟩
  · exact norm_pos_iff.1 ((Finset.sum_nonneg fun k _ => norm_nonneg (x k)).trans_lt hp)
  · exact (Finset.single_le_sum (f := fun k => ‖x k‖) (fun k _ => norm_nonneg (x k)) (Finset.mem_univ k)).trans_lt hp
  · exact up_to_sign hd.continuousOn (fun p hp => ginf_ne m x hp) (fun p hp => ginf_sq hn m x hp.1) hS hc hg hgs

/-- **Section 8.2, (8.2) at a pole `0`.** If `a(x) = 0`, then in the punctured disc up to the first zero `g_x` is single-valued up to sign, and the branch `g_0` is the sum of the convergent series `∑_{k ≥ -m} a_k p^k`. -/
theorem branch_zero (m : ℕ) (x : Fin n → ℂ) (hx : zc x = 0) :
    IsPreconnected (Uzero x) ∧ (∃ r > 0, ∀ p : ℂ, p ≠ 0 → ‖p‖ < r → p ∈ Uzero x) ∧
    DifferentiableOn ℂ (gzero m x) (Uzero x) ∧ (∀ p ∈ Uzero x, gzero m x p ^ 2 = phi m x p) ∧
    (∀ S ⊆ Uzero x, IsPreconnected S → ∀ g : ℂ → ℂ, ContinuousOn g S → (∀ p ∈ S, g p ^ 2 = phi m x p) → EqOn g (gzero m x) S ∨ EqOn g (-gzero m x) S) ∧
    (∀ k : ℤ, k < -(m : ℤ) → aa m x k = 0) ∧
    ∀ p ∈ Uzero x, (Summable fun k : ℤ => ‖aa m x k * p ^ k‖) ∧ HasSum (fun k : ℤ => aa m x k * p ^ k) (gzero m x p) := by
  have h0 := ne_of_zc hx
  have hd : DifferentiableOn ℂ (gzero m x) (Uzero x) := fun p hp => (gzero_diff m x h0 hp).differentiableWithinAt
  refine ⟨Uzero_conn x, ?_, hd, fun p hp => gzero_sq m x h0 hp.1, fun S hS hc g hg hgs => ?_, fun k hk => aa_low m x hk, fun p hp => gzero_sum m x h0 hp⟩
  · have h1 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ∀ k, r < ‖x k‖ := Filter.eventually_all.2 fun k => nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 (h0 k)))
    obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, fun p hp hpr => ⟨hp, fun k => hpr.trans (hr k)⟩⟩
  · exact up_to_sign hd.continuousOn (fun p hp => gzero_ne m x h0 hp) (fun p hp => gzero_sq m x h0 hp.1) hS hc hg hgs

/-! ### The poles of the quadratic differential -/

/-- the quadratic differential `φ dp²` in the coordinate `w`, where `p = c(w)`: the coefficient of `dw²` -/
def qd (φ c : ℂ → ℂ) (w : ℂ) : ℂ := φ (c w) * deriv c w ^ 2

theorem order_of {f g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (N : ℕ) (h : ∀ w : ℂ, w ≠ 0 → f w = w ^ (-(N : ℤ)) * g w) :
    MeromorphicAt f 0 ∧ meromorphicOrderAt f 0 = ((-(N : ℤ) : ℤ) : WithTop ℤ) := by
  have he : ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, f w = (w - 0) ^ (-(N : ℤ)) • g w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [sub_zero, smul_eq_mul, h w hw]
  have hm : MeromorphicAt f 0 := by
    have : MeromorphicAt (fun w => (w - 0) ^ (-(N : ℤ)) • g w) 0 := (((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow _).smul hg.meromorphicAt
    exact this.congr (he.mono fun w hw => hw.symm)
  exact ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, h0, he⟩⟩

/-- in the coordinate `w = 1/p` at `∞` the differential `φ_x dp²` has the order `-(2N + 4)` -/
theorem order_infty (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) :
    MeromorphicAt (qd (phi m x) fun w => w⁻¹) 0 ∧ meromorphicOrderAt (qd (phi m x) fun w => w⁻¹) 0 = ((-((2 * (m * (n - 1)) + 4 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  refine order_of (g := fun w => (DNPOS.Eu m x).eval w) ((DNPOS.Eu m x).differentiable.analyticAt 0) (by simp [DNPOS.eval_Eu]) _ fun w hw => ?_
  rw [qd, phi_inf hn m x (inv_ne_zero hw), inv_inv, deriv_inv, zpow_neg, zpow_natCast, inv_pow, pow_add, mul_comm 2 (m * (n - 1)), pow_mul]
  field_simp
  ring

/-- at a pole `0` the differential `φ_x dp²` has the order `-2m` -/
theorem order_zero (m : ℕ) (x : Fin n → ℂ) (hx : zc x = 0) :
    MeromorphicAt (qd (phi m x) id) 0 ∧ meromorphicOrderAt (qd (phi m x) id) 0 = ((-((2 * m : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  refine order_of (g := fun w => (I ^ (n * m)) ^ 2 * (DNPOS.Ev m x).eval w) (analyticAt_const.mul ((DNPOS.Ev m x).differentiable.analyticAt 0)) ?_ _ fun w hw => ?_
  · rw [DNPOS.eval_Ev]
    refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ I_ne_zero)) (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ ?_)
    rw [zero_pow two_ne_zero, sub_zero]; exact pow_ne_zero 2 (ne_of_zc hx k)
  · rw [qd, id, deriv_id, one_pow, mul_one, phi_zer m x hw, zpow_neg, zpow_natCast, mul_pow, ← pow_mul w⁻¹, mul_comm m 2, inv_pow]; ring

/-- **Section 8.2, the poles of `φ_x dp²`.** At `∞` the order of the pole is `2N + 4 ≥ 6`; at a pole `0` it is `2m`, and `2m ≥ 6` if `r_1(x) = a_{-1} = 0`. -/
theorem pole_orders (hn : 2 ≤ n) {m : ℕ} (hm : Odd m) (x : Fin n → ℂ) :
    (MeromorphicAt (qd (phi m x) fun w => w⁻¹) 0 ∧ meromorphicOrderAt (qd (phi m x) fun w => w⁻¹) 0 = ((-((2 * (m * (n - 1)) + 4 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧ 6 ≤ 2 * (m * (n - 1)) + 4) ∧
    (zc x = 0 → MeromorphicAt (qd (phi m x) id) 0 ∧ meromorphicOrderAt (qd (phi m x) id) 0 = ((-((2 * m : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧
      (aa m x (-1) = 0 → 3 ≤ m ∧ 6 ≤ 2 * m)) := by
  obtain ⟨h1, h2⟩ := order_infty (by omega : 1 ≤ n) m x
  refine ⟨⟨h1, h2, ?_⟩, fun hx => ?_⟩
  · have : 1 ≤ m * (n - 1) := Nat.mul_pos hm.pos (by omega)
    omega
  · obtain ⟨h3, h4⟩ := order_zero m x hx
    refine ⟨h3, h4, fun hr => ?_⟩
    have h5 : m ≠ 1 := fun h => by
      subst h
      exact ((AreaSteps.coefficients 1 hm x).2.2.2.2 hx).2 hr
    obtain ⟨a, ha⟩ := hm
    omega
end MilnorFibres.BranchSeries
end
