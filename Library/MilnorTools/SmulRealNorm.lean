/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.MilnorTools.TorusMapMemPiSphere
import Library.MilnorTools.ShWinInj
import Library.MilnorTools.PlanOddOfOne
import Library.MilnorTools.InvOfInj

/-!
# The local form of the flat system at a point of a flat

HAND PROOF. The system is `dθ(ξ) = θ Om(x) ξ` with `Om(x) ξ = (1/2) ∑ (a_i(ξ)/a_i(x)) a_i(·) v_i` over the roots, each taken `m` times. Let `z` be a point, and let one component of the roots that vanish at `z` act on the space `E'`, with the inclusion `em` and the projection `pr`. The aim (`local_form`) is a holomorphic map `P` near `z` to `E'`, with `P(z) = 0` and `dP(z) = pr`, that keeps the mirrors, carries the solutions of the component to solutions of the whole system, and commutes with the symmetries that fix `z`.
(1) Tools. Cauchy's estimate, limits and integrals of holomorphic functions, and a fixed point theorem for contractions with holomorphic dependence (`fix`). `gfix` solves `s A' = R A - λ (1 - p) A`, `A(0) = p`, by the integral equation; `uniB` gives the uniqueness.
(2) The far part. The roots that do not vanish at `z` act on `E'` by a scalar (`Cmp.scal`). The reason is that this operator commutes with the reflections of the component, and the component is connected.
(3) The gauge. By (1) there is a holomorphic `N(x) : E → E'` that solves the equation in the radial direction of the component (`gauge_ex`). The defect of the full equation solves a linear radial equation and tends to 0 at the base, so it is 0 (`ray0`, `conn1`, `conn2`). So `N` carries the connection of the component to that of the whole space, up to the scalar of (2) (`conn`). This scalar is the derivative of a function `φ` (`sca_ex`), and `e^φ θ'(pr x) N(x)` is a flat field for each flat field `θ'` of the component (`fl_pull`).
(4) The change of the point. The function of the pulled-back field must be the function of `θ'` at one point. There is a holomorphic vector field `X(y + v) = v + O(v²)` with `N(x)(em X)` a constant multiple of `N(x) x` (`fld_ex`). The regular part of the equation of its flow is solved by a contraction, holomorphic in `x` (`cht_ex`). Along the solution the function changes only by a known factor, so the value at the end point is `e^φ` times the function of `θ'` at `pr x` (`val`).
(5) `N`, `X` and the solution commute with the symmetries, by uniqueness (`Eqv.gau`, `Eqv.fld`, `Eqv.sol`). The reflections of the component are symmetries, so `X` keeps the mirrors (`mir`, `mir2`).
(6) `local_form` takes the inverse of the end point map of (4) and puts the scalar factor into the length of the vector, by the homogeneity of the solutions (`hom_exp`). Flat fields exist on convex sets and are unique (`fl_ex`, `fl_uniq`), so each solution of the component is covered.
(7) `cmp`, `form_ex`: the roots of a finite irreducible Coxeter group with the multiplicity `m`, and the components of a proper set of nodes, satisfy the hypotheses. So the local form exists for each component.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section Part_HOLX

set_option linter.all false

open Topology Filter Set

namespace HOLX

section

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy's estimate for the derivative -/
theorem cauchy {f : P → F} {c : P} {r C : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ f (Metric.ball c r)) (hC : ∀ z ∈ Metric.ball c r, ‖f z‖ ≤ C) : ‖fderiv ℂ f c‖ ≤ 2 * C / r :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd (fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hC z hz, hC c (Metric.mem_ball_self hr)])) hr

theorem dist_fderiv {f g : P → F} {c : P} {r C : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hg : DifferentiableOn ℂ g (Metric.ball c r)) (hC : ∀ z ∈ Metric.ball c r, ‖f z - g z‖ ≤ C) :
    ‖fderiv ℂ f c - fderiv ℂ g c‖ ≤ 2 * C / r := by
  have hn := Metric.ball_mem_nhds c hr
  rw [← fderiv_fun_sub (hf.differentiableAt hn) (hg.differentiableAt hn)]
  exact cauchy hr (hf.sub hg) hC

/-- a uniform limit of holomorphic functions is holomorphic (several variables) -/
theorem lim_hol [CompleteSpace F] {f : ℕ → P → F} {g : P → F} {s : Set P} (hs : IsOpen s) (hd : ∀ n, DifferentiableOn ℂ (f n) s) (hu : TendstoUniformlyOn f g atTop s) : DifferentiableOn ℂ g s := by
  intro x hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hs x hx
  have h2 : ∀ z ∈ Metric.ball x (r / 2), Metric.ball z (r / 2) ⊆ s := fun z hz => (Metric.ball_subset_ball' (by rw [Metric.mem_ball] at hz; linarith)).trans hb
  have hc : UniformCauchySeqOn (fun n => fderiv ℂ (f n)) atTop (Metric.ball x (r / 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hu.uniformCauchySeqOn (ε * r / 8) (by positivity)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    refine (dist_fderiv (C := ε * r / 8) (half_pos hr) ((hd m).mono (h2 z hz)) ((hd n).mono (h2 z hz)) fun y hy => ?_).trans_lt ?_
    · rw [← dist_eq_norm]; exact (hN m hm n hn y (h2 z hz hy)).le
    · have : 2 * (ε * r / 8) / (r / 2) = ε / 2 := by field_simp; ring
      rw [this]; linarith
  have hp : ∀ z ∈ Metric.ball x (r / 2), ∃ L, Tendsto (fun n => fderiv ℂ (f n) z) atTop (𝓝 L) := fun z hz => cauchySeq_tendsto_of_complete (hc.cauchySeq hz)
  choose! g' hg' using hp
  have h3 := hc.tendstoUniformlyOn_of_tendsto hg'
  have hsub : Metric.ball x (r / 2) ⊆ s := (Metric.ball_subset_ball (by linarith)).trans hb
  exact (hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball h3 (fun n z hz => ((hd n).differentiableAt (hs.mem_nhds (hsub hz))).hasFDerivAt) (fun z hz => hu.tendsto_at (hsub hz)) (Metric.mem_ball_self (half_pos hr))).differentiableAt.differentiableWithinAt

/-- an integral over a bounded family of holomorphic functions is holomorphic, and continuous in a real parameter -/
theorem int_hol [CompleteSpace F] [ProperSpace P] {S : Set P} (hS : IsOpen S) {D : Set ℝ} {h : ℝ → ℝ → P → F} {C : ℝ} (hc : ContinuousOn (fun q : ℝ × ℝ × P => h q.1 q.2.1 q.2.2) (D ×ˢ Ioc 0 1 ×ˢ S))
    (hd : ∀ x ∈ D, ∀ τ ∈ Ioc (0 : ℝ) 1, DifferentiableOn ℂ (h x τ) S) (hC : ∀ x ∈ D, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ S, ‖h x τ z‖ ≤ C) :
    ContinuousOn (fun q : ℝ × P => ∫ τ in (0 : ℝ)..1, h q.1 τ q.2) (D ×ˢ S) ∧ ∀ x ∈ D, DifferentiableOn ℂ (fun z => ∫ τ in (0 : ℝ)..1, h x τ z) S := by
  have hu : Set.uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hm : ∀ x ∈ D, ∀ z ∈ S, MeasureTheory.AEStronglyMeasurable (fun τ => h x τ z) (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun x hx z hz => by
    rw [hu]
    refine ContinuousOn.aestronglyMeasurable (hc.comp (f := fun τ : ℝ => (x, τ, z)) (by fun_prop) fun τ hτ => ⟨hx, hτ, hz⟩) measurableSet_Ioc
  constructor
  · rintro ⟨x, z⟩ ⟨hx, hz⟩
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using hm q.1 hq.1 q.2 hq.2
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact Eventually.of_forall fun τ hτ => hC _ hq.1 _ (hu ▸ hτ) _ hq.2
    · refine Eventually.of_forall fun τ hτ => ?_
      rw [hu] at hτ
      have e1 : ContinuousOn (fun q : ℝ × P => h q.1 τ q.2) (D ×ˢ S) := hc.comp (f := fun q : ℝ × P => (q.1, τ, q.2)) (by fun_prop) fun q hq => ⟨hq.1, hτ, hq.2⟩
      exact e1 (x, z) ⟨hx, hz⟩
  · intro x hx z hz
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hS z hz
    have h2 : ∀ y ∈ Metric.ball z (r / 2), Metric.ball y (r / 2) ⊆ S := fun y hy => (Metric.ball_subset_ball' (by rw [Metric.mem_ball] at hy; linarith)).trans hb
    have h3 : Metric.closedBall z (r / 2) ⊆ S := (Metric.closedBall_subset_ball (by linarith)).trans hb
    refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z τ => h x τ z) (F' := fun z τ => fderiv ℂ (h x τ) z) (bound := fun _ => 2 * C / (r / 2)) (Metric.ball_mem_nhds z (half_pos hr))
      ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).differentiableAt.differentiableWithinAt
    · filter_upwards [hS.mem_nhds hz] with y hy using hm x hx y hy
    · refine (intervalIntegrable_const (c := C)).mono_fun (hm x hx z hz) ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun τ hτ => ?_)
      rw [hu] at hτ
      exact (hC x hx τ hτ z hz).trans (le_abs_self C)
    · rw [hu]
      refine ContinuousOn.aestronglyMeasurable (fun τ₀ hτ₀ => ?_) measurableSet_Ioc
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨v, hv, hv'⟩ := (isCompact_closedBall z (r / 2)).mem_uniformity_of_prod (f := fun τ y => h x τ y) (s := Ioc 0 1)
        (hc.comp (f := fun q : ℝ × P => (x, q.1, q.2)) (by fun_prop) fun q hq => ⟨hx, hq.1, h3 hq.2⟩) hτ₀ (Metric.dist_mem_uniformity (by positivity : 0 < ε * r / 8))
      filter_upwards [hv, self_mem_nhdsWithin] with τ h4 h5
      rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine (dist_fderiv (C := ε * r / 8) (half_pos hr) ((hd x hx τ h5).mono (Metric.ball_subset_closedBall.trans h3)) ((hd x hx τ₀ hτ₀).mono (Metric.ball_subset_closedBall.trans h3)) fun y hy => ?_).trans_lt ?_
      · rw [← dist_eq_norm]; exact (show dist (h x τ y) (h x τ₀ y) < _ from hv' τ h4 y (Metric.ball_subset_closedBall hy)).le
      · have : 2 * (ε * r / 8) / (r / 2) = ε / 2 := by field_simp; ring
        rw [this]; linarith
    · exact Eventually.of_forall fun τ hτ y hy => cauchy (half_pos hr) ((hd x hx τ (hu ▸ hτ)).mono (h2 y hy)) fun y' hy' => hC x hx τ (hu ▸ hτ) y' (h2 y hy hy')
    · exact Eventually.of_forall fun τ hτ y hy => ((hd x hx τ (hu ▸ hτ)).differentiableAt (hS.mem_nhds (h2 y hy (Metric.mem_ball_self (half_pos hr))))).hasFDerivAt

/-- the class of functions of a real parameter `s ∈ [0,1]` and of `z ∈ S`, continuous, holomorphic in `z`, with values in a ball -/
def Cls (S : Set P) (c : F) (ρ : ℝ) : Set (ℝ → P → F) :=
  {A | ContinuousOn (fun q : ℝ × P => A q.1 q.2) (Icc 0 1 ×ˢ S) ∧ (∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (A s) S) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, ‖A s z - c‖ ≤ ρ}

/-- **a contraction of this class has a fixed point in this class** -/
theorem fix [CompleteSpace F] {S : Set P} (hS : IsOpen S) {c : F} {ρ : ℝ} (hρ : 0 ≤ ρ) {T : (ℝ → P → F) → ℝ → P → F} (hT : ∀ A ∈ Cls S c ρ, T A ∈ Cls S c ρ)
    (hL : ∀ A ∈ Cls S c ρ, ∀ A' ∈ Cls S c ρ, ∀ δ, 0 ≤ δ → (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, ‖A s z - A' s z‖ ≤ δ) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, ‖T A s z - T A' s z‖ ≤ δ / 2) :
    ∃ A ∈ Cls S c ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, T A s z = A s z := by
  have h0 : (fun _ _ => c : ℝ → P → F) ∈ Cls S c ρ := ⟨continuousOn_const, fun _ _ => differentiableOn_const _, fun _ _ _ _ => by simpa using hρ⟩
  let A : ℕ → ℝ → P → F := fun n => T^[n] fun _ _ => c
  have hA : ∀ n, A n ∈ Cls S c ρ := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => show T^[n + 1] _ ∈ _; rw [Function.iterate_succ_apply']; exact hT _ ih
  have hs : ∀ n, A (n + 1) = T (A n) := fun n => Function.iterate_succ_apply' _ _ _
  have hdiff : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, ‖A n s z - A (n + 1) s z‖ ≤ ρ / 2 / 2 ^ n * 2 := fun n => by
    induction n with
    | zero => intro s hs' z hz; have := (hA 1).2.2 s hs' z hz; rw [norm_sub_rev] at this; exact this.trans (le_of_eq (by simp))
    | succ n ih =>
      intro s hs' z hz
      rw [hs n, hs (n + 1)]
      have := hL _ (hA n) _ (hA (n + 1)) _ (by positivity) ih s hs' z hz
      refine this.trans (le_of_eq ?_)
      rw [pow_succ]; field_simp
  have hcau : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, ∀ n, dist (A n s z) (A (n + 1) s z) ≤ 2 * ρ / 2 / 2 ^ n := fun s hs' z hz n => by
    rw [dist_eq_norm]; exact (hdiff n s hs' z hz).trans (le_of_eq (by ring))
  have hlim : ∀ s z, ∃ L, s ∈ Icc (0 : ℝ) 1 → z ∈ S → Tendsto (fun n => A n s z) atTop (𝓝 L) := fun s z => by
    by_cases h : s ∈ Icc (0 : ℝ) 1 ∧ z ∈ S
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hcau s h.1 z h.2))
      exact ⟨L, fun _ _ => hL⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose L hL' using hlim
  have hrate : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, ‖A n s z - L s z‖ ≤ 2 * ρ / 2 ^ n := fun n s hs' z hz => by
    rw [← dist_eq_norm]; exact dist_le_of_le_geometric_two_of_tendsto (hcau s hs' z hz) (hL' s z hs' hz) n
  have hz : Tendsto (fun n : ℕ => 2 * ρ / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (2 * ρ)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hun : ∀ {X : Type _} (K : Set X) (φ : X → ℝ) (ψ : X → P), (∀ x ∈ K, φ x ∈ Icc (0 : ℝ) 1 ∧ ψ x ∈ S) → TendstoUniformlyOn (fun n x => A n (φ x) (ψ x)) (fun x => L (φ x) (ψ x)) atTop K := fun K φ ψ hK => by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm, dist_eq_norm]
    exact (hrate n _ (hK x hx).1 _ (hK x hx).2).trans_lt hn
  have hLc : L ∈ Cls S c ρ := by
    refine ⟨?_, fun s hs' => ?_, fun s hs' z hz => ?_⟩
    · exact (hun (Icc 0 1 ×ˢ S) Prod.fst Prod.snd fun x hx => hx).continuousOn (Eventually.of_forall fun n => (hA n).1).frequently
    · exact lim_hol hS (fun n => (hA n).2.1 s hs') (hun S (fun _ => s) id fun x hx => ⟨hs', hx⟩)
    · exact le_of_tendsto ((hL' s z hs' hz).sub_const c).norm (Eventually.of_forall fun n => (hA n).2.2 s hs' z hz)
  refine ⟨L, hLc, fun s hs' z hz' => ?_⟩
  have h1 : Tendsto (fun n => A (n + 1) s z) atTop (𝓝 (L s z)) := (hL' s z hs' hz').comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => A (n + 1) s z) atTop (𝓝 (T L s z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
    rw [hs n]
    have h3 : 0 ≤ 2 * ρ / 2 ^ n := by positivity
    exact (hL _ (hA n) _ hLc _ h3 (hrate n) s hs' z hz').trans (by linarith)
  exact tendsto_nhds_unique h2 h1

end

end HOLX

end Part_HOLX

section Part_GFIX

set_option linter.all false

open Topology Filter

namespace GFIX

theorem sm_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : ℝ} (hs : s ≠ 0) (X : E) : (s : ℂ) • (s⁻¹ : ℝ) • X = X := by
  rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one, one_smul]

theorem sm_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g I : E) (a b c : ℂ) (h : a = -(b * c)) : g + a • I = g - b • c • I := by rw [h, smul_smul, neg_smul, sub_eq_add_neg]

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [ProperSpace X] [NormedRing F] [NormOneClass F] [NormedAlgebra ℂ F] [CompleteSpace F]

/-- the equation `s A' = R A - lam (1 - p) A`, `A(0) = p`, as a fixed point equation, solved with holomorphic dependence on `z` -/
theorem gfix {S : Set X} (hSo : IsOpen S) {p : F} (hp : p * p = p) {lam : ℝ} (hl : 0 < lam) {R : ℝ → X → F} {K : ℝ} (hK : 0 ≤ K)
    (hRc : ContinuousOn (fun q : ℝ × X => R q.1 q.2) (Set.Icc 0 1 ×ˢ S)) (hRd : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (R s) S)
    (hR : ∀ z ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖R s z‖ ≤ K) (hKC : (‖p‖ + ‖1 - p‖) * K * (‖p‖ + 1) ≤ 1 / 4) :
    ∃ A ∈ HOLX.Cls S p (1 / 4), (∀ z ∈ S, (∀ s, R s z = 0) → ∀ s ∈ Set.Icc (0 : ℝ) 1, A s z = p) ∧
      (∀ z ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z' ∈ S, (∀ σ, R σ z' = (s : ℂ) • R (s * σ) z) → A 1 z' = A s z) ∧
      ∀ z ∈ S, ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => A s z) (R s z * A s z - ((lam / s : ℝ) : ℂ) • ((1 - p) * A s z)) s := by
  set q := 1 - p with hq
  set C := ‖p‖ + ‖q‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have hKC' : C * K ≤ 1 / 4 := by
    have h3 : 0 ≤ C * K := by positivity
    nlinarith [norm_nonneg p]
  let ker : ℝ → F := fun τ => p + ((τ ^ lam : ℝ) : ℂ) • q
  have hker : Continuous ker := by
    have : Continuous fun τ : ℝ => ((τ ^ lam : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_rpow_const hl.le)
    exact continuous_const.add (this.smul continuous_const)
  have hkb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖ker τ‖ ≤ C := fun τ hτ => by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ.1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hτ.1 hτ.2 hl.le)
  let hh : (ℝ → X → F) → ℝ → ℝ → X → F := fun A s τ z => ker τ * (R (s * τ) z * A (s * τ) z)
  let T : (ℝ → X → F) → ℝ → X → F := fun A s z => p + (s : ℂ) • ∫ τ in (0 : ℝ)..1, hh A s τ z
  have hst : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, s * τ ∈ Set.Icc (0 : ℝ) 1 := fun s hs τ hτ => ⟨mul_nonneg hs.1 hτ.1, mul_le_one₀ hs.2 hτ.1 hτ.2⟩
  have hAb : ∀ A ∈ HOLX.Cls S p (1 / 4), ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S, ‖A s z‖ ≤ ‖p‖ + 1 := fun A hA s hs z hz => by
    have h3 := hA.2.2 s hs z hz
    have : A s z = p + (A s z - p) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have hcomp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S, ∀ (X : F) (δ : ℝ), ‖X‖ ≤ δ → ‖ker τ * (R (s * τ) z * X)‖ ≤ C * K * δ := fun s hs τ hτ z hz X δ hX => by
    have h3 := (norm_nonneg X).trans hX
    refine (norm_mul_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (hkb τ hτ) ((norm_mul_le _ _).trans (mul_le_mul (hR z hz _ (hst s hs τ hτ)) hX (norm_nonneg _) hK)) (norm_nonneg _) hC0
  have hint : ∀ A ∈ HOLX.Cls S p (1 / 4), ContinuousOn (fun q : ℝ × X => ∫ τ in (0 : ℝ)..1, hh A q.1 τ q.2) (Set.Icc 0 1 ×ˢ S) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => ∫ τ in (0 : ℝ)..1, hh A s τ z) S := fun A hA => by
    refine HOLX.int_hol (C := C * K * (‖p‖ + 1)) hSo ?_ ?_ ?_
    · have hc2 : ContinuousOn (fun q : ℝ × ℝ × X => (q.1 * q.2.1, q.2.2)) (Set.Icc 0 1 ×ˢ Set.Ioc 0 1 ×ˢ S) := by fun_prop
      have hm2 : Set.MapsTo (fun q : ℝ × ℝ × X => (q.1 * q.2.1, q.2.2)) (Set.Icc 0 1 ×ˢ Set.Ioc 0 1 ×ˢ S) (Set.Icc 0 1 ×ˢ S) := fun q hq => ⟨hst _ hq.1 _ ⟨hq.2.1.1.le, hq.2.1.2⟩, hq.2.2⟩
      have hc3 : ContinuousOn (fun q : ℝ × ℝ × X => ker q.2.1) (Set.Icc 0 1 ×ˢ Set.Ioc 0 1 ×ˢ S) := (hker.comp (by fun_prop)).continuousOn
      exact hc3.mul ((hRc.comp hc2 hm2).mul (hA.1.comp hc2 hm2))
    · intro s hs τ hτ
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
      exact (differentiableOn_const _).mul ((hRd _ (hst s hs τ hτ')).mul (hA.2.1 _ (hst s hs τ hτ')))
    · intro s hs τ hτ z hz
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
      exact hcomp s hs τ hτ' z hz _ _ (hAb A hA _ (hst s hs τ hτ') z hz)
  have hii : ∀ A : ℝ → F, ∀ z ∈ S, ContinuousOn A (Set.Icc 0 1) → ∀ s ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun τ => ker τ * (R (s * τ) z * A (s * τ))) MeasureTheory.volume 0 1 := fun A z hz hA s hs => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hc2 : ContinuousOn (fun τ : ℝ => s * τ) (Set.Icc 0 1) := by fun_prop
    have hc4 : ContinuousOn (fun s : ℝ => R s z) (Set.Icc 0 1) := hRc.comp (f := fun s : ℝ => (s, z)) (by fun_prop) fun s hs => ⟨hs, hz⟩
    exact hker.continuousOn.mul ((hc4.comp hc2 fun τ hτ => hst s hs τ hτ).mul (hA.comp hc2 fun τ hτ => hst s hs τ hτ))
  have hdiffb : ∀ z ∈ S, ∀ A A' : ℝ → F, ContinuousOn A (Set.Icc 0 1) → ContinuousOn A' (Set.Icc 0 1) → ∀ δ, 0 ≤ δ → (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s - A' s‖ ≤ δ) → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(p + (s : ℂ) • ∫ τ in (0 : ℝ)..1, ker τ * (R (s * τ) z * A (s * τ))) - (p + (s : ℂ) • ∫ τ in (0 : ℝ)..1, ker τ * (R (s * τ) z * A' (s * τ)))‖ ≤ δ / 2 := fun z hz A A' hA hA' δ hδ h3 s hs => by
    rw [add_sub_add_left_eq_sub, show ∀ X Y : F, (s : ℂ) • X - (s : ℂ) • Y = (s : ℂ) • (X - Y) from fun X Y => (smul_sub (s : ℂ) X Y).symm, ← intervalIntegral.integral_sub (hii A z hz hA s hs) (hii A' z hz hA' s hs), norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have h4 : ‖∫ τ in (0 : ℝ)..1, (ker τ * (R (s * τ) z * A (s * τ)) - ker τ * (R (s * τ) z * A' (s * τ)))‖ ≤ C * K * δ * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
      rw [← mul_sub, ← mul_sub]
      exact hcomp s hs τ hτ' z hz _ _ (h3 _ (hst s hs τ hτ'))
    rw [sub_zero, abs_one, mul_one] at h4
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (h4.trans (by nlinarith))
  have hsec : ∀ A ∈ HOLX.Cls S p (1 / 4), ∀ z ∈ S, ContinuousOn (fun s => A s z) (Set.Icc 0 1) := fun A hA z hz => hA.1.comp (f := fun s : ℝ => (s, z)) (by fun_prop) fun s hs => ⟨hs, hz⟩
  obtain ⟨A, hA, hfix⟩ := HOLX.fix (T := T) hSo (c := p) (ρ := 1 / 4) (by norm_num) (fun A hA => by
    obtain ⟨h3, h4⟩ := hint A hA
    refine ⟨?_, fun s hs => ?_, fun s hs z hz => ?_⟩
    · have h5 : ContinuousOn (fun q : ℝ × X => (q.1 : ℂ)) (Set.Icc 0 1 ×ˢ S) := by fun_prop
      exact continuousOn_const.add (h5.smul h3)
    · exact (differentiableOn_const _).add ((h4 s hs).const_smul (s : ℂ))
    · show ‖p + (s : ℂ) • _ - p‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have h4 : ‖∫ τ in (0 : ℝ)..1, hh A s τ z‖ ≤ C * K * (‖p‖ + 1) * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
        exact hcomp s hs τ hτ' z hz _ _ (hAb A hA _ (hst s hs τ hτ') z hz)
      rw [sub_zero, abs_one, mul_one] at h4
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (h4.trans hKC))
    (fun A hA A' hA' δ hδ h3 s hs z hz => hdiffb z hz _ _ (hsec A hA z hz) (hsec A' hA' z hz) δ hδ (fun s hs => h3 s hs z hz) s hs)
  have huq : ∀ z ∈ S, ∀ A A' : ℝ → F, ContinuousOn A (Set.Icc 0 1) → ContinuousOn A' (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, p + (s : ℂ) • ∫ τ in (0 : ℝ)..1, ker τ * (R (s * τ) z * A (s * τ)) = A s) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, p + (s : ℂ) • ∫ τ in (0 : ℝ)..1, ker τ * (R (s * τ) z * A' (s * τ)) = A' s) → ∀ s ∈ Set.Icc (0 : ℝ) 1, A s = A' s := fun z hz A A' hA hA' e1 e2 s hs => by
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ (hA.sub hA').norm
    have h3 := hdiffb z hz A A' hA hA' ‖A s₀ - A' s₀‖ (norm_nonneg _) (fun s hs => hmax hs) s₀ hs₀
    rw [e1 s₀ hs₀, e2 s₀ hs₀] at h3
    have h4 : ‖A s₀ - A' s₀‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have h5 : ‖A s - A' s‖ ≤ ‖A s₀ - A' s₀‖ := hmax hs
    rw [h4] at h5
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨A, hA, fun z hz h0 s hs => ?_, fun z hz s hs z' hz' hR' => ?_, ?_⟩
  · rw [← hfix s hs z hz]
    show p + (s : ℂ) • (∫ τ in (0 : ℝ)..1, ker τ * (R (s * τ) z * A (s * τ) z)) = p
    simp only [h0, zero_mul, mul_zero, intervalIntegral.integral_zero, smul_zero, add_zero]
  · have := huq _ hz' (fun σ => A σ z') (fun σ => A (s * σ) z) (hsec A hA _ hz') ((hsec A hA z hz).comp (f := fun σ : ℝ => s * σ) (by fun_prop) fun σ hσ => hst s hs σ hσ) (fun σ hσ => hfix σ hσ _ hz') (fun σ hσ => ?_) 1 h1I
    · simpa using this
    · rw [← hfix (s * σ) (hst s hs σ hσ) z hz]
      show _ = p + ((s * σ : ℝ) : ℂ) • _
      congr 1
      rw [Complex.ofReal_mul, mul_comm (s : ℂ), mul_smul]
      refine congrArg (fun X : F => (σ : ℂ) • X) ((intervalIntegral.integral_congr fun τ _ => ?_).trans (intervalIntegral.integral_smul (s : ℂ) (fun τ => hh A (s * σ) τ z)))
      show ker τ * (R (σ * τ) z' * A (s * (σ * τ)) z) = (s : ℂ) • (ker τ * (R (s * σ * τ) z * A (s * σ * τ) z))
      rw [hR', ← mul_assoc s σ τ, smul_mul_assoc, mul_smul_comm]
  · intro z hz s hs
    let g : ℝ → F := fun σ => R σ z * A σ z
    have hg : ContinuousOn g (Set.Icc 0 1) := (hRc.comp (f := fun s : ℝ => (s, z)) (by fun_prop) fun s hs => ⟨hs, hz⟩).mul (hsec A hA z hz)
    let G₁ : ℝ → F := fun σ => p * g σ
    let G₂ : ℝ → F := fun σ => ((σ ^ lam : ℝ) : ℂ) • (q * g σ)
    have hG₁ : ContinuousOn G₁ (Set.Icc 0 1) := continuousOn_const.mul hg
    have hG₂ : ContinuousOn G₂ (Set.Icc 0 1) := (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hl.le)).continuousOn.smul (continuousOn_const.mul hg)
    have hI : ∀ {G : ℝ → F}, ContinuousOn G (Set.Icc 0 1) → ∀ s ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable G MeasureTheory.volume 0 s := fun {G} hG s hs => by
      refine (hG.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hs.1.le]; exact Set.Icc_subset_Icc_right hs.2.le
    have hDI : ∀ {G : ℝ → F}, ContinuousOn G (Set.Icc 0 1) → HasDerivAt (fun s => ∫ σ in (0 : ℝ)..s, G σ) (G s) s := fun {G} hG =>
      intervalIntegral.integral_hasDerivAt_right (hI hG s hs) ((hG.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs) (hG.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hform : ∀ s ∈ Set.Ioo (0 : ℝ) 1, A s z = p + (∫ σ in (0 : ℝ)..s, G₁ σ) + ((s ^ (-lam) : ℝ) : ℂ) • ∫ σ in (0 : ℝ)..s, G₂ σ := fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      rw [← hfix s hs' z hz]
      show p + (s : ℂ) • _ = _
      have h3 : ∫ τ in (0 : ℝ)..1, hh A s τ z = ∫ τ in (0 : ℝ)..1, (fun σ => G₁ σ + ((s ^ (-lam) : ℝ) : ℂ) • G₂ σ) (s * τ) := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [Set.uIcc_of_le zero_le_one] at hτ
        show (p + ((τ ^ lam : ℝ) : ℂ) • q) * g (s * τ) = p * g (s * τ) + ((s ^ (-lam) : ℝ) : ℂ) • ((((s * τ) ^ lam : ℝ) : ℂ) • (q * g (s * τ)))
        have e0 : s ^ (-lam) * (s * τ) ^ lam = τ ^ lam := by rw [Real.mul_rpow hs.1.le hτ.1, ← mul_assoc, ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [add_mul, smul_mul_assoc, smul_smul, ← Complex.ofReal_mul, e0]
      have h4 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun σ => G₁ σ + ((s ^ (-lam) : ℝ) : ℂ) • G₂ σ) hs.1.ne'
      rw [mul_zero, mul_one] at h4
      have h6 : ∫ σ in (0 : ℝ)..s, (G₁ σ + ((s ^ (-lam) : ℝ) : ℂ) • G₂ σ) = (∫ σ in (0 : ℝ)..s, G₁ σ) + ((s ^ (-lam) : ℝ) : ℂ) • ∫ σ in (0 : ℝ)..s, G₂ σ :=
        (intervalIntegral.integral_add (hI hG₁ s hs) ((hI hG₂ s hs).smul _)).trans (congrArg (fun X : F => (∫ σ in (0 : ℝ)..s, G₁ σ) + X) (intervalIntegral.integral_smul ((s ^ (-lam) : ℝ) : ℂ) G₂))
      refine (congrArg (fun X : F => p + (s : ℂ) • X) (h3.trans (h4.trans (congrArg (fun X : F => (s⁻¹ : ℝ) • X) h6)))).trans ?_
      rw [add_assoc]
      exact congrArg (fun X : F => p + X) (sm_inv hs.1.ne' _)
    have hd1 : HasDerivAt (fun s : ℝ => ((s ^ (-lam) : ℝ) : ℂ)) ((-lam * s ^ (-lam - 1) : ℝ) : ℂ) s := (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).ofReal_comp
    have hd2 := ((hDI hG₁).const_add p).add (hd1.smul (hDI hG₂))
    have hev : (fun s => A s z) =ᶠ[𝓝 s] fun s => p + (∫ σ in (0 : ℝ)..s, G₁ σ) + ((s ^ (-lam) : ℝ) : ℂ) • ∫ σ in (0 : ℝ)..s, G₂ σ := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using hform t ht
    refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
    have hQP : q * p = 0 := by rw [hq, sub_mul, hp, one_mul, sub_self]
    have hQQ : q * q = q := by nth_rewrite 2 [hq]; rw [mul_sub, hQP, sub_zero, mul_one]
    have hcI : ∀ {G : ℝ → F}, IntervalIntegrable G MeasureTheory.volume 0 s → q * (∫ σ in (0 : ℝ)..s, G σ) = ∫ σ in (0 : ℝ)..s, q * G σ := fun {G} hG => by
      exact ((ContinuousLinearMap.mul ℂ F q).intervalIntegral_comp_comm hG).symm
    have hQA : q * A s z = ((s ^ (-lam) : ℝ) : ℂ) • ∫ σ in (0 : ℝ)..s, G₂ σ := by
      rw [hform s hs, mul_add, mul_add, hQP, mul_smul_comm, hcI (hI hG₁ s hs), hcI (hI hG₂ s hs), zero_add]
      have e1 : ∀ σ, q * G₁ σ = 0 := fun σ => by show q * (p * g σ) = 0; rw [← mul_assoc, hQP, zero_mul]
      have e2 : ∀ σ, q * G₂ σ = G₂ σ := fun σ => by show q * (_ • (q * g σ)) = _ • (q * g σ); rw [mul_smul_comm, ← mul_assoc, hQQ]
      simp only [e1, e2, intervalIntegral.integral_zero, zero_add]
    rw [hQA]
    show G₁ s + (((s ^ (-lam) : ℝ) : ℂ) • G₂ s + ((-lam * s ^ (-lam - 1) : ℝ) : ℂ) • ∫ σ in (0 : ℝ)..s, G₂ σ) = g s - _
    have e3 : ((s ^ (-lam) : ℝ) : ℂ) • G₂ s = q * g s := by
      show _ • (((s ^ lam : ℝ) : ℂ) • (q * g s)) = _
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]
    have e4 : G₁ s + q * g s = g s := by
      show p * g s + q * g s = g s
      rw [← add_mul, hq, add_sub_cancel, one_mul]
    rw [e3, ← add_assoc, e4]
    refine sm_sub (g s) (∫ σ in (0 : ℝ)..s, G₂ σ) _ _ _ ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]; congr 1
    rw [Real.rpow_sub_one hs.1.ne']; ring

end GFIX

end Part_GFIX

section Part_LF1

set_option linter.all false

open Topology Filter

namespace LF

/-- a finite set of forms and vectors, closed under its reflections, with the sum rule (all roots, each `m` times) -/
structure RS {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ι → E →L[ℂ] ℂ) (v : ι → E) (s : ι → ι → ι) (h : ℝ) : Prop where
  one : ∀ i, a i (v i) = 1
  sym : ∀ i j, a i (v j) = a j (v i)
  inv : ∀ i j, s i (s i j) = j
  ref : ∀ i j x, a (s i j) x = a j x - 2 * a j (v i) * a i x
  rev : ∀ i j, v (s i j) = v j - (2 * a j (v i)) • v i
  cas : ∀ x, ∑ i, a i x • v i = (h : ℂ) • x
  pos : 0 < h

section Op

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ι → E →L[ℂ] ℂ) (v : ι → E)

/-- `Σ_{i ∈ p} (1/2) (a_i ξ / a_i x) a_i(·) v_i` -/
noncomputable def OP (p : Finset ι) (x : E) : E →L[ℂ] E →L[ℂ] E := ∑ i ∈ p, ((1 / 2 : ℂ) * (a i x)⁻¹) • (a i).smulRight ((a i).smulRight (v i))

theorem OP_apply (p : Finset ι) (x ξ η : E) : OP a v p x ξ η = ∑ i ∈ p, ((1 / 2 : ℂ) * (a i ξ / a i x) * a i η) • v i := by
  simp only [OP, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by congr 1; ring

theorem deriv_aux {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : ι → G) {p : Finset ι} {x : E} (hx : ∀ i ∈ p, a i x ≠ 0) :
    HasFDerivAt (fun z => ∑ i ∈ p, ((1 / 2 : ℂ) * (a i z)⁻¹) • C i) (∑ i ∈ p, ContinuousLinearMap.smulRight (((1 / 2 : ℂ) * -(a i x ^ 2)⁻¹) • a i : E →L[ℂ] ℂ) (C i)) x := by
  refine HasFDerivAt.fun_sum fun i hi => ?_
  have h2 : HasFDerivAt (fun z => (1 / 2 : ℂ) * (a i z)⁻¹) (((1 / 2 : ℂ) * -(a i x ^ 2)⁻¹) • a i : E →L[ℂ] ℂ) x :=
    ((hasDerivAt_inv (hx i hi)).const_mul (1 / 2 : ℂ)).comp_hasFDerivAt x (a i).hasFDerivAt
  exact h2.smul_const _

theorem OP_deriv {p : Finset ι} {x : E} (hx : ∀ i ∈ p, a i x ≠ 0) :
    HasFDerivAt (OP a v p) (∑ i ∈ p, ContinuousLinearMap.smulRight ((((1 / 2 : ℂ) * -(a i x ^ 2)⁻¹) • a i : E →L[ℂ] ℂ)) ((a i).smulRight ((a i).smulRight (v i)) : E →L[ℂ] E →L[ℂ] E)) x :=
  deriv_aux (G := E →L[ℂ] E →L[ℂ] E) a (fun i => (a i).smulRight ((a i).smulRight (v i))) hx

theorem OP_symm {p : Finset ι} {x : E} (hx : ∀ i ∈ p, a i x ≠ 0) (ξ η : E) : fderiv ℂ (OP a v p) x ξ η = fderiv ℂ (OP a v p) x η ξ := by
  rw [(OP_deriv a v hx).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_smul]
  exact Finset.sum_congr rfl fun b _ => by ext; simp only [smul_eq_mul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]; congr 1; ring

theorem OP_diff {p : Finset ι} {x : E} (hx : ∀ i ∈ p, a i x ≠ 0) : DifferentiableAt ℂ (OP a v p) x := (OP_deriv a v hx).differentiableAt

variable {a v} {s : ι → ι → ι} {h : ℝ}

theorem RS.sep (H : RS a v s h) {x y : E} (hx : ∀ i, a i x = a i y) : x = y := by
  have h1 : (h : ℂ) ≠ 0 := by exact_mod_cast H.pos.ne'
  refine smul_right_injective E h1 ?_
  show (h : ℂ) • x = (h : ℂ) • y
  rw [← H.cas x, ← H.cas y]
  exact Finset.sum_congr rfl fun i _ => by rw [hx]

theorem RS.comm [FiniteDimensional ℂ E] (H : RS a v s h) {x : E} (hx : ∀ i, a i x ≠ 0) (ξ η : E) : OP a v Finset.univ x ξ ∘L OP a v Finset.univ x η = OP a v Finset.univ x η ∘L OP a v Finset.univ x ξ := by
  have key : ∀ (ξ : E) (φ : E →L[ℂ] ℂ), CLSOL.Ac a (CLSOL.Po a v) x ξ φ = φ ∘L OP a v Finset.univ x ξ := fun ξ φ => by
    ext η
    rw [CLSOL.Ac_apply, ContinuousLinearMap.comp_apply, OP_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  ext w
  refine H.sep fun i => ?_
  set φ := a i
  have h4 := CLSOL.Ac_comm a v s H.one H.sym H.inv H.ref H.rev hx η ξ φ
  simp only [key] at h4
  exact congrArg (fun ψ : E →L[ℂ] ℂ => ψ w) h4

end Op

section Sub

variable {ι E ι' E' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- **a component at the point `z`**: `(a', v')` is a system on `E'`, embedded by `em` with the projection `pr`; each form `a i` with `a i z = 0` comes from it or is `0` on `E'`; the system `(a', v')` is connected -/
structure Cmp (a : ι → E →L[ℂ] ℂ) (v : ι → E) (s : ι → ι → ι) (h : ℝ) (a' : ι' → E' →L[ℂ] ℂ) (v' : ι' → E') (s' : ι' → ι' → ι') (h' : ℝ) (j : ι' → ι) (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) : Prop where
  big : RS a v s h
  sml : RS a' v' s' h'
  jin : Function.Injective j
  pe : ∀ e, pr (em e) = e
  av : ∀ i x, a (j i) x = a' i (pr x)
  ve : ∀ i, v (j i) = em (v' i)
  prz : pr z = 0
  oth : ∀ i, a i z = 0 → i ∉ Set.range j → ∀ e, a i (em e) = 0
  con : ∀ c : ι' → ℂ, (∀ i k, a' i (v' k) ≠ 0 → c i = c k) → ∀ i k, c i = c k
  ne : Nonempty ι'

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {a' : ι' → E' →L[ℂ] ℂ} {v' : ι' → E'} {s' : ι' → ι' → ι'} {h' : ℝ} {j : ι' → ι} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E}

open Classical in
/-- the far forms -/
noncomputable def Kf (a : ι → E →L[ℂ] ℂ) (z : E) : Finset ι := Finset.univ.filter fun i => a i z ≠ 0

theorem mem_Kf {i : ι} : i ∈ Kf a z ↔ a i z ≠ 0 := by simp [Kf]

variable (C : Cmp a v s h a' v' s' h' j em pr z)

include C

theorem Cmp.jz (i : ι') : a (j i) z = 0 := by rw [C.av, C.prz, map_zero]

theorem Cmp.je (i : ι') (e : E') : a (j i) (em e) = a' i e := by rw [C.av, C.pe]

/-- the forms that vanish at `z` and do not come from `E'`: their vectors have no part in `E'` -/
theorem Cmp.oth2 {i : ι} (hi : a i z = 0) (hr : i ∉ Set.range j) : pr (v i) = 0 := C.sml.sep fun k => by
  rw [map_zero, ← C.av, C.big.sym, C.ve, C.oth i hi hr]

open Classical in
/-- a sum over all forms in three parts -/
theorem Cmp.split {G : Type} [AddCommMonoid G] (F : ι → G) : ∑ i, F i = ∑ i ∈ Kf a z, F i + (∑ i, F (j i) + ∑ i ∈ Finset.univ.filter (fun i => a i z = 0 ∧ i ∉ Set.range j), F i) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a i z ≠ 0) F]
  refine congrArg (fun X => ∑ i ∈ Kf a z, F i + X) ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => ¬ a i z ≠ 0) (fun i => i ∈ Set.range j) F]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := j) fun x _ y _ h => C.jin h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Set.mem_range, Finset.mem_image]
    exact ⟨fun h => h.2, fun ⟨k, hk⟩ => ⟨by rw [← hk]; exact C.jz k, k, hk⟩⟩
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]

/-- **the number of the far forms** on `E'` -/
theorem Cmp.scal (i₀ : ι') {y ξ : E} (hy : pr y = 0) (hξ : pr ξ = 0) (x : E) :
    pr (OP a v (Kf a z) y ξ x) = (∑ i ∈ Kf a z, (1 / 2 : ℂ) * (a i ξ / a i y) * a i (v (j i₀)) ^ 2) • pr x := by
  set L := OP a v (Kf a z) y ξ with hL
  have ay : ∀ k, a (j k) y = 0 := fun k => by rw [C.av, hy, map_zero]
  have aξ : ∀ k, a (j k) ξ = 0 := fun k => by rw [C.av, hξ, map_zero]
  have b1 : ∀ k i, a (s (j k) i) y = a i y := fun k i => by rw [C.big.ref, ay, mul_zero, sub_zero]
  have b2 : ∀ k i, a (s (j k) i) ξ = a i ξ := fun k i => by rw [C.big.ref, aξ, mul_zero, sub_zero]
  have b3 : ∀ k i, a (s (j k) i) z = a i z := fun k i => by rw [C.big.ref, C.jz, mul_zero, sub_zero]
  have h1 : ∀ k x, L (x - (2 * a (j k) x) • v (j k)) = L x - (2 * a (j k) (L x)) • v (j k) := fun k x => by
    have e1 : L (x - (2 * a (j k) x) • v (j k)) = ∑ i ∈ Kf a z, ((1 / 2 : ℂ) * (a i ξ / a i y) * a (s (j k) i) x) • v i := by
      rw [hL, OP_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      rw [map_sub, map_smul, C.big.ref, smul_eq_mul]; ring
    have e2 : ∑ i ∈ Kf a z, ((1 / 2 : ℂ) * (a i ξ / a i y) * a (s (j k) i) x) • v i = ∑ i ∈ Kf a z, ((1 / 2 : ℂ) * (a i ξ / a i y) * a i x) • v (s (j k) i) := by
      refine Finset.sum_nbij' (s (j k)) (s (j k)) (fun i hi => ?_) (fun i hi => ?_) (fun i _ => C.big.inv _ _) (fun i _ => C.big.inv _ _) fun i _ => ?_
      · rw [mem_Kf, b3]; exact mem_Kf.1 hi
      · rw [mem_Kf, b3]; exact mem_Kf.1 hi
      · rw [C.big.inv, b1, b2]
    rw [e1, e2, hL, OP_apply, map_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.big.rev, map_smul, C.big.sym (j k) i, smul_sub, smul_smul, smul_eq_mul]; congr 2; ring
  have h2 : ∀ k x, a (j k) x • L (v (j k)) = a (j k) (L x) • v (j k) := fun k x => by
    have h3 := h1 k x
    rw [map_sub, map_smul, sub_right_inj, mul_smul, mul_smul] at h3
    exact smul_right_injective E (two_ne_zero' ℂ) h3
  let c : ι' → ℂ := fun k => a (j k) (L (v (j k)))
  have h4 : ∀ k, L (v (j k)) = c k • v (j k) := fun k => by have := h2 k (v (j k)); rwa [C.big.one, one_smul] at this
  have h5 : ∀ k x, a (j k) (L x) = c k * a (j k) x := fun k x => by
    have h6 := congrArg (a (j k)) (h2 k x)
    rw [map_smul, map_smul, C.big.one, h4, map_smul, C.big.one] at h6
    simp only [smul_eq_mul, mul_one] at h6
    rw [← h6, mul_comm]
  have h7 : ∀ i k, c i = c k := C.con c fun i k hik => by
    have h8 := h5 i (v (j k))
    rw [h4 k, map_smul, smul_eq_mul, C.ve, C.je] at h8
    exact (mul_right_cancel₀ hik h8).symm
  have h9 : c i₀ = ∑ i ∈ Kf a z, (1 / 2 : ℂ) * (a i ξ / a i y) * a i (v (j i₀)) ^ 2 := by
    show a (j i₀) (L (v (j i₀))) = _
    rw [hL, OP_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, C.big.sym (j i₀) i]; ring
  refine C.sml.sep fun k => ?_
  rw [← C.av, h5 k, h7 k i₀, h9, map_smul, smul_eq_mul, C.av]

end Sub

end LF

end Part_LF1

section Part_LF2

set_option linter.all false

open Topology Filter Set

namespace LF

theorem nsr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : ℝ) (v : E) : ‖(s : ℂ) • v‖ = |s| * ‖v‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **uniqueness along a path**: `e' = h - (lam/t) q e`, `h` small against `e`, `e → 0`: then `e = 0` -/
theorem uniB {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {q : G →L[ℂ] G} (hq : ∀ x, q (q x) = q x) {cp cq lam K : ℝ} (hcp : ∀ x, ‖x - q x‖ ≤ cp * ‖x‖) (hcq : ∀ x, ‖q x‖ ≤ cq * ‖x‖) (hp0 : 0 ≤ cp) (hq0 : 0 ≤ cq)
    (hl : 0 < lam) (hK0 : 0 ≤ K) (hK : K * (cp + cq) ≤ 1 / 2) {e h : ℝ → G}
    (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt e (h t - ((lam / t : ℝ) : ℂ) • q (e t)) t) (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, ‖h t‖ ≤ K * ‖e t‖) (h0 : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, e t = 0 := by
  intro T hT
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ‖e t‖ ≤ A := by
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖e t‖ < 1 := by
      have := h0.norm; rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    obtain ⟨δ, hδ, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
    have hδ0 : (0 : ℝ) < δ := hδ
    have hc : ContinuousOn e (Icc (min (δ / 2) T) T) := fun t ht => (h1 t ⟨(lt_min (by linarith) hT.1).trans_le ht.1, ht.2.trans_lt hT.2⟩).continuousAt.continuousWithinAt
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨max A 1, zero_le_one.trans (le_max_right _ _), fun t ht => ?_⟩
    rcases lt_or_ge t (min (δ / 2) T) with h | h
    · exact (h4 ⟨ht.1, h.trans_le ((min_le_left _ _).trans (by linarith))⟩ : ‖e t‖ < 1).le.trans (le_max_right _ _)
    · exact (hA t ⟨h, ht.2⟩).trans (le_max_left _ _)
  have key : ∀ A : ℝ, 0 ≤ A → (∀ t ∈ Ioc 0 T, ‖e t‖ ≤ A) → ∀ t ∈ Ioc 0 T, ‖e t‖ ≤ A / 2 := fun A hA0 hA t ht => by
    have ht1 : ∀ s ∈ Ioc 0 t, s ∈ Ioo (0 : ℝ) 1 := fun s hs => ⟨hs.1, (hs.2.trans ht.2).trans_lt hT.2⟩
    have hhb : ∀ s ∈ Ioc 0 t, ‖h s‖ ≤ K * A := fun s hs => (h2 s (ht1 s hs)).trans (mul_le_mul_of_nonneg_left (hA s ⟨hs.1, hs.2.trans ht.2⟩) hK0)
    have hKA : 0 ≤ K * A := mul_nonneg hK0 hA0
    have hqd : ∀ s ∈ Ioc 0 t, HasDerivAt (fun s => q (e s)) (q (h s) - ((lam / s : ℝ) : ℂ) • q (e s)) s := fun s hs => by
      have := (q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h1 s (ht1 s hs))
      refine this.congr_deriv ?_
      show q (h s - _) = _
      rw [map_sub, map_smul, hq]
    have hqt : Tendsto (fun s => q (e s)) (𝓝[>] 0) (𝓝 0) := by have := (q.continuous.tendsto 0).comp h0; rwa [map_zero] at this
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1
    have p1 : ‖e t - q (e t)‖ ≤ cp * (K * A) := by
      have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(e t - q (e t)) - (e ε - q (e ε))‖ ≤ cp * (K * A) := by
        filter_upwards [hev] with ε hε
        have h5 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => e s - q (e s)) (f' := fun s => h s - q (h s)) (a := ε) (b := t) (C := cp * (K * A))
          (fun s hs => (((h1 s (ht1 s ⟨hε.1.trans_le hs.1, hs.2⟩)).sub (hqd s ⟨hε.1.trans_le hs.1, hs.2⟩)).congr_deriv (by abel)).hasDerivWithinAt)
          (fun s hs => (hcp _).trans (mul_le_mul_of_nonneg_left (hhb s ⟨hε.1.trans_le hs.1, hs.2.le⟩) hp0)) t ⟨hε.2.le, le_rfl⟩
        refine h5.trans (mul_le_of_le_one_right (mul_nonneg hp0 hKA) ?_)
        linarith [hε.1, ht.2, hT.2]
      have h6 : Tendsto (fun ε => ‖(e t - q (e t)) - (e ε - q (e ε))‖) (𝓝[>] 0) (𝓝 ‖(e t - q (e t)) - (0 - 0)‖) := (tendsto_const_nhds.sub (h0.sub hqt)).norm
      rw [sub_zero, sub_zero] at h6
      exact le_of_tendsto h6 h4
    have p2 : ‖q (e t)‖ ≤ cq * (K * A) := by
      have htl : 0 < t ^ lam := Real.rpow_pos_of_pos ht.1 _
      have hd : ∀ s ∈ Ioc 0 t, HasDerivAt (fun s => ((s ^ lam : ℝ) : ℂ) • q (e s)) (((s ^ lam : ℝ) : ℂ) • q (h s)) s := fun s hs => by
        have h7 : HasDerivAt (fun s : ℝ => ((s ^ lam : ℝ) : ℂ)) ((lam * s ^ (lam - 1) : ℝ) : ℂ) s := (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).ofReal_comp
        refine (h7.smul (hqd s hs)).congr_deriv ?_
        have h8 : s ^ lam * (lam / s) = lam * s ^ (lam - 1) := by rw [Real.rpow_sub_one hs.1.ne']; ring
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, h8]; abel
      have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖((t ^ lam : ℝ) : ℂ) • q (e t) - ((ε ^ lam : ℝ) : ℂ) • q (e ε)‖ ≤ t ^ lam * (cq * (K * A)) := by
        filter_upwards [hev] with ε hε
        have h5 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => ((s ^ lam : ℝ) : ℂ) • q (e s)) (f' := fun s => ((s ^ lam : ℝ) : ℂ) • q (h s)) (a := ε) (b := t) (C := t ^ lam * (cq * (K * A)))
          (fun s hs => (hd s ⟨hε.1.trans_le hs.1, hs.2⟩).hasDerivWithinAt)
          (fun s hs => by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hε.1.le.trans hs.1) _)]
            exact mul_le_mul (Real.rpow_le_rpow (hε.1.le.trans hs.1) hs.2.le hl.le) ((hcq _).trans (mul_le_mul_of_nonneg_left (hhb s ⟨hε.1.trans_le hs.1, hs.2.le⟩) hq0)) (norm_nonneg _) htl.le) t ⟨hε.2.le, le_rfl⟩
        refine h5.trans (mul_le_of_le_one_right (mul_nonneg htl.le (mul_nonneg hq0 hKA)) ?_)
        linarith [hε.1, ht.2, hT.2]
      have h6 : Tendsto (fun ε : ℝ => ((ε ^ lam : ℝ) : ℂ) • q (e ε)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun ε => ‖q (e ε)‖) ?_ (by simpa using hqt.norm)
        filter_upwards [hev] with ε hε
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hε.1.le (by linarith [hε.2, ht.2, hT.2]) hl.le)
      have h9 := (tendsto_const_nhds (x := ((t ^ lam : ℝ) : ℂ) • q (e t))).sub h6 |>.norm
      rw [sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg htl.le] at h9
      exact le_of_mul_le_mul_left (le_of_tendsto h9 h4) htl
    calc ‖e t‖ = ‖(e t - q (e t)) + q (e t)‖ := by rw [sub_add_cancel]
      _ ≤ cp * (K * A) + cq * (K * A) := (norm_add_le _ _).trans (add_le_add p1 p2)
      _ = K * (cp + cq) * A := by ring
      _ ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right hK hA0
      _ = A / 2 := by ring
  have h3 : ∀ n : ℕ, ∀ t ∈ Ioc 0 T, ‖e t‖ ≤ A * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simpa using hA
    | succ n ih => intro t ht; have := key _ (by positivity) ih t ht; rw [pow_succ]; linarith
  have h4 : Tendsto (fun n : ℕ => A * (1 / 2 : ℝ) ^ n) atTop (𝓝 (A * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A
  rw [mul_zero] at h4
  exact norm_le_zero_iff.1 (ge_of_tendsto' h4 fun n => h3 n T ⟨hT.1, le_rfl⟩)

/-- the gauge theorem with the factors on the right -/
theorem gfixR {X F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [ProperSpace X] [NormedRing F] [NormOneClass F] [NormedAlgebra ℂ F] [CompleteSpace F]
    {S : Set X} (hSo : IsOpen S) {p : F} (hp : p * p = p) {lam : ℝ} (hl : 0 < lam) {R : ℝ → X → F} {K : ℝ} (hK : 0 ≤ K)
    (hRc : ContinuousOn (fun q : ℝ × X => R q.1 q.2) (Set.Icc 0 1 ×ˢ S)) (hRd : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (R s) S)
    (hR : ∀ z ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖R s z‖ ≤ K) (hKC : (‖p‖ + ‖1 - p‖) * K * (‖p‖ + 1) ≤ 1 / 4) :
    ∃ A : ℝ → X → F, DifferentiableOn ℂ (A 1) S ∧ (∀ z ∈ S, (∀ s, R s z = 0) → A 1 z = p) ∧
      (∀ z ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z' ∈ S, (∀ σ, R σ z' = (s : ℂ) • R (s * σ) z) → A 1 z' = A s z) ∧
      ∀ z ∈ S, ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => A s z) (A s z * R s z - ((lam / s : ℝ) : ℂ) • (A s z * (1 - p))) s := by
  let op : F ≃L[ℂ] Fᵐᵒᵖ := MulOpposite.opContinuousLinearEquiv ℂ
  have hopn : ∀ X : F, ‖MulOpposite.op X‖ = ‖X‖ := fun X => rfl
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨A, hA, hz0, hpa, hode⟩ := GFIX.gfix (F := Fᵐᵒᵖ) (p := MulOpposite.op p) (R := fun s x => MulOpposite.op (R s x)) hSo (by rw [← MulOpposite.op_mul, hp]) hl hK
    (MulOpposite.continuous_op.comp_continuousOn hRc) (fun s hs => op.differentiable.comp_differentiableOn (hRd s hs)) (fun x hx s hs => (hopn _).trans_le (hR x hx s hs))
    (by rw [hopn, ← MulOpposite.op_one, ← MulOpposite.op_sub, hopn]; exact hKC)
  refine ⟨fun s x => MulOpposite.unop (A s x), op.symm.differentiable.comp_differentiableOn (hA.2.1 1 h1I), fun z hz h0 => ?_, fun z hz s hs z' hz' h => ?_, fun z hz s hs => ?_⟩
  · have := hz0 z hz (fun s => by show MulOpposite.op (R s z) = 0; rw [h0, MulOpposite.op_zero]) 1 h1I
    show MulOpposite.unop (A 1 z) = p
    rw [this]; rfl
  · exact congrArg MulOpposite.unop (hpa z hz s hs z' hz' fun σ => by show MulOpposite.op (R σ z') = _; rw [h]; rfl)
  · exact (op.symm.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hode z hz s hs)

section Path

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] (em : E' →L[ℂ] E) (pr : E →L[ℂ] E')

/-- the point `y + s v` for `x = y + v`, `v = em (pr x)` -/
noncomputable def pth (x : E) (s : ℝ) : E := (x - em (pr x)) + (s : ℂ) • em (pr x)

/-- the neighbourhoods of `z` -/
def BB (z : E) (r : ℝ) : Set E := {x | ‖pr x‖ < r ∧ ‖x - em (pr x) - z‖ < r}

variable {em pr}

theorem BB_open (z : E) (r : ℝ) : IsOpen (BB em pr z r) := by
  have h1 : IsOpen {x : E | ‖pr x‖ < r} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {x : E | ‖x - em (pr x) - z‖ < r} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem BB_mono {z : E} {r r' : ℝ} (h : r ≤ r') : BB em pr z r ⊆ BB em pr z r' := fun x hx => ⟨hx.1.trans_le h, hx.2.trans_le h⟩

theorem pth_one (x : E) : pth em pr x 1 = x := by simp [pth]

theorem pth_zero (x : E) : pth em pr x 0 = x - em (pr x) := by simp [pth]

theorem pth_cont (x : E) : Continuous (pth em pr x) := by unfold pth; fun_prop

theorem pth_d (x : E) (t : ℝ) : HasDerivAt (pth em pr x) (em (pr x)) t := by
  have h5 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h6 := (h5.smul_const (em (pr x))).const_add (x - em (pr x))
  rw [one_smul] at h6; exact h6

variable (hpe : ∀ e, pr (em e) = e)

include hpe

theorem pr_pth (x : E) (s : ℝ) : pr (pth em pr x s) = (s : ℂ) • pr x := by simp [pth, hpe]

theorem Q_pth (x : E) (s : ℝ) : pth em pr x s - em (pr (pth em pr x s)) = x - em (pr x) := by rw [pr_pth hpe, map_smul, pth, add_sub_cancel_right]

theorem pth_pth (x : E) (s t : ℝ) : pth em pr (pth em pr x s) t = pth em pr x (s * t) := by
  rw [pth, Q_pth hpe, pr_pth hpe, map_smul, smul_smul, pth, Complex.ofReal_mul, mul_comm (t : ℂ)]

theorem pth_mem {z x : E} {r : ℝ} (hx : x ∈ BB em pr z r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : pth em pr x s ∈ BB em pr z r := by
  refine ⟨?_, by rw [Q_pth hpe]; exact hx.2⟩
  rw [pr_pth hpe, nsr, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hx.1

omit hpe in
theorem BB_basis {z : E} (hz : pr z = 0) {O : Set E} (hO : O ∈ 𝓝 z) : ∃ r, 0 < r ∧ BB em pr z r ⊆ O := by
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨δ / (‖em‖ + 1), by positivity, fun x hx => h1 ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h2 : x - z = (x - em (pr x) - z) + em (pr x) := by abel
  have h3 : 0 < ‖em‖ + 1 := by positivity
  calc ‖x - z‖ ≤ ‖x - em (pr x) - z‖ + ‖em (pr x)‖ := by rw [h2]; exact norm_add_le _ _
    _ ≤ ‖x - em (pr x) - z‖ + ‖em‖ * ‖pr x‖ := by gcongr; exact em.le_opNorm _
    _ < δ / (‖em‖ + 1) + ‖em‖ * (δ / (‖em‖ + 1)) := add_lt_add_of_lt_of_le hx.2 (mul_le_mul_of_nonneg_left hx.1.le (norm_nonneg _))
    _ = δ := by field_simp; ring

theorem BB_self {z : E} (hz : pr z = 0) {r : ℝ} (hr : 0 < r) : z ∈ BB em pr z r := by constructor <;> simp [hz, hr]

end Path

section Gauge

variable {ι E ι' E' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- **the holomorphic gauge**: `N x : E → E'`; along the ray `y + s v` the row `s^(h'/2) N` solves the radial system -/
structure Gau (a : ι → E →L[ℂ] ℂ) (v : ι → E) (h' : ℝ) (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) (r : ℝ) (N : E → E →L[ℂ] E') : Prop where
  pos : 0 < r
  dom : ∀ x ∈ BB em pr z r, ∀ i ∈ Kf a z, a i x ≠ 0
  dif : DifferentiableOn ℂ N (BB em pr z r)
  bas : ∀ x ∈ BB em pr z r, pr x = 0 → N x = pr
  rad : ∀ x ∈ BB em pr z r, fderiv ℂ N x (em (pr x)) = N x ∘L OP a v (Kf a z) x (em (pr x)) - ((h' / 2 : ℝ) : ℂ) • (N x - (N x ∘L em) ∘L pr)
  sm : ∃ K, 0 ≤ K ∧ K * (‖em ∘L pr‖ + ‖(1 : E →L[ℂ] E) - em ∘L pr‖) ≤ 1 / 2 ∧ ∀ x ∈ BB em pr z r, ∀ s ∈ Icc (0 : ℝ) 1, ‖OP a v (Kf a z) (pth em pr x s) (em (pr x))‖ ≤ K

theorem Gau.mono {a : ι → E →L[ℂ] ℂ} {v : ι → E} {h' : ℝ} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r r' : ℝ} {N : E → E →L[ℂ] E'} (G : Gau a v h' em pr z r N) (h0 : 0 < r') (h : r' ≤ r) : Gau a v h' em pr z r' N :=
  ⟨h0, fun x hx => G.dom x (BB_mono h hx), G.dif.mono (BB_mono h), fun x hx => G.bas x (BB_mono h hx), fun x hx => G.rad x (BB_mono h hx), by
    obtain ⟨K, h1, h2, h3⟩ := G.sm; exact ⟨K, h1, h2, fun x hx => h3 x (BB_mono h hx)⟩⟩

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {a' : ι' → E' →L[ℂ] ℂ} {v' : ι' → E'} {s' : ι' → ι' → ι'} {h' : ℝ} {j : ι' → ι} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E}

theorem OP_smul (p : Finset ι) (c : ℂ) (x ξ : E) : OP a v p x (c • ξ) = c • OP a v p x ξ := map_smul _ _ _

theorem Kf_open : IsOpen {x : E | ∀ i ∈ Kf a z, a i x ≠ 0} := by
  have : {x : E | ∀ i ∈ Kf a z, a i x ≠ 0} = ⋂ i ∈ Kf a z, {x : E | a i x ≠ 0} := by ext; simp
  rw [this]; exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (a i).continuous continuous_const

theorem OP_vec (p : Finset ι) (x ξ : E) : OP a v p x ξ = ∑ i ∈ p, ((1 / 2 : ℂ) * (a i x)⁻¹ * a i ξ) • (a i).smulRight (v i) := by
  simp only [OP, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]

/-- the far part is bounded near `z` -/
theorem OP_bdd (hz : pr z = 0) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ r₀, 0 < r₀ ∧ ∀ x ∈ BB em pr z r₀, (∀ i ∈ Kf a z, a i x ≠ 0) ∧ ∀ ξ, ‖OP a v (Kf a z) x ξ‖ ≤ K₀ * ‖ξ‖ := by
  have hz1 : ∀ i ∈ Kf a z, a i z ≠ 0 := fun i hi => mem_Kf.1 hi
  let g : E → ℝ := fun x => ∑ i ∈ Kf a z, ‖(1 / 2 : ℂ) * (a i x)⁻¹‖ * (‖a i‖ * ‖(a i).smulRight (v i)‖)
  have hgc : ContinuousAt g z := tendsto_finsetSum _ fun i hi => ((continuousAt_const.mul ((a i).continuous.continuousAt.inv₀ (hz1 i hi))).norm).mul_const _
  have hg : ∀ x ξ, ‖OP a v (Kf a z) x ξ‖ ≤ g x * ‖ξ‖ := fun x ξ => by
    rw [OP_vec, Finset.sum_mul]
    refine (norm_sum_le (E := E →L[ℂ] E) (Kf a z) _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, norm_mul]
    have h5 := (a i).le_opNorm ξ
    calc _ ≤ ‖(1 / 2 : ℂ) * (a i x)⁻¹‖ * (‖a i‖ * ‖ξ‖) * ‖(a i).smulRight (v i)‖ := by gcongr
      _ = _ := by ring
  have h3 : ∀ᶠ x in 𝓝 z, g x < g z + 1 := hgc.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨r₀, hr₀, h4⟩ := BB_basis (em := em) hz (h3.and (Kf_open.mem_nhds hz1))
  exact ⟨g z + 1, add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one, r₀, hr₀, fun x hx => ⟨(h4 hx).2, fun ξ => (hg x ξ).trans (mul_le_mul_of_nonneg_right (h4 hx).1.le (norm_nonneg _))⟩⟩

set_option maxHeartbeats 1600000 in
theorem gauge_ex [FiniteDimensional ℂ E] (C : Cmp a v s h a' v' s' h' j em pr z) : ∃ r N, Gau a v h' em pr z r N := by
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨i₀⟩ := C.ne
  haveI : Nontrivial E := ⟨⟨v (j i₀), 0, fun h => by have := C.big.one (j i₀); rw [h, map_zero] at this; exact zero_ne_one this⟩⟩
  set P : E →L[ℂ] E := em ∘L pr with hP
  have hPa : ∀ x, P x = em (pr x) := fun x => rfl
  have hPP : P * P = P := ContinuousLinearMap.ext fun x => by show em (pr (em (pr x))) = em (pr x); rw [C.pe]
  set lam := h' / 2 with hlam
  have hl : 0 < lam := half_pos C.sml.pos
  set c := ‖P‖ + ‖(1 : E →L[ℂ] E) - P‖ with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨K₀, hK₀, r₀, hr₀, h2⟩ := OP_bdd (a := a) (v := v) (em := em) C.prz
  let D := K₀ * ‖em‖ * c * (‖P‖ + 1) + 1
  have hD : 0 < D := by positivity
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r, 0 < r ∧ r ≤ r₀ ∧ r * D ≤ 1 / 4 := ⟨min r₀ (1 / 4 / D), lt_min hr₀ (by positivity), min_le_left _ _, by
    calc _ ≤ 1 / 4 / D * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      _ = _ := by field_simp⟩
  set K := K₀ * (‖em‖ * r) with hKdef
  have hK : 0 ≤ K := by positivity
  have hKC : c * K * (‖P‖ + 1) ≤ 1 / 4 := by
    have : c * K * (‖P‖ + 1) = r * (D - 1) := by simp only [D, hKdef]; ring
    rw [this]; nlinarith
  have hKC' : c * K ≤ 1 / 4 := by
    have h3 : 0 ≤ c * K := by positivity
    nlinarith [norm_nonneg P]
  set S := BB em pr z r with hS
  have hSo : IsOpen S := BB_open z r
  have hdom : ∀ x ∈ S, ∀ i ∈ Kf a z, a i x ≠ 0 := fun x hx => (h2 x (BB_mono hr1 hx)).1
  have hR : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ‖OP a v (Kf a z) (pth em pr x s) (P x)‖ ≤ K := fun x hx s hs => by
    refine ((h2 _ (BB_mono hr1 (pth_mem C.pe hx hs))).2 _).trans (mul_le_mul_of_nonneg_left ?_ hK₀)
    exact (em.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx.1.le (norm_nonneg _))
  have hpd : ∀ s : ℝ, Differentiable ℂ fun x => pth em pr x s := fun s => by unfold pth; fun_prop
  have hRc : ContinuousOn (fun q : ℝ × E => OP a v (Kf a z) (pth em pr q.2 q.1) (P q.2)) (Icc 0 1 ×ˢ S) := by
    have h3 : ContinuousOn (fun q : ℝ × E => OP a v (Kf a z) (pth em pr q.2 q.1)) (Icc 0 1 ×ˢ S) := fun q hq =>
      ((OP_diff a v (hdom _ (pth_mem C.pe hq.2 hq.1))).continuousAt.comp (f := fun q : ℝ × E => pth em pr q.2 q.1) (by unfold pth; fun_prop)).continuousWithinAt
    exact h3.clm_apply (by fun_prop)
  have hRd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun x => OP a v (Kf a z) (pth em pr x s) (P x)) S := fun s hs x hx =>
    (((OP_diff a v (hdom _ (pth_mem C.pe hx hs))).comp (f := fun x => pth em pr x s) x (hpd s x)).clm_apply P.differentiableAt : DifferentiableAt ℂ (fun x => OP a v (Kf a z) (pth em pr x s) (P x)) x).differentiableWithinAt
  obtain ⟨A, hN₁, hz0, hpa, hode⟩ := gfixR (F := E →L[ℂ] E) (p := P) (R := fun s x => OP a v (Kf a z) (pth em pr x s) (P x)) hSo hPP hl hK hRc hRd hR hKC
  have hpath : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, A 1 (pth em pr x s) = A s x := fun x hx s hs => hpa x hx s hs _ (pth_mem C.pe hx hs) fun σ => by
    rw [pth_pth C.pe, hPa, pr_pth C.pe, map_smul, OP_smul]; rfl
  let N₁ : E → E →L[ℂ] E := A 1
  let post : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E') := ContinuousLinearMap.compL ℂ E E E' pr
  have hpost : ∀ X, post X = pr ∘L X := fun X => rfl
  have hrad : ∀ x ∈ S, fderiv ℂ N₁ x (P x) = N₁ x ∘L OP a v (Kf a z) x (P x) - ((lam : ℝ) : ℂ) • (N₁ x ∘L (1 - P)) := fun x hx => by
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, 1 < c ∧ pth em pr x c ∈ S := by
      have h4 : ∀ᶠ s in 𝓝 (1 : ℝ), pth em pr x s ∈ S := (pth_cont x).continuousAt.eventually (by show ∀ᶠ y in 𝓝 (pth em pr x 1), y ∈ S; rw [pth_one]; exact hSo.mem_nhds hx)
      obtain ⟨c, h5, h6⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
      exact ⟨c, h6, h5⟩
    have hc0 : 0 < c := by linarith
    have hs : c⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 hc0, inv_lt_one_of_one_lt₀ hc1⟩
    set x' := pth em pr x c with hx'
    have e1 : pth em pr x' c⁻¹ = x := by rw [hx', pth_pth C.pe, mul_inv_cancel₀ hc0.ne', pth_one]
    have h3 := hode x' hc2 c⁻¹ hs
    have h6 : HasFDerivAt N₁ (fderiv ℂ N₁ x) (pth em pr x' c⁻¹) := by
      rw [e1]; exact (hN₁.differentiableAt (hSo.mem_nhds hx)).hasFDerivAt
    have h7 := (h6.restrictScalars ℝ).comp_hasDerivAt c⁻¹ (pth_d x' c⁻¹)
    have h8 : (fun t => A t x') =ᶠ[𝓝 c⁻¹] fun t => N₁ (pth em pr x' t) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using (hpath x' hc2 t ⟨ht.1.le, ht.2.le⟩).symm
    have h9 : fderiv ℂ N₁ x (P x') = _ := (h7.congr_of_eventuallyEq h8).unique h3
    have h10 : P x = ((c⁻¹ : ℝ) : ℂ) • P x' := by
      have h12 := pr_pth (em := em) C.pe x' c⁻¹
      rw [e1] at h12; rw [hPa, h12, map_smul, hPa]
    have h11 : A c⁻¹ x' = A 1 x := by rw [← hpath x' hc2 _ ⟨hs.1.le, hs.2.le⟩, e1]
    rw [h10, map_smul, h9, OP_smul, h11, e1]
    have e9 : c⁻¹ * (lam / c⁻¹) = lam := by field_simp
    show ((c⁻¹ : ℝ) : ℂ) • (N₁ x ∘L OP a v (Kf a z) x (P x') - ((lam / c⁻¹ : ℝ) : ℂ) • (N₁ x ∘L (1 - P))) = _
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, e9, ContinuousLinearMap.comp_smul]
  refine ⟨r, fun x => post (N₁ x), hr, hdom, post.differentiable.comp_differentiableOn hN₁, fun x hx h0 => ?_, fun x hx => ?_, ⟨K, hK, by rw [mul_comm]; exact hKC'.trans (by norm_num), hR⟩⟩
  · have h3 := hz0 x hx (fun s => by
      show OP a v (Kf a z) _ (P x) = 0
      rw [hPa, h0, map_zero, map_zero])
    show pr ∘L A 1 x = pr
    rw [h3]; ext w; show pr (em (pr w)) = pr w; rw [C.pe]
  · have h3 : HasFDerivAt (fun x => post (N₁ x)) (post ∘L fderiv ℂ N₁ x) x := post.hasFDerivAt.comp x (hN₁.differentiableAt (hSo.mem_nhds hx)).hasFDerivAt
    rw [h3.fderiv]
    show post (fderiv ℂ N₁ x (P x)) = _
    rw [hrad x hx, map_sub, map_smul]
    refine congrArg₂ (· - ·) rfl (congrArg _ ?_)
    ext w; show pr (N₁ x (w - em (pr w))) = pr (N₁ x w) - pr (N₁ x (em (pr w))); rw [map_sub, map_sub]

end Gauge

end LF

end Part_LF2

section Part_LF3

set_option linter.all false

open Topology Filter Set

namespace LF

variable {ι E ι' E' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E']

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {a' : ι' → E' →L[ℂ] ℂ} {v' : ι' → E'} {s' : ι' → ι' → ι'} {h' : ℝ} {j : ι' → ι} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r : ℝ} {N : E → E →L[ℂ] E'}

local notation "OO" => OP a v Finset.univ

theorem tcomp {F G H α : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H] {l : Filter α} {A : α → G →L[ℂ] H} {A₀ : G →L[ℂ] H} {D : α → F →L[ℂ] G} {D₀ : F →L[ℂ] G}
    (hA : Tendsto A l (𝓝 A₀)) (hD : Tendsto D l (𝓝 D₀)) : Tendsto (fun t => A t ∘L D t) l (𝓝 (A₀ ∘L D₀)) :=
  ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := F) (F := G) (G := H)).continuous.tendsto (A₀, D₀)).comp (hA.prodMk_nhds hD)

theorem tapp {F G α : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] {l : Filter α} {A : α → F →L[ℂ] G} {A₀ : F →L[ℂ] G} (hA : Tendsto A l (𝓝 A₀)) (x : F) : Tendsto (fun t => A t x) l (𝓝 (A₀ x)) :=
  ((ContinuousLinearMap.apply ℂ G x).continuous.tendsto A₀).comp hA

/-- the regular points -/
def Rg (a : ι → E →L[ℂ] ℂ) : Set E := {x | ∀ i, a i x ≠ 0}

theorem Rg_open : IsOpen (Rg a) := by
  have : Rg a = ⋂ i, {x : E | a i x ≠ 0} := by ext; simp [Rg]
  rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (a i).continuous continuous_const

theorem Rg_far {x : E} (hx : x ∈ Rg a) {p : Finset ι} : ∀ i ∈ p, a i x ≠ 0 := fun i _ => hx i

/-- the number of the far forms, `y = x - em (pr x)`, `η = ξ - em (pr ξ)` -/
noncomputable def cc (a : ι → E →L[ℂ] ℂ) (v : ι → E) (z : E) (i₀ : ι) (y η : E) : ℂ := ∑ i ∈ Kf a z, (1 / 2 : ℂ) * (a i η / a i y) * a i (v i₀) ^ 2

variable (C : Cmp a v s h a' v' s' h' j em pr z)

include C

/-- the forms that vanish at `z` and are not in the component do not see `E'` -/
theorem Cmp.D0 {i : ι} (hi : a i z = 0 ∧ i ∉ Set.range j) (e : E') : a i (em e) = 0 := C.oth i hi.1 hi.2 e

open Classical in
/-- the radial operator -/
theorem Cmp.rad {x : E} (hx : x ∈ Rg a) : OO x (em (pr x)) = OP a v (Kf a z) x (em (pr x)) + ((h' / 2 : ℝ) : ℂ) • (em ∘L pr) := by
  ext w
  rw [OP_apply, C.split, ContinuousLinearMap.add_apply, OP_apply]
  refine congrArg (fun X => _ + X) ?_
  rw [Finset.sum_eq_zero (s := Finset.univ.filter _) fun i hi => by rw [C.D0 (Finset.mem_filter.1 hi).2, zero_div, mul_zero, zero_mul, zero_smul], add_zero]
  have h2 : ∀ i, ((1 / 2 : ℂ) * (a (j i) (em (pr x)) / a (j i) x) * a (j i) w) • v (j i) = (1 / 2 : ℂ) • em (a' i (pr w) • v' i) := fun i => by
    rw [C.je, ← C.av, div_self (hx _), mul_one, C.av, C.ve, map_smul, smul_smul]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.smul_sum, ← map_sum, C.sml.cas, map_smul, smul_smul]
  show _ = ((h' / 2 : ℝ) : ℂ) • em (pr w)
  congr 1; push_cast; ring

variable (G : Gau a v h' em pr z r N)

include G

theorem Gau.rad' {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) : fderiv ℂ N x (em (pr x)) = N x ∘L OO x (em (pr x)) - ((h' / 2 : ℝ) : ℂ) • N x := by
  rw [G.rad x hx, C.rad hr, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, smul_sub]
  have : N x ∘L (em ∘L pr) = (N x ∘L em) ∘L pr := rfl
  rw [this]; abel

/-- `Z(x, ξ) = dN(x) ξ - N(x) Om(x) ξ` -/
noncomputable def ZZ (a : ι → E →L[ℂ] ℂ) (v : ι → E) (N : E → E →L[ℂ] E') (x ξ : E) : E →L[ℂ] E' := fderiv ℂ N x ξ - N x ∘L OP a v Finset.univ x ξ

variable [FiniteDimensional ℂ E] [CompleteSpace E']

omit C G in
theorem an {S : Set E} (hS : IsOpen S) (hN : DifferentiableOn ℂ N S) : AnalyticOnNhd ℂ N S := CLSOL.AN.analyticOnNhd_fd hN hS

omit C in
theorem Gau.dd {x : E} (hx : x ∈ BB em pr z r) : DifferentiableAt ℂ (fderiv ℂ N) x := ((an (BB_open z r) G.dif x hx).fderiv).differentiableAt

theorem ZZ_deriv {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) (ξ : E) :
    HasFDerivAt (fun x => ZZ a v N x ξ) (fderiv ℂ (fun x => ZZ a v N x ξ) x) x ∧
    fderiv ℂ (fun x => ZZ a v N x ξ) x (em (pr x)) = ZZ a v N x ξ ∘L OO x (em (pr x)) - ((h' / 2 : ℝ) : ℂ) • ZZ a v N x ξ - ZZ a v N x (em (pr ξ)) := by
  have hN : HasFDerivAt N (fderiv ℂ N x) x := (G.dif.differentiableAt ((BB_open z r).mem_nhds hx)).hasFDerivAt
  have hN2 : HasFDerivAt (fderiv ℂ N) (fderiv ℂ (fderiv ℂ N) x) x := (G.dd hx).hasFDerivAt
  have hO : HasFDerivAt OO (fderiv ℂ OO x) x := (OP_diff a v (Rg_far hr)).hasFDerivAt
  have hP : HasFDerivAt (fun x : E => em (pr x)) (em ∘L pr) x := (em ∘L pr).hasFDerivAt
  have h1 : HasFDerivAt (fun x => fderiv ℂ N x (em (pr x))) _ x := hN2.clm_apply hP
  have h2 : HasFDerivAt (fun x => N x ∘L OO x (em (pr x)) - ((h' / 2 : ℝ) : ℂ) • N x) _ x := (hN.clm_comp (hO.clm_apply hP)).sub (hN.const_smul ((h' / 2 : ℝ) : ℂ))
  have h3 : (fun x => fderiv ℂ N x (em (pr x))) =ᶠ[𝓝 x] fun x => N x ∘L OO x (em (pr x)) - ((h' / 2 : ℝ) : ℂ) • N x := by
    filter_upwards [(BB_open z r).mem_nhds hx, Rg_open.mem_nhds hr] with x' hx' hr' using G.rad' C hx' hr'
  have h4 := congrArg (fun L => L ξ) (h1.unique (h2.congr_of_eventuallyEq h3))
  have h5 : HasFDerivAt (fun x => ZZ a v N x ξ) _ x := (hN2.clm_apply (hasFDerivAt_const ξ x)).sub (hN.clm_comp (hO.clm_apply (hasFDerivAt_const ξ x)))
  refine ⟨by rw [h5.fderiv]; exact h5, ?_⟩
  rw [h5.fderiv]
  have hsym : fderiv ℂ (fderiv ℂ N) x ξ (em (pr x)) = fderiv ℂ (fderiv ℂ N) x (em (pr x)) ξ :=
    second_derivative_symmetric_of_eventually (f := N) (by filter_upwards [(BB_open z r).mem_nhds hx] with x' hx' using (G.dif.differentiableAt ((BB_open z r).mem_nhds hx')).hasFDerivAt) hN2 _ _
  have hOs := OP_symm a v (Rg_far (p := Finset.univ) hr) ξ (em (pr x))
  have hcm := C.big.comm hr ξ (em (pr x))
  have hr' := G.rad' C hx hr
  ext w
  have h6 := congrArg (fun L => L w) h4
  have h7 := congrArg (fun L => L w) hsym
  have h8 := congrArg (fun L => N x (L w)) hOs
  have h9 := congrArg (fun L => N x (L w)) hcm
  have h10 := congrArg (fun L => L (OO x ξ w)) hr'
  simp only [ZZ, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, add_zero, map_zero] at h6 h7 h8 h9 h10 ⊢
  have h11 := eq_sub_of_add_eq' h6
  rw [← h7, h10, ← h8, h11, h9, map_add]
  simp only [smul_sub, smul_eq_mul]
  abel

omit [FiniteDimensional ℂ E] [CompleteSpace E'] G in
open Classical in
theorem Cmp.OO_split (x ξ : E) : OO x ξ = OP a v (Kf a z) x ξ + (em ∘L OP a' v' Finset.univ (pr x) (pr ξ) ∘L pr + OP a v (Finset.univ.filter fun i => a i z = 0 ∧ i ∉ Set.range j) x ξ) := by
  ext w
  rw [OP_apply, C.split, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, OP_apply, OP_apply]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
  show _ = em (OP a' v' Finset.univ (pr x) (pr ξ) (pr w))
  rw [OP_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [C.av, C.av, C.av, C.ve, map_smul]

omit [FiniteDimensional ℂ E] [CompleteSpace E'] G in
open Classical in
theorem Cmp.D1 (x ξ : E) : pr ∘L OP a v (Finset.univ.filter fun i => a i z = 0 ∧ i ∉ Set.range j) x ξ = 0 := by
  ext w
  show pr (OP a v _ x ξ w) = 0
  rw [OP_apply, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, C.oth2 (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2, smul_zero]

omit [FiniteDimensional ℂ E] [CompleteSpace E'] G in
open Classical in
theorem Cmp.D2 (x : E) (e : E') : OP a v (Finset.univ.filter fun i => a i z = 0 ∧ i ∉ Set.range j) x (em e) = 0 := by
  ext w
  rw [OP_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [C.D0 (Finset.mem_filter.1 hi).2, zero_div, mul_zero, zero_mul, zero_smul]

omit [FiniteDimensional ℂ E] [CompleteSpace E'] G in
open Classical in
theorem Cmp.D3 (x ξ : E) (t : ℝ) : OP a v (Finset.univ.filter fun i => a i z = 0 ∧ i ∉ Set.range j) (pth em pr x t) ξ = OP a v (Finset.univ.filter fun i => a i z = 0 ∧ i ∉ Set.range j) x ξ := by
  ext w
  rw [OP_apply, OP_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : a i (pth em pr x t) = a i x := by simp only [pth, map_add, map_sub, map_smul, C.D0 (Finset.mem_filter.1 hi).2, smul_zero, sub_zero, add_zero]
  rw [this]

omit [FiniteDimensional ℂ E] [CompleteSpace E'] in
theorem Gau.reg_pth {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : pth em pr x t ∈ BB em pr z r ∧ pth em pr x t ∈ Rg a := by
  have h1 := pth_mem C.pe hx ⟨ht.1.le, ht.2⟩
  refine ⟨h1, fun i => ?_⟩
  by_cases hi : a i z = 0
  · by_cases hj : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hj
      rw [C.av, pr_pth C.pe, map_smul, smul_eq_mul, ← C.av]
      exact mul_ne_zero (by exact_mod_cast ht.1.ne') (hr _)
    · have : a i (pth em pr x t) = a i x := by simp only [pth, map_add, map_sub, map_smul, C.oth i hi hj, smul_zero, sub_zero, add_zero]
      rw [this]; exact hr i
  · exact G.dom _ h1 i (mem_Kf.2 hi)

omit [FiniteDimensional ℂ E] [CompleteSpace E'] in
/-- a solution of the radial equation along the ray that tends to `0` is `0` -/
theorem ray0 {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) {F : ℝ → E →L[ℂ] E'}
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt F (((t⁻¹ : ℝ) : ℂ) • (F t ∘L OO (pth em pr x t) (em (pr (pth em pr x t))) - ((h' / 2 : ℝ) : ℂ) • F t)) t) (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) : F 1 = 0 := by
  obtain ⟨K, hK0, hK, hKb⟩ := G.sm
  set P : E →L[ℂ] E := em ∘L pr with hP
  let q : (E →L[ℂ] E') →L[ℂ] (E →L[ℂ] E') := (ContinuousLinearMap.compL ℂ E E E').flip (1 - P)
  have hqa : ∀ X, q X = X ∘L (1 - P) := fun X => rfl
  have hPP : ∀ w, P (P w) = P w := fun w => by show em (pr (em (pr w))) = em (pr w); rw [C.pe]
  have key := uniB (q := q) (cp := ‖P‖) (cq := ‖(1 : E →L[ℂ] E) - P‖) (lam := h' / 2) (K := K) (e := F) (h := fun t => F t ∘L OP a v (Kf a z) (pth em pr x t) (P x)) (fun X => ?_) (fun X => ?_) (fun X => ?_) (norm_nonneg _) (norm_nonneg _) (half_pos C.sml.pos) hK0 hK
    (fun t ht => ?_) (fun t ht => ?_) h0
  · have h2 : ContinuousWithinAt F (Iio 1) 1 := (hd 1 ⟨one_pos, le_rfl⟩).continuousAt.continuousWithinAt
    have h3 : F =ᶠ[𝓝[<] 1] fun _ => 0 := by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using key t ht
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' h3.symm)
  · ext w; show X ((w - P w) - P (w - P w)) = X (w - P w); rw [map_sub P, hPP, sub_self, sub_zero]
  · have : X - q X = X ∘L P := by ext w; show X w - X (w - P w) = X (P w); rw [map_sub, sub_sub_cancel]
    rw [this, mul_comm]; exact X.opNorm_comp_le P
  · rw [hqa, mul_comm]; exact X.opNorm_comp_le _
  · refine (hd t ⟨ht.1, ht.2.le⟩).congr_deriv ?_
    rw [C.rad (G.reg_pth C hx hr ⟨ht.1, ht.2.le⟩).2, pr_pth C.pe, map_smul, OP_smul, hqa]
    ext w
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add, map_smul, hP, ContinuousLinearMap.one_apply, map_sub, Complex.ofReal_inv, Complex.ofReal_div]
    simp only [smul_sub, smul_add, smul_smul]
    rw [inv_mul_cancel₀ ht0, one_smul]
    have h5 : (t : ℂ)⁻¹ * ((h' : ℂ) / ((2 : ℝ) : ℂ)) = (h' : ℂ) / ((2 : ℝ) : ℂ) / (t : ℂ) := by rw [div_eq_mul_inv _ (t : ℂ), mul_comm]
    rw [h5]; abel
  · rw [mul_comm]
    exact ((F t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hKb x hx t ⟨ht.1.le, ht.2.le⟩) (norm_nonneg _))

omit [FiniteDimensional ℂ E] [CompleteSpace E'] C G in
theorem path_d {F : E → E →L[ℂ] E'} {L : E →L[ℂ] E →L[ℂ] E'} (hpe : ∀ e, pr (em e) = e) {x : E} {t : ℝ} (ht : t ≠ 0) (hF : HasFDerivAt F L (pth em pr x t)) : HasDerivAt (fun t => F (pth em pr x t)) (((t⁻¹ : ℝ) : ℂ) • L (em (pr (pth em pr x t)))) t := by
  have h1 := (hF.restrictScalars ℝ).comp_hasDerivAt t (pth_d x t)
  refine h1.congr_deriv ?_
  show L (em (pr x)) = _
  rw [pr_pth hpe, map_smul, map_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one, one_smul]

theorem conn1 (i₀ : ι') {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) {ξ : E} (hξ : pr ξ = 0) : ZZ a v N x ξ + cc a v z (j i₀) (x - em (pr x)) ξ • N x = 0 := by
  set c := cc a v z (j i₀) (x - em (pr x)) ξ with hc
  let F : ℝ → E →L[ℂ] E' := fun t => ZZ a v N (pth em pr x t) ξ + c • N (pth em pr x t)
  have hF1 : F 1 = ZZ a v N x ξ + c • N x := by show ZZ a v N (pth em pr x 1) ξ + c • N (pth em pr x 1) = _; rw [pth_one]
  rw [← hF1]
  refine ray0 C G hx hr (fun t ht => ?_) ?_
  · obtain ⟨h1, h2⟩ := G.reg_pth C hx hr ht
    obtain ⟨h3, h4⟩ := ZZ_deriv C G h1 h2 ξ
    have h5 : HasFDerivAt N (fderiv ℂ N (pth em pr x t)) (pth em pr x t) := (G.dif.differentiableAt ((BB_open z r).mem_nhds h1)).hasFDerivAt
    refine ((path_d C.pe ht.1.ne' h3).add ((path_d C.pe ht.1.ne' h5).const_smul c)).congr_deriv ?_
    rw [h4, G.rad' C h1 h2, hξ, map_zero]
    have h6 : ZZ a v N (pth em pr x t) 0 = 0 := by simp [ZZ]
    rw [h6]
    ext w
    simp only [F, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, sub_zero]
    module
  · have hy : pth em pr x 0 ∈ BB em pr z r := pth_mem C.pe hx ⟨le_rfl, zero_le_one⟩
    have hy0 : pr (pth em pr x 0) = 0 := by rw [pr_pth C.pe]; simp
    have hp : Tendsto (pth em pr x) (𝓝[>] 0) (𝓝 (pth em pr x 0)) := (pth_cont x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t1 : Tendsto (fun t => fderiv ℂ N (pth em pr x t)) (𝓝[>] 0) (𝓝 (fderiv ℂ N (pth em pr x 0))) := (G.dd hy).continuousAt.tendsto.comp hp
    have t2 : Tendsto (fun t => N (pth em pr x t)) (𝓝[>] 0) (𝓝 pr) := by
      have := (G.dif.differentiableAt ((BB_open z r).mem_nhds hy)).continuousAt.tendsto.comp hp
      rwa [G.bas _ hy hy0] at this
    have t3 : Tendsto (fun t => OP a v (Kf a z) (pth em pr x t) ξ) (𝓝[>] 0) (𝓝 (OP a v (Kf a z) (pth em pr x 0) ξ)) := by
      have h6 : ContinuousAt (fun y => OP a v (Kf a z) y ξ) (pth em pr x 0) := ((OP_diff a v (G.dom _ hy)).clm_apply (differentiableAt_const ξ)).continuousAt
      exact h6.tendsto.comp hp
    have d0 : fderiv ℂ N (pth em pr x 0) ξ = 0 := by
      have h7 : HasDerivAt (fun t : ℂ => pth em pr x 0 + t • ξ) ξ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ξ).const_add (pth em pr x 0)
      have h8 : HasFDerivAt N (fderiv ℂ N (pth em pr x 0)) (pth em pr x 0 + (0 : ℂ) • ξ) := by
        rw [zero_smul, add_zero]; exact (G.dif.differentiableAt ((BB_open z r).mem_nhds hy)).hasFDerivAt
      have h9 := h8.comp_hasDerivAt (0 : ℂ) h7
      have h10 : (N ∘ fun t : ℂ => pth em pr x 0 + t • ξ) =ᶠ[𝓝 0] fun _ => pr := by
        have h11 : ∀ᶠ t : ℂ in 𝓝 0, pth em pr x 0 + t • ξ ∈ BB em pr z r := h7.continuousAt.eventually (by show ∀ᶠ y in 𝓝 (pth em pr x 0 + (0 : ℂ) • ξ), y ∈ BB em pr z r; rw [zero_smul, add_zero]; exact (BB_open z r).mem_nhds hy)
        filter_upwards [h11] with t ht
        exact G.bas _ ht (by rw [map_add, map_smul, hξ, hy0, smul_zero, add_zero])
      exact (h9.congr_of_eventuallyEq h10.symm).unique (hasDerivAt_const _ _)
    classical
    set D := Finset.univ.filter fun i => a i z = 0 ∧ i ∉ Set.range j with hD
    have t4 : Tendsto (fun t => fderiv ℂ N (pth em pr x t) ξ - N (pth em pr x t) ∘L (OP a v (Kf a z) (pth em pr x t) ξ + OP a v D x ξ) + c • N (pth em pr x t)) (𝓝[>] 0)
        (𝓝 (fderiv ℂ N (pth em pr x 0) ξ - pr ∘L (OP a v (Kf a z) (pth em pr x 0) ξ + OP a v D x ξ) + c • pr)) :=
      ((tapp t1 ξ).sub (tcomp t2 (t3.add tendsto_const_nhds))).add (t2.const_smul c)
    have h12 : fderiv ℂ N (pth em pr x 0) ξ - pr ∘L (OP a v (Kf a z) (pth em pr x 0) ξ + OP a v D x ξ) + c • pr = 0 := by
      rw [d0, ContinuousLinearMap.comp_add, C.D1, add_zero, zero_sub, neg_add_eq_zero]
      ext w
      show pr (OP a v (Kf a z) (pth em pr x 0) ξ w) = c • pr w
      rw [C.scal i₀ hy0 hξ, pth_zero]; rfl
    rw [h12] at t4
    refine t4.congr fun t => ?_
    show _ = ZZ a v N (pth em pr x t) ξ + c • N (pth em pr x t)
    rw [ZZ, C.OO_split, C.D3, hξ, map_zero]
    have : em ∘L (0 : E' →L[ℂ] E') ∘L pr = 0 := by ext w; simp
    rw [this, zero_add]

theorem conn2 {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) (e : E') : ZZ a v N x (em e) + OP a' v' Finset.univ (pr x) e ∘L N x = 0 := by
  set L := OP a' v' Finset.univ (pr x) e with hL
  let F : ℝ → E →L[ℂ] E' := fun t => (t : ℂ) • ZZ a v N (pth em pr x t) (em e) + L ∘L N (pth em pr x t)
  have hF1 : F 1 = ZZ a v N x (em e) + L ∘L N x := by show ((1 : ℝ) : ℂ) • ZZ a v N (pth em pr x 1) (em e) + L ∘L N (pth em pr x 1) = _; rw [pth_one, Complex.ofReal_one, one_smul]
  rw [← hF1]
  refine ray0 C G hx hr (fun t ht => ?_) ?_
  · obtain ⟨h1, h2⟩ := G.reg_pth C hx hr ht
    obtain ⟨h3, h4⟩ := ZZ_deriv C G h1 h2 (em e)
    have h5 : HasFDerivAt N (fderiv ℂ N (pth em pr x t)) (pth em pr x t) := (G.dif.differentiableAt ((BB_open z r).mem_nhds h1)).hasFDerivAt
    have h6 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    let post : (E →L[ℂ] E') →L[ℂ] (E →L[ℂ] E') := ContinuousLinearMap.compL ℂ E E' E' L
    have h7 : HasDerivAt (fun t => L ∘L N (pth em pr x t)) (post (((t⁻¹ : ℝ) : ℂ) • fderiv ℂ N (pth em pr x t) (em (pr (pth em pr x t))))) t := (post.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (path_d C.pe ht.1.ne' h5)
    refine ((h6.smul (path_d C.pe ht.1.ne' h3)).add h7).congr_deriv ?_
    rw [h4, G.rad' C h1 h2, C.pe]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have hpo : ∀ X, post X = L ∘L X := fun X => rfl
    rw [hpo]
    ext w
    simp only [F, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_smul, one_smul, Complex.ofReal_inv]
    simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ ht0, inv_mul_cancel₀ ht0, one_mul, one_smul, ← mul_assoc]
    rw [mul_right_comm, inv_mul_cancel₀ ht0, one_mul]
    abel
  · have hy : pth em pr x 0 ∈ BB em pr z r := pth_mem C.pe hx ⟨le_rfl, zero_le_one⟩
    have hy0 : pr (pth em pr x 0) = 0 := by rw [pr_pth C.pe]; simp
    have hp : Tendsto (pth em pr x) (𝓝[>] 0) (𝓝 (pth em pr x 0)) := (pth_cont x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))); rwa [Complex.ofReal_zero] at this
    have t1 : Tendsto (fun t => fderiv ℂ N (pth em pr x t) (em e)) (𝓝[>] 0) (𝓝 (fderiv ℂ N (pth em pr x 0) (em e))) := tapp ((G.dd hy).continuousAt.tendsto.comp hp) (em e)
    have t2 : Tendsto (fun t => N (pth em pr x t)) (𝓝[>] 0) (𝓝 pr) := by
      have := (G.dif.differentiableAt ((BB_open z r).mem_nhds hy)).continuousAt.tendsto.comp hp
      rwa [G.bas _ hy hy0] at this
    have t3 : Tendsto (fun t => OP a v (Kf a z) (pth em pr x t) (em e)) (𝓝[>] 0) (𝓝 (OP a v (Kf a z) (pth em pr x 0) (em e))) := by
      have h6 : ContinuousAt (fun y => OP a v (Kf a z) y (em e)) (pth em pr x 0) := ((OP_diff a v (G.dom _ hy)).clm_apply (differentiableAt_const (em e))).continuousAt
      exact h6.tendsto.comp hp
    have t4 : Tendsto (fun t : ℝ => (t : ℂ) • fderiv ℂ N (pth em pr x t) (em e) - N (pth em pr x t) ∘L ((t : ℂ) • OP a v (Kf a z) (pth em pr x t) (em e) + em ∘L L ∘L pr) + L ∘L N (pth em pr x t)) (𝓝[>] 0)
        (𝓝 ((0 : ℂ) • fderiv ℂ N (pth em pr x 0) (em e) - pr ∘L ((0 : ℂ) • OP a v (Kf a z) (pth em pr x 0) (em e) + em ∘L L ∘L pr) + L ∘L pr)) :=
      ((t0.smul t1).sub (tcomp t2 ((t0.smul t3).add tendsto_const_nhds))).add (tcomp tendsto_const_nhds t2)
    have h12 : (0 : ℂ) • fderiv ℂ N (pth em pr x 0) (em e) - pr ∘L ((0 : ℂ) • OP a v (Kf a z) (pth em pr x 0) (em e) + em ∘L L ∘L pr) + L ∘L pr = 0 := by
      ext w; simp [C.pe]
    rw [h12] at t4
    refine t4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht : t ≠ 0)
    show _ = (t : ℂ) • ZZ a v N (pth em pr x t) (em e) + L ∘L N (pth em pr x t)
    rw [ZZ, C.OO_split, C.D2, add_zero, C.pe]
    have h13 : OP a' v' Finset.univ (pr (pth em pr x t)) e = (t : ℂ)⁻¹ • L := by
      rw [hL]; ext w
      rw [ContinuousLinearMap.smul_apply, OP_apply, OP_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pr_pth C.pe, map_smul, smul_smul, smul_eq_mul]; congr 1; field_simp
    rw [h13]
    ext w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add, map_smul, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]

/-- **THE CONNECTION GOES OVER EXACTLY** -/
theorem conn (i₀ : ι') {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) (ξ : E) :
    fderiv ℂ N x ξ = N x ∘L OO x ξ - OP a' v' Finset.univ (pr x) (pr ξ) ∘L N x - cc a v z (j i₀) (x - em (pr x)) (ξ - em (pr ξ)) • N x := by
  have h1 := conn1 C G i₀ hx hr (ξ := ξ - em (pr ξ)) (by rw [map_sub, C.pe, sub_self])
  have h2 := conn2 C G hx hr (pr ξ)
  have h3 : ZZ a v N x (ξ - em (pr ξ)) + ZZ a v N x (em (pr ξ)) = ZZ a v N x ξ := by
    simp only [ZZ, map_sub, ContinuousLinearMap.comp_sub]; abel
  have h4 : ZZ a v N x ξ = fderiv ℂ N x ξ - N x ∘L OO x ξ := rfl
  have h5 : fderiv ℂ N x ξ = N x ∘L OO x ξ + (ZZ a v N x (ξ - em (pr ξ)) + ZZ a v N x (em (pr ξ))) := by rw [h3, h4]; abel
  rw [h5, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]; abel

end LF

end Part_LF3

section Part_LF4

set_option linter.all false

open Topology Filter Set

namespace LF

variable {ι E ι' E' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E']

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {a' : ι' → E' →L[ℂ] ℂ} {v' : ι' → E'} {s' : ι' → ι' → ι'} {h' : ℝ} {j : ι' → ι} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r : ℝ} {N : E → E →L[ℂ] E'}

/-- a flat covector field at `x`: `dθ(ξ) = θ Om(x) ξ` -/
def IsFl (a : ι → E →L[ℂ] ℂ) (v : ι → E) (θ : E → E →L[ℂ] ℂ) (x : E) : Prop := DifferentiableAt ℂ θ x ∧ ∀ ξ, fderiv ℂ θ x ξ = θ x ∘L OP a v Finset.univ x ξ

/-- the function of a flat covector field: `p = θ(x) x / (h/2 + 1)`, `dp = θ` -/
theorem IsFl.prim (H : RS a v s h) {θ : E → E →L[ℂ] ℂ} {x : E} (hx : x ∈ Rg a) (hθ : IsFl a v θ x) : HasFDerivAt (fun x => ((h : ℂ) / 2 + 1)⁻¹ * θ x x) (θ x) x := by
  have hh : (h : ℂ) / 2 + 1 ≠ 0 := by
    have := H.pos; exact_mod_cast (by positivity : h / 2 + 1 ≠ 0)
  have h1 := (hθ.1.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_mul ((h : ℂ) / 2 + 1)⁻¹
  refine h1.congr_fderiv ?_
  ext ξ
  have h2 : OP a v Finset.univ x ξ x = ((h : ℂ) / 2) • ξ := by
    rw [OP_apply]
    have : ∀ i, ((1 / 2 : ℂ) * (a i ξ / a i x) * a i x) • v i = (1 / 2 : ℂ) • (a i ξ • v i) := fun i => by rw [mul_assoc, div_mul_cancel₀ _ (hx i), smul_smul]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, H.cas, smul_smul]; congr 1; ring
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, id, smul_eq_mul, hθ.2]
  rw [h2, map_smul, smul_eq_mul, show θ x ξ + (h : ℂ) / 2 * θ x ξ = ((h : ℂ) / 2 + 1) * θ x ξ by ring, inv_mul_cancel_left₀ hh]

/-- **the scalar factor**, as `exp φ` -/
structure Sca (a : ι → E →L[ℂ] ℂ) (v : ι → E) (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) (i₀ : ι) (r : ℝ) (φ : E → ℂ) : Prop where
  base : φ z = 0
  ray : ∀ x t, φ (pth em pr x t) = φ x
  der : ∀ x ∈ BB em pr z r, HasFDerivAt φ (fderiv ℂ φ x) x ∧ ∀ ξ, fderiv ℂ φ x ξ = cc a v z i₀ (x - em (pr x)) (ξ - em (pr ξ))

theorem Sca.mono {i₀ : ι} {r' : ℝ} {φ : E → ℂ} (S : Sca a v em pr z i₀ r φ) (h : r' ≤ r) : Sca a v em pr z i₀ r' φ := ⟨S.base, S.ray, fun x hx => S.der x (BB_mono h hx)⟩

theorem sca_ex (hpe : ∀ e, pr (em e) = e) (hz : pr z = 0) (i₀ : ι) : ∃ r, 0 < r ∧ ∃ φ : E → ℂ, Sca a v em pr z i₀ r φ := by
  have h0 : ∀ᶠ x in 𝓝 z, ∀ i ∈ Kf a z, a i (x - em (pr x)) / a i z ∈ Complex.slitPlane := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi' := mem_Kf.1 hi
    have h1 : ContinuousAt (fun x => a i (x - em (pr x)) / a i z) z := by fun_prop
    refine h1.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    show a i (z - em (pr z)) / a i z ∈ Complex.slitPlane
    rw [hz, map_zero, sub_zero, div_self hi']; exact Complex.one_mem_slitPlane
  obtain ⟨r, hr, h1⟩ := BB_basis (em := em) hz h0
  refine ⟨r, hr, fun x => ∑ i ∈ Kf a z, (1 / 2 : ℂ) * a i (v i₀) ^ 2 * Complex.log (a i (x - em (pr x)) / a i z), ?_, fun x t => ?_, fun x hx => ?_⟩
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [hz, map_zero, sub_zero, div_self (mem_Kf.1 hi), Complex.log_one, mul_zero]
  · simp only [Q_pth hpe]
  · have h2 : HasFDerivAt (fun x => ∑ i ∈ Kf a z, (1 / 2 : ℂ) * a i (v i₀) ^ 2 * Complex.log (a i (x - em (pr x)) / a i z))
        (∑ i ∈ Kf a z, ((1 / 2 : ℂ) * a i (v i₀) ^ 2) • ((a i (x - em (pr x)) / a i z)⁻¹ • ((a i z)⁻¹ • ((a i) ∘L (1 - em ∘L pr))))) x := by
      refine HasFDerivAt.fun_sum fun i hi => ?_
      have h3 : HasFDerivAt (fun x => a i (x - em (pr x)) / a i z) ((a i z)⁻¹ • ((a i) ∘L (1 - em ∘L pr))) x := by
        have := (((a i) ∘L (1 - em ∘L pr)).hasFDerivAt (x := x)).const_smul ((a i z)⁻¹)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        show a i (y - em (pr y)) / a i z = (a i z)⁻¹ • a i (y - em (pr y))
        rw [smul_eq_mul, div_eq_inv_mul]
      exact (h3.clog (h1 hx i hi)).const_mul _
    refine ⟨by rw [h2.fderiv]; exact h2, fun ξ => ?_⟩
    rw [h2.fderiv, cc, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_Kf.1 hi
    show (1 / 2 : ℂ) * a i (v i₀) ^ 2 * ((a i (x - em (pr x)) / a i z)⁻¹ * ((a i z)⁻¹ * a i (ξ - em (pr ξ)))) = _
    rw [inv_div]; field_simp

variable (C : Cmp a v s h a' v' s' h' j em pr z) (G : Gau a v h' em pr z r N)

include C G

variable [FiniteDimensional ℂ E] [CompleteSpace E']

/-- **a flat covector field of the component gives one of the whole system** -/
theorem fl_pull {i₀ : ι'} {φ : E → ℂ} (S : Sca a v em pr z (j i₀) r φ) {x : E} (hx : x ∈ BB em pr z r) (hr : x ∈ Rg a) {θ' : E' → E' →L[ℂ] ℂ} (hθ : IsFl a' v' θ' (pr x)) :
    IsFl a v (fun x => Complex.exp (φ x) • (θ' (pr x) ∘L N x)) x := by
  have hN : HasFDerivAt N (fderiv ℂ N x) x := (G.dif.differentiableAt ((BB_open z r).mem_nhds hx)).hasFDerivAt
  have h1 : HasFDerivAt (fun x => θ' (pr x)) (fderiv ℂ θ' (pr x) ∘L pr) x := hθ.1.hasFDerivAt.comp x pr.hasFDerivAt
  have h2 : HasFDerivAt (fun x => Complex.exp (φ x) • (θ' (pr x) ∘L N x)) _ x := (S.der x hx).1.cexp.smul (h1.clm_comp hN)
  refine ⟨h2.differentiableAt, fun ξ => ?_⟩
  rw [h2.fderiv]
  ext w
  have h3 := congrArg (fun L => θ' (pr x) (L w)) (conn C G i₀ hx hr ξ)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_sub, map_smul] at h3
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hθ.2, (S.der x hx).2, h3]
  ring

omit G [FiniteDimensional ℂ E] [CompleteSpace E'] in
theorem far_num {y : E} (hy : ∀ i ∈ Kf a z, a i y ≠ 0) (e : E') : OP a v (Kf a z) y (em e) y = (((h - h') / 2 : ℝ) : ℂ) • em e := by
  classical
  have h1 := C.big.cas (em e)
  rw [C.split, Finset.sum_eq_zero (s := Finset.univ.filter _) fun i hi => by rw [C.D0 (Finset.mem_filter.1 hi).2, zero_smul], add_zero] at h1
  have h2 : ∑ i, a (j i) (em e) • v (j i) = (h' : ℂ) • em e := by
    rw [← map_smul, ← C.sml.cas, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [C.je, C.ve, map_smul]
  rw [h2] at h1
  rw [OP_apply]
  have h3 : ∀ i ∈ Kf a z, ((1 / 2 : ℂ) * (a i (em e) / a i y) * a i y) • v i = (1 / 2 : ℂ) • (a i (em e) • v i) := fun i hi => by rw [mul_assoc, div_mul_cancel₀ _ (hy i hi), smul_smul]
  rw [Finset.sum_congr rfl h3, ← Finset.smul_sum, eq_sub_of_add_eq h1, ← sub_smul, smul_smul]
  congr 1; push_cast; ring

/-- the derivative of the gauge at the base points, applied to the base point -/
theorem base_d {y : E} (hy : y ∈ BB em pr z r) (hy0 : pr y = 0) (e : E') : ((h' / 2 + 1 : ℝ) : ℂ) • fderiv ℂ N y (em e) y = (((h - h') / 2 : ℝ) : ℂ) • e := by
  have hN : HasFDerivAt N (fderiv ℂ N y) y := (G.dif.differentiableAt ((BB_open z r).mem_nhds hy)).hasFDerivAt
  have hN2 : HasFDerivAt (fderiv ℂ N) (fderiv ℂ (fderiv ℂ N) y) y := (G.dd hy).hasFDerivAt
  have hO : HasFDerivAt (OP a v (Kf a z)) (fderiv ℂ (OP a v (Kf a z)) y) y := (OP_diff a v (G.dom y hy)).hasFDerivAt
  have hP : HasFDerivAt (fun x : E => em (pr x)) (em ∘L pr) y := (em ∘L pr).hasFDerivAt
  have h1 : HasFDerivAt (fun x => fderiv ℂ N x (em (pr x))) _ y := hN2.clm_apply hP
  have h2 : HasFDerivAt (fun x => N x ∘L OP a v (Kf a z) x (em (pr x)) - ((h' / 2 : ℝ) : ℂ) • (N x - (N x ∘L em) ∘L pr)) _ y :=
    (hN.clm_comp (hO.clm_apply hP)).sub ((hN.sub ((hN.clm_comp (hasFDerivAt_const em y)).clm_comp (hasFDerivAt_const pr y))).const_smul ((h' / 2 : ℝ) : ℂ))
  have h3 : (fun x => fderiv ℂ N x (em (pr x))) =ᶠ[𝓝 y] fun x => N x ∘L OP a v (Kf a z) x (em (pr x)) - ((h' / 2 : ℝ) : ℂ) • (N x - (N x ∘L em) ∘L pr) := by
    filter_upwards [(BB_open z r).mem_nhds hy] with x' hx' using G.rad x' hx'
  have h4 := congrArg (fun L => L (em e) y) (h1.unique (h2.congr_of_eventuallyEq h3))
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.zero_apply,
    hy0, map_zero, C.pe, zero_add, add_zero, sub_zero, ContinuousLinearMap.comp_zero, far_num C (G.dom y hy), G.bas y hy hy0, map_smul] at h4
  have h5 : fderiv ℂ N y (em e) y + ((h' / 2 : ℝ) : ℂ) • fderiv ℂ N y (em e) y = (((h - h') / 2 : ℝ) : ℂ) • e := eq_sub_iff_add_eq.1 h4
  rw [← h5, Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul, add_comm]

/-- **a field with the eigenvalue 1**: holomorphic, `0` on the base, `X(y + v) = v + O(v²)`, and `N x (em (X x))` is the constant multiple `κ'/κ` of `N x x` -/
structure Fld (h h' : ℝ) (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) (r : ℝ) (N : E → E →L[ℂ] E') (X : E → E') : Prop where
  dif : DifferentiableOn ℂ X (BB em pr z r)
  bas : ∀ x ∈ BB em pr z r, pr x = 0 → X x = 0
  der : ∀ x ∈ BB em pr z r, pr x = 0 → ∀ e, fderiv ℂ X x (em e) = e
  inj : ∀ x ∈ BB em pr z r, ∀ e e', N x (em e) = N x (em e') → e = e'
  key : ∀ x ∈ BB em pr z r, N x (em (X x)) = (((h' / 2 + 1) / (h / 2 + 1) : ℝ) : ℂ) • N x x

theorem fld_ex : ∃ r', 0 < r' ∧ r' ≤ r ∧ Fld h h' em pr z r' N fun x => (((h' / 2 + 1) / (h / 2 + 1) : ℝ) : ℂ) • Ring.inverse (N x ∘L em) (N x x) := by
  set c : ℂ := (((h' / 2 + 1) / (h / 2 + 1) : ℝ) : ℂ) with hc
  have hz := BB_self (em := em) C.pe C.prz G.pos
  have hNd : ∀ x ∈ BB em pr z r, HasFDerivAt N (fderiv ℂ N x) x := fun x hx => (G.dif.differentiableAt ((BB_open z r).mem_nhds hx)).hasFDerivAt
  have hMd : ∀ x ∈ BB em pr z r, DifferentiableAt ℂ (fun x => N x ∘L em) x := fun x hx => ((hNd x hx).clm_comp (hasFDerivAt_const em x)).differentiableAt
  have hb : ∀ x ∈ BB em pr z r, pr x = 0 → N x ∘L em = 1 := fun x hx h0 => by rw [G.bas x hx h0]; ext e; exact C.pe e
  have h1 : ∀ᶠ x in 𝓝 z, IsUnit (N x ∘L em) := (hMd z hz).continuousAt.eventually (by
    show ∀ᶠ y in 𝓝 (N z ∘L em), IsUnit y
    rw [hb z hz C.prz]; exact Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨r₀, hr₀, h2⟩ := BB_basis (em := em) C.prz h1
  refine ⟨min r₀ r, lt_min hr₀ G.pos, min_le_right _ _, ?_⟩
  have hu : ∀ x ∈ BB em pr z (min r₀ r), IsUnit (N x ∘L em) := fun x hx => h2 (BB_mono (min_le_left _ _) hx)
  have hm : ∀ x ∈ BB em pr z (min r₀ r), x ∈ BB em pr z r := fun x hx => BB_mono (min_le_right _ _) hx
  have hi : ∀ x ∈ BB em pr z (min r₀ r), DifferentiableAt ℂ (fun x => Ring.inverse (N x ∘L em)) x := fun x hx => DifferentiableAt.comp (g := Ring.inverse) (f := fun x => N x ∘L em) x (differentiableAt_inverse (𝕜 := ℂ) (hu x hx)) (hMd x (hm x hx))
  have hNx : ∀ x ∈ BB em pr z r, HasFDerivAt (fun x => N x x) (N x ∘L ContinuousLinearMap.id ℂ E + (fderiv ℂ N x).flip x) x := fun x hx => (hNd x hx).clm_apply (hasFDerivAt_id x)
  refine ⟨fun x hx => (((hi x hx).clm_apply (hNx x (hm x hx)).differentiableAt).const_smul c).differentiableWithinAt, fun x hx h0 => ?_, fun x hx h0 e => ?_, fun x hx e e' h9 => ?_, fun x hx => ?_⟩
  · show c • Ring.inverse (N x ∘L em) (N x x) = 0
    rw [G.bas x (hm x hx) h0, h0, map_zero, smul_zero]
  · have h3 : HasFDerivAt (fun x => c • Ring.inverse (N x ∘L em) (N x x)) _ x := ((hi x hx).hasFDerivAt.clm_apply (hNx x (hm x hx))).const_smul c
    rw [h3.fderiv]
    have h4 : N x x = 0 := by rw [G.bas x (hm x hx) h0, h0]
    have h5 := base_d C G (hm x hx) h0 e
    have h6 : ((h' / 2 + 1 : ℝ) : ℂ) • (e + fderiv ℂ N x (em e) x) = ((h / 2 + 1 : ℝ) : ℂ) • e := by
      rw [smul_add, h5, ← add_smul]; congr 1; push_cast; ring
    have hp := C.sml.pos
    have hp2 := C.big.pos
    show c • (Ring.inverse (N x ∘L em) (N x (em e) + fderiv ℂ N x (em e) x) + fderiv ℂ (fun x => Ring.inverse (N x ∘L em)) x (em e) (N x x)) = e
    rw [h4, map_zero, add_zero]
    rw [hb x (hm x hx) h0, Ring.inverse_one, ContinuousLinearMap.one_apply, G.bas x (hm x hx) h0, C.pe]
    have h7 : c = ((h / 2 + 1 : ℝ) : ℂ)⁻¹ * ((h' / 2 + 1 : ℝ) : ℂ) := by rw [hc]; push_cast; ring
    have h8 : ((h / 2 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : h / 2 + 1 ≠ 0)
    rw [h7, mul_smul, h6, smul_smul, inv_mul_cancel₀ h8, one_smul]
  · have h10 : ∀ e, Ring.inverse (N x ∘L em) (N x (em e)) = e := fun e => congrArg (fun L : E' →L[ℂ] E' => L e) (Ring.inverse_mul_cancel _ (hu x hx))
    rw [← h10 e, h9, h10]
  · show N x (em (c • Ring.inverse (N x ∘L em) (N x x))) = c • N x x
    rw [map_smul, map_smul]
    have h9 := congrArg (fun L : E' →L[ℂ] E' => L (N x x)) (Ring.mul_inverse_cancel _ (hu x hx))
    exact congrArg _ h9

end LF

end Part_LF4

section Part_LF5

set_option linter.all false

open Topology Filter Set

namespace LF

section Fix

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem ii_of {f : ℝ → E} {K : ℝ} (hf : ContinuousOn f (Ioc 0 1)) (hb : ∀ τ ∈ Ioc (0 : ℝ) 1, ‖f τ‖ ≤ K) {b : ℝ} (hb1 : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f MeasureTheory.volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb1.1]
  have hs : Ioc (0 : ℝ) b ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hb1.2
  refine MeasureTheory.IntegrableOn.of_bound (by simp) ((hf.mono hs).aestronglyMeasurable measurableSet_Ioc) K ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => hb τ (hs hτ))

/-- the integral equation `A(s) = ∫₀¹ k(s, τ, z, A(sτ)) dτ`, holomorphic in `z` -/
theorem fixK {S : Set X} (hS : IsOpen S) {ρ : ℝ} (hρ : 0 < ρ) {k : ℝ → ℝ → X → E → E}
    (hc : ContinuousOn (fun q : ℝ × ℝ × X × E => k q.1 q.2.1 q.2.2.1 q.2.2.2) (Icc 0 1 ×ˢ Ioc 0 1 ×ˢ S ×ˢ Metric.closedBall 0 ρ))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ A : X → E, DifferentiableOn ℂ A S → (∀ z ∈ S, A z ∈ Metric.closedBall (0 : E) ρ) → DifferentiableOn ℂ (fun z => k s τ z (A z)) S)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ S, ∀ v ∈ Metric.closedBall (0 : E) ρ, ‖k s τ z v‖ ≤ ρ)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ S, ∀ v ∈ Metric.closedBall (0 : E) ρ, ∀ v' ∈ Metric.closedBall (0 : E) ρ, ‖k s τ z v - k s τ z v'‖ ≤ ‖v - v'‖ / 2) :
    ∃ A ∈ HOLX.Cls S (0 : E) ρ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, A s z = ∫ τ in (0 : ℝ)..1, k s τ z (A (s * τ) z)) ∧
      ∀ z ∈ S, ∀ A' : ℝ → E, ContinuousOn A' (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, A' s ∈ Metric.closedBall (0 : E) ρ) →
        (∀ s ∈ Icc (0 : ℝ) 1, A' s = ∫ τ in (0 : ℝ)..1, k s τ z (A' (s * τ))) → ∀ s ∈ Icc (0 : ℝ) 1, A' s = A s z := by
  have hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, s * τ ∈ Icc (0 : ℝ) 1 := fun s hs τ hτ => ⟨mul_nonneg hs.1 hτ.1, mul_le_one₀ hs.2 hτ.1 hτ.2⟩
  have hI : ∀ {τ : ℝ}, τ ∈ Ioc (0 : ℝ) 1 → τ ∈ Icc (0 : ℝ) 1 := fun h => ⟨h.1.le, h.2⟩
  let T : (ℝ → X → E) → ℝ → X → E := fun A s z => ∫ τ in (0 : ℝ)..1, k s τ z (A (s * τ) z)
  have hball : ∀ A ∈ HOLX.Cls S (0 : E) ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, A s z ∈ Metric.closedBall (0 : E) ρ := fun A hA s hs z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hA.2.2 s hs z hz
  have hint : ∀ A ∈ HOLX.Cls S (0 : E) ρ, ContinuousOn (fun q : ℝ × X => ∫ τ in (0 : ℝ)..1, k q.1 τ q.2 (A (q.1 * τ) q.2)) (Icc 0 1 ×ˢ S) ∧ ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => ∫ τ in (0 : ℝ)..1, k s τ z (A (s * τ) z)) S := fun A hA => by
    refine HOLX.int_hol (h := fun s τ z => k s τ z (A (s * τ) z)) (C := ρ) hS ?_ ?_ ?_
    · have hc2 : ContinuousOn (fun q : ℝ × ℝ × X => (q.1 * q.2.1, q.2.2)) (Icc 0 1 ×ˢ Ioc 0 1 ×ˢ S) := by fun_prop
      have hA2 : ContinuousOn (fun q : ℝ × ℝ × X => A (q.1 * q.2.1) q.2.2) (Icc 0 1 ×ˢ Ioc 0 1 ×ˢ S) := hA.1.comp hc2 fun q hq => ⟨hst _ hq.1 _ (hI hq.2.1), hq.2.2⟩
      have h3 : ContinuousOn (fun q : ℝ × ℝ × X => (q.1, q.2.1, q.2.2, A (q.1 * q.2.1) q.2.2)) (Icc 0 1 ×ˢ Ioc 0 1 ×ˢ S) :=
        continuousOn_fst.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk ((continuous_snd.comp continuous_snd).continuousOn.prodMk hA2))
      exact hc.comp h3 fun q hq => ⟨hq.1, hq.2.1, hq.2.2, hball A hA _ (hst _ hq.1 _ (hI hq.2.1)) _ hq.2.2⟩
    · exact fun s hs τ hτ => hd s hs τ hτ _ (hA.2.1 _ (hst s hs τ (hI hτ))) fun z hz => hball A hA _ (hst s hs τ (hI hτ)) z hz
    · exact fun s hs τ hτ z hz => hb s hs τ hτ z hz _ (hball A hA _ (hst s hs τ (hI hτ)) z hz)
  have hii : ∀ z ∈ S, ∀ A : ℝ → E, ContinuousOn A (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, A s ∈ Metric.closedBall (0 : E) ρ) → ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun τ => k s τ z (A (s * τ))) MeasureTheory.volume 0 1 := fun z hz A hA hAb s hs => by
    refine ii_of (K := ρ) ?_ (fun τ hτ => hb s hs τ hτ z hz _ (hAb _ (hst s hs τ (hI hτ)))) ⟨zero_le_one, le_rfl⟩
    have h1 : ContinuousOn (fun τ : ℝ => A (s * τ)) (Ioc 0 1) := hA.comp (by fun_prop) fun τ hτ => hst s hs τ (hI hτ)
    have h3 : ContinuousOn (fun τ : ℝ => (s, τ, z, A (s * τ))) (Ioc 0 1) := continuousOn_const.prodMk (continuousOn_id.prodMk (continuousOn_const.prodMk h1))
    exact hc.comp h3 fun τ hτ => ⟨hs, hτ, hz, hAb _ (hst s hs τ (hI hτ))⟩
  have hdiffb : ∀ z ∈ S, ∀ A A' : ℝ → E, ContinuousOn A (Icc 0 1) → ContinuousOn A' (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, A s ∈ Metric.closedBall (0 : E) ρ) → (∀ s ∈ Icc (0 : ℝ) 1, A' s ∈ Metric.closedBall (0 : E) ρ) →
      ∀ δ, 0 ≤ δ → (∀ s ∈ Icc (0 : ℝ) 1, ‖A s - A' s‖ ≤ δ) → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(∫ τ in (0 : ℝ)..1, k s τ z (A (s * τ))) - ∫ τ in (0 : ℝ)..1, k s τ z (A' (s * τ))‖ ≤ δ / 2 := fun z hz A A' hA hA' hAb hAb' δ hδ h3 s hs => by
    rw [← intervalIntegral.integral_sub (hii z hz A hA hAb s hs) (hii z hz A' hA' hAb' s hs)]
    have h4 : ‖∫ τ in (0 : ℝ)..1, (k s τ z (A (s * τ)) - k s τ z (A' (s * τ)))‖ ≤ δ / 2 * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      rw [uIoc_of_le zero_le_one] at hτ
      have h5 := hst s hs τ (hI hτ)
      exact (hl s hs τ hτ z hz _ (hAb _ h5) _ (hAb' _ h5)).trans (by linarith [h3 _ h5])
    rwa [sub_zero, abs_one, mul_one] at h4
  have hsec : ∀ A ∈ HOLX.Cls S (0 : E) ρ, ∀ z ∈ S, ContinuousOn (fun s => A s z) (Icc 0 1) := fun A hA z hz => hA.1.comp (f := fun s : ℝ => (s, z)) (by fun_prop) fun s hs => ⟨hs, hz⟩
  obtain ⟨A, hA, hfix⟩ := HOLX.fix (T := T) hS (c := 0) hρ.le (fun A hA => by
    obtain ⟨h3, h4⟩ := hint A hA
    refine ⟨h3, fun s hs => h4 s hs, fun s hs z hz => ?_⟩
    show ‖(∫ τ in (0 : ℝ)..1, k s τ z (A (s * τ) z)) - 0‖ ≤ _
    rw [sub_zero]
    have h4 : ‖∫ τ in (0 : ℝ)..1, k s τ z (A (s * τ) z)‖ ≤ ρ * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      rw [uIoc_of_le zero_le_one] at hτ
      exact hb s hs τ hτ z hz _ (hball A hA _ (hst s hs τ (hI hτ)) z hz)
    rwa [sub_zero, abs_one, mul_one] at h4)
    (fun A hA A' hA' δ hδ h3 s hs z hz => hdiffb z hz _ _ (hsec A hA z hz) (hsec A' hA' z hz) (fun s hs => hball A hA s hs z hz) (fun s hs => hball A' hA' s hs z hz) δ hδ (fun s hs => h3 s hs z hz) s hs)
  refine ⟨A, hA, fun s hs z hz => (hfix s hs z hz).symm, fun z hz A' hA' hb' e2 s hs => ?_⟩
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ (hA'.sub (hsec A hA z hz)).norm
  have h3 := hdiffb z hz A' (fun s => A s z) hA' (hsec A hA z hz) hb' (fun s hs => hball A hA s hs z hz) ‖A' s₀ - A s₀ z‖ (norm_nonneg _) (fun s hs => hmax hs) s₀ hs₀
  have e1 : A s₀ z = ∫ τ in (0 : ℝ)..1, k s₀ τ z (A (s₀ * τ) z) := (hfix s₀ hs₀ z hz).symm
  rw [← e2 s₀ hs₀, ← e1] at h3
  have h4 : ‖A' s₀ - A s₀ z‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  have h5 : ‖A' s - A s z‖ ≤ ‖A' s₀ - A s₀ z‖ := hmax hs
  rw [h4] at h5
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)

end Fix

section Quad

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E] [CompleteSpace E']

variable {h h' : ℝ} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r : ℝ} {N : E → E →L[ℂ] E'} {X : E → E'}

/-- the derivative of the field along the component is `1 + O(v)` -/
theorem Fld.d_bdd (hpe : ∀ e, pr (em e) = e) (hz : pr z = 0) (hr : 0 < r) (F : Fld h h' em pr z r N X) :
    ∃ r₁, 0 < r₁ ∧ r₁ ≤ r ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ BB em pr z r₁, ‖fderiv ℂ X x ∘L em - 1‖ ≤ K * ‖pr x‖ := by
  have hz' := BB_self (em := em) hpe hz hr
  have hA : AnalyticAt ℂ X z := CLSOL.AN.analyticOnNhd_fd F.dif (BB_open z r) z hz'
  let D : E → E' →L[ℂ] E' := fun x => fderiv ℂ X x ∘L em
  have hD : ContDiffAt ℂ 1 D z := by
    have h1 : AnalyticAt ℂ (fderiv ℂ X) z := hA.fderiv
    exact (((ContinuousLinearMap.compL ℂ E' E E').flip em).contDiff.contDiffAt).comp z h1.contDiffAt
  obtain ⟨K, t, ht, hK⟩ := hD.exists_lipschitzOnWith
  obtain ⟨r₀, hr₀, h2⟩ := BB_basis (em := em) hz ht
  refine ⟨min r₀ r, lt_min hr₀ hr, min_le_right _ _, K * ‖em‖, by positivity, fun x hx => ?_⟩
  have hx0 : pth em pr x 0 ∈ BB em pr z (min r₀ r) := pth_mem hpe hx ⟨le_rfl, zero_le_one⟩
  have h3 := hK.dist_le_mul x (h2 (BB_mono (min_le_left _ _) hx)) _ (h2 (BB_mono (min_le_left _ _) hx0))
  have h4 : D (pth em pr x 0) = 1 := by
    ext e; exact F.der _ (BB_mono (min_le_right _ _) hx0) (by rw [pr_pth hpe]; simp) e
  rw [h4, dist_eq_norm, dist_eq_norm, pth_zero, sub_sub_cancel] at h3
  refine h3.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (em.le_opNorm _) K.2

/-- **the field is `v + O(v²)`** -/
theorem Fld.quad (hpe : ∀ e, pr (em e) = e) (F : Fld h h' em pr z r N X) {r₁ K : ℝ} (h1 : r₁ ≤ r) (hK : 0 ≤ K) (hD : ∀ x ∈ BB em pr z r₁, ‖fderiv ℂ X x ∘L em - 1‖ ≤ K * ‖pr x‖)
    {y : E} (hy : pr y = 0) (hyz : ‖y - z‖ < r₁) {ρ : ℝ} (hρ : ρ < r₁) {w w' : E'} (hw : ‖w‖ ≤ ρ) (hw' : ‖w'‖ ≤ ρ) :
    ‖(X (y + em w) - w) - (X (y + em w') - w')‖ ≤ K * ρ * ‖w - w'‖ := by
  have hm : ∀ u ∈ Metric.closedBall (0 : E') ρ, y + em u ∈ BB em pr z r₁ := fun u hu => by
    rw [mem_closedBall_zero_iff] at hu
    refine ⟨by rw [map_add, hy, hpe, zero_add]; exact hu.trans_lt hρ, ?_⟩
    rw [map_add, hy, hpe, zero_add, add_sub_cancel_right]; exact hyz
  have h2 : ∀ u ∈ Metric.closedBall (0 : E') ρ, HasFDerivWithinAt (fun u => X (y + em u) - u) (fderiv ℂ X (y + em u) ∘L em - 1) (Metric.closedBall (0 : E') ρ) u := fun u hu => by
    have h3 : HasFDerivAt X (fderiv ℂ X (y + em u)) (y + em u) := (F.dif.differentiableAt ((BB_open z r).mem_nhds (BB_mono h1 (hm u hu)))).hasFDerivAt
    exact ((h3.comp u (em.hasFDerivAt.const_add y)).sub (hasFDerivAt_id u)).hasFDerivWithinAt
  refine (convex_closedBall (0 : E') ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le h2 (fun u hu => ?_) (mem_closedBall_zero_iff.2 hw') (mem_closedBall_zero_iff.2 hw)
  have h4 := hD _ (hm u hu)
  rw [map_add, hy, hpe, zero_add] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) hK)

end Quad

end LF

end Part_LF5

section Part_LF6

set_option linter.all false

open Topology Filter Set

namespace LF

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- the right side of the equation -/
noncomputable def GG (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (X : E → E') (t : ℝ) (x : E) (b : E') : E' := ((t : ℂ) ^ 2)⁻¹ • (X (x - em (pr x) + em ((t : ℂ) • b)) - (t : ℂ) • b)

/-- the solution `a(t) = pr x + A t x` of the regular equation -/
structure Cht (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) (r : ℝ) (X : E → E') (K r₂ : ℝ) (A : ℝ → E → E') : Prop where
  pos : 0 < r₂
  le : 2 * r₂ ≤ r
  K0 : 0 ≤ K
  Kr : 4 * K * r₂ ≤ 1
  dom : ∀ x ∈ BB em pr z r₂, ∀ t ∈ Icc (0 : ℝ) 1, ∀ b : E', ‖b‖ ≤ 2 * r₂ → x - em (pr x) + em ((t : ℂ) • b) ∈ BB em pr z r
  gb : ∀ x ∈ BB em pr z r₂, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ b : E', ‖b‖ ≤ 2 * r₂ → ‖GG em pr X t x b‖ ≤ K * ‖b‖ ^ 2
  ball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ BB em pr z r₂, ‖A t x‖ ≤ r₂
  zero : ∀ x ∈ BB em pr z r₂, A 0 x = 0
  cont : ∀ x ∈ BB em pr z r₂, ContinuousOn (fun t => A t x) (Icc 0 1)
  dif : DifferentiableOn ℂ (A 1) (BB em pr z r₂)
  ode : ∀ x ∈ BB em pr z r₂, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => A t x) (GG em pr X t x (pr x + A t x)) t
  small : ∀ x ∈ BB em pr z r₂, ∀ t ∈ Icc (0 : ℝ) 1, ‖A t x‖ ≤ 4 * K * ‖pr x‖ ^ 2
  int : ∀ x ∈ BB em pr z r₂, ∀ s ∈ Icc (0 : ℝ) 1, A s x = ∫ τ in (0 : ℝ)..1, (s : ℂ) • GG em pr X (s * τ) x (pr x + A (s * τ) x)
  ii : ∀ x ∈ BB em pr z r₂, ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun τ => (s : ℂ) • GG em pr X (s * τ) x (pr x + A (s * τ) x)) MeasureTheory.volume 0 1
  uniq : ∀ x ∈ BB em pr z r₂, ∀ A' : ℝ → E', ContinuousOn A' (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, ‖A' s‖ ≤ r₂) →
    (∀ s ∈ Icc (0 : ℝ) 1, A' s = ∫ τ in (0 : ℝ)..1, (s : ℂ) • GG em pr X (s * τ) x (pr x + A' (s * τ))) → ∀ s ∈ Icc (0 : ℝ) 1, A' s = A s x

variable [FiniteDimensional ℂ E] [CompleteSpace E'] {h h' : ℝ} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r : ℝ} {N : E → E →L[ℂ] E'} {X : E → E'}

set_option maxHeartbeats 1600000 in
theorem cht_ex (hpe : ∀ e, pr (em e) = e) (hz : pr z = 0) (hr : 0 < r) (F : Fld h h' em pr z r N X) : ∃ K r₂ A, Cht em pr z r X K r₂ A := by
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨r₁, hr₁, hr₁r, K, hK, hD⟩ := F.d_bdd hpe hz hr
  obtain ⟨r₂, hr₂, hlt, hKr⟩ : ∃ r₂ : ℝ, 0 < r₂ ∧ 2 * r₂ < r₁ ∧ 4 * K * r₂ ≤ 1 := by
    refine ⟨min (r₁ / 4) (1 / (4 * K + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have := min_le_left (r₁ / 4) (1 / (4 * K + 1)); linarith
    · calc 4 * K * min (r₁ / 4) (1 / (4 * K + 1)) ≤ 4 * K * (1 / (4 * K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  set S := BB em pr z r₂ with hS
  have hSo : IsOpen S := BB_open z r₂
  have hp0 : ∀ x : E, pr (x - em (pr x)) = 0 := fun x => by rw [map_sub, hpe, sub_self]
  have hin : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ∀ b : E', ‖b‖ ≤ 2 * r₂ → x - em (pr x) + em ((t : ℂ) • b) ∈ BB em pr z r₁ := fun x hx t ht b hb => by
    refine ⟨?_, ?_⟩
    · rw [map_add, hp0, hpe, zero_add, nsr, abs_of_nonneg ht.1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hb).trans_lt hlt
    · rw [map_add, hp0, hpe, zero_add, add_sub_cancel_right]; exact hx.2.trans (by linarith)
  have hX0 : ∀ x ∈ S, X (x - em (pr x) + em (0 : E')) = 0 := fun x hx => by
    have h1 := hin x hx 0 ⟨le_rfl, zero_le_one⟩ 0 (by rw [norm_zero]; positivity)
    rw [smul_zero] at h1
    exact F.bas _ (BB_mono hr₁r h1) (by rw [map_zero, add_zero, hp0])
  have ht2 : ∀ {t : ℝ}, 0 < t → ‖((t : ℂ) ^ 2)⁻¹‖ = (t ^ 2)⁻¹ := fun {t} ht => by rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hyz : ∀ x ∈ S, ‖x - em (pr x) - z‖ < r₁ := fun x hx => hx.2.trans (by linarith)
  have gb : ∀ x ∈ S, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ b : E', ‖b‖ ≤ 2 * r₂ → ‖GG em pr X t x b‖ ≤ K * ‖b‖ ^ 2 := fun x hx t ht b hb => by
    have hn : ‖(t : ℂ) • b‖ = t * ‖b‖ := by rw [nsr, abs_of_pos ht.1]
    have h1 := F.quad hpe hr₁r hK hD (hp0 x) (hyz x hx) (ρ := ‖(t : ℂ) • b‖) (by rw [hn]; exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hb).trans_lt hlt) (w := (t : ℂ) • b) (w' := 0) le_rfl (by rw [norm_zero]; positivity)
    rw [hX0 x hx, sub_zero, sub_zero, sub_zero, hn] at h1
    rw [GG, norm_smul, ht2 ht.1]
    calc (t ^ 2)⁻¹ * _ ≤ (t ^ 2)⁻¹ * (K * (t * ‖b‖) * (t * ‖b‖)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * ‖b‖ ^ 2 := by have := ht.1.ne'; field_simp
  have gl : ∀ x ∈ S, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ b b' : E', ‖b‖ ≤ 2 * r₂ → ‖b'‖ ≤ 2 * r₂ → ‖GG em pr X t x b - GG em pr X t x b'‖ ≤ 2 * K * r₂ * ‖b - b'‖ := fun x hx t ht b b' hb hb' => by
    have hn : ∀ b : E', ‖(t : ℂ) • b‖ = t * ‖b‖ := fun b => by rw [nsr, abs_of_pos ht.1]
    have h1 := F.quad hpe hr₁r hK hD (hp0 x) (hyz x hx) (ρ := t * (2 * r₂)) ((mul_le_of_le_one_left (by positivity) ht.2).trans_lt hlt) (w := (t : ℂ) • b) (w' := (t : ℂ) • b')
      (by rw [hn]; exact mul_le_mul_of_nonneg_left hb ht.1.le) (by rw [hn]; exact mul_le_mul_of_nonneg_left hb' ht.1.le)
    rw [← smul_sub, hn] at h1
    rw [GG, GG, ← smul_sub, norm_smul, ht2 ht.1]
    calc (t ^ 2)⁻¹ * _ ≤ (t ^ 2)⁻¹ * (K * (t * (2 * r₂)) * (t * ‖b - b'‖)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * K * r₂ * ‖b - b'‖ := by have := ht.1.ne'; field_simp
  have hbn : ∀ x ∈ S, ∀ δ ∈ Metric.closedBall (0 : E') r₂, ‖pr x + δ‖ ≤ 2 * r₂ := fun x hx δ hδ => by
    rw [mem_closedBall_zero_iff] at hδ
    exact (norm_add_le _ _).trans (by linarith [hx.1])
  have hst : ∀ s ∈ Icc (0 : ℝ) 1, 0 < s → ∀ τ ∈ Ioc (0 : ℝ) 1, s * τ ∈ Ioc (0 : ℝ) 1 := fun s hs h0 τ hτ => ⟨mul_pos h0 hτ.1, mul_le_one₀ hs.2 hτ.1.le hτ.2⟩
  let k : ℝ → ℝ → E → E' → E' := fun s τ x δ => (s : ℂ) • GG em pr X (s * τ) x (pr x + δ)
  have k0 : ∀ τ x δ, k 0 τ x δ = 0 := fun τ x δ => by show ((0 : ℝ) : ℂ) • _ = _; rw [Complex.ofReal_zero, zero_smul]
  have kb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, ∀ δ ∈ Metric.closedBall (0 : E') r₂, ‖k s τ x δ‖ ≤ s * (K * ‖pr x + δ‖ ^ 2) := fun s hs τ hτ x hx δ hδ => by
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, k0, norm_zero, zero_mul]
    · show ‖(s : ℂ) • _‖ ≤ _
      rw [nsr, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left (gb x hx _ (hst s hs h0 τ hτ) _ (hbn x hx δ hδ)) hs.1
  have hKb : ∀ x ∈ S, ∀ δ ∈ Metric.closedBall (0 : E') r₂, K * ‖pr x + δ‖ ^ 2 ≤ r₂ := fun x hx δ hδ => by
    have h1 := hbn x hx δ hδ
    calc K * ‖pr x + δ‖ ^ 2 ≤ K * (2 * r₂) ^ 2 := by gcongr
      _ = 4 * K * r₂ * r₂ := by ring
      _ ≤ 1 * r₂ := mul_le_mul_of_nonneg_right hKr hr₂.le
      _ = r₂ := one_mul _
  have hXc : ∀ x ∈ BB em pr z r, ContinuousAt X x := fun x hx => (F.dif.differentiableAt ((BB_open z r).mem_nhds hx)).continuousAt
  have c1 : ContinuousOn (fun q : ℝ × ℝ × E × E' => k q.1 q.2.1 q.2.2.1 q.2.2.2) (Icc 0 1 ×ˢ Ioc 0 1 ×ˢ S ×ˢ Metric.closedBall 0 r₂) := by
    intro q hq
    ·
      obtain ⟨hs, hτ, hx, hδ⟩ := hq
      rcases hs.1.eq_or_lt with h0 | h0
      · have h1 : Tendsto (fun q : ℝ × ℝ × E × E' => k q.1 q.2.1 q.2.2.1 q.2.2.2) (𝓝[Icc 0 1 ×ˢ Ioc 0 1 ×ˢ S ×ˢ Metric.closedBall 0 r₂] q) (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun q => q.1 * r₂) ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with p hp
            exact (kb _ hp.1 _ hp.2.1 _ hp.2.2.1 _ hp.2.2.2).trans (mul_le_mul_of_nonneg_left (hKb _ hp.2.2.1 _ hp.2.2.2) hp.1.1)
          · have h2 : ContinuousAt (fun q : ℝ × ℝ × E × E' => q.1 * r₂) q := by fun_prop
            have h3 := h2.tendsto
            rw [← h0, zero_mul] at h3
            exact h3.mono_left nhdsWithin_le_nhds
        show Tendsto _ _ (𝓝 (k q.1 q.2.1 q.2.2.1 q.2.2.2))
        rw [← h0, k0]; exact h1
      · have h1 := hst _ hs h0 _ hτ
        have h2 : ContinuousAt (fun q : ℝ × ℝ × E × E' => X (q.2.2.1 - em (pr q.2.2.1) + em (((q.1 * q.2.1 : ℝ) : ℂ) • (pr q.2.2.1 + q.2.2.2)))) q := by
          refine ContinuousAt.comp (g := X) (f := fun q : ℝ × ℝ × E × E' => q.2.2.1 - em (pr q.2.2.1) + em (((q.1 * q.2.1 : ℝ) : ℂ) • (pr q.2.2.1 + q.2.2.2))) (hXc _ (BB_mono hr₁r (hin _ hx _ ⟨h1.1.le, h1.2⟩ _ (hbn _ hx _ hδ)))) ?_
          fun_prop
        have h3 : ContinuousAt (fun q : ℝ × ℝ × E × E' => (((q.1 * q.2.1 : ℝ) : ℂ) ^ 2)⁻¹) q := by
          refine ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ (by exact_mod_cast h1.1.ne'))
        have h4 : ContinuousAt (fun q : ℝ × ℝ × E × E' => ((q.1 * q.2.1 : ℝ) : ℂ) • (pr q.2.2.1 + q.2.2.2)) q := by fun_prop
        have h5 : ContinuousAt (fun q : ℝ × ℝ × E × E' => (q.1 : ℂ)) q := by fun_prop
        exact (h5.smul (h3.smul (h2.sub h4))).continuousWithinAt
  have c2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ A : E → E', DifferentiableOn ℂ A S → (∀ x ∈ S, A x ∈ Metric.closedBall (0 : E') r₂) → DifferentiableOn ℂ (fun x => k s τ x (A x)) S := by
    intro s hs τ hτ A hA hAb
    ·
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]; exact (differentiableOn_const (0 : E')).congr fun x _ => k0 _ _ _
      · have h1 := hst _ hs h0 _ hτ
        intro x hx
        have hAx : DifferentiableAt ℂ A x := hA.differentiableAt (hSo.mem_nhds hx)
        have h2 : DifferentiableAt ℂ (fun x => x - em (pr x) + em (((s * τ : ℝ) : ℂ) • (pr x + A x))) x := by fun_prop
        have h3 : DifferentiableAt ℂ (fun x => X (x - em (pr x) + em (((s * τ : ℝ) : ℂ) • (pr x + A x)))) x :=
          DifferentiableAt.comp (g := X) x (F.dif.differentiableAt ((BB_open z r).mem_nhds (BB_mono hr₁r (hin _ hx _ ⟨h1.1.le, h1.2⟩ _ (hbn _ hx _ (hAb x hx)))))) h2
        have h4 : DifferentiableAt ℂ (fun x => ((s * τ : ℝ) : ℂ) • (pr x + A x)) x := by fun_prop
        exact (((h3.sub h4).const_smul _).const_smul _).differentiableWithinAt
  have c3 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, ∀ δ ∈ Metric.closedBall (0 : E') r₂, ‖k s τ x δ‖ ≤ r₂ := by
    intro s hs τ hτ x hx δ hδ
    · exact (kb s hs τ hτ x hx δ hδ).trans ((mul_le_of_le_one_left (by positivity) hs.2).trans (hKb x hx δ hδ))
  have c4 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, ∀ δ ∈ Metric.closedBall (0 : E') r₂, ∀ δ' ∈ Metric.closedBall (0 : E') r₂, ‖k s τ x δ - k s τ x δ'‖ ≤ ‖δ - δ'‖ / 2 := by
    intro s hs τ hτ x hx δ hδ δ' hδ'
    · rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, k0, k0, sub_zero, norm_zero]; positivity
      · show ‖(s : ℂ) • _ - (s : ℂ) • _‖ ≤ _
        rw [← smul_sub, nsr, abs_of_pos h0]
        have h1 := gl x hx _ (hst s hs h0 τ hτ) _ _ (hbn x hx δ hδ) (hbn x hx δ' hδ')
        rw [add_sub_add_left_eq_sub] at h1
        refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (h1.trans ?_)
        nlinarith [norm_nonneg (δ - δ')]
  obtain ⟨A, hA, hint, huq⟩ := fixK (X := E) (E := E') (k := k) hSo hr₂ c1 c2 c3 c4
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ‖A t x‖ ≤ r₂ := fun t ht x hx => by have := hA.2.2 t ht x hx; rwa [sub_zero] at this
  have hcont : ∀ x ∈ S, ContinuousOn (fun t => A t x) (Icc 0 1) := fun x hx => hA.1.comp (f := fun s : ℝ => (s, x)) (by fun_prop) fun s hs => ⟨hs, hx⟩
  have hI : ∀ {τ : ℝ}, τ ∈ Ioc (0 : ℝ) 1 → τ ∈ Icc (0 : ℝ) 1 := fun h => ⟨h.1.le, h.2⟩
  have hii : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun τ => k s τ x (A (s * τ) x)) MeasureTheory.volume 0 1 := fun x hx s hs => by
    have hm : ∀ τ ∈ Ioc (0 : ℝ) 1, s * τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨mul_nonneg hs.1 hτ.1.le, mul_le_one₀ hs.2 hτ.1.le hτ.2⟩
    refine ii_of (K := r₂) ?_ (fun τ hτ => c3 s hs τ hτ x hx _ (mem_closedBall_zero_iff.2 (hball _ (hm τ hτ) x hx))) ⟨zero_le_one, le_rfl⟩
    have h1 : ContinuousOn (fun τ : ℝ => A (s * τ) x) (Ioc 0 1) := (hcont x hx).comp (f := fun τ : ℝ => s * τ) (by fun_prop) hm
    have h3 : ContinuousOn (fun τ : ℝ => (s, τ, x, A (s * τ) x)) (Ioc 0 1) := continuousOn_const.prodMk (continuousOn_id.prodMk (continuousOn_const.prodMk h1))
    exact c1.comp h3 fun τ hτ => ⟨hs, hτ, hx, mem_closedBall_zero_iff.2 (hball _ (hm τ hτ) x hx)⟩
  refine ⟨K, r₂, A, hr₂, by linarith, hK, hKr, fun x hx t ht b hb => BB_mono hr₁r (hin x hx t ht b hb), gb, hball, fun x hx => ?_, hcont, hA.2.1 1 ⟨zero_le_one, le_rfl⟩, fun x hx t ht => ?_, fun x hx t ht => ?_, fun x hx s hs => hint s hs x hx, hii,
    fun x hx A' h1 h2 h3 => huq x hx A' h1 (fun s hs => mem_closedBall_zero_iff.2 (h2 s hs)) h3⟩
  · rw [hint 0 ⟨le_rfl, zero_le_one⟩ x hx]
    simp only [k0, intervalIntegral.integral_zero]
  ·
    let g : ℝ → E' := fun σ => GG em pr X σ x (pr x + A σ x)
    have hgb : ∀ σ ∈ Ioc (0 : ℝ) 1, ‖g σ‖ ≤ r₂ := fun σ hσ => (gb x hx σ hσ _ (hbn x hx _ (mem_closedBall_zero_iff.2 (hball σ (hI hσ) x hx)))).trans (hKb x hx _ (mem_closedBall_zero_iff.2 (hball σ (hI hσ) x hx)))
    have hgc : ContinuousOn g (Ioc 0 1) := fun σ hσ => by
      have h1 : ContinuousWithinAt (fun σ => A σ x) (Ioc 0 1) σ := (hcont x hx σ (hI hσ)).mono Ioc_subset_Icc_self
      have h5 : ContinuousWithinAt (fun σ : ℝ => (σ : ℂ)) (Ioc 0 1) σ := Complex.continuous_ofReal.continuousWithinAt
      have h4 : ContinuousWithinAt (fun σ : ℝ => (σ : ℂ) • (pr x + A σ x)) (Ioc 0 1) σ := h5.smul (continuousWithinAt_const.add h1)
      have h6 : ContinuousWithinAt (fun σ : ℝ => x - em (pr x) + em ((σ : ℂ) • (pr x + A σ x))) (Ioc 0 1) σ := continuousWithinAt_const.add (em.continuous.continuousAt.comp_continuousWithinAt h4)
      have h2 : ContinuousWithinAt (fun σ : ℝ => X (x - em (pr x) + em ((σ : ℂ) • (pr x + A σ x)))) (Ioc 0 1) σ :=
        (hXc _ (BB_mono hr₁r (hin _ hx _ (hI hσ) _ (hbn _ hx _ (mem_closedBall_zero_iff.2 (hball σ (hI hσ) x hx)))))).comp_continuousWithinAt (f := fun σ : ℝ => x - em (pr x) + em ((σ : ℂ) • (pr x + A σ x))) h6
      exact ((h5.pow 2).inv₀ (pow_ne_zero _ (by show (σ : ℂ) ≠ 0; exact_mod_cast hσ.1.ne'))).smul (h2.sub h4)
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, A s x = ∫ σ in (0 : ℝ)..s, g σ := fun s hs => by
      rw [hint s hs x hx]
      have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g s
      rw [mul_zero, mul_one] at h2
      rw [← h2, ← Complex.coe_smul]
      exact intervalIntegral.integral_smul (s : ℂ) (fun τ => g (s * τ))
    have h3 : HasDerivAt (fun s => ∫ σ in (0 : ℝ)..s, g σ) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (ii_of hgc hgb ⟨ht.1.le, ht.2.le⟩) ((hgc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) ((hgc.mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds ht.1 ht.2))
    exact h3.congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using h1 s ⟨hs.1.le, hs.2.le⟩)
  ·
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ (hcont x hx).norm
    obtain ⟨m, hm⟩ : ∃ m, m = ‖A t₀ x‖ := ⟨_, rfl⟩
    have hmx : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t x‖ ≤ m := fun t ht => by rw [hm]; exact hmax ht
    have h1 : m ≤ K * (‖pr x‖ + m) ^ 2 := by
      have hm2 : m = ‖∫ τ in (0 : ℝ)..1, k t₀ τ x (A (t₀ * τ) x)‖ := by rw [hm, hint t₀ ht₀ x hx]
      have h4 : ‖∫ τ in (0 : ℝ)..1, k t₀ τ x (A (t₀ * τ) x)‖ ≤ K * (‖pr x‖ + m) ^ 2 * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
        rw [uIoc_of_le zero_le_one] at hτ
        have h5 : t₀ * τ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht₀.1 hτ.1.le, mul_le_one₀ ht₀.2 hτ.1.le hτ.2⟩
        refine (kb t₀ ht₀ τ hτ x hx _ (mem_closedBall_zero_iff.2 (hball _ h5 x hx))).trans ((mul_le_of_le_one_left (by positivity) ht₀.2).trans ?_)
        have h6 : ‖pr x + A (t₀ * τ) x‖ ≤ ‖pr x‖ + m := (norm_add_le _ _).trans (by linarith [hmx _ h5])
        gcongr
      rw [sub_zero, abs_one, mul_one] at h4
      exact hm2.trans_le h4
    have hm0 : 0 ≤ m := by rw [hm]; exact norm_nonneg _
    have hmr : m ≤ r₂ := by rw [hm]; exact hball t₀ ht₀ x hx
    have hx1 : ‖pr x‖ < r₂ := hx.1
    have hp := norm_nonneg (pr x)
    have h2 : m ≤ ‖pr x‖ := by
      have : K * (‖pr x‖ + m) ^ 2 ≤ 1 / 2 * (‖pr x‖ + m) := by
        have h7 : K * (‖pr x‖ + m) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (by linarith : ‖pr x‖ + m ≤ 2 * r₂) hK).trans (by linarith)
        rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h7 (by linarith)
      linarith
    refine (hmx t ht).trans (h1.trans ?_)
    calc K * (‖pr x‖ + m) ^ 2 ≤ K * (2 * ‖pr x‖) ^ 2 := by gcongr; linarith
      _ = 4 * K * ‖pr x‖ ^ 2 := by ring

end LF

end Part_LF6

section Part_LF7

set_option linter.all false

open Topology Filter Set

namespace LF

variable {ι E ι' E' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E']

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {a' : ι' → E' →L[ℂ] ℂ} {v' : ι' → E'} {s' : ι' → ι' → ι'} {h' : ℝ} {j : ι' → ι} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r : ℝ} {N : E → E →L[ℂ] E'} {X : E → E'}

/-- a symmetry `g` of the system that fixes `z`, with its action `g'` on the component -/
structure Eqv (a : ι → E →L[ℂ] ℂ) (v : ι → E) (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) (g : E →L[ℂ] E) (g' : E' →L[ℂ] E') (σ : ι → ι) : Prop where
  bij : Function.Bijective σ
  ga : ∀ i x, a (σ i) (g x) = a i x
  gv : ∀ i, v (σ i) = g (v i)
  gz : g z = z
  gp : ∀ x, pr (g x) = g' (pr x)
  ge : ∀ e, g (em e) = em (g' e)

variable {g : E →L[ℂ] E} {g' : E' →L[ℂ] E'} {σ : ι → ι}

theorem Eqv.OP_K (Q : Eqv a v em pr z g g' σ) (x ξ w : E) : OP a v (Kf a z) (g x) (g ξ) (g w) = g (OP a v (Kf a z) x ξ w) := by
  have h1 : ∀ i, a (σ i) z = a i z := fun i => by have := Q.ga i z; rwa [Q.gz] at this
  rw [OP_apply, OP_apply, map_sum]
  symm
  refine Finset.sum_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ k _ h => Q.bij.1 h) (fun i hi => ?_) fun i _ => ?_
  · rw [mem_Kf, h1]; exact mem_Kf.1 hi
  · obtain ⟨k, rfl⟩ := Q.bij.2 i
    exact ⟨k, by rw [mem_Kf, ← h1]; exact mem_Kf.1 hi, rfl⟩
  · rw [map_smul, Q.ga, Q.ga, Q.ga, Q.gv]

theorem Eqv.pth (Q : Eqv a v em pr z g g' σ) (x : E) (t : ℝ) : pth em pr (g x) t = g (pth em pr x t) := by
  simp only [LF.pth, map_add, map_sub, map_smul, Q.gp, Q.ge]

/-- **the gauge is equivariant** -/
theorem Eqv.gau (Q : Eqv a v em pr z g g' σ) (C : Cmp a v s h a' v' s' h' j em pr z) (G : Gau a v h' em pr z r N) {x : E} (hx : x ∈ BB em pr z r) (hgx : g x ∈ BB em pr z r) (w : E) : N (g x) (g w) = g' (N x w) := by
  obtain ⟨K, hK0, hK, hKb⟩ := G.sm
  set P : E →L[ℂ] E := em ∘L pr with hP
  let q : (E →L[ℂ] E') →L[ℂ] (E →L[ℂ] E') := (ContinuousLinearMap.compL ℂ E E E').flip (1 - P)
  have hqa : ∀ X, q X = X ∘L (1 - P) := fun X => rfl
  have hPP : ∀ w, P (P w) = P w := fun w => by show em (pr (em (pr w))) = em (pr w); rw [C.pe]
  let F : ℝ → E →L[ℂ] E' := fun t => N (LF.pth em pr (g x) t) ∘L g - g' ∘L N (LF.pth em pr x t)
  let A₁ : (E →L[ℂ] E') →L[ℂ] (E →L[ℂ] E') := (ContinuousLinearMap.compL ℂ E E E').flip g
  let A₂ : (E →L[ℂ] E') →L[ℂ] (E →L[ℂ] E') := ContinuousLinearMap.compL ℂ E E' E' g'
  have hF : F = fun t => A₁ (N (LF.pth em pr (g x) t)) - A₂ (N (LF.pth em pr x t)) := rfl
  have hdN : ∀ x ∈ BB em pr z r, HasFDerivAt N (fderiv ℂ N x) x := fun x hx => (G.dif.differentiableAt ((BB_open z r).mem_nhds hx)).hasFDerivAt
  have hd : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt F (A₁ (((t⁻¹ : ℝ) : ℂ) • fderiv ℂ N (LF.pth em pr (g x) t) (em (pr (LF.pth em pr (g x) t)))) - A₂ (((t⁻¹ : ℝ) : ℂ) • fderiv ℂ N (LF.pth em pr x t) (em (pr (LF.pth em pr x t))))) t := fun t ht =>
    ((A₁.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (path_d C.pe ht.1.ne' (hdN _ (pth_mem C.pe hgx ⟨ht.1.le, ht.2⟩)))).sub ((A₂.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (path_d C.pe ht.1.ne' (hdN _ (pth_mem C.pe hx ⟨ht.1.le, ht.2⟩))))
  have key := uniB (q := q) (cp := ‖P‖) (cq := ‖(1 : E →L[ℂ] E) - P‖) (lam := h' / 2) (K := K) (e := F) (h := fun t => F t ∘L OP a v (Kf a z) (LF.pth em pr x t) (P x)) (fun X => ?_) (fun X => ?_) (fun X => ?_) (norm_nonneg _) (norm_nonneg _) (half_pos C.sml.pos) hK0 hK
    (fun t ht => ?_) (fun t ht => ?_) ?_
  · have h2 : ContinuousWithinAt F (Iio 1) 1 := (hd 1 ⟨one_pos, le_rfl⟩).continuousAt.continuousWithinAt
    have h3 : F =ᶠ[𝓝[<] 1] fun _ => 0 := by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using key t ht
    have h4 : F 1 = 0 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' h3.symm)
    have h5 := congrArg (fun L => L w) h4
    simp only [F, pth_one] at h5
    exact sub_eq_zero.1 h5
  · ext w; show X ((w - P w) - P (w - P w)) = X (w - P w); rw [map_sub P, hPP, sub_self, sub_zero]
  · have : X - q X = X ∘L P := by ext w; show X w - X (w - P w) = X (P w); rw [map_sub, sub_sub_cancel]
    rw [this, mul_comm]; exact X.opNorm_comp_le P
  · rw [hqa, mul_comm]; exact X.opNorm_comp_le _
  · refine (hd t ⟨ht.1, ht.2.le⟩).congr_deriv ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [G.rad _ (pth_mem C.pe hgx ht'), G.rad _ (pth_mem C.pe hx ht')]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have e1 : em (pr (LF.pth em pr (g x) t)) = (t : ℂ) • g (em (pr x)) := by rw [Q.pth, Q.gp, ← Q.ge, pr_pth C.pe, map_smul, map_smul]
    have e2 : em (pr (LF.pth em pr x t)) = (t : ℂ) • em (pr x) := by rw [pr_pth C.pe, map_smul]
    rw [e1, e2, OP_smul, OP_smul, hqa]
    ext w
    show ((t⁻¹ : ℝ) : ℂ) • (N (LF.pth em pr (g x) t) ((t : ℂ) • OP a v (Kf a z) (LF.pth em pr (g x) t) (g (em (pr x))) (g w)) - ((h' / 2 : ℝ) : ℂ) • (N (LF.pth em pr (g x) t) (g w) - N (LF.pth em pr (g x) t) (em (pr (g w))))) -
      g' (((t⁻¹ : ℝ) : ℂ) • (N (LF.pth em pr x t) ((t : ℂ) • OP a v (Kf a z) (LF.pth em pr x t) (em (pr x)) w) - ((h' / 2 : ℝ) : ℂ) • (N (LF.pth em pr x t) w - N (LF.pth em pr x t) (em (pr w))))) =
      (N (LF.pth em pr (g x) t) (g (OP a v (Kf a z) (LF.pth em pr x t) (em (pr x)) w)) - g' (N (LF.pth em pr x t) (OP a v (Kf a z) (LF.pth em pr x t) (em (pr x)) w))) -
        ((h' / 2 / t : ℝ) : ℂ) • (N (LF.pth em pr (g x) t) (g (w - em (pr w))) - g' (N (LF.pth em pr x t) (w - em (pr w))))
    have e3 : ∀ y : E, OP a v (Kf a z) (LF.pth em pr (g x) t) (g y) (g w) = g (OP a v (Kf a z) (LF.pth em pr x t) y w) := fun y => by rw [Q.pth, Q.OP_K]
    have e4 : em (pr (g w)) = g (em (pr w)) := by rw [Q.gp, Q.ge]
    rw [e3, e4]
    have h5 : ((h' / 2 / t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) * ((h' / 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]; congr 1; ring
    have h6 : ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht.1.ne', Complex.ofReal_one]
    rw [h5]
    simp only [map_sub, map_smul, smul_sub, smul_smul, h6, one_smul]
    abel
  · rw [mul_comm]
    exact ((F t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hKb x hx t ⟨ht.1.le, ht.2.le⟩) (norm_nonneg _))
  · have lim : ∀ x ∈ BB em pr z r, Tendsto (fun t => N (LF.pth em pr x t)) (𝓝[>] 0) (𝓝 pr) := fun x hx => by
      have hy : LF.pth em pr x 0 ∈ BB em pr z r := pth_mem C.pe hx ⟨le_rfl, zero_le_one⟩
      have hy0 : pr (LF.pth em pr x 0) = 0 := by rw [pr_pth C.pe]; simp
      have hp : Tendsto (LF.pth em pr x) (𝓝[>] 0) (𝓝 (LF.pth em pr x 0)) := (pth_cont x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have := (hdN _ hy).continuousAt.tendsto.comp hp
      rwa [G.bas _ hy hy0] at this
    have h1 : Tendsto F (𝓝[>] 0) (𝓝 (A₁ pr - A₂ pr)) := ((A₁.continuous.tendsto _).comp (lim _ hgx)).sub ((A₂.continuous.tendsto _).comp (lim _ hx))
    have h2 : A₁ pr - A₂ pr = 0 := by ext w; show pr (g w) - g' (pr w) = 0; rw [Q.gp, sub_self]
    rwa [h2] at h1

/-- **the field is equivariant** -/
theorem Eqv.fld (Q : Eqv a v em pr z g g' σ) (C : Cmp a v s h a' v' s' h' j em pr z) (G : Gau a v h' em pr z r N) (F : Fld h h' em pr z r N X) {x : E} (hx : x ∈ BB em pr z r) (hgx : g x ∈ BB em pr z r) : X (g x) = g' (X x) := by
  refine F.inj _ hgx _ _ ?_
  rw [F.key _ hgx, ← Q.ge, Q.gau C G hx hgx, Q.gau C G hx hgx, F.key _ hx, map_smul]

theorem Eqv.rhs (Q : Eqv a v em pr z g g' σ) (C : Cmp a v s h a' v' s' h' j em pr z) (G : Gau a v h' em pr z r N) (F : Fld h h' em pr z r N X) {x : E} {t : ℝ} {b : E'} (hx : x - em (pr x) + em ((t : ℂ) • b) ∈ BB em pr z r)
    (hgx : g x - em (pr (g x)) + em ((t : ℂ) • g' b) ∈ BB em pr z r) : LF.GG em pr X t (g x) (g' b) = g' (LF.GG em pr X t x b) := by
  have e1 : g x - em (pr (g x)) + em ((t : ℂ) • g' b) = g (x - em (pr x) + em ((t : ℂ) • b)) := by
    rw [map_add, map_sub, Q.gp, Q.ge, Q.ge, show g' ((t : ℂ) • b) = (t : ℂ) • g' b from map_smul _ _ _]
  rw [e1] at hgx
  rw [LF.GG, LF.GG, e1, Q.fld C G F hx hgx, map_smul g', map_sub g', map_smul g']

variable [CompleteSpace E']

/-- **the solution of the equation is equivariant**, near `z` -/
theorem Eqv.sol (Q : Eqv a v em pr z g g' σ) (C : Cmp a v s h a' v' s' h' j em pr z) (G : Gau a v h' em pr z r N) (F : Fld h h' em pr z r N X) {K r₂ : ℝ} {A : ℝ → E → E'} (H : Cht em pr z r X K r₂ A) :
    ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, A t (g x) = g' (A t x) := by
  have hc1 : Tendsto (fun x => ‖g'‖ * (4 * K * ‖pr x‖ ^ 2)) (𝓝 z) (𝓝 0) := by
    have : Continuous fun x => ‖g'‖ * (4 * K * ‖pr x‖ ^ 2) := by fun_prop
    have h1 := this.tendsto z
    simpa [C.prz] using h1
  have hc2 : Tendsto (fun x => ‖g'‖ * ‖pr x‖) (𝓝 z) (𝓝 0) := by
    have : Continuous fun x => ‖g'‖ * ‖pr x‖ := by fun_prop
    have h1 := this.tendsto z
    simpa [C.prz] using h1
  have hz : BB em pr z r₂ ∈ 𝓝 z := (BB_open z r₂).mem_nhds (BB_self C.pe C.prz H.pos)
  have hg : ∀ᶠ x in 𝓝 z, g x ∈ BB em pr z r₂ := g.continuous.continuousAt.eventually (by rw [Q.gz]; exact hz)
  filter_upwards [hz, hg, hc1.eventually (gt_mem_nhds H.pos), hc2.eventually (gt_mem_nhds H.pos)] with x hx hgx h1 h2 t ht
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' (A t x)‖ ≤ r₂ := fun t ht => (g'.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (H.small x hx t ht) (norm_nonneg _)).trans h1.le)
  symm
  refine H.uniq (g x) hgx (fun t => g' (A t x)) (g'.continuous.comp_continuousOn (H.cont x hx)) hb (fun s hs => ?_) t ht
  rw [H.int x hx s hs, ← ContinuousLinearMap.intervalIntegral_comp_comm]
  · refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    have hst : s * τ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hτ.1, mul_le_one₀ hs.2 hτ.1 hτ.2⟩
    show g' ((s : ℂ) • _) = (s : ℂ) • LF.GG em pr X (s * τ) (g x) (pr (g x) + g' (A (s * τ) x))
    have h3 : pr (g x) + g' (A (s * τ) x) = g' (pr x + A (s * τ) x) := by rw [map_add, Q.gp]
    have h4 : ‖pr x + A (s * τ) x‖ ≤ 2 * r₂ := (norm_add_le _ _).trans (by linarith [hx.1, H.ball _ hst x hx])
    have h5 : ‖g' (pr x + A (s * τ) x)‖ ≤ 2 * r₂ := by
      rw [map_add]; refine (norm_add_le _ _).trans ?_
      have := (g'.le_opNorm (pr x)).trans h2.le
      linarith [hb _ hst]
    rw [h3, Q.rhs C G F (H.dom x hx _ hst _ h4) (H.dom _ hgx _ hst _ h5), map_smul]
  · exact H.ii x hx s hs

omit [CompleteSpace E'] in
/-- a function with bounded derivative on `(0, 1)`, continuous on `[0, 1]` -/
theorem mv0 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f f' : ℝ → G} {K : ℝ} (hc : ContinuousOn f (Icc 0 1)) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f' t‖ ≤ K) (hK : 0 ≤ K) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f 0‖ ≤ K := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, sub_self, norm_zero]; exact hK
  · have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f t - f ε‖ ≤ K := by
      filter_upwards [Ioo_mem_nhdsGT h0] with ε hε
      have h2 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f) (f' := f') (a := ε) (b := t) (C := K) (hc.mono fun x hx => ⟨hε.1.le.trans hx.1, hx.2.trans ht.2⟩)
        (fun x hx => (hd x ⟨hε.1.trans_le hx.1, hx.2.trans_le ht.2⟩).hasDerivWithinAt) (fun x hx => hb x ⟨hε.1.trans_le hx.1, hx.2.trans_le ht.2⟩) t ⟨hε.2.le, le_rfl⟩
      refine h2.trans (mul_le_of_le_one_right hK ?_); linarith [hε.1, ht.2]
    have h3 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT one_pos))
    exact le_of_tendsto (tendsto_const_nhds.sub h3).norm h1

/-- the reflections of the component are symmetries -/
theorem Cmp.refl (C : Cmp a v s h a' v' s' h' j em pr z) (k : ι') :
    Eqv a v em pr z (1 - ((2 : ℂ) • a (j k)).smulRight (v (j k))) (1 - ((2 : ℂ) • a' k).smulRight (v' k)) (s (j k)) := by
  have hg : ∀ x : E, (1 - ((2 : ℂ) • a (j k)).smulRight (v (j k)) : E →L[ℂ] E) x = x - (2 * a (j k) x) • v (j k) := fun x => rfl
  have hg' : ∀ x : E', (1 - ((2 : ℂ) • a' k).smulRight (v' k) : E' →L[ℂ] E') x = x - (2 * a' k x) • v' k := fun x => rfl
  refine ⟨⟨fun x y hxy => ?_, fun y => ⟨s (j k) y, C.big.inv _ _⟩⟩, fun i x => ?_, fun i => ?_, ?_, fun x => ?_, fun e => ?_⟩
  · have := congrArg (s (j k)) hxy; rwa [C.big.inv, C.big.inv] at this
  · rw [hg, C.big.ref, map_sub, map_smul, map_sub, map_smul, C.big.one, smul_eq_mul, smul_eq_mul]; ring
  · rw [hg, C.big.rev, C.big.sym (j k) i]
  · rw [hg, C.jz, mul_zero, zero_smul, sub_zero]
  · rw [hg, hg', map_sub, map_smul, C.av, C.ve, C.pe]
  · rw [hg, hg', map_sub, map_smul, C.je, C.ve]

/-- **the field keeps the mirrors of the component**: `a'_k(X(y + w)) = a'_k(w) (1 + O(w))` -/
theorem mir (C : Cmp a v s h a' v' s' h' j em pr z) (G : Gau a v h' em pr z r N) (F : Fld h h' em pr z r N X) [FiniteDimensional ℂ E] :
    ∃ r₃ C₁ : ℝ, 0 < r₃ ∧ r₃ ≤ r ∧ 0 ≤ C₁ ∧ ∀ x ∈ BB em pr z r₃, ∀ k, ‖a' k (X x) - a' k (pr x)‖ ≤ C₁ * ‖pr x‖ * ‖a' k (pr x)‖ := by
  obtain ⟨r₁, hr₁, hr₁r, K, hK, hD⟩ := F.d_bdd C.pe C.prz G.pos
  let c : ι' → ℝ := fun k => ‖a' k‖ * ‖v' k‖
  have hc0 : ∀ k, 0 ≤ c k := fun k => by positivity
  let S₀ : ℝ := ∑ k, c k
  have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun k _ => hc0 k
  have hcS : ∀ k, c k ≤ S₀ := fun k => Finset.single_le_sum (f := c) (fun k _ => hc0 k) (Finset.mem_univ k)
  refine ⟨r₁ / (2 * (1 + S₀)), K * (1 + S₀) * S₀, by positivity, ?_, by positivity, fun x hx k => ?_⟩
  · refine le_trans ?_ hr₁r
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hle : r₁ / (2 * (1 + S₀)) ≤ r₁ / 2 := by
    refine div_le_div_of_nonneg_left hr₁.le two_pos ?_; linarith
  set w := pr x with hw
  set w' := w - a' k w • v' k with hw'
  have hak : ‖a' k w • v' k‖ ≤ S₀ * ‖w‖ := by
    rw [norm_smul]
    calc ‖a' k w‖ * ‖v' k‖ ≤ ‖a' k‖ * ‖w‖ * ‖v' k‖ := by gcongr; exact (a' k).le_opNorm w
      _ = c k * ‖w‖ := by simp only [c]; ring
      _ ≤ S₀ * ‖w‖ := mul_le_mul_of_nonneg_right (hcS k) (norm_nonneg _)
  have hn : ‖w'‖ ≤ (1 + S₀) * ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_; linarith
  have hy : pr (x - em w) = 0 := by rw [map_sub, C.pe, sub_self]
  have hyz : ‖x - em w - z‖ < r₁ := hx.2.trans_le (hle.trans (by linarith))
  have hρ : (1 + S₀) * ‖w‖ < r₁ := by
    have h1 : ‖w‖ < r₁ / (2 * (1 + S₀)) := hx.1
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg w]
  have h1 := F.quad C.pe hr₁r hK hD hy hyz hρ (w := w) (w' := w') (by nlinarith [norm_nonneg w]) hn
  have h2 : x - em w + em w = x := sub_add_cancel _ _
  have hin : x - em w + em w' ∈ BB em pr z r := by
    refine ⟨?_, ?_⟩
    · rw [map_add, hy, C.pe, zero_add]; exact (hn.trans_lt hρ).trans_le hr₁r
    · rw [map_add, hy, C.pe, zero_add, add_sub_cancel_right]; exact hyz.trans_le hr₁r
  have ha0 : a' k w' = 0 := by rw [hw', map_sub, map_smul, C.sml.one, smul_eq_mul, mul_one, sub_self]
  have hfix : (1 - ((2 : ℂ) • a (j k)).smulRight (v (j k)) : E →L[ℂ] E) (x - em w + em w') = x - em w + em w' := by
    show x - em w + em w' - (2 * a (j k) (x - em w + em w')) • v (j k) = _
    rw [C.av, map_add, hy, C.pe, zero_add, ha0, mul_zero, zero_smul, sub_zero]
  have h3 := (C.refl k).fld C G F hin (by rw [hfix]; exact hin)
  rw [hfix] at h3
  have h4 : a' k (X (x - em w + em w')) = 0 := by
    have h5 := congrArg (a' k) h3
    have h6 : a' k ((1 - ((2 : ℂ) • a' k).smulRight (v' k) : E' →L[ℂ] E') (X (x - em w + em w'))) = - a' k (X (x - em w + em w')) := by
      show a' k (X (x - em w + em w') - (2 * a' k (X (x - em w + em w'))) • v' k) = _
      rw [map_sub, map_smul, C.sml.one, smul_eq_mul]; ring
    rw [h6] at h5
    exact self_eq_neg.1 h5
  rw [h2] at h1
  have h7 : a' k (X x) - a' k w = a' k ((X x - w) - (X (x - em w + em w') - w')) := by rw [map_sub, map_sub, map_sub, h4, ha0]; ring
  have h8 : ‖w - w'‖ = ‖a' k w‖ * ‖v' k‖ := by rw [hw', sub_sub_cancel, norm_smul]
  rw [h7]
  calc _ ≤ ‖a' k‖ * ‖(X x - w) - (X (x - em w + em w') - w')‖ := (a' k).le_opNorm _
    _ ≤ ‖a' k‖ * (K * ((1 + S₀) * ‖w‖) * ‖w - w'‖) := by gcongr
    _ = K * (1 + S₀) * c k * ‖w‖ * ‖a' k w‖ := by rw [h8]; simp only [c]; ring
    _ ≤ K * (1 + S₀) * S₀ * ‖w‖ * ‖a' k w‖ := by gcongr; exact hcS k

end LF

end Part_LF7

section Part_LF8

set_option linter.all false

open Topology Filter Set

namespace LF

variable {ι E ι' E' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E']

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {a' : ι' → E' →L[ℂ] ℂ} {v' : ι' → E'} {s' : ι' → ι' → ι'} {h' : ℝ} {j : ι' → ι} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r : ℝ} {N : E → E →L[ℂ] E'} {X : E → E'}

/-- a function on `(0, 1]` with derivative `0` and limit `L` at `0` -/
theorem const_lim {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : ℝ → G} {L : G} (hc : ContinuousOn u (Ioc 0 1)) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u 0 t) (hL : Tendsto u (𝓝[>] 0) (𝓝 L)) : u 1 = L := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε = u 1 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have h2 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := u) (f' := fun _ => 0) (a := ε) (b := 1) (C := 0) (hc.mono fun x hx => ⟨hε.1.trans_le hx.1, hx.2⟩)
      (fun x hx => (hd x ⟨hε.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt) (fun x hx => by rw [norm_zero]) 1 ⟨hε.2.le, le_rfl⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h2; exact h2.symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)) hL

/-- the derivative of `t ↦ t^(-c) u(t)` if `u' = (c/t) u` -/
theorem rpow_d {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {u : ℝ → G} {c t : ℝ} (ht : 0 < t) (hu : HasDerivAt u (((c / t : ℝ) : ℂ) • u t) t) : HasDerivAt (fun t => ((t ^ (-c) : ℝ) : ℂ) • u t) 0 t := by
  have h7 : HasDerivAt (fun s : ℝ => ((s ^ (-c) : ℝ) : ℂ)) ((-c * t ^ (-c - 1) : ℝ) : ℂ) t := (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).ofReal_comp
  refine (h7.smul hu).congr_deriv ?_
  rw [smul_smul, ← Complex.ofReal_mul, ← add_smul, ← Complex.ofReal_add]
  have : t ^ (-c) * (c / t) + -c * t ^ (-c - 1) = 0 := by rw [Real.rpow_sub_one ht.ne']; ring
  rw [this, Complex.ofReal_zero, zero_smul]

/-- the operator at `x` in the direction `x` -/
theorem OP_self (H : RS a v s h) {x : E} (hx : x ∈ Rg a) (w : E) : OP a v Finset.univ x x w = ((h : ℂ) / 2) • w := by
  rw [OP_apply]
  have : ∀ i, ((1 / 2 : ℂ) * (a i x / a i x) * a i w) • v i = (1 / 2 : ℂ) • (a i w • v i) := fun i => by rw [div_self (hx i), mul_one, smul_smul]
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, H.cas, smul_smul]; congr 1; ring

/-- **homogeneity of a flat covector field** along a real ray -/
theorem IsFl.hom (H : RS a v s h) {θ : E → E →L[ℂ] ℂ} {x : E} (hx : x ∈ Rg a) (hθ : ∀ t ∈ Ioc (0 : ℝ) 1, IsFl a v θ ((t : ℂ) • x)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : θ ((t : ℂ) • x) = ((t ^ (h / 2) : ℝ) : ℂ) • θ x := by
  have hd : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => θ ((t : ℂ) • x)) (((h / 2 / t : ℝ) : ℂ) • θ ((t : ℂ) • x)) t := fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) • x) x t := by have := ((hasDerivAt_id t).ofReal_comp).smul_const x; simpa using this
    refine (((hθ t ht).1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1).congr_deriv ?_
    show fderiv ℂ θ ((t : ℂ) • x) x = _
    rw [(hθ t ht).2]
    ext w
    show θ ((t : ℂ) • x) (OP a v Finset.univ ((t : ℂ) • x) x w) = ((h / 2 / t : ℝ) : ℂ) • θ ((t : ℂ) • x) w
    have hr : (t : ℂ) • x ∈ Rg a := fun i => by rw [map_smul, smul_eq_mul]; exact mul_ne_zero ht0 (hx i)
    have h2 := OP_self H hr w
    rw [map_smul, ContinuousLinearMap.smul_apply] at h2
    have h3 : OP a v Finset.univ ((t : ℂ) • x) x w = ((h / 2 / t : ℝ) : ℂ) • w := by
      refine smul_right_injective E ht0 ?_
      show (t : ℂ) • _ = (t : ℂ) • _
      rw [h2, smul_smul]; congr 1; push_cast; field_simp
    rw [h3, map_smul]
  have hcst : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ((t ^ (-(h / 2)) : ℝ) : ℂ) • θ ((t : ℂ) • x)) 0 t := fun t ht => rpow_d (G := E →L[ℂ] ℂ) (u := fun t : ℝ => θ ((t : ℂ) • x)) (c := h / 2) ht.1 (hd t ⟨ht.1, ht.2.le⟩)
  have hco : ContinuousOn (fun t : ℝ => ((t ^ (-(h / 2)) : ℝ) : ℂ) • θ ((t : ℂ) • x)) (Ioc 0 1) := fun t ht => (rpow_d (G := E →L[ℂ] ℂ) (u := fun t : ℝ => θ ((t : ℂ) • x)) (c := h / 2) ht.1 (hd t ht)).continuousAt.continuousWithinAt
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1]; simp
  · have h2 := norm_image_sub_le_of_norm_deriv_right_le_segment (f' := fun _ => 0) (a := t) (b := 1) (C := 0) (hco.mono fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩)
      (fun x hx => (hcst x ⟨ht.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt) (fun x hx => by rw [norm_zero]) 1 ⟨h1.le, le_rfl⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h2
    have h3 : ((t ^ (h / 2) : ℝ) : ℂ) * ((t ^ (-(h / 2)) : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
    have h4 := congrArg (fun y => ((t ^ (h / 2) : ℝ) : ℂ) • y) h2
    simp only [smul_smul, h3, one_smul, Real.one_rpow, Complex.ofReal_one] at h4
    exact h4.symm

variable [FiniteDimensional ℂ E] [CompleteSpace E']

/-- **THE VALUE**: `θ'` flat on the cone of the path `a(t)`; then at the end point the function of the pulled back covector field is `exp φ` times the function of `θ'` at `pr x` -/
theorem val (C : Cmp a v s h a' v' s' h' j em pr z) (G : Gau a v h' em pr z r N) (F : Fld h h' em pr z r N X) {i₀ : ι'} {φ : E → ℂ} (S : Sca a v em pr z (j i₀) r φ) {K r₂ : ℝ} {A : ℝ → E → E'} (H : Cht em pr z r X K r₂ A)
    {x : E} (hx : x ∈ BB em pr z r₂) (hr : x ∈ Rg a) (hreg : ∀ t ∈ Icc (0 : ℝ) 1, pr x + A t x ∈ Rg a') {θ' : E' → E' →L[ℂ] ℂ} (hθ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Ioc (0 : ℝ) 1, IsFl a' v' θ' ((c : ℂ) • (pr x + A t x))) :
    ((h : ℂ) / 2 + 1)⁻¹ * (Complex.exp (φ (x + em (A 1 x))) • (θ' (pr (x + em (A 1 x))) ∘L N (x + em (A 1 x)))) (x + em (A 1 x)) = Complex.exp (φ x) * (((h' : ℂ) / 2 + 1)⁻¹ * θ' (pr x) (pr x)) := by
  set κ := h / 2 + 1 with hκ
  set κ' := h' / 2 + 1 with hκ'
  have hp := C.big.pos
  have hp' := C.sml.pos
  have hk0 : ((h : ℂ) / 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : h / 2 + 1 ≠ 0)
  have hk0' : ((h' : ℂ) / 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : h' / 2 + 1 ≠ 0)
  let b : ℝ → E' := fun t => pr x + A t x
  let Y : ℝ → E := fun t => x - em (pr x) + em ((t : ℂ) • b t)
  have hbn : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t‖ ≤ 2 * r₂ := fun t ht => (norm_add_le _ _).trans (by linarith [hx.1, H.ball t ht x hx])
  have hYin : ∀ t ∈ Icc (0 : ℝ) 1, Y t ∈ BB em pr z r := fun t ht => H.dom x hx t ht _ (hbn t ht)
  have hYp : ∀ t, pr (Y t) = (t : ℂ) • b t := fun t => by show pr (x - em (pr x) + em _) = _; rw [map_add, map_sub, C.pe, C.pe, sub_self, zero_add]
  have hYr : ∀ t ∈ Ioc (0 : ℝ) 1, Y t ∈ Rg a := fun t ht i => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    by_cases hi : a i z = 0
    · by_cases hj : i ∈ Set.range j
      · obtain ⟨k, rfl⟩ := hj
        rw [C.av, hYp, map_smul, smul_eq_mul]
        exact mul_ne_zero (by exact_mod_cast ht.1.ne') (hreg t ht' k)
      · have : a i (Y t) = a i x := by simp only [Y, map_add, map_sub, C.oth i hi hj, sub_zero, add_zero]
        rw [this]; exact hr i
    · exact G.dom _ (hYin t ht') i (mem_Kf.2 hi)
  have hY1 : Y 1 = x + em (A 1 x) := by show x - em (pr x) + em (((1 : ℝ) : ℂ) • (pr x + A 1 x)) = _; rw [Complex.ofReal_one, one_smul, map_add]; abel
  have hφ : ∀ t, φ (Y t) = φ x := fun t => by
    have e1 : LF.pth em pr (Y t) 0 = LF.pth em pr x 0 := by
      rw [pth_zero, pth_zero, hYp]; show x - em (pr x) + em _ - em _ = _; rw [add_sub_cancel_right]
    rw [← S.ray (Y t) 0, e1, S.ray]
  let Θ : E → E →L[ℂ] ℂ := fun x => Complex.exp (φ x) • (θ' (pr x) ∘L N x)
  have hΘ : ∀ t ∈ Ioc (0 : ℝ) 1, IsFl a v Θ (Y t) := fun t ht => fl_pull C G S (hYin t ⟨ht.1.le, ht.2⟩) (hYr t ht) (by rw [hYp]; exact hθ t ⟨ht.1.le, ht.2⟩ t ht)
  let p : E → ℂ := fun x => ((h : ℂ) / 2 + 1)⁻¹ * Θ x x
  have hpd : ∀ t ∈ Ioc (0 : ℝ) 1, HasFDerivAt p (Θ (Y t)) (Y t) := fun t ht => (hΘ t ht).prim C.big (hYr t ht)
  have hYd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Y (em (((t⁻¹ : ℝ) : ℂ) • X (Y t))) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • b t) ((t : ℂ) • LF.GG em pr X t x (pr x + A t x) + (1 : ℂ) • b t) t := h1.smul ((H.ode x hx t ht).const_add (pr x))
    have h3 := ((em.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2).const_add (x - em (pr x))
    refine h3.congr_deriv ?_
    show em _ = em _
    congr 1
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    show (t : ℂ) • (((t : ℂ) ^ 2)⁻¹ • (X (Y t) - (t : ℂ) • b t)) + (1 : ℂ) • b t = _
    rw [smul_smul, smul_sub, smul_smul]
    have e1 : (t : ℂ) * ((t : ℂ) ^ 2)⁻¹ = ((t⁻¹ : ℝ) : ℂ) := by push_cast; field_simp
    have e2 : ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by push_cast; exact inv_mul_cancel₀ ht0
    rw [e1, e2, sub_add_cancel]
  have hkey : ∀ y ∈ BB em pr z r, Θ y (em (X y)) = ((κ' : ℝ) : ℂ) * p y := fun y hy => by
    show Complex.exp (φ y) * θ' (pr y) (N y (em (X y))) = ((κ' : ℝ) : ℂ) * (((h : ℂ) / 2 + 1)⁻¹ * (Complex.exp (φ y) * θ' (pr y) (N y y)))
    rw [F.key y hy, map_smul, smul_eq_mul, hκ']; push_cast; field_simp
  have hpYd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => p (Y t)) (((κ' / t : ℝ) : ℂ) • p (Y t)) t := fun t ht => by
    refine (((hpd t ⟨ht.1, ht.2.le⟩).restrictScalars ℝ).comp_hasDerivAt t (hYd t ht)).congr_deriv ?_
    show Θ (Y t) (em (((t⁻¹ : ℝ) : ℂ) • X (Y t))) = _
    rw [map_smul, map_smul, hkey _ (hYin t ⟨ht.1.le, ht.2.le⟩), smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]; congr 2; ring
  have hbc : ContinuousOn b (Icc 0 1) := continuousOn_const.add (H.cont x hx)
  have hYc : ContinuousOn Y (Icc 0 1) := continuousOn_const.add (em.continuous.comp_continuousOn (Complex.continuous_ofReal.continuousOn.smul hbc))
  have hu : ContinuousOn (fun t : ℝ => ((t ^ (-κ') : ℝ) : ℂ) • p (Y t)) (Ioc 0 1) := fun t ht => by
    have h1 : ContinuousWithinAt Y (Ioc 0 1) t := (hYc t ⟨ht.1.le, ht.2⟩).mono Ioc_subset_Icc_self
    have h2 : ContinuousAt (fun t : ℝ => ((t ^ (-κ') : ℝ) : ℂ)) t := Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne'))
    exact h2.continuousWithinAt.smul ((hpd t ht).continuousAt.comp_continuousWithinAt h1)
  have hform : ∀ t ∈ Ioc (0 : ℝ) 1, ((t ^ (-κ') : ℝ) : ℂ) • p (Y t) = Complex.exp (φ x) * (((h' : ℂ) / 2 + 1)⁻¹ * θ' (b t) (N (Y t) (em (b t + (t : ℂ) • LF.GG em pr X t x (b t))))) := fun t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have e1 : X (Y t) = (t : ℂ) • (b t + (t : ℂ) • LF.GG em pr X t x (b t)) := by
      show _ = (t : ℂ) • (b t + (t : ℂ) • (((t : ℂ) ^ 2)⁻¹ • (X (Y t) - (t : ℂ) • b t)))
      rw [smul_add, smul_smul, smul_smul]
      have : (t : ℂ) * (t : ℂ) * ((t : ℂ) ^ 2)⁻¹ = 1 := by field_simp
      rw [this, one_smul]; abel
    have e2 := hkey (Y t) (hYin t ht')
    have e3 : θ' (pr (Y t)) = ((t ^ (h' / 2) : ℝ) : ℂ) • θ' (b t) := by rw [hYp]; exact IsFl.hom C.sml (hreg t ht') (fun c hc => hθ t ht' c hc) ht
    have e4 : p (Y t) = ((h' : ℂ) / 2 + 1)⁻¹ * Θ (Y t) (em (X (Y t))) := by rw [e2, hκ']; push_cast; rw [inv_mul_cancel_left₀ hk0']
    rw [e4]
    show ((t ^ (-κ') : ℝ) : ℂ) • (((h' : ℂ) / 2 + 1)⁻¹ * (Complex.exp (φ (Y t)) * θ' (pr (Y t)) (N (Y t) (em (X (Y t)))))) = _
    rw [hφ, e3, e1, map_smul, map_smul, ContinuousLinearMap.smul_apply, map_smul]
    simp only [smul_eq_mul]
    have e5 : ((t ^ (-κ') : ℝ) : ℂ) * (((t ^ (h' / 2) : ℝ) : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : t ^ (h' / 2) * t = t ^ κ' := by rw [hκ', Real.rpow_add_one ht.1.ne']
      rw [this, ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    linear_combination (((h' : ℂ) / 2 + 1)⁻¹ * Complex.exp (φ x) * θ' (b t) (N (Y t) (em (b t + (t : ℂ) • LF.GG em pr X t x (b t))))) * e5
  have hA0 : Tendsto b (𝓝[>] 0) (𝓝 (pr x)) := by
    have h1 : Tendsto b (𝓝[>] 0) (𝓝 (b 0)) := (hbc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT one_pos))
    have h2 : b 0 = pr x := by show pr x + A 0 x = _; rw [H.zero x hx, add_zero]
    rwa [h2] at h1
  have hL : Tendsto (fun t : ℝ => ((t ^ (-κ') : ℝ) : ℂ) • p (Y t)) (𝓝[>] 0) (𝓝 (Complex.exp (φ x) * (((h' : ℂ) / 2 + 1)⁻¹ * θ' (pr x) (pr x)))) := by
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    have h0 : IsFl a' v' θ' (pr x) := by have := hθ 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨one_pos, le_rfl⟩; rwa [H.zero x hx, add_zero, Complex.ofReal_one, one_smul] at this
    have t1 : Tendsto (fun t => θ' (b t)) (𝓝[>] 0) (𝓝 (θ' (pr x))) := h0.1.continuousAt.tendsto.comp hA0
    have y0 : Y 0 ∈ BB em pr z r := hYin 0 ⟨le_rfl, zero_le_one⟩
    have t2 : Tendsto (fun t => N (Y t)) (𝓝[>] 0) (𝓝 pr) := by
      have h1 : Tendsto Y (𝓝[>] 0) (𝓝 (Y 0)) := (hYc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT one_pos))
      have h2 := (G.dif.differentiableAt ((BB_open z r).mem_nhds y0)).continuousAt.tendsto.comp h1
      rwa [G.bas _ y0 (by rw [hYp, Complex.ofReal_zero, zero_smul])] at h2
    have t3 : Tendsto (fun t : ℝ => (t : ℂ) • LF.GG em pr X t x (b t)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => t * (K * (2 * r₂) ^ 2)) ?_ ?_
      · filter_upwards [ev] with t ht
        rw [nsr, abs_of_pos ht.1]
        refine mul_le_mul_of_nonneg_left ((H.gb x hx t ht _ (hbn t ⟨ht.1.le, ht.2⟩)).trans ?_) ht.1.le
        have := hbn t ⟨ht.1.le, ht.2⟩
        have hK := H.K0
        gcongr
      · have : Continuous fun t : ℝ => t * (K * (2 * r₂) ^ 2) := by fun_prop
        have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))); rwa [zero_mul] at h2
    have t4 : Tendsto (fun t : ℝ => em (b t + (t : ℂ) • LF.GG em pr X t x (b t))) (𝓝[>] 0) (𝓝 (em (pr x))) := by
      have := (em.continuous.tendsto _).comp (hA0.add t3); rwa [add_zero] at this
    have happ : ∀ {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] {L : ℝ → F₁ →L[ℂ] F₂} {L₀ : F₁ →L[ℂ] F₂} {y : ℝ → F₁} {y₀ : F₁}, Tendsto L (𝓝[>] 0) (𝓝 L₀) → Tendsto y (𝓝[>] 0) (𝓝 y₀) → Tendsto (fun t => L t (y t)) (𝓝[>] 0) (𝓝 (L₀ y₀)) :=
      fun {F₁ F₂} _ _ _ _ {L L₀ y y₀} hL hy => ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F₁) (F := F₂)).continuous.tendsto (L₀, y₀)).comp (hL.prodMk_nhds hy)
    have t5 := happ t1 (happ t2 t4)
    rw [C.pe] at t5
    refine ((t5.const_mul (((h' : ℂ) / 2 + 1)⁻¹)).const_mul (Complex.exp (φ x))).congr' ?_
    filter_upwards [ev] with t ht using (hform t ht).symm
  have hfin := const_lim hu (fun t ht => rpow_d ht.1 (hpYd t ht)) hL
  rw [Real.one_rpow, Complex.ofReal_one, one_smul, hY1] at hfin
  exact hfin

end LF

end Part_LF8

section Part_LF9

set_option linter.all false

open Topology Filter Set

namespace LF

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ}

/-- a solution near `x` of the flat system: `d_ξ d_η f = (1/2) ∑ (a_i ξ)(a_i η)/(a_i y) df(v_i)`, `df(y) y = (h/2 + 1) f` -/
def IsSl (a : ι → E →L[ℂ] ℂ) (v : ι → E) (h : ℝ) (f : E → ℂ) (x : E) : Prop :=
  AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) y ξ = (1 / 2 : ℂ) * ∑ i, a i ξ * a i η / a i y * fderiv ℂ f y (v i)) ∧ fderiv ℂ f y y = ((h : ℂ) / 2 + 1) * f y

theorem IsSl.congr {f g : E → ℂ} {x : E} (hf : IsSl a v h f x) (hg : g =ᶠ[𝓝 x] f) : IsSl a v h g x := by
  refine ⟨hf.1.congr hg.symm, ?_⟩
  filter_upwards [hf.2, hg.eventuallyEq_nhds] with y hy hgy
  have h1 : fderiv ℂ g y = fderiv ℂ f y := hgy.fderiv_eq
  refine ⟨fun ξ η => ?_, by rw [h1, hy.2, hgy.eq_of_nhds]⟩
  have h2 : (fun w => fderiv ℂ g w η) =ᶠ[𝓝 y] fun w => fderiv ℂ f w η := by
    filter_upwards [hgy.eventuallyEq_nhds] with w hw using by rw [hw.fderiv_eq]
  rw [h2.fderiv_eq, hy.1, h1]

theorem OP_app (θ : E →L[ℂ] ℂ) (x ξ η : E) : θ (OP a v Finset.univ x ξ η) = (1 / 2 : ℂ) * ∑ i, a i ξ * a i η / a i x * θ (v i) := by
  rw [OP_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

theorem IsSl.fl [FiniteDimensional ℂ E] {f : E → ℂ} {x : E} (hf : IsSl a v h f x) : ∀ᶠ y in 𝓝 x, IsFl a v (fderiv ℂ f) y := by
  filter_upwards [hf.2, hf.1.eventually_analyticAt] with y hy hay
  have h1 : DifferentiableAt ℂ (fderiv ℂ f) y := hay.fderiv.differentiableAt
  refine ⟨h1, fun ξ => ?_⟩
  ext η
  have h2 : HasFDerivAt (fun w => fderiv ℂ f w η) ((fderiv ℂ (fderiv ℂ f) y).flip η) y := by
    have := h1.hasFDerivAt.clm_apply (hasFDerivAt_const η y); simpa using this
  have h3 := hy.1 ξ η
  rw [h2.fderiv] at h3
  show fderiv ℂ (fderiv ℂ f) y ξ η = fderiv ℂ f y (OP a v Finset.univ y ξ η)
  rw [OP_app]; exact h3

theorem sl_of_fl [FiniteDimensional ℂ E] (H : RS a v s h) {θ : E → E →L[ℂ] ℂ} {x : E} (hx : ∀ᶠ y in 𝓝 x, y ∈ Rg a ∧ IsFl a v θ y) : IsSl a v h (fun y => ((h : ℂ) / 2 + 1)⁻¹ * θ y y) x := by
  set p : E → ℂ := fun y => ((h : ℂ) / 2 + 1)⁻¹ * θ y y with hp
  have hh : (h : ℂ) / 2 + 1 ≠ 0 := by
    have := H.pos; exact_mod_cast (by positivity : h / 2 + 1 ≠ 0)
  have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt p (θ y) y := by filter_upwards [hx] with y hy using hy.2.prim H hy.1
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h1
    exact CLSOL.AN.analyticOnNhd_fd (fun y hy => (hU y hy).differentiableAt.differentiableWithinAt) hUo x hxU
  · filter_upwards [h1.eventually_nhds, hx] with y hy hxy
    have h2 : fderiv ℂ p y = θ y := hy.self_of_nhds.fderiv
    refine ⟨fun ξ η => ?_, ?_⟩
    · have h3 : (fun w => fderiv ℂ p w η) =ᶠ[𝓝 y] fun w => θ w η := by filter_upwards [hy] with w hw using by rw [hw.fderiv]
      have h4 : HasFDerivAt (fun w => θ w η) ((fderiv ℂ θ y).flip η) y := by
        have := hxy.2.1.hasFDerivAt.clm_apply (hasFDerivAt_const η y); simpa using this
      rw [h3.fderiv_eq, h4.fderiv, h2, ← OP_app]
      show fderiv ℂ θ y ξ η = _
      rw [hxy.2.2]; rfl
    · rw [h2, hp]; show θ y y = _ * (_ * θ y y); rw [mul_inv_cancel_left₀ hh]

/-- **existence** of a flat covector field on a convex open set without mirror points -/
theorem fl_ex [FiniteDimensional ℂ E] (H : RS a v s h) {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) (hz : U ⊆ Rg a) {x : E} (hx : x ∈ U) (θ₀ : E →L[ℂ] ℂ) : ∃ θ : E → E →L[ℂ] ℂ, θ x = θ₀ ∧ ∀ y ∈ U, IsFl a v θ y := by
  obtain ⟨θ, h1, h2⟩ := CLSOL.grad_ex a (CLSOL.Po a v) hU hc (fun y hy => hz hy) (fun y hy => CLSOL.Ac_comm a v s H.one H.sym H.inv H.ref H.rev (hz hy)) hx θ₀
  refine ⟨θ, h1, fun y hy => ⟨(h2 y hy).differentiableAt, fun ξ => ?_⟩⟩
  rw [(h2 y hy).fderiv]
  ext η
  show CLSOL.Ac a (CLSOL.Po a v) y ξ (θ y) η = θ y (OP a v Finset.univ y ξ η)
  rw [CLSOL.Ac_apply, OP_app]

/-- **uniqueness**: two flat covector fields near `x` with one value at `x` agree near `x` -/
theorem fl_uniq [FiniteDimensional ℂ E] {θ₁ θ₂ : E → E →L[ℂ] ℂ} {x : E} (hx : x ∈ Rg a) (h1 : ∀ᶠ y in 𝓝 x, IsFl a v θ₁ y) (h2 : ∀ᶠ y in 𝓝 x, IsFl a v θ₂ y) (h0 : θ₁ x = θ₂ x) : ∀ᶠ y in 𝓝 x, θ₁ y = θ₂ y := by
  have hc : ContinuousAt (OP a v Finset.univ) x := (OP_diff a v (Rg_far hx)).continuousAt
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, ∀ ξ, ‖OP a v Finset.univ y ξ‖ ≤ K * ‖ξ‖ := by
    let g : E → ℝ := fun x => ∑ i, ‖(1 / 2 : ℂ) * (a i x)⁻¹‖ * (‖a i‖ * ‖(a i).smulRight (v i)‖)
    have hgc : ContinuousAt g x := tendsto_finsetSum _ fun i hi => ((continuousAt_const.mul ((a i).continuous.continuousAt.inv₀ (hx i))).norm).mul_const _
    have hg : ∀ x ξ, ‖OP a v Finset.univ x ξ‖ ≤ g x * ‖ξ‖ := fun x ξ => by
      rw [OP_vec, Finset.sum_mul]
      refine (norm_sum_le (E := E →L[ℂ] E) Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, norm_mul]
      have h5 := (a i).le_opNorm ξ
      calc _ ≤ ‖(1 / 2 : ℂ) * (a i x)⁻¹‖ * (‖a i‖ * ‖ξ‖) * ‖(a i).smulRight (v i)‖ := by gcongr
        _ = _ := by ring
    have h3 : ∀ᶠ y in 𝓝 x, g y < g x + 1 := hgc.eventually_lt continuousAt_const (lt_add_one _)
    refine ⟨g x + 1, add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one, ?_⟩
    filter_upwards [h3] with y hy ξ using (hg y ξ).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and hK))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  let Y : ℝ → E := fun t => x + (t : ℂ) • (y - x)
  have hY : ∀ t ∈ Icc (0 : ℝ) 1, Y t ∈ Metric.ball x δ := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    show ‖x + _ - x‖ < δ
    rw [add_sub_cancel_left, nsr, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  let u : ℝ → E →L[ℂ] ℂ := fun t => θ₁ (Y t) - θ₂ (Y t)
  have hYd : ∀ t, HasDerivAt Y (y - x) t := fun t => by
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    exact ((h3.smul_const (y - x)).const_add x).congr_deriv (one_smul _ _)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (u t ∘L OP a v Finset.univ (Y t) (y - x)) t := fun t ht => by
    obtain ⟨e1, e2, _⟩ := hb _ (hY t ht)
    refine (((e1.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hYd t)).sub ((e2.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hYd t))).congr_deriv ?_
    show fderiv ℂ θ₁ (Y t) (y - x) - fderiv ℂ θ₂ (Y t) (y - x) = _
    rw [e1.2, e2.2]; rfl
  have hu0 : u 0 = 0 := by show θ₁ (x + ((0 : ℝ) : ℂ) • (y - x)) - θ₂ (x + ((0 : ℝ) : ℂ) • (y - x)) = 0; rw [Complex.ofReal_zero, zero_smul, add_zero, h0, sub_self]
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (δ := 0) (K := K * ‖y - x‖) (ε := 0) (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by rw [hu0, norm_zero]) (fun t ht => by
      rw [add_zero, mul_comm]
      exact ((u t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((hb _ (hY t (Ico_subset_Icc_self ht))).2.2 _) (norm_nonneg _))) 1 ⟨zero_le_one, le_rfl⟩
  rw [gronwallBound_ε0, zero_mul, norm_le_zero_iff] at key
  have e3 : Y 1 = y := by show x + ((1 : ℝ) : ℂ) • (y - x) = y; rw [Complex.ofReal_one, one_smul, add_sub_cancel]
  have e4 : θ₁ (Y 1) - θ₂ (Y 1) = 0 := key
  rw [e3] at e4; exact sub_eq_zero.1 e4

/-- the cone of a regular vector -/
def Cn (a : ι → E →L[ℂ] ℂ) (x : E) : Set E := {y | ∀ i, 0 < (a i y / a i x).re}

theorem Cn_open (x : E) : IsOpen (Cn a x) := by
  have : Cn a x = ⋂ i, {y : E | 0 < (a i y / a i x).re} := by ext; simp [Cn]
  rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (Complex.continuous_re.comp ((a i).continuous.div_const _))

theorem Cn_convex (x : E) : Convex ℝ (Cn a x) := by
  intro y hy y' hy' b c hb hc hbc i
  have e1 : (a i (b • y + c • y') / a i x).re = b * (a i y / a i x).re + c * (a i y' / a i x).re := by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [e1]
  have h1 := hy i; have h2 := hy' i
  rcases hb.eq_or_lt with h3 | h3
  · have : c = 1 := by linarith
    rw [← h3, this]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos h3 h1) (mul_nonneg hc h2.le)

theorem Cn_reg (x : E) : Cn a x ⊆ Rg a := fun y hy i h => by have := hy i; rw [h, zero_div, Complex.zero_re] at this; exact lt_irrefl _ this

theorem Cn_of {x y : E} (hx : x ∈ Rg a) (hy : ∀ i, ‖a i y - a i x‖ < ‖a i x‖) : y ∈ Cn a x := fun i => by
  have h1 : a i y / a i x = 1 + (a i y - a i x) / a i x := by rw [sub_div, div_self (hx i)]; ring
  have h2 : ‖(a i y - a i x) / a i x‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 (hx i))]; exact hy i
  rw [h1, Complex.add_re, Complex.one_re]
  have := neg_abs_le ((a i y - a i x) / a i x).re
  linarith [Complex.abs_re_le_norm ((a i y - a i x) / a i x)]

theorem Cn_smul {x y : E} (hy : y ∈ Cn a x) {c : ℝ} (hc : 0 < c) : (c : ℂ) • y ∈ Cn a x := fun i => by
  rw [map_smul, smul_eq_mul, mul_div_assoc, Complex.re_ofReal_mul]; exact mul_pos hc (hy i)

/-- **complex homogeneity** of the function of a flat covector field -/
theorem hom_exp (H : RS a v s h) {θ : E → E →L[ℂ] ℂ} {x : E} (w : ℂ) (hθ : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp ((t : ℂ) * w) • x ∈ Rg a ∧ IsFl a v θ (Complex.exp ((t : ℂ) * w) • x)) :
    ((h : ℂ) / 2 + 1)⁻¹ * θ (Complex.exp w • x) (Complex.exp w • x) = Complex.exp (((h : ℂ) / 2 + 1) * w) * (((h : ℂ) / 2 + 1)⁻¹ * θ x x) := by
  have hh : (h : ℂ) / 2 + 1 ≠ 0 := by
    have := H.pos; exact_mod_cast (by positivity : h / 2 + 1 ≠ 0)
  let p : E → ℂ := fun y => ((h : ℂ) / 2 + 1)⁻¹ * θ y y
  let u : ℝ → ℂ := fun t => Complex.exp (-(((h : ℂ) / 2 + 1) * w) * (t : ℂ)) * p (Complex.exp ((t : ℂ) * w) • x)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u 0 t := fun t ht => by
    obtain ⟨h1, h2⟩ := hθ t ht
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h4 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w) • x) ((Complex.exp ((t : ℂ) * w) * (1 * w)) • x) t := (h3.mul_const w).cexp.smul_const x
    have h5 := ((h2.prim H h1).restrictScalars ℝ).comp_hasDerivAt t h4
    have h6 : HasDerivAt (fun t : ℝ => Complex.exp (-(((h : ℂ) / 2 + 1) * w) * (t : ℂ))) (Complex.exp (-(((h : ℂ) / 2 + 1) * w) * (t : ℂ)) * (-(((h : ℂ) / 2 + 1) * w) * 1)) t := (h3.const_mul _).cexp
    refine (h6.mul h5).congr_deriv ?_
    show _ * p (Complex.exp ((t : ℂ) * w) • x) + _ * θ (Complex.exp ((t : ℂ) * w) • x) ((Complex.exp ((t : ℂ) * w) * (1 * w)) • x) = 0
    have h7 : θ (Complex.exp ((t : ℂ) * w) • x) ((Complex.exp ((t : ℂ) * w) * (1 * w)) • x) = w * (((h : ℂ) / 2 + 1) * p (Complex.exp ((t : ℂ) * w) • x)) := by
      show _ = w * (((h : ℂ) / 2 + 1) * (((h : ℂ) / 2 + 1)⁻¹ * θ (Complex.exp ((t : ℂ) * w) • x) (Complex.exp ((t : ℂ) * w) • x)))
      rw [mul_inv_cancel_left₀ hh, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [h7]; ring
  have h8 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := u) (f' := fun _ => 0) (a := 0) (b := 1) (C := 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun x hx => by rw [norm_zero]) 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h8
  simp only [u, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, one_mul, zero_mul, Complex.exp_zero, one_smul] at h8
  rw [Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at h8
  exact h8

end LF

end Part_LF9

section Part_LF10

set_option linter.all false

open Topology Filter Set

namespace LF

variable {ι E ι' E' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E']

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {a' : ι' → E' →L[ℂ] ℂ} {v' : ι' → E'} {s' : ι' → ι' → ι'} {h' : ℝ} {j : ι' → ι} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {r : ℝ} {N : E → E →L[ℂ] E'} {X : E → E'}

/-- **the local form at `z` for one component**: `P` is holomorphic near `z`, `P(z) = 0`, `dP(z)` is the projection; mirrors go to mirrors and only they; `f ∘ P` is a solution of the whole system for each solution `f` of the component; `P` commutes with the symmetries that fix `z` -/
structure LForm (a : ι → E →L[ℂ] ℂ) (v : ι → E) (h : ℝ) (a' : ι' → E' →L[ℂ] ℂ) (v' : ι' → E') (h' : ℝ) (j : ι' → ι) (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) (P : E → E') : Prop where
  an : AnalyticAt ℂ P z
  zero : P z = 0
  der : HasFDerivAt P pr z
  mir : ∀ᶠ x in 𝓝 z, ∀ k, a' k (P x) = 0 ↔ a (j k) x = 0
  sol : ∀ᶠ x in 𝓝 z, x ∈ Rg a → ∀ f, IsSl a' v' h' f (P x) → IsSl a v h (fun y => f (P y)) x
  eqv : ∀ g g' σ, Eqv a v em pr z g g' σ → ∀ᶠ x in 𝓝 z, P (g x) = g' (P x)

variable (C : Cmp a v s h a' v' s' h' j em pr z)

include C

/-- the number of the far forms is invariant -/
theorem cc_eqv {g : E →L[ℂ] E} {g' : E' →L[ℂ] E'} {σ : ι → ι} (Q : Eqv a v em pr z g g' σ) (i₀ : ι') {y η : E} (hy : pr y = 0) (hη : pr η = 0) : cc a v z (j i₀) (g y) (g η) = cc a v z (j i₀) y η := by
  obtain ⟨i, hi⟩ := Q.bij.2 (j i₀)
  have h1 : g (v i) = v (j i₀) := by rw [← hi, Q.gv]
  have h2 := C.scal i₀ (y := g y) (ξ := g η) (by rw [Q.gp, hy, map_zero]) (by rw [Q.gp, hη, map_zero]) (g (v i))
  have h3 := C.scal i₀ hy hη (v i)
  rw [Q.OP_K, Q.gp, h3, map_smul, ← Q.gp, h1, C.ve, C.pe] at h2
  have h4 : v' i₀ ≠ 0 := fun h => by have := C.sml.one i₀; rw [h, map_zero] at this; exact zero_ne_one this
  have h5 := smul_left_injective ℂ h4 h2
  unfold cc; rw [C.ve]; exact h5.symm

theorem sca_eqv {i₀ : ι'} {φ : E → ℂ} (hr : 0 < r) (S : Sca a v em pr z (j i₀) r φ) {g : E →L[ℂ] E} {g' : E' →L[ℂ] E'} {σ : ι → ι} (Q : Eqv a v em pr z g g' σ) : ∀ᶠ x in 𝓝 z, φ (g x) = φ x := by
  have hz : BB em pr z r ∈ 𝓝 z := (BB_open z r).mem_nhds (BB_self C.pe C.prz hr)
  have hg : ∀ᶠ x in 𝓝 z, g x ∈ BB em pr z r := g.continuous.continuousAt.eventually (by rw [Q.gz]; exact hz)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and hz)
  have hd : ∀ x ∈ Metric.ball z δ, HasFDerivAt (fun x => φ (g x) - φ x) (fderiv ℂ φ (g x) ∘L g - fderiv ℂ φ x) x := fun x hx =>
    ((S.der _ (hb x hx).1).1.comp x g.hasFDerivAt).sub (S.der _ (hb x hx).2).1
  have h0 : ∀ x ∈ Metric.ball z δ, fderiv ℂ φ (g x) ∘L g - fderiv ℂ φ x = 0 := fun x hx => by
    ext ξ
    show fderiv ℂ φ (g x) (g ξ) - fderiv ℂ φ x ξ = 0
    rw [(S.der _ (hb x hx).1).2, (S.der _ (hb x hx).2).2]
    have e1 : ∀ y : E, g y - em (pr (g y)) = g (y - em (pr y)) := fun y => by rw [map_sub, Q.gp, Q.ge]
    rw [e1, e1, cc_eqv C Q i₀ (by rw [map_sub, C.pe, sub_self]) (by rw [map_sub, C.pe, sub_self]), sub_self]
  filter_upwards [Metric.ball_mem_nhds z hδ] with x hx
  have h1 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball z δ).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => by rw [(hd x hx).fderiv, h0 x hx]; rfl) hx (Metric.mem_ball_self hδ)
  simp only [Q.gz, sub_self] at h1
  exact sub_eq_zero.1 h1

variable [FiniteDimensional ℂ E] [CompleteSpace E']

/-- the path `a(t)` stays near `a(0)`, relative to each mirror -/
theorem mir2 (G : Gau a v h' em pr z r N) (F : Fld h h' em pr z r N X) {K r₂ : ℝ} {A : ℝ → E → E'} (H : Cht em pr z r X K r₂ A) :
    ∃ r₄, 0 < r₄ ∧ r₄ ≤ r₂ ∧ ∀ x ∈ BB em pr z r₄, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ‖a' k (pr x + A t x) - a' k (pr x)‖ ≤ 1 / 4 * ‖a' k (pr x)‖ := by
  obtain ⟨r₃, C₁, hr₃, -, hC₁, hm⟩ := mir C G F
  obtain ⟨r₄, h0, h1, h2, h3⟩ : ∃ r₄ : ℝ, 0 < r₄ ∧ r₄ ≤ r₂ ∧ 2 * r₄ ≤ r₃ ∧ C₁ * (2 * r₄) ≤ 1 / 10 := by
    refine ⟨min r₂ (min (r₃ / 2) (1 / (20 * (C₁ + 1)))), lt_min H.pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right r₂ _).trans (min_le_left (r₃ / 2) (1 / (20 * (C₁ + 1)))); linarith
    · have := (min_le_right r₂ _).trans (min_le_right (r₃ / 2) (1 / (20 * (C₁ + 1))))
      calc C₁ * (2 * _) ≤ C₁ * (2 * (1 / (20 * (C₁ + 1)))) := by gcongr
        _ = C₁ / (10 * (C₁ + 1)) := by field_simp; ring
        _ ≤ 1 / 10 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine ⟨r₄, h0, h1, fun x hx t ht k => ?_⟩
  have hx2 := BB_mono h1 hx
  let y : ℝ → ℂ := fun t => a' k (pr x + A t x)
  have hyc : ContinuousOn y (Icc 0 1) := (a' k).continuous.comp_continuousOn (continuousOn_const.add (H.cont x hx2))
  have hbn : ∀ t ∈ Icc (0 : ℝ) 1, ‖pr x + A t x‖ < 2 * r₄ := fun t ht => by
    have h4 := H.small x hx2 t ht
    have h5 : 4 * K * ‖pr x‖ ^ 2 ≤ ‖pr x‖ := by
      have : 4 * K * ‖pr x‖ ≤ 1 := (mul_le_mul_of_nonneg_left hx2.1.le (by linarith [H.K0])).trans H.Kr
      calc _ = 4 * K * ‖pr x‖ * ‖pr x‖ := by ring
        _ ≤ 1 * ‖pr x‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := one_mul _
    exact (norm_add_le _ _).trans_lt (by linarith [hx.1])
  have hyd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (a' k (LF.GG em pr X t x (pr x + A t x))) t := fun t ht =>
    ((a' k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((H.ode x hx2 t ht).const_add (pr x))
  have hyb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖a' k (LF.GG em pr X t x (pr x + A t x))‖ ≤ 1 / 10 * ‖y t‖ := fun t ht => by
    set b := pr x + A t x with hb
    have hbt := hbn t ⟨ht.1.le, ht.2.le⟩
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have hpY : pr (x - em (pr x) + em ((t : ℂ) • b)) = (t : ℂ) • b := by rw [map_add, map_sub, C.pe, C.pe, sub_self, zero_add]
    have hn : ‖(t : ℂ) • b‖ = t * ‖b‖ := by rw [nsr, abs_of_pos ht.1]
    have hY : x - em (pr x) + em ((t : ℂ) • b) ∈ BB em pr z r₃ := by
      refine ⟨?_, ?_⟩
      · rw [hpY, hn]; exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt (hbt.trans_le h2)
      · rw [hpY, add_sub_cancel_right]; exact hx.2.trans_le (by linarith)
    have h6 := hm _ hY k
    rw [hpY, hn, map_smul (a' k), smul_eq_mul, norm_mul (t : ℂ), Complex.norm_real, Real.norm_of_nonneg ht.1.le] at h6
    rw [LF.GG, map_smul (a' k), map_sub (a' k), map_smul (a' k), smul_eq_mul, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    calc (t ^ 2)⁻¹ * _ ≤ (t ^ 2)⁻¹ * (C₁ * (t * ‖b‖) * (t * ‖a' k b‖)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = C₁ * ‖b‖ * ‖a' k b‖ := by have := ht.1.ne'; field_simp
      _ ≤ C₁ * (2 * r₄) * ‖a' k b‖ := by gcongr
      _ ≤ 1 / 10 * ‖a' k b‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hyc.norm
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t‖ ≤ ‖y t₁‖ := fun t ht => hmax ht
  have h7 := mv0 hyc hyd (K := 1 / 10 * ‖y t₁‖) (fun t ht => (hyb t ht).trans (mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2.le⟩) (by norm_num))) (by positivity)
  have hy0 : y 0 = a' k (pr x) := by show a' k (pr x + A 0 x) = _; rw [H.zero x hx2, add_zero]
  have h8 := h7 t₁ ht₁
  have h9 : ‖y t₁‖ ≤ ‖y 0‖ + ‖y t₁ - y 0‖ := by have := norm_add_le (y 0) (y t₁ - y 0); rwa [add_sub_cancel] at this
  have h10 := h7 t ht
  rw [hy0] at h8 h9 h10
  have h11 := norm_nonneg (a' k (pr x))
  show ‖y t - a' k (pr x)‖ ≤ _
  linarith

set_option maxHeartbeats 3000000 in
theorem local_form : ∃ P : E → E', LForm a v h a' v' h' j em pr z P := by
  haveI : FiniteDimensional ℂ E' := FiniteDimensional.of_injective (em : E' →ₗ[ℂ] E) fun x y h => by have := congrArg pr h; rwa [show pr ((em : E' →ₗ[ℂ] E) x) = x from C.pe x, show pr ((em : E' →ₗ[ℂ] E) y) = y from C.pe y] at this
  obtain ⟨i₀⟩ := C.ne
  obtain ⟨r₀, N, G₀⟩ := gauge_ex C
  obtain ⟨rs, hrs, φ, S₀⟩ := sca_ex (a := a) (v := v) (em := em) C.pe C.prz (j i₀)
  have G₁ := G₀.mono (lt_min G₀.pos hrs) (min_le_left r₀ rs)
  obtain ⟨r, hr, hrr, F⟩ := fld_ex C G₁
  have G := G₁.mono hr hrr
  have S : Sca a v em pr z (j i₀) r φ := S₀.mono (hrr.trans (min_le_right _ _))
  set X : E → E' := fun x => (((h' / 2 + 1) / (h / 2 + 1) : ℝ) : ℂ) • Ring.inverse (N x ∘L em) (N x x) with hXdef
  obtain ⟨K, r₂, A, H⟩ := cht_ex C.pe C.prz hr F
  obtain ⟨r₄, hr₄, hr₄₂, hmr⟩ := mir2 C G F H
  clear_value X
  have hp' := C.sml.pos
  have hk0' : ((h' : ℂ) / 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : h' / 2 + 1 ≠ 0)
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hB : ∀ {ρ : ℝ}, 0 < ρ → BB em pr z ρ ∈ 𝓝 z := fun {ρ} hρ => (BB_open z ρ).mem_nhds (BB_self C.pe C.prz hρ)
  have hr₂r : r₂ ≤ r := by linarith [H.le, H.pos]
  let ψ : E → E := fun x => x + em (A 1 x)
  have hA0 : HasFDerivAt (A 1) (0 : E →L[ℂ] E') z := by
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
    refine Asymptotics.IsBigO.of_bound (4 * K * ‖pr‖ ^ 2) ?_
    filter_upwards [hB H.pos] with x hx
    refine (H.small x hx 1 h1I).trans ?_
    have e1 : pr x = pr (x - z) := by rw [map_sub, C.prz, sub_zero]
    have e2 : ‖pr x‖ ≤ ‖pr‖ * ‖x - z‖ := by rw [e1]; exact pr.le_opNorm _
    have hK := H.K0
    rw [norm_pow, norm_norm]
    calc 4 * K * ‖pr x‖ ^ 2 ≤ 4 * K * (‖pr‖ * ‖x - z‖) ^ 2 := by gcongr
      _ = _ := by ring
  have hAz : A 1 z = 0 := by
    have := H.small z (BB_self C.pe C.prz H.pos) 1 h1I
    rw [C.prz, norm_zero] at this; simpa using this
  have hψz : ψ z = z := by show z + em (A 1 z) = z; rw [hAz, map_zero, add_zero]
  have hψa : AnalyticAt ℂ ψ z := by
    refine CLSOL.AN.analyticAt_fd (s := BB em pr z r₂) (fun x hx => ?_) (hB H.pos)
    exact (differentiableAt_id.add (em.differentiableAt.comp x (H.dif.differentiableAt ((BB_open z r₂).mem_nhds hx)))).differentiableWithinAt
  have hψd : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) z := by
    refine ((hasFDerivAt_id z).add (em.hasFDerivAt.comp z hA0)).congr_fderiv ?_
    ext w; simp
  have hψs : HasStrictFDerivAt ψ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) z := by
    have := hψa.hasStrictFDerivAt; rwa [hψd.fderiv] at this
  obtain ⟨L, hLl, hLr, hLz, hLs⟩ : ∃ L : E → E, (∀ᶠ x in 𝓝 z, L (ψ x) = x) ∧ (∀ᶠ x in 𝓝 z, ψ (L x) = x) ∧ L z = z ∧ HasStrictFDerivAt L ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) z := by
    refine ⟨hψs.localInverse ψ _ z, hψs.eventually_left_inverse, ?_, ?_, ?_⟩
    · have := hψs.eventually_right_inverse; rwa [hψz] at this
    · have := hψs.localInverse_apply_image; rwa [hψz] at this
    · have := hψs.to_localInverse; rwa [hψz] at this
  have hLc : Tendsto L (𝓝 z) (𝓝 z) := by have := hLs.continuousAt.tendsto; rwa [hLz] at this
  have hLd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ L x := by
    have h1 : ∀ᶠ x in 𝓝 z, ∃ e : E ≃L[ℂ] E, HasFDerivAt ψ (e : E →L[ℂ] E) x := by
      have h2 : ContinuousAt (fderiv ℂ ψ) z := hψa.fderiv.continuousAt
      have h3 : fderiv ℂ ψ z ∈ range ((↑) : (E ≃L[ℂ] E) → E →L[ℂ] E) := ⟨_, hψd.fderiv.symm⟩
      haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
      have h4 := h2.eventually ((ContinuousLinearEquiv.isOpen (𝕜 := ℂ) (E := E) (F := E)).mem_nhds h3)
      filter_upwards [h4, hψa.eventually_analyticAt] with x hx hx2
      obtain ⟨e, he⟩ := hx
      exact ⟨e, by rw [he]; exact hx2.differentiableAt.hasFDerivAt⟩
    have h5 : ∀ᶠ x in 𝓝 z, ∀ᶠ y in 𝓝 x, L (ψ y) = y := hLl.eventually_nhds
    have h6 : ∀ᶠ x in 𝓝 z, ∀ᶠ y in 𝓝 x, ψ (L y) = y := hLr.eventually_nhds
    have h7 : ∀ᶠ x in 𝓝 z, ContinuousAt L x := by
      let e := hψs.toOpenPartialHomeomorph ψ
      have e1 : z ∈ e.target := by have := hψs.image_mem_toOpenPartialHomeomorph_target; rwa [hψz] at this
      have e2 : ∀ᶠ x in 𝓝 z, L x = e.symm x := by
        have e3 : ∀ᶠ x in 𝓝 z, e.symm x ∈ {y | L (ψ y) = y} := by
          have e4 : ContinuousAt e.symm z := e.continuousAt_symm e1
          refine e4.eventually ?_
          have e5 : e.symm z = z := by have := e.left_inv hψs.mem_toOpenPartialHomeomorph_source; change e.symm (ψ z) = z at this; rwa [hψz] at this
          rw [e5]; exact hLl
        filter_upwards [e3, e.open_target.mem_nhds e1] with x hx hx2
        have e6 : ψ (e.symm x) = x := e.right_inv hx2
        have e7 : L (ψ (e.symm x)) = e.symm x := hx
        rwa [e6] at e7
      filter_upwards [e2.eventually_nhds, e.open_target.mem_nhds e1] with x hx hx2
      exact (e.continuousAt_symm hx2).congr (hx.mono fun y hy => hy.symm)
    filter_upwards [h6, h7, hLc.eventually h1] with x hx hx2 hx3
    obtain ⟨e, he⟩ := hx3
    exact (HasFDerivAt.of_local_left_inverse hx2 he hx).differentiableAt
  let P : E → E' := fun x => Complex.exp (((h' : ℂ) / 2 + 1)⁻¹ * φ (L x)) • pr (L x)
  have hφd : ∀ x ∈ BB em pr z r, DifferentiableAt ℂ φ x := fun x hx => (S.der x hx).1.differentiableAt
  have hPd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ P x := by
    filter_upwards [hLd, hLc.eventually (hB hr)] with x hx hx2
    exact ((((hφd _ hx2).comp x hx).const_mul _).cexp).smul (pr.differentiableAt.comp x hx)
  have hφc : ContinuousAt φ z := (hφd z (BB_self C.pe C.prz hr)).continuousAt
  have hsm : ∀ᶠ y in 𝓝 z, ‖((h' : ℂ) / 2 + 1)⁻¹ * φ y‖ < 1 / 8 := by
    have h1 : ContinuousAt (fun y => ‖((h' : ℂ) / 2 + 1)⁻¹ * φ y‖) z := (continuousAt_const.mul hφc).norm
    refine h1.eventually_lt continuousAt_const ?_
    rw [S.base, mul_zero, norm_zero]; norm_num
  have hgood : ∀ᶠ x in 𝓝 z, (ψ (L x) = x ∧ L x ∈ BB em pr z r₄ ∧ ‖((h' : ℂ) / 2 + 1)⁻¹ * φ (L x)‖ < 1 / 8 ∧ DifferentiableAt ℂ L x ∧ x ∈ BB em pr z r) := by
    filter_upwards [hLr, hLc.eventually (hB hr₄), hLc.eventually hsm, hLd, hB hr] with x h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  have hprψ : ∀ x, pr (ψ x) = pr x + A 1 x := fun x => by show pr (x + em (A 1 x)) = _; rw [map_add, C.pe]
  have hnum : ∀ w₀ w₁ w₂ : ℂ, w₀ ≠ 0 → ‖w₁ - w₀‖ < 1 / 4 * ‖w₀‖ → ‖w₂ - w₁‖ ≤ 1 / 4 * ‖w₁‖ → ‖w₂ - w₀‖ < ‖w₀‖ := fun w₀ w₁ w₂ h0 h1 h2 => by
    have h3 : ‖w₁‖ ≤ ‖w₀‖ + ‖w₁ - w₀‖ := by have := norm_add_le w₀ (w₁ - w₀); rwa [add_sub_cancel] at this
    have h4 : ‖w₂ - w₀‖ ≤ ‖w₂ - w₁‖ + ‖w₁ - w₀‖ := by have := norm_add_le (w₂ - w₁) (w₁ - w₀); rwa [sub_add_sub_cancel] at this
    have h5 := norm_pos_iff.2 h0
    linarith
  have hexp : ∀ w : ℂ, ‖w‖ ≤ 1 / 8 → ∀ c : ℂ, ‖Complex.exp w * c - c‖ ≤ 1 / 4 * ‖c‖ := fun w hw c => by
    have h1 := Complex.norm_exp_sub_one_le (x := w) (by linarith)
    have : Complex.exp w * c - c = (Complex.exp w - 1) * c := by ring
    rw [this, norm_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨P, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 hPd
    exact CLSOL.AN.analyticOnNhd_fd (fun x hx => (hU x hx).differentiableWithinAt) hUo z hzU
  · show Complex.exp _ • pr (L z) = 0
    rw [hLz, C.prz, smul_zero]
  · have h1 : HasFDerivAt (fun x => pr (L x)) (pr ∘L ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E)) z := pr.hasFDerivAt.comp z hLs.hasFDerivAt
    have h2 : DifferentiableAt ℂ (fun x => Complex.exp (((h' : ℂ) / 2 + 1)⁻¹ * φ (L x))) z := by
      have h3 : DifferentiableAt ℂ φ (L z) := by rw [hLz]; exact hφd z (BB_self C.pe C.prz hr)
      exact ((h3.comp z hLs.hasFDerivAt.differentiableAt).const_mul _).cexp
    refine (h2.hasFDerivAt.smul h1).congr_fderiv ?_
    ext w
    simp [hLz, C.prz, S.base]
  ·
    filter_upwards [hgood] with x hx k
    obtain ⟨g1, g2, g3, -, -⟩ := hx
    have h1 : a (j k) x = a' k (pr (L x) + A 1 (L x)) := by
      conv_lhs => rw [← g1]
      rw [C.av, hprψ]
    have h2 := hmr _ g2 1 h1I k
    have h3 : a' k (P x) = Complex.exp (((h' : ℂ) / 2 + 1)⁻¹ * φ (L x)) * a' k (pr (L x)) := by show a' k (_ • _) = _; rw [map_smul, smul_eq_mul]
    rw [h1, h3, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, norm_zero, mul_zero, sub_zero] at h2; exact norm_le_zero_iff.1 h2
    · rw [h, zero_sub, norm_neg] at h2; exact norm_le_zero_iff.1 (by linarith [norm_nonneg (a' k (pr (L x)))])
  ·
    filter_upwards [hgood.eventually_nhds] with x hx hr f hf
    obtain ⟨g1, g2, g3, g4, g5⟩ := hx.self_of_nhds
    have hav : ∀ y, ψ (L y) = y → ∀ k, a (j k) y = a' k (pr (L y) + A 1 (L y)) := fun y h1 k => by
      conv_lhs => rw [← h1]
      rw [C.av, hprψ]
    have hL0 : ∀ k, a' k (pr (L x)) ≠ 0 := fun k h0 => by
      have h2 := hmr _ g2 1 h1I k
      rw [h0, sub_zero, norm_zero, mul_zero] at h2
      exact hr (j k) (by rw [hav x g1]; exact norm_le_zero_iff.1 h2)
    have hL0' : pr (L x) ∈ Rg a' := hL0
    have hU := Cn_open (a := a') (pr (L x))
    have hUc := Cn_convex (a := a') (pr (L x))
    have hUr := Cn_reg (a := a') (pr (L x))
    have hin : ∀ q q' : E', (∀ k, ‖a' k q - a' k (pr (L x))‖ < 1 / 4 * ‖a' k (pr (L x))‖) → (∀ k, ‖a' k q' - a' k q‖ ≤ 1 / 4 * ‖a' k q‖) → q' ∈ Cn a' (pr (L x)) := fun q q' h1 h2 =>
      Cn_of hL0' fun k => hnum _ _ _ (hL0 k) (h1 k) (h2 k)
    have hq0 : ∀ k, ‖a' k (pr (L x)) - a' k (pr (L x))‖ < 1 / 4 * ‖a' k (pr (L x))‖ := fun k => by
      rw [sub_self, norm_zero]; have := norm_pos_iff.2 (hL0 k); positivity
    have hexq : ∀ w : ℂ, ‖w‖ ≤ 1 / 8 → ∀ q k, ‖a' k (Complex.exp w • q) - a' k q‖ ≤ 1 / 4 * ‖a' k q‖ := fun w hw q k => by
      rw [map_smul, smul_eq_mul]; exact hexp w hw _
    have hPU : P x ∈ Cn a' (pr (L x)) := hin _ _ hq0 (hexq _ g3.le _)
    obtain ⟨θ, hθ0, hθ⟩ := fl_ex C.sml hU hUc hUr hPU (fderiv ℂ f (P x))
    have hfθ : ∀ᶠ q in 𝓝 (P x), f q = ((h' : ℂ) / 2 + 1)⁻¹ * θ q q := by
      have h1 := fl_uniq (hUr hPU) hf.fl (Filter.mem_of_superset (hU.mem_nhds hPU) hθ) hθ0.symm
      filter_upwards [h1, hf.2] with q h2 h3
      rw [← h2, h3.2, inv_mul_cancel_left₀ hk0']
    have hLcx : ContinuousAt L x := g4.continuousAt
    have hnear : ∀ᶠ y in 𝓝 x, ∀ k, ‖a' k (pr (L y)) - a' k (pr (L x))‖ < 1 / 4 * ‖a' k (pr (L x))‖ := by
      refine Filter.eventually_all.2 fun k => ?_
      have h1 : ContinuousAt (fun y => ‖a' k (pr (L y)) - a' k (pr (L x))‖) x := (((a' k).continuous.continuousAt.comp (pr.continuous.continuousAt.comp hLcx)).sub continuousAt_const).norm
      exact h1.eventually_lt continuousAt_const (hq0 k)
    have hreg : ∀ᶠ y in 𝓝 x, y ∈ Rg a := Rg_open.mem_nhds hr
    let Θ : E → E →L[ℂ] ℂ := fun x => Complex.exp (φ x) • (θ (pr x) ∘L N x)
    have hΘ : ∀ᶠ y in 𝓝 x, y ∈ Rg a ∧ IsFl a v Θ y := by
      filter_upwards [hx, hnear, hreg] with y hy hy2 hy3
      obtain ⟨q1, q2, q3, -, q5⟩ := hy
      refine ⟨hy3, fl_pull C G S q5 hy3 (hθ _ (hin _ _ hy2 fun k => ?_))⟩
      have h1 : pr y = pr (L y) + A 1 (L y) := by rw [← hprψ, q1]
      rw [h1]; exact hmr _ q2 1 h1I k
    refine (sl_of_fl C.big hΘ).congr ?_
    have hPc : ContinuousAt P x := by
      refine ContinuousAt.smul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul ?_)) (pr.continuous.continuousAt.comp hLcx)
      exact ContinuousAt.comp (g := φ) (f := L) (hφd _ (BB_mono (hr₄₂.trans hr₂r) g2)).continuousAt hLcx
    filter_upwards [hx, hnear, hreg, hPc.eventually hfθ] with y hy hy2 hy3 hy4
    obtain ⟨q1, q2, q3, -, q5⟩ := hy
    have hq2 := BB_mono hr₄₂ q2
    have hLy : L y ∈ Rg a := fun i h0 => by
      by_cases hi : a i z = 0
      · by_cases hj : i ∈ Set.range j
        · obtain ⟨k, rfl⟩ := hj
          rw [C.av] at h0
          have h1 := hy2 k
          rw [h0, zero_sub, norm_neg] at h1
          linarith [norm_nonneg (a' k (pr (L x)))]
        · refine hy3 i ?_
          rw [← q1]
          show a i (L y + em (A 1 (L y))) = 0
          rw [map_add, h0, C.oth i hi hj, add_zero]
      · exact G.dom _ (BB_mono hr₂r hq2) i (mem_Kf.2 hi) h0
    have hpath : ∀ t ∈ Icc (0 : ℝ) 1, pr (L y) + A t (L y) ∈ Cn a' (pr (L x)) := fun t ht => hin _ _ hy2 fun k => hmr _ q2 t ht k
    have h1 := val C G F S H hq2 hLy (fun t ht => hUr (hpath t ht)) (θ' := θ) (fun t ht c hc => hθ _ (Cn_smul (hpath t ht) hc.1))
    have h2 := hom_exp C.sml (θ := θ) (x := pr (L y)) (((h' : ℂ) / 2 + 1)⁻¹ * φ (L y)) (fun t ht => by
      have h3 : Complex.exp ((t : ℂ) * (((h' : ℂ) / 2 + 1)⁻¹ * φ (L y))) • pr (L y) ∈ Cn a' (pr (L x)) := hin _ _ hy2 (hexq _ (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans q3.le) _)
      exact ⟨hUr h3, hθ _ h3⟩)
    rw [mul_inv_cancel_left₀ hk0', ← h1] at h2
    show f (P y) = ((h : ℂ) / 2 + 1)⁻¹ * Θ y y
    rw [hy4]
    refine h2.trans ?_
    have h5 : L y + em (A 1 (L y)) = y := q1
    rw [h5]
  ·
    intro g g' σ Q
    have hgc : Tendsto g (𝓝 z) (𝓝 z) := by have := g.continuous.tendsto z; rwa [Q.gz] at this
    have h1 : ∀ᶠ y in 𝓝 z, ψ (g y) = g (ψ y) := by
      filter_upwards [Q.sol C G F H] with y hy
      show g y + em (A 1 (g y)) = g (y + em (A 1 y))
      rw [hy 1 h1I, map_add, Q.ge]
    have h2 : ∀ᶠ y in 𝓝 z, L (ψ (g y)) = g y := hgc.eventually hLl
    filter_upwards [hLr, hLc.eventually h1, hLc.eventually h2, hLc.eventually (sca_eqv C hr S Q)] with x e1 e2 e3 e4
    have e5 : L (g x) = g (L x) := by rw [e2, e1] at e3; exact e3
    show Complex.exp (((h' : ℂ) / 2 + 1)⁻¹ * φ (L (g x))) • pr (L (g x)) = g' (Complex.exp (((h' : ℂ) / 2 + 1)⁻¹ * φ (L x)) • pr (L x))
    rw [e5, e4, Q.gp, map_smul]

end LF

end Part_LF10

section Part_CX

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace CXV

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR refl_RR casimirC pr_sub cv_sub simple_RR pos_sum)

open CLHREAL (ptt ptt_surj pr_ptt ptt_re ptt_im gf_sum pr_cv pr_neg cv_neg pr_sum cv_simple)

open FUSSLINK (pcs pchi Comps em)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {K : Set B}

local notation "gf" => F16.CoxeterMatrix.geometricForm

include cs in
theorem nondeg {z : B → ℂ} (h : ∀ i, pr M (simpleRoot i) z = 0) : z = 0 := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have h1 : ∀ x : B →₀ ℝ, (∀ i, gf M (simpleRoot i) x = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have h2 := F16.Glue.geometricForm_pos cs x hne
    rw [gf_sum] at h2
    simp [hx] at h2
  have hx := h1 x fun i => by have := congrArg Complex.re (h i); rwa [ptt_re] at this
  have hy := h1 y fun i => by have := congrArg Complex.im (h i); rwa [ptt_im] at this
  rw [hx, hy]; funext k; simp [ptt, cv]

include cs in
theorem nondegR {x : B →₀ ℝ} (h : ∀ i, gf M (simpleRoot i) x = 0) : x = 0 := by
  by_contra hne
  have h2 := F16.Glue.geometricForm_pos cs x hne
  rw [gf_sum] at h2
  simp [h] at h2

variable {cs}

export NFORM (inc inc_at inc_off inc_add inc_smul incL incL_apply inc_cv inc_ptt pr_inc prU_add prU_smul IsProj)

theorem pr_inc_off {u : B →₀ ℝ} (h : ∀ x : K →₀ ℝ, gf M u (em K x) = 0) (v : K → ℂ) : pr M u (inc K v) = 0 := by
  obtain ⟨x, y, rfl⟩ := ptt_surj v
  rw [inc_ptt, pr_ptt, h, h]; simp

theorem proj_pr {π : (B → ℂ) →L[ℂ] (K → ℂ)} (hπ : IsProj M K π) (x : K →₀ ℝ) (z : B → ℂ) : pr (F13.restrictMatrix M K) x (π z) = pr M (em K x) z := by
  induction x using Finsupp.induction_linear with
  | zero => rw [show em K (0 : K →₀ ℝ) = 0 from Finsupp.mapDomain_zero, pr_sum]; rw [pr_sum]; simp
  | add x y hx hy => rw [FUSSLINK.em_add, prU_add, prU_add, hx, hy]
  | single i c =>
    have h : (Finsupp.single i c : K →₀ ℝ) = c • simpleRoot i := by simp [simpleRoot]
    rw [h, FUSSLINK.em_smul, prU_smul, prU_smul, hπ, FUSSLINK.em_simple]

variable (cs) in
include cs in
theorem proj_inc {π : (B → ℂ) →L[ℂ] (K → ℂ)} (hπ : IsProj M K π) (v : K → ℂ) : π (inc K v) = v := by
  refine sub_eq_zero.1 (nondeg (pcs cs K) fun i => ?_)
  rw [map_sub, hπ, ← pr_inc, FUSSLINK.em_simple, sub_self]

variable (cs) in
include cs in
theorem proj_ex (K : Set B) : ∃ π : (B → ℂ) →L[ℂ] (K → ℂ), IsProj M K π := by
  let L : (K → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun i => (pr (F13.restrictMatrix M K) (simpleRoot i)).toLinearMap
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun z hz => nondeg (pcs cs K) fun i => congrFun hz i
  let e := LinearEquiv.ofInjectiveEndo L hL
  let S : (B → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun i => (pr M (simpleRoot i.1)).toLinearMap
  refine ⟨LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ S), fun i z => ?_⟩
  have h : L (e.symm (S z)) = S z := e.apply_symm_apply (S z)
  exact congrFun h i

variable (cs) in
include cs in
theorem gf_adj {i k : B} (hij : i ≠ k) (h2 : M i k ≠ 2) : gf M (simpleRoot i) (simpleRoot k) ≠ 0 := by
  have h0 : M i k ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs i k
  have h1 : M i k ≠ 1 := M.off_diagonal i k hij
  have h3 : (3 : ℝ) ≤ (M i k : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i k)
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hle : Real.pi / (M i k : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
  have hge : 0 ≤ Real.pi / (M i k : ℝ) := div_nonneg Real.pi_pos.le (by linarith)
  have hp := Real.pi_pos
  exact neg_ne_zero.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

theorem order_ne (hM : IsIrreducible M) (χ : Bicolouring cs) : χ.order ≠ 0 := by
  intro h
  obtain ⟨i⟩ := hM.1
  have h1 := congrArg (pr M (simpleRoot i)) (casimirC cs χ hM (cv (simpleRoot i)))
  rw [h, map_sum] at h1
  simp only [map_smul, pr_cv, smul_eq_mul, Nat.cast_zero, zero_mul] at h1
  have h2 : ∑ b ∈ RR cs, gf M b (simpleRoot i) * gf M (simpleRoot i) b = 0 := by exact_mod_cast h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by rw [F16.Glue.geometricForm_comm b]; exact mul_self_nonneg _).1 h2 _ (simple_RR cs i)
  rw [F16.Glue.geometricForm_simpleRoot_self] at h3; norm_num at h3

end A

section RSys

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ)

local notation "gf" => F16.CoxeterMatrix.geometricForm

/-- all roots, each `m` times -/
abbrev Ix : Type := {b : B →₀ ℝ // b ∈ RR cs} × Fin m

/-- the forms of the roots -/
noncomputable def aF (i : Ix cs m) : (B → ℂ) →L[ℂ] ℂ := pr M i.1.1

/-- the vectors of the roots -/
noncomputable def vF (i : Ix cs m) : B → ℂ := cv i.1.1

/-- the reflections on the index set -/
noncomputable def sF (i j : Ix cs m) : Ix cs m := (⟨j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1, refl_RR cs i.1.2 j.1.2⟩, j.2)

theorem sum_ix {X : Type} [AddCommMonoid X] (F : (B →₀ ℝ) → X) : ∑ i : Ix cs m, F i.1.1 = m • ∑ b ∈ RR cs, F b := by
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (RR cs), Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  show ∑ _y : Fin m, F b.1 = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- the reflection system of the finite irreducible group, each root taken `m` times -/
theorem rs (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) : LF.RS (aF cs m) (vF cs m) (sF cs m) ((m : ℝ) * χ.order) where
  one i := by show pr M i.1.1 (cv i.1.1) = 1; rw [pr_cv, one_RR cs i.1.2, Complex.ofReal_one]
  sym i j := by show pr M i.1.1 (cv j.1.1) = pr M j.1.1 (cv i.1.1); rw [pr_cv, pr_cv, F16.Glue.geometricForm_comm]
  inv i j := Prod.ext (Subtype.ext (by
    show (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1) - (2 * gf M i.1.1 (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1)) • i.1.1 = j.1.1
    rw [map_sub, map_smul, one_RR cs i.1.2, smul_eq_mul]; module)) rfl
  ref i j x := by
    show pr M (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1) x = pr M j.1.1 x - 2 * pr M j.1.1 (cv i.1.1) * pr M i.1.1 x
    rw [pr_sub, pr_cv, F16.Glue.geometricForm_comm j.1.1]; push_cast; ring
  rev i j := by
    show cv (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1) = cv j.1.1 - (2 * pr M j.1.1 (cv i.1.1)) • cv i.1.1
    rw [cv_sub, pr_cv, F16.Glue.geometricForm_comm j.1.1]; push_cast; rfl
  cas x := by
    show ∑ i : Ix cs m, pr M i.1.1 x • cv i.1.1 = _
    rw [sum_ix cs m (fun b => pr M b x • cv b), casimirC cs χ hM x, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rfl
  pos := mul_pos (by exact_mod_cast hm) (by exact_mod_cast Nat.pos_of_ne_zero (order_ne hM χ))

/-- the solutions of level `m` are the solutions of the abstract system -/
theorem sm_iff (χ : Bicolouring cs) (f : (B → ℂ) → ℂ) (z : B → ℂ) : IsSolm cs χ m f z ↔ LF.IsSl (aF cs m) (vF cs m) ((m : ℝ) * χ.order) f z := by
  refine and_congr Iff.rfl (eventually_congr (Eventually.of_forall fun y => and_congr (forall_congr' fun ξ => forall_congr' fun η => ?_) ?_))
  · have h1 : ∑ i : Ix cs m, aF cs m i ξ * aF cs m i η / aF cs m i y * fderiv ℂ f y (vF cs m i) = m • ∑ b ∈ RR cs, pr M b ξ * pr M b η / pr M b y * fderiv ℂ f y (cv b) :=
      sum_ix cs m (fun b => pr M b ξ * pr M b η / pr M b y * fderiv ℂ f y (cv b))
    have h4 := pos_sum cs (fun b => pr M b ξ * pr M b η / pr M b y * fderiv ℂ f y (cv b)) (fun u => by
      simp only [pr_neg, cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg])
    have h5 : (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 y * fderiv ℂ f y (cv u.1)) else 0) = (1 / 2 : ℂ) * ∑ i : Ix cs m, aF cs m i ξ * aF cs m i η / aF cs m i y * fderiv ℂ f y (vF cs m i) := by
      rw [h1, nsmul_eq_mul, mul_left_comm, ← smul_eq_mul (1 / 2 : ℂ), ← h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [h5]
  · have h1 : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 = (((m : ℝ) * χ.order : ℝ) : ℂ) / 2 + 1 := by push_cast; ring
    rw [h1]

end RSys

section Cx

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) {N : Finset B} {r : ℕ} {P : Fin r → Set B}

local notation "gf" => F16.CoxeterMatrix.geometricForm

theorem em_RR {K : Set B} {x : K →₀ ℝ} (hx : x ∈ RR (pcs cs K)) : em K x ∈ RR cs := by
  obtain ⟨g, i, rfl⟩ := (mem_RR _).1 hx
  exact (mem_RR cs).2 ⟨g.1, i.1, by rw [← FUSSLINK.em_simple i, FUSSLINK.rep_em]⟩

/-- the inclusion of the index sets -/
noncomputable def jF (K : Set B) (i : Ix (pcs cs K) m) : Ix cs m := (⟨em K i.1.1, em_RR cs i.1.2⟩, i.2)

/-- the orthogonal projection onto the span of the simple roots of `K` -/
noncomputable def prL (K : Set B) : (B → ℂ) →L[ℂ] (K → ℂ) := (proj_ex cs K).choose

theorem prL_spec (K : Set B) : IsProj M K (prL cs K) := (proj_ex cs K).choose_spec

/-- a function on the roots of an irreducible system that does not change along non-orthogonal roots is constant -/
theorem con_roots (hM : IsIrreducible M) (c : Ix cs m → ℂ) (h : ∀ i k, aF cs m i (vF cs m k) ≠ 0 → c i = c k) (i k : Ix cs m) : c i = c k := by
  have key : ∀ i : Ix cs m, ∃ j : B, ∀ l : Fin m, c i = c (⟨simpleRoot j, simple_RR cs j⟩, l) := fun i => by
    by_contra hne
    push_neg at hne
    have h0 : i.1.1 = 0 := nondegR cs fun j => by
      by_contra hj
      obtain ⟨l, hl⟩ := hne j
      refine hl (h i (⟨simpleRoot j, simple_RR cs j⟩, l) ?_)
      show pr M i.1.1 (cv (simpleRoot j)) ≠ 0
      rw [pr_cv, F16.Glue.geometricForm_comm]; exact_mod_cast hj
    have h1 := one_RR cs i.1.2
    rw [h0] at h1; simp at h1
  have adj : ∀ a b : B, (coxeterGraph M).Adj a b → ∀ l l' : Fin m, c (⟨simpleRoot a, simple_RR cs a⟩, l) = c (⟨simpleRoot b, simple_RR cs b⟩, l') := fun a b hab l l' => by
    obtain ⟨n1, n2⟩ := FUSSLINK.adj_iff.1 hab
    refine h _ _ ?_
    show pr M (simpleRoot a) (cv (simpleRoot b)) ≠ 0
    rw [pr_cv]; exact_mod_cast gf_adj cs n1 n2
  have same : ∀ (a : B) (l l' : Fin m), c (⟨simpleRoot a, simple_RR cs a⟩, l) = c (⟨simpleRoot a, simple_RR cs a⟩, l') := fun a l l' => h _ _ (by
    show pr M (simpleRoot a) (cv (simpleRoot a)) ≠ 0
    rw [pr_cv, F16.Glue.geometricForm_simpleRoot_self]; simp)
  have all : ∀ (a b : B) (l : Fin m), c (⟨simpleRoot a, simple_RR cs a⟩, l) = c (⟨simpleRoot b, simple_RR cs b⟩, l) := fun a b l => by
    obtain ⟨p⟩ := hM.2.preconnected a b
    induction p with
    | nil => rfl
    | cons e _ ih => rw [adj _ _ e l l, ih]
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key k
  rw [ha i.2, hb i.2, all a b]

/-- a root without a coordinate in `N` lies in the component `K = P c` or is orthogonal to it -/
theorem orth_or (hP : Comps M N P) (c : Fin r) {b : B →₀ ℝ} (hb : b ∈ RR cs) (hs : ∀ i ∈ N, b i = 0) : (∃ x ∈ RR (pcs cs (P c)), em (P c) x = b) ∨ ∀ y : P c →₀ ℝ, gf M b (em (P c) y) = 0 := by
  obtain ⟨j, hj⟩ := hP.one_comp ((mem_RR cs).1 hb) hs
  obtain ⟨x, hx, rfl⟩ := FUSSLINK.root_descend (P j) ((mem_RR cs).1 hb) hj
  by_cases h : j = c
  · subst h; exact Or.inl ⟨x, (mem_RR _).2 hx, rfl⟩
  · exact Or.inr fun y => hP.orth h x y

/-- **THE DATA OF THE LOCAL FORM** at a point `z` whose mirrors are exactly those of the roots without a coordinate in `N`, for the component `P c` of the complement of `N` -/
theorem cmp (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) (hP : Comps M N P) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ ∀ i ∈ N, b i = 0) (c : Fin r) :
    LF.Cmp (aF cs m) (vF cs m) (sF cs m) ((m : ℝ) * χ.order) (aF (pcs cs (P c)) m) (vF (pcs cs (P c)) m) (sF (pcs cs (P c)) m) ((m : ℝ) * (pchi χ (P c)).order) (jF cs m (P c)) (incL (P c)) (prL cs (P c)) z where
  big := rs cs m hM χ hm
  sml := rs _ m (hP.irr c) _ hm
  jin i k h := by
    have h1 : em (P c) i.1.1 = em (P c) k.1.1 := congrArg (fun q : Ix cs m => q.1.1) h
    have h2 : i.2 = k.2 := congrArg (fun q : Ix cs m => q.2) h
    exact Prod.ext (Subtype.ext (FUSSLINK.em_inj _ h1)) h2
  pe e := proj_inc cs (prL_spec cs _) e
  av i x := (proj_pr (prL_spec cs _) i.1.1 x).symm
  ve i := (inc_cv i.1.1).symm
  prz := nondeg (pcs cs (P c)) fun i => by
    rw [prL_spec cs (P c) i z]
    refine (hz _ (simple_RR cs i.1)).2 fun k hk => ?_
    have h1 : k ≠ i.1 := fun h => (hP.cover i.1).2 ⟨c, i.2⟩ (h ▸ hk)
    simp [simpleRoot, Finsupp.single_apply, Ne.symm h1]
  oth i hi hr e := by
    rcases orth_or cs hP c i.1.2 ((hz _ i.1.2).1 hi) with ⟨x, hx, h⟩ | h
    · exact absurd ⟨(⟨x, hx⟩, i.2), Prod.ext (Subtype.ext h) rfl⟩ hr
    · exact pr_inc_off h e
  con c' h i k := con_roots (pcs cs (P c)) m (hP.irr c) c' h i k
  ne := by
    obtain ⟨i⟩ := (hP.irr c).1
    exact ⟨(⟨simpleRoot i, simple_RR _ i⟩, ⟨0, hm⟩)⟩

/-- **THE LOCAL FORM AT A FLAT**: for each component a map `P_c` -/
theorem form_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) (hP : Comps M N P) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ ∀ i ∈ N, b i = 0) :
    ∃ p : ∀ c, (B → ℂ) → P c → ℂ, ∀ c, LF.LForm (aF cs m) (vF cs m) ((m : ℝ) * χ.order) (aF (pcs cs (P c)) m) (vF (pcs cs (P c)) m) ((m : ℝ) * (pchi χ (P c)).order) (jF cs m (P c)) (incL (P c)) (prL cs (P c)) z (p c) :=
  ⟨fun c => (LF.local_form (cmp cs m hM χ hm hP hz c)).choose, fun c => (LF.local_form (cmp cs m hM χ hm hP hz c)).choose_spec⟩

end Cx

end CXV

end Part_CX
