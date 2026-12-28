/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Fixed points of an expanding covering are simple

Support for Theorem 6.8 (the periodic points of the map `q`): the analytic step.

HAND PROOF

Let `E` be a complex vector space of finite dimension, `f : E → E` smooth and proper, `B` closed with `f(B) ⊆ B`, `df(x)` injective for `f(x) ∉ B`, and `|x| ≤ |f(x)|` for large `x`. Let `p ∉ B` be a fixed point, and let `f` have only finitely many fixed points. Then `1` is not an eigenvalue of `df(p)`.

1. Over the complement of `B` the map `f` is a covering. So on a ball `U` around `p` in the complement of `B` there are continuous `h_j` with `h_0 = id`, `f ∘ h_{j+1} = h_j`, `h_j(p) = p`. They are holomorphic, as `f` is locally invertible at the points `x` with `f(x) ∉ B`. If `|h_{j+1}(x)|` is large, it is at most `|h_j(x)|`; so all `h_j` have a common bound. By the uniqueness of lifts `h_{j+1} = h_j ∘ h_1` on one ball around `p`.
2. By the Cauchy estimates the first and second derivatives of the `h_j` have common bounds near `p`. Let `L = dh_1(p)`; so `dh_j(p) = L^j`, and these are bounded. Take the limits `A` and `P` of the means of the `h_j` and of the `L^j` along an ultrafilter. Then `A ∘ h_1 = A` near `p`, `LP = PL = P = P^2`, `Pw = w` if `Lw = w`, and `|A(x) - A(y) - P(x - y)| ≤ K ρ |x - y|` for `x`, `y` in the ball of radius `ρ` around `p`.
3. Let `Lv = v`, `v ≠ 0`. The map `G(x) = P(x - p) + (1 - P)(h_1(x) - x)` has at `p` the derivative `P + L - 1`. It is injective, so `G` is open at `p`. For small `t ≠ 0` take `x` near `p` with `G(x) = t v`. Then `P(x - p) = t v`, so `x ≠ p`, and `y - x = P(y - x)` for `y = h_1(x)`. As `A(y) = A(x)`, `|y - x| ≤ K ρ |y - x|`, so `y = x`, and `f(x) = x`. So `p` is not isolated among the fixed points of `f`, a contradiction.

The mean of all coordinates and the inverse function theorem are used here.

This is a support theorem for Theorem 6.8; it is no statement of the paper.
-/

open Filter Topology Set Metric

noncomputable section
namespace MilnorFibres.InverseBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cauchy estimate for the derivative -/
theorem cauchy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) {s : Set E} (hs : IsOpen s) (hx : closedBall x r ⊆ s)
    (hg : DifferentiableOn ℂ g s) (hb : ∀ y ∈ s, ‖g y‖ ≤ C) : ‖fderiv ℂ g x‖ ≤ C / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hm : ∀ z ∈ closedBall (0 : ℂ) (r / ‖v‖), x + z • v ∈ s := fun z hz => hx (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_closedBall, dist_zero_right] at hz
    calc ‖z‖ * ‖v‖ ≤ r / ‖v‖ * ‖v‖ := by gcongr
      _ = r := by field_simp)
  have hd : ∀ z ∈ closedBall (0 : ℂ) (r / ‖v‖), HasDerivAt (fun z : ℂ => g (x + z • v)) (fderiv ℂ g (x + z • v) v) z := fun z hz => by
    have h1 : HasFDerivAt g (fderiv ℂ g (x + z • v)) (x + z • v) := ((hg _ (hm z hz)).differentiableAt (hs.mem_nhds (hm z hz))).hasFDerivAt
    have h2 : HasDerivAt (fun z : ℂ => x + z • v) v z := by simpa using ((hasDerivAt_id z).smul_const v).const_add x
    exact h1.comp_hasDerivAt z h2
  have h0 : HasDerivAt (fun z : ℂ => g (x + z • v)) (fderiv ℂ g x v) 0 := by
    have := hd 0 (mem_closedBall_self (by positivity))
    simpa using this
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R := r / ‖v‖) (C := C) (f := fun z : ℂ => g (x + z • v)) (by positivity)
    (DifferentiableOn.diffContOnCl fun z hz => ((hd z (closure_ball_subset_closedBall hz)).differentiableAt).differentiableWithinAt)
    fun z hz => hb _ (hm z (sphere_subset_closedBall hz))
  rw [h0.deriv] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- first and second order bounds, from a bound on a ball -/
theorem taylor {g : E → E} {p : E} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hg : ContDiffOn ℂ 2 g (ball p (4 * R))) (hb : ∀ x ∈ ball p (4 * R), ‖g x‖ ≤ C) :
    ‖fderiv ℂ g p‖ ≤ C / R ∧ ∀ ρ < R, ∀ x ∈ closedBall p ρ, ∀ y ∈ closedBall p ρ, ‖g x - g y - fderiv ℂ g p (x - y)‖ ≤ C / R / R * ρ * ‖x - y‖ := by
  have sub : ∀ {a b : ℝ} {x : E}, a + R = b → x ∈ ball p a → closedBall x R ⊆ ball p b := fun {a b x} h hx => by
    intro y hy
    rw [mem_ball] at *; rw [mem_closedBall] at hy
    linarith [dist_triangle y x p]
  have h1 : ∀ x ∈ ball p (3 * R), ‖fderiv ℂ g x‖ ≤ C / R := fun x hx =>
    cauchy hR hC isOpen_ball (sub (by ring) hx) (hg.differentiableOn (by norm_num)) hb
  have hD : DifferentiableOn ℂ (fderiv ℂ g) (ball p (4 * R)) := (hg.fderiv_of_isOpen (m := 1) isOpen_ball (by norm_num)).differentiableOn (by norm_num)
  have h2 : ∀ x ∈ ball p (2 * R), ‖fderiv ℂ (fderiv ℂ g) x‖ ≤ C / R / R := fun x hx =>
    cauchy hR (by positivity) isOpen_ball (sub (a := 2 * R) (b := 3 * R) (by ring) hx) (hD.mono (ball_subset_ball (by linarith))) h1
  have h3 : ∀ z ∈ ball p (2 * R), ‖fderiv ℂ g z - fderiv ℂ g p‖ ≤ C / R / R * ‖z - p‖ := fun z hz =>
    (convex_ball p (2 * R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (fun x hx => (hD x (ball_subset_ball (by linarith) hx)).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx)))
      h2 (mem_ball_self (by linarith)) hz
  refine ⟨h1 p (mem_ball_self (by linarith)), fun ρ hρ x hx y hy => ?_⟩
  have hsub : closedBall p ρ ⊆ ball p (2 * R) := closedBall_subset_ball (by linarith)
  refine (convex_closedBall p ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℂ) (f' := fun z => fderiv ℂ g z)
    (fun z hz => ?_) (fun z hz => (h3 z (hsub hz)).trans ?_) hy hx
  · have hz' : z ∈ ball p (4 * R) := ball_subset_ball (by linarith) (hsub hz)
    exact (((hg.differentiableOn (by norm_num)) z hz').differentiableAt (isOpen_ball.mem_nhds hz')).hasFDerivAt.hasFDerivWithinAt
  · rw [mem_closedBall, dist_eq_norm] at hz
    gcongr

/-- a bounded sequence has a limit along the ultrafilter -/
theorem ulim {F : Type*} [NormedAddCommGroup F] [ProperSpace F] {u : ℕ → F} {C : ℝ} (h : ∀ n, ‖u n‖ ≤ C) : ∃ y, Tendsto u (hyperfilter ℕ) (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : F) C).ultrafilter_le_nhds ((hyperfilter ℕ).map u) (by
    rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact univ_mem' fun n => by simpa using h n)
  exact ⟨y, hy⟩

/-- the mean of the first `N + 1` members -/
def mean {F : Type*} [AddCommGroup F] [Module ℂ F] (u : ℕ → F) (N : ℕ) : F := ((N : ℂ) + 1)⁻¹ • ∑ j ∈ Finset.range (N + 1), u j

section mean
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem nn (N : ℕ) : ‖((N : ℂ) + 1)‖ = N + 1 := by
  have : ((N : ℂ) + 1) = ((N + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem mean_le {u : ℕ → F} {C : ℝ} (h : ∀ n, ‖u n‖ ≤ C) (N : ℕ) : ‖mean u N‖ ≤ C := by
  rw [mean, norm_smul, norm_inv, nn, inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_))
  simp

theorem mean_shift {u : ℕ → F} {C : ℝ} (h : ∀ n, ‖u n‖ ≤ C) : Tendsto (fun N => mean (fun j => u (j + 1)) N - mean u N) (hyperfilter ℕ) (𝓝 0) := by
  have e : ∀ N, mean (fun j => u (j + 1)) N - mean u N = ((N : ℂ) + 1)⁻¹ • (u (N + 1) - u 0) := fun N => by
    rw [mean, mean, ← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub]
  simp only [e]
  have h1 : Tendsto (fun N : ℕ => (2 * C) * ((N : ℝ) + 1)⁻¹) (hyperfilter ℕ) (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C)
    rw [mul_zero] at this
    simp only [one_div] at this
    exact this.mono_left Nat.hyperfilter_le_atTop
  refine squeeze_zero_norm (fun N => ?_) h1
  rw [norm_smul, norm_inv, nn, mul_comm]
  gcongr
  linarith [norm_sub_le (u (N + 1)) (u 0), h (N + 1), h 0]

theorem mean_sub (u w : ℕ → F) (N : ℕ) : mean u N - mean w N = mean (fun j => u j - w j) N := by
  rw [mean, mean, mean, ← smul_sub, Finset.sum_sub_distrib]

theorem mean_const (c : F) (N : ℕ) : mean (fun _ => c) N = c := by
  have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  rw [mean, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ this, one_smul]

theorem mean_map {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] (T : F →L[ℂ] F') (u : ℕ → F) (N : ℕ) : T (mean u N) = mean (fun j => T (u j)) N := by
  rw [mean, mean, map_smul, map_sum]
end mean

/-- a bounded family of iterates: an eigenvector for `1` gives fixed points near `p` -/
theorem fixed_near [FiniteDimensional ℂ E] {h : ℕ → E → E} {p : E} {R C δ : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hδ : 0 < δ) (hδR : δ ≤ 4 * R)
    (h0 : ∀ x ∈ ball p (4 * R), h 0 x = x) (hp : ∀ j, h j p = p) (hsm : ∀ j, ContDiffOn ℂ 2 (h j) (ball p (4 * R))) (hb : ∀ j, ∀ x ∈ ball p (4 * R), ‖h j x‖ ≤ C)
    (hit : ∀ x ∈ ball p δ, h 1 x ∈ ball p (4 * R) ∧ ∀ j, h (j + 1) x = h j (h 1 x)) {v : E} (hv : fderiv ℂ (h 1) p v = v) (hv0 : v ≠ 0) :
    ∀ U ∈ 𝓝 p, ∃ x ∈ U, x ≠ p ∧ h 1 x = x := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ _
  have hp4 : p ∈ ball p (4 * R) := mem_ball_self (by linarith)
  let L : E →L[ℂ] E := fderiv ℂ (h 1) p
  have hdf : ∀ j, HasStrictFDerivAt (h j) (fderiv ℂ (h j) p) p := fun j => ((hsm j).contDiffAt (isOpen_ball.mem_nhds hp4)).hasStrictFDerivAt (by norm_num)
  have hL : ∀ j, fderiv ℂ (h j) p = L ^ j := fun j => by
    induction j with
    | zero =>
      have e : h 0 =ᶠ[𝓝 p] id := by filter_upwards [isOpen_ball.mem_nhds hp4] with x hx using h0 x hx
      rw [e.fderiv_eq, fderiv_id, pow_zero]; rfl
    | succ j ih =>
      have e : h (j + 1) =ᶠ[𝓝 p] (h j) ∘ (h 1) := by filter_upwards [ball_mem_nhds p hδ] with x hx using (hit x hx).2 j
      have h1 : HasFDerivAt (h j) (fderiv ℂ (h j) p) (h 1 p) := by rw [hp 1]; exact (hdf j).hasFDerivAt
      rw [e.fderiv_eq, (h1.comp p (hdf 1).hasFDerivAt).fderiv, ih, pow_succ]; rfl
  have hLb : ∀ j, ‖L ^ j‖ ≤ C / R := fun j => by rw [← hL]; exact (taylor hR hC (hsm j) (hb j)).1
  obtain ⟨P, hP⟩ := ulim (mean_le hLb)
  have hA : ∀ x, ∃ y, x ∈ ball p (4 * R) → Tendsto (mean fun j => h j x) (hyperfilter ℕ) (𝓝 y) := fun x => by
    by_cases hx : x ∈ ball p (4 * R)
    · obtain ⟨y, hy⟩ := ulim (mean_le fun j => hb j x hx); exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose A hA using hA
  -- the mean of the derivatives
  have hPapp : ∀ w, Tendsto (fun N => (mean (fun j => L ^ j) N) w) (hyperfilter ℕ) (𝓝 (P w)) := fun w => ((ContinuousLinearMap.apply ℂ E w).continuous.tendsto P).comp hP
  have hPfix : ∀ w, L w = w → P w = w := fun w hw => by
    have hj : ∀ j : ℕ, (L ^ j) w = w := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ]; change (L ^ j) (L w) = w; rw [hw, ih]
    have e : ∀ N, (mean (fun j => L ^ j) N) w = w := fun N => by
      have := mean_map (ContinuousLinearMap.apply ℂ E w) (fun j => L ^ j) N
      simp only [ContinuousLinearMap.apply_apply, hj] at this
      rw [this, mean_const]
    have := hPapp w
    simp only [e] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hsh := mean_shift hLb
  have hPL : P * L = P := by
    have h1 : Tendsto (fun N => mean (fun j => L ^ j) N * L) (hyperfilter ℕ) (𝓝 (P * L)) := hP.mul_const L
    have e : ∀ N, mean (fun j => L ^ j) N * L = mean (fun j => L ^ (j + 1)) N := fun N => by
      simp only [mean, smul_mul_assoc, Finset.sum_mul, pow_succ]
    simp only [e] at h1
    have := h1.sub hP
    exact sub_eq_zero.mp (tendsto_nhds_unique this hsh)
  have hLP : L * P = P := by
    have h1 : Tendsto (fun N => L * mean (fun j => L ^ j) N) (hyperfilter ℕ) (𝓝 (L * P)) := hP.const_mul L
    have e : ∀ N, L * mean (fun j => L ^ j) N = mean (fun j => L ^ (j + 1)) N := fun N => by
      simp only [mean, mul_smul_comm, Finset.mul_sum, pow_succ']
    simp only [e] at h1
    exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub hP) hsh)
  have hPP : ∀ w, P (P w) = P w := fun w => hPfix _ (congrArg (fun T : E →L[ℂ] E => T w) hLP)
  have hPLa : ∀ w, P (L w) = P w := fun w => congrArg (fun T : E →L[ℂ] E => T w) hPL
  -- the mean of the maps
  have hAinv : ∀ x ∈ ball p δ, A (h 1 x) = A x := fun x hx => by
    have hx4 := ball_subset_ball hδR hx
    have h1 := (hA (h 1 x) (hit x hx).1).sub (hA x hx4)
    have h2 := mean_shift fun j => hb j x hx4
    have e : (fun j => h (j + 1) x) = fun j => h j (h 1 x) := funext (hit x hx).2
    change Tendsto (fun N => mean (fun j => h (j + 1) x) N - mean (fun j => h j x) N) _ _ at h2
    rw [e] at h2
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hAb : ∀ ρ < R, ∀ x ∈ closedBall p ρ, ∀ y ∈ closedBall p ρ, ‖A x - A y - P (x - y)‖ ≤ C / R / R * ρ * ‖x - y‖ := fun ρ hρ x hx y hy => by
    have hs : closedBall p ρ ⊆ ball p (4 * R) := closedBall_subset_ball (by linarith)
    refine le_of_tendsto (((hA x (hs hx)).sub (hA y (hs hy))).sub (hPapp (x - y))).norm (Eventually.of_forall fun N => ?_)
    have := mean_map (ContinuousLinearMap.apply ℂ E (x - y)) (fun j => L ^ j) N
    simp only [ContinuousLinearMap.apply_apply] at this
    rw [this, mean_sub, mean_sub]
    refine mean_le (fun j => ?_) N
    rw [← hL]
    exact (taylor hR hC (hsm j) (hb j)).2 ρ hρ x hx y hy
  -- the map `G`
  let G : E → E := fun x => P (x - p) + ((h 1 x - x) - P (h 1 x - x))
  have hG : HasStrictFDerivAt G (P + ((L - ContinuousLinearMap.id ℂ E) - P.comp (L - ContinuousLinearMap.id ℂ E))) p := by
    have h1 : HasStrictFDerivAt (fun x => h 1 x - x) (L - ContinuousLinearMap.id ℂ E) p := (hdf 1).sub (hasStrictFDerivAt_id p)
    have h2 : HasStrictFDerivAt (fun x => P (x - p)) P p := by
      have := P.hasStrictFDerivAt.comp p ((hasStrictFDerivAt_id p).sub_const p)
      exact this
    exact h2.add (h1.sub (P.hasStrictFDerivAt.comp p h1))
  have hinj : Function.Injective (P + ((L - ContinuousLinearMap.id ℂ E) - P.comp (L - ContinuousLinearMap.id ℂ E))) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw' : P w + ((L w - w) - P (L w - w)) = 0 := hw
    rw [map_sub, hPLa, sub_self, sub_zero] at hw'
    have h1 := congrArg P hw'
    rw [map_add, map_sub, hPLa, hPP, sub_self, add_zero, map_zero] at h1
    rw [h1, zero_add, sub_eq_zero] at hw'
    rw [← hPfix w hw', h1]
  have hsurj : Function.Surjective (P + ((L - ContinuousLinearMap.id ℂ E) - P.comp (L - ContinuousLinearMap.id ℂ E))) :=
    (LinearMap.injective_iff_surjective (f := ((P + ((L - ContinuousLinearMap.id ℂ E) - P.comp (L - ContinuousLinearMap.id ℂ E)) : E →L[ℂ] E) : E →ₗ[ℂ] E))).mp hinj
  have hmap : map G (𝓝 p) = 𝓝 (G p) := hG.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  have hGp : G p = 0 := by simp [G, hp 1]
  rw [hGp] at hmap
  -- a small radius
  intro U hU
  let K := C / R / R
  have hK : 0 ≤ K := by positivity
  let ρ := min (R / 2) (1 / (2 * (K + 1)))
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ < R := (min_le_left _ _).trans_lt (by linarith)
  have hKρ : K * ρ < 1 := by
    have h1 : ρ ≤ 1 / (2 * (K + 1)) := min_le_right _ _
    calc K * ρ ≤ K * (1 / (2 * (K + 1))) := by gcongr
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hV : U ∩ (ball p δ ∩ (closedBall p ρ ∩ h 1 ⁻¹' closedBall p ρ)) ∈ 𝓝 p := by
    refine inter_mem hU (inter_mem (ball_mem_nhds p hδ) (inter_mem (closedBall_mem_nhds p hρ0) ((hdf 1).continuousAt.preimage_mem_nhds ?_)))
    rw [hp 1]; exact closedBall_mem_nhds p hρ0
  have hV' : G '' (U ∩ (ball p δ ∩ (closedBall p ρ ∩ h 1 ⁻¹' closedBall p ρ))) ∈ 𝓝 (0 : E) := by rw [← hmap]; exact image_mem_map hV
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 ((0 : ℂ) • v)) := (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨x, ⟨hxU, hxδ, hxρ, hyρ⟩, hx⟩, ht0⟩ := ((ht.eventually hV').and self_mem_nhdsWithin).exists
  have hPv : P v = v := hPfix v hv
  have h1 : P (x - p) = t • v := by
    have h2 := congrArg P hx
    simp only [G, map_add, map_sub, map_smul, hPv, hPP] at h2
    rw [map_sub]
    simpa using h2
  have h3 : h 1 x - x = P (h 1 x - x) := by
    have h4 : P (x - p) + ((h 1 x - x) - P (h 1 x - x)) = t • v := hx
    rw [h1, add_eq_left, sub_eq_zero] at h4
    exact h4
  refine ⟨x, hxU, fun e => ?_, ?_⟩
  · rw [e, sub_self, map_zero] at h1
    exact (smul_ne_zero ht0 hv0) h1.symm
  · have h5 := hAb ρ hρR _ hyρ x hxρ
    rw [hAinv x hxδ, sub_self, zero_sub, norm_neg, ← h3] at h5
    by_contra hne
    have h6 : 0 < ‖h 1 x - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h7 : K * ρ * ‖h 1 x - x‖ < 1 * ‖h 1 x - x‖ := mul_lt_mul_of_pos_right hKρ h6
    rw [one_mul] at h7
    exact absurd h5 (not_le.mpr h7)

/-- a continuous local right inverse of a smooth map is smooth -/
theorem smooth_lift [FiniteDimensional ℂ E] {f g u : E → E} {x : E} (hf : ContDiff ℂ 2 f) (hi : ∀ v, fderiv ℂ f (g x) v = 0 → v = 0) (hg : ContinuousAt g x) (hu : ContDiffAt ℂ 2 u x)
    (he : ∀ᶠ y in 𝓝 x, f (g y) = u y) : ContDiffAt ℂ 2 g x := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℂ f (g x) : E →ₗ[ℂ] E) ((injective_iff_map_eq_zero _).mpr hi)).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : E →L[ℂ] E) (g x) := ((hf.differentiable (by norm_num)) (g x)).hasFDerivAt.congr_fderiv (by ext; rfl)
  have hfa : ContDiffAt ℂ 2 f (g x) := hf.contDiffAt
  have h1 := hfa.to_localInverse hd (by norm_num)
  have h2 := (hfa.hasStrictFDerivAt' hd (by norm_num)).eventually_left_inverse
  have h3 : g =ᶠ[𝓝 x] (hfa.localInverse hd (by norm_num)) ∘ u := by
    filter_upwards [hg.eventually h2, he] with y hy hy'
    rw [Function.comp_apply, ← hy']; exact hy.symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ h3
  refine ContDiffAt.comp x ?_ hu
  rw [← he.self_of_nhds]; exact h1

/-- the covering over the complement of `B` -/
theorem covering [FiniteDimensional ℂ E] {f : E → E} {B : Set E} (hf : ContDiff ℂ 2 f) (hfi : ∀ x, f x ∉ B → ∀ v, fderiv ℂ f x v = 0 → v = 0) (hpr : IsProperMap f) :
    IsCoveringMapOn f Bᶜ := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hloc : IsLocalHomeomorphOn f (f ⁻¹' Bᶜ) := fun x hx => by
    let e : E ≃L[ℂ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℂ f x : E →ₗ[ℂ] E) ((injective_iff_map_eq_zero _).mpr (hfi x hx))).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt f (e : E →L[ℂ] E) x := (hf.contDiffAt.hasStrictFDerivAt (by norm_num)).congr_fderiv (by ext; rfl)
    exact ⟨hs.toOpenPartialHomeomorph f, hs.mem_toOpenPartialHomeomorph_source, rfl⟩
  refine hpr.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y hy => ?_) hloc
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (hpr.isCompact_preimage isCompact_singleton) subset_rfl
  have hxy : f x = y := hx
  obtain ⟨φ, hφ, e⟩ := hloc x (by rw [mem_preimage, hxy]; exact hy)
  have h1 : 𝓝[≠] x ⊓ 𝓟 (f ⁻¹' {y}) = ⊥ := by
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ), self_mem_nhdsWithin] with z hz hne hzS
    have hzy : f z = y := hzS
    exact hne (φ.injOn hz hφ (by rw [← e, hzy, hxy]))
  exact hacc.ne h1

/-- **A fixed point off `B` is simple if there are only finitely many fixed points.** -/
theorem simple_of_finite [FiniteDimensional ℂ E] {f : E → E} {B : Set E} (hf : ContDiff ℂ 2 f) (hB : IsClosed B) (hBm : MapsTo f B B) (hfi : ∀ x, f x ∉ B → ∀ v, fderiv ℂ f x v = 0 → v = 0)
    (hpr : IsProperMap f) {R0 : ℝ} (hgr : ∀ x, R0 < ‖x‖ → ‖x‖ ≤ ‖f x‖) (hfin : {x | f x = x}.Finite) {p : E} (hp : p ∉ B) (hfp : f p = p) {v : E} (hv : fderiv ℂ f p v = v) : v = 0 := by
  by_contra hv0
  have hcov := covering hf hfi hpr
  obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.mp hB.isOpen_compl p hp
  -- lifts over balls
  have lifts : ∀ r : ℝ, 0 < r → ∀ F : C(ball p r, E), (∀ a, F a ∉ B) → ∀ a₀ : ball p r, F a₀ = p → ∃! F' : C(ball p r, E), F' a₀ = p ∧ f ∘ F' = F := fun r hr F hF a₀ ha => by
    have : ContractibleSpace (ball p r) := (convex_ball p r).contractibleSpace ⟨p, mem_ball_self hr⟩
    have : LocallyPathConnectedSpace (ball p r) := isOpen_ball.locallyPathConnectedSpace
    exact hcov.existsUnique_continuousMap_lifts F (a₀ := a₀) (e₀ := p) (by rw [ha, hfp]) hF
  let c0 : ball p s := ⟨p, mem_ball_self hs⟩
  let T := {F : C(ball p s, E) // F c0 = p ∧ ∀ a, F a ∉ B}
  have hst : ∀ F : T, ∃ F' : T, ∀ a, f (F'.1 a) = F.1 a := fun F => by
    obtain ⟨F', ⟨h1, h2⟩, -⟩ := lifts s hs F.1 F.2.2 c0 F.2.1
    exact ⟨⟨F', h1, fun a ha => F.2.2 a (by rw [← congrFun h2 a]; exact hBm ha)⟩, fun a => congrFun h2 a⟩
  choose nx hnx using hst
  let H : ℕ → T := fun j => Nat.rec ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl, fun a => hsB a.2⟩ (fun _ F => nx F) j
  have H0 : ∀ a, (H 0).1 a = a.1 := fun _ => rfl
  have HS : ∀ j a, f ((H (j + 1)).1 a) = (H j).1 a := fun j a => hnx (H j) a
  classical
  let h : ℕ → E → E := fun j x => if hx : x ∈ ball p s then (H j).1 ⟨x, hx⟩ else x
  have hh : ∀ j x (hx : x ∈ ball p s), h j x = (H j).1 ⟨x, hx⟩ := fun j x hx => dite_eq_left hx
  have h0 : ∀ x ∈ ball p s, h 0 x = x := fun x hx => by rw [hh 0 x hx, H0]
  have hS : ∀ j, ∀ x ∈ ball p s, f (h (j + 1) x) = h j x := fun j x hx => by rw [hh (j + 1) x hx, hh j x hx, HS]
  have hps : p ∈ ball p s := mem_ball_self hs
  have hpj : ∀ j, h j p = p := fun j => by rw [hh j p hps]; exact (H j).2.1
  have hnB : ∀ j, ∀ x ∈ ball p s, h j x ∉ B := fun j x hx => by rw [hh j x hx]; exact (H j).2.2 _
  have hcont : ∀ j, ContinuousOn (h j) (ball p s) := fun j => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H j).1.continuous.congr fun a => (hh j a.1 a.2).symm
  have hsm : ∀ j, ∀ x ∈ ball p s, ContDiffAt ℂ 2 (h j) x := fun j => by
    induction j with
    | zero => exact fun x hx => contDiffAt_id.congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using h0 y hy)
    | succ j ih =>
      exact fun x hx => smooth_lift hf (hfi _ (by rw [hS j x hx]; exact hnB j x hx)) ((hcont (j + 1)).continuousAt (isOpen_ball.mem_nhds hx)) (ih x hx)
        (by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hS j y hy)
  let C := max R0 (‖p‖ + s)
  have hC : 0 ≤ C := le_max_of_le_right (by positivity)
  have hb : ∀ j, ∀ x ∈ ball p s, ‖h j x‖ ≤ C := fun j => by
    induction j with
    | zero =>
      intro x hx
      rw [h0 x hx]
      refine le_max_of_le_right ?_
      rw [mem_ball, dist_eq_norm] at hx
      calc ‖x‖ = ‖p + (x - p)‖ := by rw [add_sub_cancel]
        _ ≤ ‖p‖ + ‖x - p‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    | succ j ih =>
      intro x hx
      by_cases h1 : R0 < ‖h (j + 1) x‖
      · exact ((hgr _ h1).trans (by rw [hS j x hx])).trans (ih x hx)
      · exact (not_lt.mp h1).trans (le_max_left _ _)
  -- the common ball for the iteration
  obtain ⟨δ', hδ', hδs⟩ : ∃ δ' > 0, ∀ x ∈ ball p δ', h 1 x ∈ ball p s := by
    have h1 : h 1 ⁻¹' ball p s ∈ 𝓝 p := ((hcont 1).continuousAt (isOpen_ball.mem_nhds hps)).preimage_mem_nhds (by rw [hpj 1]; exact ball_mem_nhds p hs)
    obtain ⟨δ', h2, h3⟩ := Metric.mem_nhds_iff.mp h1
    exact ⟨δ', h2, h3⟩
  let δ := min δ' s
  have hδ : 0 < δ := lt_min hδ' hs
  have hδ1 : ∀ x ∈ ball p δ, h 1 x ∈ ball p s := fun x hx => hδs x (ball_subset_ball (min_le_left _ _) hx)
  have hδ2 : ball p δ ⊆ ball p s := ball_subset_ball (min_le_right _ _)
  have hit : ∀ j, ∀ x ∈ ball p δ, h (j + 1) x = h j (h 1 x) := fun j => by
    induction j with
    | zero => exact fun x hx => (h0 _ (hδ1 x hx)).symm
    | succ j ih =>
      let a0 : ball p δ := ⟨p, mem_ball_self hδ⟩
      let F : C(ball p δ, E) := ⟨fun a => h (j + 1) a.1, (hcont (j + 1)).comp_continuous continuous_subtype_val fun a => hδ2 a.2⟩
      let F1 : C(ball p δ, E) := ⟨fun a => h (j + 2) a.1, (hcont (j + 2)).comp_continuous continuous_subtype_val fun a => hδ2 a.2⟩
      let F2 : C(ball p δ, E) := ⟨fun a => h (j + 1) (h 1 a.1), (hcont (j + 1)).comp_continuous ((hcont 1).comp_continuous continuous_subtype_val fun a => hδ2 a.2) fun a => hδ1 _ a.2⟩
      have hu := (lifts δ hδ F (fun a => hnB (j + 1) a.1 (hδ2 a.2)) a0 (hpj (j + 1))).unique (y₁ := F1) (y₂ := F2) ⟨hpj (j + 2), funext fun a => hS (j + 1) a.1 (hδ2 a.2)⟩
        ⟨by change h (j + 1) (h 1 p) = p; rw [hpj 1]; exact hpj (j + 1), funext fun a => by
          change f (h (j + 1) (h 1 a.1)) = h (j + 1) a.1
          rw [hS j _ (hδ1 _ a.2), ih a.1 a.2]⟩
      exact fun x hx => congrArg (fun F : C(ball p δ, E) => F ⟨x, hx⟩) hu
  -- the eigenvector for the inverse
  have hL : fderiv ℂ (h 1) p v = v := by
    have h1 : HasFDerivAt (h 1) (fderiv ℂ (h 1) p) p := ((hsm 1 p hps).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℂ f p) (h 1 p) := by rw [hpj 1]; exact ((hf.differentiable (by norm_num)) p).hasFDerivAt
    have h3 := h2.comp p h1
    have h4 : f ∘ h 1 =ᶠ[𝓝 p] id := by filter_upwards [isOpen_ball.mem_nhds hps] with x hx using (hS 0 x hx).trans (h0 x hx)
    have h5 : (fderiv ℂ f p).comp (fderiv ℂ (h 1) p) = ContinuousLinearMap.id ℂ E := (h3.congr_of_eventuallyEq h4.symm).unique (hasFDerivAt_id p)
    have h6 : fderiv ℂ f p (fderiv ℂ (h 1) p v) = v := congrArg (fun T : E →L[ℂ] E => T v) h5
    exact sub_eq_zero.mp (hfi p (by rw [hfp]; exact hp) _ (by rw [map_sub, h6, hv, sub_self]))
  have e4 : 4 * (s / 4) = s := by ring
  have hmain := fixed_near (h := h) (p := p) (R := s / 4) (C := C) (δ := δ) (by positivity) hC hδ (by rw [e4]; exact min_le_right _ _) (by rw [e4]; exact h0) hpj
    (by rw [e4]; exact fun j x hx => (hsm j x hx).contDiffWithinAt) (by rw [e4]; exact hb) (by rw [e4]; exact fun x hx => ⟨hδ1 x hx, fun j => hit j x hx⟩) hL hv0
  have hcl : ({x | f x = x} \ {p})ᶜ ∈ 𝓝 p := (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨x, ⟨hxU, hxs⟩, hxp, hx1⟩ := hmain _ (inter_mem hcl (ball_mem_nhds p hs))
  refine hxU ⟨?_, hxp⟩
  have := hS 0 x hxs
  rw [zero_add, hx1, h0 x hxs] at this
  exact this

end MilnorFibres.InverseBranches
end

#print axioms MilnorFibres.InverseBranches.simple_of_finite
