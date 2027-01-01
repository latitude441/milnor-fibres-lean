/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DerivZeroOfIm
public import Library.MilnorTools.PhiDp
public import Library.MilnorTools.HasHeightOfHt

@[expose] public section

/-!
# Primitives on the upper half plane, and continuation across a real point

HAND PROOF. (1) `UH_prim`: the upper half plane is the increasing union of the balls with centre `(N+2)i` and radius `N + 2`. A holomorphic function has a primitive on each ball. Normalise each primitive to 0 at the point `i`. Then they agree on the smaller ball, and together they give a primitive on the half plane.
(2) `UH_near`: a ball with a real centre meets the half plane in a set that is not empty, open and convex. (3) `reg_ext`: let `A` and `a` be holomorphic on a ball at the real point `t` and real on the real axis, let `A` have no zero, and let `γ₀² = A` on the upper half of the ball. The function `A` has a holomorphic square root on the ball.
On the connected upper half it is `γ₀` or `-γ₀`, so with the correct sign it is a square root `γ` that continues `γ₀`. Let `W` be the primitive of `γ a` on the ball that agrees with the given primitive `U` at one point of the upper half; so it agrees with `U` on the upper half. (4) The function `z ↦ conj γ(conj z)` is also a square root of `A`, so it is `γ` or `-γ`.
At `t` it is `γ` if `A(t) > 0` and `-γ` if `A(t) < 0`. So conjugation changes `W` by the reflection in a horizontal line in the first case and in a vertical line in the second case.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

/-- the upper half plane -/
def UH : Set ℂ := {p | 0 < p.im}

/-- primitives on the upper half plane -/
theorem UH_prim {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F UH) : ∃ U : ℂ → ℂ, ∀ p ∈ UH, HasDerivAt U (F p) p := by
  let c : ℕ → ℂ := fun N => ((N + 2 : ℝ) : ℂ) * Complex.I
  have hB : ∀ N, ball (c N) (N + 2) ⊆ UH := fun N p hp => by
    rw [mem_ball, dist_eq_norm] at hp
    have h1 := (Complex.abs_im_le_norm (p - c N)).trans_lt hp
    have h2 : (c N).im = N + 2 := by simp [c]
    rw [Complex.sub_im, h2, abs_lt] at h1
    show 0 < p.im; linarith
  have hmono : ∀ N M : ℕ, N ≤ M → ball (c N) (N + 2) ⊆ ball (c M) (M + 2) := fun N M h => by
    refine ball_subset_ball' ?_
    have h1 : (N : ℝ) ≤ M := by exact_mod_cast h
    have h2 : dist (c N) (c M) = M - N := by
      rw [dist_eq_norm]
      have : c N - c M = ((N - M : ℝ) : ℂ) * Complex.I := by simp only [c]; push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [h2]; linarith
  have hI : ∀ N, Complex.I ∈ ball (c N) (N + 2) := fun N => by
    rw [mem_ball, dist_eq_norm]
    have : Complex.I - c N = ((-(N + 1) : ℝ) : ℂ) * Complex.I := by simp only [c]; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]; linarith
  choose U h1 h2 using fun N => ((hF.mono (hB N)).isExactOn_ball).with_val_at Complex.I 0
  have heq : ∀ N M : ℕ, N ≤ M → ∀ p ∈ ball (c N) (N + 2), U M p = U N p := fun N M h => by
    have := isOpen_ball.eqOn_of_deriv_eq (convex_ball (c N) (N + 2)).isPreconnected (fun p hp => (h2 M p (hmono N M h hp)).differentiableAt.differentiableWithinAt)
      (fun p hp => (h2 N p hp).differentiableAt.differentiableWithinAt) (fun p hp => by rw [(h2 M p (hmono N M h hp)).deriv, (h2 N p hp).deriv]) (hI N) (by rw [h1, h1])
    exact this
  have hex : ∀ p ∈ UH, ∃ N : ℕ, p ∈ ball (c N) (N + 2) := fun p hp => by
    have hp' : 0 < p.im := hp
    obtain ⟨N, hN⟩ := exists_nat_gt (‖p‖ ^ 2 / p.im)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hp'] at hN
    rw [mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have h3 : ‖p - c N‖ ^ 2 = ‖p‖ ^ 2 - 2 * (N + 2) * p.im + (N + 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; simp [c]; ring
    rw [h3]; nlinarith [sq_nonneg ‖p‖]
  choose! N hN using hex
  refine ⟨fun p => U (N p) p, fun p hp => (h2 (N p) p (hN p hp)).congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (hN p hp)] with q hq
  have hqU := hB _ hq
  rcases le_total (N p) (N q) with h | h
  · exact heq _ _ h q hq
  · exact (heq _ _ h q (hN q hqU)).symm

/-- `Loc` under conjugation -/
theorem Loc.conj' {f : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} (H : Loc f h p) (hf : ∀ q, f (conj q) = conj (f q)) : Loc f (fun q => h (conj q)) (conj p) := by
  obtain ⟨w, hw, hq⟩ := H
  have hc : Tendsto (fun q : ℂ => conj q) (𝓝 (conj p)) (𝓝 p) := by
    have := Complex.continuous_conj.tendsto (conj p); rwa [Complex.conj_conj] at this
  refine ⟨fun q => conj (w (conj q)), ?_, ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hc.eventually hw.eventually_analyticAt] with q h1
    have := h1.differentiableAt.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableAt
  · filter_upwards [hc.eventually hq, hc.eventually hw.eventually_analyticAt] with q h1 h2
    have h3 := h2.differentiableAt.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at h3
    refine ⟨by rw [h1.1, Complex.conj_im, abs_neg], ?_⟩
    have h4 : deriv (fun q => conj (w (conj q))) q = conj (deriv w (conj q)) := h3.deriv
    rw [h4, ← map_pow, h1.2, hf, Complex.conj_conj]

/-- the points of the upper half plane near a real point -/
theorem UH_near (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : (ball (t : ℂ) ρ ∩ UH).Nonempty ∧ IsOpen (ball (t : ℂ) ρ ∩ UH) ∧ IsPreconnected (ball (t : ℂ) ρ ∩ UH) := by
  refine ⟨⟨t + ((ρ / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩, isOpen_ball.inter (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im), ((convex_ball _ _).inter (show Convex ℝ UH from convex_halfSpace_im_gt 0)).isPreconnected⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  · show 0 < (t + ((ρ / 2 : ℝ) : ℂ) * Complex.I).im
    simp; exact hρ

theorem UH_bot (t : ℝ) : (𝓝[UH] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq, hq2⟩ := (UH_near t hε).1
  exact ⟨q, hq2, by rw [dist_comm]; exact hq⟩

/-- **Local continuation over a regular real point.** `f = A a²`, `A(t)` real and not zero; `U' = γ₀ a` with `γ₀² = A` on the upper side. -/
theorem reg_ext {A a γ₀ U : ℂ → ℂ} {t : ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hA : DifferentiableOn ℂ A (ball (t : ℂ) ρ)) (hA0 : ∀ p ∈ ball (t : ℂ) ρ, A p ≠ 0)
    (ha : DifferentiableOn ℂ a (ball (t : ℂ) ρ)) (hAc : ∀ q, A (conj q) = conj (A q)) (hac : ∀ q, a (conj q) = conj (a q))
    (hγ : ContinuousOn γ₀ UH) (hγ2 : ∀ p ∈ ball (t : ℂ) ρ ∩ UH, γ₀ p ^ 2 = A p) (hU : ∀ p ∈ UH, HasDerivAt U (γ₀ p * a p) p) :
    ∃ W γ : ℂ → ℂ, DifferentiableOn ℂ W (ball (t : ℂ) ρ) ∧ ContinuousOn γ (ball (t : ℂ) ρ) ∧ (∀ p ∈ ball (t : ℂ) ρ, HasDerivAt W (γ p * a p) p ∧ γ p ^ 2 = A p) ∧ (∀ p ∈ ball (t : ℂ) ρ ∩ UH, W p = U p ∧ γ p = γ₀ p) ∧
      (0 < (A t).re → (∀ p ∈ ball (t : ℂ) ρ, W (conj p) = conj (W p) + 2 * (W t).im * Complex.I) ∧ ∀ p ∈ ball (t : ℂ) ρ, γ (conj p) = conj (γ p)) ∧
      ((A t).re < 0 → (∀ p ∈ ball (t : ℂ) ρ, W (conj p) = -conj (W p) + 2 * (W t).re) ∧ ∀ p ∈ ball (t : ℂ) ρ, γ (conj p) = -conj (γ p)) := by
  have htB : (t : ℂ) ∈ ball (t : ℂ) ρ := mem_ball_self hρ
  have hcB : ∀ p ∈ ball (t : ℂ) ρ, conj p ∈ ball (t : ℂ) ρ := fun p hp => by
    rw [mem_ball, dist_eq_norm] at hp ⊢
    rwa [← Complex.conj_ofReal t, ← map_sub, RCLike.norm_conj]
  obtain ⟨B, hB, hB2⟩ := exists_sqrt_ball hA hA0
  obtain ⟨hne, hop, hpre⟩ := UH_near t hρ
  have hB0 : ∀ p ∈ ball (t : ℂ) ρ, B p ≠ 0 := fun p hp h => hA0 p hp (by rw [← hB2 p hp, h]; ring)
  obtain ⟨γ, hγd, hγs, hγe⟩ : ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball (t : ℂ) ρ) ∧ (∀ p ∈ ball (t : ℂ) ρ, γ p ^ 2 = A p) ∧ ∀ p ∈ ball (t : ℂ) ρ ∩ UH, γ p = γ₀ p := by
    rcases hpre.eq_or_eq_neg_of_sq_eq (f := γ₀) (g := B) (hγ.mono inter_subset_right) (hB.continuousOn.mono inter_subset_left) (fun p hp => by
      simp only [Pi.pow_apply]; rw [hγ2 p hp, hB2 p hp.1]) (fun {p} hp => hB0 p hp.1) with h | h
    · exact ⟨B, hB, hB2, fun p hp => (h hp).symm⟩
    · exact ⟨fun p => -B p, hB.neg, fun p hp => by rw [neg_sq]; exact hB2 p hp, fun p hp => (h hp).symm⟩
  obtain ⟨W₀, _, hW₀⟩ := (hγd.mul ha).isExactOn_ball.with_val_at (t : ℂ) 0
  obtain ⟨q₀, hq₀⟩ := hne
  have hWU : ∀ p ∈ ball (t : ℂ) ρ ∩ UH, W₀ p + (U q₀ - W₀ q₀) = U p := by
    refine hop.eqOn_of_deriv_eq hpre (fun p hp => ((hW₀ p hp.1).differentiableAt.add_const _).differentiableWithinAt) (fun p hp => (hU p hp.2).differentiableAt.differentiableWithinAt)
      (fun p hp => ?_) hq₀ (by ring)
    rw [deriv_add_const, (hW₀ p hp.1).deriv, (hU p hp.2).deriv, Pi.mul_apply, hγe p hp]
  let W : ℂ → ℂ := fun p => W₀ p + (U q₀ - W₀ q₀)
  have hW : ∀ p ∈ ball (t : ℂ) ρ, HasDerivAt W (γ p * a p) p := fun p hp => (hW₀ p hp).add_const _
  have hγc : ∀ p ∈ ball (t : ℂ) ρ, HasDerivAt (fun q => conj (γ (conj q))) (conj (deriv γ (conj p))) p := fun p hp => by
    have h1 := (hγd.differentiableAt (isOpen_ball.mem_nhds (hcB p hp))).hasDerivAt.conj_conj
    rwa [Complex.conj_conj] at h1
  have hsgn : (∀ p ∈ ball (t : ℂ) ρ, conj (γ (conj p)) = γ p) ∨ ∀ p ∈ ball (t : ℂ) ρ, conj (γ (conj p)) = -γ p := by
    rcases (convex_ball (t : ℂ) ρ).isPreconnected.eq_or_eq_neg_of_sq_eq (f := fun q => conj (γ (conj q))) (g := γ) (fun p hp => (hγc p hp).continuousAt.continuousWithinAt) hγd.continuousOn (fun p hp => by
      simp only [Pi.pow_apply]; rw [← map_pow, hγs _ (hcB p hp), hAc, Complex.conj_conj, hγs p hp]) (fun {p} hp h => hA0 p hp (by rw [← hγs p hp, h]; ring)) with h | h
    · exact Or.inl fun p hp => h hp
    · exact Or.inr fun p hp => h hp
  have hWc : ∀ p ∈ ball (t : ℂ) ρ, HasDerivAt (fun q => conj (W (conj q))) (conj (γ (conj p)) * a p) p := fun p hp => by
    have h1 := (hW _ (hcB p hp)).conj_conj
    rwa [Complex.conj_conj, map_mul, hac, Complex.conj_conj] at h1
  have hγt : γ t ^ 2 = A t := hγs _ htB
  have hAt : (A t).re = (γ t).re ^ 2 - (γ t).im ^ 2 := by rw [← hγt, sq]; simp; ring
  refine ⟨W, γ, fun p hp => (hW p hp).differentiableAt.differentiableWithinAt, hγd.continuousOn, fun p hp => ⟨hW p hp, hγs p hp⟩, fun p hp => ⟨hWU p hp, hγe p hp⟩, fun hpos => ?_, fun hneg => ?_⟩
  · have hs : ∀ p ∈ ball (t : ℂ) ρ, conj (γ (conj p)) = γ p := by
      refine hsgn.resolve_right fun h => ?_
      have h1 := h _ htB
      rw [Complex.conj_ofReal] at h1
      have h2 : (γ t).re = 0 := by have := congrArg Complex.re h1; simp at this; linarith
      rw [hAt, h2] at hpos; nlinarith [sq_nonneg (γ t).im]
    refine ⟨fun p hp => ?_, fun p hp => by rw [← hs p hp, Complex.conj_conj]⟩
    have h1 : ∀ p ∈ ball (t : ℂ) ρ, conj (W (conj p)) + 2 * (W t).im * Complex.I = W p := by
      refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected (fun p hp => ((hWc p hp).differentiableAt.add_const _).differentiableWithinAt) (fun p hp => (hW p hp).differentiableAt.differentiableWithinAt)
        (fun p hp => by rw [deriv_add_const, (hWc p hp).deriv, (hW p hp).deriv, hs p hp]) htB ?_
      rw [Complex.conj_ofReal]; apply Complex.ext <;> simp; ring
    have h2 := h1 (conj p) (hcB p hp)
    rw [Complex.conj_conj] at h2; exact h2.symm
  · have hs : ∀ p ∈ ball (t : ℂ) ρ, conj (γ (conj p)) = -γ p := by
      refine hsgn.resolve_left fun h => ?_
      have h1 := h _ htB
      rw [Complex.conj_ofReal] at h1
      have h2 : (γ t).im = 0 := by have := congrArg Complex.im h1; simp at this; linarith
      rw [hAt, h2] at hneg; nlinarith [sq_nonneg (γ t).re]
    refine ⟨fun p hp => ?_, fun p hp => by rw [← Complex.conj_conj (γ (conj p)), hs p hp, map_neg]⟩
    have h1 : ∀ p ∈ ball (t : ℂ) ρ, -conj (W (conj p)) + 2 * (W t).re = W p := by
      refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected (fun p hp => ((hWc p hp).differentiableAt.neg.add_const _).differentiableWithinAt) (fun p hp => (hW p hp).differentiableAt.differentiableWithinAt)
        (fun p hp => ?_) htB ?_
      · have := ((hWc p hp).neg.add_const (2 * ((W t).re : ℂ))).deriv
        rw [(hW p hp).deriv]; refine this.trans ?_
        rw [hs p hp]; ring
      · rw [Complex.conj_ofReal]; apply Complex.ext <;> simp; ring
    have h2 := h1 (conj p) (hcB p hp)
    rw [Complex.conj_conj] at h2; exact h2.symm

end DNPOS
