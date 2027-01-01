/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PhiAn

@[expose] public section

/-!
# Transport of real periods along a flat dual field

Here `φ` is the product of the powers of the factors of the discriminant, `κ₀` and `κ₁` are the two parts of the residue function, and a height is a function that is locally `|Im U|` for a primitive `U` of a root of the given quadratic differential.

HAND PROOF.
1. `phi_dp`. The logarithmic derivative of the product gives `φ' = 2 L φ` along the field.
2. `phi_rr`. A change of the parameter multiplies `φ` by a square `r²`. By `Pr.dg` a holomorphic root `g` of `φ` has `g' = L g`.
3. `corr`. If `Q' = r κ₁ - κ₀ - L Q` on the open set `K`, then `(w + g Q)' = g r κ₁` for a primitive `w` of `g κ₀`. So `|Im (w + g Q)|` is locally a height for `φ r² κ₁²`. It does not depend on the choice of `(w, g)`, because two choices differ by the sign and a real constant.
4. `transport`. Take for `Q` the function `N` of `NN_deriv`. Step 3 gives a height on `K` for the end of the segment. Near each point `±ζ_k(1)` there is a model height (`zero_mod`; `m` is odd). On the ring `R/2 < |p - ζ'| < R`, which lies in `K`, the lemma `fill` identifies the two heights. The discs are at distance at least `3R` and cover the points outside `K`, so the parts give one height on the whole plane. Thus the periods stay real along the segment.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem phi_dp (m : ℕ) {z : Fin n → ℂ} {p : ℂ} (hp : p ≠ 0) (h : ∀ k, p ^ 2 ≠ z k ^ 2) : HasDerivAt (phi m z) (phi m z p * (2 * LL m z p)) p := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (fun p : ℂ => (p ^ 2 - z k ^ 2) ^ m) ((p ^ 2 - z k ^ 2) ^ m * (m * (2 * p / (p ^ 2 - z k ^ 2)))) p := by
    intro k _
    have h2 := sub_ne_zero.2 (h k)
    refine pow_log (f := fun p : ℂ => p ^ 2 - z k ^ 2) ?_ m
    refine (((hasDerivAt_id p).fun_pow 2).sub_const (z k ^ 2)).congr_deriv ?_
    simp only [id]; field_simp; simp; ring
  have h3 : HasDerivAt (fun p : ℂ => p ^ (2 * m)) (p ^ (2 * m) * ((2 * m : ℕ) * (1 / p))) p :=
    pow_log (f := fun p : ℂ => p) ((hasDerivAt_id p).congr_deriv (by field_simp)) (2 * m)
  have h4 := pow_ne_zero (2 * m) hp
  refine ((prod_log _ h1).div h3 h4).congr_deriv ?_
  have h6 : 2 * LL m z p = -(2 * (m / p)) + ∑ k, (m : ℂ) * (2 * p / (p ^ 2 - z k ^ 2)) := by
    unfold LL; rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  rw [h6]; unfold phi
  generalize ∑ k, (m : ℂ) * (2 * p / (p ^ 2 - z k ^ 2)) = S
  field_simp
  push_cast; ring

theorem phi_rr (m : ℕ) {z z' : Fin n → ℂ} {p : ℂ} (h : ∀ k, p ^ 2 - z k ^ 2 ≠ 0) : phi m z' p = phi m z p * rr m z z' p ^ 2 := by
  rw [rr_sq]; unfold phi
  rw [div_mul_eq_mul_div, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_pow, mul_div_cancel₀ _ (h k)]

theorem Pr.dg {m : ℕ} {z : Fin n → ℂ} {k : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} {w g : ℂ → ℂ} (H : Pr (phi m z) k h p w g) (hp : p ≠ 0) (h0 : ∀ k, p ^ 2 ≠ z k ^ 2) :
    HasDerivAt g (g p * LL m z p) p := by
  have h1 := H.hg.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun q => g q ^ 2) (2 * g p * deriv g p) p := by simpa using h1.fun_pow 2
  have h3 : (fun q => g q ^ 2) =ᶠ[𝓝 p] phi m z := H.ev.mono fun q hq => hq.2.2
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (phi_dp m hp h0)
  have h5 : g p ^ 2 = phi m z p := H.ev.self_of_nhds.2.2
  have h6 : g p ≠ 0 := fun h => phi_ne (m := m) hp h0 (by rw [← h5, h]; simp)
  refine h1.congr_deriv ?_
  rw [← h5] at h4
  have h7 : 2 * g p * (deriv g p - g p * LL m z p) = 0 := by linear_combination h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (mul_ne_zero two_ne_zero h6))

/-- **Correcting a height by an exact term.** `Q` is a function on `K` with `Q' = ρ κ₁ - κ₀ - L Q`; then `|Im (w + g Q)|` is a height for `(f ρ²) κ₁²`. -/
theorem corr {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℂ} (hz : Sp R z) (hl : l ≠ 0) {h : ℂ → ℝ} (H : HVh m z l h) {K : Set ℂ} (hK : IsOpen K)
    (hK0 : ∀ p ∈ K, p ≠ 0 ∧ ∀ k, p ^ 2 ≠ z k ^ 2) {Q ρ κ : ℂ → ℂ} (hQ : ∀ p ∈ K, HasDerivAt Q (ρ p * κ p - kk m z l p - LL m z p * Q p) p) :
    ∃ h' : ℂ → ℝ, (∀ p, 0 ≤ h' p) ∧ (∀ p ∈ K, Loc (fun p => phi m z p * ρ p ^ 2 * κ p ^ 2) h' p) ∧
      ∀ p ∈ K, ∃ w g, Pr (phi m z) (kk m z l) h p w g ∧ ∀ᶠ q in 𝓝 p, h' q = |(w q + g q * Q q).im| := by
  have key : ∀ p ∈ K, ∃ w g, Pr (phi m z) (kk m z l) h p w g := fun p hp => H.pr (hK0 p hp).1 (hK0 p hp).2
  choose! w g hwg using key
  have loc : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, |(w q q + g q q * Q q).im| = |(w p q + g p q * Q q).im| := by
    intro p hp
    filter_upwards [hK.mem_nhds hp, (hwg p hp).nhds] with q h1 h2
    exact ((hwg q h1).indep h2 (nondeg hm hR hz hl q) Q).self_of_nhds
  refine ⟨fun p => |(w p p + g p p * Q p).im|, fun p => abs_nonneg _, fun p hp => ?_, fun p hp => ⟨w p, g p, hwg p hp, loc p hp⟩⟩
  have hQa : AnalyticAt ℂ Q p := DifferentiableOn.analyticAt (s := K) (fun q hq => (hQ q hq).differentiableAt.differentiableWithinAt) (hK.mem_nhds hp)
  refine ⟨fun q => w p q + g p q * Q q, (hwg p hp).hw.add ((hwg p hp).hg.mul hQa), ?_⟩
  filter_upwards [loc p hp, hK.mem_nhds hp, (hwg p hp).nhds] with q h1 h2 h3
  refine ⟨h1, ?_⟩
  have h4 := (h3.hw.differentiableAt.hasDerivAt.add ((h3.dg (hK0 q h2).1 (hK0 q h2).2).mul (hQ q h2))).deriv
  have h5 : deriv (fun q => w p q + g p q * Q q) q = deriv (w p) q + (g p q * LL m z q * Q q + g p q * (ρ q * κ q - kk m z l q - LL m z q * Q q)) := h4
  rw [h5, h3.ev.self_of_nhds.2.1, ← h3.ev.self_of_nhds.2.2]; ring

/-- **Transport of real periods along a flat dual field.** -/
theorem transport {m : ℕ} (hm : Odd m) {r R : ℝ} (hr : 0 < r) (hR : R = r ^ 2) {ζ l : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} (H : Seg m ζ l ξ)
    (hs0 : Sp R (ζ 0)) (hs1 : Sp R (ζ 1)) {K : Set ℂ} (hK : IsOpen K) (hG : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, Good (ζ 0) (ζ t) p)
    (hA : ∀ ζ' k, ζ' ^ 2 = ζ 1 k ^ 2 → ∀ p, R / 2 < ‖p - ζ'‖ → ‖p - ζ'‖ < R → p ∈ K)
    (hC : ∀ p, p ≠ 0 → p ∉ K → ∃ ζ' k, ζ' ^ 2 = ζ 1 k ^ 2 ∧ ‖p - ζ'‖ ≤ R / 2)
    (hl0 : l 0 ≠ 0) (hl1 : l 1 ≠ 0) (h0 : HV m (ζ 0) (l 0)) : HV m (ζ 1) (l 1) := by
  classical
  have hR0 : 0 < R := by rw [hR]; positivity
  have hm1 : 1 ≤ m := hm.pos
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  obtain ⟨h, hh⟩ := h0
  obtain ⟨h', hn', hloc', -⟩ := corr hm1 hR0 hs0 hl0 hh hK (fun p hp => ⟨(hG p hp 0 i0).1, fun k => sub_ne_zero.1 ((hG p hp 0 i0).ne k)⟩)
    (Q := NN m ζ l ξ) (ρ := rr m (ζ 0) (ζ 1)) (κ := kk m (ζ 1) (l 1)) (fun p hp => NN_deriv H hK hG hp)
  let F : ℂ → ℂ := fun p => phi m (ζ 1) p * kk m (ζ 1) (l 1) p ^ 2
  have hlocF : ∀ p ∈ K, Loc F h' p := fun p hp => (hloc' p hp).congr (by
    filter_upwards [hK.mem_nhds hp] with q hq
    simp only [F]; rw [phi_rr m (z := ζ 0) (z' := ζ 1) (hG q hq 0 i0).ne]) (Eventually.of_forall fun _ => rfl)
  have hmod : ∀ ζ', (∃ k, ζ' ^ 2 = ζ 1 k ^ 2) → ∃ Ω, Mod F ζ' r Ω := by
    rintro ζ' ⟨k, hk⟩
    obtain ⟨s, hs, rfl⟩ := sgn_of_sq hk
    exact zero_mod hm hr hR hs1 (l 1) hs k
  choose! Ω hΩ using hmod
  have hsep : ∀ a b, (∃ k, a ^ 2 = ζ 1 k ^ 2) → (∃ k, b ^ 2 = ζ 1 k ^ 2) → a = b ∨ 3 * R ≤ ‖a - b‖ := by
    rintro a b ⟨k, hk⟩ ⟨j, hj⟩
    obtain ⟨s, hs, rfl⟩ := sgn_of_sq hk
    obtain ⟨t, ht, rfl⟩ := sgn_of_sq hj
    exact hs1.pair hR0 hs ht k j
  have hdisc : ∀ a, (∃ k, a ^ 2 = ζ 1 k ^ 2) → ∀ p, ‖p - a‖ < R → p ≠ a → p ≠ 0 ∧ ∀ j, p ^ 2 ≠ ζ 1 j ^ 2 := by
    rintro a ⟨k, hk⟩ p hp hpa
    obtain ⟨s, hs, rfl⟩ := sgn_of_sq hk
    obtain ⟨h1, _, _, h2⟩ := hs1.disc hR0 hs k hp
    exact ⟨h1, h2 hpa⟩
  let near : ℂ → ℂ → Prop := fun p a => (∃ k, a ^ 2 = ζ 1 k ^ 2) ∧ ‖p - a‖ ≤ R / 2
  let h1 : ℂ → ℝ := fun p => if hp : ∃ a, near p a then hl hp.choose (Ω hp.choose) p else h' p
  have hD : ∀ a, (∃ k, a ^ 2 = ζ 1 k ^ 2) → ∀ p, ‖p - a‖ < R → h1 p = hl a (Ω a) p := by
    intro a ha p hp
    by_cases hp1 : ∃ b, near p b
    · have h2 := hp1.choose_spec
      have h3 : hp1.choose = a := by
        rcases hsep _ a h2.1 ha with h3 | h3
        · exact h3
        · exfalso
          have h4 : ‖hp1.choose - a‖ ≤ ‖p - hp1.choose‖ + ‖p - a‖ := by
            rw [show hp1.choose - a = (p - a) - (p - hp1.choose) by ring]
            linarith [norm_sub_le (p - a) (p - hp1.choose)]
          linarith [h2.2]
      simp only [h1, hp1, dite_true]
      rw [h3]
    · simp only [h1, hp1, dite_false]
      have h2 : R / 2 < ‖p - a‖ := by by_contra h3; exact hp1 ⟨a, ha, not_lt.1 h3⟩
      have hρ : Real.sqrt (R / 2) ^ 2 = R / 2 := Real.sq_sqrt (by positivity)
      refine fill (Real.sqrt_nonneg (R / 2)) ?_ (hΩ a ha) (h := h') (fun q h3 h4 => hlocF q ?_) (fun q h3 h4 => nondeg hm1 hR0 hs1 hl1 q) p (by rw [hρ]; exact h2) (by rw [← hR]; exact hp)
      · rw [Real.sqrt_lt' hr, ← hR]; linarith
      · obtain ⟨k, hk⟩ := ha
        exact hA a k hk q (by rwa [hρ] at h3) (by rwa [← hR] at h4)
  have hO : ∀ p, p ≠ 0 → (∀ a, (∃ k, a ^ 2 = ζ 1 k ^ 2) → R ≤ ‖p - a‖) → p ∈ K ∧ ∀ᶠ q in 𝓝 p, h1 q = h' q := by
    intro p hp h2
    constructor
    · by_contra h3
      obtain ⟨a, k, h4, h5⟩ := hC p hp h3
      linarith [h2 a ⟨k, h4⟩]
    · filter_upwards [ball_mem_nhds p (by positivity : 0 < R / 2)] with q hq
      rw [mem_ball, dist_eq_norm] at hq
      have h3 : ¬ ∃ a, near q a := by
        rintro ⟨a, h4, h5⟩
        have h6 := h2 a h4
        have h7 : ‖p - a‖ ≤ ‖q - a‖ + ‖q - p‖ := by
          rw [show p - a = (q - a) - (q - p) by ring]; exact norm_sub_le _ _
        linarith
      simp only [h1, h3, dite_false]
  have hloc1 : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ ζ 1 k ^ 2) → Loc F h1 p := by
    intro p hp h2
    by_cases h3 : ∀ a, (∃ k, a ^ 2 = ζ 1 k ^ 2) → R ≤ ‖p - a‖
    · obtain ⟨h4, h5⟩ := hO p hp h3
      exact (hlocF p h4).congr (Eventually.of_forall fun _ => rfl) h5
    · push Not at h3
      obtain ⟨a, ha, h4⟩ := h3
      have h5 : p ≠ a := by rintro rfl; obtain ⟨k, hk⟩ := ha; exact h2 k hk
      refine (hl_loc hr (hΩ a ha) (by rw [mem_ball, dist_eq_norm, ← hR]; exact h4) h5).congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact h4 : p ∈ ball a R)] with q hq
      exact hD a ha q (by rwa [mem_ball, dist_eq_norm] at hq)
  refine ⟨h1, fun p hp => ?_, fun p => ?_, fun p k hk => ?_, hloc1⟩
  · by_cases h2 : ∀ k, p ^ 2 ≠ ζ 1 k ^ 2
    · exact (hloc1 p hp h2).cont
    · push Not at h2
      refine (hl_cont hr (hΩ p h2)).congr ?_
      filter_upwards [ball_mem_nhds p hR0] with q hq
      exact (hD p h2 q (by rwa [mem_ball, dist_eq_norm] at hq)).symm
  · simp only [h1]; split_ifs
    · exact abs_nonneg _
    · exact hn' p
  · rw [hD p ⟨k, hk⟩ p (by simpa using hR0)]; exact hl_zero hr (hΩ p ⟨k, hk⟩)

end DNPOS
