/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HVOfC
public import Library.MilnorTools.ParamDeriv
public import Library.MilnorTools.SmallEx

@[expose] public section

/-!
# The difference of two boundary values is constant along a dual flat field

HAND PROOF. Let `g` be the explicit square root of `φ` on the upper half plane.
1. `gg_ne`, `gg_dp`: `g² = φ` has no zero there, so the derivative of `g² = φ` gives the logarithmic derivative of `g`.
2. `loc_const`: let `ζ(t)` be a segment near `z₀` and `λ(t)` a solution of the dual flat system along it. Let `t₁`, `t₂` be positive regular real points of `z₀`. Take `K` as the union of two vertical strips over `t₁` and `t₂` and the half plane `Im p > 1`. If the segment is near `z₀`, then `p²` stays away from the squares of the coordinates for all `p` in `K` and all times.
3. On `K` there is the correction term `N(p)`, an integral over the time (`NN_deriv`). The derivative of `g_0 N` is the difference `g_1 k_1 - g_0 k_0` of the two integrands. This uses `g_1 = g_0 r` with `r` a product of quotients of square roots: the two sides have the same square, depend continuously on the time and agree at the time `0`.
4. So `U₁ - U₀ - θ g_0 N` has the derivative `0` on the part of `K` in the upper half plane. This set is open and connected, so `U₁ - U₀ = C + θ g_0 N` with one constant `C`.
5. At the real points `t₁` and `t₂` the values of `θ g_0` and `N` are real: the first because `ς φ > 0` there, the second because all factors under the integral are real (`half_real`). So the boundary value of `Im(U₁ - U₀)` is `Im C` at both points, and the difference of the two boundary values is the same for `U₁` and `U₀`.

FIDELITY. This is a support file and states no printed result.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

theorem gg_ne (m : ℕ) (z : Fin n → ℝ) {p : ℂ} (hp : p ∈ UH) : gg m z p ≠ 0 := fun h =>
  phi_ne (m := m) (UH_ne hp) (UH_reg hp z) (by rw [← gg_sq, h]; ring)

theorem gg_dp (m : ℕ) (z : Fin n → ℝ) {p : ℂ} (hp : p ∈ UH) : HasDerivAt (gg m z) (gg m z p * LL m (Zc z) p) p := by
  have h1 := ((gg_diff m z).differentiableAt ((show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)).hasDerivAt
  have h2 := h1.fun_pow 2
  have h3 : HasDerivAt (fun p => gg m z p ^ 2) (phi m (Zc z) p * (2 * LL m (Zc z) p)) p := by
    refine (phi_dp m (UH_ne hp) (UH_reg hp z)).congr_of_eventuallyEq (Eventually.of_forall fun q => gg_sq m z q)
  have h4 := h2.unique h3
  rw [← gg_sq] at h4
  have h5 := gg_ne m z hp
  refine h1.congr_deriv ?_
  have h6 : (2 * gg m z p) ≠ 0 := mul_ne_zero two_ne_zero h5
  refine mul_left_cancel₀ h6 ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at h4
  linear_combination h4

theorem half_real {w : ℂ} (hw : w ∈ Complex.slitPlane) (hc : conj w = w) : conj (w ^ (1 / 2 : ℂ)) = w ^ (1 / 2 : ℂ) := by
  have h := Complex.cpow_conj w (1 / 2 : ℂ) (Complex.slitPlane_arg_ne_pi hw)
  rw [hc] at h
  rw [show conj (1 / 2 : ℂ) = 1 / 2 by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]] at h
  exact h.symm

set_option maxHeartbeats 1600000 in
/-- **The difference of two boundary values is carried along by the dual flat fields.** -/
theorem loc_const {m : ℕ} {z₀ : Fin n → ℝ} {t₁ t₂ : ℝ} {ς : ℝ} (h1 : PP m z₀ ς t₁) (h2 : PP m z₀ ς t₂) : ∃ η > 0, ∀ (ζ lam : ℝ → Fin n → ℝ) (ξ : Fin n → ℝ) (θ : ℂ),
    Seg m (fun t => Zc (ζ t)) (fun t => Zc (lam t)) (Zc ξ) → (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, |ζ t k ^ 2 - z₀ k ^ 2| < η) → ∀ U₀ U₁, PD m (ζ 0) (lam 0) θ ς U₀ → PD m (ζ 1) (lam 1) θ ς U₁ →
    PP m (ζ 0) ς t₁ → PP m (ζ 0) ς t₂ → PP m (ζ 1) ς t₁ → PP m (ζ 1) ς t₂ → VV U₁ t₁ - VV U₁ t₂ = VV U₀ t₁ - VV U₀ t₂ := by
  classical
  have hstrip : ∀ t : ℝ, PP m z₀ ς t → ∃ ρ > 0, ∃ c > 0, ∀ x : ℝ, |x - t| < ρ → x ≠ 0 ∧ ∀ k, c < |x ^ 2 - z₀ k ^ 2| := by
    intro t ht
    have h3 : ∀ k, 0 < |t ^ 2 - z₀ k ^ 2| := fun k => abs_pos.2 fun h => ht.rg k (by simp only [Zc]; exact_mod_cast sub_eq_zero.1 h)
    obtain ⟨c, hc, h4⟩ := small_ex h3
    have h5 : ∀ᶠ x : ℝ in 𝓝 t, x ≠ 0 ∧ ∀ k, c / 2 < |x ^ 2 - z₀ k ^ 2| := by
      refine (isOpen_ne.eventually_mem ht.ne).and (eventually_all.2 fun k => ?_)
      exact (by fun_prop : ContinuousAt (fun x : ℝ => |x ^ 2 - z₀ k ^ 2|) t).eventually (lt_mem_nhds (by linarith [h4 k]))
    obtain ⟨ρ, hρ, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    exact ⟨ρ, hρ, c / 2, by positivity, fun x hx => h6 x hx⟩
  obtain ⟨ρ₁, hρ₁, c₁, hc₁, hs₁⟩ := hstrip t₁ h1
  obtain ⟨ρ₂, hρ₂, c₂, hc₂, hs₂⟩ := hstrip t₂ h2
  set c := min 1 (min c₁ c₂) with hc
  have hc0 : 0 < c := by positivity
  let K₁ : Set ℂ := {p | |p.re - t₁| < ρ₁}
  let K₂ : Set ℂ := {p | |p.re - t₂| < ρ₂}
  let K₃ : Set ℂ := {p | 1 < p.im}
  let K : Set ℂ := K₁ ∪ K₂ ∪ K₃
  have hcvx : ∀ (t ρ : ℝ), Convex ℝ {p : ℂ | |p.re - t| < ρ} := fun t ρ => by
    have : {p : ℂ | |p.re - t| < ρ} = {p : ℂ | t - ρ < p.re} ∩ {p : ℂ | p.re < t + ρ} := by
      ext p; simp only [mem_ofPred_eq, mem_inter_iff, abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this]; exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hop : ∀ (t ρ : ℝ), IsOpen {p : ℂ | |p.re - t| < ρ} := fun t ρ => isOpen_lt (by fun_prop) continuous_const
  have hKo : IsOpen K := ((hop _ _).union (hop _ _)).union (isOpen_lt continuous_const Complex.continuous_im)
  have hlow : ∀ p ∈ K, p ≠ 0 ∧ ∀ k, c ≤ ‖p ^ 2 - (z₀ k : ℂ) ^ 2‖ := by
    have hprod : ∀ (p : ℂ) (a : ℝ), |p.re ^ 2 - a ^ 2| ≤ ‖p ^ 2 - (a : ℂ) ^ 2‖ := fun p a => by
      rw [show p ^ 2 - (a : ℂ) ^ 2 = (p - a) * (p + a) by ring, norm_mul, show p.re ^ 2 - a ^ 2 = (p.re - a) * (p.re + a) by ring, abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
      · have := Complex.abs_re_le_norm (p - a); simpa using this
      · have := Complex.abs_re_le_norm (p + a); simpa using this
    rintro p ((hp | hp) | hp)
    · obtain ⟨h3, h4⟩ := hs₁ p.re hp
      exact ⟨fun h => h3 (by rw [h]; rfl), fun k => (((min_le_right _ _).trans (min_le_left _ _)).trans (h4 k).le).trans (hprod p _)⟩
    · obtain ⟨h3, h4⟩ := hs₂ p.re hp
      exact ⟨fun h => h3 (by rw [h]; rfl), fun k => (((min_le_right _ _).trans (min_le_right _ _)).trans (h4 k).le).trans (hprod p _)⟩
    · have hp' : 1 < p.im := hp
      refine ⟨fun h => by rw [h] at hp'; simp at hp'; linarith, fun k => (min_le_left _ _).trans ?_⟩
      rw [show p ^ 2 - (z₀ k : ℂ) ^ 2 = (p - z₀ k) * (p + z₀ k) by ring, norm_mul]
      have h5 : 1 ≤ ‖p - z₀ k‖ := by have := Complex.abs_im_le_norm (p - z₀ k); simp at this; exact hp'.le.trans ((le_abs_self _).trans this)
      have h6 : 1 ≤ ‖p + z₀ k‖ := by have := Complex.abs_im_le_norm (p + z₀ k); simp at this; exact hp'.le.trans ((le_abs_self _).trans this)
      nlinarith
  refine ⟨c / 4, by positivity, fun ζ lam ξ θ Hs hζ U₀ U₁ H₀ H₁ p₁ p₂ q₁ q₂ => ?_⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have cn : ∀ a b : ℝ, ‖(a : ℂ) ^ 2 - (b : ℂ) ^ 2‖ = |a ^ 2 - b ^ 2| := fun a b => by rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  have hG : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, Good (Zc (ζ 0)) (Zc (ζ t)) p := fun p hp t ht => by
    obtain ⟨h3, h4⟩ := hlow p hp
    refine ⟨h3, fun k => ?_⟩
    have h5 := hζ t ht k; have h6 := hζ 0 i0 k
    have h7 : ‖Zc (ζ t) k ^ 2 - Zc (ζ 0) k ^ 2‖ < c / 2 := by
      simp only [Zc]; rw [cn]
      have := abs_sub (ζ t k ^ 2 - z₀ k ^ 2) (ζ 0 k ^ 2 - z₀ k ^ 2)
      rw [sub_sub_sub_cancel_right] at this; linarith
    have h8 := norm_sub_norm_le (p ^ 2 - (z₀ k : ℂ) ^ 2) ((ζ 0 k : ℂ) ^ 2 - (z₀ k : ℂ) ^ 2)
    rw [cn, sub_sub_sub_cancel_right] at h8
    simp only [Zc] at h7 ⊢
    linarith [h4 k]
  have hN := fun p (hp : p ∈ K) => NN_deriv Hs hKo hG hp
  let N := NN m (fun t => Zc (ζ t)) (fun t => Zc (lam t)) (Zc ξ)
  have hgr : ∀ p ∈ K ∩ UH, gg m (ζ 1) p = gg m (ζ 0) p * rr m (Zc (ζ 0)) (Zc (ζ 1)) p := by
    rintro p ⟨hpK, hpU⟩
    have hζc : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt (fun t => (ζ t k : ℂ)) t := fun k t ht => (Hs.dz t ht k).continuousAt
    have hc1 : ContinuousOn (fun t => gg m (ζ t) p) (Icc 0 1) := fun t ht => by
      have h3 : ∀ k, ContinuousAt (fun t => (p - ζ t k) ^ (1 / 2 : ℂ) * (p + ζ t k) ^ (1 / 2 : ℂ)) t := fun k => by
        have h4 := UH_slit hpU (ζ t k)
        have h5 := UH_slit hpU (-(ζ t k))
        rw [Complex.ofReal_neg, ← sub_eq_add_neg] at h5
        exact ((continuousAt_const.sub (hζc k t ht)).cpow continuousAt_const h5).mul ((continuousAt_const.add (hζc k t ht)).cpow continuousAt_const h4)
      exact (((tendsto_finsetProd _ fun k _ => h3 k).div_const p).pow m).mono_left nhdsWithin_le_nhds
    have hc2 : ContinuousOn (fun t => gg m (ζ 0) p * rr m (Zc (ζ 0)) (Zc (ζ t)) p) (Icc 0 1) := fun t ht => by
      have h3 : ContinuousAt (fun t => rr m (Zc (ζ 0)) (Zc (ζ t)) p) t := by
        unfold rr
        have h4 : ∀ k, ContinuousAt (fun t => (((p ^ 2 - Zc (ζ t) k ^ 2) / (p ^ 2 - Zc (ζ 0) k ^ 2)) ^ (1 / 2 : ℂ)) ^ m) t := fun k => by
          have h5 : ContinuousAt (fun t => (p ^ 2 - Zc (ζ t) k ^ 2) / (p ^ 2 - Zc (ζ 0) k ^ 2)) t := (continuousAt_const.sub ((hζc k t ht).pow 2)).div_const _
          exact (h5.cpow continuousAt_const ((hG p hpK t ht).slit k)).pow m
        exact tendsto_finsetProd _ fun k _ => h4 k
      exact (continuousAt_const.mul h3).continuousWithinAt
    have hreg0 : ∀ k, p ^ 2 - Zc (ζ 0) k ^ 2 ≠ 0 := fun k => sub_ne_zero.2 (UH_reg hpU _ k)
    have hsq : EqOn ((fun t => gg m (ζ t) p) ^ 2) ((fun t => gg m (ζ 0) p * rr m (Zc (ζ 0)) (Zc (ζ t)) p) ^ 2) (Icc 0 1) := fun t _ => by
      simp only [Pi.pow_apply]; rw [mul_pow, gg_sq, gg_sq]; exact phi_rr m hreg0
    have hne : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → gg m (ζ 0) p * rr m (Zc (ζ 0)) (Zc (ζ t)) p ≠ 0 := fun {t} ht h => by
      have := hsq ht; simp only [Pi.pow_apply] at this; rw [h] at this
      exact gg_ne m (ζ t) hpU (by simpa using this)
    rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq hc1 hc2 hsq hne with h | h
    · exact h i1
    · exfalso
      have h3 : gg m (ζ 0) p = -(gg m (ζ 0) p * rr m (Zc (ζ 0)) (Zc (ζ 0)) p) := h i0
      rw [rr_self m hreg0, mul_one] at h3
      have h4 : gg m (ζ 0) p = 0 := by linear_combination (1 / 2 : ℂ) * h3
      exact gg_ne m (ζ 0) hpU h4
  have hD : ∀ p ∈ K ∩ UH, HasDerivAt (fun p => U₁ p - U₀ p - θ * (gg m (ζ 0) p * N p)) 0 p := by
    rintro p ⟨hpK, hpU⟩
    refine (((H₁.dU p hpU).sub (H₀.dU p hpU)).sub (((gg_dp m (ζ 0) hpU).mul (hN p hpK)).const_mul θ)).congr_deriv ?_
    rw [hgr p ⟨hpK, hpU⟩]; ring
  have hpre : IsPreconnected (K ∩ UH) := by
    have e : K ∩ UH = (K₃ ∪ (K₁ ∩ UH)) ∪ (K₂ ∩ UH) := by
      ext p; simp only [K, K₃, UH, mem_inter_iff, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨(h | h) | h, h'⟩ <;> tauto
      · rintro ((h | h) | h)
        · exact ⟨Or.inr h, by linarith⟩
        · exact ⟨Or.inl (Or.inl h.1), h.2⟩
        · exact ⟨Or.inl (Or.inr h.1), h.2⟩
    have hK₃ : Convex ℝ K₃ := convex_halfSpace_im_gt 1
    have hpt : ∀ t : ℝ, ∀ ρ > 0, ((t : ℂ) + 2 * Complex.I) ∈ K₃ ∧ ((t : ℂ) + 2 * Complex.I) ∈ {p : ℂ | |p.re - t| < ρ} ∩ UH := fun t ρ hρ => by
      refine ⟨by simp [K₃], ?_, by simp [UH]⟩
      simpa using hρ
    rw [e]
    refine IsPreconnected.union ((t₂ : ℂ) + 2 * Complex.I) (Or.inl (hpt t₂ ρ₂ hρ₂).1) (hpt t₂ ρ₂ hρ₂).2 ?_ ((hcvx t₂ ρ₂).inter (show Convex ℝ UH from convex_halfSpace_im_gt 0)).isPreconnected
    exact IsPreconnected.union ((t₁ : ℂ) + 2 * Complex.I) (hpt t₁ ρ₁ hρ₁).1 (hpt t₁ ρ₁ hρ₁).2 hK₃.isPreconnected ((hcvx t₁ ρ₁).inter (show Convex ℝ UH from convex_halfSpace_im_gt 0)).isPreconnected
  have hKU : IsOpen (K ∩ UH) := hKo.inter (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨C, hC⟩ : ∃ C : ℂ, ∀ p ∈ K ∩ UH, U₁ p - U₀ p = C + θ * (gg m (ζ 0) p * N p) := by
    obtain ⟨C, hC⟩ := hKU.exists_is_const_of_deriv_eq_zero hpre (fun p hp => (hD p hp).differentiableAt.differentiableWithinAt) (fun p hp => (hD p hp).deriv)
    exact ⟨C, fun p hp => by rw [← hC p hp]; ring⟩
  have hend : ∀ t : ℝ, (t : ℂ) ∈ K → PP m (ζ 0) ς t → PP m (ζ 1) ς t → VV U₁ t - VV U₀ t = C.im := by
    intro t htK g₀ g₁
    have := UH_bot t
    have h3 := (g₁.lim H₁).sub (g₀.lim H₀)
    obtain ⟨ρ, hρ, hreg⟩ := reg_nhd (ζ 0) g₀.ne g₀.rg
    obtain ⟨W, γ, -, hγ, -, hWU, hpos, -⟩ := H₀.local hρ hreg
    have htB : (t : ℂ) ∈ ball (t : ℂ) ρ := mem_ball_self hρ
    have hγr : (γ t).im = 0 := by
      have := (hpos g₀.ps).2 t htB
      rw [Complex.conj_ofReal] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have hNr : (N t).im = 0 := by
      have h4 : ∀ s ∈ Icc (0 : ℝ) 1, rr m (Zc (ζ 0)) (Zc (ζ s)) t * EE m (Zc (ζ s)) (Zc ξ) (Zc (lam s)) t = ((rr m (Zc (ζ 0)) (Zc (ζ s)) t * EE m (Zc (ζ s)) (Zc ξ) (Zc (lam s)) t).re : ℂ) := fun s hs => by
        refine (Complex.conj_eq_iff_re.1 ?_).symm
        rw [map_mul]
        congr 1
        · unfold rr
          rw [map_prod]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [map_pow, half_real ((hG t htK s hs).slit k) (by simp [Zc])]
        · unfold EE; simp [Zc, map_sum]
      have h5 : N t = ((∫ s in (0 : ℝ)..1, (rr m (Zc (ζ 0)) (Zc (ζ s)) t * EE m (Zc (ζ s)) (Zc ξ) (Zc (lam s)) t).re : ℝ) : ℂ) := by
        simp only [N, NN]
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        exact h4 s hs
      rw [h5, Complex.ofReal_im]
    have h6 : Tendsto (fun p => (C + γ p * N p).im) (𝓝[UH] (t : ℂ)) (𝓝 (C + γ t * N t).im) := by
      have h7 : ContinuousAt γ t := hγ.continuousAt (isOpen_ball.mem_nhds htB)
      have h8 : ContinuousAt N t := (hN t htK).continuousAt
      exact (Complex.continuous_im.continuousAt.comp (continuousAt_const.add (h7.mul h8))).tendsto.mono_left nhdsWithin_le_nhds
    have h9 : (C + γ t * N t).im = C.im := by rw [Complex.add_im, Complex.mul_im, hγr, hNr]; ring
    rw [h9] at h6
    refine tendsto_nhds_unique h3 (h6.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htB), mem_nhdsWithin_of_mem_nhds (hKo.mem_nhds htK), self_mem_nhdsWithin] with p g1 g2 g3
    rw [← Complex.sub_im, hC p ⟨g2, g3⟩, (hWU p ⟨g1, g3⟩).2]; congr 2; ring
  have e1 := hend t₁ (Or.inl (Or.inl (by simp [K₁, hρ₁]))) p₁ q₁
  have e2 := hend t₂ (Or.inl (Or.inr (by simp [K₂, hρ₂]))) p₂ q₂
  linarith

end DNPOS
