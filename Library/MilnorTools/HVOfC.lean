/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PhiConj

@[expose] public section

/-!
# Real periods from the boundary values of the primitive

HAND PROOF. Let `U` be a primitive of `θ g k` on the upper half plane, with `g² = φ` and `θ² = ς = ±1`. A real point `t` is positive if it is regular and `ς φ(t) > 0`.
1. `PP.near`: near a positive point `U` continues to a function `W` over the real axis, and `W(p̄) = conj W(p) + 2i Im W(t)`, so `Im W` has the value `Im W(t)` at the real points near `t`. So the boundary value `V(t)` of `Im U` exists and is locally constant. `VV_const`: it is constant on each connected set of positive points.
2. `gg_refl`: for `w` in the upper half plane the square root of `-w̄` is `i` times the conjugate of the square root of `w`. For odd `m` this gives `g(-p̄) = -(-1)^n conj g(p)`.
3. `PD.refl'`: so the derivatives of `conj U(-p̄)` and of `ς(-1)^n U(p)` are equal, and `Im U(-p̄) = -ς(-1)^n Im U(p) + c` with a constant `c`.
4. `HV_of_C`: assume that `V` has one value `v` on all positive `t > 0`. By step 3, `V(-t) = -ς(-1)^n V(t) + c`. If `ς(-1)^n = -1`, the point `p = i` gives `c = 0`, so `V(-t) = V(t)`. If `ς(-1)^n = 1`, the second hypothesis gives one `t` with `V(t) = V(-t)`, and this fixes `c`. So `V = v` at all positive points of the real axis. Then `U - v i` has the boundary value `0` at all of them, and the gluing theorem `glue` gives the function that `HV` asks for.

FIDELITY. This is a support file and states no printed result.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

/-- the boundary value of the height -/
noncomputable def VV (U : ℂ → ℂ) (t : ℝ) : ℝ := limUnder (𝓝[UH] (t : ℂ)) fun p => (U p).im

/-- regular real point where `ς φ > 0` -/
structure PP (m : ℕ) (z : Fin n → ℝ) (ς : ℝ) (t : ℝ) : Prop where
  ne : t ≠ 0
  rg : ∀ k, (t : ℂ) ^ 2 ≠ Zc z k ^ 2
  ps : 0 < (ς * phi m (Zc z) t).re

theorem PP.near {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) {t : ℝ} (h : PP m z ς t) :
    ∀ᶠ t' : ℝ in 𝓝 t, Tendsto (fun p => (U p).im) (𝓝[UH] (t' : ℂ)) (𝓝 (VV U t)) := by
  obtain ⟨ρ, hρ, hreg⟩ := reg_nhd z h.ne h.rg
  obtain ⟨W, γ, hW, -, hWd, hWU, hpos, hneg⟩ := H.local hρ hreg
  have hlim : ∀ t' : ℝ, (t' : ℂ) ∈ ball (t : ℂ) ρ → Tendsto (fun q => (U q).im) (𝓝[UH] (t' : ℂ)) (𝓝 (W t').im) := fun t' ht' => by
    have hWc : ContinuousAt W t' := (hW.differentiableAt (isOpen_ball.mem_nhds ht')).continuousAt
    refine ((Complex.continuous_im.continuousAt.comp hWc).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht'), self_mem_nhdsWithin] with q h2 h3
    simp only [Function.comp]; rw [(hWU q ⟨h2, h3⟩).1]
  have hv : VV U t = (W t).im := by have := UH_bot t; exact (hlim t (mem_ball_self hρ)).limUnder_eq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually_mem (ball_mem_nhds (t : ℂ) hρ)] with t' ht'
  have h1 := (hpos h.ps).1 t' ht'
  rw [Complex.conj_ofReal] at h1
  have h2 : (W t').im = (W t).im := by have := congrArg Complex.im h1; simp at this; linarith
  rw [hv, ← h2]; exact hlim t' ht'

theorem PP.lim {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) {t : ℝ} (h : PP m z ς t) :
    Tendsto (fun p => (U p).im) (𝓝[UH] (t : ℂ)) (𝓝 (VV U t)) := (h.near H).self_of_nhds

/-- **The boundary value is constant on an interval of positive points.** -/
theorem VV_const {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) {s : Set ℝ} (hs : IsPreconnected s) (hP : ∀ t ∈ s, PP m z ς t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : VV U a = VV U b := by
  refine hs.induction₂' (fun a b => VV U a = VV U b) (fun t ht => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) ha hb
  filter_upwards [((hP t ht).near H).filter_mono nhdsWithin_le_nhds] with t' h1
  have := UH_bot t'
  have h2 : VV U t' = VV U t := h1.limUnder_eq
  exact ⟨h2.symm, h2⟩

theorem UH_root {w : ℂ} (hw : w ∈ UH) : 0 < (w ^ (1 / 2 : ℂ)).re ∧ 0 < (w ^ (1 / 2 : ℂ)).im := by
  have hw0 : 0 < w.im := hw
  have h0 := UH_ne hw
  have hre : 0 < (w ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
    have h1 : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [h1]
    have h2 := Complex.arg_le_pi w
    have h3 : 0 < w.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw0.le) fun h => by
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
    have h4 : w.arg ≠ Real.pi := fun h => by have := (Complex.arg_eq_pi_iff.1 h).2; linarith
    have h5 := lt_of_le_of_ne h2 h4
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  refine ⟨hre, ?_⟩
  have h1 := congrArg Complex.im (half_sq w)
  rw [sq, Complex.mul_im] at h1
  by_contra h
  push Not at h
  nlinarith

theorem UH_neg {w : ℂ} (hw : w ∈ UH) : -conj w ∈ UH := by show 0 < (-conj w).im; simpa using (show 0 < w.im from hw)

theorem root_refl {w : ℂ} (hw : w ∈ UH) : (-conj w) ^ (1 / 2 : ℂ) = Complex.I * conj (w ^ (1 / 2 : ℂ)) := by
  have h1 : ((-conj w) ^ (1 / 2 : ℂ)) ^ 2 = (Complex.I * conj (w ^ (1 / 2 : ℂ))) ^ 2 := by
    rw [half_sq, mul_pow, Complex.I_sq, ← map_pow, half_sq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact h
  · exfalso
    have h2 := (UH_root (UH_neg hw)).1
    rw [h] at h2
    have h3 := (UH_root hw).2
    have : (-(Complex.I * conj (w ^ (1 / 2 : ℂ)))).re = -(w ^ (1 / 2 : ℂ)).im := by simp
    rw [this] at h2; linarith

theorem UH_add {p : ℂ} (hp : p ∈ UH) (a : ℝ) : p + a ∈ UH := by show 0 < (p + a).im; simpa using (show 0 < p.im from hp)

theorem UH_sub {p : ℂ} (hp : p ∈ UH) (a : ℝ) : p - a ∈ UH := by show 0 < (p - a).im; simpa using (show 0 < p.im from hp)

theorem gg_refl {m : ℕ} (hm : Odd m) (z : Fin n → ℝ) {p : ℂ} (hp : p ∈ UH) : gg m z (-conj p) = -(-1) ^ n * conj (gg m z p) := by
  unfold gg
  have h1 : ∀ k, (-conj p - z k) ^ (1 / 2 : ℂ) * (-conj p + z k) ^ (1 / 2 : ℂ) = -1 * conj ((p - z k) ^ (1 / 2 : ℂ) * (p + z k) ^ (1 / 2 : ℂ)) := fun k => by
    have e1 : -conj p - z k = -conj (p + z k) := by simp; ring
    have e2 : -conj p + z k = -conj (p - z k) := by simp; ring
    rw [e1, e2, root_refl (UH_add hp _), root_refl (UH_sub hp _), map_mul]
    linear_combination (conj ((p + z k) ^ (1 / 2 : ℂ)) * conj ((p - z k) ^ (1 / 2 : ℂ))) * Complex.I_mul_I
  rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow, map_div₀, map_prod, div_neg, mul_div_assoc, ← neg_mul, mul_pow]
  congr 1
  rw [neg_pow, hm.neg_one_pow, ← pow_mul, mul_comm n m, pow_mul, hm.neg_one_pow]; ring

theorem kk_neg (m : ℕ) (z l : Fin n → ℂ) (p : ℂ) : kk m z l (-p) = kk m z l p := by unfold kk vk; simp

theorem PD.shift {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) (c : ℂ) : PD m z l θ ς (fun p => U p + c) :=
  ⟨H.θs, H.ς1, fun p hp => (H.dU p hp).add_const c⟩

/-- **The primitive under `p ↦ -p̄`.** -/
theorem PD.refl' {m : ℕ} (hm : Odd m) {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) (hθ : θ = 1 ∨ θ = Complex.I) :
    ∃ c : ℝ, ∀ p ∈ UH, (U (-conj p)).im = -(ς * (-1) ^ n) * (U p).im + c := by
  have hcθ : conj θ = ς * θ := by
    have h1 := H.θs
    rcases hθ with h | h
    · rw [h] at h1 ⊢; have : ς = 1 := by exact_mod_cast (by rw [← h1]; ring : (ς : ℂ) = 1)
      rw [this]; simp
    · rw [h, Complex.I_sq] at h1; have : ς = -1 := by exact_mod_cast h1.symm
      rw [h, this]; simp
  have hT : ∀ p ∈ UH, HasDerivAt (fun p => conj (U (-conj p))) ((ς * (-1) ^ n : ℝ) * (θ * gg m z p * kk m (Zc z) (Zc l) p)) p := by
    intro p hp
    have h1 := H.dU _ (UH_neg hp)
    have h2 : HasDerivAt (fun q => U (-q)) (-(θ * gg m z (-conj p) * kk m (Zc z) (Zc l) (-conj p))) (conj p) := by
      have := HasDerivAt.comp_of_eq (conj p) h1 (hasDerivAt_neg (conj p)) rfl
      refine this.congr_deriv (by ring)
    have h3 := h2.conj_conj
    rw [Complex.conj_conj] at h3
    refine h3.congr_deriv ?_
    rw [gg_refl hm z hp, kk_neg, kk_conj]
    simp only [map_neg, map_mul, map_pow, map_one, Complex.conj_conj, hcθ]
    push_cast; ring
  have hi : Complex.I ∈ UH := by show 0 < Complex.I.im; simp
  set σ : ℝ := ς * (-1) ^ n with hσ
  set C : ℂ := conj (U (-conj Complex.I)) - σ * U Complex.I with hC
  refine ⟨-C.im, fun p hp => ?_⟩
  have h1 : conj (U (-conj p)) = σ * U p + C := by
    refine (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).eqOn_of_deriv_eq (f := fun p => conj (U (-conj p))) (g := fun p => σ * U p + C) (show Convex ℝ UH from convex_halfSpace_im_gt 0).isPreconnected (fun p hp => (hT p hp).differentiableAt.differentiableWithinAt)
      (fun p hp => (((H.dU p hp).const_mul (σ : ℂ)).add_const C).differentiableAt.differentiableWithinAt) (fun p hp => ?_) hi (by simp only [hC]; ring) hp
    rw [(hT p hp).deriv, (((H.dU p hp).const_mul (σ : ℂ)).add_const C).deriv]
  have h2 := congrArg Complex.im h1
  rw [Complex.conj_im, Complex.add_im, Complex.im_ofReal_mul] at h2
  linarith

/-- **From the values on the positive side to real periods.** -/
theorem HV_of_C {m : ℕ} (hm : Odd m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℝ} (hz : Sp R (Zc z)) (hlne : l ≠ 0) {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U)
    (hθ : θ = 1 ∨ θ = Complex.I) (C1 : ∀ a b : ℝ, 0 < a → 0 < b → PP m z ς a → PP m z ς b → VV U a = VV U b)
    (C2 : ς * (-1) ^ n = 1 → ∃ t : ℝ, 0 < t ∧ PP m z ς t ∧ VV U t = VV U (-t)) : HV m (Zc z) (θ • Zc l) := by
  classical
  have hPn : ∀ {t : ℝ}, PP m z ς t → PP m z ς (-t) := fun {t} h => ⟨neg_ne_zero.2 h.ne, fun k => by push_cast; rw [neg_sq]; exact h.rg k, by
    have : phi m (Zc z) ((-t : ℝ) : ℂ) = phi m (Zc z) t := by unfold phi; push_cast; simp [pow_mul]
    rw [this]; exact h.ps⟩
  obtain ⟨c, hc⟩ := H.refl' hm hθ
  have hrefl : ∀ t : ℝ, PP m z ς t → VV U (-t) = -(ς * (-1) ^ n) * VV U t + c := by
    intro t ht
    have h1 := (hPn ht).lim H
    have h2 : Tendsto (fun p : ℂ => -conj p) (𝓝[UH] (t : ℂ)) (𝓝[UH] ((-t : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun p hp => UH_neg hp⟩
      have hcc : Continuous fun p : ℂ => -conj p := by fun_prop
      have := hcc.tendsto (t : ℂ)
      rw [Complex.conj_ofReal] at this
      push_cast; exact this.mono_left nhdsWithin_le_nhds
    have h3 := h1.comp h2
    have h4 := ((ht.lim H).const_mul (-(ς * (-1) ^ n))).add_const c
    have := UH_bot t
    refine tendsto_nhds_unique h3 (h4.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp using (hc p hp).symm
  have hσ : ς * (-1) ^ n = 1 ∨ ς * (-1) ^ n = -1 := by
    rcases H.ς1 with h | h <;> rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h, h'] <;> norm_num
  obtain ⟨v, hv⟩ : ∃ v : ℝ, ∀ t : ℝ, PP m z ς t → VV U t = v := by
    by_cases hex : ∃ t : ℝ, 0 < t ∧ PP m z ς t
    · obtain ⟨t₀, h0, h1⟩ := hex
      refine ⟨VV U t₀, fun t ht => ?_⟩
      rcases lt_or_gt_of_ne ht.ne with h2 | h2
      · have h3 : PP m z ς (-t) := hPn ht
        have h4 := C1 _ _ (by linarith) h0 h3 h1
        have h5 := hrefl _ h3
        rw [neg_neg, h4] at h5
        rw [h5]
        rcases hσ with h6 | h6
        · obtain ⟨t₁, g1, g2, g3⟩ := C2 h6
          have g4 := hrefl _ g2
          rw [← g3, C1 _ _ g1 h0 g2 h1] at g4
          exact g4.symm
        · have hi : Complex.I ∈ UH := by show 0 < Complex.I.im; simp
          have g := hc _ hi
          have e : -conj Complex.I = Complex.I := by simp
          rw [e, h6] at g
          rw [h6]; linarith
      · exact C1 _ _ h2 h0 ht h1
    · refine ⟨0, fun t ht => ?_⟩
      rcases lt_or_gt_of_ne ht.ne with h2 | h2
      · exact (hex ⟨-t, by linarith, hPn ht⟩).elim
      · exact (hex ⟨t, h2, ht⟩).elim
  refine glue hm (Real.sqrt_pos.2 hR) (Real.sq_sqrt hR.le).symm hz hlne (H.shift (-(v * Complex.I))) fun t h1 h2 h3 => ?_
  have h4 : PP m z ς t := ⟨h1, h2, h3⟩
  have h5 := (h4.lim H).sub_const v
  rw [hv t h4, sub_self] at h5
  refine h5.congr fun p => ?_
  simp [sub_eq_add_neg]

end DNPOS
