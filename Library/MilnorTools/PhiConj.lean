/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.UHPrim

@[expose] public section

/-!
# Real periods from the upper half plane

HAND PROOF.
1. On the upper half plane `φ` has an explicit holomorphic root `g`. The functions `φ` and `κ` commute with the complex conjugation when the parameters are real.
2. `PD.local`. Near a regular real point `t` the primitive `U` and the root extend to a disc, as `W`. If the real number `ςφ(t)` is positive, then `W(conj p) = conj (W p) + 2i Im W(t)`. If it is negative, then `W(conj p) = -conj (W p) + 2 Re W(t)`.
3. `pos_near`. The number `m` is odd, so the factor `(t - ζ)^m` changes its sign at each point `ζ = ±z_k`. So there are real points with `ςφ > 0` arbitrarily near `ζ`.
4. `glue`. Let `h` be `|Im U|` above the real line, its reflection below, the limit on the real line, and `0` at the points `±z_k`. At a regular real point `h` is `|Im W|`: in the positive case because `Im W(t) = 0` by hypothesis, in the negative case directly by step 2.
5. Near `±z_k` compare `h` with the model height. On the half disc the two differ by a real constant inside the absolute value. By step 3 and the hypothesis this constant is `0`. So `h` is a height on the whole plane.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

def Zc (z : Fin n → ℝ) : Fin n → ℂ := fun k => (z k : ℂ)

/-- the root of `φ` that is explicit on the closed upper half plane -/
noncomputable def gg (m : ℕ) (z : Fin n → ℝ) (p : ℂ) : ℂ := ((∏ k, ((p - z k) ^ (1 / 2 : ℂ) * (p + z k) ^ (1 / 2 : ℂ))) / p) ^ m

theorem half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by rw [← Complex.cpow_mul_nat]; norm_num

theorem gg_sq (m : ℕ) (z : Fin n → ℝ) (p : ℂ) : gg m z p ^ 2 = phi m (Zc z) p := by
  unfold gg phi
  rw [← pow_mul, mul_comm m 2, pow_mul, div_pow, ← Finset.prod_pow, div_pow, ← pow_mul, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1
  rw [mul_pow, half_sq, half_sq]; simp only [Zc]; ring

theorem UH_slit {p : ℂ} (hp : p ∈ UH) (a : ℝ) : p + a ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  have : (p + a).im = p.im := by simp
  rw [this]; exact (show 0 < p.im from hp).ne'

theorem UH_ne {p : ℂ} (hp : p ∈ UH) : p ≠ 0 := fun h => by have : 0 < p.im := hp; rw [h] at this; simp at this

theorem UH_reg {p : ℂ} (hp : p ∈ UH) (z : Fin n → ℝ) (k : Fin n) : p ^ 2 ≠ Zc z k ^ 2 := fun h => by
  have : 0 < p.im := hp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1 <;> rw [h1] at this <;> simp [Zc] at this

theorem gg_diff (m : ℕ) (z : Fin n → ℝ) : DifferentiableOn ℂ (gg m z) UH := by
  intro p hp
  have h1 : ∀ k, DifferentiableAt ℂ (fun p : ℂ => (p - z k) ^ (1 / 2 : ℂ) * (p + z k) ^ (1 / 2 : ℂ)) p := fun k => by
    have h2 := UH_slit hp (z k)
    have h3 := UH_slit hp (-(z k))
    rw [Complex.ofReal_neg, ← sub_eq_add_neg] at h3
    exact ((by fun_prop : DifferentiableAt ℂ (fun p : ℂ => p - z k) p).cpow (differentiableAt_const _) h3).mul
      ((by fun_prop : DifferentiableAt ℂ (fun p : ℂ => p + z k) p).cpow (differentiableAt_const _) h2)
  exact (((DifferentiableAt.fun_finsetProd fun k _ => h1 k).div differentiableAt_id (UH_ne hp)).pow m).differentiableWithinAt

theorem phi_conj (m : ℕ) (z : Fin n → ℝ) (p : ℂ) : phi m (Zc z) (conj p) = conj (phi m (Zc z) p) := by
  unfold phi; simp [Zc, map_prod]

theorem kk_conj (m : ℕ) (z l : Fin n → ℝ) (p : ℂ) : kk m (Zc z) (Zc l) (conj p) = conj (kk m (Zc z) (Zc l) p) := by
  unfold kk vk; simp [Zc, map_sum]

theorem kk_smul (m : ℕ) (z l : Fin n → ℂ) (c : ℂ) (p : ℂ) : kk m z (c • l) p = c * kk m z l p := by
  have := kk_add m z l 0 c 0 p
  simpa using this

/-- regular neighbourhood -/
theorem reg_nhd (z : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) (h : ∀ k, (t : ℂ) ^ 2 ≠ Zc z k ^ 2) : ∃ ρ > 0, ∀ p ∈ ball (t : ℂ) ρ, p ≠ 0 ∧ ∀ k, p ^ 2 ≠ Zc z k ^ 2 := by
  have h1 : ∀ᶠ p : ℂ in 𝓝 (t : ℂ), p ≠ 0 ∧ ∀ k, p ^ 2 ≠ Zc z k ^ 2 := by
    refine (isOpen_ne.eventually_mem (by exact_mod_cast ht : (t : ℂ) ≠ 0)).and (eventually_all.2 fun k => ?_)
    exact (by fun_prop : ContinuousAt (fun p : ℂ => p ^ 2) (t : ℂ)).eventually_ne (h k)
  exact Metric.eventually_nhds_iff_ball.1 h1

/-- the type of the period data at a real point -/
structure PD (m : ℕ) (z l : Fin n → ℝ) (θ : ℂ) (ς : ℝ) (U : ℂ → ℂ) : Prop where
  θs : θ ^ 2 = (ς : ℂ)
  ς1 : ς = 1 ∨ ς = -1
  dU : ∀ p ∈ UH, HasDerivAt U (θ * gg m z p * kk m (Zc z) (Zc l) p) p

theorem PD.local {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) {t : ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hreg : ∀ p ∈ ball (t : ℂ) ρ, p ≠ 0 ∧ ∀ k, p ^ 2 ≠ Zc z k ^ 2) :
    ∃ W γ : ℂ → ℂ, DifferentiableOn ℂ W (ball (t : ℂ) ρ) ∧ ContinuousOn γ (ball (t : ℂ) ρ) ∧ (∀ p ∈ ball (t : ℂ) ρ, HasDerivAt W (γ p * kk m (Zc z) (Zc l) p) p ∧ γ p ^ 2 = ς * phi m (Zc z) p) ∧
      (∀ p ∈ ball (t : ℂ) ρ ∩ UH, W p = U p ∧ γ p = θ * gg m z p) ∧
      (0 < (ς * phi m (Zc z) t).re → (∀ p ∈ ball (t : ℂ) ρ, W (conj p) = conj (W p) + 2 * (W t).im * Complex.I) ∧ ∀ p ∈ ball (t : ℂ) ρ, γ (conj p) = conj (γ p)) ∧
      ((ς * phi m (Zc z) t).re < 0 → (∀ p ∈ ball (t : ℂ) ρ, W (conj p) = -conj (W p) + 2 * (W t).re) ∧ ∀ p ∈ ball (t : ℂ) ρ, γ (conj p) = -conj (γ p)) := by
  have hς0 : (ς : ℂ) ≠ 0 := by rcases H.ς1 with h | h <;> rw [h] <;> simp
  exact reg_ext (A := fun p => ς * phi m (Zc z) p) (a := kk m (Zc z) (Zc l)) (γ₀ := fun p => θ * gg m z p) hρ
    (fun p hp => ((phi_an (hreg p hp).1).differentiableAt.const_mul _).differentiableWithinAt)
    (fun p hp => mul_ne_zero hς0 (phi_ne (hreg p hp).1 (hreg p hp).2)) (fun p hp => (kk_an (hreg p hp).2).differentiableAt.differentiableWithinAt)
    (fun q => by rw [phi_conj, map_mul, Complex.conj_ofReal]) (kk_conj m z l) (continuousOn_const.mul (gg_diff m z).continuousOn)
    (fun p _ => by rw [mul_pow, gg_sq, H.θs]) H.dU

/-- `ς φ` is positive or negative at a regular real point -/
theorem pos_or {m : ℕ} (z : Fin n → ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {t : ℝ} (ht : t ≠ 0) (h : ∀ k, (t : ℂ) ^ 2 ≠ Zc z k ^ 2) :
    0 < (ς * phi m (Zc z) t).re ∨ (ς * phi m (Zc z) t).re < 0 := by
  have h1 := phi_ne (m := m) (by exact_mod_cast ht : (t : ℂ) ≠ 0) h
  have h2 : phi m (Zc z) t = ((phi m (Zc z) t).re : ℂ) := by
    have := phi_conj m z t; rw [Complex.conj_ofReal] at this
    exact (Complex.conj_eq_iff_re.1 this.symm).symm
  have h3 : (phi m (Zc z) t).re ≠ 0 := fun h => h1 (by rw [h2, h]; simp)
  have h4 : (ς * phi m (Zc z) t).re = ς * (phi m (Zc z) t).re := by simp
  rw [h4]
  have : ς * (phi m (Zc z) t).re ≠ 0 := mul_ne_zero (by rcases hς with h | h <;> rw [h] <;> norm_num) h3
  exact (lt_or_gt_of_ne this).symm

/-- positive real points occur near each special point -/
theorem pos_near {m : ℕ} (hm : Odd m) {R : ℝ} (hR : 0 < R) {z : Fin n → ℝ} (hz : Sp R (Zc z)) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : Fin n) :
    ∃ᶠ t : ℝ in 𝓝[≠] (s * z k), 0 < (ς * phi m (Zc z) t).re := by
  classical
  set ζ := s * z k with hζ
  have hζ0 : ζ ≠ 0 := by
    have : z k ≠ 0 := fun h => hz.ne hR k (by simp [Zc, h])
    rw [hζ]; rcases hs with h | h <;> rw [h] <;> simpa using this
  have hζ2 : ζ ^ 2 = z k ^ 2 := by rw [hζ]; rcases hs with h | h <;> rw [h] <;> ring
  let A : ℝ → ℝ := fun t => ς * ((t + ζ) ^ m * (∏ j ∈ Finset.univ.erase k, (t ^ 2 - z j ^ 2) ^ m) / t ^ (2 * m))
  have hf : ∀ t : ℝ, (ς * phi m (Zc z) t).re = (t - ζ) ^ m * A t := by
    intro t
    have : (ς * phi m (Zc z) t) = (((t - ζ) ^ m * A t : ℝ) : ℂ) := by
      unfold phi; simp only [A, Zc]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      push_cast
      rw [show (t : ℂ) ^ 2 - (z k : ℂ) ^ 2 = (t - ζ) * (t + ζ) by
        have : (ζ : ℂ) ^ 2 = (z k : ℂ) ^ 2 := by exact_mod_cast hζ2
        rw [← this]; ring, mul_pow]
      ring
    rw [this, Complex.ofReal_re]
  have hA0 : A ζ ≠ 0 := by
    refine mul_ne_zero (by rcases hς with h | h <;> rw [h] <;> norm_num) (div_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ ?_)) (pow_ne_zero _ hζ0))
    · intro h; exact hζ0 (by linarith)
    · have hjk := (Finset.mem_erase.1 hj).1
      rw [hζ2]
      obtain ⟨h1, h2⟩ := hz.reg hR j k hjk
      intro h
      have h3 : (z k - z j) * (z k + z j) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h1 (by simp only [Zc]; exact_mod_cast h4)
      · exact h2 (by simp only [Zc]; exact_mod_cast h4)
  have hAc : ContinuousAt A ζ := by
    have h1 := pow_ne_zero (2 * m) hζ0
    simp only [A]; fun_prop (disch := assumption)
  simp only [hf]
  rcases lt_or_gt_of_ne hA0 with h | h
  · have h1 : ∀ᶠ t in 𝓝[<] ζ, 0 < (t - ζ) ^ m * A t := by
      filter_upwards [(hAc.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3
      exact mul_pos_of_neg_of_neg (hm.pow_neg (sub_neg.2 h3)) h2
    exact h1.frequently.filter_mono (nhdsWithin_mono _ fun t ht => (show t < ζ from ht).ne)
  · have h1 : ∀ᶠ t in 𝓝[>] ζ, 0 < (t - ζ) ^ m * A t := by
      filter_upwards [(hAc.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3
      exact mul_pos (pow_pos (sub_pos.2 h3) _) h2
    exact h1.frequently.filter_mono (nhdsWithin_mono _ fun t ht => (show ζ < t from ht).ne')

set_option maxHeartbeats 1600000 in
/-- **Gluing.** If the imaginary part of the primitive on the upper half plane tends to `0` at each regular real point where `ς φ > 0`, then
all periods of `√φ θ l(v) dp` are real. -/
theorem glue {m : ℕ} (hm : Odd m) {r R : ℝ} (hr : 0 < r) (hR : R = r ^ 2) {z l : Fin n → ℝ} (hz : Sp R (Zc z)) (hlne : l ≠ 0) {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U)
    (HP : ∀ t : ℝ, t ≠ 0 → (∀ k, (t : ℂ) ^ 2 ≠ Zc z k ^ 2) → 0 < (ς * phi m (Zc z) t).re → Tendsto (fun p => (U p).im) (𝓝[UH] (t : ℂ)) (𝓝 0)) : HV m (Zc z) (θ • Zc l) := by
  classical
  have hR0 : 0 < R := by rw [hR]; positivity
  have hθ0 : θ ≠ 0 := fun h => by have := H.θs; rw [h] at this; rcases H.ς1 with h1 | h1 <;> rw [h1] at this <;> norm_num at this
  have hl' : θ • Zc l ≠ 0 := smul_ne_zero hθ0 fun h => hlne (funext fun k => by have := congrFun h k; simpa [Zc] using this)
  let f : ℂ → ℂ := fun p => phi m (Zc z) p * kk m (Zc z) (θ • Zc l) p ^ 2
  have hfe : ∀ p, f p = ς * phi m (Zc z) p * kk m (Zc z) (Zc l) p ^ 2 := fun p => by simp only [f]; rw [kk_smul, mul_pow, H.θs]; ring
  have hfc : ∀ q, f (conj q) = conj (f q) := fun q => by rw [hfe, hfe, phi_conj, kk_conj]; simp
  let h : ℂ → ℝ := fun p => if ∃ k, p ^ 2 = Zc z k ^ 2 then 0 else if 0 < p.im then |(U p).im| else if p.im < 0 then |(U (conj p)).im| else |limUnder (𝓝[UH] p) fun q => (U q).im|
  have hUloc : ∀ p ∈ UH, Loc f (fun p => |(U p).im|) p := fun p hp => by
    refine ⟨U, ?_, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [(show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp] with q hq using (H.dU q hq).differentiableAt
    · filter_upwards [(show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp] with q hq
      refine ⟨rfl, ?_⟩
      rw [(H.dU q hq).deriv, hfe, mul_pow, mul_pow, gg_sq, H.θs]
  have hhU : ∀ p ∈ UH, h p = |(U p).im| := fun p hp => by
    simp only [h]; rw [if_neg (fun ⟨k, hk⟩ => UH_reg hp z k hk), if_pos (show 0 < p.im from hp)]
  have hhL : ∀ p : ℂ, p.im < 0 → h p = |(U (conj p)).im| := fun p hp => by
    simp only [h]
    rw [if_neg, if_neg (not_lt.2 hp.le), if_pos hp]
    rintro ⟨k, hk⟩
    have h1 : conj p ∈ UH := by show 0 < (conj p).im; simpa using hp
    refine UH_reg h1 z k ?_
    rw [← map_pow, hk]; simp [Zc]
  have hloc : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ Zc z k ^ 2) → Loc f h p := by
    intro p hp h0
    rcases lt_trichotomy p.im 0 with h1 | h1 | h1
    · have h2 : conj p ∈ UH := by show 0 < (conj p).im; simpa using h1
      have h3 := (hUloc _ h2).conj' hfc
      rw [Complex.conj_conj] at h3
      refine h3.congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1] with q hq using hhL q hq
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, p = t := ⟨p.re, by apply Complex.ext <;> simp [h1]⟩
      have ht : t ≠ 0 := fun h => hp (by rw [h]; simp)
      obtain ⟨ρ, hρ, hreg⟩ := reg_nhd z ht h0
      obtain ⟨W, γ, hW, -, hWd, hWU, hpos, hneg⟩ := H.local hρ hreg
      have hcB : ∀ p ∈ ball (t : ℂ) ρ, conj p ∈ ball (t : ℂ) ρ := fun p hp => by
        rw [mem_ball, dist_eq_norm] at hp ⊢
        rwa [← Complex.conj_ofReal t, ← map_sub, RCLike.norm_conj]
      have hWc : ∀ q ∈ ball (t : ℂ) ρ, ContinuousAt W q := fun q hq => (hW.differentiableAt (isOpen_ball.mem_nhds hq)).continuousAt
      have hlim : ∀ t' : ℝ, (t' : ℂ) ∈ ball (t : ℂ) ρ → Tendsto (fun q => (U q).im) (𝓝[UH] (t' : ℂ)) (𝓝 (W t').im) := fun t' ht' => by
        refine ((Complex.continuous_im.continuousAt.comp (hWc _ ht')).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht'), self_mem_nhdsWithin] with q h2 h3
        simp only [Function.comp]; rw [(hWU q ⟨h2, h3⟩).1]
      have hsym : ∀ q ∈ ball (t : ℂ) ρ, |(W (conj q)).im| = |(W q).im| := by
        intro q hq
        rcases pos_or (m := m) z H.ς1 ht h0 with h2 | h2
        · have h3 : (W t).im = 0 := by
            have := UH_bot t
            exact tendsto_nhds_unique (hlim t (mem_ball_self hρ)) (HP t ht h0 h2)
          rw [(hpos h2).1 q hq, h3]; simp
        · rw [(hneg h2).1 q hq]
          have : (2 * ((W t).re : ℂ)).im = 0 := by simp
          rw [Complex.add_im, this]; simp
      refine ⟨W, hW.analyticAt (ball_mem_nhds _ hρ), ?_⟩
      filter_upwards [ball_mem_nhds (t : ℂ) hρ] with q hq
      refine ⟨?_, by rw [(hWd q hq).1.deriv, mul_pow, (hWd q hq).2, hfe]⟩
      rcases lt_trichotomy q.im 0 with h2 | h2 | h2
      · have h3 : conj q ∈ UH := by show 0 < (conj q).im; simpa using h2
        rw [hhL q h2, ← (hWU _ ⟨hcB q hq, h3⟩).1, hsym q hq]
      · obtain ⟨t', rfl⟩ : ∃ t : ℝ, q = t := ⟨q.re, by apply Complex.ext <;> simp [h2]⟩
        have := UH_bot t'
        simp only [h]
        rw [if_neg (fun ⟨k, hk⟩ => (hreg _ hq).2 k hk), if_neg (by simp), if_neg (by simp), (hlim t' hq).limUnder_eq]
      · rw [hhU q h2, (hWU _ ⟨hq, h2⟩).1]
    · refine (hUloc p h1).congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [(show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1] with q hq using hhU q hq
  refine ⟨h, fun p hp => ?_, fun p => ?_, fun p k hk => ?_, hloc⟩
  · by_cases h0 : ∀ k, p ^ 2 ≠ Zc z k ^ 2
    · exact (hloc p hp h0).cont
    push Not at h0
    obtain ⟨k, hk⟩ := h0
    obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ p = ((s * z k : ℝ) : ℂ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h1 | h1
      · exact ⟨1, Or.inl rfl, by rw [h1]; simp [Zc]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h1]; simp [Zc]⟩
    have hsc : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by rcases hs with h | h <;> rw [h] <;> simp
    have hpe : p = (s : ℂ) * Zc z k := by rw [hsp]; simp [Zc]
    obtain ⟨Ω, hΩ⟩ := zero_mod hm hr hR hz (θ • Zc l) hsc k
    rw [← hpe] at hΩ
    have hdisc : ∀ q ∈ ball p (r ^ 2), q ≠ p → q ≠ 0 ∧ ∀ j, q ^ 2 ≠ Zc z j ^ 2 := fun q hq hqp => by
      rw [mem_ball, dist_eq_norm, ← hR, hpe] at hq
      obtain ⟨h1, _, _, h4⟩ := hz.disc hR0 hsc k hq
      exact ⟨h1, h4 (by rwa [← hpe])⟩
    have hr2 : 0 < r ^ 2 := by positivity
    set t : ℝ := s * z k with ht
    rw [hsp] at hΩ hdisc ⊢
    have hhl : ∀ q ∈ ball (t : ℂ) (r ^ 2) ∩ UH, hl (t : ℂ) Ω q = |(U q).im| := by
      obtain ⟨g1, g2, g3⟩ := UH_near t hr2
      have hqt : ∀ q ∈ UH, q ≠ (t : ℂ) := fun q hq h => by have : 0 < q.im := hq; rw [h] at this; simp at this
      obtain ⟨c, hc⟩ := height_const' (f := f) (h := hl (t : ℂ) Ω) (S := U) g2 g3 g1 (fun q hq => hl_loc hr hΩ hq.1 (hqt q hq.2)) (fun q hq => (H.dU q hq.2).differentiableAt.differentiableWithinAt)
        (fun q hq => by rw [(H.dU q hq.2).deriv, hfe, mul_pow, mul_pow, gg_sq, H.θs]) (fun q hq hcon => by
          refine nondeg hm.pos hR0 hz hl' q ?_
          filter_upwards [hcon, (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hq.2] with q' h1 h2
          show f q' = 0
          rw [(H.dU q' h2).deriv] at h1
          rw [hfe, ← H.θs, ← gg_sq, ← mul_pow, ← mul_pow, h1]; ring)
      have hc0 : c = 0 := by
        by_contra hcon
        have h1 : ∀ᶠ q in 𝓝 (t : ℂ), hl (t : ℂ) Ω q < |c| := (hl_cont hr hΩ).eventually (gt_mem_nhds (by rw [hl_zero hr hΩ]; exact abs_pos.2 hcon))
        have h2 : ∀ᶠ t' : ℝ in 𝓝[≠] t, hl (t : ℂ) Ω t' < |c| ∧ (t' : ℂ) ∈ ball (t : ℂ) (r ^ 2) := (Complex.continuous_ofReal.continuousAt.eventually (h1.and (ball_mem_nhds _ hr2))).filter_mono nhdsWithin_le_nhds
        obtain ⟨t', h3, ⟨h4, h5⟩, h6⟩ := ((pos_near hm hR0 hz H.ς1 hs k).and_eventually (h2.and self_mem_nhdsWithin)).exists
        have h6' : (t' : ℂ) ≠ (t : ℂ) := fun h => h6 (by exact_mod_cast h)
        obtain ⟨h7, h8⟩ := hdisc _ h5 h6'
        have h9 := HP t' (fun h => h7 (by rw [h]; simp)) h8 h3
        have := UH_bot t'
        have h10 : Tendsto (fun q => |(U q).im + c|) (𝓝[UH] (t' : ℂ)) (𝓝 |0 + c|) := (h9.add_const c).abs
        have h11 : Tendsto (hl (t : ℂ) Ω) (𝓝[UH] (t' : ℂ)) (𝓝 (hl (t : ℂ) Ω t')) := (hl_loc hr hΩ h5 h6').cont.tendsto.mono_left nhdsWithin_le_nhds
        have h12 := tendsto_nhds_unique h11 (h10.congr' (by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h5), self_mem_nhdsWithin] with q h13 h14 using (hc q ⟨h13, h14⟩).symm))
        rw [zero_add] at h12; exact h4.ne h12
      intro q hq; rw [hc q hq, hc0, add_zero]
    have hfill := fill (ρ := 0) le_rfl hr hΩ (h := h) (fun q h4 h5 => by
      have hq : q ≠ (t : ℂ) := fun h6 => by rw [h6] at h4; simp at h4
      obtain ⟨h7, h8⟩ := hdisc q (by rw [mem_ball, dist_eq_norm]; exact h5) hq
      exact hloc q h7 h8) (fun q _ _ => nondeg hm.pos hR0 hz hl' q)
    refine (hl_cont hr hΩ).congr ?_
    filter_upwards [ball_mem_nhds (t : ℂ) hr2] with q hq
    by_cases hqt : q = (t : ℂ)
    · rw [hqt, hl_zero hr hΩ]; simp only [h]
      rw [if_pos ⟨k, by rw [← hsp]; exact hk⟩]
    · refine (hfill q ?_ (by rw [← dist_eq_norm]; exact hq)).symm
      rw [zero_pow two_ne_zero]; exact norm_pos_iff.2 (sub_ne_zero.2 hqt)
  · simp only [h]; split_ifs <;> first | exact le_refl _ | exact abs_nonneg _
  · simp only [h]; rw [if_pos ⟨k, hk⟩]

end DNPOS
