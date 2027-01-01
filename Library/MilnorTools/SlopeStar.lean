/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SlopeBound

@[expose] public section

/-!
# A height along a ray and the bound of its slope (type D)

HAND PROOF. Let `φ(p) = ∏_k (p² - z_k²)^m / p^(2m)`, let `k(z, l; p) = ∑_k l_k v_k(p)` with `v_k = -m z_k / (p² - z_k²)`, and let `κ = m(n - 1) + 1`. A height is a function `h ≥ 0` that is locally `|Im w|` with `w'² = f`.
(1) `kk_self`: `k(z, z; p) + 1 + p L(p) = κ`, where `L = -m/p + ∑_k m p / (p² - z_k²)`. This is the sum over `k` of `(-m z_k² + m p²)/(p² - z_k²) = m`.
(2) `HV.scalar`: a height for the functional `l` gives one for the functional `l = e z + y` in the scalar form `φ(p)(e κ + k(z, y; p))²`. Outside the zeros of `φ` the primitive changes by a term with the factor `e p √φ` (`corr`), and (1) gives its derivative. At a zero of `φ` the new height is set to `0`. It is at most `h(p) + |e| |p| √|φ(p)|`, and both terms go to `0` there, so it is continuous.
(3) `ray_est`: let `h` be continuous on the segment `ζ + t u`, `t₁ ≤ t ≤ ρ`, `|u| = 1`, with `h = 0` at `t₁` and `|f| ≤ C²/(t - t₁)`. Then the slope of `h` is at most `|w'| ≤ C/√(t - t₁)`. The comparison lemma for functions with a bounded right slope gives `h(ζ + ρ u) ≤ h(ζ + t₂ u) + 2C(√(ρ - t₁) - √(t₂ - t₁))` for each `t₂ > t₁`. Let `t₂ → t₁`: `h(ζ + ρ u) ≤ 2C √(ρ - t₁)`.
(4) `slope_star`: if `|φ| ≤ D σ`, `|z_k|/|q² - z_k²| ≤ D/σ` and `|y_k| ≤ D` with `0 < σ ≤ 1`, then `|k(z, y; q)| ≤ n m D²/σ`, and so `|φ (e κ + k)²|` is at most `(√D (|e κ| + n m D²))²/σ`. This is the bound that (3) needs.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem kk_self (hn : 1 ≤ n) (m : ℕ) {z : Fin n → ℂ} {p : ℂ} (hp : p ≠ 0) (h : ∀ k, p ^ 2 - z k ^ 2 ≠ 0) : kk m z z p + 1 + p * LL m z p = m * (n - 1 : ℕ) + 1 := by
  have h1 : kk m z z p + p * ∑ k, m * p / (p ^ 2 - z k ^ 2) = m * n := by
    unfold kk vk
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)), z k * (-(m * z k) / (p ^ 2 - z k ^ 2)) + p * (m * p / (p ^ 2 - z k ^ 2)) = m := by
      intro k _
      have := h k
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff this]; ring
    rw [Finset.sum_congr rfl h2]; simp; ring
  unfold LL
  rw [mul_add]
  have h3 : p * -(m / p : ℂ) = -m := by field_simp
  rw [h3]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast at h1
  linear_combination h1

/-- the scalar number `κ` -/
noncomputable def kp (n m : ℕ) : ℂ := m * (n - 1 : ℕ) + 1

/-- Scalar form of a height: the functional is `e z + y` with a small `y`. -/
structure HS (m : ℕ) (e : ℂ) (z y : Fin n → ℂ) (h : ℂ → ℝ) : Prop where
  cont : ∀ p, p ≠ 0 → ContinuousAt h p
  nonneg : ∀ p, 0 ≤ h p
  zero : ∀ p k, p ^ 2 = z k ^ 2 → h p = 0
  loc : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ z k ^ 2) → Loc (fun p => phi m z p * (e * kp n m + kk m z y p) ^ 2) h p

theorem HV.scalar (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℂ} (hz : Sp R z) (hl : l ≠ 0) (H : HV m z l) (e : ℂ) :
    ∃ h, HS m e z (fun k => l k - e * z k) h := by
  classical
  obtain ⟨h, H⟩ := H
  let K : Set ℂ := {p | p ≠ 0 ∧ ∀ k, p ^ 2 ≠ z k ^ 2}
  have hK : IsOpen K := by
    have : K = {p | p ≠ 0} ∩ ⋂ k, {p | p ^ 2 ≠ z k ^ 2} := by ext; simp [K]
    rw [this]
    exact isOpen_ne.inter (isOpen_iInter_of_finite fun k => isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨h', h1, h2, h3⟩ := corr hm hR hz hl H hK (fun p hp => hp) (Q := fun p => e * p) (ρ := fun _ => 1) (κ := fun p => e * kp n m + kk m z (fun k => l k - e * z k) p) (by
    intro p hp
    have h4 := kk_self hn m hp.1 (fun k => sub_ne_zero.2 (hp.2 k))
    have h5 : kk m z (fun k => l k - e * z k) p = kk m z l p - e * kk m z z p := by
      have := kk_add m z l z 1 (-e) p
      rw [one_mul, one_smul, neg_mul, ← sub_eq_add_neg] at this
      rw [← this]; congr 1; funext k; simp [sub_eq_add_neg]
    refine ((hasDerivAt_id p).const_mul e).congr_deriv ?_
    rw [h5]; unfold kp; linear_combination e * h4)
  let h'' : ℂ → ℝ := fun p => if p ∈ K then h' p else 0
  have hbd : ∀ p, h'' p ≤ h p + ‖e‖ * ‖p‖ * Real.sqrt ‖phi m z p‖ := by
    intro p
    by_cases hp : p ∈ K
    · simp only [h'', if_pos hp]
      obtain ⟨w, g, h4, h5⟩ := h3 p hp
      rw [h5.self_of_nhds, h4.ev.self_of_nhds.1]
      have h6 : ‖g p‖ = Real.sqrt ‖phi m z p‖ := by
        rw [← h4.ev.self_of_nhds.2.2, norm_pow, Real.sqrt_sq (norm_nonneg _)]
      rw [Complex.add_im]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, h6]; ring
    · simp only [h'', if_neg hp]
      have := H.nonneg p; positivity
  have hnn : ∀ p, 0 ≤ h'' p := fun p => by simp only [h'']; split_ifs; exacts [h1 p, le_refl _]
  have hz0 : ∀ p k, p ^ 2 = z k ^ 2 → h'' p = 0 := fun p k hk => by simp only [h'']; rw [if_neg]; exact fun h => h.2 k hk
  have hloc : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ z k ^ 2) → Loc (fun p => phi m z p * (e * kp n m + kk m z (fun k => l k - e * z k) p) ^ 2) h'' p := fun p hp h0 =>
    (h2 p ⟨hp, h0⟩).congr (Eventually.of_forall fun q => by simp) (by filter_upwards [hK.mem_nhds (⟨hp, h0⟩ : p ∈ K)] with q hq; simp only [h'', if_pos hq])
  refine ⟨h'', fun p hp => ?_, hnn, hz0, hloc⟩
  by_cases h0 : ∀ k, p ^ 2 ≠ z k ^ 2
  · exact (hloc p hp h0).cont
  · push Not at h0
    obtain ⟨k, hk⟩ := h0
    unfold ContinuousAt
    rw [hz0 p k hk]
    refine squeeze_zero hnn hbd ?_
    have h4 : phi m z p = 0 := by
      unfold phi; rw [Finset.prod_eq_zero (Finset.mem_univ k), zero_div]
      rw [hk, sub_self, zero_pow (by omega)]
    have h5 := (H.cont p hp).tendsto.add (((continuous_const.mul continuous_norm).tendsto p : Tendsto (fun p : ℂ => ‖e‖ * ‖p‖) (𝓝 p) _).mul
      ((phi_an (m := m) (z := z) hp).continuousAt.norm.sqrt).tendsto)
    rw [H.zero p k hk, h4] at h5
    simpa using h5

/-- **The height along a ray**, with an integrable bound of the slope. -/
theorem ray_est {f : ℂ → ℂ} {h : ℂ → ℝ} {ζ u : ℂ} (hu : ‖u‖ = 1) {t₁ ρ C : ℝ} (ht : t₁ < ρ) (hC : 0 ≤ C) (hcont : ∀ t ∈ Icc t₁ ρ, ContinuousAt h (ζ + t * u))
    (h0 : h (ζ + t₁ * u) = 0) (hloc : ∀ t ∈ Ioc t₁ ρ, Loc f h (ζ + t * u)) (hb : ∀ t ∈ Ioc t₁ ρ, ‖f (ζ + t * u)‖ ≤ C ^ 2 / (t - t₁)) :
    h (ζ + ρ * u) ≤ 2 * C * Real.sqrt (ρ - t₁) := by
  let γ : ℝ → ℂ := fun t => ζ + t * u
  have hγ : Continuous γ := by fun_prop
  have hγd : ∀ t, HasDerivAt γ u t := fun t => by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u).const_add ζ
    simpa [γ] using this
  have hU : ContinuousOn (fun t => h (γ t)) (Icc t₁ ρ) := fun t ht => ((hcont t ht).comp_of_eq hγ.continuousAt rfl).continuousWithinAt
  have key : ∀ t₂ ∈ Ioo t₁ ρ, h (γ ρ) ≤ h (γ t₂) + (2 * C * Real.sqrt (ρ - t₁) - 2 * C * Real.sqrt (t₂ - t₁)) := by
    intro t₂ ht₂
    have hs : ∀ t ∈ Icc t₂ ρ, 0 < t - t₁ := fun t ht => by linarith [ht.1, ht₂.1]
    have hBd : ∀ t ∈ Icc t₂ ρ, HasDerivAt (fun t => h (γ t₂) + (2 * C * Real.sqrt (t - t₁) - 2 * C * Real.sqrt (t₂ - t₁))) (C / Real.sqrt (t - t₁)) t := by
      intro t ht
      have h1 := (((hasDerivAt_id t).sub_const t₁).sqrt (hs t ht).ne').const_mul (2 * C)
      refine ((h1.sub_const _).const_add _).congr_deriv ?_
      simp only [id]
      field_simp
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => h (γ t)) (a := t₂) (b := ρ) (hU.mono (Icc_subset_Icc_left ht₂.1.le))
      (B := fun t => h (γ t₂) + (2 * C * Real.sqrt (t - t₁) - 2 * C * Real.sqrt (t₂ - t₁))) (B' := fun t => C / Real.sqrt (t - t₁)) (by simp)
      (fun t ht => (hBd t ht).continuousAt.continuousWithinAt) (fun t ht => (hBd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (fun t ht r hr => ?_) (right_mem_Icc.2 ht₂.2.le)
    have ht' : t ∈ Ioc t₁ ρ := ⟨ht₂.1.trans_le ht.1, ht.2.le⟩
    obtain ⟨w, hw, hq⟩ := hloc t ht'
    have hd : HasDerivAt (fun s => w (γ s)) (deriv w (γ t) * u) t := HasDerivAt.comp_of_eq t hw.differentiableAt.hasDerivAt (hγd t) rfl
    have hn : ‖deriv w (γ t) * u‖ < r := by
      refine lt_of_le_of_lt ?_ hr
      rw [norm_mul, hu, mul_one, le_div_iff₀ (Real.sqrt_pos.2 (hs t ⟨ht.1, ht.2.le⟩))]
      refine le_of_sq_le_sq ?_ hC
      rw [mul_pow, Real.sq_sqrt (hs t ⟨ht.1, ht.2.le⟩).le, ← norm_pow, hq.self_of_nhds.2]
      have := hb t ht'
      rwa [le_div_iff₀ (hs t ⟨ht.1, ht.2.le⟩)] at this
    have h3 := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t)).1 (hd.hasDerivWithinAt (s := Ioi t))
    have h4 : ∀ᶠ z in 𝓝[>] t, ‖slope (fun s => w (γ s)) t z‖ < r := h3.norm.eventually (gt_mem_nhds hn)
    have h5 : ∀ᶠ z in 𝓝[>] t, h (γ z) = |(w (γ z)).im| := (hγ.continuousAt.eventually (hq.mono fun q h6 => h6.1)).filter_mono nhdsWithin_le_nhds
    refine ((h4.and h5).and self_mem_nhdsWithin).frequently.mono fun z hz => ?_
    obtain ⟨⟨h6, h7⟩, h8⟩ := hz
    have h9 : 0 < z - t := sub_pos.2 h8
    refine lt_of_le_of_lt ?_ h6
    rw [slope_def_field, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h9, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h9.le)
    rw [h7, hq.self_of_nhds.1]
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hlim : Tendsto (fun t₂ => h (γ t₂) + (2 * C * Real.sqrt (ρ - t₁) - 2 * C * Real.sqrt (t₂ - t₁))) (𝓝[>] t₁) (𝓝 (h (γ t₁) + (2 * C * Real.sqrt (ρ - t₁) - 2 * C * Real.sqrt (t₁ - t₁)))) := by
    refine Tendsto.add ?_ ?_
    · exact ((hcont t₁ ⟨le_refl _, ht.le⟩).comp_of_eq hγ.continuousAt rfl).tendsto.mono_left nhdsWithin_le_nhds
    · exact ((by fun_prop : Continuous fun t₂ : ℝ => 2 * C * Real.sqrt (ρ - t₁) - 2 * C * Real.sqrt (t₂ - t₁)).tendsto t₁).mono_left nhdsWithin_le_nhds
  have h2 := ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT ht] with t₂ ht₂ using key t₂ ht₂)
  have h3 : h (γ t₁) = 0 := h0
  rw [h3, sub_self, Real.sqrt_zero] at h2
  simpa using h2

/-- the bound of the slope -/
theorem slope_star {m : ℕ} {e : ℂ} {z y : Fin n → ℂ} {q : ℂ} {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hD : 0 ≤ D) (h1 : ‖phi m z q‖ ≤ D * σ)
    (h2 : ∀ k, ‖z k‖ / ‖q ^ 2 - z k ^ 2‖ ≤ D / σ) (h3 : ∀ k, ‖y k‖ ≤ D) :
    ‖phi m z q * (e * kp n m + kk m z y q) ^ 2‖ ≤ (Real.sqrt D * (‖e * kp n m‖ + n * m * D ^ 2)) ^ 2 / σ := by
  have h4 : ‖kk m z y q‖ ≤ n * m * D ^ 2 / σ := by
    unfold kk vk
    refine (norm_sum_le _ _).trans ?_
    have h5 : ∀ k ∈ (Finset.univ : Finset (Fin n)), ‖y k * (-(m * z k) / (q ^ 2 - z k ^ 2))‖ ≤ m * D ^ 2 / σ := by
      intro k _
      rw [norm_mul, norm_div, norm_neg, norm_mul, Complex.norm_natCast, mul_div_assoc]
      calc _ ≤ D * (m * (D / σ)) := mul_le_mul (h3 k) (mul_le_mul_of_nonneg_left (h2 k) (Nat.cast_nonneg m)) (by positivity) hD
        _ = _ := by ring
    refine (Finset.sum_le_sum h5).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h5 : ‖e * kp n m + kk m z y q‖ ≤ (‖e * kp n m‖ + n * m * D ^ 2) / σ := by
    refine (norm_add_le _ _).trans ?_
    rw [add_div]
    refine add_le_add ?_ h4
    rw [le_div_iff₀ hσ]
    nlinarith [norm_nonneg (e * kp n m)]
  rw [norm_mul, norm_pow, mul_pow, Real.sq_sqrt hD]
  calc _ ≤ D * σ * ((‖e * kp n m‖ + n * m * D ^ 2) / σ) ^ 2 := by gcongr
    _ = _ := by field_simp

end DNPOS
