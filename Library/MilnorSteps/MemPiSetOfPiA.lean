/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PowEqZeroIffOfPos

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 8.5.

HAND PROOF

Lemma 8.5. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $x^{(\nu)}\in\Pi_{n,m}$ converge to $x$, and let $\delta$ be a path between two zeros $z,z'$ of $\phi_x$ without a zero in its interior. As a small detour around a point that is neither a zero nor a pole does not change the integral, we may assume that $\delta$ avoids $0$ in its interior. Let $\eps>0$ be small. We change $\delta$ in the $\eps$-discs around its ends such that it becomes a path $\delta_\nu$ between zeros of $\phi_{x^{(\nu)}}$. At an end $z\neq0$ there is a zero of $\phi_{x^{(\nu)}}$ near $z$, and the $g_{x^{(\nu)}}$ are bounded near $z$. If $z=0$, then $a=a(x)\ge2$ coordinates of $x^{(\nu)}$ tend to $0$. Let $y$ be one of them of the largest modulus. If $y\ne0$, let $\delta_\nu$ start at $y$ and stay in $|p|\ge|y|$ near its start. There $|g_{x^{(\nu)}}(p)|\le c\,|p|^{-m}|p|^{am}\leq c$. If $y=0$, then $0$ is a zero of $\phi_{x^{(\nu)}}$ and the same bound holds. So $\int_{\delta_\nu}g_{x^{(\nu)}}dp$ and $\int_\delta g_x\,dp$ differ, up to sign, by at most $c'\eps$ for large $\nu$, with $c'$ independent of $\eps$. The first integral is real. So the second one is real.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLZ1.PiSet_isClosed` (Lemma 8.5). The theorem is for each `n` and each `m ≥ 1`.
  AI reader verdict: SAME, Lemma 8.5: Closed in C^n for all n and all m >= 1. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology

open scoped Interval

/-- the weaker condition that uses only the paths that avoid `0` in their interior -/
def PiA {n : ℕ} (m : ℕ) (x : Fin n → ℂ) : Prop :=
  ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath (phi m x) (pole x) δ g s t →
    phi m x (δ s) = 0 → phi m x (δ t) = 0 → (∀ τ ∈ Ioo s t, δ τ ≠ 0) → (val δ g s t).im = 0

/-- short paths from a point near a zero `z` of `φ_{x₀}` to a zero of `φ_x`, `x` near `x₀` -/
theorem end_path {n m : ℕ} (hm : m ≠ 0) (x₀ : Fin n → ℂ) (z : ℂ) (hz : phi m x₀ z = 0)
    (hzp : z ∉ pole x₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ ρ₀ > 0, ∀ ρ r : ℝ, 0 < ρ → ρ ≤ ρ₀ → 0 < r → ∀ᶠ x in 𝓝 x₀, ∀ q : ℂ,
      (z = 0 → r ≤ ‖q‖) → ‖q - z‖ < ρ → phi m x q ≠ 0 →
      ∃ (δ g : ℝ → ℂ) (a b : ℝ), IsPath (phi m x) (pole x) δ g a b ∧ phi m x (δ a) = 0 ∧ δ b = q ∧
        (∀ τ ∈ Ioo a b, δ τ ≠ 0) ∧ ‖val δ g a b‖ ≤ M * ρ := by
  have fin : ∀ (x : Fin n → ℂ) (y q : ℂ) (M ρ : ℝ), 0 ≤ M → phi m x y = 0 → y ∉ pole x → phi m x q ≠ 0 →
      ‖q - y‖ ≤ 2 * ρ → (∀ τ ∈ Ioc (0:ℝ) 1, y + τ * (q - y) ≠ 0) →
      (∀ τ ∈ Icc (0:ℝ) 1, ‖phi m x (y + τ * (q - y))‖ ≤ M ^ 2) →
      ∃ (δ g : ℝ → ℂ) (a b : ℝ), IsPath (phi m x) (pole x) δ g a b ∧ phi m x (δ a) = 0 ∧ δ b = q ∧
        (∀ τ ∈ Ioo a b, δ τ ≠ 0) ∧ ‖val δ g a b‖ ≤ (2 * M) * ρ := by
    intro x y q M ρ hM hy hyp hq hqy h0 hb
    obtain ⟨a, g, ha, hp, hza, hv⟩ := exists_path_segment m x y q (by
      intro τ hτ
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h]; simpa using hyp
      · exact fun hh => h0 τ ⟨h, hτ.2⟩ hh.1) hy M hb hM
    refine ⟨_, g, a, 1, hp, hza, by push_cast; ring, fun τ hτ => h0 τ ⟨lt_of_le_of_lt ha.1 hτ.1, hτ.2.le⟩,
      hv.trans ?_⟩
    nlinarith
  have near : ∀ᶠ x in 𝓝 x₀, ∀ k, ‖x k‖ ≤ ‖x₀ k‖ + 1 := by
    rw [eventually_all]; intro k
    have : Tendsto (fun x : Fin n → ℂ => ‖x k‖) (𝓝 x₀) (𝓝 ‖x₀ k‖) :=
      ((continuous_apply k).norm).tendsto x₀
    exact (this.eventually (gt_mem_nhds (by linarith : ‖x₀ k‖ < ‖x₀ k‖ + 1))).mono fun x hx => hx.le
  by_cases hz0 : z = 0
  ·
    subst hz0
    have h2 : 2 ≤ zc x₀ := two_le_zc x₀ hzp hz
    set S := Finset.univ.filter (fun k => x₀ k = 0) with hS
    have hcS : S.card = zc x₀ := rfl
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    set B : ℝ := 3 ^ (m * zc x₀) * ∏ k ∈ Finset.univ.filter (fun k => x₀ k ≠ 0), (1 + (‖x₀ k‖ + 1) ^ 2) ^ m with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨2 * Real.sqrt B, by positivity, 1, one_pos, fun ρ r hρ hρ1 hr => ?_⟩
    have small : ∀ᶠ x in 𝓝 x₀, ∀ k ∈ S, ‖x k‖ ≤ r := by
      rw [Finset.eventually_all]; intro k hk
      have : Tendsto (fun x : Fin n → ℂ => ‖x k‖) (𝓝 x₀) (𝓝 ‖x₀ k‖) :=
        ((continuous_apply k).norm).tendsto x₀
      have hk0 : x₀ k = 0 := (Finset.mem_filter.1 hk).2
      rw [hk0, norm_zero] at this
      exact (this.eventually (gt_mem_nhds hr)).mono fun x hx => hx.le
    filter_upwards [near, small] with x hx1 hx2 q hq1 hq2 hq3
    have hq1 := hq1 rfl
    rw [sub_zero] at hq2
    obtain ⟨k₀, hk₀, hmax⟩ := S.exists_max_image (fun k => ‖x k‖) hSne
    obtain ⟨y, hy2, hyn, hyre⟩ : ∃ y : ℂ, y ^ 2 = x k₀ ^ 2 ∧ ‖y‖ = ‖x k₀‖ ∧ 0 ≤ (y * (starRingEnd ℂ) q).re := by
      rcases le_total 0 (x k₀ * (starRingEnd ℂ) q).re with h | h
      · exact ⟨x k₀, rfl, rfl, h⟩
      · exact ⟨- x k₀, by ring, norm_neg _, by rw [neg_mul, neg_re]; linarith⟩
    have hyq : ‖y‖ ≤ ‖q‖ := by rw [hyn]; exact (hx2 k₀ hk₀).trans hq1
    have hqpos : 0 < ‖q‖ := lt_of_lt_of_le hr hq1
    have hseg : ∀ τ ∈ Icc (0:ℝ) 1, ‖y + τ * (q - y)‖ ^ 2 =
        (1 - τ) ^ 2 * ‖y‖ ^ 2 + τ ^ 2 * ‖q‖ ^ 2 + 2 * τ * (1 - τ) * (y * (starRingEnd ℂ) q).re := by
      intro τ _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring
    have hylow : ∀ τ ∈ Icc (0:ℝ) 1, ‖y‖ ^ 2 ≤ 2 * ‖y + τ * (q - y)‖ ^ 2 := by
      intro τ hτ
      rw [hseg τ hτ]
      have h1 : 0 ≤ 2 * τ * (1 - τ) * (y * (starRingEnd ℂ) q).re :=
        mul_nonneg (mul_nonneg (by linarith [hτ.1]) (by linarith [hτ.2])) hyre
      have h2 : ‖y‖ ^ 2 ≤ ‖q‖ ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg τ), sq_nonneg (2 * τ - 1), sq_nonneg ‖y‖,
        mul_nonneg (sq_nonneg (2*τ-1)) (sq_nonneg ‖y‖)]
    have hyz : phi m x y = 0 := by
      by_cases hy0 : y = 0
      · rw [hy0]
        apply phi_zero_eq_zero hm
        refine h2.trans (hcS ▸ Finset.card_le_card ?_)
        intro k hk
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have := hmax k hk
        rw [← hyn, hy0, norm_zero] at this
        exact norm_le_zero_iff.1 this
      · exact (phi_eq_zero_iff hm x hy0).2 ⟨k₀, hy2⟩
    have hyp : y ∉ pole x := by
      rintro ⟨hy0, h0⟩
      refine absurd h0 ((zc_pos_iff x).2 ⟨k₀, ?_⟩)
      rw [hy0, norm_zero] at hyn; exact norm_eq_zero.1 hyn.symm
    refine fin x y q (Real.sqrt B) ρ (Real.sqrt_nonneg _) hyz hyp hq3 ?_ ?_ ?_
    · refine (norm_sub_le _ _).trans ?_; linarith
    · intro τ hτ h0
      have h3 := hseg τ ⟨hτ.1.le, hτ.2⟩
      rw [h0, norm_zero] at h3
      have h1 : 0 ≤ 2 * τ * (1 - τ) * (y * (starRingEnd ℂ) q).re :=
        mul_nonneg (mul_nonneg (by linarith [hτ.1]) (by linarith [hτ.2])) hyre
      have h4 : 0 < τ ^ 2 * ‖q‖ ^ 2 := by have := hτ.1; positivity
      have h5 : 0 ≤ (1 - τ) ^ 2 * ‖y‖ ^ 2 := by positivity
      rw [zero_pow two_ne_zero] at h3
      linarith
    · intro τ hτ
      rw [Real.sq_sqrt hB0]
      set p := y + τ * (q - y) with hp
      have hp1 : ‖p‖ ≤ 1 := by
        have : ‖p‖ ^ 2 ≤ ‖q‖ ^ 2 := by
          have hab : (y * (starRingEnd ℂ) q).re ≤ ‖y‖ * ‖q‖ := by
            refine (Complex.re_le_norm _).trans ?_; rw [norm_mul, Complex.norm_conj]
          have h1 : 2 * τ * (1 - τ) * (y * (starRingEnd ℂ) q).re ≤ 2 * τ * (1 - τ) * (‖y‖ * ‖q‖) :=
            mul_le_mul_of_nonneg_left hab (mul_nonneg (by linarith [hτ.1]) (by linarith [hτ.2]))
          rw [hseg τ hτ]
          have h2 : (1 - τ) * ‖y‖ + τ * ‖q‖ ≤ ‖q‖ := by nlinarith [hτ.1, hτ.2]
          have h3 : 0 ≤ (1 - τ) * ‖y‖ + τ * ‖q‖ :=
            add_nonneg (mul_nonneg (by linarith [hτ.2]) (norm_nonneg _)) (mul_nonneg hτ.1 (norm_nonneg _))
          nlinarith [mul_le_mul h2 h2 h3 (norm_nonneg q)]
        have := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
        linarith
      by_cases hp0 : p = 0
      · have hy0 : y = 0 := by
          have := hylow τ hτ
          rw [← hp, hp0, norm_zero] at this
          have : ‖y‖ ^ 2 = 0 := le_antisymm (by simpa using this) (sq_nonneg _)
          exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
        rw [hp0, ← hy0, hyz, norm_zero]; exact hB0
      · rw [phi_eq m x hp0, norm_mul, norm_zpow, norm_prod,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => x₀ k = 0)]
        have hpp : 0 < ‖p‖ := norm_pos_iff.2 hp0
        have b1 : ∏ k ∈ S, ‖(p ^ 2 - x k ^ 2) ^ m‖ ≤ (3 * ‖p‖ ^ 2) ^ (m * zc x₀) := by
          rw [pow_mul, ← hcS, ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => ?_
          rw [norm_pow]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, norm_pow]
          have h6 : ‖x k‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [hyn]; gcongr; exact hmax k hk
          have := hylow τ hτ
          linarith
        have b2 : ∏ k ∈ Finset.univ.filter (fun k => ¬ x₀ k = 0), ‖(p ^ 2 - x k ^ 2) ^ m‖ ≤
            ∏ k ∈ Finset.univ.filter (fun k => x₀ k ≠ 0), (1 + (‖x₀ k‖ + 1) ^ 2) ^ m := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => ?_
          rw [norm_pow]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, norm_pow]
          gcongr
          · nlinarith [norm_nonneg p]
          · exact hx1 k
        have b3 : ‖p‖ ^ (-(2 * (m : ℤ))) * (3 * ‖p‖ ^ 2) ^ (m * zc x₀) ≤ 3 ^ (m * zc x₀) := by
          rw [mul_pow, mul_left_comm]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hpp.ne']
          have : (0 : ℤ) ≤ -(2 * (m : ℤ)) + ((2 * (m * zc x₀) : ℕ) : ℤ) := by
            push_cast
            have h7 : (2 : ℤ) ≤ zc x₀ := by exact_mod_cast h2
            have h8 : (0 : ℤ) ≤ m := by positivity
            nlinarith
          obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le this
          rw [hN, zpow_natCast]
          exact pow_le_one₀ hpp.le hp1
        calc _ ≤ ‖p‖ ^ (-(2 * (m : ℤ))) * ((3 * ‖p‖ ^ 2) ^ (m * zc x₀) * _) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 ?_ (by positivity)) (by positivity)
              exact Finset.prod_nonneg fun _ _ => norm_nonneg _
          _ ≤ _ := by
              rw [← mul_assoc, hB]
              exact mul_le_mul_of_nonneg_right b3 (by positivity)
  ·
    obtain ⟨k, hk⟩ := (phi_eq_zero_iff hm x₀ hz0).1 hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨e, he, hze⟩ : ∃ e : ℂ, e ^ 2 = 1 ∧ z = e * x₀ k := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h | h
      · exact ⟨1, by norm_num, by rw [h]; ring⟩
      · exact ⟨-1, by norm_num, by rw [h]; ring⟩
    set B : ℝ := (‖z‖ / 2) ^ (-(2 * (m : ℤ))) * ∏ k, ((2 * ‖z‖) ^ 2 + (‖x₀ k‖ + 1) ^ 2) ^ m with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨2 * Real.sqrt B, by positivity, ‖z‖ / 2, by positivity, fun ρ r hρ hρ1 hr => ?_⟩
    have small : ∀ᶠ x in 𝓝 x₀, ‖e * x k - z‖ < ρ := by
      have : Tendsto (fun x : Fin n → ℂ => ‖e * x k - z‖) (𝓝 x₀) (𝓝 ‖e * x₀ k - z‖) :=
        (((continuous_const.mul (continuous_apply k)).sub continuous_const).norm).tendsto x₀
      rw [← hze, sub_self, norm_zero] at this
      exact this.eventually (gt_mem_nhds hρ)
    filter_upwards [near, small] with x hx1 hx2 q hq1 hq2 hq3
    set y := e * x k with hy
    have hball : ∀ τ ∈ Icc (0:ℝ) 1, ‖y + τ * (q - y) - z‖ < ρ := by
      intro τ hτ
      have h1 : y + τ * (q - y) - z = ((1 - τ : ℝ) : ℂ) * (y - z) + ((τ : ℝ) : ℂ) * (q - z) := by
        push_cast; ring
      rw [h1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hτ.1,
        Real.norm_of_nonneg (by linarith [hτ.2])]
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h]; simpa using hx2
      · nlinarith [hτ.2, mul_lt_mul_of_pos_left hq2 h, mul_le_mul_of_nonneg_left hx2.le (by linarith [hτ.2] : 0 ≤ 1 - τ)]
    have hlow : ∀ τ ∈ Icc (0:ℝ) 1, ‖z‖ / 2 ≤ ‖y + τ * (q - y)‖ ∧ ‖y + τ * (q - y)‖ ≤ 2 * ‖z‖ := by
      intro τ hτ
      have h1 := hball τ hτ
      have h2 := norm_sub_norm_le z (y + τ * (q - y))
      have h3 := norm_sub_norm_le (y + τ * (q - y)) z
      rw [norm_sub_rev] at h2
      constructor <;> linarith
    have hne : ∀ τ ∈ Icc (0:ℝ) 1, y + τ * (q - y) ≠ 0 := fun τ hτ => by
      have := (hlow τ hτ).1
      exact norm_pos_iff.1 (by linarith)
    have hy0 : y ≠ 0 := by simpa using hne 0 (by simp)
    refine fin x y q (Real.sqrt B) ρ (Real.sqrt_nonneg _) ((phi_eq_zero_iff hm x hy0).2 ⟨k, by rw [hy, mul_pow, he, one_mul]⟩)
      (fun h => hy0 h.1) hq3 ?_ (fun τ hτ => hne τ ⟨hτ.1.le, hτ.2⟩) ?_
    · have : q - y = (q - z) - (y - z) := by ring
      rw [this]; refine (norm_sub_le _ _).trans ?_; linarith
    · intro τ hτ
      obtain ⟨hl, hu⟩ := hlow τ hτ
      rw [Real.sq_sqrt hB0, phi_eq m x (hne τ hτ), norm_mul, norm_zpow, norm_prod, hB]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      · rw [zpow_neg, zpow_neg]
        gcongr
        have : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
        rw [this, zpow_natCast, zpow_natCast]; gcongr
      · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
        rw [norm_pow]; gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, norm_pow]; gcongr
        exact hx1 k

set_option maxHeartbeats 1600000 in
/-- The limit argument: paths for `x₀` are limits of paths for the `x i`. -/
theorem limit_path {n m : ℕ} (hm : m ≠ 0) (x₀ : Fin n → ℂ) (x : ℕ → Fin n → ℂ) (c : ℕ → ℂ)
    (hx : Tendsto x atTop (𝓝 x₀)) (hc : Tendsto c atTop (𝓝 0)) (hP : ∀ i, PiA m (x i))
    {δ g : ℝ → ℂ} {s t : ℝ} (h : IsPath (phi m x₀) (pole x₀) δ g s t) (hst : s < t)
    (h1 : phi m x₀ (δ s) = 0) (h2 : phi m x₀ (δ t) = 0)
    (hz0 : (δ s = 0 ∨ δ t = 0) → ∀ τ ∈ Ioo s t, δ τ ≠ 0)
    (hav : ∀ i, ∀ τ ∈ Ioo s t, δ τ + c i ≠ 0)
    (hu : ∀ s' t', s < s' → t' < t → ∀ κ > 0, ∀ᶠ i in atTop, ∀ τ ∈ Icc s' t',
      ‖phi m (x i) (δ τ + c i) - phi m x₀ (δ τ)‖ < κ) : (val δ g s t).im = 0 := by
  obtain ⟨M₁, hM₁, ρ₁, hρ₁, E₁⟩ := end_path hm x₀ (δ s) h1 (h.pole s ⟨le_rfl, h.le⟩)
  obtain ⟨M₂, hM₂, ρ₂, hρ₂, E₂⟩ := end_path hm x₀ (δ t) h2 (h.pole t ⟨h.le, le_rfl⟩)
  obtain ⟨F, C₀, hF⟩ := h.pw
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h.gcont
  set C := max C₀ 0 with hC
  set G := max G₀ 0 with hG
  have hC0 : 0 ≤ C := le_max_right _ _
  have hG0 : 0 ≤ G := le_max_right _ _
  have hderiv : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo s t → ‖deriv δ τ‖ ≤ C := by
    filter_upwards [F.countable_toSet.ae_notMem volume] with τ h3 h4
    exact (hF τ h4 (by simpa using h3)).2.trans (le_max_left _ _)
  have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ s ∧ τ ≠ t := by
    filter_upwards [(countable_singleton s).ae_notMem volume, (countable_singleton t).ae_notMem volume] with τ h3 h4
    exact ⟨by simpa using h3, by simpa using h4⟩
  have hgb : ∀ τ ∈ Icc s t, ‖g τ‖ ≤ G := fun τ hτ => (hG₀ τ hτ).trans (le_max_left _ _)
  have main : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ρ ≤ ρ₁ → ρ ≤ ρ₂ →
      |(val δ g s t).im| ≤ (M₁ + M₂ + 2 * (G * C) + C * |t - s|) * ρ := by
    intro ρ hρ hρ1 hρa hρb
    obtain ⟨s', t', hs', ht', hs't', hds, hdt, hsl, htl⟩ : ∃ s' t', s < s' ∧ t' < t ∧ s' ≤ t' ∧
        ‖δ s' - δ s‖ < ρ / 2 ∧ ‖δ t' - δ t‖ < ρ / 2 ∧ s' - s ≤ ρ ∧ t - t' ≤ ρ := by
      have c1 : ∀ᶠ τ in 𝓝[>] s, ‖δ τ - δ s‖ < ρ / 2 := by
        have : Tendsto (fun τ => ‖δ τ - δ s‖) (𝓝[>] s) (𝓝 ‖δ s - δ s‖) := by
          have hh := (h.cont s ⟨le_rfl, h.le⟩).mono_left (nhdsWithin_Icc_eq_nhdsGE hst ▸ nhdsWithin_mono s Ioi_subset_Ici_self : 𝓝[>] s ≤ 𝓝[Icc s t] s)
          exact (hh.sub tendsto_const_nhds).norm
        rw [sub_self, norm_zero] at this
        exact this.eventually (gt_mem_nhds (by linarith))
      have c2 : ∀ᶠ τ in 𝓝[<] t, ‖δ τ - δ t‖ < ρ / 2 := by
        have : Tendsto (fun τ => ‖δ τ - δ t‖) (𝓝[<] t) (𝓝 ‖δ t - δ t‖) := by
          have hh := (h.cont t ⟨h.le, le_rfl⟩).mono_left
            (nhdsWithin_Icc_eq_nhdsLE hst ▸ nhdsWithin_mono t Iio_subset_Iic_self : 𝓝[<] t ≤ 𝓝[Icc s t] t)
          exact (hh.sub tendsto_const_nhds).norm
        rw [sub_self, norm_zero] at this
        exact this.eventually (gt_mem_nhds (by linarith))
      have c3 : ∀ᶠ τ in 𝓝[>] s, τ ∈ Ioo s (min ((s + t) / 2) (s + ρ)) :=
        Ioo_mem_nhdsGT (lt_min (by linarith) (by linarith))
      have c4 : ∀ᶠ τ in 𝓝[<] t, τ ∈ Ioo (max ((s + t) / 2) (t - ρ)) t :=
        Ioo_mem_nhdsLT (max_lt (by linarith) (by linarith))
      obtain ⟨s', a1, a2, a3⟩ := (c1.and c3).exists
      obtain ⟨t', b1, b2, b3⟩ := (c2.and c4).exists
      have := a3.trans_le (min_le_left _ _)
      have := a3.trans_le (min_le_right _ _)
      have := (le_max_left _ _).trans_lt b2
      have := (le_max_right _ _).trans_lt b2
      exact ⟨s', t', a2, b3, by linarith, a1, b1, by linarith, by linarith⟩
    have hsub : Icc s' t' ⊆ Ioo s t := fun τ hτ => ⟨hs'.trans_le hτ.1, hτ.2.trans_lt ht'⟩
    have hsub' : Icc s' t' ⊆ Icc s t := hsub.trans Ioo_subset_Icc_self
    obtain ⟨κ, hκ, hκ2⟩ : ∃ κ > 0, ∀ τ ∈ Icc s' t', κ ≤ ‖phi m x₀ (δ τ)‖ := by
      have hco : ContinuousOn (fun τ => ‖g τ ^ 2‖) (Icc s' t') := ((h.gcont.mono hsub').pow 2).norm
      obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs't') hco
      refine ⟨‖g τ₀ ^ 2‖, ?_, fun τ hτ => ?_⟩
      · rw [h.root τ₀ (hsub' hτ₀)]; exact norm_pos_iff.2 (h.free _ (hsub hτ₀))
      · rw [← h.root τ (hsub' hτ)]; exact hmin hτ
    obtain ⟨η, hη, hη1, hηr⟩ : ∃ η > 0, η ≤ 1/2 ∧ ∀ w : ℂ, ‖w - 1‖ < η → ‖w ^ (1/2 : ℂ) - 1‖ < ρ / (G + 1) := by
      have : ContinuousAt (fun w : ℂ => w ^ (1/2 : ℂ)) 1 :=
        continuousAt_id.cpow continuousAt_const (by simp)
      obtain ⟨η, hη, h3⟩ := Metric.continuousAt_iff.1 this (ρ / (G + 1)) (by positivity)
      refine ⟨min η (1/2), by positivity, min_le_right _ _, fun w hw => ?_⟩
      have := h3 (x := w) (by rw [dist_eq_norm]; exact hw.trans_le (min_le_left _ _))
      simpa [dist_eq_norm] using this
    have r1 : ∃ r > 0, (δ s = 0 → ∀ᶠ i in atTop, r ≤ ‖δ s' + c i‖) := by
      by_cases h0 : δ s = 0
      · have h3 : 0 < ‖δ s'‖ := norm_pos_iff.2 (hz0 (Or.inl h0) s' (hsub ⟨le_rfl, hs't'⟩))
        refine ⟨‖δ s'‖ / 2, by positivity, fun _ => ?_⟩
        have : Tendsto (fun i => ‖δ s' + c i‖) atTop (𝓝 ‖δ s' + 0‖) := (tendsto_const_nhds.add hc).norm
        rw [add_zero] at this
        exact (this.eventually (lt_mem_nhds (by linarith : ‖δ s'‖ / 2 < ‖δ s'‖))).mono fun i hi => hi.le
      · exact ⟨1, one_pos, fun h => absurd h h0⟩
    have r2 : ∃ r > 0, (δ t = 0 → ∀ᶠ i in atTop, r ≤ ‖δ t' + c i‖) := by
      by_cases h0 : δ t = 0
      · have h3 : 0 < ‖δ t'‖ := norm_pos_iff.2 (hz0 (Or.inr h0) t' (hsub ⟨hs't', le_rfl⟩))
        refine ⟨‖δ t'‖ / 2, by positivity, fun _ => ?_⟩
        have : Tendsto (fun i => ‖δ t' + c i‖) atTop (𝓝 ‖δ t' + 0‖) := (tendsto_const_nhds.add hc).norm
        rw [add_zero] at this
        exact (this.eventually (lt_mem_nhds (by linarith : ‖δ t'‖ / 2 < ‖δ t'‖))).mono fun i hi => hi.le
      · exact ⟨1, one_pos, fun h => absurd h h0⟩
    obtain ⟨r₁, hr₁, hr₁'⟩ := r1
    obtain ⟨r₂, hr₂, hr₂'⟩ := r2
    have r1' : ∀ᶠ i in atTop, δ s = 0 → r₁ ≤ ‖δ s' + c i‖ := by
      by_cases h0 : δ s = 0
      · exact (hr₁' h0).mono fun i hi _ => hi
      · exact Eventually.of_forall fun i h => absurd h h0
    have r2' : ∀ᶠ i in atTop, δ t = 0 → r₂ ≤ ‖δ t' + c i‖ := by
      by_cases h0 : δ t = 0
      · exact (hr₂' h0).mono fun i hi _ => hi
      · exact Eventually.of_forall fun i h => absurd h h0
    have hcs : ∀ᶠ i in atTop, ‖c i‖ < ρ / 2 := by
      have := hc.norm; rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds (by linarith))
    obtain ⟨i, e1, e2, e3, e4, e5, e6⟩ := ((hx.eventually (E₁ ρ r₁ hρ hρa hr₁)).and
      ((hx.eventually (E₂ ρ r₂ hρ hρb hr₂)).and (r1'.and (r2'.and (hcs.and
        (hu s' t' hs' ht' (κ * η) (by positivity))))))).exists
    set φi := phi m (x i) with hφi
    set R : ℝ → ℂ := fun τ => φi (δ τ + c i) / phi m x₀ (δ τ) with hR
    have hR1 : ∀ τ ∈ Icc s' t', ‖R τ - 1‖ < η := by
      intro τ hτ
      have h3 : phi m x₀ (δ τ) ≠ 0 := h.free τ (hsub hτ)
      have h4 : R τ - 1 = (φi (δ τ + c i) - phi m x₀ (δ τ)) / phi m x₀ (δ τ) := by
        rw [hR]; field_simp
      rw [h4, norm_div, div_lt_iff₀ (norm_pos_iff.2 h3)]
      have := e6 τ hτ
      nlinarith [hκ2 τ hτ]
    have hRs : ∀ τ ∈ Icc s' t', R τ ∈ slitPlane := by
      intro τ hτ
      left
      have h3 := (Complex.abs_re_le_norm (R τ - 1)).trans_lt (hR1 τ hτ)
      have := (abs_lt.1 h3).1
      simp only [sub_re, one_re] at this
      linarith
    have hR0 : ∀ τ ∈ Icc s' t', R τ ≠ 0 := fun τ hτ => slitPlane_ne_zero (hRs τ hτ)
    set gi : ℝ → ℂ := fun τ => g τ * R τ ^ (1/2 : ℂ) with hgi
    have hδi0 : ∀ τ ∈ Icc s' t', δ τ + c i ≠ 0 := fun τ hτ => hav i τ (hsub hτ)
    have hdd : ∀ τ, deriv (fun τ => δ τ + c i) τ = deriv δ τ := fun τ => by simp
    have hcontR : ContinuousOn R (Icc s' t') := by
      have a1 : ContinuousOn (fun τ => φi (δ τ + c i)) (Icc s' t') := by
        intro τ hτ
        have := (phi_differentiableAt m (x i) (p := δ τ + c i) (fun hh => hδi0 τ hτ hh.1)).continuousAt
        exact this.comp_continuousWithinAt (f := fun τ => δ τ + c i) (((h.cont.mono hsub') τ hτ).add continuousWithinAt_const)
      have a2 : ContinuousOn (fun τ => phi m x₀ (δ τ)) (Icc s' t') :=
        ((h.gcont.mono hsub').pow 2).congr fun τ hτ => (h.root τ (hsub' hτ)).symm
      exact a1.div a2 fun τ hτ => h.free τ (hsub hτ)
    have mid : IsPath φi (pole (x i)) (fun τ => δ τ + c i) gi s' t' := by
      refine ⟨hs't', (h.cont.mono hsub').add continuousOn_const, ⟨F, C₀, fun τ hτ hn => ?_⟩, ?_, ?_, ?_, ?_⟩
      · have := hF τ (hsub (Ioo_subset_Icc_self hτ)) hn
        exact ⟨this.1.add contDiffAt_const, by rw [hdd]; exact this.2⟩
      · exact (h.gcont.mono hsub').mul (hcontR.cpow continuousOn_const hRs)
      · intro τ hτ
        have h3 : phi m x₀ (δ τ) ≠ 0 := h.free τ (hsub hτ)
        rw [hgi]
        simp only
        rw [mul_pow, h.root τ (hsub' hτ), ← Complex.cpow_nat_mul]
        norm_num
        rw [hR]; field_simp
      · exact fun τ hτ hh => hδi0 τ hτ hh.1
      · intro τ hτ h0
        exact hR0 τ (Ioo_subset_Icc_self hτ) (by rw [hR]; simp [h0])
    have hφ1 : φi (δ s' + c i) ≠ 0 := fun h0 => hR0 s' ⟨le_rfl, hs't'⟩ (by rw [hR]; simp [h0])
    have hφ2 : φi (δ t' + c i) ≠ 0 := fun h0 => hR0 t' ⟨hs't', le_rfl⟩ (by rw [hR]; simp [h0])
    obtain ⟨d₁, k₁, a₁, b₁, p₁, z₁, q₁, n₁, v₁⟩ := e1 (δ s' + c i) e3
      (by have : δ s' + c i - δ s = (δ s' - δ s) + c i := by ring
          rw [this]; exact (norm_add_le _ _).trans_lt (by linarith)) hφ1
    obtain ⟨d₂, k₂, a₂, b₂, p₂, z₂, q₂, n₂, v₂⟩ := e2 (δ t' + c i) e4
      (by have : δ t' + c i - δ t = (δ t' - δ t) + c i := by ring
          rw [this]; exact (norm_add_le _ _).trans_lt (by linarith)) hφ2
    obtain ⟨k₁', p₁', hk₁, v₁'⟩ : ∃ k, IsPath φi (pole (x i)) d₁ k a₁ b₁ ∧ k b₁ = gi s' ∧ ‖val d₁ k a₁ b₁‖ ≤ M₁ * ρ := by
      have h3 : k₁ b₁ ^ 2 = gi s' ^ 2 := by
        rw [p₁.root b₁ ⟨p₁.le, le_rfl⟩, mid.root s' ⟨le_rfl, hs't'⟩, q₁]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact ⟨k₁, p₁, h4, v₁⟩
      · exact ⟨_, p₁.neg, by simp [h4], by rw [val_neg, norm_neg]; exact v₁⟩
    obtain ⟨k₂', p₂', hk₂, v₂'⟩ : ∃ k, IsPath φi (pole (x i)) d₂ k a₂ b₂ ∧ k b₂ = gi t' ∧ ‖val d₂ k a₂ b₂‖ ≤ M₂ * ρ := by
      have h3 : k₂ b₂ ^ 2 = gi t' ^ 2 := by
        rw [p₂.root b₂ ⟨p₂.le, le_rfl⟩, mid.root t' ⟨hs't', le_rfl⟩, q₂]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact ⟨k₂, p₂, h4, v₂⟩
      · exact ⟨_, p₂.neg, by simp [h4], by rw [val_neg, norm_neg]; exact v₂⟩
    have P₁ := p₁'.shift (b₁ - s')
    have V₁ := val_shift (δ := d₁) (g := k₁') (s := a₁) (t := b₁) (b₁ - s')
    have P₂ := p₂'.rev.shift (-b₂ - t')
    have V₂ := (val_shift (δ := fun τ => d₂ (-τ)) (g := fun τ => k₂' (-τ)) (s := -b₂) (t := -a₂) (-b₂ - t')).trans
      (val_rev (δ := d₂) (g := k₂') (s := a₂) (t := b₂))
    rw [show b₁ - (b₁ - s') = s' by ring] at P₁ V₁
    rw [show -b₂ - (-b₂ - t') = t' by ring] at P₂ V₂
    obtain ⟨Q, VQ⟩ := P₁.concat mid (by simp [q₁]) (by simp [hk₁]) (by
      show φi (d₁ (s' + (b₁ - s'))) ≠ 0
      rw [show s' + (b₁ - s') = b₁ by ring, q₁]; exact hφ1)
    have hQt : ∀ (u v : ℝ → ℂ), (if t' ≤ s' then u t' else v t') = v t' ∨ t' = s' := fun u v => by
      by_cases h3 : t' ≤ s'
      · right; linarith
      · left; simp [h3]
    have hQδ : (if t' ≤ s' then d₁ (t' + (b₁ - s')) else δ t' + c i) = δ t' + c i := by
      by_cases h3 : t' ≤ s'
      · have h4 : t' = s' := le_antisymm h3 hs't'
        rw [if_pos h3, h4, show s' + (b₁ - s') = b₁ by ring, q₁]
      · rw [if_neg h3]
    have hQg : (if t' ≤ s' then k₁' (t' + (b₁ - s')) else gi t') = gi t' := by
      by_cases h3 : t' ≤ s'
      · have h4 : t' = s' := le_antisymm h3 hs't'
        rw [if_pos h3, h4, show s' + (b₁ - s') = b₁ by ring, hk₁]
      · rw [if_neg h3]
    obtain ⟨Q', VQ'⟩ := Q.concat P₂ (by
        simp only [hQδ]; rw [show -(t' + (-b₂ - t')) = b₂ by ring, q₂])
      (by simp only [hQg]; rw [show -(t' + (-b₂ - t')) = b₂ by ring, hk₂])
      (by simp only [hQδ]; exact hφ2)
    have hla : a₁ - (b₁ - s') ≤ s' := P₁.le
    have hlb : t' ≤ -a₂ - (-b₂ - t') := P₂.le
    have real := hP i _ _ _ _ Q' (by
        simp only [show a₁ - (b₁ - s') ≤ t' by linarith, if_true, hla]
        rw [show a₁ - (b₁ - s') + (b₁ - s') = a₁ by ring]; exact z₁) (by
        by_cases h3 : -a₂ - (-b₂ - t') ≤ t'
        · have h4 : -a₂ - (-b₂ - t') = t' := le_antisymm h3 hlb
          have h5 : a₂ = b₂ := by linarith
          rw [h5] at z₂; exact absurd (q₂ ▸ z₂) hφ2
        · simp only [h3, if_false]
          rw [show -(-a₂ - (-b₂ - t') + (-b₂ - t')) = a₂ by ring]; exact z₂) (by
        intro τ hτ
        by_cases h3 : τ ≤ t'
        · simp only [h3, if_true]
          by_cases h4 : τ ≤ s'
          · simp only [h4, if_true]
            rcases h4.eq_or_lt with h5 | h5
            · rw [h5, show s' + (b₁ - s') = b₁ by ring, q₁]; exact hδi0 s' ⟨le_rfl, hs't'⟩
            · exact n₁ _ ⟨by linarith [hτ.1], by linarith⟩
          · simp only [h4, if_false]; exact hδi0 τ ⟨(not_le.1 h4).le, h3⟩
        · simp only [h3, if_false]
          exact n₂ _ ⟨by linarith [hτ.2], by linarith [not_le.1 h3]⟩)
    rw [VQ', VQ, V₁, V₂, add_im, add_im, neg_im] at real
    have hmidI : IntervalIntegrable (fun τ => g τ * deriv δ τ) volume s' t' :=
      h.integrable.mono_set (by rw [uIcc_of_le hs't', uIcc_of_le h.le]; exact hsub')
    have close : ‖val (fun τ => δ τ + c i) gi s' t' - val δ g s' t'‖ ≤ (ρ * C) * |t - s| := by
      have hmi := mid.integrable
      unfold val
      rw [← intervalIntegral.integral_sub hmi hmidI]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := ρ * C) ?_).trans ?_
      · filter_upwards [hderiv] with τ h3 h4
        rw [uIoc_of_le hs't'] at h4
        have h4 := Ioc_subset_Icc_self h4
        rw [hdd, ← sub_mul, norm_mul]
        refine mul_le_mul ?_ (h3 (hsub h4)) (norm_nonneg _) hρ.le
        have h5 : gi τ - g τ = g τ * (R τ ^ (1/2 : ℂ) - 1) := by rw [hgi]; ring
        rw [h5, norm_mul]
        have h6 := hηr _ (hR1 τ h4)
        rw [lt_div_iff₀ (by positivity)] at h6
        have h7 := hgb τ (hsub' h4)
        nlinarith [norm_nonneg (g τ), norm_nonneg (R τ ^ (1/2 : ℂ) - 1)]
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have ends : val δ g s t = val δ g s s' + val δ g s' t' + val δ g t' t := by
      unfold val
      rw [intervalIntegral.integral_add_adjacent_intervals, intervalIntegral.integral_add_adjacent_intervals]
      · exact h.integrable.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le h.le]; exact Icc_subset_Icc le_rfl (by linarith))
      · exact h.integrable.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le h.le]; exact Icc_subset_Icc (by linarith) le_rfl)
      · exact h.integrable.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le h.le]; exact Icc_subset_Icc le_rfl (by linarith))
      · exact hmidI
    have small : ∀ a b, s ≤ a → a ≤ b → b ≤ t → b - a ≤ ρ → ‖val δ g a b‖ ≤ G * C * ρ := by
      intro a b ha hab hb hl
      unfold val
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := G * C) ?_).trans ?_
      · filter_upwards [hderiv, hne] with τ h3 h5 h4
        rw [uIoc_of_le hab] at h4
        have h6 : τ ∈ Ioo s t := ⟨lt_of_le_of_ne (by linarith [h4.1]) h5.1.symm, lt_of_le_of_ne (by linarith [h4.2]) h5.2⟩
        rw [norm_mul]
        exact mul_le_mul (hgb τ (Ioo_subset_Icc_self h6)) (h3 h6) (norm_nonneg _) hG0
      · rw [abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
    have s1 := small s s' le_rfl hs'.le (by linarith) hsl
    have s2 := small t' t (by linarith) ht'.le le_rfl htl
    rw [ends, add_im, add_im]
    have t1 := (Complex.abs_im_le_norm _).trans s1
    have t2 := (Complex.abs_im_le_norm _).trans s2
    have t3 := (Complex.abs_im_le_norm _).trans close
    have t4 := (Complex.abs_im_le_norm _).trans v₁'
    have t5 := (Complex.abs_im_le_norm _).trans v₂'
    rw [sub_im] at t3
    rw [abs_le] at t1 t2 t3 t4 t5 ⊢
    have ee : (M₁ + M₂ + 2 * (G * C) + C * |t - s|) * ρ =
        M₁ * ρ + M₂ * ρ + 2 * (G * C * ρ) + ρ * C * |t - s| := by ring
    rw [ee]
    obtain ⟨t1a, t1b⟩ := t1
    obtain ⟨t2a, t2b⟩ := t2
    obtain ⟨t3a, t3b⟩ := t3
    obtain ⟨t4a, t4b⟩ := t4
    obtain ⟨t5a, t5b⟩ := t5
    constructor <;> linarith
  set K := M₁ + M₂ + 2 * (G * C) + C * |t - s| with hK
  have hK0 : 0 ≤ K := by positivity
  by_contra hne0
  have hpos : 0 < |(val δ g s t).im| := abs_pos.2 hne0
  set ρ := min (min 1 (min ρ₁ ρ₂)) (|(val δ g s t).im| / (2 * (K + 1))) with hρ
  have hρ0 : 0 < ρ := by positivity
  have := main ρ hρ0 ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h3 : ρ * (2 * (K + 1)) ≤ |(val δ g s t).im| := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  nlinarith

/-- a condition on the paths that avoid `0` is enough -/
theorem mem_PiSet_of_PiA {n m : ℕ} (hm : m ≠ 0) (x : Fin n → ℂ) (h : PiA m x) : x ∈ PiSet n m := by
  intro δ g s t hp h1 h2
  by_cases hav : ∀ τ ∈ Ioo s t, δ τ ≠ 0
  · exact h δ g s t hp h1 h2 hav
  push Not at hav
  obtain ⟨τ₀, hτ₀, h0⟩ := hav
  have hst : s < t := hτ₀.1.trans hτ₀.2
  have hpole : (0:ℂ) ∉ pole x := h0 ▸ hp.pole τ₀ (Ioo_subset_Icc_self hτ₀)
  have hpole' : ∀ p, p ∉ pole x := fun p hh => hpole ⟨rfl, hh.2⟩
  have hφ0 : phi m x 0 ≠ 0 := h0 ▸ hp.free τ₀ hτ₀
  obtain ⟨F, C, hF⟩ := hp.pw
  have hdense : Dense ((δ '' (Icc s t))ᶜ) := by
    have h3 : dimH (δ '' (Icc s t)) < Module.finrank ℝ ℂ := by
      have h4 : δ '' (Icc s t) ⊆ δ '' (Ioo s t \ F) ∪ δ '' ((F : Set ℝ) ∪ {s, t}) := by
        rw [← image_union]
        refine image_mono fun τ hτ => ?_
        by_cases h5 : τ ∈ (F : Set ℝ)
        · right; left; exact h5
        by_cases h6 : τ = s
        · right; right; simp [h6]
        by_cases h7 : τ = t
        · right; right; simp [h7]
        left
        exact ⟨⟨lt_of_le_of_ne hτ.1 (Ne.symm h6), lt_of_le_of_ne hτ.2 h7⟩, h5⟩
      refine (dimH_mono h4).trans_lt ?_
      rw [dimH_union]
      have h5 : dimH (δ '' ((F : Set ℝ) ∪ {s, t})) = 0 :=
        dimH_finite (((F.finite_toSet).union (Set.toFinite _)).image _)
      have h6 : dimH (δ '' (Ioo s t \ F)) ≤ 1 := by
        refine ((DifferentiableOn.dimH_image_le (𝕜 := ℝ) (E := ℝ) (F := ℂ) (f := δ) ?_)).trans ((dimH_mono (subset_univ _)).trans Real.dimH_univ.le)
        intro τ hτ
        exact ((hF τ hτ.1 (by simpa using hτ.2)).1.differentiableAt one_ne_zero).differentiableWithinAt
      rw [h5]
      refine (max_le h6 zero_le).trans_lt ?_
      rw [Complex.finrank_real_complex]; norm_num
    exact dense_compl_of_dimH_lt_finrank h3
  have hex : ∀ i : ℕ, ∃ c : ℂ, ‖c‖ < 1 / ((i : ℝ) + 1) ∧ ∀ τ ∈ Icc s t, δ τ + c ≠ 0 := by
    intro i
    obtain ⟨y, hy1, hy2⟩ := hdense.exists_dist_lt 0 (ε := 1 / ((i:ℝ) + 1)) (by positivity)
    refine ⟨-y, by rw [norm_neg]; simpa [dist_eq_norm] using hy2, fun τ hτ hh => hy1 ⟨τ, hτ, ?_⟩⟩
    linear_combination hh
  choose c hc1 hc2 using hex
  have hc : Tendsto c atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hc1 i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine limit_path hm x (fun _ => x) c tendsto_const_nhds hc (fun _ => h) hp hst h1 h2 ?_
    (fun i τ hτ => hc2 i τ (Ioo_subset_Icc_self hτ)) ?_
  · rintro (h3 | h3)
    · exact absurd (h3 ▸ h1) hφ0
    · exact absurd (h3 ▸ h2) hφ0
  · intro s' t' hs' ht' κ hκ
    have hcont : Continuous (phi m x) :=
      continuous_iff_continuousAt.2 fun p => (phi_differentiableAt m x (hpole' p)).continuousAt
    have hco : ContinuousOn (Function.uncurry (fun (a : ℂ) (τ : ℝ) => phi m x (δ τ + a))) (univ ×ˢ Icc s t) := by
      refine hcont.comp_continuousOn (ContinuousOn.add ?_ continuousOn_fst)
      exact hp.cont.comp continuousOn_snd fun z hz => hz.2
    obtain ⟨v, hv, hv2⟩ := isCompact_Icc.mem_uniformity_of_prod hco (mem_univ 0) (Metric.dist_mem_uniformity hκ)
    rw [nhdsWithin_univ] at hv
    filter_upwards [hc.eventually hv] with i hi τ hτ
    have := hv2 (c i) hi τ ⟨hs'.le.trans hτ.1, hτ.2.trans ht'.le⟩
    simpa [dist_eq_norm] using this

theorem PiA_of_mem {n m : ℕ} {x : Fin n → ℂ} (h : x ∈ PiSet n m) : PiA m x :=
  fun δ g s t hp h1 h2 _ => h δ g s t hp h1 h2

theorem PiSet_isClosed (n m : ℕ) (hm : 1 ≤ m) : IsClosed (PiSet n m) := by
  have hm0 : m ≠ 0 := by omega
  refine isClosed_of_closure_subset fun x₀ hx₀ => ?_
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_seq_limit.1 hx₀
  refine mem_PiSet_of_PiA hm0 x₀ fun δ g s t hp h1 h2 hav => ?_
  rcases hp.le.eq_or_lt with hst | hst
  · subst hst; simp [val]
  refine limit_path hm0 x₀ x (fun _ => 0) hx2 tendsto_const_nhds (fun i => PiA_of_mem (hx1 i)) hp hst h1 h2
    (fun _ => hav) (fun i τ hτ => by simpa using hav τ hτ) ?_
  intro s' t' hs' ht' κ hκ
  have hco : ContinuousOn (Function.uncurry (fun (x : Fin n → ℂ) (τ : ℝ) => phi m x (δ τ))) (univ ×ˢ Icc s' t') := by
    have : ContinuousOn (fun z : (Fin n → ℂ) × ℝ => (δ z.2) ^ (-(2 * (m : ℤ))) *
        ∏ k, ((δ z.2) ^ 2 - z.1 k ^ 2) ^ m) (univ ×ˢ Icc s' t') := by
      have hd : ContinuousOn (fun z : (Fin n → ℂ) × ℝ => δ z.2) (univ ×ˢ Icc s' t') :=
        (hp.cont.mono (Icc_subset_Icc hs'.le ht'.le)).comp continuousOn_snd fun z hz => hz.2
      refine (hd.zpow₀ _ fun z hz => Or.inl (hav z.2 ⟨hs'.trans_le hz.2.1, hz.2.2.trans_lt ht'⟩)).mul ?_
      refine continuousOn_finsetProd _ fun k _ => ((hd.pow 2).sub ?_).pow m
      exact ((continuous_apply k).comp continuous_fst).continuousOn.pow 2
    refine this.congr fun z hz => ?_
    exact phi_eq m z.1 (hav z.2 ⟨hs'.trans_le hz.2.1, hz.2.2.trans_lt ht'⟩)
  obtain ⟨v, hv, hv2⟩ := isCompact_Icc.mem_uniformity_of_prod hco (mem_univ x₀) (Metric.dist_mem_uniformity hκ)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hx2.eventually hv] with i hi τ hτ
  have := hv2 (x i) hi τ hτ
  simpa [dist_eq_norm] using this

end PLZ1
