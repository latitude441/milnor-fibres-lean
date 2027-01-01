/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PerConst
public import Library.MilnorTools.SlopeStar

@[expose] public section

/-!
# Periods as integrals on the real axis, and the bound of the period around 0 (type D)

HAND PROOF. Let `g` be the branch of the square root of `φ(p) = ∏ (p² - z_k²)^m / p^(2m)` in the upper half-plane, for real `z`, and let `θ² = ±1`.
(1) `sqrt_cont`, `gg_contc`: the principal root is continuous on the closed upper half-plane, so `g` is continuous there outside 0.
(2) `bdry_int`: if `H' = θ g` in the upper half-plane and `Im H` has the limits `v_a`, `v_b` at `a`, `b > 0`, then `v_b - v_a = ∫_a^b Im(θ g)`. Integrate along the segment at the height `ε` and let `ε → 0`; the integrand is continuous on a compact set.
(3) `prim_self`: the primitive that belongs to the functional `l = z` is `(m (n - 1) + 1) H - p θ g`. This is the identity for the kernel at `l = z` (`kk_self`). At a real point where `φ` has the sign of `θ²`, `θ g` is real (`PP.real`), so the second term has no imaginary part. So the period of `z` between two such points is `m (n - 1) + 1` times the difference of the limits of `Im H` (`self_lim`), and by (2) it is this number times an integral (`flat_int`).
(4) `gg_bd`: if all `|z_k| ≤ M`, `|p| ≤ 2M` and one `|z_k| ≤ 3|p|`, then `|g(p)| ≤ (10 M²)^(nm)`. Each factor is at most `10 M²`, and the denominator is cancelled by the factor of this `z_k`.
(5) `inner_bd`: with `|z_k| = 2τ`, use (4) on the path in the upper half-plane from `τ` to `-τ` around 0, whose length is at most `6τ`. So the period between `τ` and `-τ` is at most `(m (n - 1) + 1) (10 M²)^(nm) 6τ`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

/-- closed upper half plane -/
def cH : Set ℂ := {p | 0 ≤ p.im}

theorem sqrt_cont {w : ℂ} (_hw : w ∈ cH) : ContinuousWithinAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) cH w := by
  by_cases h : 0 ≤ w.re ∨ w.im ≠ 0
  · exact (Complex.continuousAt_cpow_const_of_re_pos h (by norm_num)).continuousWithinAt
  · push Not at h
    have h0 : w ≠ 0 := fun h1 => by rw [h1] at h; simp at h
    have h1 : ContinuousWithinAt Complex.log cH w := Complex.continuousWithinAt_log_of_re_neg_of_im_zero h.1 h.2
    have h2 : ContinuousWithinAt (fun w => Complex.exp (Complex.log w * (1 / 2 : ℂ))) cH w := (h1.mul continuousWithinAt_const).cexp
    refine h2.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero h0 _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with q hq using Complex.cpow_def_of_ne_zero hq _

theorem gg_contc (m : ℕ) (z : RV n) : ContinuousOn (gg m z) (cH ∩ {p | p ≠ 0}) := by
  rintro p ⟨hp, hp0⟩
  have hs : ∀ a : ℝ, ContinuousWithinAt (fun p : ℂ => (p + a) ^ (1 / 2 : ℂ)) cH p := fun a => by
    have h1 : p + a ∈ cH := by show 0 ≤ (p + a).im; simpa using (show 0 ≤ p.im from hp)
    exact ContinuousWithinAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ)) (f := fun p : ℂ => p + a) (t := cH) (sqrt_cont h1) (by fun_prop : Continuous fun p : ℂ => p + a).continuousWithinAt
      (fun q hq => by show 0 ≤ (q + a).im; simpa using (show 0 ≤ q.im from hq))
  have hk : ∀ k, ContinuousWithinAt (fun p : ℂ => (p - z k) ^ (1 / 2 : ℂ) * (p + z k) ^ (1 / 2 : ℂ)) cH p := fun k => by
    have := hs (-(z k))
    simp only [Complex.ofReal_neg, ← sub_eq_add_neg] at this
    exact this.mul (hs (z k))
  have h2 : ContinuousWithinAt (fun p : ℂ => ∏ k, ((p - z k) ^ (1 / 2 : ℂ) * (p + z k) ^ (1 / 2 : ℂ))) cH p := tendsto_finsetProd _ fun k _ => hk k
  exact ((h2.div continuousWithinAt_id hp0).pow m).mono inter_subset_left

theorem up_lim (t : ℝ) : Tendsto (fun ε : ℝ => (t : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝[UH] (t : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun ε : ℝ => (t : ℂ) + ε * Complex.I := by fun_prop
    have h := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    show 0 < ((t : ℂ) + ε * Complex.I).im
    simpa using hε

/-- **Boundary values as an integral on the real axis.** -/
theorem bdry_int {m : ℕ} {z : RV n} {θ : ℂ} {H : ℂ → ℂ} (hH : ∀ p ∈ UH, HasDerivAt H (θ * gg m z p) p) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {va vb : ℝ}
    (la : Tendsto (fun p => (H p).im) (𝓝[UH] (a : ℂ)) (𝓝 va)) (lb : Tendsto (fun p => (H p).im) (𝓝[UH] (b : ℂ)) (𝓝 vb)) :
    vb - va = ∫ t in a..b, (θ * gg m z t).im := by
  let pt : ℝ × ℝ → ℂ := fun q => ((max a q.2 : ℝ) : ℂ) + ((max q.1 0 : ℝ) : ℂ) * Complex.I
  have hpt : Continuous pt := by fun_prop
  have hptm : ∀ q, pt q ∈ cH ∩ {p | p ≠ 0} := fun q => by
    have h1 : (pt q).im = max q.1 0 := by simp [pt]
    have h2 : (pt q).re = max a q.2 := by simp [pt]
    refine ⟨by show 0 ≤ (pt q).im; rw [h1]; exact le_max_right _ _, fun h => ?_⟩
    rw [h] at h2; have := le_max_left a q.2; simp at h2; linarith
  have hF : Continuous fun q : ℝ × ℝ => (θ * gg m z (pt q)).im :=
    Complex.continuous_im.comp (continuous_const.mul ((gg_contc m z).comp_continuous hpt hptm))
  let G : ℝ → ℝ := fun ε => ∫ t in a..b, (θ * gg m z (pt (ε, t))).im
  have hG : Continuous G := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun ε t => (θ * gg m z (pt (ε, t))).im) hF a b
  have h1 : ∀ ε : ℝ, 0 < ε → G ε = (H (b + ε * Complex.I)).im - (H (a + ε * Complex.I)).im := by
    intro ε hε
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (H (t + ε * Complex.I)).im) (fun t ht => ?_) ((hF.comp (Continuous.prodMk_right ε)).intervalIntegrable _ _)
    rw [uIcc_of_le hab] at ht
    have h2 : pt (ε, t) = (t : ℂ) + ε * Complex.I := by simp only [pt]; rw [max_eq_right ht.1, max_eq_left hε.le]
    have h3 : (t : ℂ) + ε * Complex.I ∈ UH := by show 0 < ((t : ℂ) + ε * Complex.I).im; simpa using hε
    rw [h2]
    have h4 : HasDerivAt (fun t : ℝ => (t : ℂ) + ε * Complex.I) 1 t := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const _
    have h5 := (hH _ h3).comp t h4
    rw [mul_one] at h5
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h5
  have h2 : Tendsto G (𝓝[>] 0) (𝓝 (vb - va)) := by
    refine ((lb.comp (up_lim b)).sub (la.comp (up_lim a))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using (h1 ε hε).symm
  have h3 := tendsto_nhds_unique h2 (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [h3]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  simp only [pt]; rw [max_eq_right ht.1, max_self]; simp

/-- a primitive of the root, and the primitive for `l = z` -/
theorem prim_self (hn : 1 ≤ n) (m : ℕ) (z : RV n) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) : ∃ H : ℂ → ℂ, (∀ p ∈ UH, HasDerivAt H (θ * gg m z p) p) ∧
    PD m z z θ ς (fun p => ((m * (n - 1 : ℕ) + 1 : ℝ) : ℂ) * H p - p * (θ * gg m z p)) := by
  obtain ⟨H, hH⟩ := UH_prim (F := fun p => θ * gg m z p) ((gg_diff m z).const_mul θ)
  refine ⟨H, hH, hθ, hς, fun p hp => ?_⟩
  have h1 := kk_self hn m (UH_ne hp) (fun k => sub_ne_zero.2 (UH_reg hp z k))
  refine (((hH p hp).const_mul _).sub ((hasDerivAt_id p).mul ((gg_dp m z hp).const_mul θ))).congr_deriv ?_
  push_cast; simp only [id]
  linear_combination (-(θ * gg m z p)) * h1

theorem PP.real {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) {t : ℝ} (h : PP m z ς t) : (θ * gg m z t).im = 0 := by
  have h1 : (θ * gg m z t) ^ 2 = ς * phi m (Zc z) t := by rw [mul_pow, gg_sq, hθ]
  have h2 := h.ps
  have h3 : (phi m (Zc z) t).im = 0 := by
    have := phi_conj m z t; rw [Complex.conj_ofReal] at this; exact Complex.conj_eq_iff_im.1 this.symm
  rw [← h1] at h2
  have h4 : ((θ * gg m z t) ^ 2).im = 0 := by rw [h1]; simp [h3]
  rw [sq, Complex.mul_im] at h4
  rw [sq, Complex.mul_re] at h2
  by_contra h5
  have h6 : (θ * gg m z t).re = 0 := by
    have : (θ * gg m z t).re * (θ * gg m z t).im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right h5
  rw [h6] at h2; nlinarith [sq_nonneg (θ * gg m z t).im]

/-- the boundary value for `l = z` -/
theorem self_lim (hn : 1 ≤ n) {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) : ∃ H : ℂ → ℂ, (∀ p ∈ UH, HasDerivAt H (θ * gg m z p) p) ∧
    ∃ v : ℝ → ℝ, (∀ t, PP m z ς t → Tendsto (fun p => (H p).im) (𝓝[UH] (t : ℂ)) (𝓝 (v t))) ∧
      ∀ t₁ t₂, PP m z ς t₁ → PP m z ς t₂ → Per m z θ t₁ t₂ z = (m * (n - 1 : ℕ) + 1) * (v t₁ - v t₂) := by
  obtain ⟨H, hH, hP⟩ := prim_self hn m z hθ hς
  set κ : ℝ := m * (n - 1 : ℕ) + 1 with hκ
  have hκ0 : κ ≠ 0 := by positivity
  set U : ℂ → ℂ := fun p => (κ : ℂ) * H p - p * (θ * gg m z p) with hU
  refine ⟨H, hH, fun t => VV U t / κ, fun t ht => ?_, fun t₁ t₂ h1 h2 => ?_⟩
  · have h1 := ht.lim hP
    have h2 : Tendsto (fun p : ℂ => (p * (θ * gg m z p)).im) (𝓝[UH] (t : ℂ)) (𝓝 0) := by
      have h3 : ContinuousWithinAt (fun p : ℂ => (p * (θ * gg m z p)).im) (cH ∩ {p | p ≠ 0}) t :=
        Complex.continuous_im.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.mul (continuousWithinAt_const.mul (gg_contc m z t ⟨by simp [cH], by show (t : ℂ) ≠ 0; exact_mod_cast ht.ne⟩)))
      have h4 : ((t : ℂ) * (θ * gg m z t)).im = 0 := by rw [Complex.im_ofReal_mul, ht.real hθ, mul_zero]
      have h5 := h3.tendsto.mono_left (nhdsWithin_mono (t : ℂ) (fun p hp => ⟨(show 0 < p.im from hp).le, UH_ne hp⟩ : UH ⊆ cH ∩ {p | p ≠ 0}))
      simp only [h4] at h5; exact h5
    have h6 := (h1.add h2).div_const κ
    rw [add_zero] at h6
    refine h6.congr fun p => ?_
    simp only [hU]; rw [Complex.sub_im, Complex.im_ofReal_mul]; field_simp; ring
  · rw [Per_eq hP h1 h2]; field_simp

/-- **The flat function of a period field.** -/
theorem flat_int (hn : 1 ≤ n) {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {t₁ t₂ : ℝ} (h1 : PP m z ς t₁) (h2 : PP m z ς t₂) (h0 : 0 < t₂) (h : t₂ ≤ t₁) :
    Per m z θ t₁ t₂ z = (m * (n - 1 : ℕ) + 1) * ∫ t in t₂..t₁, (θ * gg m z t).im := by
  obtain ⟨H, hH, v, hv, hP⟩ := self_lim hn (m := m) (z := z) hθ hς
  rw [hP _ _ h1 h2, bdry_int hH h0 h (hv _ h2) (hv _ h1)]

/-- a bound of the root -/
theorem gg_bd (m : ℕ) {M : ℝ} (hM : 1 ≤ M) {z : RV n} (hz : ∀ k, |z k| ≤ M) {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ ≤ 2 * M) (k₀ : Fin n) (hk : |z k₀| ≤ 3 * ‖p‖) :
    ‖gg m z p‖ ≤ (10 * M ^ 2) ^ (n * m) := by
  classical
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have nz : ∀ k, ‖(Zc z k) ^ 2‖ = |z k| ^ 2 := fun k => by simp [Zc]
  have h1 : ∀ k, ‖p ^ 2 - Zc z k ^ 2‖ ≤ 10 * M ^ 2 := fun k => by
    refine (norm_sub_le _ _).trans ?_
    rw [nz, norm_pow]
    have := pow_le_pow_left₀ (abs_nonneg _) (hz k) 2
    have := pow_le_pow_left₀ (norm_nonneg _) hp 2
    nlinarith
  have h2 : ‖p ^ 2 - Zc z k₀ ^ 2‖ ≤ 10 * M ^ 2 * ‖p‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [nz, norm_pow]
    have := pow_le_pow_left₀ (abs_nonneg _) hk 2
    have h3 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    nlinarith [sq_nonneg ‖p‖]
  have hK : 1 ≤ 10 * M ^ 2 := by have : 1 ≤ M ^ 2 := one_le_pow₀ hM; linarith
  have h3 : ∏ k, ‖p ^ 2 - Zc z k ^ 2‖ ≤ (10 * M ^ 2) ^ n * ‖p‖ ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have h4 : ∏ k ∈ Finset.univ.erase k₀, ‖p ^ 2 - Zc z k ^ 2‖ ≤ (10 * M ^ 2) ^ (n - 1) := by
      calc _ ≤ ∏ k ∈ Finset.univ.erase k₀, (10 * M ^ 2) := by gcongr with k; exact h1 k
        _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h5 : n = (n - 1) + 1 := by have := k₀.pos; omega
    calc _ ≤ (10 * M ^ 2 * ‖p‖ ^ 2) * (10 * M ^ 2) ^ (n - 1) := by gcongr
      _ = _ := by conv_rhs => rw [h5]
                  ring
  have h6 : ‖gg m z p‖ ^ 2 ≤ ((10 * M ^ 2) ^ (n * m)) := by
    rw [← norm_pow, gg_sq]
    unfold phi
    rw [norm_div, norm_prod, norm_pow, div_le_iff₀ (by positivity)]
    simp only [norm_pow]
    rw [Finset.prod_pow, pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) h3 m
  have h7 : (1 : ℝ) ≤ (10 * M ^ 2) ^ (n * m) := one_le_pow₀ hK
  by_contra h8
  push Not at h8
  nlinarith

/-- **The period around `0` is small.** -/
theorem inner_bd (hn : 1 ≤ n) {m : ℕ} {M : ℝ} (hM : 1 ≤ M) {z : RV n} (hz : ∀ k, |z k| ≤ M) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) (k₀ : Fin n) {τ : ℝ} (hτ : 0 < τ) (hk : |z k₀| = 2 * τ)
    (h1 : PP m z ς τ) (h2 : PP m z ς (-τ)) : |Per m z θ τ (-τ) z| ≤ (m * (n - 1 : ℕ) + 1) * ((10 * M ^ 2) ^ (n * m) * (6 * τ)) := by
  obtain ⟨H, hH, v, hv, hP⟩ := self_lim hn (m := m) (z := z) hθ hς
  rw [hP _ _ h1 h2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m * (n - 1 : ℕ) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set K := (10 * M ^ 2) ^ (n * m) with hK
  have hK0 : 0 ≤ K := by positivity
  have hτM : 2 * τ ≤ M := by rw [← hk]; exact hz k₀
  have hθ1 : ‖θ‖ = 1 := by
    have h3 : ‖θ‖ ^ 2 = 1 := by rw [← norm_pow, hθ]; rcases hς with h | h <;> rw [h] <;> simp
    nlinarith [norm_nonneg θ]
  have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ p q : ℂ, p ∈ UH → q ∈ UH → |p.re| ≤ τ → |q.re| ≤ τ → p.im ≤ τ → q.im ≤ τ → τ ≤ s * p.re + p.im → τ ≤ s * q.re + q.im → ‖H q - H p‖ ≤ K * ‖q - p‖ := by
    intro s hs p q hp hq a1 a2 a3 a4 a5 a6
    let A : Set ℂ := {p | 0 < p.im} ∩ {p | p.im ≤ τ} ∩ ({p | -τ ≤ p.re} ∩ {p | p.re ≤ τ}) ∩ {p | τ ≤ s * p.re + p.im}
    have hA : Convex ℝ A := by
      refine (((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_le τ)).inter ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _))).inter ?_
      intro x hx y hy c d hc hd hcd
      have hx' : τ ≤ s * x.re + x.im := hx
      have hy' : τ ≤ s * y.re + y.im := hy
      show τ ≤ s * (c • x + d • y).re + (c • x + d • y).im
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx' hc, mul_le_mul_of_nonneg_left hy' hd]
    refine hA.norm_image_sub_le_of_norm_hasDerivWithin_le (f := H) (f' := fun p => θ * gg m z p) (fun x (hx : x ∈ A) => (hH x hx.1.1.1).hasDerivWithinAt) (fun x hx => ?_)
      ⟨⟨⟨hp, a3⟩, (abs_le.1 a1).1, (abs_le.1 a1).2⟩, a5⟩ ⟨⟨⟨hq, a4⟩, (abs_le.1 a2).1, (abs_le.1 a2).2⟩, a6⟩
    obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, b5⟩ := hx
    have b1' : 0 < x.im := b1
    have b2' : x.im ≤ τ := b2
    have b3' : -τ ≤ x.re := b3
    have b4' : x.re ≤ τ := b4
    have b5' : τ ≤ s * x.re + x.im := b5
    have c1 := Complex.abs_re_le_norm x
    have c2 := Complex.abs_im_le_norm x
    have c3 : s * x.re ≤ |x.re| := by rcases hs with h | h <;> rw [h]; exacts [by rw [one_mul]; exact le_abs_self _, by rw [neg_one_mul]; exact neg_le_abs _]
    have c4 : x.im ≤ ‖x‖ := (le_abs_self _).trans c2
    have c5 : ‖x‖ ≤ 2 * M := (Complex.norm_le_abs_re_add_abs_im x).trans (by
      rw [abs_of_pos b1']; have := abs_le.2 ⟨b3', b4'⟩; linarith)
    rw [norm_mul, hθ1, one_mul]
    refine gg_bd m hM hz (UH_ne b1) c5 k₀ ?_
    have c6 : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have c7 : τ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
      have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> ring
      have : (s * x.re + x.im) ^ 2 ≤ 2 * (x.re ^ 2 + x.im ^ 2) := by nlinarith [sq_nonneg (s * x.re - x.im)]
      nlinarith
    rw [hk]
    nlinarith [norm_nonneg x]
  let P : ℝ → ℂ := fun ε => (τ : ℂ) + ε * Complex.I
  let Q : ℝ → ℂ := fun ε => ((-τ : ℝ) : ℂ) + ε * Complex.I
  have hlim : Tendsto (fun ε => |(H (P ε)).im - (H (Q ε)).im|) (𝓝[>] 0) (𝓝 |v τ - v (-τ)|) :=
    (((hv _ h1).comp (up_lim τ)).sub ((hv _ h2).comp (up_lim (-τ)))).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hτ] with ε hε
  let i₀ : ℂ := (τ : ℂ) * Complex.I
  have e1 : (P ε).re = τ := by simp [P]
  have e2 : (P ε).im = ε := by simp [P]
  have e3 : (Q ε).re = -τ := by simp [Q]
  have e4 : (Q ε).im = ε := by simp [Q]
  have e5 : i₀.re = 0 := by simp [i₀]
  have e6 : i₀.im = τ := by simp [i₀]
  have g1 := hside 1 (Or.inl rfl) i₀ (P ε) (by show 0 < i₀.im; rw [e6]; exact hτ) (by show 0 < (P ε).im; rw [e2]; exact hε.1) (by rw [e5]; simpa using hτ.le) (by rw [e1, abs_of_pos hτ]) e6.le (by rw [e2]; exact hε.2)
    (by rw [e5, e6]; linarith) (by rw [e1, e2]; linarith [hε.1])
  have g2 := hside (-1) (Or.inr rfl) i₀ (Q ε) (by show 0 < i₀.im; rw [e6]; exact hτ) (by show 0 < (Q ε).im; rw [e4]; exact hε.1) (by rw [e5]; simpa using hτ.le) (by rw [e3, abs_neg, abs_of_pos hτ]) e6.le (by rw [e4]; exact hε.2)
    (by rw [e5, e6]; linarith) (by rw [e3, e4]; linarith [hε.1])
  have n1 : ‖P ε - i₀‖ ≤ 3 * τ := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [Complex.sub_re, Complex.sub_im, e1, e2, e5, e6, sub_zero, abs_of_pos hτ, abs_of_nonpos (by linarith [hε.2])]; linarith [hε.1])
  have n2 : ‖Q ε - i₀‖ ≤ 3 * τ := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [Complex.sub_re, Complex.sub_im, e3, e4, e5, e6, sub_zero, abs_neg, abs_of_pos hτ, abs_of_nonpos (by linarith [hε.2])]; linarith [hε.1])
  have g3 : (H (P ε)).im - (H (Q ε)).im = ((H (P ε) - H i₀) - (H (Q ε) - H i₀)).im := by simp
  rw [g3]
  refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left n1 hK0, mul_le_mul_of_nonneg_left n2 hK0]

end DNPOS
