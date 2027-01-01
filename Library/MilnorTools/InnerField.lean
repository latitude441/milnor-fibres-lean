/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NeBotRay

@[expose] public section

/-!
# The period fields of the gaps and their limits at the walls

HAND PROOF. The points `z` are in the open chamber `z_0 > z_1 > ...`, `z_i + z_j > 0`. A cut of type `c` is a `t > 0` that is smaller than exactly the first `c` coordinates and larger than the absolute values of the others (`Cut`). `Per m z θ t₁ t₂ l` is the period of `l` between two real points `t₁`, `t₂`.
(1) `Cut.btw`, `VV_cut`: the cuts of one type form an interval, and on it the boundary value of the height is constant. So the period depends only on the types of the cuts, not on the cuts.
(2) `cut1`, `cut2`: there are cuts just above `z_j` and just below `z_k` that depend continuously on `z`; they are the midpoints of neighbouring coordinates (or `z_j + 1`, `z_k / 2` at the ends).
(3) `field_gen`: let `τ₁`, `τ₂` be continuous admissible parameters on the convex part `ChP k` of the chamber where `z_k > 0`. The flat field `w` on the chamber whose value at the base point represents the linear form `l ↦ Per(l)` exists (`rf_exists`), and by `Per_flat` it represents the period at each point of `ChP k`.
(4) `gap_field`: (3) with the cuts of (2) for `k = j + 1`; by (1) each pair of cuts of the types `j` and `j + 2` gives the same period. `inner_field`: (3) for the last coordinate and the parameters `z_k / 2`, `-z_k / 2`.
(5) `gap_up`: the flat function `⟨z, w(z)⟩` is the period of `z` itself, and by `flat_int` it is `m(n-1) + 1` times the integral of the period form between the two cuts. By (1) the cuts can be moved to distances `δ` from `z_j` and `z_k`. The integrand is at most `(10 M²)^(nm)` where all `|z_i| ≤ M`, `M ≥ 1`. With `δ → 0`
the function is at most `(m(n-1) + 1) (10 M²)^(nm) (z_j - z_k)`.
(6) `gap_wall`, `inner_wall`: near a point `y` of the closed chamber the coordinates are bounded (`bd_near`). By (5) the flat function of the gap field tends to `0` where `y_j = y_k`, along `ChP k`; by the bound `inner_bd` the one of the inner field tends to `0` where `y_k = 0`. The limit along the smaller set `ChP k` is the limit along the
chamber (`limP`, which uses `ff_ext`).

In (5) and (6) `m` is odd and `k = j + 1` for the gap.

FIDELITY. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

/-- the phase and its square -/
noncomputable def th (j : ℕ) : ℂ := if Even j then 1 else Complex.I

def sg (j : ℕ) : ℝ := (-1) ^ j

theorem th_sq (j : ℕ) : th j ^ 2 = (sg j : ℂ) := by
  unfold th sg
  split_ifs with h
  · rw [h.neg_one_pow]; simp
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; simp

theorem sg_one (j : ℕ) : sg j = 1 ∨ sg j = -1 := neg_one_pow_eq_or ℝ j

theorem sg_mul (j : ℕ) : sg j * (-1) ^ j = 1 := by unfold sg; rw [← mul_pow]; norm_num

theorem th_or (j : ℕ) : th j = 1 ∨ th j = Complex.I := by unfold th; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

theorem th_norm (j : ℕ) : ‖th j‖ = 1 := by rcases th_or j with h | h <;> rw [h] <;> simp

theorem Cut.btw {z : RV n} {c : ℕ} {a b t : ℝ} (ha : Cut z c a) (hb : Cut z c b) (ht : t ∈ uIcc a b) : Cut z c t := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at ht
    exact ⟨ha.ps.trans_le ht.1, fun i hi => ht.2.trans_lt (hb.up i hi), fun i hi => (ha.dn i hi).trans_le ht.1⟩
  · rw [uIcc_of_ge h] at ht
    exact ⟨hb.ps.trans_le ht.1, fun i hi => ht.2.trans_lt (ha.up i hi), fun i hi => (hb.dn i hi).trans_le ht.1⟩

theorem VV_cut {m : ℕ} (hm : Odd m) {z l : RV n} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) {c : ℕ} (hc : c ≤ n) (hς : ς * (-1) ^ c = 1) {a b : ℝ} (ha : Cut z c a) (hb : Cut z c b) :
    VV U a = VV U b :=
  VV_const H isPreconnected_uIcc (fun _ ht => (ha.btw hb ht).pp hm hc hς) left_mem_uIcc right_mem_uIcc

theorem sg_two (j : ℕ) : sg j * (-1) ^ (j + 2) = 1 := by rw [pow_add]; have := sg_mul j; linarith

theorem ChR.le {z : RV n} (hz : z ∈ ChR n) {i j : Fin n} (h : i ≤ j) : z j ≤ z i := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (hz i j h).1.le

/-- a continuous parameter just above `z_j` -/
theorem cut1 (j : Fin n) : ∃ τ : RV n → ℝ, Continuous τ ∧ ∀ z ∈ ChR n, 0 < z j → Cut z j.val (τ z) := by
  by_cases h : 0 < j.val
  · let j' : Fin n := ⟨j.val - 1, by omega⟩
    refine ⟨fun z => (z j' + z j) / 2, by fun_prop, fun z hz h0 => ?_⟩
    have h1 : z j < z j' := (hz j' j (Fin.lt_def.2 (by simp [j']; omega))).1
    refine ⟨by linarith, fun i hi => ?_, fun i hi => ?_⟩
    · have := ChR.le hz (show i ≤ j' from Fin.le_def.2 (by simp [j']; omega)); linarith
    · rcases (Fin.le_def.2 hi : j ≤ i).eq_or_lt with h2 | h2
      · rw [← h2, abs_of_pos h0]; linarith
      · have := ChR.ab hz h2; linarith
  · refine ⟨fun z => z j + 1, by fun_prop, fun z hz h0 => ⟨by linarith, fun i hi => by omega, fun i hi => ?_⟩⟩
    rcases (Fin.le_def.2 hi : j ≤ i).eq_or_lt with h2 | h2
    · rw [← h2, abs_of_pos h0]; linarith
    · have := ChR.ab hz h2; linarith

/-- a continuous parameter just below `z_k` -/
theorem cut2 (k : Fin n) : ∃ τ : RV n → ℝ, Continuous τ ∧ ∀ z ∈ ChR n, 0 < z k → Cut z (k.val + 1) (τ z) := by
  have hup : ∀ z ∈ ChR n, ∀ i : Fin n, i.val < k.val + 1 → z k ≤ z i := fun z hz i hi => ChR.le hz (Fin.le_def.2 (by omega))
  by_cases h : k.val + 1 < n
  · let k' : Fin n := ⟨k.val + 1, h⟩
    refine ⟨fun z => (|z k'| + z k) / 2, by fun_prop, fun z hz h0 => ?_⟩
    have h1 : |z k'| < z k := ChR.ab hz (Fin.lt_def.2 (by simp [k']))
    have h2 := abs_nonneg (z k')
    refine ⟨by linarith, fun i hi => by have := hup z hz i hi; linarith, fun i hi => ?_⟩
    rcases (Fin.le_def.2 hi : k' ≤ i).eq_or_lt with h3 | h3
    · rw [← h3]; linarith
    · have := ChR.ab hz h3; have := le_abs_self (z k'); linarith
  · refine ⟨fun z => z k / 2, by fun_prop, fun z hz h0 => ⟨by linarith, fun i hi => by have := hup z hz i hi; linarith, fun i hi => ?_⟩⟩
    have := i.2; omega

/-- the part of the chamber with `z_k > 0` -/
def ChP (k : Fin n) : Set (RV n) := ChR n ∩ {z | 0 < z k}

theorem ChP_open (k : Fin n) : IsOpen (ChP k) := ChR_open.inter (isOpen_lt continuous_const (continuous_apply k))

theorem ChP_convex (k : Fin n) : Convex ℝ (ChP k) := ChR_convex.inter ((convex_Ioi (0 : ℝ)).is_linear_preimage (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).toLinearMap.isLinear)

theorem v0_memP (k : Fin n) : v0 n ∈ ChP k := ⟨v0_mem, v0_pos k⟩

theorem field_gen {m : ℕ} (k : Fin n) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {τ₁ τ₂ : RV n → ℝ} (c₁ : Continuous τ₁) (c₂ : Continuous τ₂)
    (p₁ : ∀ z ∈ ChP k, PP m z ς (τ₁ z)) (p₂ : ∀ z ∈ ChP k, PP m z ς (τ₂ z)) :
    ∃ w : RV n → RV n, RF 1 m w (ChR n) ∧ ∀ z ∈ ChP k, ∀ l, Per m z θ (τ₁ z) (τ₂ z) l = bpR l (w z) := by
  classical
  obtain ⟨w, h1, h2⟩ := rf_exists 1 m ChR_open ChR_convex ChR_reg (v0_mem (n := n)) (fun i => Per m (v0 n) θ (τ₁ (v0 n)) (τ₂ (v0 n)) (Pi.single i 1))
  refine ⟨w, h2, fun z hz l => ?_⟩
  refine Per_flat (ChP_open k) (inter_subset_left.trans ChR_reg) (ChP_convex k) hθ hς c₁.continuousOn c₂.continuousOn p₁ p₂ (h2.mono inter_subset_left) (v0_memP k) (fun l => ?_) hz l
  rw [h1]; exact Per_sum hθ hς (p₁ _ (v0_memP k)) (p₂ _ (v0_memP k)) l

/-- **The period field of the gap between `z_k` and `z_j`, `k = j + 1`.** -/
theorem gap_field {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) : ∃ w : RV n → RV n, RF 1 m w (ChR n) ∧
    ∀ z ∈ ChP k, ∀ t₁ t₂, Cut z j.val t₁ → Cut z (j.val + 2) t₂ → ∀ l, Per m z (th j.val) t₁ t₂ l = bpR l (w z) := by
  obtain ⟨τ₁, c₁, h₁⟩ := cut1 j
  obtain ⟨τ₂, c₂, h₂⟩ := cut2 k
  have e : k.val + 1 = j.val + 2 := by omega
  have hj : j.val ≤ n := j.2.le
  have hj2 : j.val + 2 ≤ n := by have := k.2; omega
  have hpj : ∀ z ∈ ChP k, 0 < z j := fun z hz => (show 0 < z k from hz.2).trans (hz.1 j k (Fin.lt_def.2 (by omega))).1
  simp only [e] at h₂
  obtain ⟨w, h3, h4⟩ := field_gen (m := m) k (th_sq j.val) (sg_one j.val) c₁ c₂ (fun z hz => (h₁ z hz.1 (hpj z hz)).pp hm hj (sg_mul _)) (fun z hz => (h₂ z hz.1 hz.2).pp hm hj2 (sg_two _))
  refine ⟨w, h3, fun z hz t₁ t₂ g1 g2 l => ?_⟩
  rw [← h4 z hz l]
  have hP := PrU_pd m z l (th_sq j.val) (sg_one j.val)
  unfold Per
  rw [VV_cut hm hP hj (sg_mul _) g1 (h₁ z hz.1 (hpj z hz)), VV_cut hm hP hj2 (sg_two _) g2 (h₂ z hz.1 hz.2)]

/-- **The period field around `0`.** -/
theorem inner_field {m : ℕ} (hm : Odd m) (k : Fin n) (hk : k.val + 1 = n) : ∃ r : RV n → RV n, RF 1 m r (ChR n) ∧
    ∀ z ∈ ChP k, Cut z n (z k / 2) ∧ ∀ l, Per m z (th n) (z k / 2) (-(z k / 2)) l = bpR l (r z) := by
  have hc : ∀ z ∈ ChP k, Cut z n (z k / 2) := fun z hz => by
    have h0 : 0 < z k := hz.2
    exact ⟨by linarith, fun i _ => by have := ChR.le hz.1 (show i ≤ k from Fin.le_def.2 (by have := i.2; omega)); linarith, fun i hi => by have := i.2; omega⟩
  obtain ⟨r, h1, h2⟩ := field_gen (m := m) k (th_sq n) (sg_one n) (τ₁ := fun z => z k / 2) (τ₂ := fun z => -(z k / 2)) (by fun_prop) (by fun_prop)
    (fun z hz => (hc z hz).pp hm le_rfl (sg_mul _)) (fun z hz => Cut.neg_pp ((hc z hz).pp hm le_rfl (sg_mul _)))
  exact ⟨r, h1, fun z hz => ⟨hc z hz, h2 z hz⟩⟩

/-- **Upper bound of the period of a gap.** -/
theorem gap_up {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) {z : RV n} (hz : z ∈ ChP k) {M : ℝ} (hM : 1 ≤ M) (hzM : ∀ i, |z i| ≤ M) {t₁ t₂ : ℝ} (g1 : Cut z j.val t₁) (g2 : Cut z (j.val + 2) t₂) :
    |Per m z (th j.val) t₁ t₂ z| ≤ (m * (n - 1 : ℕ) + 1) * ((10 * M ^ 2) ^ (n * m) * (z j - z k)) := by
  have hj : j.val ≤ n := j.2.le
  have hj2 : j.val + 2 ≤ n := by have := k.2; omega
  have hP := PrU_pd m z z (th_sq j.val) (sg_one j.val)
  have h0 : 0 < z k := hz.2
  have hkj : z k < z j := (hz.1 j k (Fin.lt_def.2 (by omega))).1
  have a1 : z j < t₁ := by have := g1.dn j le_rfl; rwa [abs_of_pos (by linarith)] at this
  have a2 : t₂ < z k := g2.up k (by omega)
  have a3 := g2.ps
  set K := (10 * M ^ 2) ^ (n * m) with hK
  have hK0 : 0 ≤ K := by positivity
  have hκ : (0 : ℝ) ≤ m * (n - 1 : ℕ) + 1 := by positivity
  let E : ℝ → ℝ := fun δ => (m * (n - 1 : ℕ) + 1) * (K * ((z j + δ * (t₁ - z j)) - (z k - δ * (z k - t₂))))
  have hE : Tendsto E (𝓝[>] 0) (𝓝 ((m * (n - 1 : ℕ) + 1) * (K * (z j - z k)))) := by
    have h1 : Continuous E := by fun_prop
    have h2 := h1.tendsto 0
    simp only [E, zero_mul, add_zero, sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hE ?_
  have hsm : ∀ᶠ δ : ℝ in 𝓝[>] 0, z j + δ * (t₁ - z j) < 2 * M := by
    have h1 : Continuous fun δ : ℝ => z j + δ * (t₁ - z j) := by fun_prop
    refine (h1.continuousAt.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    have := (le_abs_self (z j)).trans (hzM j); simp only [zero_mul, add_zero]; linarith
  filter_upwards [hsm, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ h1 h2
  set u₁ := z j + δ * (t₁ - z j) with hu₁
  set u₂ := z k - δ * (z k - t₂) with hu₂
  have b1 : z j < u₁ := by have := mul_pos h2.1 (sub_pos.2 a1); linarith
  have b2 : u₁ ≤ t₁ := by nlinarith [h2.2]
  have b3 : u₂ < z k := by have := mul_pos h2.1 (sub_pos.2 a2); linarith
  have b4 : t₂ ≤ u₂ := by nlinarith [h2.2]
  have b5 : z k / 2 ≤ u₂ := by nlinarith [h2.1, h2.2, mul_le_mul_of_nonneg_right h2.2 h0.le, mul_pos h2.1 a3]
  have c1 : Cut z j.val u₁ := ⟨by linarith, fun i hi => b2.trans_lt (g1.up i hi), fun i hi => by
    rcases (Fin.le_def.2 hi : j ≤ i).eq_or_lt with h | h
    · rw [← h, abs_of_pos (by linarith)]; exact b1
    · exact (ChR.ab hz.1 h).trans b1⟩
  have c2 : Cut z (j.val + 2) u₂ := ⟨by linarith, fun i hi => b3.trans_le (ChR.le hz.1 (Fin.le_def.2 (by omega))), fun i hi => (g2.dn i hi).trans_le b4⟩
  have h3 : Per m z (th j.val) t₁ t₂ z = Per m z (th j.val) u₁ u₂ z := by
    unfold Per; rw [VV_cut hm hP hj (sg_mul _) g1 c1, VV_cut hm hP hj2 (sg_two _) g2 c2]
  rw [h3, flat_int (by omega) (th_sq _) (sg_one _) (c1.pp hm hj (sg_mul _)) (c2.pp hm hj2 (sg_two _)) c2.ps (by linarith), abs_mul, abs_of_nonneg hκ]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₂) (b := u₁) (f := fun t : ℝ => (th j.val * gg m z t).im) (C := K) (fun t ht => by
    rw [uIoc_of_le (by linarith)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, th_norm, one_mul]
    refine gg_bd m hM hzM (by exact_mod_cast ht0.ne') (by rw [hn]; linarith [ht.2]) k ?_
    rw [hn, abs_of_pos h0]; linarith [ht.1])
  rwa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ u₁ - u₂ by linarith)] at h4

/-- near a point the coordinates are bounded -/
theorem bd_near (y : RV n) : ∃ M ≥ 1, ∀ᶠ z in 𝓝 y, ∀ i, |z i| ≤ M := by
  refine ⟨‖y‖ + 1, by linarith [norm_nonneg y], ?_⟩
  filter_upwards [ball_mem_nhds y one_pos] with z hz i
  rw [mem_ball, dist_eq_norm] at hz
  have h1 := norm_le_pi_norm z i
  have h2 := norm_le_norm_add_norm_sub' z y
  rw [Real.norm_eq_abs] at h1; linarith

theorem limP {m : ℕ} {w : RV n → RV n} (H : RF 1 m w (ChR n)) (k : Fin n) {y : RV n} (hy : y ∈ ChC n) (hk : 0 ≤ y k) {g : RV n → ℝ} (hg : Tendsto g (𝓝 y) (𝓝 0)) (h : ∀ᶠ z in 𝓝[ChP k] y, |fR w z| ≤ g z) :
    Tendsto (fR w) (𝓝[ChR n] y) (𝓝 0) := by
  refine ff_ext H hy (T := ChP k) inter_subset_left (ne_bot_ray fun ε hε => ⟨ChC_add hy hε, ?_⟩) ?_
  · show 0 < y k + ε * v0 n k
    have := mul_pos hε (v0_pos k); linarith
  · exact squeeze_zero_norm' h (hg.mono_left nhdsWithin_le_nhds)

/-- **The flat function of a gap field tends to `0` at the wall `x_j = x_k`.** -/
theorem gap_wall {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) {w : RV n → RV n} (H : RF 1 m w (ChR n))
    (hw : ∀ z ∈ ChP k, ∀ t₁ t₂, Cut z j.val t₁ → Cut z (j.val + 2) t₂ → ∀ l, Per m z (th j.val) t₁ t₂ l = bpR l (w z)) {y : RV n} (hy : y ∈ ChC n) (hyj : y j = y k) :
    Tendsto (fR w) (𝓝[ChR n] y) (𝓝 0) := by
  obtain ⟨M, hM, h1⟩ := bd_near y
  have hk : 0 ≤ y k := by have := (hy j k (Fin.lt_def.2 (by omega))).2; linarith
  refine limP H k hy hk (g := fun z => (m * (n - 1 : ℕ) + 1) * ((10 * M ^ 2) ^ (n * m) * (z j - z k))) ?_ ?_
  · have : Continuous fun z : RV n => (m * (n - 1 : ℕ) + 1) * ((10 * M ^ 2) ^ (n * m) * (z j - z k)) := by fun_prop
    have h2 := this.tendsto y
    simpa [hyj] using h2
  · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h2 hz
    obtain ⟨τ₁, -, h₁⟩ := cut1 j
    obtain ⟨τ₂, -, h₂⟩ := cut2 k
    have g1 := h₁ z hz.1 ((show 0 < z k from hz.2).trans (hz.1 j k (Fin.lt_def.2 (by omega))).1)
    have g2 := h₂ z hz.1 hz.2
    rw [show k.val + 1 = j.val + 2 by omega] at g2
    unfold fR; rw [← hw z hz _ _ g1 g2]
    exact gap_up hm hjk hz hM h2 g1 g2

/-- **The flat function of the inner field tends to `0` where the last coordinate is `0`.** -/
theorem inner_wall {m : ℕ} (hm : Odd m) (k : Fin n) {r : RV n → RV n} (H : RF 1 m r (ChR n))
    (hr : ∀ z ∈ ChP k, Cut z n (z k / 2) ∧ ∀ l, Per m z (th n) (z k / 2) (-(z k / 2)) l = bpR l (r z)) {y : RV n} (hy : y ∈ ChC n) (hyk : y k = 0) :
    Tendsto (fR r) (𝓝[ChR n] y) (𝓝 0) := by
  obtain ⟨M, hM, h1⟩ := bd_near y
  refine limP H k hy hyk.ge (g := fun z => (m * (n - 1 : ℕ) + 1) * ((10 * M ^ 2) ^ (n * m) * (6 * (z k / 2)))) ?_ ?_
  · have : Continuous fun z : RV n => (m * (n - 1 : ℕ) + 1) * ((10 * M ^ 2) ^ (n * m) * (6 * (z k / 2))) := by fun_prop
    have h2 := this.tendsto y
    simpa [hyk] using h2
  · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h2 hz
    obtain ⟨g1, g2⟩ := hr z hz
    have h0 : 0 < z k := hz.2
    have hp := g1.pp hm le_rfl (sg_mul _)
    unfold fR; rw [← g2]
    exact inner_bd (by have := k.2; omega) hM h2 (th_sq n) (sg_one n) k (by linarith) (by rw [abs_of_pos h0]; ring) hp (Cut.neg_pp hp)

end DNPOS
