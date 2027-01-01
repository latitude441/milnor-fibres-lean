/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InnerField

@[expose] public section

/-!
# Change of the sign of the last coordinate, and gap functions that are not zero, type D_n

HAND PROOF. (1) `OmR_sg`: the connection form commutes with the change of the sign of the last coordinate; there are four cases for the indices. So the change
of sign takes solutions to solutions and keeps the chamber, and the flat function and its limits are carried along (`RF.sg`).

(2) `gap_ray`: at the point `(1, …, 1, 0, …, 0)` the flat function is a constant times the integral of a density of one sign. The density has a positive lower
bound on `[1/4, 1/2]`. So the limit is not 0.

(3) `gap_slope`: if the field had the symmetry of (1), the derivative of the flat function along the test line `x_k = s` would be 0 at `s = 0`. A comparison of
the integrals for two values of the parameter shows that the function changes, up to the sign, by at least a positive constant times `s`. So the derivative is
not 0. That is a contradiction.

FIDELITY. Support file: it states no printed result of a paper.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

/-- change of signs -/
def sgm (e z : RV n) : RV n := fun i => e i * z i

theorem OmR_sg (m : ℕ) {e : RV n} (he : ∀ i, e i = 1 ∨ e i = -1) (z ξ W : RV n) (k : Fin n) : OmR m (sgm e z) (sgm e ξ) (sgm e W) k = e k * OmR m z ξ W k := by
  unfold OmR sgm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  rcases he k with h | h <;> rcases he j with h' | h' <;> rw [h, h']
  · simp only [one_mul]
  · have e1 : 1 * ξ k - -1 * ξ j = ξ k + ξ j := by ring
    have e2 : 1 * z k - -1 * z j = z k + z j := by ring
    have e3 : 1 * W k - -1 * W j = W k + W j := by ring
    have e4 : 1 * ξ k + -1 * ξ j = ξ k - ξ j := by ring
    have e5 : 1 * z k + -1 * z j = z k - z j := by ring
    have e6 : 1 * W k + -1 * W j = W k - W j := by ring
    rw [e1, e2, e3, e4, e5, e6]; ring
  · have e1 : -1 * ξ k - 1 * ξ j = -(ξ k + ξ j) := by ring
    have e2 : -1 * z k - 1 * z j = -(z k + z j) := by ring
    have e3 : -1 * W k - 1 * W j = -(W k + W j) := by ring
    have e4 : -1 * ξ k + 1 * ξ j = -(ξ k - ξ j) := by ring
    have e5 : -1 * z k + 1 * z j = -(z k - z j) := by ring
    have e6 : -1 * W k + 1 * W j = -(W k - W j) := by ring
    rw [e1, e2, e3, e4, e5, e6, neg_div_neg_eq, neg_div_neg_eq]; ring
  · have e1 : -1 * ξ k - -1 * ξ j = -(ξ k - ξ j) := by ring
    have e2 : -1 * z k - -1 * z j = -(z k - z j) := by ring
    have e3 : -1 * W k - -1 * W j = -(W k - W j) := by ring
    have e4 : -1 * ξ k + -1 * ξ j = -(ξ k + ξ j) := by ring
    have e5 : -1 * z k + -1 * z j = -(z k + z j) := by ring
    have e6 : -1 * W k + -1 * W j = -(W k + W j) := by ring
    rw [e1, e2, e3, e4, e5, e6, neg_div_neg_eq, neg_div_neg_eq]; ring

noncomputable def sgL (e : RV n) : RV n →L[ℝ] RV n := ContinuousLinearMap.pi fun k => (e k) • ContinuousLinearMap.proj k

theorem sgm_sgm {e : RV n} (he : ∀ i, e i = 1 ∨ e i = -1) (z : RV n) : sgm e (sgm e z) = z := by
  funext i; unfold sgm; rcases he i with h | h <;> rw [h] <;> ring

theorem RF.sg {m : ℕ} {e : RV n} (he : ∀ i, e i = 1 ∨ e i = -1) {w : RV n → RV n} {S : Set (RV n)} (H : RF 1 m w S) (hS : ∀ x ∈ S, sgm e x ∈ S) : RF 1 m (fun x => sgm e (w (sgm e x))) S := by
  intro x hx k
  obtain ⟨D, h1, h2⟩ := H _ (hS x hx) k
  refine ⟨(e k) • (D.comp (sgL e)), (h1.comp x (sgL e).hasFDerivAt).const_mul (e k), fun ξ => ?_⟩
  show e k * D (sgm e ξ) = _
  rw [h2]
  have h3 := OmR_sg m he x ξ (sgm e (w (sgm e x))) k
  rw [sgm_sgm he] at h3
  rw [h3]
  rcases he k with h | h <;> rw [h] <;> ring

/-- the change of the sign of the last coordinate -/
def el (n : ℕ) : RV n := fun i => if i.val + 1 = n then -1 else 1

theorem el_or (i : Fin n) : el n i = 1 ∨ el n i = -1 := by unfold el; split_ifs; exacts [Or.inr rfl, Or.inl rfl]

theorem el_ChR {x : RV n} (hx : x ∈ ChR n) : sgm (el n) x ∈ ChR n := fun i j h => by
  obtain ⟨h1, h2⟩ := hx i j h
  have hi : ¬ i.val + 1 = n := by have := Fin.lt_def.1 h; have := j.2; omega
  simp only [sgm, el, if_neg hi]
  split_ifs <;> constructor <;> linarith

theorem el_ChC {x : RV n} (hx : x ∈ ChC n) : sgm (el n) x ∈ ChC n := fun i j h => by
  obtain ⟨h1, h2⟩ := hx i j h
  have hi : ¬ i.val + 1 = n := by have := Fin.lt_def.1 h; have := j.2; omega
  simp only [sgm, el, if_neg hi]
  split_ifs <;> constructor <;> linarith

theorem fR_sg (w : RV n → RV n) (x : RV n) : fR (fun x => sgm (el n) (w (sgm (el n) x))) x = fR w (sgm (el n) x) := by
  unfold fR bpR sgm; exact Finset.sum_congr rfl fun k _ => by ring

theorem fR_sg_lim {w : RV n → RV n} {y : RV n} {a : ℝ} (h : Tendsto (fR w) (𝓝[ChR n] (sgm (el n) y)) (𝓝 a)) :
    Tendsto (fR fun x => sgm (el n) (w (sgm (el n) x))) (𝓝[ChR n] y) (𝓝 a) := by
  have h1 : Tendsto (fun x => sgm (el n) x) (𝓝[ChR n] y) (𝓝[ChR n] (sgm (el n) y)) :=
    tendsto_nhdsWithin_iff.2 ⟨((sgL (el n)).continuous.tendsto y).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx => el_ChR hx⟩
  exact (h.comp h1).congr fun x => (fR_sg w x).symm

theorem int_low {g : ℝ → ℝ} {t₁ t₂ a b μ : ℝ} (h1 : t₂ ≤ a) (h2 : a ≤ b) (h3 : b ≤ t₁) (hc : ContinuousOn g (Icc t₂ t₁)) (hp : ∀ t ∈ Icc t₂ t₁, 0 ≤ g t) (hμ : ∀ t ∈ Icc a b, μ ≤ g t) :
    (b - a) * μ ≤ ∫ t in t₂..t₁, g t := by
  have h12 : t₂ ≤ t₁ := h1.trans (h2.trans h3)
  have hi : IntervalIntegrable g MeasureTheory.volume t₂ t₁ := (by rwa [← uIcc_of_le h12] at hc : ContinuousOn _ (uIcc t₂ t₁)).intervalIntegrable
  have hc' := hc.mono (Icc_subset_Icc h1 h3)
  have hi' : IntervalIntegrable g MeasureTheory.volume a b := (by rwa [← uIcc_of_le h2] at hc' : ContinuousOn _ (uIcc a b)).intervalIntegrable
  calc (b - a) * μ = ∫ _ in a..b, μ := by simp
    _ ≤ ∫ t in a..b, g t := intervalIntegral.integral_mono_on h2 (by simp) hi' hμ
    _ ≤ _ := intervalIntegral.integral_mono_interval h1 h2 h3 ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => hp t ⟨ht.1.le, ht.2⟩)) hi

theorem gg_nsq (m : ℕ) (z : RV n) {t : ℝ} (ht : 0 < t) : ‖gg m z t‖ ^ 2 = ((∏ k, |t ^ 2 - z k ^ 2|) / t ^ 2) ^ m := by
  rw [← norm_pow, gg_sq]
  unfold phi
  have h : ∀ k, ‖((t : ℂ) ^ 2 - Zc z k ^ 2) ^ m‖ = |t ^ 2 - z k ^ 2| ^ m := fun k => by
    rw [norm_pow, ← Real.norm_eq_abs, ← Complex.norm_real]; simp only [Zc]; push_cast; rfl
  rw [norm_div, norm_prod, Finset.prod_congr rfl fun k _ => h k, Finset.prod_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, pow_mul, div_pow]

theorem gg_low {m : ℕ} {z : RV n} {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : c * t ^ 2 ≤ ∏ k, |t ^ 2 - z k ^ 2|) : c ^ m ≤ ‖gg m z t‖ := by
  have h1 : c ^ m ≤ ‖gg m z t‖ ^ 2 := by
    rw [gg_nsq m z ht]
    exact pow_le_pow_left₀ hc ((le_div_iff₀ (by positivity)).2 h) m
  have h2 : (c ^ m) ^ 2 ≤ c ^ m := by
    have h3 : c ^ m ≤ 1 := pow_le_one₀ hc hc1
    have h4 : 0 ≤ c ^ m := pow_nonneg hc m
    nlinarith
  exact le_of_abs_le (abs_le_of_sq_le_sq (h2.trans h1) (norm_nonneg _))

/-- the ray of the fundamental weight -/
def om (j : ℕ) : RV n := fun i => if i.val ≤ j then 1 else 0

theorem om_mem (j : ℕ) : om j ∈ ChC n := fun i i' h => by
  have := Fin.lt_def.1 h
  unfold om; split_ifs <;> first | omega | (constructor <;> norm_num)

/-- **The flat function of a gap field does not vanish at its own ray.** -/
theorem gap_ray {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) {w : RV n → RV n}
    (hw : ∀ z ∈ ChP k, ∀ t₁ t₂, Cut z j.val t₁ → Cut z (j.val + 2) t₂ → ∀ l, Per m z (th j.val) t₁ t₂ l = bpR l (w z)) {a : ℝ}
    (ha : Tendsto (fR w) (𝓝[ChR n] (om j.val)) (𝓝 a)) : a ≠ 0 := by
  obtain ⟨s, hs, hsg⟩ := gap_sign (n := n) hm (th_sq j.val) hjk (sg_mul _)
  set η : ℝ := (m * (n - 1 : ℕ) + 1) * ((1 / 2 - 1 / 4) * ((1 / 32 : ℝ) ^ n) ^ m) with hη
  have hη0 : 0 < η := by positivity
  have hT : (𝓝[ChP k] (om j.val : RV n)).NeBot := ne_bot_ray fun ε hε => ⟨ChC_add (om_mem _) hε, by
    show 0 < om j.val k + ε * v0 n k
    have h1 := mul_pos hε (v0_pos k)
    have h2 : (0 : ℝ) ≤ om j.val k := by unfold om; split_ifs <;> norm_num
    linarith⟩
  have ha' : Tendsto (fun z => |fR w z|) (𝓝[ChP k] (om j.val)) (𝓝 |a|) := (ha.mono_left (nhdsWithin_mono _ inter_subset_left)).abs
  have hle : η ≤ |a| := by
    refine ge_of_tendsto ha' ?_
    have hnear : ∀ᶠ z : RV n in 𝓝 (om j.val), ∀ i, |z i - om j.val i| < 1 / 8 := eventually_all.2 fun i => by
      have h1 : Continuous fun z : RV n => |z i - om j.val i| := by fun_prop
      exact h1.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 hz
    have hlo : ∀ i : Fin n, i.val ≤ j.val → 7 / 8 < z i := fun i hi => by have := abs_lt.1 (h1 i); simp only [om, if_pos hi] at this; linarith
    have hhi : ∀ i : Fin n, ¬ i.val ≤ j.val → |z i| < 1 / 8 := fun i hi => by have := h1 i; simp only [om, if_neg hi, sub_zero] at this; exact this
    obtain ⟨τ₁, -, h₁⟩ := cut1 j
    obtain ⟨τ₂, -, h₂⟩ := cut2 k
    have hzj := hlo j le_rfl
    have hzk := lt_of_abs_lt (hhi k (by omega))
    have g1 := h₁ z hz.1 (by linarith)
    have g2 := h₂ z hz.1 hz.2
    rw [show k.val + 1 = j.val + 2 by omega] at g2
    have hj : j.val ≤ n := j.2.le
    have hj2 : j.val + 2 ≤ n := by have := k.2; omega
    have b1 : z j < τ₁ z := (le_abs_self _).trans_lt (g1.dn j le_rfl)
    have b2 : τ₂ z < z k := g2.up k (by omega)
    have h3 : s * fR w z = (m * (n - 1 : ℕ) + 1) * (s * ∫ t in (τ₂ z)..(τ₁ z), (th j.val * gg m z t).im) := by
      unfold fR
      rw [← hw z hz _ _ g1 g2, flat_int (by omega) (th_sq _) (sg_one _) (g1.pp hm hj (sg_mul _)) (g2.pp hm hj2 (sg_two _)) g2.ps (by linarith)]; ring
    have h4 : ((1 : ℝ) / 2 - 1 / 4) * ((1 / 32 : ℝ) ^ n) ^ m ≤ s * ∫ t in (τ₂ z)..(τ₁ z), (th j.val * gg m z t).im := by
      refine gap_low g2.ps (by linarith) (by norm_num) (by linarith) (fun t ht => (hsg z hz.1 hz.2 _ _ g1 g2 t ht).1) fun t ht => ?_
      rw [(hsg z hz.1 hz.2 _ _ g1 g2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      have ht0 : 0 < t := by linarith [ht.1]
      refine gg_low ht0 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ?_
      have h5 : (1 / 32 : ℝ) ^ n ≤ ∏ i, |t ^ 2 - z i ^ 2| := by
        calc (1 / 32 : ℝ) ^ n = ∏ _i : Fin n, (1 / 32 : ℝ) := by simp
          _ ≤ _ := by
            gcongr with i
            by_cases hi : i.val ≤ j.val
            · have := hlo i hi
              rw [abs_of_neg (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
            · have h6 := hhi i hi
              have h7 : z i ^ 2 < 1 / 64 := by rw [← sq_abs]; nlinarith [abs_nonneg (z i)]
              rw [abs_of_pos (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
      refine le_trans ?_ h5
      have : t ^ 2 ≤ 1 := by nlinarith [ht.2]
      have h8 : (0 : ℝ) < (1 / 32) ^ n := by positivity
      nlinarith
    have h9 : η ≤ s * fR w z := by rw [h3]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
    refine h9.trans ?_
    rcases hs with h | h <;> rw [h]
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  intro h; rw [h, abs_zero] at hle; linarith

/-- the test line -/
noncomputable def xl (k : Fin n) (s : ℝ) : RV n := fun i => if i = k then s else v0 n i

theorem xl_mem {k : Fin n} (hk : k.val + 1 = n) {s : ℝ} (hs : |s| < 2) : xl k s ∈ ChR n := fun i j h => by
  have hs' := abs_lt.1 hs
  have h1 := Fin.lt_def.1 h
  have hi : ¬ i = k := fun h2 => by rw [h2] at h1; have := j.2; omega
  have hv : 2 ≤ v0 n i := by
    unfold v0; have : (i.val : ℝ) + 2 ≤ n := by exact_mod_cast (by have := j.2; omega : i.val + 2 ≤ n)
    linarith
  simp only [xl, if_neg hi]
  split_ifs with h2
  · constructor <;> linarith
  · exact v0_mem i j h

set_option maxHeartbeats 1600000 in
/-- **The last gap field is not symmetric.** -/
theorem gap_slope {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) (hk : k.val + 1 = n) {w : RV n → RV n} (H : RF 1 m w (ChR n))
    (hw : ∀ z ∈ ChP k, ∀ t₁ t₂, Cut z j.val t₁ → Cut z (j.val + 2) t₂ → ∀ l, Per m z (th j.val) t₁ t₂ l = bpR l (w z)) :
    ¬ ∀ x ∈ ChR n, w x = sgm (el n) (w (sgm (el n) x)) := by
  classical
  intro hsym
  obtain ⟨s₀, hs₀, hsg⟩ := gap_sign (n := n) hm (th_sq j.val) hjk (sg_mul _)
  set κ : ℝ := m * (n - 1 : ℕ) + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  let G : ℝ → ℝ := fun s => fR w (xl k s)
  have hx0 : xl k 0 ∈ ChR n := xl_mem hk (by simp)
  have hd : HasDerivAt G 0 0 := by
    have h1 : HasDerivAt (fun s => xl k s) (Pi.single k 1) 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      by_cases h : i = k
      · subst h; simpa [xl] using hasDerivAt_id' (0 : ℝ)
      · simpa [xl, h, Pi.single_apply] using hasDerivAt_const (0 : ℝ) (v0 n i)
    have h2 := H.grad ChR_reg (γ := fun s => xl k s) (t := 0) hx0 h1
    refine h2.congr_deriv ?_
    have h3 := congrFun (hsym _ hx0) k
    have h4 : sgm (el n) (xl k 0) = xl k 0 := by
      funext i; unfold sgm el xl
      by_cases h : i = k
      · simp [h]
      · have : ¬ i.val + 1 = n := fun h5 => h (Fin.ext (by omega))
        simp [h, this]
    rw [h4] at h3
    have h5 : w (xl k 0) k = 0 := by simp only [sgm, el, if_pos hk] at h3; linarith
    simp [bpR, Pi.single_apply, h5]
  have hcmp : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioc (0 : ℝ) (s / 4), κ * ((s - s / 2) * (3 / 4) ^ m) ≤ s₀ * (G s' - G s) := by
    intro s hs s' hs'
    have hjv : v0 n j = 2 := by unfold v0; have : (n : ℝ) = j.val + 2 := by exact_mod_cast (by omega : n = j.val + 2)
                                linarith
    have hvi : ∀ i : Fin n, i.val < j.val → 3 ≤ v0 n i := fun i hi => by
      unfold v0; have : (i.val : ℝ) + 3 ≤ n := by exact_mod_cast (by omega : i.val + 3 ≤ n)
      linarith
    have hne : ∀ i : Fin n, i ≠ k → i.val ≤ j.val := fun i hi => by
      have h1 := i.2; have h2 : i.val ≠ k.val := fun h => hi (Fin.ext h)
      omega
    have hxk : ∀ u, xl k u k = u := fun u => by simp [xl]
    have hxi : ∀ u, ∀ i, i ≠ k → xl k u i = v0 n i := fun u i hi => by simp [xl, hi]
    have hjk' : j ≠ k := fun h => by rw [h] at hjk; omega
    have hP : ∀ u ∈ Ioo (0 : ℝ) 1, xl k u ∈ ChP k := fun u hu => ⟨xl_mem hk (by rw [abs_of_pos hu.1]; linarith [hu.2]), by show 0 < xl k u k; rw [hxk]; exact hu.1⟩
    have c1 : ∀ u ∈ Ioo (0 : ℝ) 1, Cut (xl k u) j.val (5 / 2) := fun u hu => ⟨by norm_num, fun i hi => by
      rw [hxi u i (fun h => by rw [h] at hi; omega)]; linarith [hvi i hi], fun i hi => by
      by_cases h : i = k
      · rw [h, hxk, abs_of_pos hu.1]; linarith [hu.2]
      · have : i = j := Fin.ext (by have := hne i h; omega)
        rw [hxi u i h, this, hjv]; norm_num⟩
    have hs'1 : s' ∈ Ioo (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2, hs.2]⟩
    have c2 : ∀ u ∈ Ioo (0 : ℝ) 1, s' ≤ u → Cut (xl k u) (j.val + 2) (s' / 2) := fun u hu huu => ⟨by linarith [hs'.1], fun i hi => by
      by_cases h : i = k
      · rw [h, hxk]; linarith [hs'.1]
      · rw [hxi u i h]
        have h1 : v0 n j ≤ v0 n i := by
          rcases (Fin.le_def.2 (hne i h) : i ≤ j).eq_or_lt with h2 | h2
          · rw [h2]
          · exact (v0_lt h2).le
        linarith [hs'1.2], fun i hi => by have := i.2; omega⟩
    have hj : j.val ≤ n := j.2.le
    have hj2 : j.val + 2 ≤ n := by omega
    have hG : ∀ u ∈ Ioo (0 : ℝ) 1, s' ≤ u → G u = κ * ∫ t in (s' / 2)..(5 / 2), (th j.val * gg m (xl k u) t).im := fun u hu huu => by
      simp only [G]; unfold fR
      rw [← hw _ (hP u hu) _ _ (c1 u hu) (c2 u hu huu), flat_int (by omega) (th_sq _) (sg_one _) ((c1 u hu).pp hm hj (sg_mul _)) ((c2 u hu huu).pp hm hj2 (sg_two _)) (by linarith [hs'.1]) (by linarith [hs'1.2])]
    have hss : s' ≤ s := by linarith [hs'.2, hs.1]
    rw [hG s' hs'1 le_rfl, hG s hs hss]
    have ci : ∀ u, ContinuousOn (fun t : ℝ => (th j.val * gg m (xl k u) t).im) (Icc (s' / 2) (5 / 2)) := fun u => im_contOn m _ _ (by linarith [hs'.1])
    have ii : ∀ u, IntervalIntegrable (fun t : ℝ => (th j.val * gg m (xl k u) t).im) MeasureTheory.volume (s' / 2) (5 / 2) := fun u => by
      have := ci u; rw [← uIcc_of_le (by linarith [hs'1.2])] at this; exact this.intervalIntegrable
    have h5 : s₀ * (κ * (∫ t in (s' / 2)..(5 / 2), (th j.val * gg m (xl k s') t).im) - κ * ∫ t in (s' / 2)..(5 / 2), (th j.val * gg m (xl k s) t).im) =
        κ * ∫ t in (s' / 2)..(5 / 2), (s₀ * (th j.val * gg m (xl k s') t).im - s₀ * (th j.val * gg m (xl k s) t).im) := by
      rw [intervalIntegral.integral_sub ((ii s').const_mul _) ((ii s).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ hκ0.le
    have A := fun t ht => hsg _ (hP s' hs'1).1 (hP s' hs'1).2 _ _ (c1 s' hs'1) (c2 s' hs'1 le_rfl) t ht
    have B := fun t ht => hsg _ (hP s hs).1 (hP s hs).2 _ _ (c1 s hs) (c2 s hs hss) t ht
    simp only [hxk, hxi _ j hjk', hjv] at A B
    refine int_low (by linarith [hs'.2, hs.1]) (by linarith [hs.1]) (by linarith [hs.2]) (((ci s').const_smul s₀).sub ((ci s).const_smul s₀)) (fun t ht => ?_) (fun t ht => ?_)
    · obtain ⟨a1, a2, a3⟩ := A t ht
      obtain ⟨b1, b2, b3⟩ := B t ht
      rcases le_or_gt t s with h1 | h1
      · rw [b3 (Or.inl h1)]; linarith
      rcases le_or_gt 2 t with h2 | h2
      · rw [b3 (Or.inr h2), a3 (Or.inr h2)]; simp
      rw [a2 ⟨by linarith, h2.le⟩, b2 ⟨h1.le, h2.le⟩, sub_nonneg]
      have ht0 : 0 < t := by linarith [hs.1]
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
      rw [gg_nsq m _ ht0, gg_nsq m _ ht0]
      refine pow_le_pow_left₀ (div_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (sq_nonneg t)) (div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_) (sq_nonneg t)) m
      by_cases h : i = k
      · rw [h, hxk, hxk, abs_of_pos (by nlinarith [hs.1]), abs_of_pos (by nlinarith [hs.1, hs'.1])]
        nlinarith [hs.1, hs'.1]
      · rw [hxi _ i h, hxi _ i h]
    · have ht' : t ∈ Icc (s' / 2) (5 / 2) := ⟨by linarith [ht.1, hs'.2, hs.1], by linarith [ht.2, hs.2]⟩
      rw [(B t ht').2.2 (Or.inl ht.2), mul_zero, sub_zero, (A t ht').2.1 ⟨by linarith [ht.1, hs'.2], by linarith [ht.2, hs.2]⟩]
      have ht0 : 0 < t := by linarith [ht.1, hs.1]
      refine gg_low ht0 (by norm_num) (by norm_num) ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hxk]
      have h1 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase k, |t ^ 2 - xl k s' i ^ 2| := by
        refine Finset.one_le_prod₀ fun i hi => ?_
        have hi' := (Finset.mem_erase.1 hi).1
        rw [hxi _ i hi']
        have h2 : 2 ≤ v0 n i := by
          rcases (Fin.le_def.2 (hne i hi') : i ≤ j).eq_or_lt with h2 | h2
          · rw [h2, hjv]
          · rw [← hjv]; exact (v0_lt h2).le
        have h3 : t < 1 := by linarith [ht.2, hs.2]
        rw [abs_of_neg (by nlinarith)]; nlinarith
      have h2 : 3 / 4 * t ^ 2 ≤ |t ^ 2 - s' ^ 2| := by
        have : s' ≤ t / 2 := by linarith [ht.1, hs'.2]
        have : s' ^ 2 ≤ (t / 2) ^ 2 := pow_le_pow_left₀ hs'.1.le this 2
        rw [abs_of_pos (by nlinarith)]; nlinarith
      nlinarith [abs_nonneg (t ^ 2 - s' ^ 2)]
  have hcmp0 : ∀ s ∈ Ioo (0 : ℝ) 1, κ * ((s - s / 2) * (3 / 4) ^ m) ≤ s₀ * (G 0 - G s) := by
    intro s hs
    have h1 : Tendsto (fun s' => s₀ * (G s' - G s)) (𝓝[>] 0) (𝓝 (s₀ * (G 0 - G s))) := ((hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const _).const_mul _
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < s / 4 by linarith [hs.1])] with s' hs' using hcmp s hs s' hs'
  have h1 := (hd.tendsto_slope_zero_right).const_mul s₀
  rw [mul_zero] at h1
  have h2 : (0 : ℝ) ≤ -(κ * (1 / 2 * (3 / 4) ^ m)) := by
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have h3 := hcmp0 s hs
    rw [zero_add, smul_eq_mul]
    have h4 : s₀ * (s⁻¹ * (G s - G 0)) = -(s⁻¹ * (s₀ * (G 0 - G s))) := by ring
    rw [h4, neg_le_neg_iff]
    have h5 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hs.1).le
    refine le_trans (le_of_eq ?_) h5
    have := hs.1.ne'
    field_simp; ring
  have h3 : 0 < κ * (1 / 2 * (3 / 4 : ℝ) ^ m) := by positivity
  linarith

end DNPOS
