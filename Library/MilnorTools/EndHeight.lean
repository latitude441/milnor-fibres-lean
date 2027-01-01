/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LocalFamily

@[expose] public section

/-!
# Limit of the heights at the end point of a path

HAND PROOF. A path of parameters `z(s)` tends to `x ≠ 0`, and for each `s` there is a height `h(s)`, a function that is locally `|Im w|` with `(w')²` given by
the parameters. The claim is that the limit differential has a height on the full domain. (1) `phi_near`: near a special point `a`, with `a² = x_k²`, the limit
function is `(p - a)^N` times a function without zero; the cases are `a = 0` and `a ≠ 0`. (2) `end_height`: let `V` be the plane without `0` and without the
points `±x_k`. It is open and connected. Take an ultrafilter of parameters `s → 0`. If the heights are bounded at a point of `V`, they converge near it, and the
limit is a local height. One bounded point comes from an estimate along a ray that starts at a zero: the height at distance `t` is at most `C √t`. The set of
the points of `V` where the heights are bounded is open and closed in `V`, so it is `V`. This gives a height on `V`. (3) At a special point the limit height is
extended. By the parity of `N` there is a primitive near the point, or a primitive on its double cover. In the first case the extension is `|Im w + c|`; in the
second case the height is the local height with value `0` at the point. At the zero from which the ray starts, the estimate of (2) gives the value `0`.

FIDELITY. Support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

/-- `φ_x` near a special point `a`. -/
theorem phi_near {m : ℕ} {x : Fin n → ℂ} {a : ℂ} (ha : ∃ k, a ^ 2 = x k ^ 2) : ∃ (N : ℕ) (A : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ A (ball a (r ^ 2)) ∧
    (∀ p ∈ ball a (r ^ 2), A p ≠ 0) ∧ (∀ p ∈ ball a (r ^ 2), p ≠ a → p ≠ 0 ∧ (∀ k, p ^ 2 ≠ x k ^ 2) ∧ phi m x p = (p - a) ^ N * A p) ∧
    (a = 0 → N = 0 ∨ ∃ j₁ j₂, j₁ ≠ j₂ ∧ x j₁ = 0 ∧ x j₂ = 0) := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun k => a ^ 2 = x k ^ 2
  have hmem : ∀ k, k ∈ I ↔ a ^ 2 = x k ^ 2 := fun k => by simp [I]
  have hsplit : ∀ p, ∏ k, (p ^ 2 - x k ^ 2) ^ m = (∏ _k ∈ I, (p ^ 2 - a ^ 2) ^ m) * ∏ k ∈ Iᶜ, (p ^ 2 - x k ^ 2) ^ m := fun p => by
    rw [← Finset.prod_mul_prod_compl I]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [(hmem k).1 hk]
  have hev : ∀ᶠ p in 𝓝 a, (∀ k ∈ Iᶜ, p ^ 2 - x k ^ 2 ≠ 0) ∧ (a ≠ 0 → p ≠ 0 ∧ p + a ≠ 0) := by
    refine ((Finset.eventually_all _).2 fun k hk => ?_).and ?_
    · have h1 : a ^ 2 - x k ^ 2 ≠ 0 := sub_ne_zero.2 fun h => (Finset.mem_compl.1 hk) ((hmem k).2 h)
      exact (by fun_prop : ContinuousAt (fun p : ℂ => p ^ 2 - x k ^ 2) a).eventually_ne h1
    · by_cases h0 : a = 0
      · exact Eventually.of_forall fun _ h => (h h0).elim
      · have h1 : a + a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h0
        filter_upwards [continuousAt_id.eventually_ne h0, (by fun_prop : ContinuousAt (fun p : ℂ => p + a) a).eventually_ne h1] with p h2 h3 _ using ⟨h2, h3⟩
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hr : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hr0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hreg : ∀ p ∈ ball a ε, p ≠ a → p ≠ 0 ∧ ∀ k, p ^ 2 ≠ x k ^ 2 := by
    intro p hp hpa
    obtain ⟨h2, h3⟩ := h1 p hp
    have h4 : p ≠ 0 := by
      by_cases h0 : a = 0
      · rw [← h0]; exact hpa
      · exact (h3 h0).1
    refine ⟨h4, fun k hk => ?_⟩
    by_cases hkI : k ∈ I
    · have h5 : p ^ 2 = a ^ 2 := by rw [hk, ← (hmem k).1 hkI]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
      · exact hpa h6
      · by_cases h0 : a = 0
        · exact hpa (by rw [h6, h0, neg_zero])
        · exact (h3 h0).2 (by rw [h6]; ring)
    · exact h2 k (Finset.mem_compl.2 hkI) (sub_eq_zero.2 hk)
  by_cases h0 : a = 0
  · subst h0
    have hc1 : 1 ≤ I.card := by obtain ⟨k, hk⟩ := ha; exact Finset.card_pos.2 ⟨k, (hmem k).2 hk⟩
    refine ⟨2 * m * (I.card - 1), fun p => ∏ k ∈ Iᶜ, (p ^ 2 - x k ^ 2) ^ m, Real.sqrt ε, hr0, by fun_prop, ?_, ?_, fun _ => ?_⟩
    · rw [hr]; exact fun p hp => Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ ((h1 p hp).1 k hk)
    · rw [hr]; intro p hp hpa
      refine ⟨(hreg p hp hpa).1, (hreg p hp hpa).2, ?_⟩
      unfold phi
      rw [hsplit, div_eq_iff (pow_ne_zero _ hpa), Finset.prod_const]
      obtain ⟨c, hc⟩ : ∃ c, I.card = c + 1 := ⟨I.card - 1, by omega⟩
      rw [hc]; simp only [Nat.add_sub_cancel]; ring
    · by_cases hc2 : I.card = 1
      · left; rw [hc2]; simp
      · right
        obtain ⟨j₁, h2, j₂, h3, h4⟩ := Finset.one_lt_card.1 (by omega : 1 < I.card)
        have h5 : ∀ j ∈ I, x j = 0 := fun j hj => by have := (hmem j).1 hj; simpa using this.symm
        exact ⟨j₁, j₂, h4, h5 _ h2, h5 _ h3⟩
  · refine ⟨m * I.card, fun p => (p + a) ^ (m * I.card) * (∏ k ∈ Iᶜ, (p ^ 2 - x k ^ 2) ^ m) / p ^ (2 * m), Real.sqrt ε, hr0, ?_, ?_, ?_, fun h => (h0 h).elim⟩
    · rw [hr]; intro p hp
      have h2 := pow_ne_zero (2 * m) ((h1 p hp).2 h0).1
      refine DifferentiableAt.differentiableWithinAt ?_
      fun_prop (disch := assumption)
    · rw [hr]; intro p hp
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ((h1 p hp).2 h0).2) (Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ ((h1 p hp).1 k hk))) (pow_ne_zero _ ((h1 p hp).2 h0).1)
    · rw [hr]; intro p hp hpa
      refine ⟨(hreg p hp hpa).1, (hreg p hp hpa).2, ?_⟩
      unfold phi
      rw [hsplit, Finset.prod_const, show p ^ 2 - a ^ 2 = (p - a) * (p + a) by ring, ← pow_mul, mul_pow]; ring

set_option maxHeartbeats 1600000 in
/-- **The limit of the heights at the end point of the path.** -/
theorem end_height {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e * kp n m ≠ 0) {x v : Fin n → ℂ} (hx : x ≠ 0) {z y : ℝ → Fin n → ℂ} {k₀ : Fin n} (H : Ray x v z k₀)
    (hy : Tendsto y (𝓝[>] 0) (𝓝 0)) {h : ℝ → ℂ → ℝ} (hh : ∀ᶠ s : ℝ in 𝓝[>] 0, HS m e (z s) (y s) (h s)) :
    ∃ (F : ℂ → ℂ) (g : ℂ → ℝ), ContinuousOn F (dom x) ∧ (∀ p, p ≠ 0 → F p * p ^ (2 * m) = (e * kp n m) ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m) ∧ HeightOn (dom x) F g := by
  classical
  set e₀ := e * kp n m with he₀
  let Z : Set ℂ := {p | ∃ k, p ^ 2 = x k ^ 2}
  have hZf : Z.Finite := by
    have : Z ⊆ ⋃ k, {x k, -x k} := by
      rintro p ⟨k, hk⟩
      refine mem_iUnion.2 ⟨k, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h1 | h1 <;> simp [h1]
    exact (Set.finite_iUnion fun k => by simp).subset this
  let V : Set ℂ := (insert 0 Z)ᶜ
  have hVo : IsOpen V := (hZf.insert 0).isClosed.isOpen_compl
  have hVc : IsPreconnected V := ((hZf.insert 0).countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hV : ∀ p, p ∈ V ↔ p ≠ 0 ∧ ∀ k, p ^ 2 ≠ x k ^ 2 := fun p => by
    simp only [V, Z, mem_compl_iff, mem_insert_iff, mem_ofPred_eq, not_or, not_exists, ne_eq]
  let 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hU : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  let f : (Fin n → ℂ) × (Fin n → ℂ) → ℂ → ℂ := fun w p => phi m w.1 p * (e₀ + kk m w.1 w.2 p) ^ 2
  have hlim : Tendsto (fun s => (z s, y s)) 𝒰 (𝓝 (x, (0 : Fin n → ℂ))) := (H.lim.prodMk_nhds hy).mono_left hU
  have hf0 : ∀ p, f (x, 0) p = phi m x p * e₀ ^ 2 := fun p => by simp [f, kk]
  have hfne : ∀ p ∈ V, f (x, 0) p ≠ 0 := fun p hp => by
    rw [hf0]; exact mul_ne_zero (phi_ne ((hV p).1 hp).1 ((hV p).1 hp).2) (pow_ne_zero 2 he)
  have hh' : ∀ᶠ s in (𝒰 : Filter ℝ), HS m e (z s) (y s) (h s) := hU hh
  have step : ∀ p₀ ∈ V, ∃ ρ > 0, ball p₀ ρ ⊆ V ∧ ∀ q ∈ ball p₀ ρ, (∃ M, ∀ᶠ s in (𝒰 : Filter ℝ), |h s q| ≤ M) →
      ∃ (W : ℂ → ℂ) (c : ℝ), DifferentiableOn ℂ W (ball p₀ ρ) ∧ (∀ p ∈ ball p₀ ρ, deriv W p ^ 2 = f (x, 0) p) ∧
        ∀ p ∈ ball p₀ ρ, Tendsto (fun s => h s p) 𝒰 (𝓝 |(W p).im + c|) := by
    intro p₀ hp₀
    have h1 : ∀ᶠ w : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ in 𝓝 ((x, 0), p₀), w.2 ≠ 0 ∧ ∀ k, w.2 ^ 2 ≠ w.1.1 k ^ 2 := by
      refine (continuous_snd.continuousAt.eventually_ne ((hV p₀).1 hp₀).1).and (eventually_all.2 fun k => ?_)
      have h2 : ContinuousAt (fun w : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ => w.2 ^ 2 - w.1.1 k ^ 2) ((x, 0), p₀) := by fun_prop
      exact (h2.eventually_ne (sub_ne_zero.2 (((hV p₀).1 hp₀).2 k))).mono fun w hw => sub_ne_zero.1 hw
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine limit_step (f := f) (x := (x, (0 : Fin n → ℂ))) (h1.mono fun w hw => ?_) (hfne p₀ hp₀) 𝒰 (g := fun s => (z s, y s)) hlim (h := h) (Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial)
      (N := ball p₀ ρ ∩ V) (inter_mem (ball_mem_nhds _ hρ) (hVo.mem_nhds hp₀)) ?_ |> fun ⟨ρ', h3, h4, h5⟩ => ⟨ρ', h3, h4.trans inter_subset_right, h5⟩
    · obtain ⟨⟨a, b⟩, p⟩ := w
      exact fam_cont m e₀ hw.1 hw.2
    · filter_upwards [hh', hlim.eventually (ball_mem_nhds _ hρ)] with s h3 h4 p hp _
      have h5 := h2 ((z s, y s), p) (by rw [← ball_prod_same]; exact ⟨h4, hp.1⟩)
      exact h3.loc p h5.1 h5.2
  let Bd : ℂ → Prop := fun p => ∃ M, ∀ᶠ s in (𝒰 : Filter ℝ), |h s p| ≤ M
  have hBstep : ∀ p₀ ∈ V, ∃ ρ > 0, ball p₀ ρ ⊆ V ∧ ∀ q ∈ ball p₀ ρ, Bd q → ∀ p ∈ ball p₀ ρ, Bd p := by
    intro p₀ hp₀
    obtain ⟨ρ, hρ, h1, h2⟩ := step p₀ hp₀
    refine ⟨ρ, hρ, h1, fun q hq hB p hp => ?_⟩
    obtain ⟨W, c, _, _, h3⟩ := h2 q hq hB
    exact ⟨_, ((h3 p hp).abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun s hs => hs.le⟩
  have hext : ∀ a, Ext m z a → ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ C ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ t ∈ Ioc 0 ρ, ∀ᶠ s in (𝒰 : Filter ℝ), h s (a + t * u) ≤ C * Real.sqrt t := by
    rintro a ⟨u, hu, b, hb, ρ, hρ, hρ1, D, hD, h1⟩
    set D' := D + 1 with hD'
    set C := Real.sqrt D' * (‖e₀‖ + n * m * D' ^ 2) with hC
    have hC0 : 0 ≤ C := by positivity
    refine ⟨u, hu, 2 * C, by positivity, ρ, hρ, fun t ht => ?_⟩
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * b < t := by
      have h3 : Tendsto (fun s : ℝ => s * b) (𝓝[>] 0) (𝓝 0) := by
        have := (continuous_mul_const b).tendsto 0
        rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      exact h3.eventually (gt_mem_nhds ht.1)
    have hy1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ‖y s k‖ ≤ D' := by
      rw [tendsto_pi_nhds] at hy
      refine eventually_all.2 fun k => ((hy k).norm.eventually (gt_mem_nhds (?_ : ‖(0 : Fin n → ℂ) k‖ < D'))).mono fun s hs => hs.le
      simp only [Pi.zero_apply, norm_zero]; positivity
    filter_upwards [hU h1, hh', hU h2, hU hy1, hU self_mem_nhdsWithin] with s h3 h4 h5 h6 h7
    obtain ⟨⟨k, hk⟩, h8, h9⟩ := h3
    have hs0 : 0 ≤ s * b := mul_nonneg (le_of_lt h7) hb
    have h10 := ray_est (f := fun p => phi m (z s) p * (e * kp n m + kk m (z s) (y s) p) ^ 2) (h := h s) (ζ := a) hu h5 hC0 (fun r hr => ?_) (h4.zero _ k hk) (fun r hr => ?_) (fun r hr => ?_)
    · refine h10.trans ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
    · rcases hr.1.eq_or_lt with h11 | h11
      · rw [← h11]; exact h4.cont _ h8
      · exact h4.cont _ (h9 r h11 (hr.2.trans ht.2)).1
    · obtain ⟨g1, g2, _, _⟩ := h9 r hr.1 (hr.2.trans ht.2)
      exact h4.loc _ g1 g2
    · obtain ⟨_, _, g3, g4⟩ := h9 r hr.1 (hr.2.trans ht.2)
      have hσ : 0 < r - s * b := sub_pos.2 hr.1
      refine slope_star hσ (by linarith [hr.2, ht.2]) (by positivity) (g3.trans (by gcongr; linarith)) (fun k => (g4 k).trans (by gcongr; linarith)) h6
  have hB1 : ∃ p ∈ V, Bd p := by
    obtain ⟨k, hk⟩ : ∃ l, x l ≠ 0 := by by_contra hcon; push Not at hcon; exact hx (funext hcon)
    obtain ⟨u, hu, C, hC, ρ, hρ, h1⟩ := hext (x k) (ext_ne hm H hk ⟨k, rfl⟩)
    obtain ⟨N, A, r, hr, _, _, h2, _⟩ := phi_near (m := m) (x := x) (a := x k) ⟨k, rfl⟩
    set t := min ρ (r ^ 2 / 2) with ht
    have ht0 : 0 < t := by positivity
    have hn : ‖x k + (t : ℂ) * u - x k‖ = t := by rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    obtain ⟨h3, h4, _⟩ := h2 (x k + t * u) (by rw [mem_ball, dist_eq_norm, hn]; exact (min_le_right _ _).trans_lt (by linarith [pow_pos hr 2]))
      (fun h => by rw [h, sub_self, norm_zero] at hn; exact ht0.ne hn)
    refine ⟨_, (hV _).2 ⟨h3, h4⟩, C * Real.sqrt t, ?_⟩
    filter_upwards [h1 t ⟨ht0, min_le_left _ _⟩, hh'] with s h5 h6
    rw [abs_of_nonneg (h6.nonneg _)]; exact h5
  have hBall : ∀ p ∈ V, Bd p := by
    obtain ⟨p₁, hp₁, hB⟩ := hB1
    have h1 : V ⊆ {p | ∃ ρ > 0, ball p ρ ⊆ V ∧ ∀ q ∈ ball p ρ, Bd q} := by
      refine hVc.subset_of_closure_inter_subset ?_ ⟨p₁, hp₁, ?_⟩ ?_
      · rw [Metric.isOpen_iff]
        rintro p ⟨ρ, hρ, h2, h3⟩
        refine ⟨ρ / 2, by positivity, fun q hq => ⟨ρ / 2, by positivity, ?_, ?_⟩⟩
        all_goals
          have h4 : ball q (ρ / 2) ⊆ ball p ρ := ball_subset_ball' (by rw [mem_ball] at hq; linarith)
        · exact h4.trans h2
        · exact fun r hr => h3 r (h4 hr)
      · obtain ⟨ρ, hρ, h2, h3⟩ := hBstep p₁ hp₁
        exact ⟨ρ, hρ, h2, h3 p₁ (mem_ball_self hρ) hB⟩
      · rintro p ⟨h2, h3⟩
        obtain ⟨ρ, hρ, h4, h5⟩ := hBstep p h3
        obtain ⟨q, hq, ρ', hρ', _, h6⟩ := (Metric.mem_closure_iff.1 h2 ρ hρ) |> fun ⟨q, h7, h8⟩ => (⟨q, by rw [mem_ball, dist_comm]; exact h8, h7⟩ : ∃ q ∈ ball p ρ, _)
        exact ⟨ρ, hρ, h4, h5 q hq (h6 q (mem_ball_self hρ'))⟩
    intro p hp
    obtain ⟨ρ, hρ, _, h2⟩ := h1 hp
    exact h2 p (mem_ball_self hρ)
  let HL : ℂ → ℝ := fun p => limUnder (𝒰 : Filter ℝ) fun s => h s p
  have hstep2 : ∀ p₀ ∈ V, Loc (fun p => phi m x p * e₀ ^ 2) HL p₀ ∧ Tendsto (fun s => h s p₀) 𝒰 (𝓝 (HL p₀)) := by
    intro p₀ hp₀
    obtain ⟨ρ, hρ, h1, h2⟩ := step p₀ hp₀
    obtain ⟨W, c, h3, h4, h5⟩ := h2 p₀ (mem_ball_self hρ) (hBall p₀ hp₀)
    have h6 : ∀ p ∈ ball p₀ ρ, HL p = |(W p).im + c| := fun p hp => (h5 p hp).limUnder_eq
    refine ⟨⟨fun q => W q + c * Complex.I, (h3.analyticAt (ball_mem_nhds p₀ hρ)).add analyticAt_const, ?_⟩, by rw [h6 p₀ (mem_ball_self hρ)]; exact h5 p₀ (mem_ball_self hρ)⟩
    filter_upwards [ball_mem_nhds p₀ hρ] with q hq
    refine ⟨by rw [h6 q hq]; simp, ?_⟩
    rw [deriv_add_const, h4 q hq, hf0]
  have hHL0 : ∀ p ∈ V, 0 ≤ HL p := fun p hp => ge_of_tendsto (hstep2 p hp).2 (hh'.mono fun s hs => hs.nonneg p)
  have hray : ∀ a, Ext m z a → ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ C ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ t ∈ Ioc 0 ρ, a + t * u ∈ V → HL (a + t * u) ≤ C * Real.sqrt t := by
    intro a ha
    obtain ⟨u, hu, C, hC, ρ, hρ, h1⟩ := hext a ha
    exact ⟨u, hu, C, hC, ρ, hρ, fun t ht hV' => le_of_tendsto (hstep2 _ hV').2 (h1 t ht)⟩
  obtain ⟨F, hFc, hFeq, hFz⟩ : ∃ F : ℂ → ℂ, (∀ p ∈ dom x, ContinuousAt F p) ∧ (∀ p, p ≠ 0 → F p = phi m x p * e₀ ^ 2) ∧ True := by
    by_cases hz : ∃ k, x k = 0
    · obtain ⟨k, hk⟩ := hz
      refine ⟨fun p => e₀ ^ 2 * ∏ j ∈ Finset.univ.erase k, (p ^ 2 - x j ^ 2) ^ m, fun p _ => by fun_prop, fun p hp => ?_, trivial⟩
      unfold phi
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hk]
      have := pow_ne_zero (2 * m) hp
      field_simp
      ring
    · exact ⟨fun p => phi m x p * e₀ ^ 2, fun p hp => (phi_an (hp.resolve_right hz)).continuousAt.mul continuousAt_const, fun p _ => rfl, trivial⟩
  have hsp : ∀ a, a ∈ dom x → (∃ k, a ^ 2 = x k ^ 2) → ∃ c ≥ (0 : ℝ), ContinuousAt (Function.update HL a c) a ∧ (F a = 0 → c = 0) ∧ (F a ≠ 0 → Loc F (Function.update HL a c) a) := by
    intro a ha hak
    obtain ⟨N, A, r, hr, hA, hA0, h2, h3⟩ := phi_near (m := m) (x := x) hak
    have hr2 : 0 < r ^ 2 := by positivity
    have hinV : ∀ p ∈ ball a (r ^ 2), p ≠ a → p ∈ V := fun p hp hpa => (hV p).2 ⟨(h2 p hp hpa).1, (h2 p hp hpa).2.1⟩
    have hFn : ∀ p ∈ ball a (r ^ 2), F p = (p - a) ^ N * (A p * e₀ ^ 2) := by
      have h4 : ∀ p ∈ ball a (r ^ 2), p ≠ a → F p = (p - a) ^ N * (A p * e₀ ^ 2) := fun p hp hpa => by
        rw [hFeq p (h2 p hp hpa).1, (h2 p hp hpa).2.2]; ring
      intro p hp
      by_cases hpa : p = a
      · subst hpa
        have h5 : Tendsto F (𝓝[≠] p) (𝓝 (F p)) := (hFc p ha).tendsto.mono_left nhdsWithin_le_nhds
        have h6 : Tendsto (fun q => (q - p) ^ N * (A q * e₀ ^ 2)) (𝓝[≠] p) (𝓝 ((p - p) ^ N * (A p * e₀ ^ 2))) := by
          have h7 : ContinuousAt A p := (hA.differentiableAt (ball_mem_nhds p hr2)).continuousAt
          have h8 : ContinuousAt (fun q => (q - p) ^ N * (A q * e₀ ^ 2)) p := by fun_prop
          exact h8.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique h5 (h6.congr' ?_)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr2)] with q hq hq2 using (h4 q hq2 hq).symm
      · exact h4 p hp hpa
    have hlocp : ∀ p ∈ ball a (r ^ 2), p ≠ a → Loc F HL p := fun p hp hpa => (hstep2 p (hinV p hp hpa)).1.congr (by
      filter_upwards [isOpen_ne.mem_nhds (h2 p hp hpa).1] with q hq using hFeq q hq) (Eventually.of_forall fun _ => rfl)
    have hFne : ∀ p ∈ ball a (r ^ 2), p ≠ a → F p ≠ 0 := fun p hp hpa => by
      rw [hFn p hp]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hpa)) (mul_ne_zero (hA0 p hp) (pow_ne_zero 2 he))
    have hAd : DifferentiableOn ℂ (fun p => A p * e₀ ^ 2) (ball a (r ^ 2)) := hA.mul_const _
    have hAn : ∀ p ∈ ball a (r ^ 2), A p * e₀ ^ 2 ≠ 0 := fun p hp => mul_ne_zero (hA0 p hp) (pow_ne_zero 2 he)
    rcases Nat.even_or_odd N with hN | hN
    · obtain ⟨q, hq⟩ := hN
      obtain ⟨B, hB, hB2⟩ := exists_sqrt_ball hAd hAn
      obtain ⟨W, hW0, hW⟩ := ((by fun_prop : DifferentiableOn ℂ (fun p : ℂ => (p - a) ^ q) (ball a (r ^ 2))).mul hB).isExactOn_ball.with_val_at a 0
      have hWd : DifferentiableOn ℂ W (ball a (r ^ 2)) := fun p hp => (hW p hp).differentiableAt.differentiableWithinAt
      have hW2 : ∀ p ∈ ball a (r ^ 2), deriv W p ^ 2 = F p := fun p hp => by
        rw [(hW p hp).deriv, hFn p hp, ← hB2 p hp, hq, Pi.mul_apply]; ring
      have hpre : IsPreconnected (ball a (r ^ 2) \ {a}) := by
        have h4 := (punctured_preconnected (r ^ 2)).image (fun p => p + a) (by fun_prop)
        have h5 : (fun p => p + a) '' (ball (0 : ℂ) (r ^ 2) \ {0}) = ball a (r ^ 2) \ {a} := by
          ext p; constructor
          · rintro ⟨q, ⟨h6, h7⟩, rfl⟩
            exact ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; simpa using h6, fun h8 => h7 (by simpa using h8)⟩
          · rintro ⟨h6, h7⟩
            exact ⟨p - a, ⟨by rw [mem_ball, dist_eq_norm] at h6; simpa using h6, fun h8 => h7 (sub_eq_zero.1 h8)⟩, by ring⟩
        rwa [h5] at h4
      have hmid : a + ((r ^ 2 / 2 : ℝ) : ℂ) ∈ ball a (r ^ 2) \ {a} := by
        refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith, fun h4 => ?_⟩
        have h5 : ((r ^ 2 / 2 : ℝ) : ℂ) = 0 := by simpa using h4
        have : r ^ 2 / 2 = 0 := by exact_mod_cast h5
        linarith
      obtain ⟨c, hc⟩ := height_const (f := F) (h := HL) (S := W) (isOpen_ball.sdiff isClosed_singleton) hpre ⟨_, hmid⟩ (fun p hp => hlocp p hp.1 hp.2)
        (hWd.mono sdiff_subset) (fun p hp => hW2 p hp.1) (fun p hp => hFne p hp.1 hp.2)
      have hWa : AnalyticAt ℂ W a := hWd.analyticAt (ball_mem_nhds _ hr2)
      have hupd : ∀ᶠ p in 𝓝 a, Function.update HL a |c| p = |(W p).im + c| := by
        filter_upwards [ball_mem_nhds a hr2] with p hp
        by_cases hpa : p = a
        · rw [hpa, Function.update_self, hW0]; simp
        · rw [Function.update_of_ne hpa]; exact hc p ⟨hp, hpa⟩
      have hct : ContinuousAt (Function.update HL a |c|) a :=
        (((Complex.continuous_im.continuousAt.comp hWa.continuousAt).add continuousAt_const).abs).congr (hupd.mono fun q hq => hq.symm)
      refine ⟨|c|, abs_nonneg _, hct, fun hF0 => ?_, fun _ => ⟨fun q => W q + c * Complex.I, hWa.add analyticAt_const, ?_⟩⟩
      ·
        have hN0 : N ≠ 0 := by
          rintro rfl
          rw [hFn a (mem_ball_self hr2), pow_zero, one_mul] at hF0
          exact hAn a (mem_ball_self hr2) hF0
        have hE : Ext m z a := by
          by_cases ha0 : a = 0
          · rcases h3 ha0 with h4 | ⟨j₁, j₂, h4, h5, h6⟩
            · exact (hN0 h4).elim
            · rw [ha0]; exact ext_zero hm H h4 h5 h6
          · exact ext_ne hm H ha0 hak
        obtain ⟨u, hu, C, hC, ρ, hρ, h4⟩ := hray a hE
        have hγ : Tendsto (fun t : ℝ => a + (t : ℂ) * u) (𝓝[>] 0) (𝓝 a) := by
          have : Continuous fun t : ℝ => a + (t : ℂ) * u := by fun_prop
          have h5 := this.tendsto 0
          simp only [Complex.ofReal_zero, zero_mul, add_zero] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        have h5 := hct.tendsto.comp hγ
        rw [Function.update_self] at h5
        have h6 : Tendsto (fun t : ℝ => C * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun t : ℝ => C * Real.sqrt t := by fun_prop
          have h7 := this.tendsto 0
          simp only [Real.sqrt_zero, mul_zero] at h7
          exact h7.mono_left nhdsWithin_le_nhds
        refine le_antisymm (le_of_tendsto_of_tendsto h5 h6 ?_) (abs_nonneg _)
        filter_upwards [hγ.eventually (ball_mem_nhds a hr2), Ioc_mem_nhdsGT hρ] with t h7 h8
        have h9 : a + (t : ℂ) * u ≠ a := fun h => by
          have h10 : (t : ℂ) * u = 0 := by simpa using h
          rcases mul_eq_zero.1 h10 with h11 | h11
          · exact h8.1.ne' (by exact_mod_cast h11)
          · rw [h11, norm_zero] at hu; exact zero_ne_one hu
        show Function.update HL a |c| (a + t * u) ≤ _
        rw [Function.update_of_ne h9]
        exact h4 t h8 (hinV _ h7 h9)
      · filter_upwards [hupd, ball_mem_nhds a hr2] with q h4 h5
        exact ⟨by rw [h4]; simp, by rw [deriv_add_const]; exact hW2 q h5⟩
    · obtain ⟨Ω, hΩ⟩ := exists_mod (F := F) (A := fun p => A p * e₀ ^ 2) (a := fun p => p - a) hr hAd hAn (by fun_prop) hN (fun p hp hpa => by
        rw [hFn p hp, div_self (sub_ne_zero.2 hpa)]; ring)
      have hfill := fill (ρ := 0) le_rfl hr hΩ (h := HL) (fun p h4 h5 => hlocp p (by rw [mem_ball, dist_eq_norm]; exact h5) (fun h6 => by rw [h6] at h4; simp at h4))
        (fun p h4 h5 h6 => hFne p (by rw [mem_ball, dist_eq_norm]; exact h5) h4 h6.self_of_nhds)
      have hupd : ∀ᶠ p in 𝓝 a, hl a Ω p = Function.update HL a 0 p := by
        filter_upwards [ball_mem_nhds a hr2] with p hp
        by_cases hpa : p = a
        · rw [hpa, Function.update_self]; exact hl_zero hr hΩ
        · rw [Function.update_of_ne hpa]
          refine (hfill p ?_ (by rw [← dist_eq_norm]; exact hp)).symm
          rw [zero_pow two_ne_zero]; exact norm_pos_iff.2 (sub_ne_zero.2 hpa)
      refine ⟨0, le_refl _, (hl_cont hr hΩ).congr hupd, fun _ => rfl, fun hF0 => ?_⟩
      exfalso; apply hF0
      rw [hFn a (mem_ball_self hr2), sub_self, zero_pow (by rintro rfl; exact absurd hN (by decide)), zero_mul]
  choose! c hc0 hc1 hc2 hc3 using hsp
  let g : ℂ → ℝ := fun p => if ∃ k, p ^ 2 = x k ^ 2 then c p else HL p
  have hgV : ∀ p ∈ V, ∀ᶠ q in 𝓝 p, g q = HL q := fun p hp => by
    filter_upwards [hVo.mem_nhds hp] with q hq
    simp only [g]; rw [if_neg]; rintro ⟨k, hk⟩; exact ((hV q).1 hq).2 k hk
  have hgZ : ∀ a, (∃ k, a ^ 2 = x k ^ 2) → ∀ᶠ q in 𝓝 a, Function.update HL a (c a) q = g q := fun a ha => by
    obtain ⟨N, A, r, hr, _, _, h2, _⟩ := phi_near (m := m) (x := x) ha
    filter_upwards [ball_mem_nhds a (by positivity : 0 < r ^ 2)] with q hq
    by_cases hqa : q = a
    · subst hqa; simp only [Function.update_self, g, if_pos ha]
    · rw [Function.update_of_ne hqa]; simp only [g]; rw [if_neg]
      rintro ⟨k, hk⟩; exact (h2 q hq hqa).2.1 k hk
  have hdomV : ∀ p ∈ dom x, (¬ ∃ k, p ^ 2 = x k ^ 2) → p ∈ V := by
    rintro p hp h1
    refine (hV p).2 ⟨?_, fun k hk => h1 ⟨k, hk⟩⟩
    rcases hp with hp | ⟨k, hk⟩
    · exact hp
    · rintro rfl; exact h1 ⟨k, by rw [hk]⟩
  have hFV : ∀ p ∈ V, ∀ᶠ q in 𝓝 p, F q = phi m x q * e₀ ^ 2 := fun p hp => by
    filter_upwards [isOpen_ne.mem_nhds ((hV p).1 hp).1] with q hq using hFeq q hq
  refine ⟨F, g, fun p hp => (hFc p hp).continuousWithinAt, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp h0 => ?_, fun p hp h0 => ?_⟩
  · rw [hFeq p hp]; unfold phi
    have := pow_ne_zero (2 * m) hp
    field_simp
  · by_cases h1 : ∃ k, p ^ 2 = x k ^ 2
    · exact ((hc1 p hp h1).congr (hgZ p h1)).continuousWithinAt
    · have h2 := hdomV p hp h1
      exact ((hstep2 p h2).1.cont.congr ((hgV p h2).mono fun _ h => h.symm)).continuousWithinAt
  · by_cases h1 : ∃ k, p ^ 2 = x k ^ 2
    · simp only [g, if_pos h1]; exact hc0 p hp h1
    · simp only [g, if_neg h1]; exact hHL0 p (hdomV p hp h1)
  · by_cases h1 : ∃ k, p ^ 2 = x k ^ 2
    · simp only [g, if_pos h1]; exact hc2 p hp h1 h0
    · exfalso
      have h2 := hdomV p hp h1
      rw [hFeq p ((hV p).1 h2).1, ← hf0] at h0
      exact hfne p h2 h0
  · by_cases h1 : ∃ k, p ^ 2 = x k ^ 2
    · exact (hc3 p hp h1 h0).congr (Eventually.of_forall fun _ => rfl) ((hgZ p h1).mono fun _ h => h.symm)
    · have h2 := hdomV p hp h1
      exact (hstep2 p h2).1.congr (hFV p h2) (hgV p h2)

end DNPOS
