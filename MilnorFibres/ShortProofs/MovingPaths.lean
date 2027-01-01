/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.PathIntegrals
public import Library.MilnorSteps.PLIntegralsA
public import Library.MilnorSteps.PLIntegralsLoop

@[expose] public section

/-!
# Moving paths

HAND PROOF

**Statement.** Let `φ_y(p) = ∏ (p - y_ν)^(e_ν)`, where the points `y` depend continuously on `x`. (1) (`fam_path`, `fam_loop`) If two families of paths, or of loops, between the same zeros depend continuously on `x` and have the same middle part at `x₁` and near ends, then their integrals are equal for all `x` near `x₁`.
(2) (`nice`) Each path between two zeros can be changed near its ends to a path that starts and ends with positive speed.

**Proof.** (1) By compactness the points of the two paths for `x` near `x₁` are near the points of the path for `x₁`, uniformly on `[0,1]`, and the discs of `same_path` can be taken with one radius. At one parameter `s₀` the two branches have near values, which are not near `0`, so they belong together. (2) In the disc of a zero `c` the segment from `c` to a point `d` of the
path has the branch `(s/s₀)^(m/2) a h(p)/h(d)`, which has the given value `a` at `d`.

FIDELITY STATEMENT

A support file of Lemma 8.3. Its theorems are steps of the proof; the paper does not state them alone.
AI reader verdict: none, because no numbered statement of the paper is here.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.MovingPaths
open Complex Set MeasureTheory Filter Topology Metric
open PLZ1 (IsPath val phi pole)
open PathIntegrals

/-! ## Products of powers -/
section fam
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → ℤ}

/-- the function `∏ (p - y_ν)^(e_ν)` -/
def ph (e : ι → ℤ) (y : ι → ℂ) (p : ℂ) : ℂ := ∏ ν, (p - y ν) ^ e ν

theorem ph_diff {y : ι → ℂ} {p : ℂ} (h : ∀ ν, p ≠ y ν) : DifferentiableAt ℂ (ph e y) p := by
  unfold ph
  exact DifferentiableAt.fun_finsetProd fun ν _ => (differentiableAt_id.sub_const _).zpow (Or.inl (sub_ne_zero.2 (h ν)))

theorem ph_ne {y : ι → ℂ} {p : ℂ} (h : ∀ ν, p ≠ y ν) : ph e y p ≠ 0 := Finset.prod_ne_zero_iff.2 fun ν _ => zpow_ne_zero _ (sub_ne_zero.2 (h ν))

theorem ph_free (he : ∀ ν, e ν ≠ 0) {y : ι → ℂ} {p : ℂ} (h : ph e y p ≠ 0) (ν : ι) : p ≠ y ν := fun h1 =>
  h (Finset.prod_eq_zero (Finset.mem_univ ν) (by rw [h1, sub_self, zero_zpow _ (he ν)]))

theorem ph_zero {y : ι → ℂ} {i : ι} {m : ℕ} (hi : e i = m) {r : ℝ} (hr : 0 < r) (hs : ∀ ν, ν ≠ i → r ≤ dist (y ν) (y i)) : Zero (ph e y) m (y i) r := by
  have hne : ∀ p ∈ ball (y i) r, ∀ ν ∈ Finset.univ.erase i, p ≠ y ν := fun p hp ν hν h => by
    have := hs ν (Finset.ne_of_mem_erase hν)
    rw [← h] at this; exact absurd (mem_ball.1 hp) (not_lt.2 this)
  refine ⟨hr, fun p => ∏ ν ∈ Finset.univ.erase i, (p - y ν) ^ e ν, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact (DifferentiableAt.fun_finsetProd (f := fun ν p => (p - y ν) ^ e ν) (u := Finset.univ.erase i) fun ν hν => (differentiableAt_id.sub_const _).zpow (Or.inl (sub_ne_zero.2 (hne p hp ν hν)))).differentiableWithinAt
  · exact Finset.prod_ne_zero_iff.2 fun ν hν => zpow_ne_zero _ (sub_ne_zero.2 (hne p hp ν hν))
  · unfold ph; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi, zpow_natCast]

variable {X : Type} [TopologicalSpace X] {Y : X → ι → ℂ} {x₁ : X}

theorem ph_cont (hY : ContinuousAt Y x₁) {p : ℂ} (h : ∀ ν, p ≠ Y x₁ ν) : ContinuousAt (fun q : X × ℂ => ph e (Y q.1) q.2) (x₁, p) := by
  unfold ph
  refine tendsto_finsetProd _ fun ν _ => ?_
  have h1 : ContinuousAt (fun q : X × ℂ => q.2 - Y q.1 ν) (x₁, p) :=
    continuousAt_snd.sub (ContinuousAt.comp (f := Prod.fst) (g := fun x => Y x ν) (x := (x₁, p)) ((continuous_apply ν).continuousAt.comp hY) continuousAt_fst)
  exact h1.zpow₀ _ (Or.inl (sub_ne_zero.2 (h ν)))

/-- a family of paths with branches that depends continuously on `x` -/
structure Fam (e : ι → ℤ) (Y : X → ι → ℂ) (U : Set X) (Δ G : X → ℝ → ℂ) : Prop where
  Δc : ContinuousOn (fun q : ℝ × X => Δ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)
  Gc : ContinuousOn (fun q : ℝ × X => G q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)
  path : ∀ x ∈ U, IsPath (ph e (Y x)) ∅ (Δ x) (G x) 0 1

theorem near {U : Set X} {Δ : X → ℝ → ℂ} (h : ContinuousOn (fun q : ℝ × X => Δ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)) (hU : U ∈ 𝓝 x₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₁, ∀ s ∈ Icc (0:ℝ) 1, dist (Δ x s) (Δ x₁ s) < ε := by
  have hx := mem_of_mem_nhds hU
  have h1 : ∀ᶠ x in 𝓝 x₁, ∀ s ∈ Icc (0:ℝ) 1, s ∈ Icc (0:ℝ) 1 → x ∈ U → dist (Δ x s) (Δ x₁ s) < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have a1 : ∀ᶠ q : ℝ × X in 𝓝 (s, x₁), q ∈ Icc (0:ℝ) 1 ×ˢ U → dist (Δ q.2 q.1) (Δ x₁ s) < ε / 2 :=
      eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (h (s, x₁) ⟨hs, hx⟩) _ (half_pos hε))
    have a2 : ContinuousOn (Δ x₁) (Icc 0 1) := h.comp (f := fun s : ℝ => (s, x₁)) (by fun_prop) fun s hs => ⟨hs, hx⟩
    have a3 : ∀ᶠ t in 𝓝 s, t ∈ Icc (0:ℝ) 1 → dist (Δ x₁ t) (Δ x₁ s) < ε / 2 := eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (a2 s hs) _ (half_pos hε))
    have a1' : ∀ᶠ z : X × ℝ in 𝓝 (x₁, s), (z.2, z.1) ∈ Icc (0:ℝ) 1 ×ˢ U → dist (Δ z.1 z.2) (Δ x₁ s) < ε / 2 :=
      (continuous_swap.tendsto (x₁, s)).eventually a1
    filter_upwards [a1', (continuous_snd.tendsto (x₁, s)).eventually a3] with z b1 b2 b3 b4
    have b5 := b1 ⟨b3, b4⟩
    have b6 := b2 b3
    rw [dist_comm] at b6
    exact (dist_triangle _ (Δ x₁ s) _).trans_lt (by linarith)
  filter_upwards [h1, hU] with x h2 h3 s hs using h2 s hs hs h3

theorem atpt {U : Set X} {Δ : X → ℝ → ℂ} (h : ContinuousOn (fun q : ℝ × X => Δ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)) (hU : U ∈ 𝓝 x₁) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Tendsto (fun x => Δ x s) (𝓝 x₁) (𝓝 (Δ x₁ s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [near h hU hε] with x hx using hx s hs

/-- the middle part of two families, uniformly near `x₁` -/
theorem middle [Nonempty ι] (hY : ContinuousAt Y x₁) {U U' : Set X} (hU : U ∈ 𝓝 x₁) (hU' : U' ∈ 𝓝 x₁) {Δ G Δ' G' : X → ℝ → ℂ} (F : Fam e Y U Δ G) (F' : Fam e Y U' Δ' G') {s₀ s₁ : ℝ}
    (h0 : 0 ≤ s₀) (h01 : s₀ ≤ s₁) (h1 : s₁ ≤ 1) (hf : ∀ s ∈ Icc s₀ s₁, ∀ ν, Δ x₁ s ≠ Y x₁ ν) (ag : ∀ s ∈ Icc s₀ s₁, Δ' x₁ s = Δ x₁ s) (ag' : G' x₁ s₀ = G x₁ s₀) :
    ∃ ρ > 0, ∀ᶠ x in 𝓝 x₁, (∀ s ∈ Icc s₀ s₁, DifferentiableOn ℂ (ph e (Y x)) (ball (Δ x₁ s) ρ) ∧ ∀ p ∈ ball (Δ x₁ s) ρ, ph e (Y x) p ≠ 0) ∧
      (∀ s ∈ Icc s₀ s₁, Δ x s ∈ ball (Δ x₁ s) (ρ / 2) ∧ Δ' x s ∈ ball (Δ x₁ s) (ρ / 2)) ∧
      ∀ γ Γ, Br (ph e (Y x)) (ball (Δ x₁ s₀) ρ) γ Γ → γ (Δ x s₀) = G x s₀ → γ (Δ' x s₀) = G' x s₀ := by
  have hx := mem_of_mem_nhds hU
  have hI : Icc s₀ s₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h0 h1
  have hs0 : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.2 h01
  obtain ⟨ρ, hρ, hd⟩ : ∃ ρ > 0, ∀ s ∈ Icc s₀ s₁, ∀ ν, 3 * ρ ≤ dist (Δ x₁ s) (Y x₁ ν) := by
    have hc : ContinuousOn (fun s => infDist (Δ x₁ s) (range (Y x₁))) (Icc s₀ s₁) := (continuous_infDist_pt _).comp_continuousOn ((F.path x₁ hx).cont.mono hI)
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s₀, hs0⟩ hc
    have hpos : 0 < infDist (Δ x₁ t) (range (Y x₁)) := by
      refine ((finite_range (Y x₁)).isClosed.notMem_iff_infDist_pos (range_nonempty _)).1 ?_
      rintro ⟨ν, hν⟩; exact hf t ht ν hν.symm
    refine ⟨infDist (Δ x₁ t) (range (Y x₁)) / 3, by positivity, fun s hs ν => ?_⟩
    have := (isMinOn_iff.1 hmin s hs).trans (infDist_le_dist_of_mem (mem_range_self ν))
    linarith
  refine ⟨ρ, hρ, ?_⟩
  set d := Δ x₁ s₀ with hd0
  have av : ∀ p ∈ closedBall d ρ, ∀ ν, p ≠ Y x₁ ν := fun p hp ν h => by
    have h2 := hd s₀ hs0 ν
    rw [← h] at h2; rw [mem_closedBall, dist_comm] at hp; linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall d ρ).exists_bound_of_continuousOn (f := ph e (Y x₁)) fun p hp => (ph_diff (av p hp)).continuousAt.continuousWithinAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC d (mem_closedBall_self hρ.le))
  have ev1 : ∀ᶠ x in 𝓝 x₁, ∀ p ∈ closedBall d ρ, ‖ph e (Y x) p‖ < C + 1 := by
    refine (isCompact_closedBall d ρ).eventually_forall_of_forall_eventually fun p hp => ?_
    exact (ph_cont hY (av p hp)).norm.eventually_lt continuousAt_const (by have := hC p hp; simp only; linarith)
  have ev2 : ∀ᶠ x in 𝓝 x₁, dist (Y x) (Y x₁) < ρ := Metric.tendsto_nhds.1 hY ρ hρ
  have hg0 : G x₁ s₀ ≠ 0 := fun h => ph_ne (e := e) (hf s₀ hs0) (by rw [← (F.path x₁ hx).root s₀ (hI hs0), h]; simp)
  have t1 := atpt F.Δc hU (hI hs0)
  have t2 := atpt F'.Δc hU' (hI hs0)
  have t3 := atpt F.Gc hU (hI hs0)
  have t4 := atpt F'.Gc hU' (hI hs0)
  rw [ag s₀ hs0] at t2
  rw [ag'] at t4
  have ev3 : ∀ᶠ x in 𝓝 x₁, ‖G x s₀ - G' x s₀‖ + 2 * (C + 1) / ρ * (dist (Δ x s₀) d + dist (Δ' x s₀) d) < 2 * ‖G x s₀‖ := by
    have a1 : Tendsto (fun x => ‖G x s₀ - G' x s₀‖ + 2 * (C + 1) / ρ * (dist (Δ x s₀) d + dist (Δ' x s₀) d)) (𝓝 x₁) (𝓝 (‖G x₁ s₀ - G x₁ s₀‖ + 2 * (C + 1) / ρ * (dist d d + dist d d))) :=
      (t3.sub t4).norm.add (tendsto_const_nhds.mul ((t1.dist tendsto_const_nhds).add (t2.dist tendsto_const_nhds)))
    refine a1.eventually_lt (t3.norm.const_mul 2) ?_
    have := norm_pos_iff.2 hg0
    simp only [sub_self, norm_zero, dist_self, add_zero, mul_zero]; linarith
  filter_upwards [ev1, ev2, ev3, near F.Δc hU (half_pos hρ), near F'.Δc hU' (half_pos hρ), hU, hU'] with x b1 b2 b3 b4 b5 b6 b7
  have hav : ∀ s ∈ Icc s₀ s₁, ∀ p ∈ ball (Δ x₁ s) ρ, ∀ ν, p ≠ Y x ν := fun s hs p hp ν h => by
    have h2 := hd s hs ν
    have h3 := (dist_le_pi_dist (Y x) (Y x₁) ν).trans_lt b2
    rw [mem_ball, dist_comm] at hp
    have h4 := dist_triangle (Δ x₁ s) p (Y x₁ ν)
    rw [h] at h4 hp
    linarith
  have hin : ∀ s ∈ Icc s₀ s₁, Δ x s ∈ ball (Δ x₁ s) (ρ / 2) ∧ Δ' x s ∈ ball (Δ x₁ s) (ρ / 2) := fun s hs => ⟨b4 s (hI hs), by have := b5 s (hI hs); rwa [ag s hs] at this⟩
  refine ⟨fun s hs => ⟨fun p hp => (ph_diff (hav s hs p hp)).differentiableWithinAt, fun p hp => ph_ne (hav s hs p hp)⟩, hin, ?_⟩
  have hb : ball d (ρ / 2) ⊆ ball d ρ := ball_subset_ball (by linarith)
  refine sign_ok hρ (by positivity : 0 ≤ C + 1) (fun p hp => ?_) (hb (hin s₀ hs0).1) (hb (hin s₀ hs0).2) ((F'.path x b7).root s₀ (hI hs0)) b3
  nlinarith [b1 p (ball_subset_closedBall hp)]

/-- **two motions of a path between two zeros have the same integrals near `x₁`** -/
theorem fam_path (he : ∀ ν, e ν ≠ 0) (hY : ContinuousAt Y x₁) {U U' : Set X} (hU : U ∈ 𝓝 x₁) (hU' : U' ∈ 𝓝 x₁) {Δ G Δ' G' : X → ℝ → ℂ} (F : Fam e Y U Δ G) (F' : Fam e Y U' Δ' G')
    {m : ℕ} (hm : 1 ≤ m) {i j : ι} (hi : e i = m) (hj : e j = m) (en : ∀ x ∈ U, Δ x 0 = Y x i ∧ Δ x 1 = Y x j) (en' : ∀ x ∈ U', Δ' x 0 = Y x i ∧ Δ' x 1 = Y x j) {s₀ s₁ : ℝ}
    (h0 : 0 < s₀) (h01 : s₀ ≤ s₁) (h1 : s₁ < 1) (ag : ∀ s ∈ Icc s₀ s₁, Δ' x₁ s = Δ x₁ s) (ag' : G' x₁ s₀ = G x₁ s₀) {r : ℝ} (hr : 0 < r)
    (sp : ∀ ν, (ν ≠ i → 3 * r ≤ dist (Y x₁ ν) (Y x₁ i)) ∧ (ν ≠ j → 3 * r ≤ dist (Y x₁ ν) (Y x₁ j)))
    (d0 : ∀ τ ∈ Icc 0 s₀, dist (Δ x₁ τ) (Y x₁ i) < r / 3 ∧ dist (Δ' x₁ τ) (Y x₁ i) < r / 3) (d1 : ∀ τ ∈ Icc s₁ 1, dist (Δ x₁ τ) (Y x₁ j) < r / 3 ∧ dist (Δ' x₁ τ) (Y x₁ j) < r / 3) :
    ∀ᶠ x in 𝓝 x₁, val (Δ x) (G x) 0 1 = val (Δ' x) (G' x) 0 1 := by
  haveI : Nonempty ι := ⟨i⟩
  have hx := mem_of_mem_nhds hU
  obtain ⟨ρ, hρ, hev⟩ := middle hY hU hU' F F' h0.le h01 h1.le (fun s hs ν => ph_free he ((F.path x₁ hx).free s ⟨h0.trans_le hs.1, hs.2.trans_lt h1⟩) ν) ag ag'
  have hr3 : 0 < r / 3 := by positivity
  filter_upwards [hev, near F.Δc hU hr3, near F'.Δc hU' hr3, Metric.tendsto_nhds.1 hY _ hr3, hU, hU'] with x ⟨b1, b2, b3⟩ b4 b5 b6 b7 b8
  have hc := fun ν => (dist_le_pi_dist (Y x) (Y x₁) ν).trans_lt b6
  have sep : ∀ k ν : ι, 3 * r ≤ dist (Y x₁ ν) (Y x₁ k) → r ≤ dist (Y x ν) (Y x k) := fun k ν h => by
    have h3 := dist_triangle4 (Y x₁ ν) (Y x ν) (Y x k) (Y x₁ k)
    have h4 := hc ν; have h5 := hc k
    rw [dist_comm] at h4
    linarith
  have din : ∀ (k : ι) (z z₁ : ℂ), dist z z₁ < r / 3 → dist z₁ (Y x₁ k) < r / 3 → z ∈ ball (Y x k) r := fun k z z₁ h h' => by
    have h3 := dist_triangle4 z z₁ (Y x₁ k) (Y x k)
    have h5 := hc k
    rw [dist_comm] at h5
    rw [mem_ball]; linarith
  refine same_path hm h0.le h01 h1.le (F.path x b7) (F'.path x b8) (ph_zero hi hr fun ν hν => sep i ν ((sp ν).1 hν)) (ph_zero hj hr fun ν hν => sep j ν ((sp ν).2 hν))
    (en x b7).1 (en' x b8).1 (en x b7).2 (en' x b8).2 (fun τ hτ => ?_) (fun τ hτ => ?_) ((F.path x₁ hx).cont.mono (Icc_subset_Icc h0.le h1.le)) hρ b1 b2 b3
  · have hI : τ ∈ Icc (0:ℝ) 1 := ⟨hτ.1, hτ.2.trans (h01.trans h1.le)⟩
    exact ⟨din i _ _ (b4 τ hI) (d0 τ hτ).1, din i _ _ (b5 τ hI) (d0 τ hτ).2⟩
  · have hI : τ ∈ Icc (0:ℝ) 1 := ⟨h0.le.trans (h01.trans hτ.1), hτ.2⟩
    exact ⟨din j _ _ (b4 τ hI) (d1 τ hτ).1, din j _ _ (b5 τ hI) (d1 τ hτ).2⟩

/-- **two motions of a loop have the same integrals near `x₁`** -/
theorem fam_loop [Nonempty ι] (hY : ContinuousAt Y x₁) {U U' : Set X} (hU : U ∈ 𝓝 x₁) (hU' : U' ∈ 𝓝 x₁) {Δ G Δ' G' : X → ℝ → ℂ} (F : Fam e Y U Δ G) (F' : Fam e Y U' Δ' G')
    (en : ∀ x ∈ U, Δ x 0 = Δ x 1 ∧ G x 0 = G x 1) (en' : ∀ x ∈ U', Δ' x 0 = Δ' x 1 ∧ G' x 0 = G' x 1) (hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ ν, Δ x₁ s ≠ Y x₁ ν)
    (ag : Δ' x₁ = Δ x₁) (ag' : G' x₁ = G x₁) : ∀ᶠ x in 𝓝 x₁, val (Δ x) (G x) 0 1 = val (Δ' x) (G' x) 0 1 := by
  have hx := mem_of_mem_nhds hU
  obtain ⟨ρ, hρ, hev⟩ := middle hY hU hU' F F' le_rfl zero_le_one le_rfl hf (fun s _ => by rw [ag]) (by rw [ag'])
  filter_upwards [hev, hU, hU'] with x ⟨b1, b2, b3⟩ b7 b8
  exact same_loop zero_le_one (F.path x b7) (F'.path x b8) (F.path x₁ hx).cont hρ b1 b2 b3 (en x b7).1 (en x b7).2 (en' x b8).1 (en' x b8).2
/-! ## A path with good ends -/

theorem congr_path {φ φ' : ℂ → ℂ} {Pole Pole' : Set ℂ} {δ g : ℝ → ℂ} {s t : ℝ} (h : IsPath φ Pole δ g s t) (h1 : ∀ τ ∈ Icc s t, φ (δ τ) = φ' (δ τ)) (h2 : ∀ τ ∈ Icc s t, δ τ ∉ Pole') : IsPath φ' Pole' δ g s t :=
  ⟨h.le, h.cont, h.pw, h.gcont, fun τ hτ => (h.root τ hτ).trans (h1 τ hτ), h2, fun τ hτ => by rw [← h1 τ (Ioo_subset_Icc_self hτ)]; exact h.free τ hτ⟩

/-- the segment from a zero `c` to a point `d` of its disc -/
theorem seg {φ : ℂ → ℂ} {m : ℕ} {c d a : ℂ} {r t : ℝ} (ht : 0 < t) (hz : Zero φ m c r) (hd : d ∈ ball c r) (hdc : d ≠ c) (ha : a ^ 2 = φ d) :
    ∃ g : ℝ → ℂ, IsPath φ ∅ (fun s : ℝ => c + (s / t : ℝ) * (d - c)) g 0 t ∧ g t = a := by
  obtain ⟨hr, q, hq, h0, hφ⟩ := hz
  obtain ⟨h, h1, h2⟩ := exists_root hr hq h0
  have hne : ∀ p ∈ ball c r, h p ≠ 0 := fun p hp h3 => h0 p hp (by rw [← h2 p hp, h3]; simp)
  have hin : ∀ s ∈ Icc 0 t, c + ((s / t : ℝ) : ℂ) * (d - c) ∈ ball c r := fun s hs => by
    have h3 : 0 ≤ s / t := div_nonneg hs.1 ht.le
    have h4 : s / t ≤ 1 := (div_le_one ht).2 hs.2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
    rw [mem_ball, dist_eq_norm] at hd
    exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt hd
  have hc : Continuous fun s : ℝ => c + ((s / t : ℝ) : ℂ) * (d - c) := by fun_prop
  have hh : ∀ s, HasDerivAt (fun s : ℝ => c + ((s / t : ℝ) : ℂ) * (d - c)) ((1 / t : ℝ) * (d - c)) s := fun s => by
    have h3 : HasDerivAt (fun s : ℝ => ((s / t : ℝ) : ℂ)) ((1 / t : ℝ) : ℂ) s := ((hasDerivAt_id s).div_const t).ofReal_comp
    exact (h3.mul_const _).const_add c
  refine ⟨fun s => ((√(s / t) : ℝ) : ℂ) ^ m * (a * h (c + ((s / t : ℝ) : ℂ) * (d - c)) / h d), ⟨ht.le, hc.continuousOn, ⟨∅, ‖((1 / t : ℝ) : ℂ) * (d - c)‖, fun s _ _ => ⟨?_, ?_⟩⟩, ?_, fun s hs => ?_, fun _ _ => by simp, fun s hs => ?_⟩, ?_⟩
  · exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const t)).mul contDiff_const)).contDiffAt
  · rw [(hh s).deriv]
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div_const (continuousOn_const.mul (h1.continuousOn.comp hc.continuousOn hin)) _)
  · have h3 := hin s hs
    have h4 : ((√(s / t) : ℝ) : ℂ) ^ 2 = ((s / t : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hs.1 ht.le)]
    have h5 := hne d hd
    rw [hφ _ h3, ← h2 _ h3, add_sub_cancel_left, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, h4, mul_pow, div_pow, mul_pow, ha, hφ d hd, ← h2 d hd]
    field_simp
  · have h3 := hin s (Ioo_subset_Icc_self hs)
    rw [hφ _ h3, add_sub_cancel_left]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (div_pos hs.1 ht).ne') (sub_ne_zero.2 hdc))) (h0 _ h3)
  · simp only [div_self ht.ne', Real.sqrt_one, Complex.ofReal_one, one_pow, one_mul, add_sub_cancel]
    rw [mul_div_assoc, div_self (hne d hd), mul_one]

/-- a path that starts in `c` in the disc of `c` can be replaced near the start by a segment -/
theorem straight_start {φ : ℂ → ℂ} {m : ℕ} {c : ℂ} {r s₀ : ℝ} (h0 : 0 < s₀) (h1 : s₀ < 1) (hz : Zero φ m c r) {δ g : ℝ → ℂ} (h : IsPath φ ∅ δ g 0 1) (hd : δ s₀ ∈ ball c r) (hm : 1 ≤ m) :
    ∃ δ' g' : ℝ → ℂ, IsPath φ ∅ δ' g' 0 1 ∧ (∀ s ∈ Icc 0 s₀, δ' s = c + (s / s₀ : ℝ) * (δ s₀ - c)) ∧ (∀ s, s₀ ≤ s → δ' s = δ s ∧ g' s = g s) := by
  have hf := h.free s₀ ⟨h0, h1⟩
  have hdc : δ s₀ ≠ c := fun e => by
    obtain ⟨hr, q, -, -, hφ⟩ := hz
    exact hf (by rw [e, hφ c (mem_ball_self hr), sub_self, zero_pow (by omega), zero_mul])
  obtain ⟨g₀, p, e⟩ := seg h0 hz hd hdc (h.root s₀ ⟨h0.le, h1.le⟩)
  have e1 : c + ((s₀ / s₀ : ℝ) : ℂ) * (δ s₀ - c) = δ s₀ := by rw [div_self h0.ne']; push_cast; ring
  have k := (p.concat (sub_path h h0.le h1.le le_rfl) e1 e (by simp only [e1]; exact hf)).1
  refine ⟨_, _, k, fun s hs => if_pos hs.2, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp only [le_refl, if_true]; exact ⟨e1, e⟩
  · exact ⟨if_neg (not_le.2 hs), if_neg (not_le.2 hs)⟩

theorem flip_path {φ : ℂ → ℂ} {Pole : Set ℂ} {α a : ℝ → ℂ} (h : IsPath φ Pole α a 0 1) : IsPath φ Pole (fun τ => α (1 - τ)) (fun τ => a (1 - τ)) 0 1 := by
  have h1 := h.rev.shift (-1)
  have e : ∀ τ : ℝ, -(τ + -1) = 1 - τ := fun τ => by ring
  rw [show (-(1:ℝ)) - -1 = 0 by norm_num, show (-(0:ℝ)) - -1 = 1 by norm_num] at h1
  simpa only [e] using h1

/-- **a path with good ends**: the same path in the middle, segments in the discs of the two ends, positive speed at the ends -/
theorem nice (e : ι → ℤ) {y : ι → ℂ} {m : ℕ} (hm : 1 ≤ m) {i j : ι} (hi : e i = m) (hj : e j = m) (sp : ∀ ν, (ν ≠ i → y ν ≠ y i) ∧ (ν ≠ j → y ν ≠ y j)) {δ g : ℝ → ℂ}
    (h : IsPath (ph e y) ∅ δ g 0 1) (d0 : δ 0 = y i) (d1 : δ 1 = y j) (he : ∀ ν, e ν ≠ 0) :
    ∃ (r s₀ s₁ : ℝ) (δ' g' : ℝ → ℂ), 0 < r ∧ 0 < s₀ ∧ s₀ ≤ s₁ ∧ s₁ < 1 ∧ (∀ ν, (ν ≠ i → 3 * r ≤ dist (y ν) (y i)) ∧ (ν ≠ j → 3 * r ≤ dist (y ν) (y j))) ∧
      IsPath (ph e y) ∅ δ' g' 0 1 ∧ δ' 0 = y i ∧ δ' 1 = y j ∧ (∀ s ∈ Icc s₀ s₁, δ' s = δ s) ∧ g' s₀ = g s₀ ∧
      (∀ τ ∈ Icc 0 s₀, dist (δ τ) (y i) < r / 3 ∧ dist (δ' τ) (y i) < r / 3) ∧ (∀ τ ∈ Icc s₁ 1, dist (δ τ) (y j) < r / 3 ∧ dist (δ' τ) (y j) < r / 3) ∧
      ∃ C > 0, ∀ s ∈ Ioo (0:ℝ) 1, C * (s * (1 - s)) ≤ ‖δ' s - y i‖ ∧ C * (s * (1 - s)) ≤ ‖δ' s - y j‖ := by
  -- the radius
  have rad : ∀ k : ι, (∀ ν, ν ≠ k → y ν ≠ y k) → ∃ r > 0, ∀ ν, ν ≠ k → 3 * r ≤ dist (y ν) (y k) := fun k hk => by
    by_cases hn : (Finset.univ.erase k).Nonempty
    · obtain ⟨μ, hμ, hmin⟩ := (Finset.univ.erase k).exists_min_image (fun ν => dist (y ν) (y k)) hn
      refine ⟨dist (y μ) (y k) / 3, div_pos (dist_pos.2 (hk μ (Finset.ne_of_mem_erase hμ))) (by norm_num), fun ν hν => ?_⟩
      have := hmin ν (Finset.mem_erase.2 ⟨hν, Finset.mem_univ _⟩); linarith
    · exact ⟨1, one_pos, fun ν hν => absurd ⟨ν, Finset.mem_erase.2 ⟨hν, Finset.mem_univ _⟩⟩ hn⟩
  obtain ⟨r1, hr1, q1⟩ := rad i fun ν => (sp ν).1
  obtain ⟨r2, hr2, q2⟩ := rad j fun ν => (sp ν).2
  set r := min r1 r2 with hrd
  have hr : 0 < r := lt_min hr1 hr2
  have hr3 : 0 < r / 3 := by positivity
  have q1' : ∀ ν, ν ≠ i → 3 * r ≤ dist (y ν) (y i) := fun ν hν => (by have := min_le_left r1 r2; linarith : 3 * r ≤ 3 * r1).trans (q1 ν hν)
  have q2' : ∀ ν, ν ≠ j → 3 * r ≤ dist (y ν) (y j) := fun ν hν => (by have := min_le_right r1 r2; linarith : 3 * r ≤ 3 * r2).trans (q2 ν hν)
  -- the two parameters
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous h.cont) (r / 3) hr3
  set σ := min (η / 2) (1 / 2) with hσ
  have hσ0 : 0 < σ := lt_min (by linarith) (by norm_num)
  have hσ1 : σ < η := (min_le_left _ _).trans_lt (by linarith)
  have hσ2 : σ ≤ 1 / 2 := min_le_right _ _
  have u0 : ∀ τ ∈ Icc 0 σ, dist (δ τ) (y i) < r / 3 := fun τ hτ => by
    rw [← d0]; exact hu τ ⟨hτ.1, by linarith [hτ.2]⟩ 0 ⟨le_rfl, zero_le_one⟩ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; linarith [hτ.2])
  have u1 : ∀ τ ∈ Icc (1 - σ) 1, dist (δ τ) (y j) < r / 3 := fun τ hτ => by
    rw [← d1]; exact hu τ ⟨by linarith [hτ.1], hτ.2⟩ 1 ⟨zero_le_one, le_rfl⟩ (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1])
  have zi : Zero (ph e y) m (y i) r := ph_zero hi hr fun ν hν => by linarith [q1' ν hν]
  have zj : Zero (ph e y) m (y j) r := ph_zero hj hr fun ν hν => by linarith [q2' ν hν]
  have ball3 : ∀ {z c : ℂ}, dist z c < r / 3 → z ∈ ball c r := fun h => by rw [mem_ball]; linarith
  obtain ⟨α, a, ha, a1, a2⟩ := straight_start hσ0 (by linarith) zi h (ball3 (u0 σ ⟨hσ0.le, le_rfl⟩)) hm
  -- the second end by reversal
  have hrev : IsPath (ph e y) ∅ (fun τ => α (1 - τ)) (fun τ => a (1 - τ)) 0 1 := flip_path ha
  have w1 : 1 - σ ∈ Icc (1 - σ) 1 := ⟨le_rfl, by linarith⟩
  obtain ⟨β, b, hb, b1, b2⟩ := straight_start hσ0 (by linarith) zj hrev (by rw [(a2 (1 - σ) (by linarith)).1]; exact ball3 (u1 _ w1)) hm
  have hfin : IsPath (ph e y) ∅ (fun τ => β (1 - τ)) (fun τ => b (1 - τ)) 0 1 := flip_path hb
  set δ' : ℝ → ℂ := fun τ => β (1 - τ) with hδ'
  have v0 : ∀ τ ∈ Icc 0 σ, δ' τ = y i + (τ / σ : ℝ) * (δ σ - y i) := fun τ hτ => by
    simp only [hδ']; rw [(b2 (1 - τ) (by linarith [hτ.2])).1, sub_sub_cancel, a1 τ hτ]
  have vm : ∀ τ ∈ Icc σ (1 - σ), δ' τ = δ τ := fun τ hτ => by
    simp only [hδ']; rw [(b2 (1 - τ) (by linarith [hτ.2])).1, sub_sub_cancel, (a2 τ hτ.1).1]
  have v1 : ∀ τ ∈ Icc (1 - σ) 1, δ' τ = y j + ((1 - τ) / σ : ℝ) * (δ (1 - σ) - y j) := fun τ hτ => by
    simp only [hδ']; rw [b1 (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, (a2 (1 - σ) (by linarith)).1]
  have e0 : δ' 0 = y i := by rw [v0 0 ⟨le_rfl, hσ0.le⟩]; simp
  have e1 : δ' 1 = y j := by rw [v1 1 ⟨by linarith, le_rfl⟩]; simp
  have small : ∀ (c d : ℂ) (x : ℝ), 0 ≤ x → x ≤ 1 → dist d c < r / 3 → dist (c + (x : ℂ) * (d - c)) c < r / 3 := fun c d x h1 h2 h3 => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
    rw [dist_eq_norm] at h3
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans_lt h3
  -- the speed
  have speed : ∀ k : ι, (k = i ∨ k = j) → ∃ C > 0, ∀ s ∈ Ioo (0:ℝ) 1, C * (s * (1 - s)) ≤ ‖δ' s - y k‖ := fun k hk => by
    have hfr : ∀ s ∈ Ioo (0:ℝ) 1, δ' s ≠ y k := fun s hs => ph_free he (hfin.free s hs) k
    -- a bound near one end
    have en : ∀ (c d : ℂ), c = y i ∨ c = y j → d ≠ c → ∀ (u : ℝ → ℝ) (I : Set ℝ), IsCompact I → (∀ s ∈ I, δ' s = c + (u s / σ : ℝ) * (d - c)) → (∀ s ∈ I, 0 ≤ u s) →
        ContinuousOn δ' I → (y k = c ∨ ∀ s ∈ I, δ' s ≠ y k) → ∃ C > 0, ∀ s ∈ I, u s ≤ 1 → C * u s ≤ ‖δ' s - y k‖ := by
      intro c d _ hdc u I hI hform hu0 hcont hcase
      rcases hcase with h | h
      · refine ⟨‖d - c‖ / σ, div_pos (norm_pos_iff.2 (sub_ne_zero.2 hdc)) hσ0, fun s hs _ => ?_⟩
        rw [hform s hs, h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hu0 s hs) hσ0.le)]
        exact le_of_eq (by ring)
      · by_cases hne : I.Nonempty
        · obtain ⟨t, ht, hmin⟩ := hI.exists_isMinOn hne ((hcont.sub continuousOn_const).norm (f := fun s => δ' s - y k))
          refine ⟨‖δ' t - y k‖, norm_pos_iff.2 (sub_ne_zero.2 (h t ht)), fun s hs h1 => (mul_le_of_le_one_right (norm_nonneg _) h1).trans (isMinOn_iff.1 hmin s hs)⟩
        · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
    have dn : δ σ ≠ y i := ph_free he (h.free σ ⟨hσ0, by linarith⟩) i
    have dn' : δ (1 - σ) ≠ y j := ph_free he (h.free (1 - σ) ⟨by linarith, by linarith⟩) j
    obtain ⟨C1, hC1, k1⟩ := en (y i) (δ σ) (Or.inl rfl) dn (fun s => s) (Icc 0 σ) isCompact_Icc v0 (fun s hs => hs.1) (hfin.cont.mono (Icc_subset_Icc le_rfl (by linarith))) (by
      by_cases hki : y k = y i
      · exact Or.inl hki
      · refine Or.inr fun s hs => ?_
        rcases hs.1.eq_or_lt with rfl | h2
        · rw [e0]; exact Ne.symm hki
        · exact hfr s ⟨h2, by linarith [hs.2]⟩)
    obtain ⟨C2, hC2, k2⟩ := en (y j) (δ (1 - σ)) (Or.inr rfl) dn' (fun s => 1 - s) (Icc (1 - σ) 1) isCompact_Icc v1 (fun s hs => by linarith [hs.2]) (hfin.cont.mono (Icc_subset_Icc (by linarith) le_rfl)) (by
      by_cases hki : y k = y j
      · exact Or.inl hki
      · refine Or.inr fun s hs => ?_
        rcases hs.2.eq_or_lt with rfl | h2
        · rw [e1]; exact Ne.symm hki
        · exact hfr s ⟨by linarith [hs.1], h2⟩)
    obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := σ) (b := 1 - σ)).exists_isMinOn ⟨σ, le_rfl, by linarith⟩
      (((hfin.cont.mono (Icc_subset_Icc hσ0.le (by linarith))).sub continuousOn_const).norm (f := fun s => δ' s - y k))
    have hC3 : 0 < ‖δ' t - y k‖ := norm_pos_iff.2 (sub_ne_zero.2 (hfr t ⟨hσ0.trans_le ht.1, by linarith [ht.2]⟩))
    refine ⟨min C1 (min C2 ‖δ' t - y k‖), lt_min hC1 (lt_min hC2 hC3), fun s hs => ?_⟩
    have p1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1.le (by linarith [hs.2])
    have p2 : s * (1 - s) ≤ s := by nlinarith [hs.1, hs.2]
    have p3 : s * (1 - s) ≤ 1 - s := by nlinarith [hs.1, hs.2]
    have l1 := min_le_left C1 (min C2 ‖δ' t - y k‖)
    have l2 := (min_le_right C1 (min C2 ‖δ' t - y k‖)).trans (min_le_left _ _)
    have l3 := (min_le_right C1 (min C2 ‖δ' t - y k‖)).trans (min_le_right _ _)
    rcases le_total s σ with h2 | h2
    · exact (mul_le_mul l1 p2 p1 hC1.le).trans (k1 s ⟨hs.1.le, h2⟩ hs.2.le)
    · rcases le_total (1 - σ) s with h3 | h3
      · exact (mul_le_mul l2 p3 p1 hC2.le).trans (k2 s ⟨h3, hs.2.le⟩ (by linarith [hs.1]))
      · exact (mul_le_mul l3 (p2.trans hs.2.le) p1 hC3.le).trans (by rw [mul_one]; exact isMinOn_iff.1 hmin s ⟨h2, h3⟩)
  obtain ⟨C1, hC1, k1⟩ := speed i (Or.inl rfl)
  obtain ⟨C2, hC2, k2⟩ := speed j (Or.inr rfl)
  refine ⟨r, σ, 1 - σ, δ', _, hr, hσ0, by linarith, by linarith, fun ν => ⟨q1' ν, q2' ν⟩, hfin, e0, e1, vm, ?_, fun τ hτ => ⟨u0 τ hτ, ?_⟩, fun τ hτ => ⟨u1 τ hτ, ?_⟩, min C1 C2, lt_min hC1 hC2, fun s hs => ?_⟩
  · rw [(b2 (1 - σ) (by linarith)).2, sub_sub_cancel, (a2 σ le_rfl).2]
  · rw [v0 τ hτ]; exact small _ _ _ (div_nonneg hτ.1 hσ0.le) ((div_le_one hσ0).2 hτ.2) (u0 σ ⟨hσ0.le, le_rfl⟩)
  · rw [v1 τ hτ]; exact small _ _ _ (div_nonneg (by linarith [hτ.2]) hσ0.le) ((div_le_one hσ0).2 (by linarith [hτ.1])) (u1 _ w1)
  · have p1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1.le (by linarith [hs.2])
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) p1).trans (k1 s hs), (mul_le_mul_of_nonneg_right (min_le_right _ _) p1).trans (k2 s hs)⟩
end fam

end MilnorFibres.MovingPaths
end
