/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.AreaSteps

@[expose] public section

/-!
# Section 8.2: the function `u` along paths from a fixed zero, and the graph `{u = 0}`

PRINTED TEXT (Section 8.2): "Fix a zero $z_0$, and for $p\in\C\setminus\mathcal P$ let $F(p)=\int_{z_0}^pg_x\,dp$. Two values of $F(p)$, for two paths or two choices of signs, differ by a sign and a real number. […] So $u(p)=|\Im F(p)|$ is a well-defined continuous function on $\C\setminus\mathcal P$, and $u=0$ at all zeros. Outside the zeros $F$ is a local coordinate. So $\{u=0\}$ is a locally finite graph with analytic edges and with its vertices at the zeros, and $u>0$ on both sides of each edge."

HAND PROOF. A path from `z₀` is cut at the zeros on it. Each piece before the last zero is a path between zeros, so its integral is real, as `x ∈ Π_{n,m}`. So the imaginary part of the value is that of a path from the last zero, and `u(p)` is its absolute value (`Chain.im`, `upot_eq`). Two real numbers with equal absolute values differ by a sign. Paths exist: `φ` has finitely many zeros, so `ℂ \ 𝒫` without the zeros is connected, a path in it from a point near `z₀` to a point near `p` has a branch of `√φ`, and the points near a zero are reached by the next step (`chain_ex`).
Near a zero `z` of the order `d ≥ 1` write `φ = (p - z)^d h`, `h(z) ≠ 0`. On the path `σ ↦ z + σ²(p - z)`, `0 ≤ σ ≤ 1`, with `c² = p - z` and a root `k` of `h`, the integral is `c^(d+2) K(p)` with `K(p) = ∫ 2σ^(d+1) k(z + σ²(p - z)) dσ`, a holomorphic function with `K(z) = 2k(z)/(d + 2) ≠ 0` (`star_path`). Let `κ(p)` be a holomorphic root, `κ^(d+2) = K²` near `z`, and `e(p) = (p - z) κ(p)`. By the inverse function theorem `e` is a coordinate at `z`; we restrict it to the inverse image of a small disc. The value `w = c^(d+2) K(p)` has `w² = e(p)^(d+2)` and `u(p) = |Im w|`. So `u(p) = 0` if and only if `e(p)^(d+2)` is a real number `≥ 0`, that is, `e(p)` is on one of the `d + 2` rays with the directions `e^{2πij/(d+2)}`.
At a point `z` with `u(z) = 0`, `φ(z) ≠ 0`, a local primitive `G` of `√φ` with `Im G(z) = 0` has `u = |Im G|`, and `G' ≠ 0`. So `e = G - G(z)` is a coordinate with `e'² = φ`, the set `{u = 0}` is the inverse image of the real line, and `u > 0` on its two sides.
In both cases the set `{u = 0}` without the zeros is, in the neighbourhood, a union of at most `d + 2` connected arcs, or one arc; each of them is in one component. If `u(z) ≠ 0`, then `u ≠ 0` near `z`. So each point has a neighbourhood that meets finitely many components.

NO CITED THEOREM.

FIDELITY. `phi m x` is `φ_x`, `pole x` is `𝒫`, `PiSet n m` is `Π_{n,m}`; `m ≥ 1`, `x ≠ 0`. The section assumes also `r_1(x) = r_2(x) = 0`; the theorem does not need it. `IsPath φ Pole δ g s t` is a path `δ` on `[s, t]` in `ℂ \ 𝒫` without zeros in its interior, with a continuous branch `g` of `√φ` on it, and `val` is the integral. `Chain φ Pole z₀ p v` says that `v` is a value of `F(p)` along a path from `z₀` to `p`: a finite sequence of such pieces, each next one from a zero, with any choice of the sign on each piece. `upot` is the function `u` of the module AreaSteps, there defined by the paths from any zero without a zero in the interior; the first clause shows that it is `|Im F(p)|` for each fixed `z₀`. Its continuity is in `MilnorFibres.AreaSteps.height`; here it gives that `Gam` is closed in `ℂ \ 𝒫`. `Zer` are the vertices, `Gam` is `{u = 0}`, `Edges` are the components of `Gam` without `Zer`. `height_graph` says: values of `F(p)` exist, `u(p) = |Im v|` for each value, two values differ by `v' = ± v + r` with `r` real; there is a zero, there are finitely many, and `u = 0` there; at a zero of the order `d` there is a holomorphic coordinate `e` onto a disc in which `{u = 0}` is the union of `d + 2` segments from `0`; at each other point of `{u = 0}` there is a holomorphic coordinate `e` onto a disc with `e'² = φ` and `u = |Im e|`, so `{u = 0}` is there an analytic arc and `u > 0` on its two sides; and each point of `ℂ \ 𝒫` has a neighbourhood that meets finitely many edges. This is the meaning of "locally finite graph with analytic edges and with its vertices at the zeros"; an edge can end at a zero, at a point of `𝒫` or at infinity, and the text does not exclude this. The words "Outside the zeros `F` is a local coordinate" at the points with `u ≠ 0` are in `MilnorFibres.AreaSteps.height`.

AI reader verdicts:
- `MilnorFibres.HeightGraph.height_graph`: WEAKER than the text of Section 8.2 on the function u. Missing: that u is continuous on the complement of the pole; that F is a local coordinate at the points with u > 0. The conditions n >= 2, m odd and r_1 = r_2 = 0 of the text are not needed. Both missing parts are in `MilnorFibres.AreaSteps.height`.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.HeightGraph
open DNPOS hiding phi
open PLZ1 Complex Set Filter Topology Metric
open scoped Interval
variable {n : ℕ}

/-- `v` is a value of `F(p) = ∫ √φ` along a path from `z₀` to `p` that can pass through zeros: the path is a finite sequence of pieces without zeros in their interiors, and on each piece a branch is chosen -/
inductive Chain (φ : ℂ → ℂ) (Pole : Set ℂ) (z₀ : ℂ) : ℂ → ℂ → Prop
  | one {δ g : ℝ → ℂ} {s t : ℝ} : IsPath φ Pole δ g s t → δ s = z₀ → Chain φ Pole z₀ (δ t) (val δ g s t)
  | step {z v : ℂ} {δ g : ℝ → ℂ} {s t : ℝ} : Chain φ Pole z₀ z v → φ z = 0 → IsPath φ Pole δ g s t → δ s = z → Chain φ Pole z₀ (δ t) (v + val δ g s t)

section general
variable {φ : ℂ → ℂ} {Pole : Set ℂ} {z₀ : ℂ}

theorem join {δ g δ' g' : ℝ → ℂ} {s t s' t' : ℝ} (P : IsPath φ Pole δ g s t) (P' : IsPath φ Pole δ' g' s' t') (h : δ' s' = δ t) (h0 : φ (δ t) ≠ 0) :
    ∃ δ₁ g₁ s₁ t₁, IsPath φ Pole δ₁ g₁ s₁ t₁ ∧ δ₁ s₁ = δ s ∧ δ₁ t₁ = δ' t' := by
  obtain ⟨g₂, P₂, hg⟩ : ∃ g₂, IsPath φ Pole δ' g₂ s' t' ∧ g₂ s' = g t := by
    have hsq : g' s' ^ 2 = g t ^ 2 := by rw [P'.root s' ⟨le_rfl, P'.le⟩, P.root t ⟨P.le, le_rfl⟩, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
    · exact ⟨g', P', h3⟩
    · exact ⟨_, P'.neg, by simp [h3]⟩
  have S := P₂.shift (s' - t)
  rw [sub_sub_cancel] at S
  obtain ⟨Q, -⟩ := P.concat S (by rw [add_sub_cancel, h]) (by rw [add_sub_cancel, hg]) h0
  refine ⟨_, _, _, _, Q, by simp only [P.le, if_true], ?_⟩
  by_cases h5 : t' - (s' - t) ≤ t
  · have h6 : t' = s' := le_antisymm (by linarith) P'.le
    simp only [h5, if_true]
    rw [h6, sub_sub_cancel, h]
  · simp only [h5, if_false, sub_add_cancel]

theorem Chain.extend {p v : ℂ} (h : Chain φ Pole z₀ p v) {δ' g' : ℝ → ℂ} {s' t' : ℝ} (P' : IsPath φ Pole δ' g' s' t') (e : δ' s' = p) : ∃ v', Chain φ Pole z₀ (δ' t') v' := by
  by_cases h0 : φ p = 0
  · exact ⟨_, Chain.step h h0 P' e⟩
  · cases h with
    | one P e1 =>
      obtain ⟨δ₁, g₁, s₁, t₁, Q, a, b⟩ := join P P' e h0
      rw [← b]; exact ⟨_, Chain.one Q (a.trans e1)⟩
    | step h hz P e1 =>
      obtain ⟨δ₁, g₁, s₁, t₁, Q, a, b⟩ := join P P' e h0
      rw [← b]; exact ⟨_, Chain.step h hz Q (a.trans e1)⟩

theorem Chain.im (hR : ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath φ Pole δ g s t → φ (δ s) = 0 → φ (δ t) = 0 → (val δ g s t).im = 0) (hz : φ z₀ = 0) {p v : ℂ} (h : Chain φ Pole z₀ p v) :
    (φ p = 0 → v.im = 0) ∧ (φ p ≠ 0 → ∃ v', FromZero φ Pole p v' ∧ v.im = v'.im) := by
  induction h with
  | @one δ g s t P e => exact ⟨fun h => hR _ _ _ _ P (by rw [e, hz]) h, fun h => ⟨_, ⟨δ, g, s, t, P, by rw [e, hz], rfl, rfl⟩, rfl⟩⟩
  | @step z v δ g s t h h0 P e ih =>
    have h1 := ih.1 h0
    exact ⟨fun h => by rw [add_im, h1, zero_add]; exact hR _ _ _ _ P (by rw [e, h0]) h, fun h => ⟨_, ⟨δ, g, s, t, P, by rw [e, h0], rfl, rfl⟩, by rw [add_im, h1, zero_add]⟩⟩

/-- the integral `K(p) = ∫₀¹ 2σ^(d+1) k(z + σ²(p - z)) dσ` is holomorphic -/
theorem K_diff {k : ℂ → ℂ} {z : ℂ} {r : ℝ} (hk : ∀ p ∈ ball z r, DifferentiableAt ℂ k p) (d : ℕ) {p₀ : ℂ} (hp : p₀ ∈ ball z r) :
    DifferentiableAt ℂ (fun p => ∫ σ in (0:ℝ)..1, 2 * (σ : ℂ) ^ (d + 1) * k (z + (σ : ℂ) ^ 2 * (p - z))) p₀ := by
  have hk' : DifferentiableOn ℂ k (ball z r) := fun p hp => (hk p hp).differentiableWithinAt
  obtain ⟨ρ, h1, h2⟩ := exists_between (mem_ball.1 hp)
  have hr0 : (0:ℝ) ≤ ρ := dist_nonneg.trans h1.le
  have hsub : closedBall z ρ ⊆ ball z r := closedBall_subset_ball h2
  obtain ⟨C, hC⟩ := (isCompact_closedBall z ρ).exists_bound_of_continuousOn (((hk'.deriv isOpen_ball).continuousOn).mono hsub)
  have hin : ∀ p ∈ ball z ρ, ∀ σ ∈ Icc (0:ℝ) 1, z + (σ : ℂ) ^ 2 * (p - z) ∈ closedBall z ρ := fun p hp σ hσ => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    rw [mem_ball, dist_eq_norm] at hp
    have : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.1 hσ.2
    nlinarith [norm_nonneg (p - z), sq_nonneg σ]
  have hc : ∀ (f : ℂ → ℂ), ContinuousOn f (ball z r) → ∀ p ∈ ball z ρ, ContinuousOn (fun σ : ℝ => f (z + (σ : ℂ) ^ 2 * (p - z))) (Icc 0 1) := fun f hf p hp =>
    hf.comp (by fun_prop) fun σ hσ => hsub (hin p hp σ hσ)
  have h01 : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hF : ∀ p ∈ ball z ρ, ContinuousOn (fun σ : ℝ => 2 * (σ : ℂ) ^ (d + 1) * k (z + (σ : ℂ) ^ 2 * (p - z))) (Icc 0 1) := fun p hp =>
    ContinuousOn.mul (by fun_prop) (hc k hk'.continuousOn p hp)
  have hF' : ∀ p ∈ ball z ρ, ContinuousOn (fun σ : ℝ => 2 * (σ : ℂ) ^ (d + 1) * (deriv k (z + (σ : ℂ) ^ 2 * (p - z)) * (σ : ℂ) ^ 2)) (Icc 0 1) := fun p hp =>
    ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (hc _ (hk'.deriv isOpen_ball).continuousOn p hp) (by fun_prop))
  have hnb : ball z ρ ∈ 𝓝 p₀ := isOpen_ball.mem_nhds h1
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun p (σ : ℝ) => 2 * (σ : ℂ) ^ (d + 1) * k (z + (σ : ℂ) ^ 2 * (p - z)))
    (F' := fun p (σ : ℝ) => 2 * (σ : ℂ) ^ (d + 1) * (deriv k (z + (σ : ℂ) ^ 2 * (p - z)) * (σ : ℂ) ^ 2)) (bound := fun _ => 2 * C) hnb ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · filter_upwards [hnb] with p hp
    exact ((hF p hp).mono h01).aestronglyMeasurable measurableSet_uIoc
  · exact (by rw [← uIcc_of_le (zero_le_one' ℝ)] at hF; exact (hF p₀ h1).intervalIntegrable)
  · exact ((hF' p₀ h1).mono h01).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun σ hσ p hp => ?_
    have h3 := h01 hσ
    have h4 := hC _ (hin p hp σ h3)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h4
    have h5 : ‖(σ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h3.1]; exact h3.2
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h6 : ‖(σ : ℂ)‖ ^ (d + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) h5
    have h7 : ‖(σ : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h5
    calc ‖(2 : ℂ)‖ * ‖(σ : ℂ)‖ ^ (d + 1) * (‖deriv k (z + (σ : ℂ) ^ 2 * (p - z))‖ * ‖(σ : ℂ)‖ ^ 2) ≤ 2 * 1 * (C * 1) := by
          rw [Complex.norm_ofNat]; gcongr
      _ = 2 * C := by ring
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun σ hσ p hp => ?_
    have h3 := hk _ (hsub (hin p hp σ (h01 hσ)))
    have h4 : HasDerivAt (fun p : ℂ => z + (σ : ℂ) ^ 2 * (p - z)) ((σ : ℂ) ^ 2) p := by
      simpa using (((hasDerivAt_id p).sub_const z).const_mul ((σ : ℂ) ^ 2)).const_add z
    exact (h3.hasDerivAt.comp p h4).const_mul _

theorem K_mid (k : ℂ → ℂ) (z : ℂ) (d : ℕ) : (∫ σ in (0:ℝ)..1, 2 * (σ : ℂ) ^ (d + 1) * k (z + (σ : ℂ) ^ 2 * (z - z))) = 2 / (d + 2) * k z := by
  simp only [sub_self, mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have : (∫ σ in (0:ℝ)..1, (σ : ℂ) ^ (d + 1)) = 1 / (d + 2) := by
    have h := integral_pow (a := 0) (b := 1) (d + 1)
    have h2 : (∫ σ in (0:ℝ)..1, (σ : ℂ) ^ (d + 1)) = ((∫ σ in (0:ℝ)..1, σ ^ (d + 1) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; simp
    rw [h2, h]; push_cast; simp; ring
  rw [this]; ring

/-- **the form of `F` near a point**: `φ = (p - z)^d h` near `z`, `h(z) ≠ 0`; the path `z + τ²(p - z)` has the integral `c^(d+2) K(p)`, `c² = p - z`, with a holomorphic `K`, `K(z) ≠ 0` -/
theorem star_path (hP : IsClosed Pole) (hd : ∀ p, p ∉ Pole → DifferentiableAt ℂ φ p) (hf : {p | p ∉ Pole ∧ φ p = 0}.Finite) {z : ℂ} (hz : z ∉ Pole) :
    ∃ (d : ℕ) (r : ℝ) (K : ℂ → ℂ), analyticOrderAt φ z = d ∧ 0 < r ∧ K z ≠ 0 ∧ ∀ p ∈ ball z r, p ∉ Pole ∧ (p ≠ z → φ p ≠ 0) ∧ DifferentiableAt ℂ K p ∧
      ∀ c : ℂ, c ^ 2 = p - z → p ≠ z → ∃ δ g : ℝ → ℂ, IsPath φ Pole δ g 0 1 ∧ δ 0 = z ∧ δ 1 = p ∧ val δ g 0 1 = c ^ (d + 2) * K p := by
  have hUo : Poleᶜ ∈ 𝓝 z := hP.isOpen_compl.mem_nhds hz
  have ha : AnalyticAt ℂ φ z := DifferentiableOn.analyticAt (s := Poleᶜ) (fun p hp => (hd p hp).differentiableWithinAt) hUo
  have hiso : ∀ᶠ w in 𝓝 z, w ≠ z → w ∉ Pole ∧ φ w ≠ 0 := by
    have h1 : ({p | p ∉ Pole ∧ φ p = 0} \ {z})ᶜ ∈ 𝓝 z := (hf.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h1, hUo] with w h2 h3 h4
    exact ⟨h3, fun h5 => h2 ⟨⟨h3, h5⟩, h4⟩⟩
  have hnz : ¬ ∀ᶠ w in 𝓝 z, φ w = 0 := fun h => by
    have h1 : ∀ᶠ w in 𝓝 z, w = z := by
      filter_upwards [h, hiso] with w h2 h3
      by_contra h4; exact (h3 h4).2 h2
    have h2 : ∀ᶠ w in 𝓝[≠] z, False := by
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w a b using b a
    exact (h2.exists).elim fun _ h => h
  obtain ⟨d, h, ah, h0, hh⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hord : analyticOrderAt φ z = d := (ha.analyticOrderAt_eq_natCast).2 ⟨h, ah, h0, hh⟩
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℂ, k0 ^ 2 = h z := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have k00 : k0 ≠ 0 := by rintro rfl; exact h0 (by rw [← hk0]; norm_num)
  let k : ℂ → ℂ := fun w => k0 * (h w / h z) ^ (1 / 2 : ℂ)
  have ev : ∀ᶠ w in 𝓝 z, w ∉ Pole ∧ (w ≠ z → φ w ≠ 0) ∧ φ w = (w - z) ^ d * h w ∧ DifferentiableAt ℂ h w ∧ h w / h z ∈ slitPlane := by
    have e1 : ∀ᶠ w in 𝓝 z, w ∈ Poleᶜ := hUo
    have e2 := ah.eventually_analyticAt
    have e3 : ∀ᶠ w in 𝓝 z, h w / h z ∈ slitPlane := (ah.continuousAt.div_const _).eventually (isOpen_slitPlane.mem_nhds (by simp [div_self h0]))
    filter_upwards [e1, hiso, hh, e2, e3] with w a1 a2 a3 a4 a5 using ⟨a1, fun h => (a2 h).2, by rw [a3, smul_eq_mul], a4.differentiableAt, a5⟩
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have hkd : ∀ w ∈ ball z r, DifferentiableAt ℂ k w := fun w hw => (((hb w hw).2.2.2.1.div_const _).cpow_const (hb w hw).2.2.2.2).const_mul _
  have hk2 : ∀ w ∈ ball z r, k w ^ 2 = h w := fun w hw => by
    have h3 := slitPlane_ne_zero (hb w hw).2.2.2.2
    show (k0 * (h w / h z) ^ (1 / 2 : ℂ)) ^ 2 = h w
    rw [mul_pow, hk0, ← Complex.cpow_nat_mul]; norm_num; field_simp
  refine ⟨d, r, fun p => ∫ σ in (0:ℝ)..1, 2 * (σ : ℂ) ^ (d + 1) * k (z + (σ : ℂ) ^ 2 * (p - z)), hord, hr, ?_, fun p hp => ⟨(hb p hp).1, (hb p hp).2.1, K_diff hkd d hp, fun c hc hpz => ?_⟩⟩
  · show (∫ σ in (0:ℝ)..1, 2 * (σ : ℂ) ^ (d + 1) * k (z + (σ : ℂ) ^ 2 * (z - z))) ≠ 0
    rw [K_mid]
    have : k z ≠ 0 := fun h1 => h0 (by rw [← hk2 z (mem_ball_self hr), h1]; norm_num)
    have h2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
    exact mul_ne_zero (div_ne_zero two_ne_zero h2) this
  · have hin : ∀ σ ∈ Icc (0:ℝ) 1, z + (σ : ℂ) ^ 2 * (p - z) ∈ ball z r := fun σ hσ => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.1]
      rw [mem_ball, dist_eq_norm] at hp
      have : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.1 hσ.2
      nlinarith [norm_nonneg (p - z), sq_nonneg σ]
    have hD : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => z + (σ : ℂ) ^ 2 * (p - z)) (2 * σ * (p - z)) σ := fun σ => by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := σ)).pow 2).mul_const (p - z) |>.const_add z
      refine h1.congr_deriv ?_
      simp
    refine ⟨fun σ => z + (σ : ℂ) ^ 2 * (p - z), fun σ => (σ : ℂ) ^ d * c ^ d * k (z + (σ : ℂ) ^ 2 * (p - z)), ⟨zero_le_one, by fun_prop, ⟨∅, 2 * ‖p - z‖, fun σ hσ _ => ⟨?_, ?_⟩⟩, ?_, fun σ hσ => ?_, fun σ hσ => (hb _ (hin σ hσ)).1, fun σ hσ => (hb _ (hin σ (Ioo_subset_Icc_self hσ))).2.1 fun h1 => ?_⟩, by simp, by simp, ?_⟩
    · exact contDiffAt_const.add (((Complex.ofRealCLM.contDiff.contDiffAt).pow 2).mul contDiffAt_const)
    · rw [(hD σ).deriv, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1.le, Complex.norm_ofNat]
      nlinarith [norm_nonneg (p - z), hσ.2]
    · refine ContinuousOn.mul (by fun_prop) fun σ hσ => ?_
      exact ((hkd _ (hin σ hσ)).continuousAt.comp (f := fun σ : ℝ => z + (σ : ℂ) ^ 2 * (p - z)) (hD σ).continuousAt).continuousWithinAt
    · rw [mul_pow, hk2 _ (hin σ hσ), (hb _ (hin σ hσ)).2.2.1, add_sub_cancel_left, ← hc]; ring
    · rcases mul_eq_zero.1 (add_eq_left.1 h1) with h2 | h2
      · exact hσ.1.ne' (by simpa using h2)
      · exact hpz (sub_eq_zero.1 h2)
    · unfold val
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ => ?_
      show _ * deriv (fun σ : ℝ => z + (σ : ℂ) ^ 2 * (p - z)) σ = _
      rw [(hD σ).deriv, ← hc]; ring
end general

theorem zeros_finite {m : ℕ} (hm : m ≠ 0) (x : Fin n → ℂ) : {p | p ∉ pole x ∧ phi m x p = 0}.Finite := by
  refine ((Set.finite_singleton (0 : ℂ)).union ((Set.finite_range x).union (Set.finite_range fun k => - x k))).subset ?_
  rintro p ⟨-, hp⟩
  by_cases h : p = 0
  · exact Or.inl h
  · obtain ⟨k, hk⟩ := (phi_eq_zero_iff hm x h).1 hp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with hk | hk
    · exact Or.inr (Or.inl ⟨k, hk.symm⟩)
    · exact Or.inr (Or.inr ⟨k, hk.symm⟩)

theorem compl_pole_conn (x : Fin n → ℂ) : IsPreconnected (pole x)ᶜ := by
  by_cases h : zc x = 0
  · have : pole x = {0} := by ext; simp [pole, h]
    rw [this]
    exact (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected
  · have : pole x = ∅ := by ext; simp [pole, h]
    rw [this, compl_empty]; exact isPreconnected_univ

/-- **each point can be reached from a fixed zero** -/
theorem chain_ex {m : ℕ} (hm : m ≠ 0) (x : Fin n → ℂ) {z₀ : ℂ} (h0 : z₀ ∉ pole x) {p : ℂ} (hp : p ∉ pole x) : ∃ v, Chain (phi m x) (pole x) z₀ p v := by
  have hP := pole_isClosed x
  have hd : ∀ p, p ∉ pole x → DifferentiableAt ℂ (phi m x) p := fun p hp => phi_differentiableAt m x hp
  have triv : ∀ q ∉ pole x, ∃ g : ℝ → ℂ, IsPath (phi m x) (pole x) (fun _ => q) g 0 0 := fun q hq => by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = phi m x q := IsAlgClosed.exists_pow_nat_eq _ two_pos
    exact ⟨fun _ => c, le_rfl, continuousOn_const, ⟨∅, 0, fun τ hτ => by simp at hτ⟩, continuousOn_const, fun _ _ => hc, fun _ _ => hq, fun τ hτ => by simp at hτ⟩
  refine (compl_pole_conn x).induction₂' (fun a b => (∃ v, Chain (phi m x) (pole x) z₀ a v) → ∃ v, Chain (phi m x) (pole x) z₀ b v) ?_ (fun a b c _ _ _ h h' g => h' (h g)) h0 hp ?_
  · intro a ha
    obtain ⟨d, r, K, -, hr, -, hK⟩ := star_path hP hd (zeros_finite hm x) ha
    refine nhdsWithin_le_nhds ?_
    filter_upwards [ball_mem_nhds a hr] with b hb
    by_cases hab : b = a
    · subst hab; exact ⟨id, id⟩
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = b - a := IsAlgClosed.exists_pow_nat_eq _ two_pos
    obtain ⟨δ, g, P, e0, e1, -⟩ := (hK b hb).2.2.2 c hc hab
    refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩
    · obtain ⟨v', h⟩ := hv.extend P e0
      exact ⟨v', e1 ▸ h⟩
    · obtain ⟨v', h⟩ := hv.extend P.rev (by rw [neg_neg]; exact e1)
      rw [neg_zero, neg_zero] at h
      exact ⟨v', e0 ▸ h⟩
  · obtain ⟨g, P⟩ := triv z₀ h0
    exact ⟨_, Chain.one P rfl⟩

theorem N_real {N : ℕ} (hN : N ≠ 0) {ζ w : ℂ} (h : w ^ 2 = ζ ^ N) : w.im = 0 ↔ ∃ j : Fin N, ζ = (‖ζ‖ : ℂ) * exp (2 * Real.pi * I * ((j : ℕ) / N)) := by
  constructor
  · intro h1
    by_cases h0 : ζ = 0
    · exact ⟨⟨0, Nat.pos_of_ne_zero hN⟩, by simp [h0]⟩
    have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h1)
    have n0 : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    have h2 : ζ ^ N = (‖ζ‖ : ℂ) ^ N := by
      have h3 : ‖ζ‖ ^ N = w.re ^ 2 := by rw [← norm_pow, ← h, hw, norm_pow, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, sq_abs]
      rw [← h, hw]; exact_mod_cast h3.symm
    haveI : NeZero N := ⟨hN⟩
    obtain ⟨j, hj, h4⟩ := (Complex.isPrimitiveRoot_exp N hN).eq_pow_of_pow_eq_one (ξ := ζ / ‖ζ‖) (by rw [div_pow, h2, div_self (pow_ne_zero _ n0)])
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [← Complex.exp_nat_mul] at h4
    rw [show 2 * (Real.pi : ℂ) * I * ((j : ℕ) / N) = j * (2 * Real.pi * I / N) by ring, h4, mul_div_cancel₀ _ n0]
  · rintro ⟨j, hj⟩
    have h2 : w ^ 2 = ((‖ζ‖ ^ N : ℝ) : ℂ) := by
      rw [h, hj, mul_pow, ← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * I * ((j : ℕ) / N)) = (j : ℕ) * (2 * Real.pi * I) by
        have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
        field_simp, Complex.exp_nat_mul_two_pi_mul_I, mul_one, ← hj]; push_cast; rfl
    have h3 := congrArg Complex.im h2
    have h4 := congrArg Complex.re h2
    rw [sq, mul_im, Complex.ofReal_im] at h3
    rw [sq, mul_re, Complex.ofReal_re] at h4
    have h5 : 0 ≤ ‖ζ‖ ^ N := by positivity
    by_contra h6
    have h7 : w.re = 0 := by
      have : w.re * w.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right h6
    rw [h7] at h4
    nlinarith [mul_self_pos.2 h6]

/-- a holomorphic function with a nonzero derivative at `z` is a coordinate onto a disc around its value `0` -/
theorem disc_chart {f f' : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 z) (hf : ∀ p ∈ S, HasDerivAt f (f' p) p) (hc : ContinuousAt f' z) (h0 : f z = 0) (h1 : f' z ≠ 0) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ), 0 < ρ ∧ z ∈ e.source ∧ e.source ⊆ S ∧ e.target = ball 0 ρ ∧ ∀ p, e p = f p := by
  have hs : HasStrictDerivAt f (f' z) z := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Filter.eventually_of_mem hS hf) hc
  have hs' := hs.hasStrictFDerivAt_equiv h1
  obtain ⟨T, hTS, hT, hzT⟩ := _root_.mem_nhds_iff.1 hS
  let e1 := (hs'.toOpenPartialHomeomorph f).restrOpen T hT
  have z1 : z ∈ e1.source := ⟨hs'.mem_toOpenPartialHomeomorph_source, hzT⟩
  have e1f : ∀ p, e1 p = f p := fun p => rfl
  have h2 : (0 : ℂ) ∈ e1.target := by rw [← h0, ← e1f]; exact e1.map_source z1
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 e1.open_target 0 h2
  have hO : IsOpen (e1.source ∩ e1 ⁻¹' ball 0 ρ) := e1.isOpen_inter_preimage isOpen_ball
  refine ⟨e1.restrOpen _ hO, ρ, hρ, ⟨z1, z1, ?_⟩, fun p hp => hTS hp.1.2, ?_, fun p => rfl⟩
  · show e1 z ∈ ball 0 ρ
    rw [e1f, h0]; exact mem_ball_self hρ
  · show e1.target ∩ e1.symm ⁻¹' (e1.source ∩ e1 ⁻¹' ball 0 ρ) = ball 0 ρ
    ext v
    constructor
    · rintro ⟨h3, h4, h5⟩
      have : e1 (e1.symm v) ∈ ball 0 ρ := h5
      rwa [e1.right_inv h3] at this
    · intro hv
      have h3 := hb hv
      exact ⟨h3, e1.map_target h3, by show e1 (e1.symm v) ∈ ball 0 ρ; rw [e1.right_inv h3]; exact hv⟩

/-- the direction `exp(2πij/N)` -/
def dir (N : ℕ) (j : Fin N) : ℂ := exp (2 * Real.pi * I * ((j : ℕ) / N))

theorem dir_norm {N : ℕ} (j : Fin N) : ‖dir N j‖ = 1 := by
  rw [dir, show 2 * (Real.pi : ℂ) * I * ((j : ℕ) / N) = ((2 * Real.pi * ((j : ℕ) / N) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **near a zero of order `d` the set `{u = 0}` is a star of `d + 2` rays** -/
theorem star_zero {m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) {z : ℂ} (hz : z ∉ pole x) (h0 : phi m x z = 0) :
    ∃ (d : ℕ) (e : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ), analyticOrderAt (phi m x) z = d ∧ 1 ≤ d ∧ 0 < ρ ∧ z ∈ e.source ∧ e z = 0 ∧ e.target = ball 0 ρ ∧
      (∀ p ∈ e.source, p ∉ pole x ∧ (p ≠ z → phi m x p ≠ 0) ∧ DifferentiableAt ℂ e p ∧ ∃ w : ℂ, w ^ 2 = e p ^ (d + 2) ∧ upot (phi m x) (pole x) p = |w.im|) ∧
      ∀ p ∈ e.source, upot (phi m x) (pole x) p = 0 ↔ ∃ (j : Fin (d + 2)) (t : ℝ), t ∈ Ico 0 ρ ∧ e p = t * dir (d + 2) j := by
  obtain ⟨d, r, K, hord, hr, hKz, hK⟩ := star_path (pole_isClosed x) (fun p hp => phi_differentiableAt m x hp) (zeros_finite hm x) hz
  have hd1 : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    rw [this, Nat.cast_zero, analyticOrderAt_eq_zero] at hord
    rcases hord with h | h
    · refine h (DifferentiableOn.analyticAt (s := (pole x)ᶜ) (fun p hp => (phi_differentiableAt m x hp).differentiableWithinAt) ((pole_isClosed x).isOpen_compl.mem_nhds hz))
    · exact h h0
  have hN : d + 2 ≠ 0 := by omega
  have hN' : ((d + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : ℂ, κ0 ^ (d + 2) = K z ^ 2 := IsAlgClosed.exists_pow_nat_eq _ (by omega)
  have κ00 : κ0 ≠ 0 := by rintro rfl; rw [zero_pow hN] at hκ0; exact hKz (pow_eq_zero_iff two_ne_zero |>.1 hκ0.symm)
  let κ : ℂ → ℂ := fun p => κ0 * (K p ^ 2 / K z ^ 2) ^ (1 / ((d + 2 : ℕ) : ℂ))
  have hcont : ContinuousAt (fun p => K p ^ 2 / K z ^ 2) z := (((hK z (mem_ball_self hr)).2.2.1.continuousAt).pow 2).div_const _
  have ev : ∀ᶠ p in 𝓝 z, K p ^ 2 / K z ^ 2 ∈ slitPlane := hcont.eventually (isOpen_slitPlane.mem_nhds (by simp [div_self (pow_ne_zero 2 hKz)]))
  obtain ⟨S, hSsub, hSo, hzS⟩ := _root_.mem_nhds_iff.1 (inter_mem (ball_mem_nhds z hr) ev)
  have hκd : ∀ p ∈ S, DifferentiableAt ℂ κ p := fun p hp => ((((hK p (hSsub hp).1).2.2.1.pow 2).div_const _).cpow_const (hSsub hp).2).const_mul _
  have hκN : ∀ p ∈ S, κ p ^ (d + 2) = K p ^ 2 := fun p hp => by
    show (κ0 * (K p ^ 2 / K z ^ 2) ^ (1 / ((d + 2 : ℕ) : ℂ))) ^ (d + 2) = _
    rw [mul_pow, hκ0, ← Complex.cpow_nat_mul, mul_one_div_cancel hN', Complex.cpow_one, mul_div_cancel₀ _ (pow_ne_zero 2 hKz)]
  have hκz : κ z ≠ 0 := fun h => by
    have h2 := hκN z hzS
    rw [h, zero_pow hN] at h2
    exact hKz (pow_eq_zero_iff two_ne_zero |>.1 h2.symm)
  have hκon : DifferentiableOn ℂ κ S := fun p hp => (hκd p hp).differentiableWithinAt
  have hder : ∀ p ∈ S, HasDerivAt (fun p => (p - z) * κ p) (1 * κ p + (p - z) * deriv κ p) p := fun p hp => ((hasDerivAt_id p).sub_const z).mul (hκd p hp).hasDerivAt
  obtain ⟨e, ρ, hρ, ze, eS, eT, ef⟩ := disc_chart (f := fun p => (p - z) * κ p) (f' := fun p => 1 * κ p + (p - z) * deriv κ p) (hSo.mem_nhds hzS) hder
    ((continuousAt_const.mul (hκd z hzS).continuousAt).add ((by fun_prop : ContinuousAt (fun p => p - z) z).mul ((hκon.deriv hSo).continuousOn.continuousAt (hSo.mem_nhds hzS)))) (by simp) (by simpa using hκz)
  have key : ∀ p ∈ e.source, ∃ w : ℂ, w ^ 2 = e p ^ (d + 2) ∧ upot (phi m x) (pole x) p = |w.im| := fun p hp => by
    by_cases hpz : p = z
    · refine ⟨0, by rw [ef, hpz]; simp, ?_⟩
      rw [hpz, upot, dif_neg fun h => h.1 h0]; simp
    · obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = p - z := IsAlgClosed.exists_pow_nat_eq _ two_pos
      have hb := (hSsub (eS hp)).1
      obtain ⟨δ, g, P, e0, e1, hv⟩ := (hK p hb).2.2.2 c hc hpz
      refine ⟨c ^ (d + 2) * K p, ?_, ?_⟩
      · rw [ef, mul_pow, mul_pow, hκN p (eS hp), ← hc]; ring
      · exact upot_eq hx ((hK p hb).2.1 hpz) ⟨δ, g, 0, 1, P, by rw [e0, h0], e1, hv.symm⟩
  have hed : ∀ p ∈ e.source, DifferentiableAt ℂ e p := fun p hp => by
    have := (hder p (eS hp)).differentiableAt
    exact this.congr_of_eventuallyEq (Eventually.of_forall ef)
  refine ⟨d, e, ρ, hord, hd1, hρ, ze, by rw [ef]; simp, eT, fun p hp => ⟨(hK p (hSsub (eS hp)).1).1, (hK p (hSsub (eS hp)).1).2.1, hed p hp, key p hp⟩, fun p hp => ?_⟩
  obtain ⟨w, hw, hu⟩ := key p hp
  rw [hu, abs_eq_zero, N_real hN hw]
  have hb : ‖e p‖ < ρ := by
    have := e.map_source hp
    rwa [eT, mem_ball_zero_iff] at this
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, ‖e p‖, ⟨norm_nonneg _, hb⟩, hj⟩
  · rintro ⟨j, t, ht, hj⟩
    refine ⟨j, ?_⟩
    have : ‖e p‖ = t := by rw [hj, norm_mul, dir_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [this]; exact hj

/-- **near a point of `{u = 0}` that is not a zero of `φ`, the set `{u = 0}` is an analytic arc, and `u > 0` on its two sides** -/
theorem arc_regular {m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) {z : ℂ} (hz : z ∉ pole x) (h0 : phi m x z ≠ 0) (hu : upot (phi m x) (pole x) z = 0) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ), 0 < ρ ∧ z ∈ e.source ∧ e z = 0 ∧ e.target = ball 0 ρ ∧
      ∀ p ∈ e.source, p ∉ pole x ∧ phi m x p ≠ 0 ∧ DifferentiableAt ℂ e p ∧ deriv e p ^ 2 = phi m x p ∧ upot (phi m x) (pole x) p = |(e p).im| := by
  obtain ⟨r, hr, G, g, hG⟩ := (pot_phi hm hx hx0).loc z hz h0
  have hzr := mem_ball_self (x := z) hr
  have hGz : (G z).im = 0 := by have := (hG z hzr).2.2.2.2.2; rw [hu] at this; exact abs_eq_zero.1 this.symm
  obtain ⟨e, ρ, hρ, ze, eS, eT, ef⟩ := disc_chart (f := fun p => G p - G z) (f' := g) (ball_mem_nhds z hr) (fun p hp => (hG p hp).2.2.1.sub_const _) (hG z hzr).2.2.2.2.1.continuousAt (sub_self _)
    fun h => h0 (by rw [← (hG z hzr).2.2.2.1, h]; norm_num)
  refine ⟨e, ρ, hρ, ze, by rw [ef, sub_self], eT, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hG p (eS hp)
  have hD : HasDerivAt e (g p) p := (a3.sub_const (G z)).congr_of_eventuallyEq (Eventually.of_forall ef)
  exact ⟨a1, a2, hD.differentiableAt, by rw [hD.deriv, a4], by rw [a6, ef, sub_im, hGz, sub_zero]⟩

/-- the set `{u = 0}` in `ℂ \ 𝒫` -/
def Gam (m : ℕ) (x : Fin n → ℂ) : Set ℂ := {p | p ∉ pole x ∧ upot (phi m x) (pole x) p = 0}
/-- the zeros of `φ`, the vertices -/
def Zer (m : ℕ) (x : Fin n → ℂ) : Set ℂ := {p | p ∉ pole x ∧ phi m x p = 0}
/-- the edges: the components of `{u = 0}` without the zeros -/
def Edges (m : ℕ) (x : Fin n → ℂ) : Set (Set ℂ) := {C | ∃ p ∈ Gam m x \ Zer m x, C = connectedComponentIn (Gam m x \ Zer m x) p}

/-- **each point of `ℂ \ 𝒫` has a neighbourhood that meets finitely many edges** -/
theorem edges_finite {m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) {z : ℂ} (hz : z ∉ pole x) : ∃ U ∈ 𝓝 z, {C ∈ Edges m x | (C ∩ U).Nonempty}.Finite := by
  -- if the edges meet `U` in finitely many connected sets, there are finitely many of them
  have fin : ∀ (N : ℕ) (U : Set ℂ) (R : Fin N → Set ℂ), (∀ j, IsPreconnected (R j)) → (∀ j, R j ⊆ Gam m x \ Zer m x) → (∀ p ∈ U, p ∈ Gam m x \ Zer m x → ∃ j, p ∈ R j) → {C ∈ Edges m x | (C ∩ U).Nonempty}.Finite := by
    intro N U R h1 h2 h3
    have hch : ∀ j, ∃ C : Set ℂ, ∀ p ∈ R j, connectedComponentIn (Gam m x \ Zer m x) p = C := fun j => by
      by_cases h : (R j).Nonempty
      · obtain ⟨q, hq⟩ := h
        exact ⟨_, fun p hp => (connectedComponentIn_eq ((h1 j).subset_connectedComponentIn hq (h2 j) hp)).symm⟩
      · exact ⟨∅, fun p hp => absurd ⟨p, hp⟩ h⟩
    choose C hC using hch
    refine (finite_range C).subset ?_
    rintro _ ⟨⟨q, hq, rfl⟩, p, hp, hpU⟩
    have hp' := connectedComponentIn_subset _ _ hp
    obtain ⟨j, hj⟩ := h3 p hpU hp'
    exact ⟨j, by rw [← hC j p hj, connectedComponentIn_eq hp]⟩
  have hP := pot_phi hm hx hx0
  by_cases h0 : phi m x z = 0
  · obtain ⟨d, e, ρ, -, -, hρ, ze, e0, eT, h1, h2⟩ := star_zero hm hx hz h0
    have hball : ∀ (j : Fin (d + 2)), ∀ t ∈ Ioo 0 ρ, (t : ℂ) * dir (d + 2) j ∈ e.target := fun j t ht => by
      rw [eT, mem_ball_zero_iff, norm_mul, dir_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    refine ⟨e.source, e.open_source.mem_nhds ze, fin (d + 2) _ (fun j => (fun t : ℝ => e.symm (t * dir (d + 2) j)) '' Ioo 0 ρ) (fun j => ?_) (fun j => ?_) fun p hp hpG => ?_⟩
    · exact isPreconnected_Ioo.image _ (e.continuousOn_symm.comp (by fun_prop) (hball j))
    · rintro _ ⟨t, ht, rfl⟩
      have h3 := e.map_target (hball j t ht)
      have h4 := e.right_inv (hball j t ht)
      refine ⟨⟨(h1 _ h3).1, (h2 _ h3).2 ⟨j, t, ⟨ht.1.le, ht.2⟩, h4⟩⟩, fun h5 => (h1 _ h3).2.1 (fun h6 => ?_) h5.2⟩
      rw [h6, e0] at h4
      have := congrArg norm h4
      rw [norm_mul, dir_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_zero] at this
      exact ht.1.ne this
    · obtain ⟨j, t, ht, h3⟩ := (h2 p hp).1 hpG.1.2
      have ht0 : t ≠ 0 := fun h => hpG.2 ⟨hpG.1.1, by
        have : p = z := e.injOn hp ze (by rw [h3, e0, h]; simp)
        rw [this]; exact h0⟩
      exact ⟨j, t, ⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩, by simp only []; rw [← h3, e.left_inv hp]⟩
  · by_cases hu : upot (phi m x) (pole x) z = 0
    · obtain ⟨e, ρ, hρ, ze, e0, eT, h1⟩ := arc_regular hm hx hx0 hz h0 hu
      have hball : ∀ t ∈ Ioo (-ρ) ρ, (t : ℂ) ∈ e.target := fun t ht => by
        rw [eT, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
      refine ⟨e.source, e.open_source.mem_nhds ze, fin 1 _ (fun _ => (fun t : ℝ => e.symm t) '' Ioo (-ρ) ρ) (fun _ => ?_) (fun _ => ?_) fun p hp hpG => ⟨0, (e p).re, ?_, ?_⟩⟩
      · exact isPreconnected_Ioo.image _ (e.continuousOn_symm.comp (by fun_prop) hball)
      · rintro _ ⟨t, ht, rfl⟩
        have h3 := e.map_target (hball t ht)
        have h4 := e.right_inv (hball t ht)
        obtain ⟨a1, a2, -, -, a5⟩ := h1 _ h3
        exact ⟨⟨a1, by rw [a5, h4, Complex.ofReal_im, abs_zero]⟩, fun h => a2 h.2⟩
      · have := e.map_source hp
        rw [eT, mem_ball_zero_iff] at this
        exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt this)
      · have h3 : (e p).im = 0 := by have := (h1 p hp).2.2.2.2; rw [hpG.1.2] at this; exact abs_eq_zero.1 this.symm
        simp only []
        rw [show (((e p).re : ℝ) : ℂ) = e p from Complex.ext rfl (by simp [h3]), e.left_inv hp]
    · have hc : ContinuousAt (upot (phi m x) (pole x)) z := hP.contAt hz
      refine ⟨_, hc.eventually_ne hu, ?_⟩
      refine Set.Finite.subset Set.finite_empty ?_
      rintro _ ⟨⟨q, hq, rfl⟩, p, hp, hpU⟩
      exact absurd (connectedComponentIn_subset _ _ hp).1.2 hpU

/-- **Section 8.2, the function `u` and the graph `{u = 0}`.** Hand proof and fidelity: the head of the file. -/
theorem height_graph {m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) :
    -- a fixed zero `z₀`: each `p` in `ℂ \ 𝒫` is the end of a path from `z₀`; two values of `F(p)` differ by a sign and a real number, and `u(p) = |Im F(p)|`
    (∀ z₀ ∉ pole x, phi m x z₀ = 0 → ∀ p ∉ pole x, (∃ v, Chain (phi m x) (pole x) z₀ p v) ∧
      ∀ v, Chain (phi m x) (pole x) z₀ p v → upot (phi m x) (pole x) p = |v.im| ∧ ∀ v', Chain (phi m x) (pole x) z₀ p v' → ∃ s r : ℝ, (s = 1 ∨ s = -1) ∧ v' = s * v + r) ∧
    -- the zeros exist and are finitely many, `u = 0` there, and `{u = 0}` is closed in `ℂ \ 𝒫`
    (Zer m x).Nonempty ∧ (Zer m x).Finite ∧ Zer m x ⊆ Gam m x ∧ (∃ T : Set ℂ, IsClosed T ∧ Gam m x = (pole x)ᶜ ∩ T) ∧
    -- at a zero of the order `d` the set `{u = 0}` is a star of `d + 2` analytic arcs
    (∀ z ∈ Zer m x, ∃ (d : ℕ) (e : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ), analyticOrderAt (phi m x) z = d ∧ 1 ≤ d ∧ 0 < ρ ∧ z ∈ e.source ∧ e z = 0 ∧ e.target = ball 0 ρ ∧
      (∀ p ∈ e.source, p ∉ pole x ∧ (p ≠ z → phi m x p ≠ 0) ∧ DifferentiableAt ℂ e p) ∧ ∀ p ∈ e.source, p ∈ Gam m x ↔ ∃ (j : Fin (d + 2)) (t : ℝ), t ∈ Ico 0 ρ ∧ e p = t * dir (d + 2) j) ∧
    -- at each other point it is an analytic arc, the inverse image of the real line, and `u > 0` on the two sides
    (∀ z ∈ Gam m x \ Zer m x, ∃ (e : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ), 0 < ρ ∧ z ∈ e.source ∧ e z = 0 ∧ e.target = ball 0 ρ ∧
      ∀ p ∈ e.source, p ∉ pole x ∧ phi m x p ≠ 0 ∧ DifferentiableAt ℂ e p ∧ deriv e p ^ 2 = phi m x p ∧ upot (phi m x) (pole x) p = |(e p).im|) ∧
    -- the edges are the components of `{u = 0}` without the zeros; each point of `ℂ \ 𝒫` has a neighbourhood that meets finitely many of them
    ∀ z ∉ pole x, ∃ U ∈ 𝓝 z, {C ∈ Edges m x | (C ∩ U).Nonempty}.Finite := by
  have hP := pot_phi hm hx hx0
  have hu0 : ∀ p, phi m x p = 0 → upot (phi m x) (pole x) p = 0 := fun p h => by rw [upot, dif_neg fun h' => h'.1 h]
  refine ⟨fun z₀ hz₀ h0 p hp => ⟨chain_ex hm x hz₀ hp, fun v hv => ?_⟩, ?_, zeros_finite hm x, fun p hp => ⟨hp.1, hu0 p hp.2⟩, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => edges_finite hm hx hx0 hz⟩
  · have hu : ∀ v, Chain (phi m x) (pole x) z₀ p v → upot (phi m x) (pole x) p = |v.im| := fun v hv => by
      obtain ⟨h1, h2⟩ := hv.im hx h0
      by_cases h : phi m x p = 0
      · rw [hu0 p h, h1 h, abs_zero]
      · obtain ⟨v', h3, h4⟩ := h2 h
        rw [upot_eq hx h h3, h4]
    refine ⟨hu v hv, fun v' hv' => ?_⟩
    rcases abs_eq_abs.1 ((hu v' hv').symm.trans (hu v hv)) with h | h
    · exact ⟨1, (v' - v).re, Or.inl rfl, Complex.ext (by simp) (by simp [h])⟩
    · exact ⟨-1, (v' + v).re, Or.inr rfl, Complex.ext (by simp) (by simp [h])⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hx0
    have hk : x k ≠ 0 := hk
    exact ⟨x k, fun h => hk h.1, (phi_eq_zero_iff hm x hk).2 ⟨k, rfl⟩⟩
  · have hc : ContinuousOn (upot (phi m x) (pole x)) (pole x)ᶜ := fun p hp => (hP.contAt hp).continuousWithinAt
    obtain ⟨T, hT, h⟩ := continuousOn_iff_isClosed.1 hc {0} isClosed_singleton
    exact ⟨T, hT, by rw [inter_comm, ← h, inter_comm]; rfl⟩
  · obtain ⟨d, e, ρ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := star_zero hm hx hz.1 hz.2
    exact ⟨d, e, ρ, a1, a2, a3, a4, a5, a6, fun p hp => ⟨(a7 p hp).1, (a7 p hp).2.1, (a7 p hp).2.2.1⟩, fun p hp => ⟨fun h => (a8 p hp).1 h.2, fun h => ⟨(a7 p hp).1, (a8 p hp).2 h⟩⟩⟩
  · exact arc_regular hm hx hx0 hz.1.1 (fun h => hz.2 ⟨hz.1.1, h⟩) hz.1.2
end MilnorFibres.HeightGraph
end
