/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameSymm

@[expose] public section

/-!
# Germs of holomorphic functions: no zero divisors, removable singularities, one germ

HAND PROOF. (1) `dom`, `dom_prod`: if a finite product of holomorphic functions is `0` near a point, then one factor is `0` near that point, by the identity
theorem on a ball. (2) `unitProof_REMOV`: let `f` be continuous near `u₀` and holomorphic where a holomorphic function `D` is not `0`, with `D` not `0`
identically near `u₀`. Choose a direction `d` with `D ≠ 0` at some point of the line `u₀ + ζ d`. The zeros of `D` on this line are isolated, so `D ≠ 0` on a
small circle `|ζ| = ρ`, and by compactness also on the circles through the points `u` near `u₀`. On each line `f` is continuous and holomorphic off isolated
points, so it is holomorphic on the line, and Cauchy's formula gives `f(u)` as the integral of `f(u + ζ d)/ζ` over the circle. The integrand is `C¹` in `u`, so
`f` is holomorphic at `u₀`. (3) `unitProof_ONEGERM`: let `f` be continuous and let its value at each point near `u₀` be the value of one of finitely many
holomorphic functions `G_i`. Let `D` be the product of the differences `G_i - G_j` that are not `0` identically. Where `D ≠ 0`, `f` agrees near each point with
one `G_i`, by continuity. By (2) `f` is holomorphic at `u₀`. The product of all `f - G_i` is `0`, so by (1) one factor is `0` near `u₀`. (4)
`unitProof_ONEGERMV` is the same statement for maps with several coordinates.

FIDELITY. Support file. It states no printed result of the paper.
-/


namespace ONEG

open Topology Filter Set

/-- **ONE GERM.** A function `f` that is continuous near `u₀` and that is at EACH point near `u₀` equal to one of finitely many functions holomorphic at `u₀`, is ONE of them on a full neighbourhood of `u₀`. -/
def UNIT_ONEGERM : Prop :=
  ∀ (V ι : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Finite ι] (u₀ : V) (f : V → ℂ) (G : ι → V → ℂ),
    (∀ᶠ u in 𝓝 u₀, ContinuousAt f u) → (∀ i, AnalyticAt ℂ (G i) u₀) → (∀ᶠ u in 𝓝 u₀, ∃ i, f u = G i u) → ∃ i, f =ᶠ[𝓝 u₀] G i

/-- the same for a map into a finite-dimensional space: the map is holomorphic at `u₀` -/
def UNIT_ONEGERMV : Prop :=
  ∀ (V E ι : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Finite ι] (u₀ : V) (f : V → E) (G : ι → V → E),
    (∀ᶠ u in 𝓝 u₀, ContinuousAt f u) → (∀ i, AnalyticAt ℂ (G i) u₀) → (∀ᶠ u in 𝓝 u₀, ∃ i, f u = G i u) → AnalyticAt ℂ f u₀

/-- **REMOVABLE SINGULARITIES**: continuous near `u₀`, holomorphic off the zeros of a holomorphic `D` that is not 0 near `u₀` -/
def UNIT_REMOV : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (u₀ : V) (f D : V → ℂ),
    (∀ᶠ u in 𝓝 u₀, ContinuousAt f u) → AnalyticAt ℂ D u₀ → (¬ ∀ᶠ u in 𝓝 u₀, D u = 0) → (∀ᶠ u in 𝓝 u₀, D u ≠ 0 → AnalyticAt ℂ f u) → AnalyticAt ℂ f u₀

end ONEG

namespace ONEG

open Topology Filter Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- the identity theorem on a ball -/
theorem idb {D : V → ℂ} {u₀ v : V} {R : ℝ} (hD : AnalyticOnNhd ℂ D (Metric.ball u₀ R)) (hv : v ∈ Metric.ball u₀ R) (h : ∀ᶠ u in 𝓝 v, D u = 0) : ∀ u ∈ Metric.ball u₀ R, D u = 0 :=
  hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball u₀ R).isPreconnected hv h

theorem ball_of {p : V → Prop} {u₀ : V} (h : ∀ᶠ u in 𝓝 u₀, p u) : ∃ R > 0, ∀ u ∈ Metric.ball u₀ R, p u := Metric.eventually_nhds_iff_ball.1 h

/-- no zero divisors -/
theorem dom {a b : V → ℂ} {u₀ : V} (ha : AnalyticAt ℂ a u₀) (hb : AnalyticAt ℂ b u₀) (h : ∀ᶠ u in 𝓝 u₀, a u * b u = 0) : (∀ᶠ u in 𝓝 u₀, a u = 0) ∨ ∀ᶠ u in 𝓝 u₀, b u = 0 := by
  obtain ⟨R, hR, h1⟩ := ball_of (ha.eventually_analyticAt.and (hb.eventually_analyticAt.and h))
  by_cases h2 : ∀ u ∈ Metric.ball u₀ R, a u = 0
  · exact Or.inl (Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) h2)
  · push Not at h2
    obtain ⟨v, hv, hav⟩ := h2
    have h3 : ∀ᶠ u in 𝓝 v, b u = 0 := by
      filter_upwards [(h1 v hv).1.continuousAt.eventually_ne hav, Metric.isOpen_ball.mem_nhds hv] with u k1 k2 using (mul_eq_zero.1 (h1 u k2).2.2).resolve_left k1
    exact Or.inr (Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) (idb (fun u hu => (h1 u hu).2.1) hv h3))

theorem dom_prod {κ : Type} (s : Finset κ) {a : κ → V → ℂ} {u₀ : V} (ha : ∀ k, AnalyticAt ℂ (a k) u₀) (h : ∀ᶠ u in 𝓝 u₀, ∏ k ∈ s, a k u = 0) : ∃ k ∈ s, ∀ᶠ u in 𝓝 u₀, a k u = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_ne_zero, eventually_const] at h
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk] at h
    rcases dom (ha k) (Finset.analyticAt_fun_prod s fun j _ => ha j) h with h1 | h1
    · exact ⟨k, Finset.mem_insert_self _ _, h1⟩
    · obtain ⟨j, hj, h2⟩ := ih h1; exact ⟨j, Finset.mem_insert_of_mem hj, h2⟩

theorem unitProof_REMOV : UNIT_REMOV := by
  intro V _ _ _ u₀ f D hf hD hD0 ha
  obtain ⟨R, hR, h1⟩ := ball_of (hf.and (hD.eventually_analyticAt.and ha))
  have hDb : AnalyticOnNhd ℂ D (Metric.ball u₀ R) := fun u hu => (h1 u hu).2.1
  obtain ⟨v, hv, hDv⟩ : ∃ v ∈ Metric.ball u₀ R, D v ≠ 0 := by
    by_contra h; push Not at h
    exact hD0 (Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) h)
  set d := v - u₀ with hd
  let Om : V → Set ℂ := fun u => {ζ | u + ζ • d ∈ Metric.ball u₀ R}
  have cl : ∀ u, Continuous fun ζ : ℂ => u + ζ • d := fun u => by fun_prop
  have Oo : ∀ u, IsOpen (Om u) := fun u => Metric.isOpen_ball.preimage (cl u)
  have Oc : ∀ u, IsPreconnected (Om u) := fun u => by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b a0 b0 ab
    have e : u + (a • x + b • y) • d = a • (u + x • d) + b • (u + y • d) := by
      have : u = (a + b) • u := by rw [ab, one_smul]
      conv_lhs => rw [this]
      simp only [add_smul, smul_add, smul_assoc]; abel
    show u + (a • x + b • y) • d ∈ Metric.ball u₀ R
    rw [e]; exact (convex_ball u₀ R) hx hy a0 b0 ab
  have Da : ∀ u, AnalyticOnNhd ℂ (fun ζ : ℂ => D (u + ζ • d)) (Om u) := fun u ζ hζ => by
    have : AnalyticAt ℂ (fun ζ : ℂ => u + ζ • d) ζ := by fun_prop
    exact AnalyticAt.comp (f := fun ζ : ℂ => u + ζ • d) (hDb _ hζ) this
  have ident : ∀ u, ∀ z₁ ∈ Om u, D (u + z₁ • d) ≠ 0 → ∀ z ∈ Om u, ∀ᶠ ζ in 𝓝[≠] z, D (u + ζ • d) ≠ 0 := fun u z₁ hz₁ hne z hz => by
    rcases (Da u z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd ((Da u).eqOn_zero_of_preconnected_of_eventuallyEq_zero (Oc u) hz h hz₁) hne
    · exact h
  have m0 : (0 : ℂ) ∈ Om u₀ := by show u₀ + (0:ℂ) • d ∈ Metric.ball u₀ R; rw [zero_smul, add_zero]; exact Metric.mem_ball_self hR
  have m1 : (1 : ℂ) ∈ Om u₀ := by show u₀ + (1:ℂ) • d ∈ Metric.ball u₀ R; rw [one_smul, hd, add_sub_cancel]; exact hv
  obtain ⟨ρ, hρ, k1, k2⟩ : ∃ ρ > 0, (∀ ζ : ℂ, ‖ζ‖ ≤ ρ → ζ ∈ Om u₀) ∧ ∀ ζ : ℂ, ‖ζ‖ = ρ → D (u₀ + ζ • d) ≠ 0 := by
    have e1 := ident u₀ 1 m1 (by rw [one_smul, hd, add_sub_cancel]; exact hDv) 0 m0
    rw [eventually_nhdsWithin_iff] at e1
    obtain ⟨e, he, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((Oo u₀).mem_nhds m0))
    refine ⟨e / 2, half_pos he, fun ζ hζ => (e2 ζ (by rw [mem_ball_zero_iff]; linarith)).2, fun ζ hζ => (e2 ζ (by rw [mem_ball_zero_iff]; linarith)).1 ?_⟩
    intro h0; rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at hζ; linarith
  have hG : IsOpen {u | u ∈ Metric.ball u₀ R ∧ D u ≠ 0} := by
    have := hDb.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (isOpen_ne (x := (0:ℂ)))
    exact this
  have tub : ∀ {K : Set ℂ} {O : Set V}, IsCompact K → IsOpen O → (∀ ζ ∈ K, u₀ + ζ • d ∈ O) → ∀ᶠ u in 𝓝 u₀, ∀ ζ ∈ K, u + ζ • d ∈ O := fun {K O} hK hO h => by
    have hc : Continuous fun p : V × ℂ => p.1 + p.2 • d := by fun_prop
    have := hK.eventually_forall_of_forall_eventually (x₀ := u₀) (P := fun u ζ => u + ζ • d ∈ O) fun ζ hζ => (hc.continuousAt (x := (u₀, ζ))).eventually (hO.mem_nhds (h ζ hζ))
    exact this
  have n1 := tub (isCompact_closedBall (0:ℂ) ρ) Metric.isOpen_ball fun ζ hζ => k1 ζ (by simpa using hζ)
  have n2 := tub (isCompact_sphere (0:ℂ) ρ) hG fun ζ hζ => ⟨k1 ζ (by simpa using (mem_sphere_zero_iff_norm.1 hζ).le), k2 ζ (by simpa using hζ)⟩
  obtain ⟨N, hN, No, N0⟩ := eventually_nhds_iff.1 (n1.and n2)
  have form : ∀ u ∈ N, f u = (2 * Real.pi * Complex.I)⁻¹ • ∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • f (u + ζ • d) := fun u hu => by
    obtain ⟨p1, p2⟩ := hN u hu
    have hρs : ((ρ : ℂ)) ∈ Metric.sphere (0:ℂ) ρ := by simp [abs_of_pos hρ]
    have hdiff : DifferentiableOn ℂ (fun ζ : ℂ => f (u + ζ • d)) (Metric.closedBall 0 ρ) := fun ζ hζ => by
      have q1 := p1 ζ hζ
      have q2 : ContinuousAt (fun ζ : ℂ => f (u + ζ • d)) ζ := ContinuousAt.comp (f := fun ζ : ℂ => u + ζ • d) (h1 _ q1).1 (cl u).continuousAt
      have q3 := ident u ρ (p1 _ (Metric.sphere_subset_closedBall hρs)) (p2 _ hρs).2 ζ q1
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ q2).differentiableAt.differentiableWithinAt
      filter_upwards [q3, nhdsWithin_le_nhds ((Oo u).mem_nhds q1)] with z z1 z2
      have z3 : DifferentiableAt ℂ (fun ζ : ℂ => u + ζ • d) z := by fun_prop
      exact DifferentiableAt.comp (f := fun ζ : ℂ => u + ζ • d) z ((h1 _ z2).2.2 z1).differentiableAt z3
    rw [hdiff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hρ), smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul, zero_smul, add_zero]
  have hw : Continuous fun θ : ℝ => deriv (circleMap 0 ρ) θ * (circleMap 0 ρ θ - 0)⁻¹ := by
    have q : (fun θ : ℝ => deriv (circleMap 0 ρ) θ * (circleMap 0 ρ θ - 0)⁻¹) = fun _ => Complex.I := by
      funext θ
      have : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
      rw [deriv_circleMap, sub_zero]; field_simp
    rw [q]; exact continuous_const
  have hint := EXTENDM.c1_int (H := f) hG (fun u hu => ((h1 u hu.1).2.2 hu.2).contDiffAt.contDiffWithinAt) (γ := fun θ : ℝ => circleMap 0 ρ θ • d) (by fun_prop) hw No
    (fun o ho θ => (hN o ho).2 _ (circleMap_mem_sphere 0 hρ.le θ)) 0 (2 * Real.pi)
  have hfN : ContDiffOn ℂ 1 f N := by
    refine ContDiffOn.congr (contDiffOn_const (c := (2 * Real.pi * Complex.I : ℂ)⁻¹) |>.smul hint) fun u hu => ?_
    rw [form u hu, circleIntegral]
    simp only [smul_smul, Pi.smul_apply', smul_eq_mul, mul_assoc]
  exact CLSOL.AN.analyticAt_fd (hfN.differentiableOn one_ne_zero) (No.mem_nhds N0)

theorem unitProof_ONEGERM : UNIT_ONEGERM := by
  classical
  intro V ι _ _ _ _ u₀ f G hf hG hp
  cases nonempty_fintype ι
  have pair : ∀ i j, AnalyticAt ℂ (fun u => G i u - G j u) u₀ := fun i j => (hG i).sub (hG j)
  let s : Finset (ι × ι) := Finset.univ.filter fun q => ¬ ∀ᶠ u in 𝓝 u₀, G q.1 u - G q.2 u = 0
  have hs : ∀ᶠ u in 𝓝 u₀, ∀ i j, (i, j) ∉ s → G i u = G j u := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases h : (i, j) ∈ s
    · exact Eventually.of_forall fun u hu => absurd h hu
    · have h2 : ∀ᶠ u in 𝓝 u₀, G i u - G j u = 0 := by
        by_contra h3; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
      filter_upwards [h2] with u hu _ using sub_eq_zero.1 hu
  have hfa : AnalyticAt ℂ f u₀ := by
    refine unitProof_REMOV V u₀ f (fun u => ∏ q ∈ s, (G q.1 u - G q.2 u)) hf (Finset.analyticAt_fun_prod s fun q _ => pair q.1 q.2) (fun h => ?_) ?_
    · obtain ⟨q, hq, h2⟩ := dom_prod s (fun q => pair q.1 q.2) h
      exact (Finset.mem_filter.1 hq).2 h2
    · have hGa : ∀ᶠ u in 𝓝 u₀, ∀ i, AnalyticAt ℂ (G i) u := eventually_all.2 fun i => (hG i).eventually_analyticAt
      filter_upwards [hs.eventually_nhds, hp.eventually_nhds, hf, hGa] with u a1 a2 a3 a4 a5
      obtain ⟨i, hi⟩ := a2.self_of_nhds
      refine (a4 i).congr ?_
      have a6 : ∀ᶠ v in 𝓝 u, ∀ j, (i, j) ∈ s → f v ≠ G j v := by
        rw [eventually_all]; intro j
        by_cases hj : (i, j) ∈ s
        · have h3 : G i u - G j u ≠ 0 := Finset.prod_ne_zero_iff.1 a5 _ hj
          have h4 : f u - G j u ≠ 0 := by rwa [hi]
          filter_upwards [(a3.sub (a4 j).continuousAt).eventually_ne h4] with v hv _ using sub_ne_zero.1 hv
        · exact Eventually.of_forall fun v hv => absurd hv hj
      filter_upwards [a1, a2, a6] with v b1 ⟨j, hj⟩ b3
      by_cases h : (i, j) ∈ s
      · exact absurd hj (b3 j h)
      · rw [hj, b1 i j h]
  obtain ⟨i, -, hi⟩ := dom_prod Finset.univ (a := fun i u => f u - G i u) (fun i => hfa.sub (hG i)) (by
    filter_upwards [hp] with u ⟨i, hi⟩ using Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 hi))
  exact ⟨i, hi.mono fun u hu => sub_eq_zero.1 hu⟩

theorem unitProof_ONEGERMV : UNIT_ONEGERMV := by
  intro V E ι _ _ _ _ _ _ _ u₀ f G hf hG hp
  let e := (Module.finBasis ℂ E).equivFunL
  have h1 : AnalyticAt ℂ (fun u => e (f u)) u₀ := by
    refine analyticAt_pi_iff.2 fun j => ?_
    let l : E →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))
    obtain ⟨i, hi⟩ := unitProof_ONEGERM V ι u₀ (fun u => l (f u)) (fun i u => l (G i u)) (hf.mono fun u hu => l.continuous.continuousAt.comp hu) (fun i => (l.analyticAt _).comp (hG i))
      (hp.mono fun u ⟨i, hi⟩ => ⟨i, by rw [hi]⟩)
    exact ((l.analyticAt _).comp (hG i)).congr hi.symm
  have h2 : AnalyticAt ℂ (fun u => (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E) (e (f u))) u₀ :=
    AnalyticAt.comp (f := fun u => e (f u)) ((e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E).analyticAt (e (f u₀))) h1
  exact h2.congr (Eventually.of_forall fun u => e.symm_apply_apply (f u))

end ONEG
