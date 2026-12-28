/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.QfFlip
import Library.MilnorTools.SmulSimple
import Library.MilnorTools.NearInv
import Library.MilnorTools.EmNn
import Library.MilnorTools.TwoOfCos
import Library.MilnorTools.TLStar

/-!
# Continuation of a flat coordinate across a mirror of the link

HAND PROOF. Let `m` be odd. At a vertex `v_i` the link belongs to the parabolic subgroup without the
node `i`, with the irreducible components `W_a`. A function `h₀`, given near `0` on the product of
the chamber tubes of the `W_a`, satisfies `h₀ + i t_A = g₀ ∘ ξ`, where `t_A` is the coordinate of
the facet `A`, `ξ` is an analytic section, and `g₀` is a solution on the tube of `W`. The theorem
`wall_of`: for each node `l` of `W_a` the function `h₀` continues across the mirror of `α_l`, and
beyond the mirror the continuation is `h₀ ∘ s_l`. Five inputs are hypotheses of `wall_of`; the
sixth, that the coordinates of `W` along `ξ` are those of the `W_a`, is proved in this file
(`unitProof_XIO`), by the identity theorem on a convex set.

(1) The region. Take a point `y₀` on the mirror of `α_l`, with all other positive roots of positive
real part (`mirror`). A ball at `y₀` without a thin sector of the values of `α_l` is star-shaped and
contains a point `y₁` of the tube and its image `s_l y₁` (`nreg`). The coordinate `w` of the node
`l` is `α_l^(m+1)` times an analytic factor that `s_l` fixes. So `w` has an argument on the region
that goes from `0` at `y₁` to `(m + 1)π` at `s_l y₁` (`region`). All this scales to a neighbourhood
of `0`, because the solutions are homogeneous (`q_scale`).

(2) The tracking. When the argument of `w` passes `π/2 + kπ`, the point goes through a wall from one
facet to the next one in a chain of facets with the common vertices of `A` other than the one of
`l`. The coordinate `t` changes by a multiple of `w`. The flat coordinates are analytic (`an_all`),
so after `m + 1` walls the coordinate at `s_l y₁` is the continuation of the start value plus `C w`,
where `C` is the alternating sum of the coefficients of the chain (`wall_track`). The last facet is
`s_l A` (`end_co`).

(3) The comparison. The continuation of `g₀` contains the logarithm of `α_l`, with a coefficient
`d`. Its change over the half-turn is a multiple of `w` with the factor `iπ`. With the known
relation between `d`, the constants of the solutions and `2 cos(π/m_il)`, this term and `C w`
cancel. So the continuation at `s_l y₁` is `h₀ ∘ s_l`. If the nodes `i` and `l` have the same
colour, both terms are `0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM

section 

set_option linter.all false

set_option maxHeartbeats 1000000

namespace WALLN

open FLATCHARTS Topology Filter FANVM

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- the change of the flat chart, with the column of a common vertex `v` -/
theorem qf_sum {z₀ : E} (hO : P.Off z₀) {As Bs A B : Finset X} (hs : P.At z₀ As Bs) (h : P.At z₀ A B) {a' v : X} (ha' : a' ∈ As) (hv : v ∈ As) (hvA : v ∈ A) :
    ∃ T : X → ℝ, T v = (if a' = v then 1 else 0) ∧ ∀ z B', P.At z A B' → P.At z₀ A B' → qf P As Bs z a' = ∑ a ∈ A, (T a : ℂ) * P.QA A z a := by
  classical
  let T : X → ℝ := fun a => ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a
  refine ⟨T, ?_, fun z B' h2 h1 => ?_⟩
  · have hAB := PM.all_lk hO h hs
    obtain ⟨s1, s2, s3⟩ := ray1 hs hv zero_le_one
    obtain ⟨r1, r2, r3⟩ := ray1 hAB hvA zero_le_one
    have e0 : P.psi z₀ a' = ∑ a ∈ A, T a * P.psi z₀ a := by
      rw [PM.psi_re hs ha']; simp only [T, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [PM.re_eq hAB, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e1 : P.psi (z₀ + (1:ℝ) • P.r1 v) a' = ∑ a ∈ A, T a * P.psi (z₀ + (1:ℝ) • P.r1 v) a := by
      rw [PM.psi_re s1 ha']; simp only [T, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [PM.re_eq r1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [s2, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hvA, ite_true] at e1
    linarith
  · have := PM.glue hO hs h1 h2 ⟨a', ha'⟩
    show P.QF As Bs z ⟨a', ha'⟩ = _
    rw [this]
    show ∑ a : A, (T a : ℂ) * P.QA A z a = _
    rw [← Finset.sum_coe_sort A fun a => (T a : ℂ) * P.QA A z a]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

/-- **THE FLAT COORDINATES ARE ANALYTIC**, if on the star of each facet at the point they are given by an analytic function; the coordinate of the common vertex `v` with the function `θ` -/
theorem an_all (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {ζ : U → E} (hζ : Continuous ζ) {u : U} (hO : P.Off (ζ u)) {v : X} (hv : ∀ A B, P.At (ζ u) A B → v ∈ A) {θ : U → ℂ} (hθ : ∀ᶠ u' in 𝓝 u, ContinuousAt θ u')
    (h1 : ∀ A B, P.At (ζ u) A B → ∀ a ∈ A, a ≠ v → ∃ g : U → ℂ, AnalyticAt ℂ g u ∧ ∀ᶠ u' in 𝓝 u, (∃ B', P.At (ζ u') A B') → P.QA A (ζ u') a = g u')
    (h2 : ∀ A B, P.At (ζ u) A B → ∃ g : U → ℂ, AnalyticAt ℂ g u ∧ ∀ᶠ u' in 𝓝 u, (∃ B', P.At (ζ u') A B') → P.QA A (ζ u') v + θ u' = g u')
    {A' B' : Finset X} (h' : P.At (ζ u) A' B') : (∀ a ∈ A', a ≠ v → AnalyticAt ℂ (fun u' => qf P A' B' (ζ u') a) u) ∧ AnalyticAt ℂ (fun u' => qf P A' B' (ζ u') v + θ u') u := by
  classical
  have key : ∀ a ∈ A', AnalyticAt ℂ (fun u' => qf P A' B' (ζ u') a + if a = v then θ u' else 0) u := by
    intro a ha
    let I := {A : Finset X // A ∈ P.F ∧ ∃ B, P.At (ζ u) A B}
    haveI : Finite I := Finite.of_injective (fun A : I => (⟨A.1, A.2.1⟩ : P.F)) fun A A' h => Subtype.ext (Subtype.mk.inj h)
    have co : ∀ A : I, ∃ G : U → ℂ, AnalyticAt ℂ G u ∧ ∀ᶠ u' in 𝓝 u, ∀ B, P.At (ζ u') A.1 B → qf P A' B' (ζ u') a + (if a = v then θ u' else 0) = G u' := by
      rintro ⟨A, hAF, B, hA⟩
      have hvA := hv A B hA
      obtain ⟨T, hT1, hT2⟩ := qf_sum hO h' hA ha (hv _ _ h') hvA
      have g0 : ∀ x : X, ∃ g : U → ℂ, x ∈ A.erase v → AnalyticAt ℂ g u ∧ ∀ᶠ u' in 𝓝 u, (∃ B', P.At (ζ u') A B') → P.QA A (ζ u') x = g u' := fun x => by
        by_cases hx : x ∈ A.erase v
        · obtain ⟨g, hg⟩ := h1 A B hA x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx); exact ⟨g, fun _ => hg⟩
        · exact ⟨0, fun h => absurd h hx⟩
      choose g hg using g0
      obtain ⟨g₁, e1, e2⟩ := h2 A B hA
      refine ⟨fun u' => (T v : ℂ) * g₁ u' + ∑ x ∈ A.erase v, (T x : ℂ) * g x u', (analyticAt_const.mul e1).add (Finset.analyticAt_fun_sum _ fun x hx => analyticAt_const.mul (hg x hx).1), ?_⟩
      filter_upwards [e2, (Filter.eventually_all_finset _).2 fun x hx => (hg x hx).2, (hζ.tendsto u).eventually (PM.near (P := P) c1 c2 (ζ u))] with u' k1 k2 k3 B₁ hB
      rw [hT2 _ _ hB (k3 _ _ hB), ← Finset.add_sum_erase A _ hvA, Finset.sum_congr rfl fun x hx => by rw [k2 x hx ⟨_, hB⟩], ← k1 ⟨_, hB⟩, hT1]
      split_ifs
      · push_cast; ring
      · push_cast; ring
    choose G hG1 hG2 using co
    have hcq : Continuous fun u' => qf P A' B' (ζ u') a := (continuous_apply (⟨a, ha⟩ : A')).comp ((PM.QF_cont c1 c2 A' B').comp hζ)
    obtain ⟨A, hA⟩ := ONEG.unitProof_ONEGERM U I u (fun u' => qf P A' B' (ζ u') a + if a = v then θ u' else 0) G (by
        filter_upwards [hθ] with u' h
        by_cases e : a = v
        · simp only [e, ite_true]; simp only [e] at hcq; exact hcq.continuousAt.add h
        · simp only [e, ite_false]; exact hcq.continuousAt.add continuousAt_const) hG1 (by
        filter_upwards [eventually_all.2 hG2, (hζ.tendsto u).eventually (PM.near (P := P) c1 c2 (ζ u))] with u' k1 k2
        obtain ⟨A₂, B₂, hB⟩ := P.at_ex (ζ u')
        exact ⟨⟨A₂, (P.lkF hB.1).1, B₂, k2 _ _ hB⟩, k1 ⟨A₂, (P.lkF hB.1).1, B₂, k2 _ _ hB⟩ _ hB⟩)
    exact (hG1 A).congr (EventuallyEq.symm hA)
  refine ⟨fun a ha hne => ?_, ?_⟩
  · have := key a ha; simpa [hne] using this
  · have := key v (hv _ _ h'); simpa using this

end Abs

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Geo

/-- **THE HALF-TURN REGION**, abstract: a ball at a mirror point `y₀` without a thin sector; star-shaped, and it contains `y₁` and a point `y₂` with the opposite value of the form -/
theorem nreg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (α : E →L[ℂ] ℂ) {e y₀ y₁ y₂ : E} {r τ : ℝ} (he : α e = 1) (h0 : α y₀ = 0) (hr : 0 < r) (hτ : 0 < τ) (h1 : y₁ ∈ Metric.ball y₀ r) (h2 : y₂ ∈ Metric.ball y₀ r) (h1' : α y₁ ≠ 0) (h2' : α y₂ = -α y₁)
    {N : Set E} (hN : N = {u | u ∈ Metric.ball y₀ r ∧ -(τ * |(α u / α y₁).re|) < (α u / α y₁).im}) : IsOpen N ∧ (∃ ctr, StarConvex ℝ ctr N) ∧ y₁ ∈ N ∧ y₂ ∈ N := by
  subst hN
  refine ⟨?_, ?_, ⟨h1, ?_⟩, h2, ?_⟩
  · have g1 : Continuous fun u => α u / α y₁ := α.continuous.div_const _
    have g2 : Continuous fun u => -(τ * |(α u / α y₁).re|) := (continuous_const.mul (Complex.continuous_re.comp g1).abs).neg
    exact Metric.isOpen_ball.inter (isOpen_lt g2 (Complex.continuous_im.comp g1))
  · have hc : Continuous fun s : ℝ => y₀ + ((s : ℂ) * Complex.I * α y₁) • e := by fun_prop
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), y₀ + ((s : ℂ) * Complex.I * α y₁) • e ∈ Metric.ball y₀ r := by
      have := hc.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at this
      exact (this.eventually (Metric.ball_mem_nhds y₀ hr)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    have h5 : 0 < s := h5
    refine ⟨_, fun u hu a b ha hb hab => ⟨(convex_ball y₀ r).starConvex h4 hu.1 ha hb hab, ?_⟩⟩
    have e1 : α (a • (y₀ + ((s : ℂ) * Complex.I * α y₁) • e) + b • u) / α y₁ = ((a * s : ℝ) : ℂ) * Complex.I + (b : ℂ) * (α u / α y₁) := by
      have e2 : ∀ (t : ℝ) (x : E), α (t • x) = (t : ℂ) * α x := fun t x => by rw [← Complex.coe_smul, map_smul, smul_eq_mul]
      rw [map_add, e2, e2, map_add, map_smul, h0, he, smul_eq_mul]; field_simp; push_cast; ring
    show -(τ * |(α (a • (y₀ + ((s : ℂ) * Complex.I * α y₁) • e) + b • u) / α y₁).re|) < _
    rw [e1]
    have e3 : (((a * s : ℝ) : ℂ) * Complex.I + (b : ℂ) * (α u / α y₁)).re = b * (α u / α y₁).re := by rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re]; ring
    have e4 : (((a * s : ℝ) : ℂ) * Complex.I + (b : ℂ) * (α u / α y₁)).im = a * s + b * (α u / α y₁).im := by rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im]; ring
    rw [e3, e4, abs_mul, abs_of_nonneg hb]
    have hu2 := hu.2
    rcases hb.eq_or_lt with h6 | h6
    · have : a = 1 := by linarith
      rw [← h6, this]; simpa using h5
    · nlinarith [mul_nonneg ha h5.le]
  · show -(τ * |(α y₁ / α y₁).re|) < (α y₁ / α y₁).im
    rw [div_self h1']; simpa using hτ
  · show -(τ * |(α y₂ / α y₁).re|) < (α y₂ / α y₁).im
    rw [h2', neg_div, div_self h1']; simpa using hτ

/-- the region does not meet the ray `-i [0, ∞)` of the form itself, if the form is at `y₁` in the sector `K` -/
theorem ray_out {A x : ℂ} {τ K : ℝ} (hA : 0 < A.re) (hK : |A.im| ≤ K * A.re) (hτ : 0 < τ) (h1 : τ * K < 1) (h : -(τ * |(x / A).re|) < (x / A).im) : x.re ≠ 0 ∨ 0 < x.im := by
  by_contra hn
  push Not at hn
  obtain ⟨h2, h3⟩ := hn
  have hA0 : A ≠ 0 := fun h => by rw [h] at hA; exact lt_irrefl _ hA
  set c := x / A with hc
  have hx : x = c * A := by rw [hc, div_mul_cancel₀ _ hA0]
  rw [hx, Complex.mul_re] at h2
  rw [hx, Complex.mul_im] at h3
  have k1 : c.re * A.re = c.im * A.im := by linarith
  have k2 : c.im * (A.re ^ 2 + A.im ^ 2) ≤ 0 := by
    have e := mul_nonpos_of_nonpos_of_nonneg h3 hA.le
    have e2 : (c.re * A.im + c.im * A.re) * A.re = c.im * (A.re ^ 2 + A.im ^ 2) := by linear_combination A.im * k1
    rwa [e2] at e
  have k3 : c.im ≤ 0 := by
    by_contra hp; push Not at hp
    have : 0 < A.re ^ 2 + A.im ^ 2 := by positivity
    linarith [mul_pos hp this]
  have k4 : |c.re| * A.re ≤ -c.im * (K * A.re) := by
    have : |c.re| * A.re = |c.im| * |A.im| := by
      calc |c.re| * A.re = |c.re| * |A.re| := by rw [abs_of_pos hA]
        _ = |c.im| * |A.im| := by rw [← abs_mul, k1, abs_mul]
    rw [this, abs_of_nonpos k3]; exact mul_le_mul_of_nonneg_left hK (by linarith)
  have k5 : |c.re| ≤ -c.im * K := by
    have : |c.re| * A.re ≤ (-c.im * K) * A.re := by linarith
    exact le_of_mul_le_mul_right this hA
  have k6 : τ * |c.re| ≤ -c.im * (τ * K) := by nlinarith
  rcases k3.eq_or_lt with k7 | k7
  · rw [k7] at k6 h; have := mul_nonneg hτ.le (abs_nonneg c.re); linarith
  · nlinarith

/-- a factor near `1` keeps the region off the ray, with a bound of the argument -/
theorem arg_reg {c x : ℂ} {τ ε : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hε : ε ≤ τ / 16) (hε0 : 0 < ε) (h : -(τ * |c.re|) < c.im) (hx : ‖x - c‖ ≤ ε * ‖c‖) : -(2 * τ * |x.re|) < x.im := by
  have h1 := (Complex.abs_im_le_norm (x - c)).trans hx
  have h2 := (Complex.abs_re_le_norm (x - c)).trans hx
  have h3 := Complex.norm_le_abs_re_add_abs_im c
  rw [Complex.sub_im] at h1
  rw [Complex.sub_re] at h2
  have h4 := (abs_le.1 h1).1
  have h5 : |c.re| - ε * ‖c‖ ≤ |x.re| := by have := abs_sub_abs_le_abs_sub c.re x.re; rw [abs_sub_comm] at this; linarith
  have h6 := abs_nonneg c.re
  have h0 := abs_nonneg c.im
  have h7 : ε * ‖c‖ ≤ τ / 16 * (|c.re| + |c.im|) := mul_le_mul hε h3 (norm_nonneg _) (by positivity)
  have hc0 : c ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  have h8 : 0 < |c.re| + |c.im| := lt_of_lt_of_le (norm_pos_iff.2 hc0) h3
  generalize ε * ‖c‖ = E at *
  have hE : 0 ≤ E := (abs_nonneg _).trans h1
  have m1 := mul_le_mul_of_nonneg_left h5 hτ.le
  have m2 := mul_le_mul_of_nonneg_right hτ1 hE
  have m3 := mul_le_mul_of_nonneg_right hτ1 h0
  have m4 := mul_nonneg hτ.le h6
  have m5 := mul_pos hτ h8
  rcases le_total 0 c.im with h9 | h9
  · rw [abs_of_nonneg h9] at h7 h8 m3 m5; linarith
  · rw [abs_of_nonpos h9] at h7 h8 m3 m5; linarith

/-- the argument of `-i x` in the region -/
theorem arg_bd {x : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < Real.pi / 2) (h : -(Real.tan δ * |x.re|) < x.im) : -Complex.I * x ∈ Complex.slitPlane ∧ |Complex.arg (-Complex.I * x)| < Real.pi / 2 + δ := by
  have p0 := Real.pi_pos
  set z := -Complex.I * x with hz
  have zr : z.re = x.im := by simp [hz]
  have zi : z.im = -x.re := by simp [hz]
  have ht : 0 < Real.tan δ := Real.tan_pos_of_pos_of_lt_pi_div_two hδ hδ1
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0] at zr zi
    have a1 : x.re = 0 := by simpa using zi.symm
    have a2 : x.im = 0 := by simpa using zr.symm
    rw [a1, a2] at h; simp at h
  have key : |Complex.arg z| < Real.pi / 2 + δ := by
    by_contra hn
    push Not at hn
    have c1 : Real.cos |Complex.arg z| ≤ Real.cos (Real.pi / 2 + δ) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Complex.abs_arg_le_pi z) hn
    have hcd : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ1⟩
    have hsd : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
    rw [Real.cos_abs, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub] at c1
    have hn0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have r1 : z.re = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
    have r2 : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
    have c2 : |Real.sin (Complex.arg z)| ≤ Real.cos δ := by
      refine abs_le_of_sq_le_sq ?_ hcd.le
      nlinarith [Real.sin_sq_add_cos_sq (Complex.arg z), Real.sin_sq_add_cos_sq δ]
    have c3 : |x.re| ≤ ‖z‖ * Real.cos δ := by
      have : |x.re| = |z.im| := by rw [zi, abs_neg]
      rw [this, r2, abs_mul, abs_of_pos hn0]; exact mul_le_mul_of_nonneg_left c2 hn0.le
    have c4 : Real.tan δ * |x.re| ≤ ‖z‖ * Real.sin δ := by
      calc Real.tan δ * |x.re| ≤ Real.tan δ * (‖z‖ * Real.cos δ) := mul_le_mul_of_nonneg_left c3 ht.le
        _ = ‖z‖ * Real.sin δ := by rw [Real.tan_eq_sin_div_cos]; field_simp
    have c5 : x.im ≤ -(‖z‖ * Real.sin δ) := by rw [← zr, r1]; nlinarith
    linarith
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun h0 => ?_, hz0⟩, key⟩
  rw [h0, abs_of_pos p0] at key; linarith

end Geo

section Root

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem pr_iff {b : B →₀ ℝ} : b ∈ F16.positiveRoots cs ↔ b ∈ PR cs := by rw [mem_PR]; rfl

/-- a positive root that is not `α_l` has a positive value, if the simple roots but `α_l` are positive and `α_l` is not negative -/
theorem other_pos {β : B →₀ ℝ} (hβ : β ∈ F16.positiveRoots cs) {l : B} (hne : β ≠ simpleRoot l) {t : B → ℝ} (h1 : ∀ k, k ≠ l → 0 < t k) (h0 : 0 ≤ t l) : 0 < ∑ k, β k * t k := by
  have hβ' := pr_iff.1 hβ
  have hn := ((mem_PR cs).1 hβ').2
  have ht : ∀ k, 0 ≤ t k := fun k => by by_cases h : k = l; exacts [h ▸ h0, (h1 k h).le]
  obtain ⟨k, hk, hk0⟩ : ∃ k, k ≠ l ∧ β k ≠ 0 := by
    by_contra hc
    push Not at hc
    have h2 := sj_PR cs l hβ' hne
    have h3 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple l) β = -β := by
      have : β = β l • (simpleRoot l : B →₀ ℝ) := by
        conv_lhs => rw [CLHREAL.vec_sum β]
        exact Finset.sum_eq_single l (fun k _ hk => by rw [hc k hk, zero_smul]) fun h => absurd (Finset.mem_univ _) h
      rw [this, map_smul, F16.Glue.geometricRepresentation_simple_simpleRoot, smul_neg]
    rw [h3] at h2
    have a1 := pos_PR cs hβ' (t := fun _ => 1) fun _ => one_pos
    have a2 := pos_PR cs h2 (t := fun _ => 1) fun _ => one_pos
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at a2
    linarith
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hn j) (ht j)) ⟨k, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hn k) (Ne.symm hk0)) (h1 k hk)⟩

theorem pr_re (β : B →₀ ℝ) (w : ℂ) (z : B → ℂ) : (w * pr M β z).re = ∑ k, β k * (w * pr M (simpleRoot k) z).re := by
  rw [pr_sum, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, Complex.re_ofReal_mul]

end Root

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Tr

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}

local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

local notation "vv" => vt χ st m i 1

include hF hW in
/-- the lift of a regular point is a regular point of the fan -/
theorem off_lift (hS : Small cs χ m st s' R' Φ) {u : US P} (hu : URg cs u) {ζ : (B →₀ ℝ) × (B →₀ ℝ)} (h1 : 0 < psiV χ st m ζ vv) (h2 : ∀ c, pz hM χ hm2 hst hP hs hF hW 1 c ζ = fp cs Φ u c) : (PP).Off ζ := by
  have hreg : toVC cs ζ ∈ Reg cs := by
    refine (reg_fan hM χ hm2 hst hP hs hF hW 1 (by rw [LinearEquiv.symm_apply_apply]; exact h1)).2 fun c => ?_
    rw [LinearEquiv.symm_apply_apply, h2 c]
    obtain ⟨e, he⟩ := TAUG.reg_ex (cs := pcs cs (P c)) (z := u c) (hu c)
    unfold fp
    rw [LinearEquiv.apply_symm_apply, ← he, show (vcH (pcs cs (P c))).symm (vc (pcs cs (P c)) e.1) = e.1 from (vcH (pcs cs (P c))).symm_apply_apply e.1]
    exact fun w hw h => e.2 w hw ((Φ c).injective (by rw [(hS.hol c).2.1]; exact h))
  exact (COVERM.reg_off hM χ hm2 hst _).1 hreg

include hF hW in
/-- **THE WALL IN THE FAN**: the tracking of the facets on a region `N` in `U` -/
theorem wall_track (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {N : Set (US P)} (hNo : IsOpen N) (hN : IsPreconnected N) (hG : ∀ u ∈ N, Gd cs R R' p ξ u) {θ : US P → ℂ} (hθ : ∀ u ∈ N, SC u θ)
    {K : ℕ} {A : Finset Cl} (hAF : A ∈ (PP).F) (hvA : vv ∈ A) {x : ℕ → Cl} {F : ℕ → Finset Cl} {c : ℕ → Cl → ℝ} (F0 : F 0 = A) (hx0 : x 0 ≠ vv) (hx : ∀ k ≤ K, x k ∉ A.erase (x 0) ∧ F k = insert (x k) (A.erase (x 0)))
    (hfl : ∀ k < K, WallF χ st m (F (k + 1) : Set Cl) (F k : Set Cl) (x (k + 1)) (x k) (c k)) {Cn : ℕ → ℝ} (hC0 : Cn 0 = 0) (hC : ∀ k < K, Cn (k + 1) = Cn k + (-1) ^ k * c k vv)
    (hpos : ∀ u ∈ N, ∀ b, ∀ x' ∈ lnk χ hm2 hP hs i κ τ 1 b A, ph cs i κ τ 1 b x' ≠ x 0 → 0 < (QQ b).psi (fp cs Φ u b) x')
    {w G : US P → ℂ} {L : US P → ℝ} (hw : ∀ u ∈ N, w u = ‖w u‖ * Complex.exp (L u * Complex.I)) (hw0 : ∀ u ∈ N, w u ≠ 0) (hL : ContinuousOn L N) (hL1 : ∀ u ∈ N, -(Real.pi / 2) < L u) (hL2 : ∀ u ∈ N, L u < K * Real.pi + Real.pi / 2)
    (hwa : ∀ u ∈ N, AnalyticAt ℂ w u) (hGa : ∀ u ∈ N, AnalyticAt ℂ G u)
    {y₁ : US P} (h1 : y₁ ∈ N) (hA1 : ∀ᶠ u' in 𝓝 y₁, AtL χ hm2 hP hs κ τ A (fp cs Φ u')) {a : Fin r} {x' : Vx (P a)} (hx' : x' ∈ lnk χ hm2 hP hs i κ τ 1 a A) (hxx : ph cs i κ τ 1 a x' = x 0)
    (hw1 : ∀ᶠ u' in 𝓝 y₁, (QQ a).QA (lnk χ hm2 hP hs i κ τ 1 a A) (fp cs Φ u' a) x' = w u') (hG1 : ∀ᶠ u' in 𝓝 y₁, 1 + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') + θ u' = G u') (hL0 : L y₁ = 0)
    {y₂ : US P} (h2 : y₂ ∈ N) {A₂ : Finset Cl} (hA2F : A₂ ∈ (PP).F) (hvA2 : vv ∈ A₂) (hA2 : ∀ᶠ u' in 𝓝 y₂, AtL χ hm2 hP hs κ τ A₂ (fp cs Φ u')) (hpos2 : ∀ b, ∀ x' ∈ lnk χ hm2 hP hs i κ τ 1 b A₂, 0 < (QQ b).psi (fp cs Φ y₂ b) x') (hL3 : L y₂ = K * Real.pi) :
    ∀ᶠ u' in 𝓝 y₂, 1 + Complex.I * tt hM χ hm2 hst hP hs κ τ A₂ (fp cs Φ u') + θ u' = G u' + Cn K * w u' := by
  classical
  obtain ⟨ζ, hζ, hζ2⟩ := lift_ex hM χ hm2 hst hP hs hF hW (Φ := Φ)
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  have hO : ∀ u ∈ N, (PP).Off (ζ u) := fun u hu => off_lift hM χ hm2 hst hP hs hF hW hS (hG u hu).reg (hζ2 u).1 (hζ2 u).2.1
  have hvat : ∀ u, ∀ A' B', (PP).At (ζ u) A' B' → vv ∈ A' := fun u A' B' h => by by_contra hn; exact (hζ2 u).1.ne' (h.2.1 _ hn)
  have hAL : ∀ u, ∀ A' B', (PP).At (ζ u) A' B' → AtL χ hm2 hP hs κ τ A' (fp cs Φ u) := fun u A' B' h b => by
    have := (pz_at hM χ hm2 hst hP hs hF hW 1 b (hζ2 u).1 h).2.1
    rwa [(hζ2 u).2.1 b] at this
  have hat : ∀ u' A', A' ∈ (PP).F → vv ∈ A' → AtL χ hm2 hP hs κ τ A' (fp cs Φ u') → ∃ B', (PP).At (ζ u') A' B' := fun u' A' hA hv h => at_of_lnk hM χ hm2 hst hP hs hF hW 1 (hζ2 u').1 hA hv fun c => by rw [(hζ2 u').2.1 c]; exact h c
  have hco : ∀ u' A' B', (PP).At (ζ u') A' B' → ∀ b, ∀ x' ∈ lnk χ hm2 hP hs i κ τ 1 b A', (QQ b).QA (lnk χ hm2 hP hs i κ τ 1 b A') (fp cs Φ u' b) x' = (PP).QA A' (ζ u') (ph cs i κ τ 1 b x') := fun u' A' B' h b x' hx' => by
    rw [← (pz_at hM χ hm2 hst hP hs hF hW 1 b (hζ2 u').1 h).2.2 x' hx', (hζ2 u').2.1 b]
  have reQ : ∀ {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] (P : PM X E) (A : Finset X) (z : E) (a : X), (P.QA A z a).re = P.psi z a := fun P A z a => by unfold PM.QA; simp
  have hps : ∀ u' A' B', (PP).At (ζ u') A' B' → ∀ b, ∀ x' ∈ lnk χ hm2 hP hs i κ τ 1 b A', (PP).psi (ζ u') (ph cs i κ τ 1 b x') = (QQ b).psi (fp cs Φ u' b) x' := fun u' A' B' h b x' hx' => by
    have := congrArg Complex.re (hco u' A' B' h b x' hx'); rw [reQ, reQ] at this; exact this.symm
  have hvS : vv ∈ A.erase (x 0) := Finset.mem_erase.2 ⟨fun h => hx0 h.symm, hvA⟩
  have hSub : ∀ u ∈ N, ∀ A' B', (PP).At (ζ u) A' B' → A.erase (x 0) ⊆ A' := fun u hu A' B' h a₀ ha₀ => by
    by_cases hav : a₀ = vv
    · rw [hav]; exact hvat u A' B' h
    obtain ⟨b, x₁, hx₁, e₁⟩ := lnk_sur hM χ hm2 hst hP hs hF hAF hvA (Finset.mem_of_mem_erase ha₀) hav
    have h3 := hpos u hu b x₁ hx₁ (by rw [e₁]; exact Finset.ne_of_mem_erase ha₀)
    obtain ⟨-, ⟨B₁, h4⟩, -⟩ := pz_at hM χ hm2 hst hP hs hF hW 1 b (hζ2 u).1 h
    rw [(hζ2 u).2.1 b] at h4
    have h5 : x₁ ∈ lnk χ hm2 hP hs i κ τ 1 b A' := by by_contra hn; exact h3.ne' (h4.2.1 _ hn)
    rw [← e₁]
    exact (Finset.mem_filter.1 h5).2
  have hT' : ∀ u ∈ N, ∀ A' B', (PP).At (ζ u) A' B' → (∀ a ∈ A', a ≠ vv → AnalyticAt ℂ (fun u' => qf PP A' B' (ζ u') a) u) ∧ AnalyticAt ℂ (fun u' => qf PP A' B' (ζ u') vv + θ u') u := fun u hu => by
    obtain ⟨hh1, x₀, hx₀, hh2⟩ := hθ u hu
    refine fun A' B' h' => an_all (P := PP) c1 c2 hζ (hO u hu) (v := vv) (hvat u) (θ := θ) hh1 (fun A₁ B₁ h a₀ ha₀ hne => ?_) (fun A₁ B₁ h => ?_) (A' := A') (B' := B') h'
    · obtain ⟨g, g1, g2⟩ := crd hM χ hm2 hst hP hs hF hW (by omega) hS (hG u hu) hx₀ ((PP).lkF h.1).1 (hvat u _ _ h) (hAL u _ _ h) ha₀ hne
      refine ⟨fun u' => g (ξ u'), acomp (by rw [← hx₀]; exact ran hR g1) (hG u hu).an, ?_⟩
      filter_upwards [g2] with u' k1 k2
      exact k1 (hAL u' _ _ k2.choose_spec) _ (hζ2 u').1 (hζ2 u').2.1 k2
    · obtain ⟨g, g1, g2⟩ := hh2 A₁ ((PP).lkF h.1).1 (hvat u _ _ h) (hAL u _ _ h)
      refine ⟨fun u' => 1 + g (ξ u'), analyticAt_const.add (acomp (by rw [← hx₀]; exact ran hR g1) (hG u hu).an), ?_⟩
      filter_upwards [g2] with u' k1 k2
      obtain ⟨B₂, k2⟩ := k2
      rw [(hζ2 u').2.2 _ _ k2, ← k1 (hAL u' _ _ k2)]; ring
  obtain ⟨B₁, hB₁⟩ := hat y₁ A hAF hvA hA1.self_of_nhds
  have hx0A : x 0 ∈ A := by have := (hx 0 (Nat.zero_le _)).2; rw [F0] at this; rw [this]; exact Finset.mem_insert_self _ _
  have key := track (P := PP) c1 c2 hζ hNo hN hO (K := K) (S := A.erase (x 0)) (v := vv) hvS (A := F) (x := x) (c := c) (fun k hk => (hx k hk).1) (fun k hk => (hx k hk).2)
    (fun k hk => FANVM.flp_of_prev hM χ hm2 hst (hfl k hk)) (fun k hk => FANVM.flp_of_next hM χ hm2 hst (hfl k hk)) hC hw hw0 hL hL1 hL2 hSub hwa hGa (fun u hu A' B' h => (hT' u hu A' B' h).1) (fun u hu A' B' h => (hT' u hu A' B' h).2) (fun u => Iff.rfl) h1
    ⟨0, Nat.zero_le _, B₁, by rw [F0]; exact hB₁, by rw [hL0]; simp; positivity, by
      filter_upwards [hA1, hw1, (hζ.tendsto y₁).eventually (PM.near (P := PP) c1 c2 (ζ y₁))] with u' k1 k2 k3
      obtain ⟨B₂, k4⟩ := hat u' A hAF hvA k1
      rw [F0, qf_ind (hO y₁ h1) hB₁ (k3 _ _ k4) (k3 _ _ k4) k4 hx0A, qf_at k4 hx0A, pow_zero, one_mul, ← k2, hco u' _ _ k4 a x' hx', hxx], by
      filter_upwards [hA1, hG1, (hζ.tendsto y₁).eventually (PM.near (P := PP) c1 c2 (ζ y₁))] with u' k1 k2 k3
      obtain ⟨B₂, k4⟩ := hat u' A hAF hvA k1
      rw [F0, qf_ind (hO y₁ h1) hB₁ (k3 _ _ k4) (k3 _ _ k4) k4 hvA, qf_at k4 hvA, (hζ2 u').2.2 _ _ k4, hC0, k2]; simp⟩ y₂ h2
  obtain ⟨k, hk, B₂, hB₂, e1, -, e3⟩ := key
  obtain rfl : k = K := by
    rw [hL3] at e1
    have p0 := Real.pi_pos
    by_contra hne
    have h4 : (k : ℝ) + 1 ≤ K := by exact_mod_cast (lt_of_le_of_ne hk hne)
    have h5 := (abs_le.1 e1).2
    nlinarith
  obtain ⟨B₃, hB₃⟩ := hat y₂ A₂ hA2F hvA2 hA2.self_of_nhds
  have hsub : A₂ ⊆ F k := fun a₀ ha₀ => by
    by_contra hn
    have h4 := hB₂.2.1 _ hn
    by_cases hav : a₀ = vv
    · rw [hav] at h4; exact (hζ2 y₂).1.ne' h4
    obtain ⟨b, x₁, hx₁, e₁⟩ := lnk_sur hM χ hm2 hst hP hs hF hA2F hvA2 ha₀ hav
    rw [← e₁, hps y₂ _ _ hB₃ b x₁ hx₁] at h4
    exact (hpos2 b x₁ hx₁).ne' h4
  have hFe : A₂ = F k := Finset.eq_of_subset_of_card_le hsub (by rw [(PP).cd ((PP).lkF hB₂.1).1, (PP).cd hA2F])
  filter_upwards [e3, hA2, (hζ.tendsto y₂).eventually (PM.near (P := PP) c1 c2 (ζ y₂))] with u' k1 k2 k3
  obtain ⟨B₄, k4⟩ := hat u' A₂ hA2F hvA2 k2
  rw [← k1, ← (hζ2 u').2.2 _ _ k4, ← hFe, qf_ind (hO y₂ h2) (hFe ▸ hB₂) (k3 _ _ k4) (k3 _ _ k4) k4 hvA2, qf_at k4 hvA2]

end Tr

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section One

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

/-- a linear form that is `v l` near a point -/
theorem lin_one {c : B → ℂ} {v₁ : B → ℝ} {l : B} (h : ∀ᶠ v in 𝓝 v₁, ∑ j, c j * ((v j : ℝ) : ℂ) = ((v l : ℝ) : ℂ)) : ∀ j, c j = if j = l then 1 else 0 := by
  classical
  intro j
  have h1 : Continuous fun t : ℝ => v₁ + t • (Pi.single j 1 : B → ℝ) := by fun_prop
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∑ j', c j' * (((v₁ + t • (Pi.single j 1 : B → ℝ)) j' : ℝ) : ℂ) = (((v₁ + t • (Pi.single j 1 : B → ℝ)) l : ℝ) : ℂ) := by
    have := h1.tendsto 0; rw [zero_smul, add_zero] at this
    exact (this.eventually h).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  have h4 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt h4)
  have h5 := h.self_of_nhds
  have e1 : ∑ j', c j' * (((v₁ + t • (Pi.single j 1 : B → ℝ)) j' : ℝ) : ℂ) = ∑ j', c j' * ((v₁ j' : ℝ) : ℂ) + c j * t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]; simp
  rw [e1, h5] at h3
  have e2 : (((v₁ + t • (Pi.single j 1 : B → ℝ)) l : ℝ) : ℂ) = ((v₁ l : ℝ) : ℂ) + (if j = l then 1 else 0) * t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with a b b
    · push_cast; ring
    · exact absurd a.symm b
    · exact absurd b.symm a
    · push_cast; ring
  rw [e2] at h3
  exact mul_right_cancel₀ h4 (add_left_cancel h3)

/-- **THE FLAT COORDINATE OF A NODE** near a point of the belt is the solution that has these values on the belt -/
theorem one_val {Φ : VC cs → VC cs} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {A : Set (Vx B)} {xl : B → ℤ × B} {x : (B → ℝ) → Reg cs} {v₁ : B → ℝ} (hx : ContinuousAt x v₁)
    (hper : ∃ g, ORTHM.IsFramem cs χ m g (x v₁) ∧ ∀ᶠ e' : Reg cs in 𝓝 (x v₁), ∀ w, FlatCo cs χ st m C y A xl (Φ e'.1) w → w = g (vc cs e'.1))
    (hfl : ∀ᶠ v in 𝓝 v₁, FlatCo cs χ st m C y A xl (Φ (x v).1) fun l => ((v l : ℝ) : ℂ)) {F : (B → ℂ) → ℂ} {l : B} (hF : SOLM.IsSolm cs χ m F (vc cs (x v₁).1)) (hFv : ∀ᶠ v in 𝓝 v₁, F (vc cs (x v).1) = ((v l : ℝ) : ℂ)) :
    ∀ᶠ e' : Reg cs in 𝓝 (x v₁), ∀ w, FlatCo cs χ st m C y A xl (Φ e'.1) w → w l = F (vc cs e'.1) := by
  classical
  obtain ⟨g, g1, g2⟩ := hper
  have hvc : Continuous fun e : Reg cs => vc cs e.1 := (vcH cs).continuous.comp continuous_subtype_val
  obtain ⟨c, hc⟩ : ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs (x v₁).1), F z = ∑ i, c i * g z i := SOLM.sol_span cs χ m (CLMAXI.reg_ne _) hF g1.1 g1.2
  have hc' : ∀ᶠ e' : Reg cs in 𝓝 (x v₁), F (vc cs e'.1) = ∑ i, c i * g (vc cs e'.1) i := (hvc.tendsto _).eventually hc
  have h1 : ∀ j, c j = if j = l then 1 else 0 := lin_one (v₁ := v₁) (by
    filter_upwards [hfl, hFv, hx.eventually hc', hx.eventually g2] with v a1 a2 a3 a4
    rw [← a2, a3]
    exact Finset.sum_congr rfl fun j _ => by rw [← a4 _ a1])
  filter_upwards [hc', g2] with e' a1 a2 w hw
  rw [a1, ← a2 w hw, Finset.sum_congr rfl fun j _ => by rw [h1 j]]
  simp

end One

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Mir

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable {Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))} {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} {y' : ∀ a, ℤ × P a → P a →₀ ℝ} {f' : ∀ a, ℤ → F13.parabolic cs (P a)} {A' : ∀ a, Set (Set ((ℤ × P a) × (P a →₀ ℝ)))} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {xl : B → ℤ × B} {j : B}

/-- the vertex of the node `l` in the facet of the hub of the component `a` -/
noncomputable def vh (χ : Bicolouring cs) (m : ℕ) (s' : ∀ c, P c → P c) (i : B) (y' : ∀ a, ℤ × P a → P a →₀ ℝ) (a : Fin r) (l : P a) : Vx (P a) :=
  STARM.vt (pchi χ (P a)) (s' a) m (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) (y' a) l

include hM hst hm2 hP hs in
theorem hub_lst (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) (a : Fin r) : STARM.Lst (FANVM.lnk χ hm2 hP hs i κ τ 1 a A) (vh χ m s' i y' a) := by
  obtain ⟨-, -, h3⟩ := SECTU.hub_fac hM χ hm2 hst hP hs κ τ hF U
  exact STARM.lst_vt (pchi χ (P a)) (hP.irr a) (hs a) (by rw [h3 a]; exact U.fct' a) (ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) (by omega) (hs a) _ _)

include hM hst hm2 hP hs in
/-- the image of the vertex of the node `l` is the vertex of the node `l` of `W` -/
theorem hub_ph (hL : LINKM.LABELS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) (a : Fin r) (l : P a) :
    ph cs i κ τ 1 a (vh χ m s' i y' a l) = cl χ st m (jp χ (bs (χ.colour i)) ∅ l.1) (y (jp χ (bs (χ.colour i)) ∅ l.1)) := by
  have hE : Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) := ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) (by omega) (hs a) _ _
  have hvm : vh χ m s' i y' a l ∈ A' a := ((U.fct' a).vec _).2 ⟨_, hE.1 l, rfl⟩
  have hkp : κ a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l) = jp χ (bs (χ.colour i)) ∅ l.1 := by
    cases hc : χ.colour l.1
    · rw [jp_f (χ := pchi χ (P a)) _ (show (pchi χ (P a)).colour l = false from hc), jp_f (χ := χ) _ hc]
      exact hL.b0 a l hc 0 (Nat.zero_le _)
    · rw [jp_t (χ := pchi χ (P a)) _ (show (pchi χ (P a)).colour l = true from hc), jp_t (χ := χ) _ hc]
      obtain ⟨b1, b2⟩ := hL.b1 a l hc
      cases χ.colour i
      · exact b2 0 (Nat.zero_le _)
      · exact b1
  have h8 : ph cs i κ τ 1 a (vh χ m s' i y' a l) ∈ (A : Set (Vx B)) := by rw [U.star]; exact Or.inr ⟨a, _, hvm, rfl⟩
  obtain ⟨b, hb, h9⟩ := (U.fct.vec _).1 h8
  have h10 : LINKM.pm cs i κ τ 1 a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l, y' a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l)) ∈ cl χ st m b (y b) := by
    rw [← h9]; exact ⟨_, cl_self (hP.irr a) _ (hs a) _ _, rfl⟩
  obtain ⟨n, h11, -⟩ := cl_sl h10
  have h12 : jp χ (bs (χ.colour i)) ∅ l.1 = shk χ st m n b := by rw [← hkp]; exact h11
  rw [h9, h12]; exact (TUBE.vtx_sh hM χ hst U.fct hb n).symm

include hM hst hm2 in
/-- different nodes have different vertices -/
theorem hub_ne (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) {k l : B} (h : cl χ st m (jp χ (bs (χ.colour i)) ∅ k) (y (jp χ (bs (χ.colour i)) ∅ k)) = cl χ st m (jp χ (bs (χ.colour i)) ∅ l) (y (jp χ (bs (χ.colour i)) ∅ l))) : k = l :=
  (STARM.lst_vt χ hM hst U.fct (ODDEND.jp_enu hM χ (by omega) hst _ _)).1 h

include hM hst hm2 hP hs in
/-- the coordinates `ψ` at a point of the belt -/
theorem hub_psi (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) {v : ∀ a, P a → ℝ} (a : Fin r) (hv : v a ∈ Orth (P a)) (l : P a) :
    (QQ a).psi (fp cs Φ (UU (cs := cs) m (χ.colour i) x' v 1) a) (vh χ m s' i y' a l) = v a l := by
  obtain ⟨-, -, h3⟩ := SECTU.hub_fac hM χ hm2 hst hP hs κ τ hF U
  have hE : Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) := ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) (by omega) (hs a) _ _
  have h4 := U.flat a (v a) hv
  have hFc := U.fct' a
  rw [← h3 a] at h4 hFc
  have h5 := ((FANVM.co_iff (hP.irr a) (pchi χ (P a)) hm2 (hs a) hFc hE _ _).1 h4).2 l
  have e1 : fp cs Φ (UU (cs := cs) m (χ.colour i) x' v 1) a = (toVC (pcs cs (P a))).symm (Φ a (x' a (v a, sgc m (χ.colour i))).1) := by
    show (toVC (pcs cs (P a))).symm (Φ a ((vcH (pcs cs (P a))).symm (vc (pcs cs (P a)) (x' a (v a, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1))) = _
    rw [Complex.ofReal_one, one_mul, VTX.symm_vc]
  rw [e1]
  have := congrArg Complex.re h5
  rw [Complex.ofReal_re] at this
  rw [this]; unfold PM.QA; simp; rfl

include hM hst hm2 hP hs in
/-- **THE MIRROR POINT**: a point `y₀` of `U` on the mirror of `α_l`, `l` a node of `P_a`, near which all other positive roots have positive real parts, also after the turn by `ang`, all other coordinates of the hub are positive, and there are good points as near as we like -/
theorem mirror (hEND : UNIT_END) (hKAP : UNIT_KAP) (hmo : Odd m) (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) {R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)} (hR' : ∀ a, IsRealFormm (pcs cs (P a)) (pchi χ (P a)) m (R' a))
    {Hb' : ∀ a, Set (ℤ × P a) → (ℤ × P a → ℂ) → Orb (pcs cs (P a))} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ} {d' : ∀ a, P a → P a → ℝ} (D : ∀ a, BD (pcs cs (P a)) (pchi χ (P a)) (s' a) m (R' a) (Hb' a) (χ.colour i) (ω' a) (q' a) (c' a) (d' a) (x' a)) (a : Fin r) (l : P a) :
    ∃ y₀ : US P, pr (F13.restrictMatrix M (P a)) (simpleRoot l) (y₀ a) = 0 ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ u in 𝓝 y₀, ∀ b', ∀ β ∈ F16.positiveRoots (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ ≤ (pr (F13.restrictMatrix M (P b')) β (u b')).re ∧
        δ ≤ (Complex.exp ((ang χ m i (P b') : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b')) β (u b')).re) ∧
      (∀ᶠ u in 𝓝 y₀, ∀ b' (k : P b'), k.1 ≠ l.1 → 0 < (QQ b').psi (fp cs Φ u b') (vh χ m s' i y' b' k)) ∧
      ∀ O ∈ 𝓝 y₀, ∃ v : ∀ a, P a → ℝ, (∀ b', ∀ᶠ w in 𝓝 (v b'), Good (pcs cs (P b')) (pchi χ (P b')) m (χ.colour i) (ang χ m i (P b')) (q' b') (c' b') (x' b') w) ∧ UU (cs := cs) m (χ.colour i) x' v 1 ∈ O := by
  classical
  have p0 := Real.pi_pos
  have hka : ∀ b, 0 < kap (pchi χ (P b)) m := fun b => by unfold kap; positivity
  have hk0 : 0 < kap χ m := by unfold kap; positivity
  have hkk : ∀ b, kap (pchi χ (P b)) m ≤ kap χ m := fun b => by
    have := hKAP B W M cs hM χ i r P hP b
    have h2 : (((pchi χ (P b)).order : ℕ) : ℝ) ≤ χ.order := by exact_mod_cast this
    unfold kap; have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m); linarith
  have hang : ∀ b, 0 ≤ ang χ m i (P b) ∧ ang χ m i (P b) ≤ if χ.colour i then Real.pi * m / 2 / kap (pchi χ (P b)) m else 0 := fun b => by
    unfold ang; split_ifs
    · have h1 : 1 / kap χ m ≤ 1 / kap (pchi χ (P b)) m := one_div_le_one_div_of_le (hka b) (hkk b)
      have h2 : 0 ≤ 1 / kap χ m := by positivity
      have h3 : 0 ≤ Real.pi * m / 2 := by positivity
      exact ⟨mul_nonneg h3 (by linarith), by rw [div_eq_mul_one_div (Real.pi * m / 2)]; exact mul_le_mul_of_nonneg_left (by linarith) h3⟩
    · exact ⟨le_rfl, le_rfl⟩
  choose r₀ hr₀ hE using fun b => hEND (P b) (F13.parabolic cs (P b)) (F13.restrictMatrix M (P b)) (pcs cs (P b)) (hP.irr b) (pchi χ (P b)) m hmo (s' b) (hs b) (R' b) (Hb' b) (χ.colour i) (ω' b) (q' b) (c' b) (d' b) (x' b) (hR' b) (D b) (χ.colour l.1) (fun _ => 1) (fun _ => one_pos)
  let v₀ : ∀ b, P b → ℝ := fun b k => if k.1 = l.1 then 0 else if χ.colour k.1 = χ.colour l.1 then r₀ b / 2 else 1
  have hv0 : ∀ b k, k.1 = l.1 → v₀ b k = 0 := fun b k h => by simp only [v₀, h, ite_true]
  have hv1 : ∀ b k, k.1 ≠ l.1 → 0 < v₀ b k := fun b k h => by
    simp only [v₀, h, ite_false]; split_ifs
    · exact half_pos (hr₀ b)
    · exact one_pos
  have hv2 : ∀ b k, 0 ≤ v₀ b k := fun b k => by by_cases h : k.1 = l.1; exacts [(hv0 b k h).ge, (hv1 b k h).le]
  have hE' := fun b => hE b (v₀ b) (fun k hk => by
      have h1 : χ.colour k.1 ≠ χ.colour l.1 := hk
      have h2 : k.1 ≠ l.1 := fun h => h1 (by rw [h])
      simp only [v₀, h2, h1, ite_false]) fun k hk => by
      have h1 : χ.colour k.1 = χ.colour l.1 := hk
      refine ⟨hv2 b k, ?_⟩
      simp only [v₀, h1, ite_true]; split_ifs
      · exact hr₀ b
      · exact half_lt_self (hr₀ b)
  choose hG y₀ hy₀ hyv using hE'
  let S : Set (∀ b, P b → ℝ) := {v | ∀ b, v b ∈ Orth (P b)}
  have hSo : IsOpen S := by
    have : S = ⋂ b, (fun v : ∀ b, P b → ℝ => v b) ⁻¹' Orth (P b) := by ext v; simp [S]
    rw [this]; exact isOpen_iInter_of_finite fun b => orth_open.preimage (continuous_apply b)
  haveI hNe : (𝓝[S] v₀).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto (f := fun t : ℝ => fun b (k : P b) => v₀ b k + t) (b := 𝓝[>] (0 : ℝ)) ?_ ?_)
    · have : Continuous fun t : ℝ => fun b (k : P b) => v₀ b k + t := by fun_prop
      have h := this.tendsto 0
      simp only [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht b k
      exact add_pos_of_nonneg_of_pos (hv2 b k) ht
  have hpr : ∀ b, Tendsto (fun v : ∀ b, P b → ℝ => v b) (𝓝[S] v₀) (𝓝[Orth (P b)] (v₀ b)) := fun b =>
    tendsto_nhdsWithin_iff.2 ⟨((continuous_apply b).tendsto v₀).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with v hv; exact hv b⟩
  have hlim : Tendsto (fun v => UU (cs := cs) m (χ.colour i) x' v 1) (𝓝[S] v₀) (𝓝 y₀) := tendsto_pi_nhds.2 fun b => by
    have := (hy₀ b).comp (hpr b)
    refine this.congr fun v => ?_
    show vc _ (x' b (v b, sgc m (χ.colour i))).1 = vc _ (x' b (v b, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1
    rw [Complex.ofReal_one, one_mul]
  have hGe : ∀ᶠ v in 𝓝[S] v₀, ∀ b, Good (pcs cs (P b)) (pchi χ (P b)) m (χ.colour i) (ang χ m i (P b)) (q' b) (c' b) (x' b) (v b) := eventually_all.2 fun b =>
    ((hpr b).eventually (hG b)).mono fun v h => h _ (hang b).1 (hang b).2
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sr1 : ∀ b (k : P b), k.1 ≠ l.1 → 0 < (pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b)).re := fun b k h => (hyv b k).2 (hv1 b k h)
  have sr0 : ∀ b (k : P b), k.1 = l.1 → pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b) = 0 := fun b k h => (hyv b k).1 (hv0 b k h)
  have sr2 : ∀ b (k : P b), k.1 ≠ l.1 → 0 < (Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b)).re := fun b k h => by
    have t1 : Tendsto (fun v => Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (UU (cs := cs) m (χ.colour i) x' v 1 b)) (𝓝[S] v₀) (𝓝 (Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b))) :=
      ((show Continuous fun u : US P => Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (u b) from continuous_const.mul ((pr (F13.restrictMatrix M (P b)) (simpleRoot k)).continuous.comp (continuous_apply b))).tendsto y₀).comp hlim
    have t2 : ∀ᶠ v in 𝓝[S] v₀, 0 ≤ (Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (UU (cs := cs) m (χ.colour i) x' v 1 b)).re ∧
        |(Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (UU (cs := cs) m (χ.colour i) x' v 1 b)).im| ≤ KK m * (Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (UU (cs := cs) m (χ.colour i) x' v 1 b)).re := by
      filter_upwards [hGe] with v hv
      have h1 := ((hv b).2 1 i1).2.1 k
      rw [map_smul, smul_eq_mul] at h1
      exact ⟨h1.1.le, h1.2⟩
    have l1 := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp t1) (t2.mono fun v h => h.1)
    have l2 := le_of_tendsto_of_tendsto ((Complex.continuous_im.abs.tendsto _).comp t1) (((continuous_const (y := KK m)).mul Complex.continuous_re).tendsto _ |>.comp t1) (t2.mono fun v h => h.2)
    refine lt_of_le_of_ne l1 fun h0 => ?_
    have h0' := h0.symm
    replace l2 : |(Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b)).im| ≤ KK m * (Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b)).re := l2
    rw [h0', mul_zero] at l2
    have h3 : Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b) = 0 := Complex.ext h0' (abs_nonpos_iff.1 l2)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Complex.exp_ne_zero _ h4
    · have := sr1 b k h; rw [h4] at this; exact lt_irrefl _ this
  have key : ∀ (w : Fin r → ℂ), (∀ b (k : P b), k.1 ≠ l.1 → 0 < (w b * pr (F13.restrictMatrix M (P b)) (simpleRoot k) (y₀ b)).re) → ∀ b', ∀ β ∈ F16.positiveRoots (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → 0 < (w b' * pr (F13.restrictMatrix M (P b')) β (y₀ b')).re := by
    intro w hw b' β hβ hne
    rw [pr_re]
    by_cases hb : b' = a
    · subst hb
      refine other_pos hβ (hne rfl) (fun k hk => hw _ k fun h => hk (Subtype.ext h)) ?_
      rw [sr0 _ l rfl]; simp
    · refine pos_PR (pcs cs (P b')) (pr_iff.1 hβ) fun k => hw _ k fun h => ?_
      exact Set.disjoint_left.1 (hP.disj b' a hb) k.2 (by rw [h]; exact l.2)
  have k1 := key (fun _ => 1) fun b k h => by rw [one_mul]; exact sr1 b k h
  have k2 := key (fun b => Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I)) sr2
  simp only [one_mul] at k1
  refine ⟨y₀, sr0 a l rfl, ?_, ?_, ?_⟩
  · obtain ⟨δ, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b', ∀ β ∈ PR (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ < (pr (F13.restrictMatrix M (P b')) β (y₀ b')).re ∧ δ < (Complex.exp ((ang χ m i (P b') : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b')) β (y₀ b')).re := by
      have : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ b', ∀ β ∈ PR (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ < (pr (F13.restrictMatrix M (P b')) β (y₀ b')).re ∧ δ < (Complex.exp ((ang χ m i (P b') : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b')) β (y₀ b')).re := by
        refine eventually_all.2 fun b' => (Filter.eventually_all_finset _).2 fun β hβ => ?_
        by_cases hne : ∀ h : b' = a, β ≠ simpleRoot (h ▸ l)
        · have a1 := k1 b' β (pr_iff.2 hβ) hne
          have a2 := k2 b' β (pr_iff.2 hβ) hne
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds a1), nhdsWithin_le_nhds (Iio_mem_nhds a2)] with δ b1 b2 _
          exact ⟨b1, b2⟩
        · exact Eventually.of_forall fun δ h => absurd h hne
      obtain ⟨δ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨δ, h2, h1⟩
    refine ⟨δ, h1, eventually_all.2 fun b' => ?_⟩
    have : ∀ᶠ u in 𝓝 y₀, ∀ β ∈ PR (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ ≤ (pr (F13.restrictMatrix M (P b')) β (u b')).re ∧ δ ≤ (Complex.exp ((ang χ m i (P b') : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b')) β (u b')).re := by
      refine (Filter.eventually_all_finset _).2 fun β hβ => ?_
      by_cases hne : ∀ h : b' = a, β ≠ simpleRoot (h ▸ l)
      · obtain ⟨a1, a2⟩ := h2 b' β hβ hne
        have c0 : Continuous fun u : US P => pr (F13.restrictMatrix M (P b')) β (u b') := (pr (F13.restrictMatrix M (P b')) β).continuous.comp (continuous_apply b')
        filter_upwards [(Complex.continuous_re.comp c0).tendsto y₀ |>.eventually (lt_mem_nhds a1), (Complex.continuous_re.comp (continuous_const.mul c0)).tendsto y₀ |>.eventually (lt_mem_nhds a2)] with u b1 b2 _
        exact ⟨le_of_lt b1, le_of_lt b2⟩
      · exact Eventually.of_forall fun δ h => absurd h hne
    filter_upwards [this] with u hu β hβ hne
    exact hu β (pr_iff.1 hβ) hne
  · refine eventually_all.2 fun b' => eventually_all.2 fun k => ?_
    by_cases hk : k.1 = l.1
    · exact Eventually.of_forall fun u h => absurd hk h
    have c0 : Continuous fun u : US P => (QQ b').psi (fp cs Φ u b') (vh χ m s' i y' b' k) := ((crd_all (hP.irr b') (pchi χ (P b')) hm2 (hs b')).1 _).comp ((continuous_apply b').comp (fp_cont hP))
    have t1 := (c0.tendsto y₀).comp hlim
    have t2 : Tendsto (fun v : ∀ b, P b → ℝ => v b' k) (𝓝[S] v₀) (𝓝 (v₀ b' k)) := (((continuous_apply k).comp (continuous_apply b')).tendsto v₀).mono_left nhdsWithin_le_nhds
    have e : (QQ b').psi (fp cs Φ y₀ b') (vh χ m s' i y' b' k) = v₀ b' k := tendsto_nhds_unique t1 (t2.congr' (by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hub_psi hM χ hm2 hst hP hs κ τ hF U b' (hv b') k).symm))
    filter_upwards [(c0.tendsto y₀).eventually (lt_mem_nhds (show 0 < (QQ b').psi (fp cs Φ y₀ b') (vh χ m s' i y' b' k) by rw [e]; exact hv1 b' k hk))] with u h _
    exact h
  · intro O hO
    obtain ⟨v, h1, h2, h3⟩ := ((hlim.eventually hO).and ((eventually_eventually_nhdsWithin.2 hGe).and self_mem_nhdsWithin)).exists
    refine ⟨v, fun b' => ?_, h1⟩
    have hh2 : ∀ b, ∀ᶠ w : ∀ a, P a → ℝ in 𝓝 v, Good (pcs cs (P b)) (pchi χ (P b)) m (χ.colour i) (ang χ m i (P b)) (q' b) (c' b) (x' b) (w b) := by
      rw [hSo.nhdsWithin_eq h3] at h2; exact eventually_all.1 h2
    have c1 : Continuous fun w : P b' → ℝ => Function.update v b' w := continuous_const.update b' continuous_id
    have c2 := c1.tendsto (v b')
    rw [Function.update_eq_self] at c2
    filter_upwards [c2.eventually (hh2 b')] with w hw
    have := hw; rwa [Function.update_self] at this

end Mir

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Cpx

theorem pol {w : ℂ} {R L : ℝ} (hR : 0 ≤ R) (h : w = (R : ℂ) * Complex.exp (L * Complex.I)) : w = ‖w‖ * Complex.exp (L * Complex.I) := by
  have : ‖w‖ = R := by rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]
  rw [this]; exact h

theorem arg_pol {c : ℂ} : c = (‖c‖ : ℂ) * Complex.exp (((Real.pi / 2 + Complex.arg (-Complex.I * c) : ℝ) : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * c)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at h
  have e : Complex.exp (((Real.pi / 2 + Complex.arg (-Complex.I * c) : ℝ) : ℂ) * Complex.I) = Complex.I * Complex.exp ((Complex.arg (-Complex.I * c) : ℂ) * Complex.I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  rw [e, mul_left_comm, h]; linear_combination c * Complex.I_sq

/-- the argument of the power of the root form times a factor near `1` -/
theorem polw {c r : ℂ} {V : ℝ} (hV : 0 < V) (n : ℕ) : c ^ n * r * V = ((‖c‖ ^ n * ‖r‖ * V : ℝ) : ℂ) * Complex.exp (((n * (Real.pi / 2 + Complex.arg (-Complex.I * c)) + Complex.arg r : ℝ) : ℂ) * Complex.I) := by
  have h1 := arg_pol (c := c)
  have h2 := Complex.norm_mul_exp_arg_mul_I r
  have e : Complex.exp (((n * (Real.pi / 2 + Complex.arg (-Complex.I * c)) + Complex.arg r : ℝ) : ℂ) * Complex.I) = Complex.exp (((Real.pi / 2 + Complex.arg (-Complex.I * c) : ℝ) : ℂ) * Complex.I) ^ n * Complex.exp ((Complex.arg r : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]
  conv_lhs => rw [h1, ← h2]
  push_cast; ring

theorem arg_near : ∀ᶠ z : ℂ in 𝓝 1, z ∈ Complex.slitPlane ∧ |Complex.arg z| < Real.pi / 4 := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  have h2 : ContinuousAt (fun z : ℂ => |Complex.arg z|) 1 := (Complex.continuousAt_arg h1).abs
  have h3 : |Complex.arg 1| < Real.pi / 4 := by rw [Complex.arg_one, abs_zero]; positivity
  exact Filter.Eventually.and (Complex.isOpen_slitPlane.mem_nhds h1) (h2.eventually (gt_mem_nhds h3))

end Cpx

section Reg

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {r : ℕ} {P : Fin r → Set B}

theorem ac_wC (g : W) (x : B → ℂ) : ac cs g x = wC cs g x := CLHREAL.wa_eq cs g x

/-- the root form of a node of a component, on `U` -/
noncomputable def alU (M : CoxeterMatrix B) (P : Fin r → Set B) (a : Fin r) (l : P a) : US P →L[ℂ] ℂ := (pr (F13.restrictMatrix M (P a)) (simpleRoot l)).comp (ContinuousLinearMap.proj a)

theorem alU_ap (a : Fin r) (l : P a) (u : US P) : alU M P a l u = pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a) := rfl

theorem alU_s (a : Fin r) (l : P a) (u : US P) : alU M P a l (sU cs a l u) = -alU M P a l u := by
  rw [alU_ap, alU_ap]; unfold sU; rw [Function.update_self, ac_wC, pr_sj_self]

theorem sU_cont (a : Fin r) (l : P a) : Continuous (sU cs a l : US P → US P) := by
  rw [show (sU cs a l : US P → US P) = gU (Function.update 1 a ((pcs cs (P a)).simple l)) from funext fun u => (gU_simple a l u).symm]
  exact gU_cont _

theorem sU_fix (a : Fin r) (l : P a) {u : US P} (h : alU M P a l u = 0) : sU cs a l u = u := by
  unfold sU
  rw [ac_wC, CLENDS.wC_simple]
  have : CLENDS.al (F13.restrictMatrix M (P a)) l (u a) = 0 := h
  rw [this]; simp

theorem sU_inv (a : Fin r) (l : P a) (u : US P) : sU cs a l (sU cs a l u) = u := by
  unfold sU
  rw [Function.update_self, Function.update_idem, ac_wC, ac_wC, CLHREAL.wC_sj, Function.update_eq_self]

theorem alU_e (a : Fin r) (l : P a) {u : US P} (h : alU M P a l u ≠ 0) (cs : CoxeterSystem M W) : alU M P a l (Pi.single a (cv (simpleRoot l))) = 1 := by
  rw [alU_ap, Pi.single_eq_same]
  have h1 := pr_sj_self (pcs cs (P a)) l (u a)
  rw [CLENDS.wC_simple, map_sub, map_smul, smul_eq_mul] at h1
  have h2 : CLENDS.al (F13.restrictMatrix M (P a)) l (u a) = pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a) := rfl
  rw [h2] at h1
  rw [alU_ap] at h
  have h3 : 2 * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a) * (pr (F13.restrictMatrix M (P a)) (simpleRoot l) (cv (simpleRoot l)) - 1) = 0 := by linear_combination (-1 : ℂ) * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd ((mul_eq_zero.1 h4).resolve_left two_ne_zero) h
  · exact sub_eq_zero.1 h4

/-- **THE REGION AT THE MIRROR POINT AND THE ARGUMENT FUNCTION**, at the scale `1`. `v'` is the factor of `q'_l = α_l^(m+1) v'`; `y₁ ∈ O'` a point of the tube with `Im α_l` in the sector, `V > 0` the value `w(y₁)` -/
theorem region {m : ℕ} (ho : Odd m) (a : Fin r) (l : P a) {y₀ : US P} (h0 : alU M P a l y₀ = 0) {δ : ℝ} (hδ : 0 < δ)
    (hroot : ∀ᶠ u in 𝓝 y₀, ∀ b', ∀ β ∈ F16.positiveRoots (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ ≤ (pr (F13.restrictMatrix M (P b')) β (u b')).re)
    {v' : (P a → ℂ) → ℂ} (hva : AnalyticOnNhd ℂ v' (TL (pcs cs (P a)) l)) (hvs : ∀ z ∈ TL (pcs cs (P a)) l, v' (ac (pcs cs (P a)) ((pcs cs (P a)).simple l) z) = v' z) (hv0 : ∀ z ∈ TL (pcs cs (P a)) l, pr (F13.restrictMatrix M (P a)) (simpleRoot l) z = 0 → v' z ≠ 0)
    {Pr : US P → Prop} (hPr : ∀ᶠ u in 𝓝 y₀, Pr u) {K : ℝ} (hK : 0 ≤ K) :
    ∃ O' ∈ 𝓝 y₀, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ ∀ y₁ ∈ O', y₁ ∈ TU M P → |(alU M P a l y₁).im| ≤ K * (alU M P a l y₁).re → ∀ (k : ℂ) (V : ℝ), 0 < V → k * (alU M P a l y₁ ^ (m + 1) * v' (y₁ a)) = V →
      ∃ (N : Set (US P)) (L : US P → ℝ), IsOpen N ∧ (∃ ctr, StarConvex ℝ ctr N) ∧ Bornology.IsBounded N ∧ y₁ ∈ N ∧ sU cs a l y₁ ∈ N ∧ N ⊆ OmU cs a l ∧ (∀ u ∈ N, Pr u) ∧ (∀ u ∈ N, u a ∈ TL (pcs cs (P a)) l) ∧
        (∀ u ∈ N, -(τ * |(alU M P a l u / alU M P a l y₁).re|) < (alU M P a l u / alU M P a l y₁).im) ∧ ContinuousOn L N ∧ L y₁ = 0 ∧ L (sU cs a l y₁) = (m + 1 : ℕ) * Real.pi ∧
        ∀ u ∈ N, -(Real.pi / 2) < L u ∧ L u < (m + 1 : ℕ) * Real.pi + Real.pi / 2 ∧ k * (alU M P a l u ^ (m + 1) * v' (u a)) ≠ 0 ∧ AnalyticAt ℂ (fun u : US P => k * (alU M P a l u ^ (m + 1) * v' (u a))) u ∧
          k * (alU M P a l u ^ (m + 1) * v' (u a)) = ‖k * (alU M P a l u ^ (m + 1) * v' (u a))‖ * Complex.exp (L u * Complex.I) := by
  classical
  have p0 := Real.pi_pos
  set α := alU M P a l with hα
  let δ₀ : ℝ := Real.pi / (8 * ((m : ℝ) + 1))
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ0 : 0 < δ₀ := by positivity
  have hδm : ((m : ℝ) + 1) * δ₀ = Real.pi / 8 := by simp only [δ₀]; field_simp
  have hδ1 : δ₀ < Real.pi / 2 := by
    have : δ₀ ≤ ((m : ℝ) + 1) * δ₀ := le_mul_of_one_le_left hδ0.le (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    linarith
  have ht : 0 < Real.tan δ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hδ0 hδ1
  let τ : ℝ := min (min (Real.tan δ₀) (1 / 2)) (1 / (2 * (K + 1)))
  have hτ : 0 < τ := lt_min (lt_min ht (by norm_num)) (by positivity)
  have hτ1 : τ ≤ Real.tan δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hτK : τ * K < 1 := by
    have h1 : τ * K ≤ 1 / (2 * (K + 1)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK
    have h2 : 1 / (2 * (K + 1)) * K < 1 := by rw [one_div, inv_mul_lt_iff₀ (by positivity)]; linarith
    linarith
  have hTL : ∀ u : US P, (∀ b', ∀ β ∈ F16.positiveRoots (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ ≤ (pr (F13.restrictMatrix M (P b')) β (u b')).re) → u a ∈ TL (pcs cs (P a)) l := fun u h β hβ hne =>
    lt_of_lt_of_le hδ (h a β hβ fun _ => hne)
  have y0T := hTL y₀ hroot.self_of_nhds
  have hvy : v' (y₀ a) ≠ 0 := hv0 _ y0T h0
  have cva : ContinuousAt (fun u : US P => v' (u a)) y₀ := (hva _ y0T).continuousAt.comp (f := fun u : US P => u a) (continuous_apply a).continuousAt
  have hrat : ∀ᶠ q : US P × US P in 𝓝 y₀ ×ˢ 𝓝 y₀, v' (q.1 a) / v' (q.2 a) ∈ Complex.slitPlane ∧ |Complex.arg (v' (q.1 a) / v' (q.2 a))| < Real.pi / 4 := by
    have t1 : Tendsto (fun q : US P × US P => v' (q.1 a) / v' (q.2 a)) (𝓝 y₀ ×ˢ 𝓝 y₀) (𝓝 (v' (y₀ a) / v' (y₀ a))) := (cva.tendsto.comp tendsto_fst).div (cva.tendsto.comp tendsto_snd) hvy
    rw [div_self hvy] at t1
    exact t1.eventually arg_near
  obtain ⟨p₁, hp₁, p₂, hp₂, hrat⟩ := eventually_prod_iff.1 hrat
  have hsc : Tendsto (sU cs a l) (𝓝 y₀) (𝓝 y₀) := by have := (sU_cont (cs := cs) a l).tendsto y₀; rwa [sU_fix a l h0] at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hroot.and hPr).and (hp₁.and (cva.eventually_ne hvy)))
  have hb0 : Metric.ball y₀ ρ ∈ 𝓝 y₀ := Metric.ball_mem_nhds _ hρ
  refine ⟨Metric.ball y₀ ρ ∩ {u | sU cs a l u ∈ Metric.ball y₀ ρ} ∩ {u | p₂ u}, inter_mem (inter_mem hb0 (hsc.eventually hb0)) hp₂, τ, hτ, hτ2, ?_⟩
  rintro y₁ ⟨⟨hy1, hy2⟩, hy3⟩ hyT hyK k V hV hkV
  have hA : 0 < (α y₁).re := hyT a l
  have hA0 : α y₁ ≠ 0 := fun h => by rw [h] at hA; exact lt_irrefl _ hA
  let N : Set (US P) := {u | u ∈ Metric.ball y₀ ρ ∧ -(τ * |(α u / α y₁).re|) < (α u / α y₁).im}
  obtain ⟨n1, ⟨ctr, n2⟩, n3, n4⟩ := nreg α (alU_e a l hA0 cs) h0 hρ hτ hy1 hy2 hA0 (alU_s a l y₁) (N := N) rfl
  have hk0 : k ≠ 0 := fun h => by rw [h, zero_mul] at hkV; exact hV.ne' (by exact_mod_cast hkV.symm)
  have hNb : ∀ u ∈ N, u a ∈ TL (pcs cs (P a)) l := fun u hu => hTL u (hball u hu.1).1.1
  have hsl : ∀ u ∈ N, -Complex.I * (α u / α y₁) ∈ Complex.slitPlane ∧ |Complex.arg (-Complex.I * (α u / α y₁))| < Real.pi / 2 + δ₀ := fun u hu =>
    arg_bd hδ0 hδ1 (lt_of_le_of_lt (neg_le_neg (mul_le_mul_of_nonneg_right hτ1 (abs_nonneg _))) hu.2)
  have hr' : ∀ u ∈ N, _ := fun u hu => hrat (hball u hu.1).2.1 hy3
  have hv1 : v' (y₁ a) ≠ 0 := (hball y₁ hy1).2.2
  have hval : ∀ u ∈ N, k * (α u ^ (m + 1) * v' (u a)) = (α u / α y₁) ^ (m + 1) * (v' (u a) / v' (y₁ a)) * V := fun u hu => by
    rw [← hkV, div_pow]; field_simp
  let L : US P → ℝ := fun u => ((m + 1 : ℕ) : ℝ) * (Real.pi / 2 + Complex.arg (-Complex.I * (α u / α y₁))) + Complex.arg (v' (u a) / v' (y₁ a))
  have hmc : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  refine ⟨N, L, n1, ⟨ctr, n2⟩, Metric.isBounded_ball.subset fun u hu => hu.1, n3, n4, fun u hu => ⟨fun b' β hβ hne => lt_of_lt_of_le hδ ((hball u hu.1).1.1 b' β hβ hne), ray_out hA hyK hτ hτK hu.2⟩, fun u hu => (hball u hu.1).1.2, hNb, fun u hu => hu.2, ?_, ?_, ?_, fun u hu => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (fun u => Complex.arg (-Complex.I * (α u / α y₁))) u := (Complex.continuousAt_arg (hsl u hu).1).comp (f := fun u => -Complex.I * (α u / α y₁)) (continuous_const.mul (α.continuous.div_const _)).continuousAt
    have c2 : ContinuousAt (fun u : US P => v' (u a) / v' (y₁ a)) u := ((hva _ (hNb u hu)).continuousAt.comp (f := fun u : US P => u a) (continuous_apply a).continuousAt).div_const _
    have c3 : ContinuousAt (fun u : US P => Complex.arg (v' (u a) / v' (y₁ a))) u := ContinuousAt.comp (g := Complex.arg) (f := fun u : US P => v' (u a) / v' (y₁ a)) (Complex.continuousAt_arg (hr' u hu).1) c2
    exact (continuousAt_const.mul (continuousAt_const.add c1)).add c3
  · show ((m + 1 : ℕ) : ℝ) * (Real.pi / 2 + Complex.arg (-Complex.I * (α y₁ / α y₁))) + Complex.arg (v' (y₁ a) / v' (y₁ a)) = 0
    rw [div_self hA0, div_self hv1, mul_one, Complex.arg_neg_I, Complex.arg_one]; ring
  · show ((m + 1 : ℕ) : ℝ) * (Real.pi / 2 + Complex.arg (-Complex.I * (α (sU cs a l y₁) / α y₁))) + Complex.arg (v' (sU cs a l y₁ a) / v' (y₁ a)) = _
    have e1 : v' (sU cs a l y₁ a) = v' (y₁ a) := by unfold sU; rw [Function.update_self]; exact hvs _ (hNb y₁ n3)
    rw [e1, alU_s, neg_div, div_self hA0, div_self hv1, Complex.arg_one, show -Complex.I * -1 = Complex.I by ring, Complex.arg_I]; ring
  · have h1 := (abs_lt.1 (hsl u hu).2).1
    have h2 := (abs_lt.1 (hr' u hu).2).1
    have h3 : ((m : ℝ) + 1) * -δ₀ < ((m : ℝ) + 1) * (Real.pi / 2 + Complex.arg (-Complex.I * (α u / α y₁))) := mul_lt_mul_of_pos_left (by linarith) hm0
    show _ < ((m + 1 : ℕ) : ℝ) * _ + _
    rw [hmc]; linarith
  · have h1 := (abs_lt.1 (hsl u hu).2).2
    have h2 := (abs_lt.1 (hr' u hu).2).2
    have h3 : ((m : ℝ) + 1) * (Real.pi / 2 + Complex.arg (-Complex.I * (α u / α y₁))) < ((m : ℝ) + 1) * (Real.pi + δ₀) := mul_lt_mul_of_pos_left (by linarith) hm0
    show ((m + 1 : ℕ) : ℝ) * _ + _ < _
    rw [hmc]; linarith
  · have h1 : α u ≠ 0 := fun h => by have := hu.2; rw [h] at this; simp at this
    exact mul_ne_zero hk0 (mul_ne_zero (pow_ne_zero _ h1) (hball u hu.1).2.2)
  · have c1 : AnalyticAt ℂ (fun u : US P => v' (u a)) u := AnalyticAt.comp (g := v') (f := fun u : US P => u a) (hva _ (hNb u hu)) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) a).analyticAt u)
    exact analyticAt_const.mul (((α.analyticAt u).pow _).mul c1)
  · refine pol (R := ‖α u / α y₁‖ ^ (m + 1) * ‖v' (u a) / v' (y₁ a)‖ * V) (by positivity) ?_
    rw [hval u hu]
    exact polw hV (m + 1)

end Reg

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

theorem small_ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} (hS : Bornology.IsBounded S) {O : Set E} (hO : O ∈ 𝓝 (0 : E)) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ S, (t : ℂ) • u ∈ O := by
  obtain ⟨C, hC, h1⟩ := hS.exists_pos_norm_le
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 hO
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / C from div_pos hε hC)] with t ht u hu
  refine h2 (mem_ball_zero_iff.2 ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  calc t * ‖u‖ ≤ t * C := mul_le_mul_of_nonneg_left (h1 u hu) ht.1.le
    _ < ε / C * C := mul_lt_mul_of_pos_right ht.2 hC
    _ = ε := div_mul_cancel₀ _ hC.ne'

/-- quotients of two numbers near two others -/
theorem ratio_near {A B X Y : ℂ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hB : B ≠ 0) (hX : ‖X - A‖ ≤ ε * ‖A‖) (hY : ‖Y - B‖ ≤ ε * ‖B‖) : Y ≠ 0 ∧ ‖X / Y - A / B‖ ≤ 4 * ε * ‖A / B‖ := by
  have hB' : 0 < ‖B‖ := norm_pos_iff.2 hB
  have h2 : ‖B‖ / 2 ≤ ‖Y‖ := by
    have := norm_sub_norm_le B Y; rw [norm_sub_rev] at this
    have := mul_le_mul_of_nonneg_right h1 hB'.le; linarith
  have hY0 : 0 < ‖Y‖ := by linarith
  have hY1 : Y ≠ 0 := norm_pos_iff.1 hY0
  refine ⟨hY1, ?_⟩
  have e : X / Y - A / B = ((X - A) * B - A * (Y - B)) / (Y * B) := by field_simp; ring
  rw [e, norm_div, norm_mul, norm_div, div_le_iff₀ (mul_pos hY0 hB')]
  have h3 : ‖(X - A) * B - A * (Y - B)‖ ≤ 2 * ε * (‖A‖ * ‖B‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul_of_nonneg_right hX hB'.le
    have a2 := mul_le_mul_of_nonneg_left hY (norm_nonneg A)
    linarith
  refine h3.trans ?_
  have : 4 * ε * (‖A‖ / ‖B‖) * (‖Y‖ * ‖B‖) = 4 * ε * ‖A‖ * ‖Y‖ := by field_simp
  rw [this]
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * ε * ‖A‖ by positivity)
  linarith

/-- two logarithms with the same value at one point -/
theorem log_eq {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x = g x) (he : ∀ᶠ y in 𝓝 x, Complex.exp (f y) = Complex.exp (g y)) : ∀ᶠ y in 𝓝 x, f y = g y := by
  have h1 : ContinuousAt (fun y => ‖f y - g y‖) x := (hf.sub hg).norm
  have h2 : ‖f x - g x‖ < 2 * Real.pi := by rw [h, sub_self, norm_zero]; positivity
  filter_upwards [he, h1.eventually (gt_mem_nhds h2)] with y a b
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 a
  have e : f y - g y = (n : ℂ) * (2 * Real.pi * Complex.I) := by rw [hn]; ring
  have e2 : ‖f y - g y‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
  rw [e2] at b
  have h3 : |(n : ℝ)| < 1 := by have := Real.pi_pos; by_contra hc; push Not at hc; nlinarith
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h4] at e; simp only [Int.cast_zero, zero_mul] at e; exact sub_eq_zero.1 e

section Dil

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- the period map at a positive multiple of a regular point -/
theorem hol_dil (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ : VC cs ≃ₜ VC cs} (h : EXTENDM.IsHolForm cs χ st m Φ) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∃ T : ℝ, 0 < T ∧ (toVC cs).symm (Φ ((vcH cs).symm ((t : ℂ) • z))) = T • (toVC cs).symm (Φ ((vcH cs).symm z)) := by
  obtain ⟨Φ', h1, h2, -, -⟩ := EXTENDM.restr h
  obtain ⟨e, he⟩ := TAUG.reg_ex (cs := cs) hz
  have h3 := EXTENDM.dil χ hM hm2 hst h2 e (Real.log t)
  refine ⟨Real.exp (EXTENDM.ka χ m * Real.log t), Real.exp_pos _, ?_⟩
  have h4 : ∀ e : Reg cs, ENDN.TT Φ' 1 e = (toVC cs).symm (Φ e.1) := fun e => by
    show (toVC cs).symm ((1 : W) • Φ' e : Reg cs).1 = _
    rw [one_smul, h1]
  rw [h4, h4] at h3
  have e1 : (vcH cs).symm z = e.1 := by rw [← he]; exact (vcH cs).symm_apply_apply e.1
  have e2 : (vcH cs).symm ((t : ℂ) • z) = (EXTENDM.ex ((Real.log t : ℝ) : ℂ) e).1 := by
    rw [Homeomorph.symm_apply_eq]
    have := EXTENDM.ex_rv ((Real.log t : ℝ) : ℂ) e
    rw [← Complex.ofReal_exp, Real.exp_log ht] at this
    show _ = vc cs _
    rw [← he]; exact this.symm
  rw [e1, e2]; exact h3

end Dil

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Ends

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

local notation "PP" => MP hM χ hm2 hst

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable {Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))} {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} {y' : ∀ a, ℤ × P a → P a →₀ ℝ} {f' : ∀ a, ℤ → F13.parabolic cs (P a)} {A' : ∀ a, Set (Set ((ℤ × P a) × (P a →₀ ℝ)))} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {xl : B → ℤ × B} {j : B}

variable {R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)}

theorem sgc_strip (m : ℕ) (b : Bool) : sgc m b ∈ Strip m := by
  have hh : ∀ k ≤ m, centre m k ∈ Strip m := fun k hk => by
    show |(centre m k).im| < _
    have h2 : (centre m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
    have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
    have p0 := Real.pi_pos
    rw [h2, abs_lt]; constructor <;> nlinarith
  exact hh _ (by split_ifs <;> omega)

/-- the phase of the coordinate of the node `l`: `ph · FamS(v, σ)_l = v_l` -/
noncomputable def phs (χ : Bicolouring cs) (m : ℕ) (b : Bool) (l : B) : ℂ := if χ.colour l = true then Complex.exp (-sgc m b) else 1

theorem phs_fam (b : Bool) (a : Fin r) (l : P a) (v : P a → ℝ) : phs χ m b l.1 * FamS (pchi χ (P a)) (v, sgc m b) l = ((v l : ℝ) : ℂ) := by
  unfold phs ODDPLAN.FamS
  by_cases h : χ.colour l.1 = true
  · have h' : (pchi χ (P a)).colour l = true := h
    simp only [h, h', ite_true]; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · have h' : ¬ (pchi χ (P a)).colour l = true := h
    rw [if_neg h, if_neg h', one_mul]

include hM hst hm2 hP hs in
/-- **THE START**: near a good point of the belt the coordinate of the node `l` is `ph c'_l q'_l` -/
theorem start_co (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) (hS : Small cs χ m st s' R' Φ)
    {Hb' : ∀ a, Set (ℤ × P a) → (ℤ × P a → ℂ) → Orb (pcs cs (P a))} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ} {d' : ∀ a, P a → P a → ℝ} (D : ∀ a, BD (pcs cs (P a)) (pchi χ (P a)) (s' a) m (R' a) (Hb' a) (χ.colour i) (ω' a) (q' a) (c' a) (d' a) (x' a))
    {v : ∀ a, P a → ℝ} (a : Fin r) (l : P a) {φ : ℝ} (hG : ∀ᶠ w in 𝓝 (v a), Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) φ (q' a) (c' a) (x' a) w) :
    ∀ᶠ u' in 𝓝 (UU (cs := cs) m (χ.colour i) x' v 1), AtL χ hm2 hP hs κ τ A (fp cs Φ u') →
      (QQ a).QA (FANVM.lnk χ hm2 hP hs i κ τ 1 a A) (fp cs Φ u' a) (vh χ m s' i y' a l) = phs χ m (χ.colour i) l.1 * ((c' a l : ℂ) * q' a l (u' a)) := by
  obtain ⟨-, -, h3⟩ := SECTU.hub_fac hM χ hm2 hst hP hs κ τ hF U
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hO : v a ∈ Orth (P a) := hG.self_of_nhds.1
  have hE : Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) := ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) (by omega) (hs a) _ _
  have hFc := U.fct' a
  have hfl := U.flat a
  rw [← h3 a] at hFc hfl
  have e1 : UU (cs := cs) m (χ.colour i) x' v 1 a = vc (pcs cs (P a)) (x' a (v a, sgc m (χ.colour i))).1 := by
    show vc _ (x' a (v a, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1 = _; rw [Complex.ofReal_one, one_mul]
  have hx : ContinuousAt (fun w => x' a (w, sgc m (χ.colour i))) (v a) := by
    have h1 : ContinuousAt (x' a) (v a, sgc m (χ.colour i)) := (D a).lift.1.continuousAt ((orth_open.prod (strip_open m)).mem_nhds ⟨hO, sgc_strip m _⟩)
    exact ContinuousAt.comp (g := x' a) (f := fun w : P a → ℝ => (w, sgc m (χ.colour i))) h1 (by fun_prop)
  have hT : (vc (pcs cs (P a)) (x' a (v a, sgc m (χ.colour i))).1) ∈ tube (F13.restrictMatrix M (P a)) := fun k => by
    have := ((hG.self_of_nhds.2 1 i1).1 k).1; rwa [Complex.ofReal_one, one_mul] at this
  obtain ⟨g, g1, -, g3⟩ := hS.perR a (x' a (v a, sgc m (χ.colour i))) _ _ _ _ _ hFc hE ⟨_, hfl (v a) hO⟩
  have key := one_val (cs := pcs cs (P a)) (χ := pchi χ (P a)) (m := m) (st := s' a) (Φ := Φ a) (x := fun w => x' a (w, sgc m (χ.colour i))) (v₁ := v a) hx ⟨g, g1, g3⟩ (by
      filter_upwards [orth_open.mem_nhds hO] with w hw; exact hfl w hw) (F := fun z => phs χ m (χ.colour i) l.1 * ((c' a l : ℂ) * q' a l z)) (l := l) (by
      have := HREALM.sol_sum (cs := pcs cs (P a)) (χ := pchi χ (P a)) (m := m) (Finset.univ : Finset (Fin 1)) (G := fun _ => q' a l) (fun _ => ((D a).edge.1 l).1 _ hT) fun _ => phs χ m (χ.colour i) l.1 * (c' a l : ℂ)
      simpa [mul_assoc] using this) (by
      filter_upwards [hG] with w hw
      have := (hw.2 1 i1).2.2 l
      rw [Complex.ofReal_one, one_mul] at this
      show phs χ m (χ.colour i) l.1 * ((c' a l : ℂ) * q' a l _) = _
      rw [this, phs_fam])
  have h4 := CLRFUNIQ.vc_nhds (pcs cs (P a)) _ key
  rw [← e1] at h4
  have hreg : URg cs (UU (cs := cs) m (χ.colour i) x' v 1) := SECTU.uu_reg m _ x' v 1
  filter_upwards [((continuous_apply a).tendsto _).eventually h4, urg_open.mem_nhds hreg] with u' k1 k2 k3
  obtain ⟨e', he'⟩ := TAUG.reg_ex (cs := pcs cs (P a)) (z := u' a) (k2 a)
  have e2 : (toVC (pcs cs (P a))).symm (Φ a e'.1) = fp cs Φ u' a := by
    unfold fp; rw [← he']; congr 2; exact ((vcH (pcs cs (P a))).symm_apply_apply e'.1).symm
  have := k1 e' he' _ ((FANVM.co_iff (hP.irr a) (pchi χ (P a)) hm2 (hs a) hFc hE _ _).2 ⟨by rw [e2]; exact k3 a, fun k => by rw [e2]⟩)
  rw [he'] at this; exact this

include hM hst hm2 hP hs in
/-- **THE END**: the facet `s A`, `s` the reflection of the node `l` of `P_a`, near the point `s y` -/
theorem end_co (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) (hS : Small cs χ m st s' R' Φ) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a)) (a : Fin r) (l : P a) :
    WF cs (cs.simple l.1) A ∈ (PP).F ∧ vt χ st m i 1 ∈ WF cs (cs.simple l.1) A ∧ (∀ᶠ u' in 𝓝 (sU cs a l (UU (cs := cs) m (χ.colour i) x' v 1)), AtL χ hm2 hP hs κ τ (WF cs (cs.simple l.1) A) (fp cs Φ u')) ∧
      (∀ b, ∀ x₁ ∈ FANVM.lnk χ hm2 hP hs i κ τ 1 b (WF cs (cs.simple l.1) A), 0 < (QQ b).psi (fp cs Φ (sU cs a l (UU (cs := cs) m (χ.colour i) x' v 1)) b) x₁) ∧
      ∀ u', tt hM χ hm2 hst hP hs κ τ (WF cs (cs.simple l.1) A) (fp cs Φ (sU cs a l u')) = tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') := by
  classical
  obtain ⟨a1, a2, a3⟩ := SECTU.hub_fac hM χ hm2 hst hP hs κ τ hF U
  have hli : l.1 ≠ i := fun h => (hP.cover l.1).2 ⟨a, l.2⟩ (Finset.mem_singleton.2 h)
  have hwJ : cs.simple l.1 ∈ F16.parabolic cs {j | j ≠ i} := Subgroup.subset_closure ⟨l.1, hli, rfl⟩
  have hfix : ρ cs (cs.simple l.1) (TWM.fundW M i) = TWM.fundW M i := (LINKM.fix_om hM χ i _).2 hwJ
  have hu := pts_simple (cs := cs) hP a l
  have hw : (1 : W) * cs.simple l.1 * 1⁻¹ = cs.simple l.1 := by group
  have h1 := SECTU.hub_near hM χ hm2 hst hP hs κ τ hF U hv
  refine ⟨FANVM.WF_F hm2 hM χ hst _ a1, ?_, ?_, ?_, fun u' => ?_⟩
  · have := FANVM.vt_n χ (st := st) (m := m) hfix 1
    rw [hw] at this; rw [← this]; exact Finset.mem_image_of_mem _ a2
  · have t1 : Tendsto (sU cs a l) (𝓝 (sU cs a l (UU (cs := cs) m (χ.colour i) x' v 1))) (𝓝 (UU (cs := cs) m (χ.colour i) x' v 1)) := by
      have := (sU_cont (cs := cs) a l).tendsto (sU cs a l (UU (cs := cs) m (χ.colour i) x' v 1)); rwa [sU_inv] at this
    filter_upwards [t1.eventually h1] with u' hu'
    have := atl_W χ hm2 hP hs hS hfix hu _ hu'
    rwa [gU_simple, sU_inv] at this
  · intro b x₁ hx₁
    have e := FANVM.lnk_n χ hm2 hP hs hfix hu (κ := κ) (τ := τ) 1 b A
    rw [hw] at e
    rw [e] at hx₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨B', hB⟩ := h1.self_of_nhds b
    rw [← gU_simple, fp_gU χ hS, ((STARM.tr_W (hP.irr b) (pchi χ (P b)) hm2 (hs b) _ hB).2.1 x₂ hx₂).1]
    obtain ⟨k, rfl⟩ := ((hub_lst hM χ hm2 hst hP hs κ τ hF U b).2 x₂).1 hx₂
    rw [hub_psi hM χ hm2 hst hP hs κ τ hF U b (hv b) k]; exact hv b k
  · have k5 := FANVM.tA_n hM χ hm2 hst hP hs hfix hu (κ := κ) (τ := τ) 1 A (fp cs Φ u')
    rw [hw, ← funext (fp_gU χ hS _ u'), gU_simple] at k5
    exact k5

end Ends

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLX

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

def UNIT_XIO : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ ξ, IsSec cs z p ξ →
  ∀ᶠ u in 𝓝 (0 : US P), (∀ a, u a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) ∧ Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) • u a ∈ SecA (F13.restrictMatrix M (P a)) (KK m)) →
    ∀ᶠ u' in 𝓝 u, ξ u' ∈ tube M ∧ ∀ a, ∀ l : P a, (c l.1 : ℂ) * q l.1 (ξ u') = (c' a l : ℂ) * q' a l (u' a)

theorem unitProof_XIO : UNIT_XIO := by
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ
  have hm1 : 1 ≤ m := hm.pos
  set K : ℝ := KK m + 1 with hKd
  have hK : 0 < K := by have := KK_pos m; linarith
  obtain ⟨k, k0, hfr⟩ := D.frame
  have hCi : C.im = if χ.colour i then -(Real.pi * m / 2) else 0 := by
    rw [D.hC, Complex.add_im, Complex.ofReal_im, zero_add]; exact ctr_im' _
  have p0 := Real.pi_pos
  have hCa : |C.im| ≤ Real.pi * m / 2 := by
    rw [hCi]; split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have hang : ∀ a, ang χ m i (P a) = C.im / kap χ m - C.im / kap (pchi χ (P a)) m := fun a => by
    unfold ang; rw [hCi]; split_ifs <;> ring
  obtain ⟨μ, m0, m1, m2, m3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ μ * (1 + K) < 1 ∧ μ * (1 + k) < k := by
    refine ⟨min (1 / (2 * (1 + K))) (k / (2 * (1 + k))), lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
    · refine (min_le_left _ _).trans_lt ?_
      rw [div_lt_one (by positivity)]; linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have ht : ∀ a, 0 < t₀ a := fun a => (D.dat.loc a).pos
  have hl0 : lam χ m C ≠ 0 := VROT.lam_ne _
  have hli : lam χ m (-C) * lam χ m C = 1 := by unfold VROT.lam; rw [← Complex.exp_add]; ring_nf; simp
  have c0 : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have w0 : Tendsto (fun u => lam χ m (-C) • ξ u) (𝓝 0) (𝓝 (cv (ω i))) := by
    have := c0.const_smul (lam χ m (-C))
    rwa [D.hz, smul_smul, hli, one_smul] at this
  have e1 := w0.eventually (eventually_all.2 fun a => (D.dat.loc a).ratio' (ε := t₀ a * μ / 2) (by have := ht a; positivity))
  have e2 := c0.eventually hfr
  have e3 := hξ.an.eventually_analyticAt
  have e4 : ∀ᶠ u in 𝓝 (0 : US P), 0 < (pr M (simpleRoot i) (ξ u)).re := by
    have h1 : 0 < (pr M (simpleRoot i) z).re := by
      rw [D.hz, map_smul, VEDGE.om_val D.bd.wt i, ite_eq_left rfl, smul_eq_mul, mul_one, lam_polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos (Real.exp_pos _) (KK_ang (ang_le hM χ hCa)).1
    exact ((Complex.continuous_re.comp (pr M (simpleRoot i)).continuous).continuousAt.tendsto.comp c0).eventually (lt_mem_nhds h1)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and hξ.sec))))
  have hA : ∀ u ∈ Metric.ball (0 : US P) δ, ∀ a (l : P a), ‖(t₀ a : ℂ) * pr M (simpleRoot l.1) (lam χ m (-C) • ξ u) - (lam (pchi χ (P a)) m C)⁻¹ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ ≤ μ * ‖(lam (pchi χ (P a)) m C)⁻¹ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ := fun u hu a l => by
    obtain ⟨h1, -, -, -, h5⟩ := hδ u hu
    have h6 := h5 a
    rw [D.hp] at h6
    have h7 : pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a) = lam (pchi χ (P a)) m C * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a (lam χ m (-C) • ξ u)) := by
      rw [← h6]; unfold VROT.turn; rw [map_smul, smul_eq_mul]
    rw [h7, inv_mul_cancel_left₀ (VROT.lam_ne _)]
    exact pert (ht a) m0 m1 (h1 a l)
  let F : (Σ a, P a) × Bool × Bool → US P → ℝ := fun n u =>
    K * ((if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1)).re + (if n.2.2 then 1 else -1) * ((if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1)).im
  have Fc : ∀ n, Continuous (F n) := fun n => by
    have h1 : Continuous fun u : US P => (if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1) := continuous_const.mul ((pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2)).continuous.comp (continuous_apply _))
    exact (continuous_const.mul (Complex.continuous_re.comp h1)).add (continuous_const.mul (Complex.continuous_im.comp h1))
  have Fl : ∀ n (s s' : ℝ) (u u' : US P), F n (s • u + s' • u') = s * F n u + s' * F n u' := fun n s s' u u' => by
    have h1 : pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) ((s • u + s' • u') n.1.1) = (s : ℂ) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1) + (s' : ℂ) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u' n.1.1) := by
      have h2 : (s • u + s' • u') n.1.1 = (s : ℂ) • u n.1.1 + (s' : ℂ) • u' n.1.1 := by funext j; simp
      rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [F]; rw [h1, mul_add, mul_left_comm, mul_left_comm _ (s' : ℂ), Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]; ring
  let G : Set (US P) := {u | ∀ n, 0 < F n u}
  have Go : IsOpen G := by
    have : G = ⋂ n, {u | 0 < F n u} := by ext u; simp [G]
    rw [this]; exact isOpen_iInter_of_finite fun n => isOpen_lt continuous_const (Fc n)
  have Gc : Convex ℝ G := fun u hu u' hu' s s' h0 h0' h1 n => by
    rw [Fl]
    rcases h0.eq_or_lt with h2 | h2
    · have : s' = 1 := by linarith
      rw [← h2, this, zero_mul, zero_add, one_mul]; exact hu' n
    · exact add_pos_of_pos_of_nonneg (mul_pos h2 (hu n)) (mul_nonneg h0' (hu' n).le)
  have Gi : ∀ u, u ∈ G ↔ ∀ a (l : P a) (b : Bool), 0 < ((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re ∧
      |((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).im| < K * ((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re := fun u => by
    constructor
    · intro h a l b
      have h1 := h ⟨⟨a, l⟩, b, true⟩
      have h2 := h ⟨⟨a, l⟩, b, false⟩
      simp only [F, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at h1 h2
      refine ⟨(mul_pos_iff_of_pos_left hK).1 (by linarith), abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · rintro h ⟨⟨a, l⟩, b, s⟩
      obtain ⟨h1, h2⟩ := h a l b
      obtain ⟨h3, h4⟩ := abs_lt.1 h2
      cases s
      · simp only [F, Bool.false_eq_true, ite_false, neg_one_mul]; linarith
      · simp only [F, ite_true, one_mul]; linarith
  have hT : ∀ u ∈ G ∩ Metric.ball 0 δ, ξ u ∈ tube M := fun u hu j => by
    by_cases hj : j = i
    · subst hj; exact (hδ u hu.2).2.2.2.1
    · obtain ⟨a, ha⟩ := (hP.cover j).1 (by simpa using hj)
      have h1 := hA u hu.2 a ⟨j, ha⟩
      obtain ⟨h2, h3⟩ := (Gi u).1 hu.1 a ⟨j, ha⟩ true
      simp only [ite_true] at h2 h3
      set β := pr (F13.restrictMatrix M (P a)) (simpleRoot (⟨j, ha⟩ : P a)) (u a)
      set r₁ := Real.exp (C.re / kap (pchi χ (P a)) m) with hr₁
      set r₂ := Real.exp (C.re / kap χ m) with hr₂
      have r1 : 0 < r₁ := Real.exp_pos _
      have r2 : 0 < r₂ := Real.exp_pos _
      have h4 : Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * β = (r₁ : ℂ) * (Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I) * ((lam (pchi χ (P a)) m C)⁻¹ * β)) := by
        rw [lam_polar, hang, Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_inv]
        have : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r1.ne'
        rw [← hr₁]; field_simp
      rw [h4, Complex.re_ofReal_mul] at h2 h3
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos r1] at h3
      have h5 := pert_re (v := Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I)) (ht a) hK (Complex.norm_exp_ofReal_mul_I _) m2 m0 h1 ((mul_pos_iff_of_pos_left r1).1 h2) (lt_of_mul_lt_mul_left (by linarith) r1.le)
      have h6 : pr M (simpleRoot j) (ξ u) = (r₂ : ℂ) * (Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I) * pr M (simpleRoot j) (lam χ m (-C) • ξ u)) := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, ← lam_polar, ← mul_assoc, mul_comm (lam χ m C), hli, one_mul]
      show 0 < (pr M (simpleRoot j) (ξ u)).re
      rw [h6, Complex.re_ofReal_mul]; exact mul_pos r2 h5
  have hT' : ∀ u ∈ G, ∀ a, u a ∈ tube (F13.restrictMatrix M (P a)) := fun u hu a l => by
    have := ((Gi u).1 hu a l false).1
    simpa using this
  let y : US P := fun a => lam (pchi χ (P a)) m C • cv (VEDGE.rh (ω' a))
  have yv : ∀ a (l : P a) (s : ℝ), pr (F13.restrictMatrix M (P a)) (simpleRoot l) (((s : ℂ) • y) a) = (s : ℂ) * lam (pchi χ (P a)) m C := fun a l s => by
    show pr _ _ ((s : ℂ) • lam (pchi χ (P a)) m C • cv (VEDGE.rh (ω' a))) = _
    have h1 : pr (F13.restrictMatrix M (P a)) (simpleRoot l) (cv (VEDGE.rh (ω' a))) = 1 := by
      rw [CLHREAL.pr_cv, VEDGE.rh_val (D.bd' a).wt l, Complex.ofReal_one]
    rw [map_smul, map_smul, h1]; simp
  have yG : ∀ s : ℝ, 0 < s → (s : ℂ) • y ∈ G := fun s hs => (Gi _).2 fun a l b => by
    rw [yv, lam_polar]
    set r₁ := Real.exp (C.re / kap (pchi χ (P a)) m)
    have r1 : 0 < r₁ := Real.exp_pos _
    obtain ⟨θ, h1, h2⟩ : ∃ θ : ℝ, |θ| ≤ Real.pi * m / (2 * ((m : ℝ) + 1)) ∧ (if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * ((s : ℂ) * ((r₁ : ℂ) * Complex.exp (((C.im / kap (pchi χ (P a)) m : ℝ) : ℂ) * Complex.I))) = ((s * r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      cases b
      · exact ⟨_, ang_le (hP.irr a) (pchi χ (P a)) hCa, by simp only [Bool.false_eq_true, ite_false, one_mul]; push_cast; ring⟩
      · refine ⟨_, ang_le hM χ hCa, ?_⟩
        simp only [ite_true]
        rw [hang, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        have := Complex.exp_ne_zero (((C.im / kap (pchi χ (P a)) m : ℝ) : ℂ) * Complex.I)
        rw [Complex.ofReal_mul]; field_simp
    obtain ⟨h3, h4⟩ := KK_ang h1
    rw [h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos (mul_pos hs r1)]
    refine ⟨mul_pos (mul_pos hs r1) h3, ?_⟩
    rw [mul_left_comm]; exact mul_lt_mul_of_pos_left (by rw [hKd]; linarith) (mul_pos hs r1)
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ (s : ℂ) • y ∈ Metric.ball (0 : US P) δ := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ) • y) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => (s : ℂ) • y) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • y)) := (by fun_prop : Continuous fun s : ℝ => (s : ℂ) • y).tendsto 0
      rw [Complex.ofReal_zero, zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := ((h1.eventually (Metric.ball_mem_nhds _ δ0)).and self_mem_nhdsWithin).exists
    exact ⟨s, h3, h2⟩
  have hN : IsOpen (G ∩ Metric.ball 0 δ) := Go.inter Metric.isOpen_ball
  have hy : (s : ℂ) • y ∈ G ∩ Metric.ball 0 δ := ⟨yG s s0, hs⟩
  have hnear : ∀ᶠ u in 𝓝 ((s : ℂ) • y), ∀ a (l : P a), (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a) := by
    have h1 : ContinuousAt ξ ((s : ℂ) • y) := (hδ _ hs).2.2.1.continuousAt
    have h2 : ∀ j, j ≠ i → 0 < (pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).re ∧ |(pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).im| < k * (pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).re := fun j hj => by
      obtain ⟨a, ha⟩ := (hP.cover j).1 (by simpa using hj)
      have h3 := hA _ hs a ⟨j, ha⟩
      rw [yv, mul_comm (s : ℂ), inv_mul_cancel_left₀ (VROT.lam_ne _)] at h3
      exact pert_sec (ht a) k0 s0 m3 m1 m0 h3
    have h4 : ∀ᶠ u in 𝓝 ((s : ℂ) • y), ∀ j, j ≠ i → 0 < (pr M (simpleRoot j) (lam χ m (-C) • ξ u)).re ∧ |(pr M (simpleRoot j) (lam χ m (-C) • ξ u)).im| < k * (pr M (simpleRoot j) (lam χ m (-C) • ξ u)).re := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun u h => absurd hj h
      · have h5 : ContinuousAt (fun u => pr M (simpleRoot j) (lam χ m (-C) • ξ u)) ((s : ℂ) • y) := ((pr M (simpleRoot j)).continuous.comp (continuous_const_smul (lam χ m (-C)))).continuousAt.comp h1
        have h6 := (Complex.continuous_re.continuousAt.comp h5)
        have h7 := (Complex.continuous_im.continuousAt.comp h5).abs
        filter_upwards [h6.eventually (lt_mem_nhds (h2 j hj).1), h7.eventually_lt (h6.const_mul k) (h2 j hj).2] with u a1 a2 _
        exact ⟨a1, a2⟩
    filter_upwards [h4, Metric.isOpen_ball.mem_nhds hs] with u h5 h6 a l
    obtain ⟨-, h7, -, -, h8⟩ := hδ u h6
    have h9 := ((h7 fun j hj => ⟨(h5 j hj).1, (h5 j hj).2.le⟩).2 a).2 l
    rwa [h8 a] at h9
  have key : ∀ u ∈ G ∩ Metric.ball 0 δ, ∀ a (l : P a), (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a) := fun u hu a l => by
    have a1 : AnalyticOnNhd ℂ (fun u : US P => (c l.1 : ℂ) * q l.1 (ξ u)) (G ∩ Metric.ball 0 δ) := fun u hu =>
      analyticAt_const.mul ((((D.bd.edge.1 l.1).1 _ (hT u hu)).1).comp (hδ u hu.2).2.2.1)
    have a2 : AnalyticOnNhd ℂ (fun u : US P => (c' a l : ℂ) * q' a l (u a)) (G ∩ Metric.ball 0 δ) := fun u hu =>
      analyticAt_const.mul (AnalyticAt.comp (g := q' a l) (f := fun u : US P => u a) ((((D.bd' a).edge.1 l).1 _ (hT' u hu.1 a)).1) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun a : Fin r => P a → ℂ) a).analyticAt u))
    exact a1.eqOn_of_preconnected_of_eventuallyEq a2 (Gc.inter (convex_ball _ _)).isPreconnected hy (hnear.mono fun u h => h a l) hu
  filter_upwards [Metric.ball_mem_nhds (0 : US P) δ0] with u hu h
  have hG : u ∈ G := (Gi u).2 fun a l b => by
    have hst : ∀ {w : ℂ}, 0 < w.re ∧ |w.im| ≤ KK m * w.re → 0 < w.re ∧ |w.im| < K * w.re := fun h => ⟨h.1, by rw [hKd]; nlinarith [h.1, h.2]⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false, one_mul]; exact hst ((h a).1 l)
    · have := (h a).2 l
      rw [map_smul, smul_eq_mul] at this
      simp only [ite_true]; exact hst this
  filter_upwards [(Go.inter Metric.isOpen_ball).mem_nhds ⟨hG, hu⟩] with u' hu'
  exact ⟨hT u' hu', key u' hu'⟩

end WALLX

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

theorem num_id {m : ℕ} (ho : Odd m) {bi bl : Bool} (h : bl ≠ bi) : Complex.exp (-ctr m bi) * (Complex.I * (NUMM.ep m : ℂ)) + (if bl = true then Complex.exp (-sgc m bi) else 1) = 0 := by
  have h1 := NUMM.I_pow ho
  have h2 : (NUMM.ep m : ℂ) * NUMM.ep m = 1 := by exact_mod_cast NUMM.ep_sq m
  cases bi <;> cases bl
  · exact absurd rfl h
  · have e1 : -sgc m false = (m : ℂ) * (-(Real.pi / 2 : ℂ) * Complex.I) := by
      unfold sgc ODDPLAN.centre; simp only [Bool.false_eq_true, ite_false]; push_cast; ring
    have e2 : ctr m false = 0 := by unfold ctr; simp
    rw [e1, e2, neg_zero, Complex.exp_zero, one_mul, Complex.exp_nat_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, ho.neg_pow, h1]
    simp only [ite_true]; ring
  · have e1 : -ctr m true = (m : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) := by
      unfold ctr ODDPLAN.centre; simp only [ite_true]; push_cast; ring
    rw [e1, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I, h1]
    simp only [Bool.false_eq_true, ite_false]; linear_combination (Complex.I ^ 2) * h2 + Complex.I_sq
  · exact absurd rfl h

section OmL

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {r : ℕ} {P : Fin r → Set B}

theorem prU_smul (b : Fin r) (β : P b →₀ ℝ) (t : ℂ) (u : US P) : pr (F13.restrictMatrix M (P b)) β ((t • u) b) = t * pr (F13.restrictMatrix M (P b)) β (u b) := by
  show pr _ β (t • u b) = _; rw [map_smul, smul_eq_mul]

theorem omU_reg {a : Fin r} {l : P a} {u : US P} (h : u ∈ OmU cs a l) : URg cs u := by
  obtain ⟨h1, h2⟩ := h
  have pos : ∀ c, ∀ b ∈ F16.positiveRoots (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (u c) ≠ 0 := fun c b hb h0 => by
    by_cases hc : ∀ h : c = a, b ≠ simpleRoot (h ▸ l)
    · have := h1 c b hb hc; rw [h0] at this; exact lt_irrefl _ this
    · push Not at hc
      obtain ⟨rfl, rfl⟩ := hc
      rcases h2 with h2 | h2
      · exact h2 (by rw [show pr (F13.restrictMatrix M (P c)) (simpleRoot l) (u c) = 0 from h0]; rfl)
      · rw [show pr (F13.restrictMatrix M (P c)) (simpleRoot l) (u c) = 0 from h0] at h2; exact lt_irrefl _ h2
  intro c b hb h0
  have hb' := (CLSOL.mem_RR _).1 hb
  rcases (F73.Bridge.root_nonneg_or_nonpos (pcs cs (P c)) hb').1 with h | h
  · exact pos c b (pr_iff.2 ((mem_PR _).2 ⟨hb', h⟩)) h0
  · refine pos c (-b) (pr_iff.2 ((mem_PR _).2 ⟨?_, fun j => ?_⟩)) (by rw [CLHREAL.pr_neg, h0, neg_zero])
    · obtain ⟨w, j, e⟩ := hb'
      exact ⟨w * (pcs cs (P c)).simple j, j, by rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg, e]⟩
    · have := h j; simpa using this

theorem omU_smul {a : Fin r} {l : P a} {u : US P} (h : u ∈ OmU cs a l) {t : ℝ} (ht : 0 < t) : (t : ℂ) • u ∈ OmU cs a l := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun c b hb hc => ?_, ?_⟩
  · rw [prU_smul, Complex.re_ofReal_mul]; exact mul_pos ht (h1 c b hb hc)
  · rw [prU_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact h2.imp (fun h => mul_ne_zero ht.ne' h) fun h => mul_pos ht h

theorem sU_smul (a : Fin r) (l : P a) (t : ℂ) (u : US P) : sU cs a l (t • u) = t • sU cs a l u := by
  rw [← gU_simple, ← gU_simple]
  funext c
  show ac _ _ (t • u c) = t • ac _ _ (u c)
  rw [ac_wC, ac_wC, map_smul]

end OmL

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (WallF Vx Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC sj_PR pr_sum pos_PR simple_PR pr_sj_self)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the scaling law of a solution on the tube: `q(T z) = T^κ q(z)` for `T > 0` -/
theorem q_scale {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (hk : 0 < kap χ m)
    {q : (B → ℂ) → ℂ} (hq : ∀ z ∈ tube M, SOLM.IsSolm cs χ m q z) {T : ℝ} (hT : 0 < T) {z : B → ℂ} (hz : z ∈ tube M) :
    q ((T : ℂ) • z) = ((Real.exp (Real.log T * kap χ m) : ℝ) : ℂ) * q z := by
  have h5 : q (VROT.lam χ m ((Real.log T * kap χ m : ℝ) : ℂ) • z) = Complex.exp ((Real.log T * kap χ m : ℝ) : ℂ) * q z := by
    refine VROT.hom_arc (cs := cs) (χ := χ) (m := m) hq fun s' hs' k' => ?_
    have e' : Complex.exp ((s' : ℂ) * (((Real.log T * kap χ m : ℝ) : ℂ) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2))) = ((Real.exp (s' * ((Real.log T * kap χ m) / kap χ m)) : ℝ) : ℂ) := by unfold kap; push_cast; rfl
    rw [e', map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos (Real.exp_pos _) (hz k')
  rw [lam_real, mul_div_assoc, div_self hk.ne', mul_one, Real.exp_log hT, ← Complex.ofReal_exp] at h5
  exact h5

/-- **(WALL)** from the inputs END, KAP, CNT, CHN, XIT and the open form of XI -/
theorem wall_of (hEND : UNIT_END) (hKAP : UNIT_KAP) (hCNT : UNIT_CNT) (hCHN : UNIT_CHN) (hXIT : UNIT_XIT) (hXI : WALLX.UNIT_XIO) : UNIT_WALL := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ h₀ hh₀ hG0 a l O hO
  have hm1 : 1 ≤ m := hm.pos
  have hR := H.real
  have p0 := Real.pi_pos
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hli : l.1 ≠ i := fun h => (hP.cover l.1).2 ⟨a, l.2⟩ (Finset.mem_singleton.2 h)
  have hwJ : cs.simple l.1 ∈ F16.parabolic cs {j | j ≠ i} := Subgroup.subset_closure ⟨l.1, hli, rfl⟩
  obtain ⟨a1, a2, a3⟩ := SECTU.hub_fac hM χ hm2 hst hP hs κ τ hF U
  obtain ⟨v', hva, hvs, hvm, hvq, -⟩ := hCNT (P a) (F13.parabolic cs (P a)) (F13.restrictMatrix M (P a)) (pcs cs (P a)) (hP.irr a) (pchi χ (P a)) m hm (ω' a) (D.bd' a).wt (q' a) (D.bd' a).edge (d' a) (D.bd' a).turn l
  obtain ⟨vW, hVa, hVs, -, hVq, hVi⟩ := hCNT B W M cs hM χ m hm ω D.bd.wt q D.bd.edge d D.bd.turn l.1
  obtain ⟨Hi, hHa, hHs, hHq⟩ := hVi i (Ne.symm hli)
  obtain ⟨rh, hrh, hX⟩ := hXIT B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ a l
  have hXI' := hXI B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ
  obtain ⟨y₀, hy0, ⟨δ, hδ, hro⟩, hps, hgo⟩ := mirror hM χ hm2 hst hP hs κ τ hEND hKAP hm hF U hS.real D.bd' a l
  obtain ⟨O', hO', τ₀, hτ, hτ2, hreg⟩ := region (cs := cs) hm a l hy0 hδ (hro.mono fun u h b' β hβ hne => (h b' β hβ hne).1) hva hvs hvm
    (Pr := fun u => (∀ b', ∀ β ∈ F16.positiveRoots (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ ≤ (Complex.exp ((ang χ m i (P b') : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b')) β (u b')).re) ∧
      ∀ b' (k : P b'), k.1 ≠ l.1 → 0 < (MP (hP.irr b') (pchi χ (P b')) hm2 (hs b')).psi (fp cs Φ u b') (vh χ m s' i y' b' k)) ((hro.mono fun u h b' β hβ hne => (h b' β hβ hne).2).and hps) (KK_pos m).le
  obtain ⟨v, hGv, hvO⟩ := hgo O' hO'
  have hGd := fun b => (hGv b).self_of_nhds
  set y₁ : US P := UU (cs := cs) m (χ.colour i) x' v 1 with hy₁
  have hyT : y₁ ∈ TU M P := fun b k => (((hGd b).2 1 i1).1 k).1
  set k : ℂ := phs χ m (χ.colour i) l.1 * (c' a l : ℂ) with hk
  have hkV : k * (alU M P a l y₁ ^ (m + 1) * v' (y₁ a)) = ((v a l : ℝ) : ℂ) := by
    rw [alU_ap, ← hvq (y₁ a) (hyT a), hk, mul_assoc]
    have h1 := ((hGd a).2 1 i1).2.2 l
    rw [show q' a l (y₁ a) = q' a l (vc (pcs cs (P a)) (x' a (v a, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1) from rfl, h1, Complex.ofReal_one, one_mul, phs_fam]
  obtain ⟨N₁, L₁, n1, ⟨ctr0, n2⟩, n3, n4, n5, n6, n7, n8, n9, nL, nL0, nL1, n10⟩ := hreg y₁ hvO hyT (((hGd a).2 1 i1).1 l).2 k (v a l) ((hGd a).1 l) hkV
  obtain ⟨OG, hOG, hG0⟩ := hG0
  have hct : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have hDn := (gd_near χ hm1 hLo hξ hP).and ((show ∀ᶠ u in 𝓝 (0 : US P), u ∈ O from hO).and (hh₀.and (hXI'.and (equi_near hM χ hm1 hLo hξ hwJ (pts_simple (cs := cs) hP a l)))))
  obtain ⟨D', hD, hDo, hD0⟩ := eventually_nhds_iff.1 hDn
  have hD1 := fun u hu => (hD u hu).1
  have hstr : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * sgc m (χ.colour i) ∈ Strip m := fun s hs' => by
    show |((s : ℂ) * sgc m (χ.colour i)).im| < _
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hs'.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs'.2) (sgc_strip m _)
  have hseg : ContinuousOn (fun s : ℝ => UU (cs := cs) m (χ.colour i) x' v s) (Set.Icc (0 : ℝ) 1) := continuousOn_pi.2 fun b => by
    have h1 : ContinuousOn (x' b) (Orth (P b) ×ˢ Strip m) := (D.bd' b).lift.1
    have h2 : ContinuousOn (fun s : ℝ => x' b (v b, (s : ℂ) * sgc m (χ.colour i))) (Set.Icc (0 : ℝ) 1) := h1.comp (Continuous.continuousOn (by fun_prop)) fun s hs' => ⟨(hGd b).1, hstr s hs'⟩
    exact ((vcH (pcs cs (P b))).continuous.comp continuous_subtype_val).comp_continuousOn h2
  have hSb : Bornology.IsBounded (N₁ ∪ (fun s : ℝ => UU (cs := cs) m (χ.colour i) x' v s) '' Set.Icc (0 : ℝ) 1) := n3.union (isCompact_Icc.image_of_continuousOn hseg).isBounded
  obtain ⟨t₁, ht₁, hX⟩ := hX N₁ δ n3 hδ (fun u hu b' β hβ hne => (n7 u hu).1 b' β hβ hne) (τ₀ / 64) (by positivity)
  obtain ⟨T, ⟨⟨hT1, hT2⟩, hT3⟩, hT0⟩ := (((small_ev hSb (hDo.mem_nhds hD0)).and (small_ev hSb hOG)).and (nhdsWithin_le_nhds (Iio_mem_nhds ht₁))).and self_mem_nhdsWithin |>.exists
  have hT0 : 0 < T := hT0
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT0.ne'
  have hka0 : ∀ b, 0 < kap (pchi χ (P b)) m := fun b => by unfold kap; positivity
  let vT : ∀ b, P b → ℝ := fun b => Real.exp (Real.log T * kap (pchi χ (P b)) m) • v b
  have hUU : ∀ s ∈ Set.Icc (0 : ℝ) 1, UU (cs := cs) m (χ.colour i) x' vT s = (T : ℂ) • UU (cs := cs) m (χ.colour i) x' v s := fun s hs' => by
    funext b
    have h1 := lift_scale (hP.irr b) hm1 (D.bd' b).wt (D.bd' b).edge (D.bd' b).pos (D.bd' b).lift (D.bd' b).real (Real.log T * kap (pchi χ (P b)) m) (hGd b).1 (hstr s hs')
    show vc _ (x' b (vT b, (s : ℂ) * sgc m (χ.colour i))).1 = _
    rw [show vT b = Real.exp (Real.log T * kap (pchi χ (P b)) m) • v b from rfl, h1, lam_real, mul_div_assoc, div_self (hka0 b).ne', mul_one, Real.exp_log hT0]
    rfl
  have hGT : ∀ b, ∀ᶠ w in 𝓝 (vT b), Good (pcs cs (P b)) (pchi χ (P b)) m (χ.colour i) (ang χ m i (P b)) (q' b) (c' b) (x' b) w := fun b => by
    set e := Real.log T * kap (pchi χ (P b)) m
    have h1 : Tendsto (fun w : P b → ℝ => Real.exp (-e) • w) (𝓝 (vT b)) (𝓝 (v b)) := by
      have := (continuous_const_smul (Real.exp (-e))).tendsto (vT b)
      rwa [show Real.exp (-e) • vT b = v b by show Real.exp (-e) • Real.exp e • v b = _; rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]] at this
    filter_upwards [h1.eventually (hGv b)] with w hw
    have := good_scale (hP.irr b) hm1 (D.bd' b) hw e
    rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at this
  have hGTd := fun b => (hGT b).self_of_nhds
  set Y₁ : US P := UU (cs := cs) m (χ.colour i) x' vT 1 with hY₁
  have eY : Y₁ = (T : ℂ) • y₁ := hUU 1 i1
  have hYT : Y₁ ∈ TU M P := fun b k => (((hGTd b).2 1 i1).1 k).1
  let N : Set (US P) := {u | (T : ℂ)⁻¹ • u ∈ N₁}
  have hNo : IsOpen N := n1.preimage (continuous_const_smul _)
  have hNs : StarConvex ℝ ((T : ℂ) • ctr0) N := fun u hu s s' h0 h0' h1 => by
    show (T : ℂ)⁻¹ • (s • ((T : ℂ) • ctr0) + s' • u) ∈ N₁
    have : (T : ℂ)⁻¹ • (s • ((T : ℂ) • ctr0) + s' • u) = s • ctr0 + s' • ((T : ℂ)⁻¹ • u) := by
      rw [smul_add, smul_comm _ s, inv_smul_smul₀ hTc, smul_comm _ s']
    rw [this]; exact n2 hu h0 h0' h1
  have hTu : ∀ u : US P, u = (T : ℂ) • ((T : ℂ)⁻¹ • u) := fun u => (smul_inv_smul₀ hTc u).symm
  have hYN : Y₁ ∈ N := by show (T : ℂ)⁻¹ • Y₁ ∈ N₁; rw [eY, inv_smul_smul₀ hTc]; exact n4
  have hsN : ∀ u, (T : ℂ)⁻¹ • sU cs a l u = sU cs a l ((T : ℂ)⁻¹ • u) := fun u => (sU_smul a l _ u).symm
  have hY2N : sU cs a l Y₁ ∈ N := by show (T : ℂ)⁻¹ • sU cs a l Y₁ ∈ N₁; rw [hsN, eY, inv_smul_smul₀ hTc]; exact n5
  have hND : ∀ u ∈ N, u ∈ D' := fun u hu => by rw [hTu u]; exact hT1 _ (Or.inl hu)
  have hNOm : ∀ u ∈ N, u ∈ OmU cs a l := fun u hu => by rw [hTu u]; exact omU_smul (n6 hu) hT0
  have hNr : ∀ u ∈ N, URg cs u := fun u hu => omU_reg (hNOm u hu)
  have hNp : IsPreconnected N := by
    have : (T : ℂ) • ctr0 ∈ N := by have := hNs hYN zero_le_one le_rfl (by norm_num) (a := (1 : ℝ)) (b := 0); simpa using this
    exact (hNs.isPathConnected this).isConnected.isPreconnected
  have hG : ∀ u ∈ N, Gd cs R R' p ξ u := fun u hu => hD1 u (hND u hu) (hNr u hu)
  obtain ⟨θ, t1, t2, -⟩ := sc_ext hM χ hm2 hst hP hs hF hW hm1 hR hS hDo hD1 hNo (fun u hu => ⟨hND u hu, hNr u hu⟩) hNs hYN ((hD Y₁ (hND _ hYN)).2.2.1 hYT)
  refine ⟨N, θ, hNo, hNp, fun u hu => ⟨(hD u (hND u hu)).2.1, hNOm u hu⟩, t1, ⟨Y₁, hYN, hYT, t2⟩, sU cs a l Y₁, hY2N, by rw [sU_inv]; exact hYT, ?_⟩
  have hji : jp χ (bs (χ.colour i)) ∅ i = (bs (χ.colour i), i) := by unfold PERC.jp bs; cases χ.colour i <;> simp
  have hva' : va χ i = (bs (χ.colour i), i) := by unfold LINKM.va bs; split_ifs <;> rfl
  have hpl : IsPl χ (bs (χ.colour i), i) := U.fct.clu.1.pl _ (by rw [← hji]; exact (ODDEND.jp_enu hM χ hm1 hst _ _).1 i)
  have hvv : vt χ st m i 1 = cl χ st m (bs (χ.colour i), i) (y (bs (χ.colour i), i)) := by
    unfold LINKM.vt; rw [← hva', U.vec, map_one]; rfl
  obtain ⟨X, F, cc, F0, hx0, hx, hfl⟩ := hCHN B W M cs hM χ m hm2 st hst (bs (χ.colour i)) i l.1 hpl hli y f A U.fct
  let C0 : ℝ := if χ.colour l.1 ≠ χ.colour i then 2 * Real.cos (Real.pi / M i l.1) else 0
  let Cn : ℕ → ℝ := fun n => if n = 0 then 0 else C0
  let Λ : ℝ := Real.exp (Real.log T * kap (pchi χ (P a)) m)
  have hΛ : 0 < Λ := Real.exp_pos _
  let w : US P → ℂ := fun u => (Λ : ℂ) * (k * (alU M P a l ((T : ℂ)⁻¹ • u) ^ (m + 1) * v' (((T : ℂ)⁻¹ • u) a)))
  let L : US P → ℝ := fun u => L₁ ((T : ℂ)⁻¹ • u)
  have wT : ∀ u ∈ TU M P, w u = phs χ m (χ.colour i) l.1 * ((c' a l : ℂ) * q' a l (u a)) := fun u hu => by
    have hu' : (T : ℂ)⁻¹ • u ∈ TU M P := by rw [← Complex.ofReal_inv]; exact SECTU.tu_smul (inv_pos.2 hT0) hu
    have h5 := q_scale (cs := pcs cs (P a)) (χ := pchi χ (P a)) (m := m) (hka0 a) (q := q' a l) (fun z hz => ((D.bd' a).edge.1 l).1 z hz) hT0 (z := ((T : ℂ)⁻¹ • u) a) (hu' a)
    rw [show (T : ℂ) • ((T : ℂ)⁻¹ • u) a = u a from congrFun (hTu u).symm a, hvq _ (hu' a)] at h5
    rw [h5]; show (Λ : ℂ) * (k * _) = _; rw [hk]; rw [alU_ap]; ring
  have wS : ∀ u ∈ N, w (sU cs a l u) = w u := fun u hu => by
    show (Λ : ℂ) * (k * (alU M P a l ((T : ℂ)⁻¹ • sU cs a l u) ^ (m + 1) * v' (((T : ℂ)⁻¹ • sU cs a l u) a))) = (Λ : ℂ) * (k * (alU M P a l ((T : ℂ)⁻¹ • u) ^ (m + 1) * v' (((T : ℂ)⁻¹ • u) a)))
    rw [hsN, alU_s, hm.add_one.neg_pow]
    have : v' (sU cs a l ((T : ℂ)⁻¹ • u) a) = v' (((T : ℂ)⁻¹ • u) a) := by unfold sU; rw [Function.update_self]; exact hvs _ (n8 _ hu)
    rw [this]
  let αW : (B → ℂ) →L[ℂ] ℂ := pr M (simpleRoot l.1)
  have hTL : ∀ u ∈ N, ξ u ∈ TL cs l.1 := fun u hu => by have := (hX T hT0 hT3 _ hu).1; rwa [← hTu u] at this
  have hY0 : αW (ξ Y₁) ≠ 0 ∧ ∀ u ∈ N, -Complex.I * (αW (ξ u) / αW (ξ Y₁)) ∈ Complex.slitPlane := by
    have hA0 : alU M P a l y₁ ≠ 0 := fun h => by have := hyT a l; rw [← alU_ap, h] at this; exact lt_irrefl _ this
    have hB : (T : ℂ) * rh * alU M P a l y₁ ≠ 0 := mul_ne_zero (mul_ne_zero hTc hrh) hA0
    have hY' := (hX T hT0 hT3 y₁ n4).2
    rw [← eY] at hY'
    have key : ∀ u ∈ N, αW (ξ Y₁) ≠ 0 ∧ -Complex.I * (αW (ξ u) / αW (ξ Y₁)) ∈ Complex.slitPlane := fun u hu => by
      have hu' := (hX T hT0 hT3 _ hu).2
      rw [← hTu u] at hu'
      obtain ⟨b1, b2⟩ := ratio_near (show 0 < τ₀ / 64 by positivity) (by linarith) hB hu' hY'
      refine ⟨b1, ?_⟩
      have e : (T : ℂ) * rh * alU M P a l ((T : ℂ)⁻¹ • u) / ((T : ℂ) * rh * alU M P a l y₁) = alU M P a l ((T : ℂ)⁻¹ • u) / alU M P a l y₁ := mul_div_mul_left _ _ (mul_ne_zero hTc hrh)
      have b3 := arg_reg (c := alU M P a l ((T : ℂ)⁻¹ • u) / alU M P a l y₁) (x := αW (ξ u) / αW (ξ Y₁)) (ε := 4 * (τ₀ / 64)) hτ hτ2 (by linarith) (by positivity) (n9 _ hu) (by rw [← e]; exact b2)
      exact (arg_bd (δ := Real.arctan (2 * τ₀)) (Real.arctan_pos.2 (by positivity)) (Real.arctan_lt_pi_div_two _) (by rw [Real.tan_arctan]; exact b3)).1
    exact ⟨(key Y₁ hYN).1, fun u hu => (key u hu).2⟩
  obtain ⟨hY0, hsl⟩ := hY0
  let Lg : US P → ℂ := fun u => Complex.log (αW (ξ Y₁)) + Complex.log (-Complex.I * (αW (ξ u) / αW (ξ Y₁))) + (Real.pi / 2 : ℂ) * Complex.I
  have hLga : ∀ u ∈ N, AnalyticAt ℂ Lg u := fun u hu => by
    have h1 : AnalyticAt ℂ (fun u => -Complex.I * (αW (ξ u) / αW (ξ Y₁))) u := analyticAt_const.mul ((AnalyticAt.comp (g := αW) (f := ξ) (αW.analyticAt _) (hG u hu).an).div_const)
    exact (analyticAt_const.add (h1.clog (hsl u hu))).add analyticAt_const
  have hLge : ∀ u ∈ N, Complex.exp (Lg u) = αW (ξ u) := fun u hu => by
    show Complex.exp (_ + _ + _) = _
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hY0, Complex.exp_log (Complex.slitPlane_ne_zero (hsl u hu)), Complex.exp_pi_div_two_mul_I]
    field_simp; linear_combination (-αW (ξ u)) * Complex.I_sq
  let G : US P → ℂ := fun u => 1 + Complex.exp (-ctr m (χ.colour i)) * ((c i : ℂ) * (Hi (ξ u) + ((d l.1 i / Real.pi : ℝ) : ℂ) * (αW (ξ u) ^ (m + 1) * vW (ξ u) * Lg u)))
  have hGa : ∀ u ∈ N, AnalyticAt ℂ G u := fun u hu => by
    have h1 : AnalyticAt ℂ (fun u => αW (ξ u)) u := AnalyticAt.comp (g := αW) (f := ξ) (αW.analyticAt _) (hG u hu).an
    have h2 : AnalyticAt ℂ (fun u => vW (ξ u)) u := AnalyticAt.comp (g := vW) (f := ξ) (hVa _ (hTL u hu)) (hG u hu).an
    have h3 : AnalyticAt ℂ (fun u => Hi (ξ u)) u := AnalyticAt.comp (g := Hi) (f := ξ) (hHa _ (hTL u hu)) (hG u hu).an
    exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul (h3.add (analyticAt_const.mul (((h1.pow _).mul h2).mul (hLga u hu))))))
  have hSec : ∀ b, Y₁ b ∈ SecA (F13.restrictMatrix M (P b)) (KK m) ∧ Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) • Y₁ b ∈ SecA (F13.restrictMatrix M (P b)) (KK m) := fun b => ⟨((hGTd b).2 1 i1).1, ((hGTd b).2 1 i1).2.1⟩
  have hv1 := (hD Y₁ (hND _ hYN)).2.2.2.1 hSec
  have hTo : TU M P ∈ 𝓝 Y₁ := SECTU.tu_open.mem_nhds hYT
  have hξc : ∀ u ∈ N, ContinuousAt ξ u := fun u hu => (hG u hu).an.continuousAt
  have hgl : ∀ y ∈ tube M, αW y ∈ Complex.slitPlane := fun y hy => Or.inl (hy l.1)
  have hLg1 : ∀ᶠ u in 𝓝 Y₁, Lg u = Complex.log (αW (ξ u)) := by
    have h1 : ContinuousAt (fun u => αW (ξ u)) Y₁ := αW.continuous.continuousAt.comp (hξc Y₁ hYN)
    refine log_eq (hLga Y₁ hYN).continuousAt (h1.clog (hgl _ hv1.self_of_nhds.1)) ?_ ?_
    · show Complex.log (αW (ξ Y₁)) + Complex.log (-Complex.I * (αW (ξ Y₁) / αW (ξ Y₁))) + _ = _
      rw [div_self hY0, mul_one, Complex.log_neg_I]; ring
    · filter_upwards [hNo.mem_nhds hYN, hv1] with u b1 b2
      rw [hLge u b1, Complex.exp_log (Complex.slitPlane_ne_zero (hgl _ b2.1))]
  have hG1 : ∀ᶠ u in 𝓝 Y₁, G u = 1 + g0 m (χ.colour i) (c i) (q i) (ξ u) := by
    filter_upwards [hLg1, hv1] with u b1 b2
    show 1 + _ * (_ * (Hi (ξ u) + _ * (αW (ξ u) ^ (m + 1) * vW (ξ u) * Lg u))) = _
    unfold RSTART.g0
    rw [b1, hHq _ b2.1, hVq _ b2.1]
  have hsT : Tendsto (sU cs a l) (𝓝 (sU cs a l Y₁)) (𝓝 Y₁) := by have := (sU_cont (cs := cs) a l).tendsto (sU cs a l Y₁); rwa [sU_inv] at this
  have hse : ∀ u ∈ D', ξ (sU cs a l u) = ac cs (cs.simple l.1) (ξ u) := fun u hu => by have := (hD u hu).2.2.2.2.2; rwa [gU_simple] at this
  have hse2 : ∀ᶠ u in 𝓝 (sU cs a l Y₁), ξ u = ac cs (cs.simple l.1) (ξ (sU cs a l u)) := by
    filter_upwards [hsT.eventually (hDo.mem_nhds (hND _ hYN))] with u hu
    have := hse _ hu; rwa [sU_inv] at this
  have hαs : ∀ y, αW (ac cs (cs.simple l.1) y) = -αW y := fun y => by rw [ac_wC]; exact pr_sj_self cs l.1 y
  have hLg2 : ∀ᶠ u in 𝓝 (sU cs a l Y₁), Lg u = Complex.log (αW (ξ (sU cs a l u))) + Real.pi * Complex.I := by
    have h1 : ContinuousAt (fun u => αW (ξ (sU cs a l u))) (sU cs a l Y₁) := αW.continuous.continuousAt.comp (ContinuousAt.comp (g := ξ) (f := sU cs a l) (by rw [sU_inv]; exact hξc Y₁ hYN) (sU_cont a l).continuousAt)
    refine log_eq (hLga _ hY2N).continuousAt ((h1.clog (by rw [sU_inv]; exact hgl _ hv1.self_of_nhds.1)).add continuousAt_const) ?_ ?_
    · show Complex.log (αW (ξ Y₁)) + Complex.log (-Complex.I * (αW (ξ (sU cs a l Y₁)) / αW (ξ Y₁))) + _ = _
      rw [sU_inv, hse Y₁ (hND _ hYN), hαs, neg_div, div_self hY0, show -Complex.I * -1 = Complex.I by ring, Complex.log_I]; ring
    · filter_upwards [hNo.mem_nhds hY2N, hsT.eventually hv1, hse2] with u b1 b2 b3
      rw [hLge u b1, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hgl _ b2.1)), Complex.exp_pi_mul_I]
      conv_lhs => rw [b3, hαs]
      ring
  have hG2 : ∀ᶠ u in 𝓝 (sU cs a l Y₁), G u = 1 + g0 m (χ.colour i) (c i) (q i) (ξ (sU cs a l u)) + Complex.exp (-ctr m (χ.colour i)) * ((c i : ℂ) * (Complex.I * (d l.1 i : ℂ) * q l.1 (ξ (sU cs a l u)))) := by
    filter_upwards [hLg2, hsT.eventually hv1, hse2, hsT.eventually (hNo.mem_nhds hYN)] with u b1 b2 b3 b4
    have b5 := hTL _ b4
    show 1 + _ * (_ * (Hi (ξ u) + _ * (αW (ξ u) ^ (m + 1) * vW (ξ u) * Lg u))) = _
    rw [b1]
    conv_lhs => rw [b3]
    rw [hHs _ b5, hVs _ b5, hαs, hm.add_one.neg_pow]
    unfold RSTART.g0
    rw [hHq _ b2.1, hVq _ b2.1]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p0.ne'
    push_cast; field_simp; ring
  obtain ⟨g1, g2, g3, g4, g5⟩ := end_co hM χ hm2 hst hP hs κ τ hF U hS (v := vT) (fun b => (hGTd b).1) a l
  have hst1 := start_co hM χ hm2 hst hP hs κ τ hF U hS D.bd' (v := vT) a l (hGT a)
  have hnear := SECTU.hub_near hM χ hm2 hst hP hs κ τ hF U (v := vT) fun b => (hGTd b).1
  have hG0' := hG0 vT hGTd fun s hs' => by rw [hUU s hs']; exact hT2 _ (Or.inr ⟨s, hs', rfl⟩)
  have hwne : ∀ u ∈ N, w u ≠ 0 := fun u hu => mul_ne_zero (Complex.ofReal_ne_zero.2 hΛ.ne') (n10 _ hu).2.2.1
  have key := wall_track hM χ hm2 hst hP hs hF hW hR hS hNo hNp hG t1 (K := m + 1) a1 a2 (x := X) (F := F) (c := cc) F0
    (fun h => hli (hub_ne hM χ hm2 hst κ τ U (by rw [← hx0, h, hvv, hji]))) hx (fun n hn => (hfl n hn).1) (Cn := Cn) rfl (fun n hn => by
      rw [hvv, (hfl n hn).2]
      by_cases h0 : n = 0
      · subst h0; simp [Cn, C0]
      · simp [Cn, h0])
    (fun u hu b x₁ hx₁ hne => by
      obtain ⟨k', rfl⟩ := ((hub_lst hM χ hm2 hst hP hs κ τ hF U b).2 x₁).1 hx₁
      have hk' : k'.1 ≠ l.1 := fun h => hne (by rw [hub_ph hM χ hm2 hst hP hs κ τ hL U b k', hx0, h])
      have h1 := (n7 _ hu).2 b k' hk'
      obtain ⟨T', hT', e⟩ := hol_dil (hP.irr b) (pchi χ (P b)) hm2 (hs b) (hS.hol b) (z := ((T : ℂ)⁻¹ • u) b) (omU_reg (n6 hu) b) hT0
      have e2 : fp cs Φ u b = T' • fp cs Φ ((T : ℂ)⁻¹ • u) b := by
        unfold fp; rw [← e]; congr 3; exact congrFun (hTu u) b
      obtain ⟨A₃, B₃, h3⟩ := (MP (hP.irr b) (pchi χ (P b)) hm2 (hs b)).at_ex (fp cs Φ ((T : ℂ)⁻¹ • u) b)
      rw [e2, (FANVM.at_smul h3 hT'.le).1]; exact mul_pos hT' h1)
    (w := w) (G := G) (L := L) (fun u hu => by
      have h1 := (n10 _ hu).2.2.2.2
      refine pol (R := Λ * ‖k * (alU M P a l ((T : ℂ)⁻¹ • u) ^ (m + 1) * v' (((T : ℂ)⁻¹ • u) a))‖) (by positivity) ?_
      refine (congrArg (fun z => (Λ : ℂ) * z) h1).trans ?_
      show (Λ : ℂ) * (_ * _) = _
      rw [Complex.ofReal_mul]; exact (mul_assoc _ _ _).symm) hwne
    (nL.comp (continuous_const_smul _).continuousOn fun u hu => hu) (fun u hu => (n10 _ hu).1) (fun u hu => (n10 _ hu).2.1)
    (fun u hu => analyticAt_const.mul (AnalyticAt.comp (g := fun u : US P => k * (alU M P a l u ^ (m + 1) * v' (u a))) (f := fun u : US P => (T : ℂ)⁻¹ • u) (n10 _ hu).2.2.2.1 (((T : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (US P)).analyticAt u))) hGa
    hYN hnear (a := a) (x' := vh χ m s' i y' a l) ((hub_lst hM χ hm2 hst hP hs κ τ hF U a).mem l) (by rw [hub_ph hM χ hm2 hst hP hs κ τ hL U a l, hx0])
    (by filter_upwards [hst1, hnear, hTo] with u b1 b2 b3; rw [b1 b2, wT u b3])
    (by filter_upwards [hG1, hG0', t2] with u b1 b2 b3; rw [b1, ← b2, b3]; ring)
    (by show L₁ ((T : ℂ)⁻¹ • Y₁) = 0; rw [eY, inv_smul_smul₀ hTc]; exact nL0) hY2N g1 g2 g3 g4
    (by show L₁ ((T : ℂ)⁻¹ • sU cs a l Y₁) = _; rw [hsN, eY, inv_smul_smul₀ hTc]; exact nL1)
  filter_upwards [key, hG2, hsT.eventually hG0', hsT.eventually hTo, hsT.eventually hv1, hsT.eventually (hNo.mem_nhds hYN)] with u b1 b2 b3 b4 b5 b6
  have e1 := g5 (sU cs a l u)
  rw [sU_inv] at e1
  have e2 : w u = phs χ m (χ.colour i) l.1 * ((c l.1 : ℂ) * q l.1 (ξ (sU cs a l u))) := by
    have := wS _ b6
    rw [sU_inv] at this
    rw [this, wT _ b4, b5.2 a l]
  rw [e1, b2, e2, show Cn (m + 1) = C0 by simp [Cn]] at b1
  have hnum : Complex.exp (-ctr m (χ.colour i)) * ((c i : ℂ) * (Complex.I * (d l.1 i : ℂ))) + (C0 : ℂ) * (phs χ m (χ.colour i) l.1 * (c l.1 : ℂ)) = 0 := by
    by_cases hcol : χ.colour l.1 = χ.colour i
    · have h1 : d l.1 i = 0 := D.bd.turn.col _ _ hcol
      have h2 : C0 = 0 := by simp [C0, hcol]
      rw [h1, h2]; simp
    · have h1 := D.bd.num l.1 i hli
      have h2 : C0 = 2 * Real.cos (Real.pi / M l.1 i) := by simp only [C0, ne_eq, hcol, not_false_eq_true, ite_true]; rw [M.symmetric i l.1]
      rw [← h2] at h1
      have h3 : (NUMM.ep m : ℂ) * NUMM.ep m = 1 := by exact_mod_cast NUMM.ep_sq m
      have h4 : (c i : ℂ) * (d l.1 i : ℂ) = NUMM.ep m * (C0 * c l.1) := by
        have : (c i : ℂ) * ((NUMM.ep m : ℂ) * (d l.1 i : ℂ)) = (C0 : ℂ) * c l.1 := by exact_mod_cast h1
        linear_combination (NUMM.ep m : ℂ) * this - (c i : ℂ) * (d l.1 i : ℂ) * h3
      have h5 := num_id hm hcol
      have h6 : phs χ m (χ.colour i) l.1 = if χ.colour l.1 = true then Complex.exp (-sgc m (χ.colour i)) else 1 := rfl
      rw [← h6] at h5
      linear_combination (Complex.exp (-ctr m (χ.colour i)) * Complex.I) * h4 + ((C0 : ℂ) * c l.1) * h5
  show θ u = h₀ (sU cs a l u)
  linear_combination b1 - b3 + q l.1 (ξ (sU cs a l u)) * hnum

end WALLN

end 
