/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.StSumZeroOfLt

@[expose] public section

/-!
# Maps into a one-point compactification: collapse, pinch, and degree

HAND PROOF. (1) `coll_cont`: let `N` be a vector function and `D` a real function, continuous on a closed set `C`. The map `N/D` where `D > 0`, and `∞` elsewhere, is continuous if the set `{D > 0}` in `C` is open in the space and `N ≠ 0` where `D = 0`: near such a point `|N| > R D` for each `R`. (2) The pinch `y ↦ y/(1 - s|y|/e)` is such a map; it is continuous in `(s, y)`, also at `∞`, and it joins the identity (`s = 0`) to a map that sends all `y` with `|y| ≥ e` to `∞` (`pinch_htpy`, `pn_big`). (3) `miss_ball`: on a compact space a map that misses 0 on a closed set stays at a distance `e > 0` from 0 there. So a map that
misses 0 everywhere is homotopic to the constant map `∞`, and it is 0 on homology in positive degrees (`hh_miss`). (4) `hh_simple`: let `f` be a map of the compactification to itself that is 0 only at 0, and let the straight segment from `f` to an invertible linear map `L` have no zero in the ball of radius `r` outside 0. Outside the ball `f` and `L` are at a distance from 0. Pinch both with a small `e`: then both are `∞` outside the ball, and inside the ball the pinched segment is a homotopy between them. So `f` is homotopic to the homeomorphism that `L` gives, and it is bijective on homology.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

namespace PLTOP

open Topology OnePoint Set Filter N3LAT

open scoped unitInterval

section coll

variable {Y E : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- the quotient `N/D` on `C` where `D > 0`, and `∞` elsewhere -/
noncomputable def coll (C : Set Y) (N : Y → E) (D : Y → ℝ) (y : Y) : OnePoint E := if y ∈ C ∧ 0 < D y then (((D y)⁻¹ • N y : E) : OnePoint E) else ∞

theorem coll_in {C : Set Y} {N : Y → E} {D : Y → ℝ} {y : Y} (h : y ∈ C) (h' : 0 < D y) : coll C N D y = (((D y)⁻¹ • N y : E) : OnePoint E) := ite_eq_left ⟨h, h'⟩

theorem coll_out {C : Set Y} {N : Y → E} {D : Y → ℝ} {y : Y} (h : ¬ (y ∈ C ∧ 0 < D y)) : coll C N D y = ∞ := ite_eq_right h

/-- to go to `∞` it is enough to leave each ball -/
theorem tend_infty [ProperSpace E] {f : Y → OnePoint E} {l : Filter Y} (h : ∀ R : ℝ, 0 < R → ∀ᶠ y in l, ∀ x : E, f y = (x : OnePoint E) → R < ‖x‖) : Tendsto f l (𝓝 ∞) := by
  rw [OnePoint.nhds_infty_eq]
  intro s hs
  rw [Filter.mem_sup] at hs
  obtain ⟨h1, h2⟩ := hs
  rw [Filter.mem_map, Filter.hasBasis_coclosedCompact.mem_iff] at h1
  obtain ⟨t, ⟨-, ht⟩, hts⟩ := h1
  obtain ⟨R, hR⟩ := ht.isBounded.subset_closedBall (0 : E)
  refine (h (max R 1) (by positivity)).mono fun y hy => ?_
  rcases hq : f y with _ | x
  · exact h2
  · have h3 := hy x hq
    refine hts fun hx => ?_
    have := hR hx
    rw [mem_closedBall_zero_iff] at this
    exact absurd (this.trans (le_max_left _ _)) (not_le.2 h3)

theorem coll_cont [ProperSpace E] {C : Set Y} {N : Y → E} {D : Y → ℝ} (hC : IsClosed C) (hN : ContinuousOn N C) (hD : ContinuousOn D C)
    (hU : IsOpen {y | y ∈ C ∧ 0 < D y}) (h0 : ∀ y ∈ C, D y = 0 → N y ≠ 0) : Continuous (coll C N D) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ C ∧ 0 < D y
  · have h1 : ContinuousOn (fun y => (((D y)⁻¹ • N y : E) : OnePoint E)) {y | y ∈ C ∧ 0 < D y} :=
      OnePoint.continuous_coe.comp_continuousOn (((hD.mono (fun y h => h.1 : {y | y ∈ C ∧ 0 < D y} ⊆ C)).inv₀ fun y h => h.2.ne').smul (hN.mono (fun y h => h.1 : {y | y ∈ C ∧ 0 < D y} ⊆ C)))
    refine (h1.continuousAt (hU.mem_nhds hy)).congr ?_
    exact (eventually_of_mem (hU.mem_nhds hy) fun y h => (coll_in h.1 h.2).symm)
  · have e : coll C N D y = ∞ := coll_out hy
    rw [ContinuousAt, e]
    refine tend_infty fun R hR => ?_
    by_cases hc : y ∈ C
    · have h2 : R * D y < ‖N y‖ := by
        rcases lt_or_eq_of_le (not_lt.1 fun h => hy ⟨hc, h⟩) with h | h
        · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hR h) (norm_nonneg _)
        · rw [h, mul_zero]; exact norm_pos_iff.2 (h0 y hc h)
      have h3 : ∀ᶠ y' in 𝓝[C] y, R * D y' < ‖N y'‖ := ((continuousWithinAt_const.mul (hD y hc)).tendsto).eventually_lt (hN y hc).norm.tendsto h2
      rw [eventually_nhdsWithin_iff] at h3
      refine h3.mono fun y' h4 x hx => ?_
      by_cases h5 : y' ∈ C ∧ 0 < D y'
      · rw [coll_in h5.1 h5.2, OnePoint.coe_eq_coe] at hx
        rw [← hx, norm_smul, norm_inv, Real.norm_of_nonneg h5.2.le, lt_inv_mul_iff₀ h5.2, mul_comm]
        exact h4 h5.1
      · rw [coll_out h5] at hx
        exact absurd hx (OnePoint.infty_ne_coe x)
    · refine eventually_of_mem (hC.isOpen_compl.mem_nhds hc) fun y' h4 x hx => ?_
      rw [coll_out fun h => h4 h.1] at hx
      exact absurd hx (OnePoint.infty_ne_coe x)

end coll

section pinch

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- the pinch: `y/(1 - s|y|/e)` -/
noncomputable def pn (e : ℝ) (p : I × OnePoint E) : OnePoint E := Option.elim p.2 ∞ fun y => coll univ (fun q : I × E => q.2) (fun q => 1 - (q.1 : ℝ) * (‖q.2‖ / e)) (p.1, y)

theorem pn_cont {e : ℝ} (he : 0 < e) : Continuous (pn (E := E) e) := by
  have h1 : Continuous (coll univ (fun q : I × E => q.2) (fun q => 1 - (q.1 : ℝ) * (‖q.2‖ / e))) := by
    refine coll_cont isClosed_univ continuous_snd.continuousOn (by fun_prop) ?_ ?_
    · simp only [mem_univ, true_and]
      exact isOpen_lt continuous_const (by fun_prop)
    · intro y _ h2 h3
      rw [h3] at h2; simp at h2
  rw [continuous_iff_continuousAt]
  rintro ⟨s, y⟩
  rcases y with _ | y
  · change Tendsto _ _ (𝓝 ∞)
    refine tend_infty fun R hR => ?_
    have h2 : ∀ᶠ p : I × OnePoint E in 𝓝 (s, (∞ : OnePoint E)), ∀ x : E, p.2 = (x : OnePoint E) → R < ‖x‖ := by
      have h3 : IsOpen {v : OnePoint E | ∀ x : E, v = (x : OnePoint E) → R < ‖x‖} := by
        have : {v : OnePoint E | ∀ x : E, v = (x : OnePoint E) → R < ‖x‖} = (((↑) : E → OnePoint E) '' Metric.closedBall 0 R)ᶜ := by
          ext v
          constructor
          · rintro h ⟨x, hx, rfl⟩
            exact absurd (mem_closedBall_zero_iff.1 hx) (not_le.2 (h x rfl))
          · intro h x hx
            by_contra h4
            exact h ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 h4), hx.symm⟩
        rw [this]
        exact ((isCompact_closedBall (0 : E) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
      exact (continuous_snd (X := I) (Y := OnePoint E)).continuousAt.eventually_mem (h3.mem_nhds fun x hx => absurd hx (OnePoint.infty_ne_coe x))
    refine h2.mono ?_
    rintro ⟨s', y'⟩ h3 x hx
    rcases y' with _ | y'
    · exact absurd hx (OnePoint.infty_ne_coe x)
    · have h4 := h3 y' rfl
      have h5 : coll univ (fun q : I × E => q.2) (fun q => 1 - (q.1 : ℝ) * (‖q.2‖ / e)) (s', y') = (x : OnePoint E) := hx
      by_cases h6 : 0 < 1 - (s' : ℝ) * (‖y'‖ / e)
      · rw [coll_in (C := univ) (y := ((s', y') : I × E)) (mem_univ _) h6, OnePoint.coe_eq_coe] at h5
        rw [← h5, norm_smul, norm_inv, Real.norm_of_nonneg h6.le, lt_inv_mul_iff₀ h6]
        have h7 : 0 ≤ (s' : ℝ) * (‖y'‖ / e) := mul_nonneg s'.2.1 (by positivity)
        change (1 - (s' : ℝ) * (‖y'‖ / e)) * R < ‖y'‖
        nlinarith
      · rw [coll_out (C := univ) (y := ((s', y') : I × E)) fun h => h6 h.2] at h5
        exact absurd h5 (OnePoint.infty_ne_coe x)
  · have h2 : Continuous fun p : I × E => pn e (p.1, (p.2 : OnePoint E)) := h1
    have h3 : IsOpenEmbedding (fun p : I × E => ((p.1, (p.2 : OnePoint E)) : I × OnePoint E)) := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (h3.continuousAt_iff (x := (s, y))).1 h2.continuousAt

theorem pn_val {e : ℝ} {s : I} {y : E} (h : 0 < 1 - (s : ℝ) * (‖y‖ / e)) :
    coll univ (fun q : I × E => q.2) (fun q => 1 - (q.1 : ℝ) * (‖q.2‖ / e)) (s, y) = (((1 - (s : ℝ) * (‖y‖ / e))⁻¹ • y : E) : OnePoint E) :=
  coll_in (N := fun q : I × E => q.2) (D := fun q : I × E => 1 - (q.1 : ℝ) * (‖q.2‖ / e)) (y := (s, y)) (mem_univ _) h

theorem pn_zero (e : ℝ) (v : OnePoint E) : pn e (0, v) = v := by
  rcases v with _ | y
  · rfl
  · change coll univ (fun q : I × E => q.2) (fun q => 1 - (q.1 : ℝ) * (‖q.2‖ / e)) (0, y) = (y : OnePoint E)
    rw [pn_val (by simp)]
    simp

/-- each map is homotopic to its pinch -/
theorem pinch_htpy {Z : Type} [TopologicalSpace Z] {e : ℝ} (he : 0 < e) (f : C(Z, OnePoint E)) :
    f.Homotopic ⟨fun z => pn e (1, f z), (pn_cont he).comp (continuous_const.prodMk f.continuous)⟩ :=
  ⟨⟨⟨fun p => pn e (p.1, f p.2), (pn_cont he).comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩, fun z => pn_zero e _, fun z => rfl⟩⟩

theorem pn_big {e : ℝ} (he : 0 < e) {v : OnePoint E} (h : ∀ x : E, v = (x : OnePoint E) → e ≤ ‖x‖) : pn e (1, v) = ∞ := by
  rcases v with _ | y
  · rfl
  · change coll univ (fun q : I × E => q.2) (fun q => 1 - (q.1 : ℝ) * (‖q.2‖ / e)) (1, y) = ∞
    refine coll_out fun h1 => ?_
    have h2 := h1.2
    have h3 := (one_le_div he).2 (h y rfl)
    simp only [Set.Icc.coe_one, one_mul] at h2
    linarith

/-- a map from a compact space that misses `0` on a closed set stays away from `0` there -/
theorem miss_ball {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {f : Z → OnePoint E} (hf : Continuous f) {A : Set Z} (hA : IsClosed A) (h : ∀ z ∈ A, f z ≠ ((0 : E) : OnePoint E)) :
    ∃ e > 0, ∀ z ∈ A, ∀ x : E, f z = (x : OnePoint E) → e ≤ ‖x‖ := by
  have h1 : IsOpen ((f '' A)ᶜ) := (hA.isCompact.image hf).isClosed.isOpen_compl
  have h2 : IsOpen {x : E | (x : OnePoint E) ∈ (f '' A)ᶜ} := h1.preimage OnePoint.continuous_coe
  obtain ⟨e, he, h3⟩ := Metric.isOpen_iff.1 h2 0 (by rintro ⟨z, hz, h4⟩; exact h z hz h4)
  refine ⟨e, he, fun z hz x hx => ?_⟩
  by_contra h4
  exact h3 (mem_ball_zero_iff.2 (not_le.1 h4)) ⟨z, hz, hx⟩

omit [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup E] in
theorem hh_htpy {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (k : ℕ) {f g : C(Z, W)} (h : f.Homotopic g) : hh k f = hh k g :=
  congrArg LinearMap.toAddMonoidHom (ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ k h)

omit [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup E] in
theorem hh_const {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] {k : ℕ} (hk : k ≠ 0) (w : W) (x : Hh k Z) : hh k (ContinuousMap.const Z w) x = 0 := by
  have h1 : (ContinuousMap.const Z w) = (ContinuousMap.const Unit w).comp (ContinuousMap.const Z ()) := rfl
  have h2 : Subsingleton (Hh k Unit) := by
    have := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (C := ModuleCat.{0} ℤ) k (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hk
    exact ModuleCat.isZero_iff_subsingleton.1 this
  rw [h1, hh_comp, Subsingleton.elim (hh k (ContinuousMap.const Z ()) x) 0, map_zero]

/-- a map from a compact space that misses `0` is zero on homology in positive degrees -/
theorem hh_miss {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {k : ℕ} (hk : k ≠ 0) (f : C(Z, OnePoint E)) (h : ∀ z, f z ≠ ((0 : E) : OnePoint E)) (x : Hh k Z) : hh k f x = 0 := by
  obtain ⟨e, he, h1⟩ := miss_ball f.continuous isClosed_univ fun z _ => h z
  rw [hh_htpy k (pinch_htpy he f)]
  have h2 : (⟨fun z => pn e (1, f z), (pn_cont he).comp (continuous_const.prodMk f.continuous)⟩ : C(Z, OnePoint E)) = ContinuousMap.const Z ∞ :=
    ContinuousMap.ext fun z => pn_big he (h1 z (mem_univ _))
  rw [h2]
  exact hh_const hk _ x

/-- continuity on `I × OnePoint E` from the affine part and from `∞` -/
theorem ext_cont {Z : Type} [TopologicalSpace Z] {F : I × OnePoint E → Z} (h1 : Continuous fun p : I × E => F (p.1, (p.2 : OnePoint E)))
    (h2 : ∀ s : I, ContinuousAt F (s, ∞)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, y⟩
  rcases y with _ | y
  · exact h2 s
  · have h3 : IsOpenEmbedding (fun p : I × E => ((p.1, (p.2 : OnePoint E)) : I × OnePoint E)) := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (h3.continuousAt_iff (x := (s, y))).1 h1.continuousAt

/-- the complement of a ball in the one-point compactification is closed, and outside a larger closed ball it is a neighbourhood of `∞` -/
theorem far_closed (r : ℝ) : IsClosed {v : OnePoint E | ∀ x : E, v = (x : OnePoint E) → r ≤ ‖x‖} := by
  have : {v : OnePoint E | ∀ x : E, v = (x : OnePoint E) → r ≤ ‖x‖} = (((↑) : E → OnePoint E) '' Metric.ball 0 r)ᶜ := by
    ext v
    constructor
    · rintro h ⟨x, hx, rfl⟩
      exact absurd (mem_ball_zero_iff.1 hx) (not_lt.2 (h x rfl))
    · intro h x hx
      by_contra h4
      exact h ⟨x, mem_ball_zero_iff.2 (not_le.1 h4), hx.symm⟩
  rw [this]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl

theorem far_open (r : ℝ) : IsOpen {v : OnePoint E | ∀ x : E, v = (x : OnePoint E) → r < ‖x‖} := by
  have : {v : OnePoint E | ∀ x : E, v = (x : OnePoint E) → r < ‖x‖} = (((↑) : E → OnePoint E) '' Metric.closedBall 0 r)ᶜ := by
    ext v
    constructor
    · rintro h ⟨x, hx, rfl⟩
      exact absurd (mem_closedBall_zero_iff.1 hx) (not_le.2 (h x rfl))
    · intro h x hx
      by_contra h4
      exact h ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 h4), hx.symm⟩
  rw [this]
  exact ((isCompact_closedBall (0 : E) r).image OnePoint.continuous_coe).isClosed.isOpen_compl

/-- a map with one zero, at which it is linear up to a homotopy through maps without zero off the origin, is bijective on homology -/
theorem hh_simple (f : C(OnePoint E, OnePoint E)) (h0 : ∀ v, f v = ((0 : E) : OnePoint E) → v = ((0 : E) : OnePoint E)) {r : ℝ} (hr : 0 < r) (g : E → E)
    (hg : ContinuousOn g (Metric.closedBall 0 r)) (hfg : ∀ x : E, ‖x‖ ≤ r → f (x : OnePoint E) = (g x : OnePoint E)) (L : E ≃L[ℝ] E)
    (seg : ∀ (s : I) (x : E), ‖x‖ ≤ r → x ≠ 0 → (1 - (s : ℝ)) • g x + (s : ℝ) • L x ≠ 0) (k : ℕ) : Function.Bijective (hh k f) := by
  let ℓ : OnePoint E ≃ₜ OnePoint E := L.toHomeomorph.onePointCongr
  have hℓ : ∀ x : E, ℓ (x : OnePoint E) = (L x : OnePoint E) := fun x => rfl
  have hℓi : ℓ ∞ = ∞ := rfl
  let N : I × E → E := fun p => (1 - (p.1 : ℝ)) • g p.2 + (p.1 : ℝ) • L p.2
  let A : Set (OnePoint E) := {v | ∀ x : E, v = (x : OnePoint E) → r ≤ ‖x‖}
  have hA : IsClosed A := far_closed r
  have hA0 : ((0 : E) : OnePoint E) ∉ A := fun h => absurd (h 0 rfl) (by simpa using hr)
  obtain ⟨e1, he1, h1⟩ := miss_ball f.continuous hA fun v hv h => hA0 (h0 v h ▸ hv)
  obtain ⟨e2, he2, h2⟩ := miss_ball ℓ.continuous hA fun v hv h => hA0 (by
    rcases v with _ | x
    · exact absurd h (OnePoint.infty_ne_coe _)
    · have h3 : L x = 0 := OnePoint.coe_injective h
      have h4 : x = 0 := by simpa using h3
      subst h4; exact hv)
  have hNc : ContinuousOn N (univ ×ˢ Metric.closedBall 0 r) := by
    refine ContinuousOn.add (ContinuousOn.smul (by fun_prop) (hg.comp continuousOn_snd fun p hp => hp.2)) (Continuous.continuousOn ?_)
    exact (continuous_subtype_val.comp continuous_fst).smul (L.continuous.comp continuous_snd)
  obtain ⟨e3, he3, h3⟩ : ∃ e > 0, ∀ (s : I) (x : E), ‖x‖ = r → e ≤ ‖N (s, x)‖ := by
    have hK : IsCompact ((univ : Set I) ×ˢ Metric.sphere (0 : E) r) := isCompact_univ.prod (isCompact_sphere 0 r)
    have hKc : ContinuousOn (fun p => ‖N p‖) ((univ : Set I) ×ˢ Metric.sphere (0 : E) r) := (hNc.mono (prod_mono_right Metric.sphere_subset_closedBall)).norm
    rcases ((univ : Set I) ×ˢ Metric.sphere (0 : E) r).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun s x hx => ?_⟩
      have : (s, x) ∈ ((univ : Set I) ×ˢ Metric.sphere (0 : E) r) := ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hx⟩
      rw [h] at this; exact this.elim
    · obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn h hKc
      have hpn : ‖p.2‖ = r := mem_sphere_zero_iff_norm.1 hp.2
      refine ⟨‖N p‖, norm_pos_iff.2 (seg p.1 p.2 hpn.le fun h => ?_), fun s x hx => hm (a := (s, x)) ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hx⟩⟩
      rw [h, norm_zero] at hpn; exact hr.ne hpn
  obtain ⟨e, he, l1, l2, l3⟩ : ∃ e > 0, e ≤ e1 ∧ e ≤ e2 ∧ e ≤ e3 := ⟨min e1 (min e2 e3), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let D : I × E → ℝ := fun p => 1 - ‖N p‖ / e
  have hDc : ContinuousOn D (univ ×ˢ Metric.closedBall 0 r) := continuousOn_const.sub (hNc.norm.div_const e)
  have hCc : Continuous (coll (univ ×ˢ Metric.closedBall 0 r) N D) := by
    refine coll_cont (isClosed_univ.prod Metric.isClosed_closedBall) hNc hDc ?_ ?_
    · have h4 : {y : I × E | y ∈ (univ : Set I) ×ˢ Metric.closedBall (0 : E) r ∧ 0 < D y} = ((univ : Set I) ×ˢ Metric.ball (0 : E) r) ∩ D ⁻¹' Ioi 0 := by
        ext ⟨s, x⟩
        simp only [mem_setOf_eq, mem_prod, mem_univ, true_and, mem_inter_iff, mem_preimage, mem_Ioi, mem_closedBall_zero_iff, mem_ball_zero_iff]
        refine and_congr_left fun h5 => ⟨fun h6 => lt_of_le_of_ne h6 fun h7 => ?_, le_of_lt⟩
        have h8 : 1 ≤ ‖N (s, x)‖ / e := (one_le_div he).2 (l3.trans (h3 s x h7))
        have h9 : 0 < 1 - ‖N (s, x)‖ / e := h5
        linarith
      rw [h4]
      exact (hDc.mono (prod_mono_right Metric.ball_subset_closedBall)).isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball) isOpen_Ioi
    · intro y _ h4 h5
      have h6 : 1 - ‖N y‖ / e = 0 := h4
      rw [h5] at h6; simp at h6
  let F : I × OnePoint E → OnePoint E := fun p => Option.elim p.2 ∞ fun x => coll (univ ×ˢ Metric.closedBall 0 r) N D (p.1, x)
  have hF : Continuous F := by
    refine ext_cont hCc fun s => ?_
    have h4 : ∀ᶠ p : I × OnePoint E in 𝓝 (s, (∞ : OnePoint E)), F p = ∞ := by
      refine ((continuous_snd (X := I) (Y := OnePoint E)).continuousAt.eventually_mem ((far_open r).mem_nhds fun x hx => absurd hx (OnePoint.infty_ne_coe x))).mono ?_
      rintro ⟨s', y⟩ h5
      rcases y with _ | y
      · rfl
      · refine coll_out fun h6 => ?_
        exact absurd (mem_closedBall_zero_iff.1 h6.1.2) (not_le.2 (h5 y rfl))
    exact (continuousAt_const (y := (∞ : OnePoint E))).congr (h4.mono fun _ h => h.symm)
  have key : ∀ (s : I) (v w : OnePoint E), (∀ x : E, v = (x : OnePoint E) → ‖x‖ ≤ r → w = (N (s, x) : OnePoint E)) → (v ∈ A → ∀ y : E, w = (y : OnePoint E) → e ≤ ‖y‖) →
      F (s, v) = pn e (1, w) := by
    intro s v w h4 h5
    by_cases h6 : v ∈ A
    · rw [pn_big he (h5 h6)]
      rcases v with _ | x
      · rfl
      · refine coll_out fun h7 => ?_
        have h8 : ‖x‖ = r := le_antisymm (mem_closedBall_zero_iff.1 h7.1.2) (h6 x rfl)
        have h9 : 1 ≤ ‖N (s, x)‖ / e := (one_le_div he).2 (l3.trans (h3 s x h8))
        have h10 : 0 < 1 - ‖N (s, x)‖ / e := h7.2
        linarith
    · rcases v with _ | x
      · exact absurd (fun x hx => absurd hx (OnePoint.infty_ne_coe x)) h6
      · have h7 : ‖x‖ ≤ r := by
          by_contra h8
          exact h6 fun y hy => by
            have : x = y := OnePoint.coe_injective hy
            subst this; exact (not_le.1 h8).le
        rw [h4 x rfl h7]
        change coll (univ ×ˢ Metric.closedBall 0 r) N D (s, x) = coll univ (fun q : I × E => q.2) (fun q => 1 - (q.1 : ℝ) * (‖q.2‖ / e)) (1, N (s, x))
        by_cases h8 : 0 < 1 - ‖N (s, x)‖ / e
        · have h9 : ((s, x) : I × E) ∈ (univ : Set I) ×ˢ Metric.closedBall (0 : E) r := ⟨mem_univ _, mem_closedBall_zero_iff.2 h7⟩
          have h11 : 0 < D (s, x) := h8
          rw [coll_in h9 h11, pn_val (by simpa using h8)]
          simp [D]
        · rw [coll_out (y := ((s, x) : I × E)) fun h => h8 h.2, coll_out (y := ((1, N (s, x)) : I × E)) fun h => h8 (by simpa using h.2)]
  have H1 : f.Homotopic ⟨ℓ, ℓ.continuous⟩ := by
    refine (pinch_htpy he f).trans (ContinuousMap.Homotopic.trans ?_ (pinch_htpy he ⟨ℓ, ℓ.continuous⟩).symm)
    refine ⟨⟨⟨F, hF⟩, fun v => key 0 v (f v) ?_ fun hv y hy => l1.trans (h1 v hv y hy), fun v => key 1 v (ℓ v) ?_ fun hv y hy => l2.trans (h2 v hv y hy)⟩⟩
    · rintro x rfl hx
      rw [hfg x hx]; simp [N]
    · rintro x rfl hx
      rw [hℓ]; simp [N]
  rw [hh_htpy k H1]
  exact hh_equiv k ℓ.toHomotopyEquiv

end pinch

end PLTOP
