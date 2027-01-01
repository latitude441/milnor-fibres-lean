/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameSymm

@[expose] public section

/-!
# Extension of holomorphic functions over finitely many hyperplanes

HAND PROOF. (1) `dense_Rr`: the complement of finitely many hyperplanes is open and dense, as a finite intersection of open dense sets. (2) `loc` (local
extension). At a point `o` take a direction `d` that lies on no hyperplane and a small circle, so that the circle `o + s d` meets no hyperplane, also for all
points near `o`. The Cauchy integral over the circle is then a `C¹` function of the point. For a point outside a further finite set of hyperplanes, the line in
the direction `d` meets the given hyperplanes one at a time. There the function on the line is bounded near its finitely many exceptional points, so these are
removable, and Cauchy's formula says that the integral is the value of the function. These points are dense, and both sides are continuous off the hyperplanes.
So the integral is an extension near `o`. (3) `cd`: a continuous map that is holomorphic off the hyperplanes is holomorphic. (4) `ext`: the local extensions are
limits of one function on a dense set, so they agree and give one global extension.

FIDELITY. Support file. It states no printed result of the paper.
-/


open Topology Filter Set

namespace HART

open EXTENDM (Rr Rr_open disc cm c1_int cont_int)

section

variable {E F J S : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Finite J] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [TopologicalSpace S] [FirstCountableTopology S]

/-- finitely many nonzero forms have a common point off all hyperplanes, near each point -/
theorem dense_Rr (α : J → E →L[ℂ] ℂ) (hα : ∀ j, α j ≠ 0) : Dense (Rr α) := by
  have h1 : Rr α = ⋂ j, {z | α j z ≠ 0} := by ext z; simp [Rr]
  rw [h1]
  refine dense_iInter_of_isOpen (fun j => isOpen_ne_fun (α j).continuous continuous_const) fun j => ?_
  obtain ⟨d, hd⟩ : ∃ d, α j d ≠ 0 := by
    by_contra h; push Not at h; exact hα j (ContinuousLinearMap.ext h)
  intro z
  by_cases hz : α j z ≠ 0
  · exact subset_closure hz
  · push Not at hz
    have h2 : Tendsto (fun t : ℂ => z + t • d) (𝓝[≠] 0) (𝓝 z) := by
      have : Continuous fun t : ℂ => z + t • d := by fun_prop
      have := this.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    show α j (z + t • d) ≠ 0
    rw [map_add, hz, map_smul, zero_add]; exact mul_ne_zero ht hd

/-- `x` is on the hyperplane `j`, and on no hyperplane that is not the same -/
def One (α : J → E →L[ℂ] ℂ) (x : E) (j : J) : Prop := α j x = 0 ∧ ∀ i, α i x = 0 → ∃ c : ℂ, α i = c • α j

/-- the forms that are not zero at the points `o` for which the line `o + s d` meets no two different hyperplanes at one point -/
noncomputable def be (α : J → E →L[ℂ] ℂ) (d : E) (p : {p : J × J // α p.1 d • α p.2 - α p.2 d • α p.1 ≠ 0}) : E →L[ℂ] ℂ := α p.1.1 d • α p.1.2 - α p.1.2 d • α p.1.1

theorem one_of {α : J → E →L[ℂ] ℂ} {d : E} (hd : d ∈ Rr α) {o : E} (ho : o ∈ Rr (be α d)) {s : ℂ} {j : J} (h : α j (o + s • d) = 0) : One α (o + s • d) j := by
  refine ⟨h, fun i hi => ?_⟩
  by_cases h0 : α j d • α i - α i d • α j = 0
  · refine ⟨(α j d)⁻¹ * α i d, ?_⟩
    rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ (hd j), one_smul]
  · refine absurd ?_ (ho ⟨(j, i), h0⟩)
    show (α j d • α i - α i d • α j) o = 0
    simp only [map_add, map_smul, smul_eq_mul] at h hi
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination α j d * hi - α i d * h

/-- **THE EXTENSION NEAR ONE POINT** -/
theorem loc (α : J → E →L[ℂ] ℂ) (hα : ∀ j, α j ≠ 0) {U : Set E} (hU : IsOpen U) {T : Set S} {k : S → E → F} (hc : ContinuousOn (fun q : S × E => k q.1 q.2) (T ×ˢ (U ∩ Rr α))) (hd : ∀ s ∈ T, ContDiffOn ℂ 1 (k s) (U ∩ Rr α))
    (hb : ∀ s ∈ T, ∀ x ∈ U, ∀ j, One α x j → ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y ∈ Rr α → ‖k s y‖ ≤ C) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ (N : Set E) (g : S → E → F), IsOpen N ∧ x₀ ∈ N ∧ N ⊆ U ∧ ContinuousOn (fun q : S × E => g q.1 q.2) (T ×ˢ N) ∧ (∀ s ∈ T, ContDiffOn ℂ 1 (g s) N) ∧ ∀ s ∈ T, ∀ o ∈ N ∩ Rr α, k s o = g s o := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨d, hd0⟩ := (dense_Rr α hα).nonempty
  have hV : IsOpen (U ∩ Rr α) := hU.inter (Rr_open α)
  obtain ⟨ρ, hρ, a1, a2⟩ := disc α hd0 x₀ hU hx
  have cad : Continuous fun p : E × ℂ => p.1 + p.2 • d := by fun_prop
  have b1 : ∀ᶠ o in 𝓝 x₀, ∀ s ∈ Metric.sphere (0 : ℂ) ρ, o + s • d ∈ U ∩ Rr α := (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun s hs => by
    rw [mem_sphere_zero_iff_norm] at hs
    exact cad.continuousAt.eventually (hV.mem_nhds ⟨a1 s hs.le, a2 s (norm_ne_zero_iff.1 (by rw [hs]; exact hρ.ne')) hs.le⟩)
  have b1' : ∀ᶠ o in 𝓝 x₀, ∀ s ∈ Metric.closedBall (0 : ℂ) ρ, o + s • d ∈ U := (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun s hs =>
    cad.continuousAt.eventually (hU.mem_nhds (a1 s (mem_closedBall_zero_iff.1 hs)))
  obtain ⟨η, hη, b2⟩ := Metric.eventually_nhds_iff_ball.1 (b1.and (b1'.and (hU.mem_nhds hx)))
  set N := Metric.ball x₀ η with hN
  have hNo : IsOpen N := Metric.isOpen_ball
  have hNU : N ⊆ U := fun o ho => (b2 o ho).2.2
  have cc : Continuous (circleMap (0 : ℂ) ρ) := continuous_circleMap 0 ρ
  have hcs : ∀ θ, circleMap (0 : ℂ) ρ θ ∈ Metric.sphere (0 : ℂ) ρ := fun θ => circleMap_mem_sphere 0 hρ.le θ
  have cw : Continuous fun θ => deriv (circleMap (0 : ℂ) ρ) θ * (circleMap (0 : ℂ) ρ θ - 0)⁻¹ := by
    refine Continuous.mul ?_ (Continuous.inv₀ (cc.sub continuous_const) fun θ h => ?_)
    · exact (cc.mul continuous_const : Continuous fun θ => circleMap (0 : ℂ) ρ θ * Complex.I).congr fun θ => (deriv_circleMap 0 ρ θ).symm
    · exact circleMap_ne_center hρ.ne' (sub_eq_zero.1 h)
  have ecm : ∀ (H : E → F) o, cm H d ρ o = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, (deriv (circleMap (0 : ℂ) ρ) θ * (circleMap (0 : ℂ) ρ θ - 0)⁻¹) • H (o + circleMap (0 : ℂ) ρ θ • d) := fun H o => by
    unfold cm circleIntegral
    congr 1
    exact intervalIntegral.integral_congr fun θ _ => (mul_smul _ _ _).symm
  have cgd : Continuous fun θ : ℝ => circleMap (0 : ℂ) ρ θ • d := cc.smul continuous_const
  have e1 : ∀ s ∈ T, ContDiffOn ℂ 1 (cm (k s) d ρ) N := fun s hs => by
    have := (c1_int hV (hd s hs) cgd cw hNo (fun o ho θ => (b2 o ho).1 _ (hcs θ)) 0 (2 * Real.pi)).const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)
    exact this.congr fun o _ => ecm (k s) o
  have e2 : ContinuousOn (fun q : S × E => cm (k q.1) d ρ q.2) (T ×ˢ N) := by
    simp only [ecm]
    refine ContinuousOn.const_smul (cont_int (X := S × E) (K := fun q θ => (deriv (circleMap (0 : ℂ) ρ) θ * (circleMap (0 : ℂ) ρ θ - 0)⁻¹) • k q.1 (q.2 + circleMap (0 : ℂ) ρ θ • d)) ?_ 0 (2 * Real.pi)) _
    have h1 : ContinuousOn (fun p : (S × E) × ℝ => ((p.1.1, p.1.2 + circleMap (0 : ℂ) ρ p.2 • d) : S × E)) ((T ×ˢ N) ×ˢ univ) := ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add (cgd.comp continuous_snd))).continuousOn
    exact ((cw.comp continuous_snd).continuousOn).smul (hc.comp h1 fun p hp => ⟨hp.1.1, (b2 p.1.2 hp.1.2).1 _ (hcs _)⟩)
  have key : ∀ s ∈ T, ∀ o ∈ N ∩ Rr α, o ∈ Rr (be α d) → k s o = cm (k s) d ρ o := by
    rintro s hs o ⟨hoN, hoR⟩ hoG
    let f : ℂ → F := fun t => k s (o + t • d)
    let P : Set ℂ := {t : ℂ | o + t • d ∉ Rr α}
    have cl : Continuous fun t : ℂ => o + t • d := by fun_prop
    have i1 : ∀ t : ℂ, ‖t‖ ≤ ρ → o + t • d ∈ U := fun t ht => (b2 o hoN).2.1 t (mem_closedBall_zero_iff.2 ht)
    have i2 : ∀ t : ℂ, ‖t‖ ≤ ρ → t ∉ P → DifferentiableAt ℂ f t := fun t ht h => by
      have h2 : DifferentiableAt ℂ (k s) (o + t • d) := ((hd s hs).differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds ⟨i1 t ht, not_not.1 h⟩)
      exact h2.comp t (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => o + t • d) t)
    have hfin : P.Finite := by
      refine Set.Finite.subset (s := ⋃ j, {-(α j o) / α j d}) (Set.finite_iUnion fun j => Set.finite_singleton _) (fun t ht => ?_)
      simp only [P, Rr, mem_ofPred_eq, not_forall, not_not] at ht
      obtain ⟨j, hj⟩ := ht
      rw [map_add, map_smul, smul_eq_mul] at hj
      exact mem_iUnion.2 ⟨j, by rw [mem_singleton_iff, eq_div_iff (hd0 j)]; linear_combination hj⟩
    have hoff : ∀ t : ℂ, ∀ᶠ t' in 𝓝[≠] t, t' ∉ P := fun t => by
      have h1 : ∀ᶠ t' in 𝓝 t, t' ∉ P \ {t} := (hfin.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with t' h2 h3 h4 using h2 ⟨h4, h3⟩
    have hUo : IsOpen {t : ℂ | o + t • d ∈ U} := hU.preimage cl
    have hdU : ∀ t : ℂ, o + t • d ∈ U → t ∉ P → DifferentiableAt ℂ f t := fun t ht h => by
      have h2 : DifferentiableAt ℂ (k s) (o + t • d) := ((hd s hs).differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds ⟨ht, not_not.1 h⟩)
      exact h2.comp t (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => o + t • d) t)
    have hlim : ∀ t : ℂ, ‖t‖ ≤ ρ → Tendsto f (𝓝[≠] t) (𝓝 (limUnder (𝓝[≠] t) f)) := fun t ht => by
      by_cases h : t ∈ P
      · refine Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under ?_ ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds (i1 t ht)), hoff t] with t' h1 h2 using hdU t' h1 h2
        · simp only [P, Rr, mem_ofPred_eq, not_forall, not_not] at h
          obtain ⟨j, hj⟩ := h
          obtain ⟨C, hC⟩ := hb s hs _ (i1 t ht) j (one_of hd0 hoG hj)
          refine ⟨C + ‖f t‖, ?_⟩
          rw [eventually_map]
          filter_upwards [mem_nhdsWithin_of_mem_nhds (cl.continuousAt.eventually hC), hoff t] with t' h1 h2
          exact (norm_sub_le _ _).trans (add_le_add (h1 (not_not.1 h2)) le_rfl)
      · have h1 := (i2 t ht h).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
        rwa [h1.limUnder_eq]
    let f' : ℂ → F := fun t => limUnder (𝓝[≠] t) f
    have i3 : ∀ t : ℂ, ‖t‖ ≤ ρ → t ∉ P → f' t = f t := fun t ht h => ((i2 t ht h).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))).limUnder_eq
    have i4 : ∀ t : ℂ, o + t • d ∈ U → t ∉ P → f' t = f t := fun t ht h => ((hdU t ht h).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))).limUnder_eq
    have hPc : ∀ t ∉ P, ∀ᶠ t' in 𝓝 t, t' ∉ P := fun t ht => hfin.isClosed.isOpen_compl.mem_nhds ht
    have i5 : ∀ t : ℂ, ‖t‖ ≤ ρ → ContinuousAt f' t := fun t ht => by
      have h1 : f' =ᶠ[𝓝[≠] t] f := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds (i1 t ht)), hoff t] with t' h1 h2 using i4 t' h1 h2
      have h2 : Tendsto f' (𝓝[≠] t) (𝓝 (f' t)) := (hlim t ht).congr' h1.symm
      exact continuousAt_iff_punctured_nhds.2 h2
    have hcau := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (R := ρ) (c := 0) (w := 0) (f := f') hfin.countable (Metric.mem_ball_self hρ)
      (fun t ht => (i5 t (mem_closedBall_zero_iff.1 ht)).continuousWithinAt) fun t ht => by
        have h1 := (mem_ball_zero_iff.1 ht.1).le
        refine (i2 t h1 ht.2).congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds (i1 t h1), hPc t ht.2] with t' h2 h3 using i4 t' h2 h3
    have h0 : f' 0 = k s o := by
      have h1 : o + (0 : ℂ) • d = o := by rw [zero_smul, add_zero]
      rw [i3 0 (by rw [norm_zero]; exact hρ.le) (by show ¬ (_ ∉ _); rw [h1]; exact not_not.2 hoR)]
      show k s (o + (0 : ℂ) • d) = _
      rw [h1]
    rw [h0] at hcau
    rw [← hcau]
    unfold cm
    congr 1
    refine circleIntegral.integral_congr hρ.le fun t ht => ?_
    show _ • f' t = _ • f t
    rw [i3 t (mem_sphere_zero_iff_norm.1 ht).le (not_not.2 ((b2 o hoN).1 t ht).2)]
  refine ⟨N, fun s => cm (k s) d ρ, hNo, Metric.mem_ball_self hη, hNU, e2, e1, fun s hs o ho => ?_⟩
  have hNR : IsOpen (N ∩ Rr α) := hNo.inter (Rr_open α)
  have hG : Dense (Rr (be α d)) := dense_Rr _ fun p => p.2
  have h1 : o ∈ closure ((N ∩ Rr α) ∩ Rr (be α d)) := hG.open_subset_closure_inter hNR ho
  have h2 : ContinuousWithinAt (fun o => k s o - cm (k s) d ρ o) ((N ∩ Rr α) ∩ Rr (be α d)) o :=
    ((((hd s hs).continuousOn.mono (inter_subset_inter_left _ hNU)) o ho).mono inter_subset_left).sub ((((e1 s hs).continuousOn.mono inter_subset_left) o ho).mono inter_subset_left)
  have h3 := h2.mem_closure (t := {0}) h1 fun o' h => sub_eq_zero.2 (key s hs o' h.1 h.2)
  rw [closure_singleton] at h3
  exact sub_eq_zero.1 h3

/-- a continuous map that is holomorphic off the hyperplanes is holomorphic -/
theorem cd (α : J → E →L[ℂ] ℂ) (hα : ∀ j, α j ≠ 0) {U : Set E} (hU : IsOpen U) {k : E → F} (hc : ContinuousOn k U) (hd : ContDiffOn ℂ 1 k (U ∩ Rr α)) : ContDiffOn ℂ 1 k U := by
  intro x hx
  obtain ⟨N, g, h1, h2, h3, -, h5, h6⟩ := loc (S := Unit) (T := univ) (k := fun _ => k) α hα hU ((hc.mono inter_subset_left).comp continuousOn_snd fun q hq => hq.2) (fun _ _ => hd)
    (fun _ _ x hx j _ => ⟨‖k x‖ + 1, by
      filter_upwards [((hc.continuousAt (hU.mem_nhds hx)).norm.eventually (gt_mem_nhds (lt_add_one _)))] with y hy _ using le_of_lt hy⟩) hx
  have h7 : ∀ o ∈ N, k o = g () o := fun o ho => by
    have k1 : o ∈ closure (N ∩ Rr α) := (dense_Rr α hα).open_subset_closure_inter h1 ho
    have k2 : ContinuousWithinAt (fun o => k o - g () o) (N ∩ Rr α) o := (((hc.mono h3) o ho).sub ((h5 () trivial).continuousOn o ho)).mono inter_subset_left
    have k3 := k2.mem_closure (t := {0}) k1 fun o' h => sub_eq_zero.2 (h6 () trivial o' h)
    rw [closure_singleton] at k3
    exact sub_eq_zero.1 k3
  exact (((h5 () trivial).congr h7).contDiffAt (h1.mem_nhds h2)).contDiffWithinAt

/-- **THE EXTENSION**, on a set of pairs that is open in the second variable -/
theorem ext (α : J → E →L[ℂ] ℂ) (hα : ∀ j, α j ≠ 0) {D : Set (S × E)} (hD : ∀ q ∈ D, ∃ T U, q.1 ∈ T ∧ q.2 ∈ U ∧ IsOpen U ∧ T ×ˢ U ⊆ D ∧ T ×ˢ U ∈ 𝓝[D] q) {k : S × E → F} (hc : ContinuousOn k (D ∩ {q | q.2 ∈ Rr α}))
    (hd : ∀ s, ∀ U, IsOpen U → (∀ x ∈ U, (s, x) ∈ D) → ContDiffOn ℂ 1 (fun x => k (s, x)) (U ∩ Rr α)) (hb : ∀ q ∈ D, ∀ j, One α q.2 j → ∃ C : ℝ, ∀ᶠ y in 𝓝 q.2, y ∈ Rr α → ‖k (q.1, y)‖ ≤ C) :
    ∃ k' : S × E → F, ContinuousOn k' D ∧ ∀ q ∈ D, q.2 ∈ Rr α → k' q = k q := by
  refine ⟨extendFrom (D ∩ {q | q.2 ∈ Rr α}) k, ?_, ?_⟩
  · have hcl : D ⊆ closure (D ∩ {q | q.2 ∈ Rr α}) := fun q hq => by
      obtain ⟨T, U, h1, h2, h3, h4, -⟩ := hD q hq
      have k1 : q.2 ∈ closure (U ∩ Rr α) := (dense_Rr α hα).open_subset_closure_inter h3 h2
      have k2 : (fun x => ((q.1, x) : S × E)) q.2 ∈ closure ((fun x => ((q.1, x) : S × E)) '' (U ∩ Rr α)) := image_closure_subset_closure_image (by fun_prop) ⟨_, k1, rfl⟩
      refine closure_mono ?_ k2
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨h4 ⟨h1, hx.1⟩, hx.2⟩
    refine continuousOn_extendFrom hcl fun q hq => ?_
    obtain ⟨T, U, h1, h2, h3, h4, h5⟩ := hD q hq
    obtain ⟨N, g, n1, n2, n3, n4, -, n6⟩ := loc (T := T) (k := fun s x => k (s, x)) α hα h3 (hc.mono fun p hp => ⟨h4 ⟨hp.1, hp.2.1⟩, hp.2.2⟩) (fun s hs => hd s U h3 fun x hx => h4 ⟨hs, hx⟩)
      (fun s hs x hx j hj => hb (s, x) (h4 ⟨hs, hx⟩) j hj) h2
    refine ⟨g q.1 q.2, ?_⟩
    have k1 : Tendsto (fun q : S × E => g q.1 q.2) (𝓝[T ×ˢ N] q) (𝓝 (g q.1 q.2)) := n4 q ⟨h1, n2⟩
    have k2 : T ×ˢ N ∈ 𝓝[D ∩ {q | q.2 ∈ Rr α}] q := by
      have k3 : {q : S × E | q.2 ∈ N} ∈ 𝓝[D] q := mem_nhdsWithin_of_mem_nhds ((n1.preimage continuous_snd).mem_nhds n2)
      refine nhdsWithin_mono q inter_subset_left ?_
      filter_upwards [h5, k3] with p hp hp' using ⟨hp.1, hp'⟩
    have k4 : 𝓝[D ∩ {q | q.2 ∈ Rr α}] q ≤ 𝓝[T ×ˢ N] q := nhdsWithin_le_of_mem k2
    refine (k1.mono_left k4).congr' ?_
    filter_upwards [k2, self_mem_nhdsWithin] with p hp hp' using (n6 p.1 hp.1 p.2 ⟨hp.2, hp'.2⟩).symm
  · exact fun q hq hR => extendFrom_extends hc q ⟨hq, hR⟩

end

end HART
