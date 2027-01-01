/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.StDerivBdd

@[expose] public section

/-! Lemma 8.8: the lift of one segment to `{u > 0}`, between arbitrary positive heights, and its uniqueness.
HAND PROOF. Near a point of `{u > 0}` the function `F` with `Im F = u` is a local coordinate `G` (`chart`). A curve `γ` in `{u > 0}` with `F(γ(t)) = v + t w` is continued by the local inverse of `G` (`Part.extend`).
Let `T` be the supremum of the times in `[0, 1]` that have a lift. On the segment `u ≥ c > 0`, so the speed `|w| / |F'|` is bounded and the ends stay in a compact disc. They do not approach a pole `q`: there `|F'| ≥ const |p - q|^{-2}`, so the
`|dF|`-length bounds `1 / |γ - q|` (`Part.off_pole`). So the ends have an accumulation point; it is no pole, and it has the height `u(p₀) + T Im w > 0`. The chart at this point continues a lift beyond `T`; hence `T = 1` is reached (`lift_ex`).
Two lifts agree at the end: where they agree they are both `G⁻¹(v + t w)` for a short time (`lift_uniq`).
FIDELITY STATEMENT. The sentence of the paper is: "finite |dF|-length precludes approaching poles since |w| → ∞, and any accumulation point at positive height permits continuation". `Pot φ Pole u`: `u` is locally `|Im G|`, `G'² = φ`; `Bnd`: the growth of `φ` where `u ≥ c` and at the poles.
`LTr Pole u p₀ w γ`: `γ` is the lift of `t ↦ v + t w`, `0 ≤ t ≤ 1`, from `p₀`. No cited theorem. -/
namespace MilnorFibres.HalfPlanes
open Complex Set MeasureTheory Filter Topology Metric PLZ1
open scoped NNReal

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

/-- the line `t ↦ v + t w`, lifted to `{u > 0}` -/
structure LTr (Pole : Set ℂ) (u : ℂ → ℝ) (p₀ w : ℂ) (γ : ℝ → ℂ) : Prop where
  zero : γ 0 = p₀
  der : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt γ (w / gp u (γ t)) (Icc 0 1) t
  up : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ Up Pole u ∧ u (γ t) = u p₀ + t * w.im

theorem LTr.cont {p₀ w : ℂ} {γ : ℝ → ℂ} (h : LTr Pole u p₀ w γ) : ContinuousOn γ (Icc 0 1) := fun t ht => (h.der t ht).continuousWithinAt

theorem gp_sq (hP : Pot φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) : gp u p ^ 2 = φ p := by
  obtain ⟨r, hr, G, hG⟩ := hP.pos hp
  exact (hG p (mem_ball_self hr)).2.2.1

theorem gp_ne (hP : Pot φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) : gp u p ≠ 0 := fun h =>
  hP.ne_zero hp (by rw [← gp_sq hP hp, h]; simp)

theorem seg_low {v a c t : ℝ} (h0 : c ≤ v) (h1 : c ≤ v + a) (ht : t ∈ Icc (0:ℝ) 1) : c ≤ v + t * a := by
  have h2 : v + t * a = (1 - t) * v + t * (v + a) := by ring
  have h3 : c = (1 - t) * c + t * c := by ring
  rw [h2, h3]
  exact add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 ht.2)) (mul_le_mul_of_nonneg_left h1 ht.1)

/-- **the coordinate `F` near a point of `{u > 0}`**, with its inverse `e` -/
theorem chart (hP : Pot φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) :
    ∃ r > 0, ∃ ε > 0, ∃ G e : ℂ → ℂ, (∀ q ∈ ball p r, q ∈ Up Pole u ∧ HasDerivAt G (gp u q) q ∧ u q = (G q).im ∧ e (G q) = q) ∧
      ∀ z ∈ ball (G p) ε, e z ∈ ball p r ∧ G (e z) = z ∧ HasDerivAt e (gp u (e z))⁻¹ z := by
  obtain ⟨r, hr, G, hG⟩ := hP.pos hp
  have hGd : DifferentiableOn ℂ G (ball p r) := fun q hq => (hG q hq).2.1.differentiableAt.differentiableWithinAt
  have hs : HasStrictDerivAt G (gp u p) p := by
    have := (hGd.analyticAt (ball_mem_nhds p hr)).hasStrictDerivAt
    rwa [(hG p (mem_ball_self hr)).2.1.deriv] at this
  have hsf := hs.hasStrictFDerivAt_equiv (gp_ne hP hp)
  let E := hsf.toOpenPartialHomeomorph G
  have hE : ∀ q, E q = G q := fun q => rfl
  have hpE : p ∈ E.source := hsf.mem_toOpenPartialHomeomorph_source
  obtain ⟨r', hr', hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (E.open_source.mem_nhds hpE) (ball_mem_nhds p hr))
  have hc : ContinuousAt E.symm (G p) := E.continuousAt_symm (E.map_source hpE)
  have hsp : E.symm (G p) = p := E.left_inv hpE
  have ev : ∀ᶠ z in 𝓝 (G p), z ∈ E.target ∧ E.symm z ∈ ball p r' :=
    (show ∀ᶠ z in 𝓝 (G p), z ∈ E.target from E.open_target.mem_nhds (E.map_source hpE)).and (hc.eventually (by rw [hsp]; exact ball_mem_nhds p hr'))
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff_ball.1 ev
  refine ⟨r', hr', ε, hε, G, E.symm, fun q hq => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := hb hq
    obtain ⟨a1, a2, -, -, a5, -⟩ := hG q h2
    exact ⟨a1, a2, a5, E.left_inv h1⟩
  · obtain ⟨h1, h2⟩ := hev z hz
    obtain ⟨-, h4⟩ := hb h2
    obtain ⟨a1, a2, -⟩ := hG _ h4
    exact ⟨h2, E.right_inv h1, E.hasDerivAt_symm h1 (gp_ne hP a1) a2⟩

/-- a lift up to the time `τ` -/
structure Part (Pole : Set ℂ) (u : ℂ → ℝ) (p₀ w : ℂ) (τ : ℝ) (γ : ℝ → ℂ) : Prop where
  zero : γ 0 = p₀
  der : ∀ t ∈ Icc (0:ℝ) τ, HasDerivWithinAt γ (w / gp u (γ t)) (Icc 0 τ) t
  up : ∀ t ∈ Icc (0:ℝ) τ, γ t ∈ Up Pole u ∧ u (γ t) = u p₀ + t * w.im

theorem Part.mono {p₀ w : ℂ} {τ σ : ℝ} {γ : ℝ → ℂ} (h : Part Pole u p₀ w τ γ) (hs : σ ≤ τ) : Part Pole u p₀ w σ γ :=
  ⟨h.zero, fun t ht => (h.der t ⟨ht.1, ht.2.trans hs⟩).mono (Icc_subset_Icc le_rfl hs), fun t ht => h.up t ⟨ht.1, ht.2.trans hs⟩⟩

/-- **continuation by a chart** that contains the end -/
theorem Part.extend {p₀ w p : ℂ} {τ η r ε : ℝ} {γ : ℝ → ℂ} (h : Part Pole u p₀ w τ γ) (hτ : 0 ≤ τ) (hη : 0 ≤ η) {G e : ℂ → ℂ}
    (h1 : ∀ q ∈ ball p r, q ∈ Up Pole u ∧ HasDerivAt G (gp u q) q ∧ u q = (G q).im ∧ e (G q) = q)
    (h2 : ∀ z ∈ ball (G p) ε, e z ∈ ball p r ∧ G (e z) = z ∧ HasDerivAt e (gp u (e z))⁻¹ z)
    (h3 : γ τ ∈ ball p r) (h4 : ∀ s ∈ Icc 0 η, G (γ τ) + s * w ∈ ball (G p) ε) : ∃ γ', Part Pole u p₀ w (τ + η) γ' := by
  let β : ℝ → ℂ := fun t => e (G (γ τ) + ((t - τ : ℝ) : ℂ) * w)
  let γ' : ℝ → ℂ := fun t => if t ≤ τ then γ t else β t
  have hβ : β τ = γ τ := by simp only [β, sub_self, Complex.ofReal_zero, zero_mul, add_zero]; exact (h1 _ h3).2.2.2
  have e1 : ∀ t ∈ Icc 0 τ, γ' t = γ t := fun t ht => if_pos ht.2
  have e2 : ∀ t ∈ Icc τ (τ + η), γ' t = β t := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · subst h; simp only [γ']; rw [if_pos le_rfl, hβ]
    · exact if_neg (not_le.2 h)
  have hin : ∀ t ∈ Icc τ (τ + η), G (γ τ) + ((t - τ : ℝ) : ℂ) * w ∈ ball (G p) ε := fun t ht => h4 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have d2 : ∀ t ∈ Icc τ (τ + η), HasDerivAt β (w / gp u (β t)) t := fun t ht => by
    have k1 := (h2 _ (hin t ht)).2.2
    have k2 : HasDerivAt (fun t : ℝ => G (γ τ) + ((t - τ : ℝ) : ℂ) * w) w t := by
      have := ((((hasDerivAt_id t).sub_const τ).ofReal_comp).mul_const w).const_add (G (γ τ))
      simpa using this
    have k3 := k1.scomp t k2
    refine k3.congr_deriv ?_
    rw [smul_eq_mul, div_eq_mul_inv]
  have hU : Icc 0 (τ + η) = Icc 0 τ ∪ Icc τ (τ + η) := (Icc_union_Icc_eq_Icc hτ (by linarith)).symm
  refine ⟨γ', (e1 0 ⟨le_rfl, hτ⟩).trans h.zero, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hU]
    refine HasDerivWithinAt.union ?_ ?_
    · by_cases h5 : t ∈ Icc 0 τ
      · rw [e1 t h5]; exact (h.der t h5).congr e1 (e1 t h5)
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
    · by_cases h5 : t ∈ Icc τ (τ + η)
      · rw [e2 t h5]; exact (d2 t h5).hasDerivWithinAt.congr e2 (e2 t h5)
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · rw [hU] at ht
    rcases ht with ht | ht
    · rw [e1 t ht]; exact h.up t ht
    · rw [e2 t ht]
      obtain ⟨k1, k2, -⟩ := h2 _ (hin t ht)
      obtain ⟨k3, -, k4, -⟩ := h1 _ k1
      refine ⟨k3, k4.trans ?_⟩
      show (G (e _)).im = _
      rw [k2, Complex.add_im, ← (h1 _ h3).2.2.1, (h.up τ ⟨hτ, le_rfl⟩).2, Complex.im_ofReal_mul]
      ring

/-- the bound of the speed where `u ≥ c` -/
theorem speed (hP : Pot φ Pole u) {K c : ℝ} (hK0 : 0 ≤ K) (hK : ∀ p, p ∉ Pole → c ≤ u p → 1 ≤ K * ‖φ p‖ ∧ ‖deriv φ p‖ ^ 2 ≤ K * ‖φ p‖ ^ 3) (w : ℂ) {p : ℂ} (hp : p ∈ Up Pole u) (hc : c ≤ u p) :
    ‖w / gp u p‖ ≤ ‖w‖ * Real.sqrt K := by
  have h1 := (hK p hp.1 hc).1
  rw [← gp_sq hP hp, norm_pow] at h1
  have hg : 0 < ‖gp u p‖ := norm_pos_iff.2 (gp_ne hP hp)
  rw [norm_div, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  exact h1

/-- **finite length precludes approaching a pole**: `1 / (γ - q)` has a bounded derivative -/
theorem Part.off_pole (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {c : ℝ} (hc : 0 < c) {q : ℂ} (hq : q ∈ Pole) (p₀ w : ℂ) :
    ∃ A : ℝ, ∀ τ ∈ Icc (0:ℝ) 1, ∀ γ, Part Pole u p₀ w τ γ → (∀ t ∈ Icc 0 τ, c ≤ u (γ t)) → ‖(γ τ - q)⁻¹‖ ≤ A := by
  obtain ⟨K, hK0, hK⟩ := hB.low c hc
  obtain ⟨C, hC0, hC⟩ := hB.pole q hq
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1 hC
  -- one constant for all points
  have hall : ∀ p ∈ Up Pole u, c ≤ u p → 1 ≤ (C + K / δ ^ 4) * ‖p - q‖ ^ 4 * ‖φ p‖ := fun p hp hu => by
    have hne : p ≠ q := fun h => hp.1 (h ▸ hq)
    by_cases h : p ∈ ball q δ
    · refine (hd p h hne).trans ?_
      gcongr
      have : 0 ≤ K / δ ^ 4 := by positivity
      linarith
    · have h1 : δ ≤ ‖p - q‖ := by rw [mem_ball, not_lt, dist_eq_norm] at h; exact h
      refine (hK p hp.1 hu).1.trans ?_
      gcongr
      have h2 : δ ^ 4 ≤ ‖p - q‖ ^ 4 := by gcongr
      calc K = K / δ ^ 4 * δ ^ 4 := by field_simp
        _ ≤ K / δ ^ 4 * ‖p - q‖ ^ 4 := by gcongr
        _ ≤ (C + K / δ ^ 4) * ‖p - q‖ ^ 4 := by gcongr; linarith
  set A := C + K / δ ^ 4 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨‖(p₀ - q)⁻¹‖ + ‖w‖ * Real.sqrt A, fun τ hτ γ h hu => ?_⟩
  have hne : ∀ t ∈ Icc 0 τ, γ t - q ≠ 0 := fun t ht h0 => (h.up t ht).1.1 (sub_eq_zero.1 h0 ▸ hq)
  have hder : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t => (γ t - q)⁻¹) (-(w / gp u (γ t)) / (γ t - q) ^ 2) (Icc 0 τ) t := fun t ht =>
    ((h.der t ht).sub_const q).inv (hne t ht)
  have hbd : ∀ t ∈ Icc 0 τ, ‖-(w / gp u (γ t)) / (γ t - q) ^ 2‖ ≤ ‖w‖ * Real.sqrt A := fun t ht => by
    have hU := (h.up t ht).1
    have h1 := hall _ hU (hu t ht)
    rw [← gp_sq hP hU, norm_pow] at h1
    have hg : 0 < ‖gp u (γ t)‖ := norm_pos_iff.2 (gp_ne hP hU)
    have hz : 0 < ‖γ t - q‖ := norm_pos_iff.2 (hne t ht)
    have h2 : (‖gp u (γ t)‖ * ‖γ t - q‖ ^ 2)⁻¹ ≤ Real.sqrt A := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1:ℝ) ≤ _ := h1
        _ = _ := by ring
    rw [norm_div, norm_neg, norm_div, norm_pow, div_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h5 := (convex_Icc (0:ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (left_mem_Icc.2 hτ.1) (right_mem_Icc.2 hτ.1)
  rw [h.zero, sub_zero, Real.norm_of_nonneg hτ.1] at h5
  have h6 : ‖w‖ * Real.sqrt A * τ ≤ ‖w‖ * Real.sqrt A := mul_le_of_le_one_right (by positivity) hτ.2
  have h7 := norm_le_norm_add_norm_sub' (γ τ - q)⁻¹ (p₀ - q)⁻¹
  linarith

/-- **the lift exists** -/
theorem lift_ex (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p₀ : ℂ} (hp : p₀ ∈ Up Pole u) {w : ℂ} (hw : 0 < u p₀ + w.im) :
    ∃ γ, LTr Pole u p₀ w γ := by
  set c := min (u p₀) (u p₀ + w.im) with hcd
  have hc : 0 < c := lt_min hp.2 hw
  have low : ∀ t ∈ Icc (0:ℝ) 1, c ≤ u p₀ + t * w.im := fun t ht => seg_low (min_le_left _ _) (min_le_right _ _) ht
  obtain ⟨K, hK0, hK⟩ := hB.low c hc
  let S : Set ℝ := {τ | τ ∈ Icc (0:ℝ) 1 ∧ ∃ γ, Part Pole u p₀ w τ γ}
  have h0 : (0:ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ => p₀, rfl, fun t ht => ?_, fun t ht => ?_⟩
    · rw [Icc_self] at ht ⊢; rw [mem_singleton_iff.1 ht]; first | exact HasFDerivWithinAt.singleton | exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton | exact HasDerivWithinAt.singleton | (simp [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_iff_isLittleO])
    · rw [Icc_self] at ht; rw [mem_singleton_iff.1 ht]; exact ⟨hp, by simp⟩
  have hSb : BddAbove S := ⟨1, fun τ hτ => hτ.1.2⟩
  suffices h1 : (1:ℝ) ∈ S by
    obtain ⟨-, γ, h⟩ := h1
    exact ⟨γ, h.zero, h.der, h.up⟩
  obtain ⟨τ, -, hτT, hτS⟩ := exists_seq_tendsto_sSup ⟨0, h0⟩ hSb
  set T := sSup S with hT
  have hT0 : 0 ≤ T := le_csSup hSb h0
  have hT1 : T ≤ 1 := csSup_le ⟨0, h0⟩ fun τ hτ => hτ.1.2
  choose hτI γ hγ using hτS
  have hlow : ∀ n, ∀ t ∈ Icc 0 (τ n), c ≤ u (γ n t) := fun n t ht => by rw [((hγ n).up t ht).2]; exact low t ⟨ht.1, ht.2.trans (hτI n).2⟩
  have hend : ∀ n, τ n ∈ Icc 0 (τ n) := fun n => right_mem_Icc.2 (hτI n).1
  -- the ends are in a disc
  have hdisc : ∀ n, γ n (τ n) ∈ closedBall p₀ (‖w‖ * Real.sqrt K) := fun n => by
    have h5 := (convex_Icc (0:ℝ) (τ n)).norm_image_sub_le_of_norm_hasDerivWithin_le (hγ n).der
      (fun t ht => speed hP hK0 hK w ((hγ n).up t ht).1 (hlow n t ht)) (left_mem_Icc.2 (hτI n).1) (hend n)
    rw [(hγ n).zero, sub_zero, Real.norm_of_nonneg (hτI n).1] at h5
    rw [mem_closedBall, dist_eq_norm]
    exact h5.trans (mul_le_of_le_one_right (by positivity) (hτI n).2)
  obtain ⟨p, -, ν, hν, hlim⟩ := (isCompact_closedBall p₀ (‖w‖ * Real.sqrt K)).tendsto_subseq hdisc
  have hτν : Tendsto (fun n => τ (ν n)) atTop (𝓝 T) := hτT.comp hν.tendsto_atTop
  -- the accumulation point is no pole
  have hpP : p ∉ Pole := fun hq => by
    obtain ⟨A, hA⟩ := Part.off_pole hP hB hc hq p₀ w
    have h2 : ∀ n, 1 ≤ A * ‖γ (ν n) (τ (ν n)) - p‖ := fun n => by
      have h3 := hA _ (hτI (ν n)) _ (hγ (ν n)) (hlow (ν n))
      have hz : 0 < ‖γ (ν n) (τ (ν n)) - p‖ := norm_pos_iff.2 fun h => ((hγ (ν n)).up _ (hend _)).1.1 (sub_eq_zero.1 h ▸ hq)
      rwa [norm_inv, inv_le_iff_one_le_mul₀ hz] at h3
    have h3 : Tendsto (fun n => A * ‖γ (ν n) (τ (ν n)) - p‖) atTop (𝓝 (A * ‖p - p‖)) := ((hlim.sub_const p).norm).const_mul A
    have h4 := ge_of_tendsto' h3 h2
    rw [sub_self, norm_zero, mul_zero] at h4
    exact absurd h4 (by norm_num)
  -- its height
  have hup : u p = u p₀ + T * w.im := by
    refine tendsto_nhds_unique ((hP.contAt hpP).tendsto.comp hlim) ?_
    refine Tendsto.congr (fun n => (((hγ (ν n)).up _ (hend _)).2).symm) ?_
    exact (hτν.mul_const _).const_add _
  have hpU : p ∈ Up Pole u := ⟨hpP, by rw [hup]; exact hc.trans_le (low T ⟨hT0, hT1⟩)⟩
  obtain ⟨r, hr, ε, hε, G, e, h1, h2⟩ := chart hP hpU
  set η := ε / (2 * (‖w‖ + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηw : η * ‖w‖ < ε / 2 := by
    have : η * (‖w‖ + 1) = ε / 2 := by rw [hη]; field_simp
    nlinarith [norm_nonneg w]
  have hGc : Tendsto (fun n => G (γ (ν n) (τ (ν n)))) atTop (𝓝 (G p)) := ((h1 p (mem_ball_self hr)).2.1.continuousAt.tendsto).comp hlim
  obtain ⟨n, k1, k2, k3⟩ := ((hlim.eventually (ball_mem_nhds p hr)).and ((hGc.eventually (ball_mem_nhds (G p) (half_pos hε))).and (hτν.eventually (lt_mem_nhds (show T - η < T by linarith))))).exists
  obtain ⟨γ', h'⟩ := (hγ (ν n)).extend (hτI (ν n)).1 hη0.le h1 h2 k1 fun s hs => by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    have k4 : ‖(s:ℂ) * w‖ ≤ η * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    rw [dist_eq_norm] at k2
    calc _ ≤ ‖G (γ (ν n) (τ (ν n))) - G p‖ + ‖(s:ℂ) * w‖ := norm_add_le _ _
      _ < ε := by linarith
  by_cases h5 : 1 ≤ τ (ν n) + η
  · exact ⟨⟨zero_le_one, le_rfl⟩, γ', h'.mono h5⟩
  · exfalso
    have : τ (ν n) + η ≤ T := le_csSup hSb ⟨⟨by linarith [(hτI (ν n)).1], (not_le.1 h5).le⟩, γ', h'⟩
    linarith

/-- **two lifts have the same end** -/
theorem lift_uniq (hP : Pot φ Pole u) {p₀ w : ℂ} {γ γ' : ℝ → ℂ} (h : LTr Pole u p₀ w γ) (h' : LTr Pole u p₀ w γ') : γ 1 = γ' 1 := by
  suffices key : Icc (0:ℝ) 1 ⊆ {t | γ t = γ' t} from key ⟨zero_le_one, le_rfl⟩
  refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (h.zero.trans h'.zero.symm) ?_
  · have : {t | γ t = γ' t} ∩ Icc 0 1 = Icc 0 1 ∩ (fun t => γ t - γ' t) ⁻¹' {0} := by
      ext t; simp [and_comm, sub_eq_zero]
    rw [this]
    exact (h.cont.sub h'.cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  · rintro t ⟨ht1, ht2⟩ y hy
    have ht1 : γ t = γ' t := ht1
    have htI := Ico_subset_Icc_self ht2
    obtain ⟨r, hr, -, -, G, e, h1, -⟩ := chart hP (h.up t htI).1
    have ev : ∀ᶠ s in 𝓝[Icc 0 1] t, γ s ∈ ball (γ t) r ∧ γ' s ∈ ball (γ t) r :=
      ((h.cont t htI).eventually (ball_mem_nhds _ hr)).and ((h'.cont t htI).eventually (by rw [← ht1]; exact ball_mem_nhds _ hr))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
    obtain ⟨ε, hε, hev⟩ := ev
    set z := min (min y 1) (t + ε / 2) with hz
    have htz : t < z := lt_min (lt_min hy ht2.2) (by linarith)
    have hz1 : z ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hin : ∀ s ∈ Icc t z, γ s ∈ ball (γ t) r ∧ γ' s ∈ ball (γ t) r := fun s hs => by
      refine hev ?_ ⟨ht2.1.trans hs.1, hs.2.trans hz1⟩
      have := hs.2.trans (min_le_right _ _)
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith
    -- both are the line in the coordinate
    have line : ∀ β, LTr Pole u p₀ w β → β t = γ t → (∀ s ∈ Icc t z, β s ∈ ball (γ t) r) → G (β z) - z * w = G (γ t) - t * w := fun β hβ hβt hβb => by
      have hsub : Icc t z ⊆ Icc 0 1 := Icc_subset_Icc ht2.1 hz1
      have hd : ∀ s ∈ Icc t z, HasDerivWithinAt (fun s : ℝ => G (β s) - s * w) 0 (Icc t z) s := fun s hs => by
        obtain ⟨a1, a2, -⟩ := h1 _ (hβb s hs)
        have a3 := a2.comp_hasDerivWithinAt s ((hβ.der s (hsub hs)).mono hsub)
        have a4 : HasDerivWithinAt (fun s : ℝ => (s:ℂ) * w) w (Icc t z) s := by
          simpa using (((hasDerivAt_id s).ofReal_comp).mul_const w).hasDerivWithinAt (s := Icc t z)
        refine (a3.sub a4).congr_deriv ?_
        rw [mul_div_cancel₀ _ (gp_ne hP a1), sub_self]
      have a5 := (convex_Icc t z).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun _ _ => by simp) (left_mem_Icc.2 htz.le) (right_mem_Icc.2 htz.le)
      rw [zero_mul] at a5
      have a6 := sub_eq_zero.1 (norm_le_zero_iff.1 a5)
      rw [hβt] at a6
      exact a6
    refine ⟨z, ?_, htz, (min_le_left _ _).trans (min_le_left _ _)⟩
    have b1 := line γ h rfl fun s hs => (hin s hs).1
    have b2 := line γ' h' ht1.symm fun s hs => (hin s hs).2
    have b3 : G (γ z) = G (γ' z) := sub_left_injective (b1.trans b2.symm)
    have hzI : z ∈ Icc t z := right_mem_Icc.2 htz.le
    show γ z = γ' z
    rw [← (h1 _ (hin z hzI).1).2.2.2, b3, (h1 _ (hin z hzI).2).2.2.2]

end MilnorFibres.HalfPlanes
