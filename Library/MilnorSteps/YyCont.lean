/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.InnerSmulSmul
public import Library.MilnorSteps.LmApply
public import Library.MilnorSteps.SphInt

@[expose] public section

/-!
# From the model at an `A₃` point to classes in the homology of a level set

HAND PROOF. (1) `yy` is the affine coordinate `p/λ(p) - x₀` in the kernel of the linear form `λ`, `λ(x₀) = 1`; so `p = λ(p)(x₀ + yy(p))`. `dl τ` is the weighted dilation `(τ z, τ² y)`. (2) `glob`: let `F` be homogeneous of degree `D`, with the normal form `z⁴ + ∑ y_i²` in a chart at `x₀`, and let `Φ = F - s⁴ f / f(x₀)` with a small `s > 0`. In the coordinates `dl s` of the chart `Φ(x₀ + y) = s⁴ (z⁴ - 1 + ∑ y_i² + d)` with an error `d` that is small on a fixed box. With `ϖ^D = s⁴` the map `ψ(p) = (z, y; λ(p) ϖ)` carries the part of the level set `{Φ = 1}` over the box near to the model space. The two spheres of the model (`model`) are in the box, and with the inverse map and a small correction of the last coordinate they give two spheres in the level set. The dual map of the model, composed with `ψ` and the correction and extended by `∞`, is a map of the level set to a sphere; it is continuous because the part over the box is closed and the dual map is `∞` near its boundary. On the two spheres the corrections cancel, so the composed maps are those of the model. So the pairing of each class with its own dual map is `± 1`, and the pairing of the first class with the second dual map is 0. An element `ν` that is not in the scalar subgroup moves the small neighbourhood of the line of `x₀` off itself, so its images of the spheres go to `∞` and all these pairings are 0. An element `r ≠ 1` of the subgroup that acts by scalars multiplies the last coordinate by a root of unity `≠ 1`; then the composed map omits a point of the sphere, so the pairing is 0.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

namespace PLTOP

open Topology OnePoint Set Filter Complex N3LAT N3RATL

section

variable {D m : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable (lm : V →L[ℂ] ℂ) (x0 : V)

/-- the complement `ker λ` of the line -/
abbrev Tk : Type := LinearMap.ker (lm : V →ₗ[ℂ] ℂ)

variable {lm x0}

/-- the affine coordinate `p/λ(p) - x` -/
noncomputable def yy (hx : lm x0 = 1) (p : V) : Tk lm := (lm p)⁻¹ • ⟨p - lm p • x0, by
  rw [LinearMap.mem_ker]; change lm (p - lm p • x0) = 0; rw [map_sub, _root_.map_smul, hx, smul_eq_mul, mul_one, sub_self]⟩

theorem yy_cont (hx : lm x0 = 1) : ContinuousOn (yy hx) {p | lm p ≠ 0} :=
  (lm.continuous.continuousOn.inv₀ fun p hp => hp).smul (Continuous.continuousOn (Continuous.subtype_mk (by fun_prop) _))

theorem yy_eq (hx : lm x0 = 1) {p : V} (hp : lm p ≠ 0) : p = lm p • (x0 + (yy hx p : V)) := by
  change p = lm p • (x0 + (lm p)⁻¹ • (p - lm p • x0))
  rw [smul_add, smul_inv_smul₀ hp, add_sub_cancel]

theorem yy_smul (hx : lm x0 = 1) {c : ℂ} (hc : c ≠ 0) (y : Tk lm) : lm (c • (x0 + (y : V))) = c ∧ yy hx (c • (x0 + (y : V))) = y := by
  have h1 : lm (y : V) = 0 := y.2
  have h2 : lm (c • (x0 + (y : V))) = c := by rw [_root_.map_smul, map_add, hx, h1, add_zero, smul_eq_mul, mul_one]
  refine ⟨h2, Subtype.ext ?_⟩
  change (lm (c • (x0 + (y : V))))⁻¹ • (c • (x0 + (y : V)) - lm (c • (x0 + (y : V))) • x0) = y
  rw [h2, smul_add, add_sub_cancel_left, inv_smul_smul₀ hc]

/-- the weighted dilation -/
noncomputable def dl (τ : ℂ) (p : ℂ × (Fin m → ℂ)) : ℂ × (Fin m → ℂ) := (τ * p.1, fun i => τ ^ 2 * p.2 i)

theorem dl_cont (τ : ℂ) : Continuous (dl (m := m) τ) := by unfold dl; fun_prop

theorem dl_inv {τ : ℂ} (h : τ ≠ 0) (p : ℂ × (Fin m → ℂ)) : dl τ⁻¹ (dl τ p) = p ∧ dl τ (dl τ⁻¹ p) = p := by
  constructor <;> refine Prod.ext ?_ (funext fun i => ?_) <;> simp [dl, h]

/-- a box -/
def Ar (R : ℝ) : Set (ℂ × (Fin m → ℂ)) := {p | ‖p.1‖ ≤ R ∧ ∀ i, ‖p.2 i‖ ≤ R}

theorem Ar_eq (R : ℝ) (hR : 0 ≤ R) : Ar (m := m) R = Metric.closedBall 0 R := by
  ext p; rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hR]; rfl

/-- one step of the globalisation: from the smallness of the scale to the maps in homology -/
theorem glob [FiniteDimensional ℂ V] (hD : D ≠ 0) (hm : Module.finrank ℝ (Nn m) = m + 1) (hx : lm x0 = 1) {F f : V → ℂ} (hf : Continuous f)
    (homF : ∀ (c : ℂ) p, F (c • p) = c ^ D * F p) (homf : ∀ (c : ℂ) p, f (c • p) = c ^ D * f p) (hf0 : f x0 ≠ 0)
    (φ : OpenPartialHomeomorph (Tk lm) (ℂ × (Fin m → ℂ))) (h0 : (0 : Tk lm) ∈ φ.source) (h00 : φ 0 = 0)
    (hφ : ∀ y ∈ φ.source, F (x0 + (y : V)) = (φ y).1 ^ 4 + ∑ i, (φ y).2 i ^ 2)
    {G : Type} [Group G] [Finite G] [DistribMulAction G V] [UA G V] (if' : ∀ (g : G) p, f (g • p) = f p)
    (C : Subgroup G) (hC : ∀ r ∈ C, ∃ c : ℂ, (∀ p : V, r • p = c • p) ∧ (c = 1 → r = 1)) (hν : ∀ ν ∉ C, ∀ c : ℂ, ν • x0 ≠ c • x0) :
    ∃ e > (0 : ℝ), ∀ s : ℝ, 0 < s → s < e → ∀ Φ : V → ℂ, (∀ p, Φ p = F p + (-(s : ℂ) ^ 4 / f x0) * f p) → ∀ [Iv G Φ] (ac : G → C(Lv Φ, Lv Φ)), (∀ g p, (ac g p).1 = g • p.1) →
      ∃ (w : Fin 2 → Hh (m + 1) (Lv Φ)) (t : Fin 2 → (Hh (m + 1) (Lv Φ) →+ ℤ)), (∀ ν ∉ C, ∀ i j, t i (hh (m + 1) (ac ν) (w j)) = 0) ∧
        (∀ i, (t i (hh (m + 1) (ac 1) (w i)) = 1 ∨ t i (hh (m + 1) (ac 1) (w i)) = -1) ∧ ∀ r ∈ C, r ≠ 1 → t i (hh (m + 1) (ac r) (w i)) = 0) ∧
        ∀ r ∈ C, t 1 (hh (m + 1) (ac r) (w 0)) = 0 := by
  classical
  obtain ⟨q, w, qs, qb, qo, qc⟩ := model (m := m) hD
  have hw1 : ∀ i, Continuous fun v => (w i v).1.1 := fun i => (continuous_fst.comp continuous_subtype_val).comp (w i).continuous
  have hGn : ∀ p : Mo D m, Gs p.1.1 ≠ 0 := fun p h => by have := p.2; rw [h, mul_zero] at this; exact zero_ne_one this
  obtain ⟨R, hR9, hR⟩ : ∃ R : ℝ, 9 ≤ R ∧ ∀ i v, ‖(w i v).1.1‖ ≤ R := by
    have : ∀ i, ∃ R : ℝ, ∀ v, ‖(w i v).1.1‖ ≤ R := fun i => by
      obtain ⟨R, hR⟩ := (isCompact_range (hw1 i)).isBounded.exists_norm_le
      exact ⟨R, fun v => hR _ (mem_range_self v)⟩
    choose R hR using this
    refine ⟨max 9 (max (R 0) (R 1)), le_max_left _ _, fun i v => (hR i v).trans ?_⟩
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨κ, hκ, hκ', hκw⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ ∀ i v, 2 * κ ≤ ‖Gs (w i v).1.1‖ := by
    have : ∀ i, ∃ κ : ℝ, 0 < κ ∧ ∀ v, κ ≤ ‖Gs (w i v).1.1‖ := fun i => by
      obtain ⟨v0, -, h1⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := OnePoint (Nn m))) ((Gs_cont.comp (hw1 i)).norm.continuousOn)
      exact ⟨_, norm_pos_iff.2 (hGn (w i v0)), fun v => h1 (mem_univ v)⟩
    choose κ hκ hκ1 using this
    refine ⟨min (1 / 8) (min (κ 0 / 2) (κ 1 / 2)), by have := hκ 0; have := hκ 1; positivity, min_le_left _ _, fun i v => ?_⟩
    have h1 := min_le_right (1 / 8) (min (κ 0 / 2) (κ 1 / 2))
    fin_cases i
    · have := min_le_left (κ 0 / 2) (κ 1 / 2); have := hκ1 0 v; change _ ≤ ‖Gs (w 0 v).1.1‖; linarith
    · have := min_le_right (κ 0 / 2) (κ 1 / 2); have := hκ1 1 v; change _ ≤ ‖Gs (w 1 v).1.1‖; linarith
  obtain ⟨ε, hε, hεν⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ ν ∉ C, ∀ c : ℂ, ε ≤ ‖ν • x0 - c • x0‖ := by
    have h1 : ∀ ν : G, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ν ∉ C → ∀ c : ℂ, ε ≤ ‖ν • x0 - c • x0‖ := fun ν => by
      by_cases hc : ν ∈ C
      · exact Eventually.of_forall fun _ h => absurd hc h
      · have h2 : IsClosed ((Submodule.span ℂ {x0} : Submodule ℂ V) : Set V) := Submodule.closed_of_finiteDimensional _
        have h3 : ν • x0 ∈ ((Submodule.span ℂ {x0} : Submodule ℂ V) : Set V)ᶜ := fun h => by
          obtain ⟨c, h4⟩ := Submodule.mem_span_singleton.1 h
          exact hν ν hc c h4.symm
        obtain ⟨e, he, h5⟩ := Metric.isOpen_iff.1 h2.isOpen_compl _ h3
        refine Filter.eventually_of_mem (Ioo_mem_nhdsGT he) fun ε hε _ c => ?_
        by_contra h6
        have h7 : c • x0 ∈ Metric.ball (ν • x0) e := by
          rw [mem_ball_iff_norm, norm_sub_rev]; exact (not_le.1 h6).trans hε.2
        exact h5 h7 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x0))
    obtain ⟨ε, h2, h3⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, fun ν hc c => h2 ν hc c⟩
  obtain ⟨M, hM, hM1, hMε⟩ : ∃ M : ℝ, 0 < M ∧ M ≤ 1 ∧ M + ‖lm‖ * (‖x0‖ + 1) * M < ε := by
    have hK : 0 ≤ ‖lm‖ * (‖x0‖ + 1) := by positivity
    set K := ‖lm‖ * (‖x0‖ + 1)
    refine ⟨min 1 (ε / (2 * (1 + K))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min 1 (ε / (2 * (1 + K))) ≤ ε / (2 * (1 + K)) := min_le_right _ _
    have h2 : (1 + K) * (ε / (2 * (1 + K))) = ε / 2 := by field_simp
    nlinarith
  have hU : ∀ᶠ u in 𝓝 (0 : ℂ × (Fin m → ℂ)), u ∈ φ.target ∧ ‖φ.symm u‖ < M ∧ ‖1 - f (x0 + (φ.symm u : V)) / f x0‖ < κ / 4 := by
    have t0 : (0 : ℂ × (Fin m → ℂ)) ∈ φ.target := by rw [← h00]; exact φ.map_source h0
    have s0 : φ.symm 0 = 0 := by rw [← h00]; exact φ.left_inv h0
    have c0 : ContinuousAt φ.symm 0 := φ.continuousAt_symm t0
    refine (φ.open_target.eventually_mem t0).and ((c0.norm.eventually_lt continuousAt_const (by rw [s0, norm_zero]; exact hM)).and ?_)
    have c1 : ContinuousAt (fun u => ‖1 - f (x0 + (φ.symm u : V)) / f x0‖) 0 := by
      have : ContinuousAt (fun u => f (x0 + (φ.symm u : V))) 0 := hf.continuousAt.comp (continuousAt_const.add (continuous_subtype_val.continuousAt.comp c0))
      exact (continuousAt_const.sub (this.div_const _)).norm
    refine c1.eventually_lt continuousAt_const ?_
    rw [s0]; simp only [ZeroMemClass.coe_zero, add_zero, div_self hf0, sub_self, norm_zero]; linarith
  obtain ⟨r0, hr0, hU'⟩ := Metric.eventually_nhds_iff_ball.1 hU
  refine ⟨min 1 (r0 / (R + 1)), by have : 0 < R + 1 := by linarith
                                   positivity, fun s hs hse Φ hΦ _ ac hac => ?_⟩
  have hs1 : s < 1 := hse.trans_le (min_le_left _ _)
  have hs2 : s * (R + 1) < r0 := (lt_div_iff₀ (by linarith)).1 (hse.trans_le (min_le_right _ _))
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have small : ∀ z ∈ Ar (m := m) R, dl (s : ℂ) z ∈ φ.target ∧ ‖φ.symm (dl (s : ℂ) z)‖ < M ∧ ‖1 - f (x0 + (φ.symm (dl (s : ℂ) z) : V)) / f x0‖ < κ / 4 := fun z hz => by
    refine hU' _ ?_
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ?_ hs2
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by nlinarith)).2 fun i => ?_)
    · change ‖(s : ℂ) * z.1‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left (hz.1.trans (by linarith)) hs.le
    · change ‖(s : ℂ) ^ 2 * z.2 i‖ ≤ _
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have := hz.2 i
      nlinarith [norm_nonneg (z.2 i), mul_nonneg hs.le (norm_nonneg (z.2 i))]
  let d : ℂ × (Fin m → ℂ) → ℂ := fun z => 1 - f (x0 + (φ.symm (dl (s : ℂ) z) : V)) / f x0
  have hd : ∀ z ∈ Ar (m := m) R, ‖d z‖ ≤ κ / 4 := fun z hz => (small z hz).2.2.le
  have hsc : ContinuousOn (fun z => φ.symm (dl (s : ℂ) z)) (Ar (m := m) R) := φ.continuousOn_symm.comp (dl_cont _).continuousOn fun z hz => (small z hz).1
  have hdc : ContinuousOn d (Ar (m := m) R) := continuousOn_const.sub ((hf.comp_continuousOn (continuousOn_const.add (continuous_subtype_val.comp_continuousOn hsc))).div_const _)
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : ℂ, ϖ ^ D = (s : ℂ) ^ 4 := IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hD)
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; rw [zero_pow hD] at hϖ; exact pow_ne_zero 4 hsC hϖ.symm
  have homΦ : ∀ (c : ℂ) p, Φ (c • p) = c ^ D * Φ p := fun c p => by rw [hΦ, hΦ, homF, homf]; ring
  have val : ∀ (y : Tk lm) (z : ℂ × (Fin m → ℂ)), y ∈ φ.source → φ y = dl (s : ℂ) z → Φ (x0 + (y : V)) = (s : ℂ) ^ 4 * (Gs z + d z) := fun y z hy hz => by
    have h1 : φ.symm (dl (s : ℂ) z) = y := by rw [← hz]; exact φ.left_inv hy
    rw [hΦ, hφ y hy, hz]
    change _ = (s : ℂ) ^ 4 * (Gs z + (1 - f (x0 + (φ.symm (dl (s : ℂ) z) : V)) / f x0))
    rw [h1]
    unfold Gs dl
    simp only [mul_pow, ← pow_mul, ← Finset.mul_sum]
    field_simp; ring
  let ζ : Lv Φ → ℂ × (Fin m → ℂ) := fun p => dl (s : ℂ)⁻¹ (φ (yy hx p.1))
  let ψ : Lv Φ → (ℂ × (Fin m → ℂ)) × ℂ := fun p => (ζ p, lm p.1 * ϖ)
  let B : Set (Lv Φ) := {p | lm p.1 ≠ 0 ∧ yy hx p.1 ∈ φ.source ∧ ζ p ∈ Ar R}
  have hζ : ∀ p ∈ B, φ (yy hx p.1) = dl (s : ℂ) (ζ p) := fun p hp => ((dl_inv hsC _).2).symm
  have hy : ∀ p ∈ B, φ.symm (dl (s : ℂ) (ζ p)) = yy hx p.1 := fun p hp => by rw [← hζ p hp]; exact φ.left_inv hp.2.1
  have hψ : ∀ p ∈ B, (ψ p).2 ^ D * (Gs (ψ p).1 + d (ψ p).1) = 1 := fun p hp => by
    have h1 := p.2
    rw [yy_eq hx hp.1, homΦ, val _ _ hp.2.1 (hζ p hp)] at h1
    change (lm p.1 * ϖ) ^ D * (Gs (ζ p) + d (ζ p)) = 1
    rw [mul_pow, hϖ, mul_assoc]; exact h1
  have hyM : ∀ p ∈ B, ‖(yy hx p.1 : V)‖ < M := fun p hp => by rw [← hy p hp]; exact (small _ hp.2.2).2.1
  have hv : Continuous fun p : Lv Φ => p.1 := continuous_subtype_val
  have hyc : ContinuousOn (fun p : Lv Φ => yy hx p.1) {p | lm p.1 ≠ 0} := (yy_cont hx).comp hv.continuousOn fun p hp => hp
  have hBc : IsClosed B := by
    let E1 : Set (Lv Φ) := {p | ‖p.1 - lm p.1 • x0‖ ≤ M * ‖lm p.1‖}
    have h1 : IsClosed E1 := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : ∀ p ∈ E1, lm p.1 ≠ 0 := fun p hp h => by
      have h3 : ‖p.1 - lm p.1 • x0‖ ≤ M * ‖lm p.1‖ := hp
      rw [h, zero_smul, sub_zero, norm_zero, mul_zero] at h3
      have h4 : p.1 = 0 := norm_le_zero_iff.1 h3
      have h5 := p.2
      rw [h4, ← zero_smul ℂ (0 : V), homΦ, zero_pow hD, zero_mul] at h5
      exact zero_ne_one h5
    have hK : IsClosed ((fun z => φ.symm (dl (s : ℂ) z)) '' Ar (m := m) R) := by
      have : IsCompact (Ar (m := m) R) := by rw [Ar_eq R (by linarith)]; exact isCompact_closedBall _ _
      exact (this.image_of_continuousOn hsc).isClosed
    have h3 : B = E1 ∩ (fun p : Lv Φ => yy hx p.1) ⁻¹' ((fun z => φ.symm (dl (s : ℂ) z)) '' Ar (m := m) R) := by
      ext p
      constructor
      · intro hp
        refine ⟨?_, ⟨ζ p, hp.2.2, hy p hp⟩⟩
        have h4 := yy_eq hx hp.1
        have h5 : p.1 - lm p.1 • x0 = lm p.1 • (yy hx p.1 : V) := by
          conv_lhs => rw [h4]
          rw [(yy_smul hx hp.1 _).1, smul_add, add_sub_cancel_left]
        change ‖p.1 - lm p.1 • x0‖ ≤ M * ‖lm p.1‖
        rw [h5, norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hyM p hp).le (norm_nonneg _)
      · rintro ⟨h4, z, hz, h5⟩
        have h5' : φ.symm (dl (s : ℂ) z) = yy hx p.1 := h5
        have h6 := (small z hz).1
        refine ⟨h2 p h4, by rw [← h5']; exact φ.map_target h6, ?_⟩
        change dl (s : ℂ)⁻¹ (φ (yy hx p.1)) ∈ Ar R
        rw [← h5', φ.right_inv h6, (dl_inv hsC _).1]; exact hz
    rw [h3]
    exact (hyc.mono h2).preimage_isClosed_of_isClosed h1 hK
  have hS : IsOpen ({p : Lv Φ | lm p.1 ≠ 0} ∩ (fun p : Lv Φ => yy hx p.1) ⁻¹' φ.source) :=
    hyc.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const) φ.open_source
  have hζc : ContinuousOn ζ ({p : Lv Φ | lm p.1 ≠ 0} ∩ (fun p : Lv Φ => yy hx p.1) ⁻¹' φ.source) :=
    (dl_cont _).comp_continuousOn (φ.continuousOn.comp (hyc.mono inter_subset_left) fun p hp => hp.2)
  have hBi : ∀ p ∈ B, ‖(ζ p).1‖ < 9 → (∀ i, ‖(ζ p).2 i‖ < 9) → p ∈ interior B := fun p hp h1 h2 => by
    have h3 : IsOpen {z : ℂ × (Fin m → ℂ) | ‖z.1‖ < 9 ∧ ∀ i, ‖z.2 i‖ < 9} := by
      simp only [setOf_and, setOf_forall]
      exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
    refine mem_interior.2 ⟨_, ?_, hζc.isOpen_inter_preimage hS h3, ⟨⟨hp.1, hp.2.1⟩, h1, h2⟩⟩
    rintro p' ⟨⟨h4, h5⟩, h6, h7⟩
    exact ⟨h4, h5, h6.le.trans hR9, fun i => (h7 i).le.trans hR9⟩
  have hGd : ∀ p ∈ B, Gs (ψ p).1 + d (ψ p).1 ≠ 0 := fun p hp h => by have := hψ p hp; rw [h, mul_zero] at this; exact zero_ne_one this
  let qt : Fin 2 → (ℂ × (Fin m → ℂ)) × ℂ → OnePoint (Nn m) := fun j z => if h : z.2 ^ D * Gs z.1 = 1 then q j ⟨z, h⟩ else ∞
  have hqt : ∀ j, ContinuousOn (qt j) {z | z.2 ^ D * Gs z.1 = 1} := fun j => by
    rw [continuousOn_iff_continuous_restrict]
    have : (({z : (ℂ × (Fin m → ℂ)) × ℂ | z.2 ^ D * Gs z.1 = 1}).domRestrict (qt j)) = fun z => q j ⟨z.1, z.2⟩ := funext fun z => dif_pos z.2
    rw [this]; exact (q j).continuous
  have hThB : ContinuousOn (fun p => Th κ d D (ψ p)) B := by
    refine (Th_cont hκ hκ' hdc hd).comp ?_ fun p hp => ⟨hp.2.2, hGd p hp⟩
    have h1 : B ⊆ {p : Lv Φ | lm p.1 ≠ 0} ∩ (fun p : Lv Φ => yy hx p.1) ⁻¹' φ.source := fun p hp => ⟨hp.1, hp.2.1⟩
    exact (hζc.mono h1).prodMk (by fun_prop)
  have hThm : ∀ p ∈ B, (Th κ d D (ψ p)).2 ^ D * Gs (Th κ d D (ψ p)).1 = 1 := fun p hp => Th_mem hD hκ hκ' (hd _ hp.2.2) (hψ p hp)
  let Q : Fin 2 → C(Lv Φ, OnePoint (Nn m)) := fun j => ⟨B.piecewise (fun p => qt j (Th κ d D (ψ p))) fun _ => ∞, by
    refine continuous_piecewise (fun p hp => ?_) ?_ continuousOn_const
    · have hpB : p ∈ B := hBc.frontier_subset hp
      by_contra h1
      have h2 : qt j (Th κ d D (ψ p)) = q j ⟨_, hThm p hpB⟩ := dif_pos (hThm p hpB)
      rw [h2] at h1
      have h3 := Ps_small hκ' (hd _ hpB.2.2) (qs j _ h1)
      exact hp.2 (hBi p hpB h3.1 h3.2)
    · rw [hBc.closure_eq]
      exact (hqt j).comp hThB fun p hp => hThm p hp⟩
  have hQB : ∀ j p (hp : p ∈ B) (z : Mo D m), Th κ d D (ψ p) = z.1 → Q j p = q j z := fun j p hp z hz => by
    change B.piecewise (fun p => qt j (Th κ d D (ψ p))) (fun _ => ∞) p = _
    rw [piecewise_eq_of_mem B _ _ hp]
    change qt j (Th κ d D (ψ p)) = _
    rw [hz]; exact dif_pos z.2
  let pt : Mo D m → V := fun z => (z.1.2 * (ef κ d D z.1.1)⁻¹ * ϖ⁻¹) • (x0 + (φ.symm (dl (s : ℂ) z.1.1) : V))
  have hz2 : ∀ z : Mo D m, z.1.2 ≠ 0 := fun z h => by have := z.2; rw [h, zero_pow hD, zero_mul] at this; exact zero_ne_one this
  have ptc : ∀ (z : Mo D m) (c : ℂ), c ≠ 0 → c * (z.1.2 * (ef κ d D z.1.1)⁻¹ * ϖ⁻¹) ≠ 0 := fun z c hc => mul_ne_zero hc (mul_ne_zero (mul_ne_zero (hz2 z) (inv_ne_zero (Complex.exp_ne_zero _))) (inv_ne_zero hϖ0))
  have ptv : ∀ z : Mo D m, z.1.1 ∈ Ar R → 2 * κ ≤ ‖Gs z.1.1‖ → Φ (pt z) = 1 := fun z hz hz' => by
    have h1 := small _ hz
    have h2 : Gs z.1.1 + d z.1.1 ≠ 0 := fun h => by
      have h3 : ‖Gs z.1.1‖ ≤ κ / 4 := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]; exact hd _ hz
      linarith
    have h4 := ef_pow hD hκ (hd _ hz) h2
    rw [xi_zero hκ hz', Complex.ofReal_zero, zero_mul, add_zero] at h4
    have h5 : ef κ d D z.1.1 ≠ 0 := Complex.exp_ne_zero _
    change Φ ((z.1.2 * (ef κ d D z.1.1)⁻¹ * ϖ⁻¹) • (x0 + (φ.symm (dl (s : ℂ) z.1.1) : V))) = 1
    rw [homΦ, val _ z.1.1 (φ.map_target h1.1) (φ.right_inv h1.1), ← h4, mul_pow, mul_pow, inv_pow, inv_pow, hϖ]
    have h6 : (s : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ hsC
    have h7 : ef κ d D z.1.1 ^ D ≠ 0 := pow_ne_zero _ h5
    have h8 := z.2
    field_simp
    linear_combination h8
  let W : Fin 2 → C(OnePoint (Nn m), Lv Φ) := fun j => ⟨fun v => ⟨pt (w j v), ptv _ ((Ar_eq (m := m) R (by linarith)).symm ▸ mem_closedBall_zero_iff.2 (hR j v)) (hκw j v)⟩, by
    refine Continuous.subtype_mk ?_ _
    have h1 : ∀ v, (w j v).1.1 ∈ Ar (m := m) R := fun v => (Ar_eq (m := m) R (by linarith)).symm ▸ mem_closedBall_zero_iff.2 (hR j v)
    have h2 : Continuous fun v => φ.symm (dl (s : ℂ) (w j v).1.1) := by
      have := hsc.comp (hw1 j).continuousOn (s := univ) fun v _ => h1 v
      exact continuousOn_univ.1 this
    have h3 : Continuous fun v => d (w j v).1.1 := continuousOn_univ.1 (hdc.comp (hw1 j).continuousOn (s := univ) fun v _ => h1 v)
    have h4 : ∀ v, Gs (w j v).1.1 + d (w j v).1.1 ≠ 0 := fun v h => by
      have h5 : ‖Gs (w j v).1.1‖ ≤ κ / 4 := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]; exact hd _ (h1 v)
      linarith [hκw j v]
    have h5 : Continuous fun v => ef κ d D (w j v).1.1 := by
      have a1 := Gs_cont.comp (hw1 j)
      refine Complex.continuous_exp.comp (Continuous.div_const (Continuous.clog ((a1.add h3).div (a1.add ((Complex.continuous_ofReal.comp ((xi_cont κ).comp (hw1 j))).mul h3)) fun v => ?_) fun v => ?_) _)
      · exact (den_ne hκ (hd _ (h1 v)) (h4 v)).1
      · exact Or.inl (den_ne hκ (hd _ (h1 v)) (h4 v)).2
    have h6 : Continuous fun v => (w j v).1.2 := (continuous_snd.comp continuous_subtype_val).comp (w j).continuous
    exact ((h6.mul (h5.inv₀ fun v => Complex.exp_ne_zero _)).mul continuous_const).smul (continuous_const.add (continuous_subtype_val.comp h2))⟩
  have hWm : ∀ j v, (w j v).1.1 ∈ Ar (m := m) R := fun j v => (Ar_eq (m := m) R (by linarith)).symm ▸ mem_closedBall_zero_iff.2 (hR j v)
  have key : ∀ i j (r : G) (c : ℂ) (hc : c ^ D = 1), (∀ p : V, r • p = c • p) → ∀ v, Q i (ac r (W j v)) = q i (rot c hc (w j v)) := fun i j r c hc hr v => by
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hD] at hc; exact zero_ne_one hc
    have h1 := small _ (hWm j v)
    set μ := c * ((w j v).1.2 * (ef κ d D (w j v).1.1)⁻¹ * ϖ⁻¹) with hμ
    have hμ0 : μ ≠ 0 := ptc _ c hc0
    have e1 : (ac r (W j v)).1 = μ • (x0 + (φ.symm (dl (s : ℂ) (w j v).1.1) : V)) := by
      rw [hac, hr]; exact smul_smul _ _ _
    obtain ⟨e2, e3⟩ := yy_smul hx hμ0 (φ.symm (dl (s : ℂ) (w j v).1.1))
    rw [← e1] at e2 e3
    have e4 : ζ (ac r (W j v)) = (w j v).1.1 := by
      change dl (s : ℂ)⁻¹ (φ (yy hx (ac r (W j v)).1)) = _
      rw [e3, φ.right_inv h1.1, (dl_inv hsC _).1]
    refine hQB i _ ⟨by rw [e2]; exact hμ0, by rw [e3]; exact φ.map_target h1.1, by rw [e4]; exact hWm j v⟩ _ ?_
    refine Prod.ext ?_ ?_
    · change Ps κ d (ζ (ac r (W j v))) = (w j v).1.1
      rw [e4, Ps_far hκ (hκw j v)]
    · change lm (ac r (W j v)).1 * ϖ * ef κ d D (ζ (ac r (W j v))) = c * (w j v).1.2
      have h5 : ef κ d D (w j v).1.1 ≠ 0 := Complex.exp_ne_zero _
      rw [e4, e2, hμ]; field_simp
  have far : ∀ i j, ∀ ν ∉ C, ∀ v, Q i (ac ν (W j v)) = ∞ := fun i j ν hνC v => by
    change B.piecewise (fun p => qt i (Th κ d D (ψ p))) (fun _ => ∞) (ac ν (W j v)) = _
    refine piecewise_eq_of_notMem B _ _ fun hp => ?_
    have h1 := small _ (hWm j v)
    set μ := (w j v).1.2 * (ef κ d D (w j v).1.1)⁻¹ * ϖ⁻¹ with hμ
    set y1 := φ.symm (dl (s : ℂ) (w j v).1.1) with hy1
    have hμ0 : μ ≠ 0 := by have := ptc (w j v) 1 one_ne_zero; rwa [one_mul] at this
    have e1 : (ac ν (W j v)).1 = μ • (ν • x0 + ν • (y1 : V)) := by
      rw [hac, ← smul_add]; exact UA.comm _ _ _
    have h2 := yy_eq hx hp.1
    have h3 := hyM _ hp
    set y2 := yy hx (ac ν (W j v)).1
    set c := lm (ν • x0 + ν • (y1 : V)) with hc
    have h4 : lm (ac ν (W j v)).1 = μ * c := by rw [e1, _root_.map_smul, smul_eq_mul]
    rw [h4, mul_smul, e1] at h2
    have h5 := (smul_right_injective V hμ0) h2
    have h6 : ν • x0 - c • x0 = c • (y2 : V) - ν • (y1 : V) := by rw [sub_eq_sub_iff_add_eq_add, h5, smul_add]; abel
    have h7 : ‖ν • (y1 : V)‖ < M := by rw [UA.nrm]; exact h1.2.1
    have h8 : ‖c‖ ≤ ‖lm‖ * (‖x0‖ + 1) := by
      refine (lm.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _))
      rw [UA.nrm]; linarith
    have h9 := hεν ν hνC c
    rw [h6] at h9
    have h10 := h9.trans (norm_sub_le _ _)
    rw [norm_smul] at h10
    have h11 : ‖c‖ * ‖(y2 : V)‖ ≤ ‖lm‖ * (‖x0‖ + 1) * M := mul_le_mul h8 h3.le (norm_nonneg _) (by positivity)
    linarith
  obtain ⟨e⟩ := one_int hm (Nat.succ_ne_zero m)
  have scal : ∀ r ∈ C, ∃ c : ℂ, c ^ D = 1 ∧ (∀ p : V, r • p = c • p) ∧ (c = 1 → r = 1) := fun r hr => by
    obtain ⟨c, h1, h2⟩ := hC r hr
    refine ⟨c, ?_, h1, h2⟩
    have h3 := if' r x0
    rw [h1, homf] at h3
    exact mul_right_cancel₀ hf0 (h3.trans (one_mul _).symm)
  refine ⟨fun j => hh (m + 1) (W j) (e.symm 1), fun i => e.toAddMonoidHom.comp (hh (m + 1) (Q i)), ?_, ?_, ?_⟩
  · intro ν hνC i j
    change e (hh (m + 1) (Q i) (hh (m + 1) (ac ν) (hh (m + 1) (W j) (e.symm 1)))) = 0
    rw [← hh_comp, ← hh_comp, ContinuousMap.comp_assoc]
    have h1 : ((Q i).comp ((ac ν).comp (W j))) = ContinuousMap.const _ ∞ := ContinuousMap.ext fun v => far i j ν hνC v
    rw [h1, hh_const (Nat.succ_ne_zero m), map_zero]
  · intro i
    constructor
    · change e (hh (m + 1) (Q i) (hh (m + 1) (ac 1) (hh (m + 1) (W i) (e.symm 1)))) = 1 ∨ e (hh (m + 1) (Q i) (hh (m + 1) (ac 1) (hh (m + 1) (W i) (e.symm 1)))) = -1
      rw [← hh_comp, ← hh_comp, ContinuousMap.comp_assoc]
      have h1 : ((Q i).comp ((ac 1).comp (W i))) = (q i).comp (w i) := ContinuousMap.ext fun v => by
        refine (key i i 1 1 (one_pow D) (fun p => by rw [one_smul, one_smul]) v).trans (congrArg (q i) ?_)
        exact Subtype.ext (Prod.ext rfl (one_mul _))
      rw [h1]
      exact gen_unit e _ (qb i (m + 1))
    · intro r hr hr1
      obtain ⟨c, hc, h1, h2⟩ := scal r hr
      change e (hh (m + 1) (Q i) (hh (m + 1) (ac r) (hh (m + 1) (W i) (e.symm 1)))) = 0
      rw [← hh_comp, ← hh_comp, hh_miss (Nat.succ_ne_zero m), map_zero]
      intro v
      change Q i (ac r (W i v)) ≠ _
      rw [key i i r c hc h1 v]
      exact qo i c hc (fun h => hr1 (h2 h)) v
  · intro r hr
    obtain ⟨c, hc, h1, h2⟩ := scal r hr
    change e (hh (m + 1) (Q 1) (hh (m + 1) (ac r) (hh (m + 1) (W 0) (e.symm 1)))) = 0
    rw [← hh_comp, ← hh_comp, hh_miss (Nat.succ_ne_zero m), map_zero]
    intro v
    change Q 1 (ac r (W 0 v)) ≠ _
    rw [key 1 0 r c hc h1 v]
    exact qc c hc v

end

end PLTOP
