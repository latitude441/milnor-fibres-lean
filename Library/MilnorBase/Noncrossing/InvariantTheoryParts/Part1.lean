/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

1. The declarations in the namespaces `ContinuousLinearMap`, `TauCeti` and the other parts from the Tau Ceti project (Cauchy kernel, integrals of powers of the norm, matrix
exponential, smooth transition, and others):
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.

2. The declarations on the Cartan splitting, the approximation on discs and the Birkhoff factorization:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The PaperLib contributors.
Source: github.com/google-deepmind/formal-papers, folder PaperLib/Analysis/MeromorphicDifference, commit 91adefe6461210c45db016e24d90cbff62062886.
Changed: import lines, private lemmas made public, heartbeat limits, some calls and lemma names, and the call of the theorem of Runge.
-/
module

public import Mathlib
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section

set_option maxSynthPendingDepth 3

section

namespace Complex

section MulAction

variable {X : Type*} [MulAction ℂ X]

theorem I_smul_neg_I_smul (x : X) : I • (-I • x) = x := by
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

end MulAction

section Seminormed

variable (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- Multiplication by `i` as a real continuous linear equivalence of a complex seminormed space. -/
noncomputable def smulIEquiv : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 I I_ne_zero)

variable {X}

@[simp]
theorem smulIEquiv_apply (x : X) : smulIEquiv X x = I • x := by
  simp [smulIEquiv, Units.smul_def]

@[simp]
theorem smulIEquiv_symm_apply (x : X) : (smulIEquiv X).symm x = -I • x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, smulIEquiv_apply, I_smul_neg_I_smul]

end Seminormed

end Complex

namespace ContinuousLinearMap

open Complex ComplexConjugate

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- Rotating `L 1 + I • L I` by the conjugate of `e` gives the derivative of `L` along `e` plus
`I` times its derivative along `I * e`: the map `e ↦ L e + I • L (I * e)` is conjugate-linear. For
`L` the derivative of a map `u` at `w + r e^{iθ}` and `e = e^{iθ}`, these are the radial derivative
and `r⁻¹` times the angular derivative of `(r, θ) ↦ u (w + r e^{iθ})`. -/
theorem conj_smul_apply_one_add_I_smul_apply_I (L : ℂ →L[ℝ] F) (e : ℂ) :
    conj e • (L 1 + I • L I) = L e + I • L (I * e) := by
  have hL : ∀ z : ℂ, L z = (z.re : ℂ) • L 1 + (z.im : ℂ) • L I := fun z => by
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
  have he : conj e = (e.re : ℂ) - e.im * I := by
    apply Complex.ext <;> simp
  rw [hL e, hL (I * e), he]
  simp only [mul_re, I_re, I_im, mul_im, zero_mul, one_mul, zero_sub, zero_add, ofReal_neg]
  match_scalars
  · ring
  · linear_combination -(e.im : ℂ) * I_sq

end ContinuousLinearMap

end

end

section

set_option maxSynthPendingDepth 3

section

open Set Filter intervalIntegral

open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integrating the derivative of a compactly supported `C¹` map `u` along the ray from `w` in a
nonzero direction `e` recovers `-u w`. This is `HasCompactSupport.integral_Ioi_deriv_eq` applied to
the restriction `r ↦ u (w + r • e)` of `u` to the line through `w` in direction `e`. -/
theorem _root_.HasCompactSupport.integral_Ioi_fderiv_apply_ray {u : E → F}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) (w : E) {e : E} (he : e ≠ 0) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ u (w + r • e) e = -u w := by
  have hline : HasCompactSupport fun r : ℝ => u (w + r • e) :=
    hc.comp_isClosedEmbedding
      ((Homeomorph.addLeft w).isClosedEmbedding.comp (isClosedEmbedding_smul_left he))
  have hderiv : ∀ r : ℝ, deriv (fun r : ℝ => u (w + r • e)) r = fderiv ℝ u (w + r • e) e :=
    fun r => by
      have h : HasDerivAt (fun r : ℝ => w + r • e) e r := by
        simpa using ((hasDerivAt_id r).smul_const e).const_add w
      exact (((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r h).deriv
  have h := hline.integral_Ioi_deriv_eq (f := fun r : ℝ => u (w + r • e))
    (hu.comp (by fun_prop : ContDiff ℝ 1 fun r : ℝ => w + r • e)) 0
  simpa only [hderiv, zero_smul, add_zero] using h

end TauCeti

end

end

section

set_option maxSynthPendingDepth 3

section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- The kernel `x ↦ ‖x‖ ^ s` is integrable on every ball centred at the origin when
`-dim E < s`. -/
theorem integrableOn_norm_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ} :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 R) mu := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    simp only [norm_of_subsingleton, Real.zero_rpow hs0.ne']
    exact integrableOn_zero
  refine integrableOn_ball_of_norm_le_rpow (μ := mu) Module.finrank_pos
    (C := 1) (α := -s) (by linarith) ?_ ?_
  · filter_upwards with x
    rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · exact (by fun_prop : Measurable fun x : E => ‖x‖ ^ s).aestronglyMeasurable

/-- The kernel with pole `x` and exponent `s > -dim E` is integrable on every ball centred
at `x`. -/
theorem integrableOn_norm_sub_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E)
    {R : ℝ} : IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x R) mu := by
  have hpres := measurePreserving_add_right mu x
  have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
  have hpre : (fun z : E => z + x) ⁻¹' ball x R = ball (0 : E) R := by
    ext z
    simp [mem_ball]
  rw [← hpres.integrableOn_comp_preimage hemb, hpre]
  exact (integrableOn_norm_rpow_ball (mu := mu) hs (R := R)).congr
    (ae_of_all _ fun z => by simp [norm_neg])

/-- The kernel with pole `x` and exponent `s > -dim E` is locally integrable. -/
theorem locallyIntegrable_norm_sub_rpow {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E) :
    LocallyIntegrable (fun y : E => ‖x - y‖ ^ s) mu := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball x
  exact (integrableOn_norm_sub_rpow_ball (mu := mu) hs x).mono_set hKR

end TauCeti

end

end

end

section

set_option maxSynthPendingDepth 3

section

open scoped ENNReal

namespace MeasureTheory

namespace Lp

/-- The application lemma for `MeasureTheory.Lp.compMeasurePreservingₗᵢ`.
Mathlib marks that definition `@[simps!]`, which generates `compMeasurePreservingₗᵢ_apply_coe`
— an equation about the underlying `AEEqFun`, one unfolding past the point where a rewrite is
usable. This states the map itself. -/
@[simp]
theorem compMeasurePreservingₗᵢ_apply {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E] {f : α → β}
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]
    (hf : MeasurePreserving f μ μb) (x : Lp E p μb) :
    compMeasurePreservingₗᵢ 𝕜 f hf x = compMeasurePreserving f hf x :=
  rfl

/-- If `f` and `g` are measure-preserving and `f ∘ g` is the identity almost everywhere, then
precomposing by `g` undoes precomposing by `f`. -/
theorem compMeasurePreserving_comp_apply_of_ae_id {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E]
    {f : α → β} {g : β → α} (hf : MeasurePreserving f μ μb) (hg : MeasurePreserving g μb μ)
    (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μb) :
    compMeasurePreserving g hg (compMeasurePreserving f hf x) = x := by
  rw [← compMeasurePreserving_comp_apply (E := E) (p := p) x hf hg]
  refine Subtype.ext ?_
  rw [compMeasurePreserving_val,
    AEEqFun.compMeasurePreserving_congr _ _ measurable_id hfg,
    AEEqFun.compMeasurePreserving_id]

/-- Precomposition of the `Lp` class of a continuous function by a measure-preserving continuous
map is the `Lp` class of the composite continuous function. -/
@[simp]
theorem compMeasurePreserving_toLp {α β E : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β]
    [BorelSpace β] [NormedAddCommGroup E] [SecondCountableTopologyEither α E]
    [SecondCountableTopologyEither β E] {μ : Measure α} {μb : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure μb] {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (F : C(β, E)) (φ : C(α, β)) (hφ : MeasurePreserving φ μ μb) :
    compMeasurePreserving φ hφ (ContinuousMap.toLp p μb 𝕜 F) =
      ContinuousMap.toLp p μ 𝕜 (F.comp φ) := by
  refine Lp.ext ((coeFn_compMeasurePreserving _ hφ).trans ?_)
  exact (hφ.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := p) μb F)).trans
      (ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := p) μ (F.comp φ)).symm

/-- **The `L^p` isometric equivalence induced by an almost-everywhere inverse pair of
measure-preserving maps.**
`f` and `g` are each measure-preserving and `f ∘ g` is the identity almost everywhere;
precomposition by `f` is then an isometric isomorphism `Lp E p μb ≃ₗᵢ[𝕜] Lp E p μ`, with inverse
precomposition by `g`.
Only the one composition identity is needed. It makes precomposition by `g` a retraction of
precomposition by `f`, and precomposition by `g` is a linear isometry, hence injective, so that
retraction is already a two-sided inverse. The symmetric hypothesis `g ∘ f =ᵐ[μ] id` is therefore
not required as an argument.
The almost-everywhere hypothesis is what makes this usable for a change of variables: `Real.cos`
and `Real.arccos` satisfy it without forming a `MeasurableEquiv`. -/
noncomputable def compMeasurePreservingₗᵢEquiv {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E]
    {f : α → β} {g : β → α}
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]
    (hf : MeasurePreserving f μ μb) (hg : MeasurePreserving g μb μ) (hfg : f ∘ g =ᵐ[μb] id) :
    Lp E p μb ≃ₗᵢ[𝕜] Lp E p μ :=
  LinearIsometryEquiv.ofLinearIsometry (compMeasurePreservingₗᵢ 𝕜 f hf)
    (compMeasurePreservingₗ 𝕜 g hg)
    (LinearMap.ext fun x => (compMeasurePreservingₗᵢ 𝕜 g hg).injective
      (compMeasurePreserving_comp_apply_of_ae_id (E := E) (p := p) hf hg hfg
        (compMeasurePreserving g hg x)))
    (LinearMap.ext fun x => compMeasurePreserving_comp_apply_of_ae_id (E := E) (p := p) hf hg hfg x)

@[simp]
theorem compMeasurePreservingₗᵢEquiv_apply {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E]
    {f : α → β} {g : β → α}
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]
    (hf : MeasurePreserving f μ μb) (hg : MeasurePreserving g μb μ)
    (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μb) :
    compMeasurePreservingₗᵢEquiv 𝕜 hf hg hfg x = compMeasurePreserving f hf x := by
  rw [compMeasurePreservingₗᵢEquiv, LinearIsometryEquiv.coe_ofLinearIsometry,
    compMeasurePreservingₗᵢ_apply]

@[simp]
theorem compMeasurePreservingₗᵢEquiv_symm_apply {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E]
    {f : α → β} {g : β → α}
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]
    (hf : MeasurePreserving f μ μb) (hg : MeasurePreserving g μb μ)
    (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μ) :
    (compMeasurePreservingₗᵢEquiv 𝕜 hf hg hfg).symm x = compMeasurePreserving g hg x := by
  rw [compMeasurePreservingₗᵢEquiv, LinearIsometryEquiv.coe_ofLinearIsometry_symm]
  rfl

/-- The equivalence is almost everywhere precomposition by `f`. -/
theorem coeFn_compMeasurePreservingₗᵢEquiv {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E]
    {f : α → β} {g : β → α}
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]
    (hf : MeasurePreserving f μ μb) (hg : MeasurePreserving g μb μ)
    (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μb) :
    ⇑(compMeasurePreservingₗᵢEquiv 𝕜 hf hg hfg x) =ᵐ[μ] ⇑x ∘ f := by
  simpa using coeFn_compMeasurePreserving (E := E) (p := p) x hf

end Lp

end MeasureTheory

end

end

section

set_option maxSynthPendingDepth 3

section

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace MeasureTheory

namespace Measure

section LpTranslation

variable {E F : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation by `h` on `Lᵖ`, as a linear isometric equivalence: almost everywhere it sends `f`
to `f (· + h)`, and its inverse is translation by `-h`. -/
def translateLp (mu : Measure E) [mu.IsAddRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : E) : Lp F p mu ≃ₗᵢ[ℝ] Lp F p mu :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_add_right mu h)
    (measurePreserving_add_right mu (-h))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

/-- Translation by `h` is almost everywhere precomposition by addition of `h`. -/
theorem coeFn_translateLp (h : E) (f : Lp F p mu) :
    ⇑(translateLp mu p h f) =ᵐ[mu] ⇑f ∘ (· + h) := by
  rw [translateLp]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Translating by `h₁ + h₂` is translating by `h₁` and then by `h₂`. -/
theorem translateLp_add (h₁ h₂ : E) :
    translateLp (F := F) mu p (h₁ + h₂) = (translateLp mu p h₁).trans (translateLp mu p h₂) := by
  refine LinearIsometryEquiv.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_translateLp (mu := mu) (h₁ + h₂) f,
    coeFn_translateLp (mu := mu) h₂ (translateLp mu p h₁ f),
    (measurePreserving_add_right mu h₂).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp (mu := mu) h₁ f)] with x hx hy hz
  simp only [Function.comp_apply] at hx hy hz
  rw [hx, LinearIsometryEquiv.trans_apply, hy, hz]
  exact congrArg _ (by abel)

/-- Translation by zero is the identity on `Lᵖ`. -/
@[simp]
theorem translateLp_zero (f : Lp F p mu) : translateLp mu p 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translateLp (mu := mu) 0 f] with x hx
  simpa only [Function.comp_apply, add_zero] using hx

/-- The inverse of translation by `h` is translation by `-h`. -/
@[simp]
theorem translateLp_symm (h : E) :
    (translateLp (F := F) mu p h).symm = translateLp mu p (-h) :=
  LinearIsometryEquiv.ext fun f => (LinearIsometryEquiv.symm_apply_eq _).2 <| by
    rw [← LinearIsometryEquiv.trans_apply, ← translateLp_add, neg_add_cancel, translateLp_zero]

end LpTranslation

end Measure

end MeasureTheory

end

end

end

section

set_option maxSynthPendingDepth 3

section

noncomputable section

open MeasureTheory Metric Set Filter

open scoped Topology

namespace Complex

/-- The kernel `z ↦ (w - z)⁻¹` of the Cauchy transform is locally integrable on `ℂ`. -/
theorem locallyIntegrable_sub_inv (w : ℂ) :
    LocallyIntegrable (fun z : ℂ => (w - z)⁻¹) volume := by
  refine (TauCeti.locallyIntegrable_norm_sub_rpow (mu := volume) (s := -1) (by simp) w).mono
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg_one]

/-- The Cauchy kernel `z ↦ z⁻¹` is locally integrable on `ℂ`. -/
theorem locallyIntegrable_inv : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  convert (locallyIntegrable_sub_inv 0).neg using 1
  ext z
  simp

end Complex

namespace TauCeti

/-- The reciprocal kernel cut off outside the closed disk of radius `R`. -/
def truncatedCauchyKernel (R : ℝ) : ℂ → ℂ := (closedBall 0 R).indicator (fun z ↦ z⁻¹)

/-- The cutoff kernel is the indicator of the reciprocal on its closed disk. -/
theorem truncatedCauchyKernel_def (R : ℝ) :
    truncatedCauchyKernel R = (closedBall 0 R).indicator (fun z ↦ z⁻¹) := (rfl)

/-- The truncated Cauchy kernel is integrable. -/
theorem integrable_truncatedCauchyKernel (R : ℝ) : Integrable (truncatedCauchyKernel R) :=
  (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    (Complex.locallyIntegrable_inv.integrableOn_isCompact (isCompact_closedBall 0 R))

end TauCeti

end

end

end

section

set_option maxSynthPendingDepth 3

section

open MeasureTheory Complex Set Filter ComplexConjugate

open scoped Real Topology Convolution

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

section Polar

noncomputable abbrev expI (θ : ℝ) : ℂ := Real.cos θ + Real.sin θ * I

lemma norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := by
  simpa only [expI, ← ofReal_cos, ← ofReal_sin] using Complex.norm_cos_add_sin_mul_I θ

lemma hasDerivAt_expI (θ : ℝ) : HasDerivAt expI (I * expI θ) θ := by
  have h := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
  simp only [id_eq, ofReal_one, one_mul, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at h
  exact h.congr_deriv (mul_comm _ _)

/-- In polar coordinates `(r, θ)` about `w`, the integrand `r • (r e^{iθ})⁻¹ • (L 1 + I • L I)`
of the Cauchy transform becomes `L e^{iθ} + I • L (I e^{iθ})`. For `L` the derivative of `u` at
`w + r e^{iθ}`, these are `∂ᵣ v` and `r⁻¹ ∂_θ v` for `v (r, θ) = u (w + r e^{iθ})`. -/
lemma smul_polarCoord_symm_inv_smul {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℂ G] (L : ℂ →L[ℝ] G) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    r • ((Complex.polarCoord.symm (r, θ))⁻¹ • (L 1 + I • L I)) =
      L (expI θ) + I • L (I * expI θ) := by
  have hinv : (r : ℂ) * ((r : ℂ) * expI θ)⁻¹ = conj (expI θ) := by
    calc
      (r : ℂ) * ((r : ℂ) * expI θ)⁻¹ = (expI θ)⁻¹ := by field_simp [ofReal_ne_zero.2 hr]
      _ = conj (expI θ) := Complex.inv_eq_conj (norm_expI θ)
  rw [Complex.polarCoord_symm_apply, ← Complex.coe_smul, smul_smul, hinv,
    L.conj_smul_apply_one_add_I_smul_apply_I]

variable {u : ℂ → F}

/-- In polar coordinates about `w`, the derivative of a compactly supported `C¹` map `u` at
`w + r e^{iθ}`, applied to a continuous direction `v θ`, is integrable over
`polarCoord.target`: it is continuous and vanishes for large radius. -/
lemma integrableOn_polarCoord_target_fderiv (hc : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (w : ℂ) {v : ℝ → ℂ} (hv : Continuous v) :
    IntegrableOn (fun p : ℝ × ℝ => fderiv ℝ u (w + p.1 * expI p.2) (v p.2))
      polarCoord.target := by
  obtain ⟨R, -, hR⟩ := ((hc.fderiv ℝ).comp_homeomorph (Homeomorph.addLeft w)).exists_pos_le_norm
  have hcont : Continuous fun p : ℝ × ℝ => fderiv ℝ u (w + p.1 * expI p.2) (v p.2) :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (hv.comp continuous_snd)
  refine (hcont.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := 0) (b := R)).prod (isCompact_Icc (a := -π) (b := π))))
    |>.of_forall_sdiff_eq_zero (polarCoord_target ▸ measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hK⟩
  have hRr : R ≤ ‖r * expI θ‖ := by
    rw [norm_mul, norm_expI, mul_one, norm_real, Real.norm_of_nonneg (le_of_lt hr)]
    by_contra h
    exact hK ⟨⟨le_of_lt hr, (not_le.1 h).le⟩, ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩⟩
  have := hR _ hRr
  simp only [Function.comp_apply, Homeomorph.coe_addLeft] at this
  simp [this]

variable [CompleteSpace F]

/-- Integrating the angular derivative of a `C¹` map around a circle about `w` gives zero. -/
lemma integral_Ioo_fderiv_apply_circle (hu : ContDiff ℝ 1 u) (w : ℂ) {r : ℝ}
    (hr : r ≠ 0) :
    ∫ θ in Ioo (-π) π, fderiv ℝ u (w + r * expI θ) (I * expI θ) = 0 := by
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => u (w + r * expI θ))
      (r • fderiv ℝ u (w + r * expI θ) (I * expI θ)) θ := fun θ => by
    have h : HasDerivAt (fun θ : ℝ => w + r * expI θ) (r * (I * expI θ)) θ :=
      ((hasDerivAt_expI θ).const_mul (r : ℂ)).const_add w
    have hsm : fderiv ℝ u (w + r * expI θ) ((r : ℂ) * (I * expI θ)) =
        r • fderiv ℝ u (w + r * expI θ) (I * expI θ) := by
      rw [← map_smul, real_smul]
    exact hsm ▸ ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt θ h
  have hcont : Continuous fun θ : ℝ => r • fderiv ℝ u (w + r * expI θ) (I * expI θ) :=
    (((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
      (by fun_prop)).const_smul r
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    (hcont.intervalIntegrable (-π) π)
  have hends : expI π = expI (-π) := by simp [expI]
  rw [hends, sub_self, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, integral_smul] at hFTC
  exact (smul_eq_zero.1 hFTC).resolve_left hr

end Polar

variable [CompleteSpace F]

/-- **The Cauchy–Pompeiu formula** for a compactly supported `C¹` map `u : ℂ → F`: `u` is the
Cauchy transform of `∂ₓ u + i ∂ᵧ u = 2 \bar∂ u`,
`u w = (2π)⁻¹ ∫ (w - z)⁻¹ • (∂ₓ u z + i ∂ᵧ u z)`, the integral being over the whole plane. -/
theorem
  _root_.HasCompactSupport.two_pi_inv_smul_integral_sub_inv_smul_fderiv_apply_one_add_I_smul_apply_I
    {u : ℂ → F}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) (w : ℂ) :
    (2 * π : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • (fderiv ℝ u z 1 + I • fderiv ℝ u z I) = u w := by
  set G : ℂ → F := fun z => fderiv ℝ u z 1 + I • fderiv ℝ u z I with hG
  have hcentre : ∫ z, (w - z)⁻¹ • G z = -∫ z, z⁻¹ • G (w + z) := by
    rw [← integral_neg, ← integral_add_left_eq_self (fun z => (w - z)⁻¹ • G z) w]
    congr 1 with z
    rw [sub_add_cancel_left, inv_neg, neg_smul]
  rw [hcentre, ← Complex.integral_comp_polarCoord_symm]
  set A : ℝ × ℝ → F := fun p => fderiv ℝ u (w + p.1 * expI p.2) (expI p.2) with hA
  set B : ℝ × ℝ → F := fun p => fderiv ℝ u (w + p.1 * expI p.2) (I * expI p.2) with hB
  have hmeas : MeasurableSet (polarCoord.target) := by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hAB : EqOn (fun p : ℝ × ℝ => p.1 • ((Complex.polarCoord.symm p)⁻¹ •
      G (w + Complex.polarCoord.symm p))) (fun p => A p + I • B p) polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have h := smul_polarCoord_symm_inv_smul (fderiv ℝ u (w + Complex.polarCoord.symm (r, θ)))
      (ne_of_gt hr) θ
    simp only [Complex.polarCoord_symm_apply, hA, hB, hG] at h ⊢
    exact h
  have hAi : IntegrableOn A polarCoord.target :=
    integrableOn_polarCoord_target_fderiv hc hu w (v := expI) (by fun_prop)
  have hBi : IntegrableOn B polarCoord.target :=
    integrableOn_polarCoord_target_fderiv hc hu w (v := fun θ => I * expI θ) (by fun_prop)
  have hprod : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) := by
    rw [polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
  have hAval : ∫ p in polarCoord.target, A p = -((2 * π) • u w) := by
    rw [hprod, integral_prod_symm _ (by rw [← hprod]; exact hAi)]
    simp only [hA]
    rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ => by
      simpa only [real_smul] using hc.integral_Ioi_fderiv_apply_ray hu w
        (e := expI θ) (norm_ne_zero_iff.1 (by rw [norm_expI]; exact one_ne_zero))]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_neg]
    ring_nf
  have hBval : ∫ p in polarCoord.target, B p = 0 := by
    rw [hprod, integral_prod _ (by rw [← hprod]; exact hBi)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    exact integral_Ioo_fderiv_apply_circle hu w (ne_of_gt hr)
  rw [setIntegral_congr_fun hmeas hAB,
    integral_add (g := fun p => I • B p) hAi (hBi.smul I), integral_smul, hAval, hBval]
  simp only [smul_zero, add_zero, neg_neg, ← Complex.coe_smul, smul_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  simp

omit [CompleteSpace F] in
/-- The Cauchy transform `w ↦ ∫ (w - z)⁻¹ • f z` of a compactly supported `C¹` map `f` is
differentiable, and its derivative is the Cauchy transform of the derivative of `f`. -/
theorem _root_.HasCompactSupport.hasFDerivAt_integral_sub_inv_smul {f : ℂ → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (w : ℂ) :
    HasFDerivAt (fun w => ∫ z, (w - z)⁻¹ • f z) (∫ z, (w - z)⁻¹ • fderiv ℝ f z) w := by
  convert hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ)
    Complex.locallyIntegrable_inv hf w using 1
  · funext z
    simp only [convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  · rw [convolution_eq_swap]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    ext v
    simp

/-- The Cauchy transform inverts `D = 2 \bar∂` from the other side: for a compactly supported
`C¹` map `f : ℂ → F`, the transform `T f w = (2π)⁻¹ ∫ (w - z)⁻¹ • f z` satisfies
`∂ₓ (T f) + i ∂ᵧ (T f) = f`, that is `2 \bar∂ (T f) = f`. -/
theorem
  _root_.HasCompactSupport.fderiv_apply_one_add_I_smul_apply_I_two_pi_inv_smul_integral_sub_inv_smul
    {f : ℂ → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (w : ℂ) :
    fderiv ℝ (fun w => (2 * π : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • f z) w 1 +
      I • fderiv ℝ (fun w => (2 * π : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • f z) w I = f w := by
  have hintL : Integrable fun z => (w - z)⁻¹ • fderiv ℝ f z :=
    (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport
      (hf.continuous_fderiv one_ne_zero) (hc.fderiv ℝ)
  have hint (v : ℂ) : Integrable fun z => (w - z)⁻¹ • fderiv ℝ f z v := by
    simpa only [smul_apply] using hintL.apply_continuousLinearMap v
  have hT : HasFDerivAt (fun w => (2 * π : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • f z)
      ((2 * π : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • fderiv ℝ f z) w :=
    (hc.hasFDerivAt_integral_sub_inv_smul hf w).const_smul _
  rw [hT.fderiv]
  simp only [smul_apply, ContinuousLinearMap.integral_apply hintL]
  rw [smul_comm I, ← smul_add, ← integral_smul,
    ← integral_add (g := fun z => I • (w - z)⁻¹ • fderiv ℝ f z I) (hint 1) ((hint I).smul I)]
  conv_rhs =>
    rw [← hc.two_pi_inv_smul_integral_sub_inv_smul_fderiv_apply_one_add_I_smul_apply_I
      hf w]
  congr 2 with z
  rw [smul_add, smul_comm I]

end TauCeti

end

end

section

open MeasureTheory Metric Set Filter Topology Bornology Function

open scoped ENNReal

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def cauchyTransform (f : ℂ → E) (w : ℂ) : E := (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • f z

theorem cauchyTransform_apply (f : ℂ → E) (w : ℂ) : cauchyTransform f w = (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • f z := rfl

def conjWirtingerDeriv (f : ℂ → E) (z : ℂ) : ℂ →L[ℝ] E :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f z + Complex.I • (fderiv ℝ f z).comp (Complex.I • ContinuousLinearMap.id ℝ ℂ))

theorem conjWirtingerDeriv_apply (f : ℂ → E) (z v : ℂ) :
    conjWirtingerDeriv f z v = (2 : ℂ)⁻¹ • (fderiv ℝ f z v + Complex.I • fderiv ℝ f z (Complex.I * v)) := by
  simp [conjWirtingerDeriv]

theorem norm_conjWirtingerDeriv_apply_le (f : ℂ → E) (z v : ℂ) : ‖conjWirtingerDeriv f z v‖ ≤ ‖fderiv ℝ f z‖ * ‖v‖ := by
  rw [conjWirtingerDeriv_apply, norm_smul]
  have h1 := (fderiv ℝ f z).le_opNorm v
  have h2 := (fderiv ℝ f z).le_opNorm (Complex.I * v)
  rw [norm_mul, Complex.norm_I, one_mul] at h2
  have h3 : ‖fderiv ℝ f z v + Complex.I • fderiv ℝ f z (Complex.I * v)‖ ≤ ‖fderiv ℝ f z v‖ + ‖fderiv ℝ f z (Complex.I * v)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  have h4 : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by simp
  rw [h4]; linarith

theorem conjWirtingerDeriv_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    conjWirtingerDeriv (f + g) z = conjWirtingerDeriv f z + conjWirtingerDeriv g z := by
  ext v
  rw [add_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, fderiv_add hf hg, ← smul_add]
  simp only [add_apply, smul_add]; abel

theorem conjWirtingerDeriv_sub {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    conjWirtingerDeriv (f - g) z = conjWirtingerDeriv f z - conjWirtingerDeriv g z := by
  ext v
  rw [sub_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, fderiv_sub hf hg, ← smul_sub]
  simp only [sub_apply, smul_sub, smul_add]; abel

theorem conjWirtingerDeriv_smul_apply {c : ℂ → ℂ} {g : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    conjWirtingerDeriv (fun x => c x • g x) z v = c z • conjWirtingerDeriv g z v + conjWirtingerDeriv c z v • g z := by
  have h : HasFDerivAt (fun x => c x • g x) (c z • fderiv ℝ g z + (fderiv ℝ c z).smulRight (g z)) z := hc.hasFDerivAt.smul hg.hasFDerivAt
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add, smul_eq_mul, smul_smul, add_smul, mul_add]
  rw [show c z * (2 : ℂ)⁻¹ = 2⁻¹ * c z by ring, show c z * (2⁻¹ * Complex.I) = 2⁻¹ * Complex.I * c z by ring, show (2 : ℂ)⁻¹ * (Complex.I * c z) = 2⁻¹ * Complex.I * c z by ring]
  simp only [mul_assoc]; abel

theorem _root_.DifferentiableAt.conjWirtingerDeriv_eq_zero {f : ℂ → E} {z : ℂ} (h : DifferentiableAt ℂ f z) : conjWirtingerDeriv f z = 0 := by
  ext v
  rw [conjWirtingerDeriv_apply, h.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [show Complex.I * v = Complex.I • v from rfl, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]; rfl

theorem differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero {f : ℂ → E} {z : ℂ} (h : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ conjWirtingerDeriv f z 1 = 0 := by
  constructor
  · intro h1; rw [h1.conjWirtingerDeriv_eq_zero]; rfl
  · intro h1
    rw [conjWirtingerDeriv_apply, mul_one] at h1
    have h2 := (smul_eq_zero.mp h1).resolve_left (by norm_num)
    have h3 : fderiv ℝ f z Complex.I = Complex.I • fderiv ℝ f z 1 := by
      have : Complex.I • (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I) = 0 := by rw [h2, smul_zero]
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at this
      exact this.symm
    let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight (fderiv ℝ f z 1)
    have h4 : L.restrictScalars ℝ = fderiv ℝ f z := by
      ext v
      change v • fderiv ℝ f z 1 = _
      conv_rhs => rw [← Complex.re_add_im v, map_add, show ((v.re : ℝ) : ℂ) = v.re • (1 : ℂ) by simp, show ((v.im : ℝ) : ℂ) * Complex.I = v.im • Complex.I by simp, map_smul, map_smul, h3]
      conv_lhs => rw [← Complex.re_add_im v, add_smul, mul_smul]
      rfl
    have h5 : HasFDerivAt f (L.restrictScalars ℝ) z := by rw [h4]; exact h.hasFDerivAt
    have h6 : HasFDerivAt f L z := HasFDerivAt.of_isLittleO (h5.isLittleO)
    exact h6.differentiableAt

section est

variable {f : ℂ → E} {R : ℝ}

theorem kernel_eq (hs : support f ⊆ closedBall 0 R) {w : ℂ} {R' : ℝ} (hw : w ∈ closedBall (0 : ℂ) R') (z : ℂ) :
    (w - z)⁻¹ • f z = truncatedCauchyKernel (R + R') (w - z) • f z := by
  by_cases hz : f z = 0
  · rw [hz, smul_zero, smul_zero]
  · have h1 := hs hz
    rw [mem_closedBall_zero_iff] at h1 hw
    rw [truncatedCauchyKernel_def, indicator_of_mem]
    rw [mem_closedBall_zero_iff]; exact (norm_sub_le _ _).trans (by linarith)

theorem kernel_int (w : ℂ) (r : ℝ) : Integrable (fun z => truncatedCauchyKernel r (w - z)) :=
  (integrable_truncatedCauchyKernel r).comp_sub_left w

theorem integrable_sub_inv_smul_of_memLp (hf : MemLp f ⊤ volume) (hs : support f ⊆ closedBall 0 R) (w : ℂ) : Integrable fun z => (w - z)⁻¹ • f z := by
  have h1 : (fun z => (w - z)⁻¹ • f z) = fun z => truncatedCauchyKernel (R + ‖w‖) (w - z) • f z := funext (kernel_eq hs (by simp))
  rw [h1]
  exact (kernel_int w _).smul_of_top_left hf

theorem norm_cauchyTransform_le (hf : MemLp f ⊤ volume) (hs : support f ⊆ closedBall 0 R) {w : ℂ} {R' : ℝ} (hw : w ∈ closedBall (0 : ℂ) R') :
    ‖cauchyTransform f w‖ ≤ Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R + R')) 1 volume).toReal * (eLpNorm f ⊤ volume).toReal := by
  have h1 : (fun z => (w - z)⁻¹ • f z) = fun z => truncatedCauchyKernel (R + R') (w - z) • f z := funext (kernel_eq hs hw)
  rw [cauchyTransform_apply, h1, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  have h2 : ∀ᵐ z, ‖f z‖ ≤ (eLpNorm f ⊤ volume).toReal := by
    have := ae_le_eLpNormEssSup (f := f) (μ := volume)
    filter_upwards [this] with z hz
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    have h3 : eLpNormEssSup f volume ≠ ⊤ := by have := hf.eLpNorm_lt_top.ne; rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at this
    have h4 := ENNReal.toReal_mono h3 hz
    simpa using h4
  have h3 : (eLpNorm (truncatedCauchyKernel (R + R')) 1 volume).toReal = ∫ z, ‖truncatedCauchyKernel (R + R') (w - z)‖ := by
    rw [integral_sub_left_eq_self (fun z => ‖truncatedCauchyKernel (R + R') z‖) volume w, integral_norm_eq_lintegral_enorm (integrable_truncatedCauchyKernel _).1, eLpNorm_one_eq_lintegral_enorm (integrable_truncatedCauchyKernel _).1]
  rw [h3, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((kernel_int w _).norm.mul_const _) ?_
  filter_upwards [h2] with z hz
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem norm_mul_norm_cauchyTransform_le (hs : support f ⊆ closedBall 0 R) (hf : Integrable f volume) {w : ℂ} (hw : 2 * R ≤ ‖w‖) :
    ‖w‖ * ‖cauchyTransform f w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖f z‖ := by
  rw [cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0, zero_mul]; have : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun _ => norm_nonneg _
    positivity
  have h1 : ‖∫ z, (w - z)⁻¹ • f z‖ ≤ ∫ z, (2 / ‖w‖) * ‖f z‖ := by
    refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun z => ?_)
    rw [norm_smul]
    by_cases hz : f z = 0
    · simp [hz]
    · have h2 := hs hz
      rw [mem_closedBall_zero_iff] at h2
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h3 : ‖w‖ / 2 ≤ ‖w - z‖ := by have := norm_sub_norm_le w z; linarith
      rw [norm_inv, inv_le_comm₀ (by linarith) (by positivity)]
      rw [inv_div]; exact h3
  rw [integral_const_mul] at h1
  calc ‖w‖ * (Real.pi⁻¹ * ‖∫ z, (w - z)⁻¹ • f z‖) ≤ ‖w‖ * (Real.pi⁻¹ * (2 / ‖w‖ * ∫ z, ‖f z‖)) := by gcongr
    _ = _ := by field_simp

theorem _root_.HasCompactSupport.tendsto_cauchyTransform_cobounded (hc : HasCompactSupport f) (hf : Integrable f volume) : Tendsto (cauchyTransform f) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hs : support f ⊆ closedBall 0 R := (subset_tsupport f).trans hR
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun w : ℂ => (2 * Real.pi⁻¹ * ∫ z, ‖f z‖) * ‖w‖⁻¹) (cobounded ℂ) (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul (2 * Real.pi⁻¹ * ∫ z, ‖f z‖)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop (max (2 * R) 1)] with w hw
  have h2 := norm_mul_norm_cauchyTransform_le hs hf ((le_max_left _ _).trans hw)
  have h3 : 0 < ‖w‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hw)
  rw [← div_eq_mul_inv, le_div_iff₀ h3, mul_comm]; exact h2

end est

variable [CompleteSpace E]

theorem _root_.HasCompactSupport.hasFDerivAt_cauchyTransform {f : ℂ → E} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (w : ℂ) :
    HasFDerivAt (cauchyTransform f) ((Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • fderiv ℝ f z) w :=
  (hc.hasFDerivAt_integral_sub_inv_smul hf w).const_smul (Real.pi : ℂ)⁻¹

theorem _root_.HasCompactSupport.conjWirtingerDeriv_cauchyTransform {f : ℂ → E} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (w : ℂ) :
    conjWirtingerDeriv (cauchyTransform f) w 1 = f w := by
  have h1 := hc.fderiv_apply_one_add_I_smul_apply_I_two_pi_inv_smul_integral_sub_inv_smul hf w
  have h2 : (fun w => (2 * Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • f z) = fun w => (2 : ℂ)⁻¹ • cauchyTransform f w := by
    funext w; rw [cauchyTransform_apply, smul_smul, mul_inv]
  rw [h2] at h1
  have h3 : fderiv ℝ (fun w => (2 : ℂ)⁻¹ • cauchyTransform f w) w = (2 : ℂ)⁻¹ • fderiv ℝ (cauchyTransform f) w :=
    ((hc.hasFDerivAt_cauchyTransform hf w).differentiableAt.hasFDerivAt.const_smul (2 : ℂ)⁻¹).fderiv
  rw [h3] at h1
  rw [conjWirtingerDeriv_apply, mul_one, smul_add, ← h1]
  simp only [smul_apply]; rw [smul_comm (2 : ℂ)⁻¹ Complex.I]

/-- a compactly supported `C¹` function is the Cauchy transform of its d-bar derivative -/
theorem _root_.HasCompactSupport.cauchyTransform_conjWirtingerDeriv {f : ℂ → E} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (w : ℂ) :
    cauchyTransform (fun z => conjWirtingerDeriv f z 1) w = f w := by
  have h1 := hc.two_pi_inv_smul_integral_sub_inv_smul_fderiv_apply_one_add_I_smul_apply_I hf w
  rw [cauchyTransform_apply]
  have h2 : ∀ z, (w - z)⁻¹ • conjWirtingerDeriv f z 1 = (2 : ℂ)⁻¹ • ((w - z)⁻¹ • (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I)) := fun z => by
    rw [conjWirtingerDeriv_apply, mul_one, smul_comm]
  simp only [h2]
  rw [integral_smul, smul_smul, ← mul_inv, mul_comm (Real.pi : ℂ) 2]; exact h1

end TauCeti

end

end

section

set_option maxSynthPendingDepth 3

section

namespace Matrix

/-- The topology underlying the `L∞` operator norm on finite matrices. -/
protected noncomputable abbrev linftyOpTopologicalSpace
    (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [NormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

end Matrix

end

end

section

noncomputable section

set_option maxHeartbeats 4000000

open Bornology Filter Function MeasureTheory Metric Set Topology

open scoped ENNReal Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.RiemannSurface.MeromorphicFunction

section MatrixNormHolomorphy

/-- Operator-norm bound from a uniform entrywise bound on an $m \times m$ matrix. -/
theorem matrix_norm_le_of_entry_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ (m : ℝ) * c := by
  rw [Matrix.linfty_opNorm_def]
  let cnn : NNReal := ⟨c, hc⟩
  have hnn : ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin m, ‖A i j‖₊) ≤
      (m : NNReal) * cnn := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : Fin m, ‖A i j‖₊ ≤ ∑ _j : Fin m, cnn :=
          Finset.sum_le_sum fun j _ ↦ by exact_mod_cast hA i j
      _ = (m : NNReal) * cnn := by simp
  exact_mod_cast hnn

/-- The operator norm of the identity matrix is at most $1$ (including $m = 0$). -/
theorem norm_one_matrix_le (m : ℕ) :
    ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hnn : ((Finset.univ : Finset (Fin m)).sup fun i ↦
      ∑ j : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact_mod_cast hnn

def entryEvalCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

lemma matrix_eq_sum_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    A = ∑ i : Fin m, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℂ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hjc; simp [hjc]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro i _ hir
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hir]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- A matrix-valued map is `DifferentiableWithinAt` iff every entry is. -/
theorem differentiableWithinAt_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {s : Set ℂ} {w : ℂ} :
    DifferentiableWithinAt ℂ F s w ↔ ∀ i j, DifferentiableWithinAt ℂ (fun z ↦ F z i j) s w := by
  constructor
  · intro hF i j
    exact (entryEvalCLM i j).differentiableAt.comp_differentiableWithinAt w hF
  · intro hF
    have heq : F = fun z ↦ ∑ i : Fin m, ∑ j : Fin m, F z i j • Matrix.single i j (1 : ℂ) :=
      funext fun z ↦ matrix_eq_sum_single (F z)
    rw [heq]
    refine DifferentiableWithinAt.fun_sum fun i _ ↦ DifferentiableWithinAt.fun_sum fun j _ ↦ ?_
    exact (hF i j).smul_const (Matrix.single i j (1 : ℂ))

lemma differentiableAt_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {w : ℂ} :
    DifferentiableAt ℂ F w ↔ ∀ i j, DifferentiableAt ℂ (fun z ↦ F z i j) w := by
  simp only [← differentiableWithinAt_univ, differentiableWithinAt_matrix_iff]

/-- A matrix-valued map is `DifferentiableOn` iff every entry is. -/
theorem differentiableOn_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {s : Set ℂ} :
    DifferentiableOn ℂ F s ↔ ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) s := by
  constructor
  · intro hF i j z hz
    exact (differentiableWithinAt_matrix_iff.mp (hF z hz)) i j
  · intro hF z hz
    exact differentiableWithinAt_matrix_iff.mpr fun i j ↦ hF i j z hz

/-- A matrix-valued map is entire iff every entry is entire. -/
theorem differentiable_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} :
    Differentiable ℂ F ↔ ∀ i j, Differentiable ℂ (fun z ↦ F z i j) := by
  constructor
  · intro hF i j z; exact (differentiableAt_matrix_iff.mp (hF z)) i j
  · intro hF z; exact differentiableAt_matrix_iff.mpr fun i j ↦ hF i j z

lemma differentiableWithinAt_finset_prod {ι : Type*}
    {t : Finset ι} {f : ι → ℂ → ℂ} {s : Set ℂ} {w : ℂ}
    (hf : ∀ i ∈ t, DifferentiableWithinAt ℂ (f i) s w) :
    DifferentiableWithinAt ℂ (fun z ↦ ∏ i ∈ t, f i z) s w := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using differentiableWithinAt_const (1 : ℂ)
  | insert a t ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_sum_aux {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {t : Finset ι} {f : ι → X → E} {s : Set X} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_prod_aux {ι X : Type*} [TopologicalSpace X]
    {t : Finset ι} {f : ι → X → ℂ} {s : Set X} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of a holomorphic matrix family is holomorphic. -/
theorem differentiableWithinAt_matrix_det {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {s : Set ℂ} {w : ℂ} (hF : DifferentiableWithinAt ℂ F s w) :
    DifferentiableWithinAt ℂ (fun z ↦ (F z).det) s w := by
  have he := differentiableWithinAt_matrix_iff.mp hF
  have hdet : (fun z ↦ (F z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, F z (σ i) i := by
    funext z; simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine DifferentiableWithinAt.fun_sum fun σ _ ↦
    (differentiableWithinAt_const _).mul (differentiableWithinAt_finset_prod fun i _ ↦ ?_)
  exact he (σ i) i

/-- The adjugate of a holomorphic matrix family is holomorphic. -/
theorem differentiableWithinAt_matrix_adjugate {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {s : Set ℂ} {w : ℂ} (hF : DifferentiableWithinAt ℂ F s w) :
    DifferentiableWithinAt ℂ (fun z ↦ (F z).adjugate) s w := by
  have he := differentiableWithinAt_matrix_iff.mp hF
  refine differentiableWithinAt_matrix_iff.mpr fun i j ↦ ?_
  have hadj : (fun z ↦ (F z).adjugate i j) =
      fun z ↦ ((F z).updateRow j (Pi.single i 1)).det := by
    funext z; exact Matrix.adjugate_apply (F z) i j
  rw [hadj]
  refine differentiableWithinAt_matrix_det (differentiableWithinAt_matrix_iff.mpr fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    have hconst : (fun z : ℂ ↦ ((F z).updateRow r (Pi.single i 1)) r c) =
        fun _ : ℂ ↦ Pi.single (M := fun _ : Fin m ↦ ℂ) i (1 : ℂ) c :=
      funext fun z ↦ by rw [Matrix.updateRow_self]
    rw [hconst]
    exact differentiableWithinAt_const _
  · have hsame : (fun z : ℂ ↦ ((F z).updateRow j (Pi.single i 1)) r c) = fun z ↦ F z r c :=
      funext fun z ↦ by rw [Matrix.updateRow_ne hr]
    rw [hsame]
    exact he r c

/-- Pointwise matrix inversion preserves holomorphy wherever the matrix is invertible. -/
theorem differentiableOn_matrix_inv {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {s : Set ℂ}
    (hF : DifferentiableOn ℂ F s) (hu : ∀ z ∈ s, IsUnit (F z)) :
    DifferentiableOn ℂ (fun z ↦ (F z)⁻¹) s := by
  intro z hz
  have hdet_ne : (F z).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (F z)).mp (hu z hz)).ne_zero
  have heq : (fun w ↦ (F w)⁻¹) = fun w ↦ (F w).det⁻¹ • (F w).adjugate := by
    funext w; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((differentiableWithinAt_matrix_det (hF z hz)).inv hdet_ne).smul
    (differentiableWithinAt_matrix_adjugate (hF z hz))

/-- Pointwise matrix inversion is continuous wherever the matrix is continuous and invertible. -/
theorem continuousOn_matrix_inv {m : ℕ} {X : Type*} [TopologicalSpace X]
    {F : X → Matrix (Fin m) (Fin m) ℂ} {s : Set X}
    (hF : ContinuousOn F s) (hu : ∀ x ∈ s, IsUnit (F x)) :
    ContinuousOn (fun x ↦ (F x)⁻¹) s := by
  have heq : (fun x ↦ (F x)⁻¹) = fun x ↦ (F x).det⁻¹ • (F x).adjugate :=
    funext fun x ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hcont_entry : ∀ i j, ContinuousOn (fun x ↦ F x i j) s := fun i j ↦
    (entryEvalCLM i j).continuous.comp_continuousOn hF
  have hdet : ContinuousOn (fun x ↦ (F x).det) s := by
    have : (fun x ↦ (F x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, F x (σ i) i :=
      funext fun x ↦ by simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact continuousOn_finset_sum_aux (E := ℂ) fun σ _ ↦
      continuousOn_const.mul (continuousOn_finset_prod_aux fun i _ ↦ hcont_entry (σ i) i)
  have hadj : ContinuousOn (fun x ↦ (F x).adjugate) s := by
    have : (fun x ↦ (F x).adjugate) = fun x ↦
        ∑ i : Fin m, ∑ j : Fin m, (F x).adjugate i j • Matrix.single i j (1 : ℂ) :=
      funext fun x ↦ matrix_eq_sum_single (F x).adjugate
    rw [this]
    refine continuousOn_finset_sum_aux (E := Matrix (Fin m) (Fin m) ℂ) fun i _ ↦
      continuousOn_finset_sum_aux (E := Matrix (Fin m) (Fin m) ℂ) fun j _ ↦ ?_
    refine ContinuousOn.smul
      (?_ : ContinuousOn (fun x ↦ (F x).adjugate i j) s) continuousOn_const
    have hdet' : (fun x ↦ (F x).adjugate i j) = fun x ↦
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin m, ((F x).updateRow j (Pi.single i 1)) (σ r) r :=
      funext fun x ↦ by rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def]
    rw [hdet']
    refine continuousOn_finset_sum_aux (E := ℂ) fun σ _ ↦
      continuousOn_const.mul (continuousOn_finset_prod_aux fun r _ ↦ ?_)
    by_cases hr : σ r = j
    · simp only [hr, Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hcont_entry (σ r) r
  refine (hdet.inv₀ fun x hx ↦ ?_).smul hadj
  exact ((Matrix.isUnit_iff_isUnit_det (F x)).mp (hu x hx)).ne_zero

/-- Elementary Neumann-series invertibility and norm bounds for `1 + X` when `‖X‖ < 1`. -/
theorem isUnit_one_add_of_norm_lt_one {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ‖X‖ < 1) :
    IsUnit (1 + X) ∧
      ‖(1 + X)⁻¹ - 1‖ ≤ ‖X‖ / (1 - ‖X‖) ∧
      ‖(1 + X)⁻¹‖ ≤ 1 / (1 - ‖X‖) := by
  have hunit : IsUnit (1 + X) := by
    have hu : IsUnit (1 - (-X)) := (Units.oneSub (-X) (by simpa using hX)).isUnit
    rwa [sub_neg_eq_add] at hu
  have hdet : IsUnit (1 + X).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + X) hdet
  have hdiff : (1 + X)⁻¹ - 1 = -X * (1 + X)⁻¹ := by
    calc (1 + X)⁻¹ - 1 = (1 + X)⁻¹ - (1 + X) * (1 + X)⁻¹ := by rw [hmul]
      _ = (1 - (1 + X)) * (1 + X)⁻¹ := by rw [sub_mul, one_mul]
      _ = -X * (1 + X)⁻¹ := by congr 1; abel
  have h1X : 0 < 1 - ‖X‖ := sub_pos.mpr hX
  have hnorm_inv : ‖(1 + X)⁻¹‖ ≤ 1 + ‖(1 + X)⁻¹ - 1‖ := by
    calc ‖(1 + X)⁻¹‖ = ‖(1 : Matrix (Fin m) (Fin m) ℂ) + ((1 + X)⁻¹ - 1)‖ := by abel_nf
      _ ≤ ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ + ‖(1 + X)⁻¹ - 1‖ := norm_add_le _ _
      _ ≤ 1 + ‖(1 + X)⁻¹ - 1‖ := by linarith [norm_one_matrix_le m]
  have hstep : ‖(1 + X)⁻¹ - 1‖ ≤ ‖X‖ * (1 + ‖(1 + X)⁻¹ - 1‖) := by
    calc ‖(1 + X)⁻¹ - 1‖ = ‖-X * (1 + X)⁻¹‖ := by rw [hdiff]
      _ = ‖-(X * (1 + X)⁻¹)‖ := by rw [neg_mul]
      _ = ‖X * (1 + X)⁻¹‖ := norm_neg _
      _ ≤ ‖X‖ * ‖(1 + X)⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖X‖ * (1 + ‖(1 + X)⁻¹ - 1‖) :=
          mul_le_mul_of_nonneg_left hnorm_inv (norm_nonneg X)
  have hbound1 : ‖(1 + X)⁻¹ - 1‖ ≤ ‖X‖ / (1 - ‖X‖) := by
    rw [le_div_iff₀ h1X]
    nlinarith
  have hbound2 : ‖(1 + X)⁻¹‖ ≤ 1 / (1 - ‖X‖) := by
    calc ‖(1 + X)⁻¹‖ ≤ 1 + ‖X‖ / (1 - ‖X‖) := hnorm_inv.trans (by linarith)
      _ = 1 / (1 - ‖X‖) := by field_simp [ne_of_gt h1X]; ring
  exact ⟨hunit, hbound1, hbound2⟩

/-- A sequence of holomorphic matrix families on an open set `U` whose consecutive steps decay like
`(1 / 2) ^ (n + 1)` converges uniformly on `U` to a holomorphic matrix family `L`. -/
theorem exists_differentiableOn_of_norm_step_le {m : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {X : ℕ → ℂ → Matrix (Fin m) (Fin m) ℂ} (hX : ∀ n, DifferentiableOn ℂ (X n) U)
    (hstep : ∀ n, ∀ z ∈ U, ‖X (n + 1) z - X n z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    ∃ L : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ L U ∧
      (∀ n, ∀ z ∈ U, ‖L z - X n z‖ ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ z ∈ U, Tendsto (fun n ↦ X n z) atTop (𝓝 (L z))) := by
  have hentry_cauchy : ∀ z ∈ U, ∀ i j : Fin m, CauchySeq (fun n ↦ X n z i j) := fun z hz i j ↦
    cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖X (n + 1) z i j - X n z i j‖ = ‖(X (n + 1) z - X n z) i j‖ := rfl
        _ ≤ ‖X (n + 1) z - X n z‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := hstep n z hz
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ']
  have hex : ∀ z : ℂ, ∀ i j : Fin m, ∃ l : ℂ,
      z ∈ U → Tendsto (fun n ↦ X n z i j) atTop (𝓝 l) := fun z i j ↦ by
    by_cases hz : z ∈ U
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hentry_cauchy z hz i j)
      exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose L0 hL using hex
  let L : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Matrix.of (L0 z)
  have hnorm_bound : ∀ n, ∀ z ∈ U, ‖L z - X n z‖ ≤ (1 / 2 : ℝ) ^ n := fun n z hz ↦ by
    have hfin : ∀ k : ℕ, ‖X (n + k) z - X n z‖ ≤ (1 / 2 : ℝ) ^ n := fun k ↦ by
      have htri : ‖X (n + k) z - X n z‖ ≤
          ∑ j ∈ Finset.range k, ‖X (n + j + 1) z - X (n + j) z‖ := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← add_assoc]
          have hsplit : X (n + k + 1) z - X n z =
              (X (n + k) z - X n z) + (X (n + k + 1) z - X (n + k) z) := by abel
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add ih le_rfl)
      refine htri.trans ?_
      have hterm : ∑ j ∈ Finset.range k, ‖X (n + j + 1) z - X (n + j) z‖ ≤
          ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun j _ ↦ (hstep (n + j) z hz).trans_eq ?_
        rw [pow_add, pow_succ]; ring
      refine hterm.trans ?_
      rw [← Finset.mul_sum]
      have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have hrew : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
        rw [hrew]
        have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hrow : ∀ i : Fin m, ∑ j : Fin m, ‖(L z - X n z) i j‖ ≤ (1 / 2 : ℝ) ^ n := fun i ↦ by
      have hfin_row : ∀ k : ℕ, ∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖ ≤ (1 / 2 : ℝ) ^ n := by
        intro k
        have hle_sup : (∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖₊ : NNReal) ≤
            (Finset.univ : Finset (Fin m)).sup
              fun r ↦ ∑ j : Fin m, ‖(X (n + k) z - X n z) r j‖₊ :=
          Finset.le_sup
            (f := fun r ↦ ∑ j : Fin m, ‖(X (n + k) z - X n z) r j‖₊) (Finset.mem_univ i)
        calc ∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖
            = ((∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖₊ : NNReal) : ℝ) := by push_cast; rfl
          _ ≤ ‖X (n + k) z - X n z‖ := by rw [Matrix.linfty_opNorm_def]; exact_mod_cast hle_sup
          _ ≤ (1 / 2 : ℝ) ^ n := hfin k
      have hlim_row : Tendsto (fun k ↦ ∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖) atTop
          (𝓝 (∑ j : Fin m, ‖(L z - X n z) i j‖)) := by
        have hsum : ∀ s : Finset (Fin m),
            Tendsto (fun k ↦ ∑ j ∈ s, ‖(X (n + k) z - X n z) i j‖) atTop
              (𝓝 (∑ j ∈ s, ‖(L z - X n z) i j‖)) := fun s ↦ by
          classical
          refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
          simp only [Finset.sum_insert ha]
          have hterm : Tendsto (fun k ↦ ‖(X (n + k) z - X n z) i a‖) atTop
              (𝓝 ‖(L z - X n z) i a‖) := by
            have h1 : Tendsto (fun k ↦ X (n + k) z i a) atTop (𝓝 (L z i a)) :=
              ((hL z i a hz).comp (tendsto_add_atTop_nat n)).congr fun k ↦ by dsimp; rw [add_comm]
            exact (h1.sub (tendsto_const_nhds (x := X n z i a))).norm
          exact hterm.add ih
        exact hsum Finset.univ
      exact le_of_tendsto hlim_row (Filter.Eventually.of_forall hfin_row)
    rw [Matrix.linfty_opNorm_def]
    have hnn : ((Finset.univ : Finset (Fin m)).sup
        fun i ↦ ∑ j : Fin m, ‖(L z - X n z) i j‖₊) ≤ Real.toNNReal ((1 / 2 : ℝ) ^ n) := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      simpa using hrow i
    simpa [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)] using
      NNReal.coe_le_coe.mpr hnn
  have hL_tendsto : ∀ z ∈ U, Tendsto (fun n ↦ X n z) atTop (𝓝 (L z)) := fun z hz ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [norm_sub_rev]
    exact hnorm_bound n z hz
  have hL_diff : DifferentiableOn ℂ L U := by
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    have hunif : TendstoUniformlyOn (fun n z ↦ X n z i j) (fun z ↦ L z i j) atTop U := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖L z i j - X n z i j‖ = ‖(L z - X n z) i j‖ := rfl
        _ ≤ ‖L z - X n z‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
        _ ≤ (1 / 2 : ℝ) ^ n := hnorm_bound n z hz
        _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ < δ := hN
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun n ↦ (differentiableOn_matrix_iff.mp (hX n)) i j) hU
  exact ⟨L, hL_diff, hnorm_bound, hL_tendsto⟩

end MatrixNormHolomorphy

section AdditiveSplitting

/-- If an integrable map `f : ℂ → E` vanishes on `closedBall w₀ r` ($r > 0$), then its Cauchy
transform is complex differentiable at `w₀`. -/
theorem differentiableAt_cauchyTransform_of_eq_zero_on_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf_int : Integrable f volume) {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ z ∈ closedBall w₀ r, f z = 0) :
    DifferentiableAt ℂ (TauCeti.cauchyTransform f) w₀ := by
  let F : ℂ → ℂ → E := fun w z ↦ (w - z)⁻¹ • f z
  let F' : ℂ → ℂ → E := fun w z ↦ -((w - z) ^ 2)⁻¹ • f z
  let bound : ℂ → ℝ := fun z ↦ (4 / r ^ 2) * ‖f z‖
  have hsep : ∀ w ∈ ball w₀ (r / 2), ∀ z, f z ≠ 0 → r / 2 < ‖w - z‖ := by
    intro w hw z hfz
    have hzr : r < ‖z - w₀‖ := by
      by_contra hle
      push Not at hle
      exact hfz (hzero z (mem_closedBall_iff_norm.mpr hle))
    have hwr : ‖w - w₀‖ < r / 2 := mem_ball_iff_norm.mp hw
    have htri : ‖z - w₀‖ ≤ ‖z - w‖ + ‖w - w₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - w₀)
    rw [norm_sub_rev z w] at htri
    linarith
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    exact (continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable.smul
      hf_int.aestronglyMeasurable
  have hF_int : Integrable (F w₀) volume := by
    refine Integrable.mono' (hf_int.norm.const_mul r⁻¹)
      ((continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable.smul
        hf_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    by_cases hfz : f z = 0
    · simp [F, hfz]
    · have hzr : r < ‖w₀ - z‖ := by
        by_contra hle
        push Not at hle
        rw [norm_sub_rev] at hle
        exact hfz (hzero z (mem_closedBall_iff_norm.mpr hle))
      rw [norm_smul, norm_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hzr.le) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' w₀) volume := by
    have h1 : Measurable (fun z : ℂ ↦ -((w₀ - z) ^ 2)⁻¹) :=
      (((continuous_const.sub continuous_id).pow 2).measurable.inv).neg
    exact h1.aestronglyMeasurable.smul hf_int.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ w ∈ ball w₀ (r / 2), ‖F' w z‖ ≤ bound z :=
    ae_of_all _ fun z w hw ↦ by
      by_cases hfz : f z = 0
      · simp [F', bound, hfz]
      · have hgt : r / 2 < ‖w - z‖ := hsep w hw z hfz
        have hpos : 0 < r / 2 := half_pos hr
        rw [norm_smul, norm_neg, norm_inv, norm_pow]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hsq : (r / 2) ^ 2 ≤ ‖w - z‖ ^ 2 := by nlinarith
        calc (‖w - z‖ ^ 2)⁻¹ ≤ ((r / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
          _ = 4 / r ^ 2 := by field_simp [ne_of_gt hr]; ring
  have h_diff : ∀ᵐ z ∂volume, ∀ w ∈ ball w₀ (r / 2), HasDerivAt (F · z) (F' w z) w :=
    ae_of_all _ fun z w hw ↦ by
      by_cases hfz : f z = 0
      · have hconst : (fun x ↦ F x z) = fun _ ↦ (0 : E) := funext fun x ↦ by simp [F, hfz]
        rw [hconst]
        simpa [F', hfz] using hasDerivAt_const w (0 : E)
      · have hne : w - z ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans (hsep w hw z hfz))
        have hd1 : HasDerivAt (fun x : ℂ ↦ (x - z)⁻¹) (-((w - z) ^ 2)⁻¹) w := by
          have hd0 : HasDerivAt (fun x : ℂ ↦ (x - z)⁻¹) (-(1 : ℂ) / (w - z) ^ 2) w :=
            ((hasDerivAt_id w).sub_const z).inv hne
          simpa [div_eq_mul_inv] using hd0
        simpa [F, F'] using hd1.smul_const (f z)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds w₀ (half_pos hr)) hF_meas hF_int hF'_meas h_bound
    (hf_int.norm.const_mul (4 / r ^ 2)) h_diff).2
  have hct : TauCeti.cauchyTransform f = fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, F w z :=
    funext fun w ↦ TauCeti.cauchyTransform_apply f w
  rw [hct]
  exact (hderiv.const_smul (Real.pi : ℂ)⁻¹).differentiableAt

/-- Explicit additive-splitting operator-norm constant depending only on the support radius $R$ and
cutoff derivative bound $M_d$. -/
def additiveSplitConst (R Md : ℝ) : ℝ :=
  1 + max
    (Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal)
    (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * Md

theorem one_le_additiveSplitConst {R Md : ℝ} (hR : 0 < R) (hMd : 0 ≤ Md) :
    1 ≤ additiveSplitConst R Md := by
  dsimp only [additiveSplitConst]
  have h1 : (0 : ℝ) ≤ Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R) := by
    have hπ : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
    have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
    have hvol : 0 ≤ volume.real (closedBall (0 : ℂ) R) := ENNReal.toReal_nonneg
    positivity
  have hmax : (0 : ℝ) ≤ max
      (Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal)
      (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) :=
    le_trans h1 (le_max_right _ _)
  linarith [mul_nonneg hmax hMd]

/-- **Zero-shrinkage additive splitting** via the Cauchy transform: given open $U_1, U_2 \subseteq
\mathbb{C}$ and a smooth cutoff $\chi$ transitioning inside $(U_1 \cap U_2) \cap \overline{B}(0,R)$,
any bounded holomorphic $G : U_1 \cap U_2 \to E$ splits as $G = T_1 - T_2$ with $T_i$ holomorphic
on all of $U_i$ and uniformly bounded by `additiveSplitConst R Md * B`. -/
theorem exists_additive_splitting_of_cutoff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {χ : ℂ → ℝ} (hχ_diff : ContDiff ℝ 2 χ) (hχ_bound : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) (hχ_zero : ∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0)
    {Md R : ℝ} (hMd : 0 ≤ Md) (hR : 0 < R)
    (hχ_deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ Md)
    (hχ_supp : ∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) R)
    {G : ℂ → E} (hG_diff : DifferentiableOn ℂ G (U₁ ∩ U₂))
    {B : ℝ} (hB : 0 ≤ B) (hG_bound : ∀ z ∈ U₁ ∩ U₂, ‖G z‖ ≤ B) :
    ∃ (T₁ T₂ : ℂ → E),
      DifferentiableOn ℂ T₁ U₁ ∧
      DifferentiableOn ℂ T₂ U₂ ∧
      (∀ z ∈ U₁ ∩ U₂, T₁ z - T₂ z = G z) ∧
      (∀ z ∈ U₁, ‖T₁ z‖ ≤ additiveSplitConst R Md * B) ∧
      (∀ z ∈ U₂, ‖T₂ z‖ ≤ additiveSplitConst R Md * B) ∧
      ((∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂) → Tendsto T₂ (cobounded ℂ) (𝓝 0)) := by
  classical
  let χc : ℂ → ℂ := fun z ↦ (χ z : ℂ)
  have hχc_diff2 : ContDiff ℝ 2 χc := Complex.ofRealCLM.contDiff.comp hχ_diff
  have hχc_diff1 : ContDiff ℝ 1 χc := hχc_diff2.of_le (by norm_num)
  have hχc_fderiv : ∀ z, fderiv ℝ χc z = Complex.ofRealCLM.comp (fderiv ℝ χ z) := fun z ↦
    (Complex.ofRealCLM.hasFDerivAt.comp z
      (hχ_diff.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hconj_bound : ∀ z, ‖TauCeti.conjWirtingerDeriv χc z 1‖ ≤ Md := fun z ↦ by
    calc ‖TauCeti.conjWirtingerDeriv χc z 1‖ ≤ ‖fderiv ℝ χc z‖ * ‖(1 : ℂ)‖ :=
          TauCeti.norm_conjWirtingerDeriv_apply_le χc z 1
      _ = ‖Complex.ofRealCLM.comp (fderiv ℝ χ z)‖ := by rw [norm_one, mul_one, hχc_fderiv]
      _ ≤ ‖Complex.ofRealCLM‖ * ‖fderiv ℝ χ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * Md := by
          have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
          exact mul_le_mul h1 (hχ_deriv z) (norm_nonneg _) zero_le_one
      _ = Md := one_mul Md
  have hconj_zero : ∀ z, fderiv ℝ χ z = 0 → TauCeti.conjWirtingerDeriv χc z 1 = 0 := fun z hz ↦ by
    rw [TauCeti.conjWirtingerDeriv_apply, hχc_fderiv, hz]
    simp
  let ψ : ℂ → E := fun z ↦
    if z ∈ U₁ ∩ U₂ then -(TauCeti.conjWirtingerDeriv χc z 1) • G z else 0
  have hψ_supp : support ψ ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    rw [Function.mem_support] at hz
    dsimp only [ψ] at hz
    split_ifs at hz with hmem
    · have hfd : fderiv ℝ χ z ≠ 0 := by
        intro h0
        exact hz (by rw [hconj_zero z h0, neg_zero, zero_smul])
      exact hχ_supp z hmem hfd
    · exact False.elim (hz rfl)
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hψ_supp
  have hψ_bound : ∀ z, ‖ψ z‖ ≤ Md * B := fun z ↦ by
    dsimp only [ψ]
    split_ifs with hmem
    · rw [norm_smul, norm_neg]
      exact mul_le_mul (hconj_bound z) (hG_bound z hmem) (norm_nonneg _) hMd
    · rw [norm_zero]; exact mul_nonneg hMd hB
  have hconj_cont1 : ContDiff ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv χc z 1) := by
    have heq : (fun z ↦ TauCeti.conjWirtingerDeriv χc z 1) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ χc z 1 + Complex.I * fderiv ℝ χc z Complex.I) := by
      funext z; simp [TauCeti.conjWirtingerDeriv_apply]
    rw [heq]
    have hfd1 : ContDiff ℝ 1 (fderiv ℝ χc) := hχc_diff2.fderiv_right (by norm_num)
    have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ χc z 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hfd1
    have h2 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ χc z Complex.I) :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp hfd1
    exact contDiff_const.mul (h1.add (contDiff_const.mul h2))
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hind : ψ = (U₁ ∩ U₂).indicator (fun z ↦ -(TauCeti.conjWirtingerDeriv χc z 1) • G z) := by
      funext z; simp [ψ, Set.indicator]
    rw [hind]
    refine (aestronglyMeasurable_indicator_iff (hU₁.inter hU₂).measurableSet).mpr ?_
    exact ((hconj_cont1.continuous.neg.continuousOn).smul hG_diff.continuousOn).aestronglyMeasurable
      (hU₁.inter hU₂).measurableSet
  have hψ_memLp : MemLp ψ ⊤ volume := memLp_top_of_bound hψ_meas (Md * B) (ae_of_all _ hψ_bound)
  have hψ_int : Integrable ψ volume := by
    have hind : ψ = (closedBall (0 : ℂ) R).indicator ψ := by
      funext z
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · simp [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        by_contra hne
        exact hz (hψ_supp hne)
    rw [hind]
    refine (IntegrableOn.integrable_indicator ?_ isClosed_closedBall.measurableSet)
    refine IntegrableOn.of_bound measure_closedBall_lt_top hψ_meas.restrict (Md * B)
      (ae_of_all _ hψ_bound)
  let u : ℂ → E := TauCeti.cauchyTransform ψ
  let C₀ : ℝ := max
    (Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal)
    (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R))
  have hu_bound : ∀ w : ℂ, ‖u w‖ ≤ C₀ * Md * B := fun w ↦ by
    by_cases hw : w ∈ closedBall (0 : ℂ) (2 * R)
    · have hle := TauCeti.norm_cauchyTransform_le
        hψ_memLp hψ_supp hw
      have h3 : R + 2 * R = 3 * R := by ring
      rw [h3] at hle
      have hlp : (eLpNorm ψ ⊤ volume).toReal ≤ Md * B := by
        have h1 : eLpNorm ψ ⊤ volume ≤ ENNReal.ofReal (Md * B) := by
          rw [eLpNorm_exponent_top hψ_meas]
          exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hψ_bound)
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans
          (by rw [ENNReal.toReal_ofReal (mul_nonneg hMd hB)])
      have hfac_nonneg : 0 ≤ Real.pi⁻¹ *
          (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal :=
        mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ENNReal.toReal_nonneg
      calc ‖u w‖ ≤ Real.pi⁻¹ *
              (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal * (Md * B) :=
            hle.trans (mul_le_mul_of_nonneg_left hlp hfac_nonneg)
        _ ≤ C₀ * (Md * B) := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hMd hB)
        _ = C₀ * Md * B := by ring
    · have hwgt : 2 * R ≤ ‖w‖ := le_of_lt (not_le.mp (by simpa [mem_closedBall_zero_iff] using hw))
      have hmul := TauCeti.norm_mul_norm_cauchyTransform_le hψ_supp hψ_int hwgt
      have hint_le : ∫ z, ‖ψ z‖ ≤ Md * B * volume.real (closedBall (0 : ℂ) R) := by
        have heq : (∫ z, ‖ψ z‖) = ∫ z in closedBall (0 : ℂ) R, ‖ψ z‖ := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro z hz
          have : ψ z = 0 := by
            by_contra hne; exact hz (hψ_supp hne)
          simp [this]
        rw [heq]
        calc ∫ z in closedBall (0 : ℂ) R, ‖ψ z‖
            ≤ ∫ _z in closedBall (0 : ℂ) R, (Md * B) :=
              setIntegral_mono_on hψ_int.norm.integrableOn
                (integrableOn_const measure_closedBall_lt_top.ne)
                isClosed_closedBall.measurableSet (fun z _ ↦ hψ_bound z)
          _ = Md * B * volume.real (closedBall (0 : ℂ) R) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hdiv : ‖u w‖ ≤ (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * (Md * B) := by
        have hstep : 2 * R * ‖u w‖ ≤
            2 * Real.pi⁻¹ * (Md * B * volume.real (closedBall (0 : ℂ) R)) :=
          calc 2 * R * ‖u w‖ ≤ ‖w‖ * ‖u w‖ := mul_le_mul_of_nonneg_right hwgt (norm_nonneg _)
            _ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖ψ z‖ := hmul
            _ ≤ 2 * Real.pi⁻¹ * (Md * B * volume.real (closedBall (0 : ℂ) R)) :=
                mul_le_mul_of_nonneg_left hint_le (by positivity)
        have h2R : 0 < 2 * R := by linarith
        calc ‖u w‖ ≤
              (2 * Real.pi⁻¹ * (Md * B * volume.real (closedBall (0 : ℂ) R))) / (2 * R) :=
              (le_div_iff₀' h2R).mpr hstep
          _ = (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * (Md * B) := by
              field_simp [ne_of_gt hR]
      calc ‖u w‖ ≤ (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * (Md * B) := hdiv
        _ ≤ C₀ * (Md * B) := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hMd hB)
        _ = C₀ * Md * B := by ring
  have hψ_cd1 : ∀ w₀ ∈ U₁ ∪ U₂, ContDiffAt ℝ 1 ψ w₀ := by
    intro w₀ hw₀
    by_cases h12 : w₀ ∈ U₁ ∩ U₂
    · have hev : ψ =ᶠ[𝓝 w₀] fun z ↦ -(TauCeti.conjWirtingerDeriv χc z 1) • G z := by
        filter_upwards [(hU₁.inter hU₂).mem_nhds h12] with z hz
        simp only [ψ, hz, ↓reduceIte]
      have hG_an : AnalyticAt ℂ G w₀ := hG_diff.analyticAt ((hU₁.inter hU₂).mem_nhds h12)
      have hG_cd : ContDiffAt ℝ 1 G w₀ := (hG_an.contDiffAt (n := 1)).restrict_scalars ℝ
      exact ((hconj_cont1.contDiffAt.neg).smul hG_cd).congr_of_eventuallyEq hev
    · have hχ_const : ∀ᶠ z in 𝓝 w₀, fderiv ℝ χ z = 0 := by
        rcases hw₀ with h1 | h2
        · have hmem : w₀ ∈ U₁ \ U₂ := ⟨h1, fun h2 ↦ h12 ⟨h1, h2⟩⟩
          filter_upwards [(hχ_one w₀ hmem).eventuallyEq_nhds] with z hz
          rw [hz.fderiv_eq]; simp
        · have hmem : w₀ ∈ U₂ \ U₁ := ⟨h2, fun h1 ↦ h12 ⟨h1, h2⟩⟩
          filter_upwards [(hχ_zero w₀ hmem).eventuallyEq_nhds] with z hz
          rw [hz.fderiv_eq]; simp
      have hev : ψ =ᶠ[𝓝 w₀] fun _ ↦ (0 : E) := by
        filter_upwards [hχ_const] with z hz
        dsimp only [ψ]
        split_ifs
        · rw [hconj_zero z hz, neg_zero, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hu_dbar : ∀ w₀ ∈ U₁ ∪ U₂,
      DifferentiableAt ℝ u w₀ ∧ TauCeti.conjWirtingerDeriv u w₀ 1 = ψ w₀ := by
    intro w₀ hw₀
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hU₁.union hU₂) w₀ hw₀
    set r : ℝ := ρ / 3
    have hr : 0 < r := by positivity
    have hr2 : 2 * r < ρ := by dsimp only [r]; linarith
    have hcb : closedBall w₀ (2 * r) ⊆ U₁ ∪ U₂ := fun z hz ↦
      hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hr2))
    let θ : ContDiffBump w₀ := ⟨r, 2 * r, hr, by linarith⟩
    let ψ₁ : ℂ → E := fun z ↦ (θ z : ℂ) • ψ z
    let ψ₂ : ℂ → E := fun z ↦ ((1 - θ z : ℝ) : ℂ) • ψ z
    have hψ₁_cpt : HasCompactSupport ψ₁ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ (2 * r)) ?_
      intro z hz
      by_contra hnot
      have hgt : 2 * r ≤ dist z w₀ := le_of_not_ge (by simpa [mem_closedBall] using hnot)
      exact hz (by simp [ψ₁, θ.zero_of_le_dist hgt])
    have hψ₁_cd : ContDiff ℝ 1 ψ₁ := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ closedBall w₀ (2 * r)
      · exact (Complex.ofRealCLM.contDiff.comp θ.contDiff).contDiffAt.smul (hψ_cd1 z (hcb hz))
      · have hev : ψ₁ =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
          have hgt : 2 * r ≤ dist y w₀ := le_of_not_ge (by simpa [mem_closedBall] using hy)
          simp [ψ₁, θ.zero_of_le_dist hgt]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hψ₁_memLp : MemLp ψ₁ ⊤ volume := by
      refine memLp_top_of_bound
        ((Complex.ofRealCLM.continuous.comp θ.continuous).aestronglyMeasurable.smul hψ_meas)
        (Md * B) (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg θ.nonneg]
      exact (mul_le_mul_of_nonneg_right θ.le_one (norm_nonneg _)).trans (by simpa using hψ_bound z)
    have hψ₂_memLp : MemLp ψ₂ ⊤ volume := by
      refine memLp_top_of_bound
        ((Complex.ofRealCLM.continuous.comp
          (continuous_const.sub θ.continuous)).aestronglyMeasurable.smul hψ_meas)
        (Md * B) (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr θ.le_one)]
      have hle1 : 1 - θ z ≤ 1 := by linarith [θ.nonneg (x := z)]
      exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans (by simpa using hψ_bound z)
    have hψ₁_supp : support ψ₁ ⊆ closedBall (0 : ℂ) R := fun z hz ↦
      hψ_supp fun h0 ↦ hz (by simp [ψ₁, h0])
    have hψ₂_supp : support ψ₂ ⊆ closedBall (0 : ℂ) R := fun z hz ↦
      hψ_supp fun h0 ↦ hz (by simp [ψ₂, h0])
    have hψ₂_int : Integrable ψ₂ volume := by
      refine Integrable.mono' hψ_int.norm
        ((Complex.ofRealCLM.continuous.comp
          (continuous_const.sub θ.continuous)).aestronglyMeasurable.smul hψ_meas)
        (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr θ.le_one)]
      have hle1 : 1 - θ z ≤ 1 := by linarith [θ.nonneg (x := z)]
      exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans (by simp)
    have hsplit : u = TauCeti.cauchyTransform ψ₁ + TauCeti.cauchyTransform ψ₂ := by
      funext w
      simp only [u, Pi.add_apply, TauCeti.cauchyTransform_apply, ← smul_add]
      congr 1
      have hi1 := TauCeti.integrable_sub_inv_smul_of_memLp
        hψ₁_memLp hψ₁_supp w
      have hi2 := TauCeti.integrable_sub_inv_smul_of_memLp
        hψ₂_memLp hψ₂_supp w
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [← smul_add]
      congr 1
      dsimp only [ψ₁, ψ₂]
      rw [← add_smul]
      push_cast
      ring_nf
      simp
    have hu₁_fd := hψ₁_cpt.hasFDerivAt_cauchyTransform hψ₁_cd w₀
    have hu₁_db := hψ₁_cpt.conjWirtingerDeriv_cauchyTransform hψ₁_cd w₀
    have hu₂_c : DifferentiableAt ℂ (TauCeti.cauchyTransform ψ₂) w₀ :=
      differentiableAt_cauchyTransform_of_eq_zero_on_ball hψ₂_int hr fun z hz ↦ by
        simp [ψ₂, θ.one_of_mem_closedBall hz]
    have hu₂_r : DifferentiableAt ℝ (TauCeti.cauchyTransform ψ₂) w₀ := hu₂_c.restrictScalars ℝ
    have hu₂_db : TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform ψ₂) w₀ 1 = 0 := by
      rw [hu₂_c.conjWirtingerDeriv_eq_zero]; rfl
    rw [hsplit]
    refine ⟨hu₁_fd.differentiableAt.add hu₂_r, ?_⟩
    rw [TauCeti.conjWirtingerDeriv_add hu₁_fd.differentiableAt hu₂_r]
    change TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform ψ₁) w₀ 1 +
        TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform ψ₂) w₀ 1 = ψ w₀
    rw [hu₁_db, hu₂_db, add_zero]
    simp [ψ₁, θ.one_of_mem_closedBall (mem_closedBall_self hr.le)]
  let T₁ : ℂ → E := fun z ↦ (if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0) - u z
  let T₂ : ℂ → E := fun z ↦ (if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0) - u z
  have hT₁_diff : DifferentiableOn ℂ T₁ U₁ := fun w₀ hw₀ ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hud := hu_dbar w₀ (Or.inl hw₀)
    by_cases h12 : w₀ ∈ U₁ ∩ U₂
    · have hev : T₁ =ᶠ[𝓝 w₀] fun z ↦ (1 - χc z) • G z - u z := by
        filter_upwards [(hU₁.inter hU₂).mem_nhds h12] with z hz
        simp only [T₁, hz, ↓reduceIte]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hG_c : DifferentiableAt ℂ G w₀ :=
        hG_diff.differentiableAt ((hU₁.inter hU₂).mem_nhds h12)
      have h1χ_r : DifferentiableAt ℝ (fun z ↦ 1 - χc z) w₀ :=
        (differentiableAt_const _).sub (hχc_diff1.differentiable one_ne_zero w₀)
      have hprod_r : DifferentiableAt ℝ (fun z ↦ (1 - χc z) • G z) w₀ :=
        h1χ_r.smul (hG_c.restrictScalars ℝ)
      change DifferentiableAt ℂ ((fun z ↦ (1 - χc z) • G z) - u) w₀
      rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hprod_r.sub hud.1)]
      rw [TauCeti.conjWirtingerDeriv_sub hprod_r hud.1]
      change TauCeti.conjWirtingerDeriv (fun z ↦ (1 - χc z) • G z) w₀ 1 -
          TauCeti.conjWirtingerDeriv u w₀ 1 = 0
      rw [TauCeti.conjWirtingerDeriv_smul_apply h1χ_r (hG_c.restrictScalars ℝ) 1,
        hG_c.conjWirtingerDeriv_eq_zero]
      simp only [zero_apply, smul_zero, zero_add, hud.2]
      have hsub1 : TauCeti.conjWirtingerDeriv (fun z ↦ 1 - χc z) w₀ 1 =
          -TauCeti.conjWirtingerDeriv χc w₀ 1 := by
        change TauCeti.conjWirtingerDeriv ((fun _ ↦ (1 : ℂ)) - χc) w₀ 1 = _
        rw [TauCeti.conjWirtingerDeriv_sub (differentiableAt_const _)
          (hχc_diff1.differentiable one_ne_zero w₀)]
        have hc0 : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) w₀ = 0 :=
          (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero
        change TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) w₀ 1 -
            TauCeti.conjWirtingerDeriv χc w₀ 1 = _
        rw [hc0, zero_apply, zero_sub]
      rw [hsub1]
      simp only [ψ, h12, ↓reduceIte, sub_self]
    · have hmem : w₀ ∈ U₁ \ U₂ := ⟨hw₀, fun h2 ↦ h12 ⟨hw₀, h2⟩⟩
      have hev : T₁ =ᶠ[𝓝 w₀] fun z ↦ -u z := by
        filter_upwards [hχ_one w₀ hmem] with z hz
        dsimp only [T₁]
        split_ifs
        · simp [χc, hz]
        · simp
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hψ0 : ψ w₀ = 0 := by simp only [ψ, h12, ↓reduceIte]
      have hu_c : DifferentiableAt ℂ u w₀ :=
        (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hud.1).mpr
          (hud.2.trans hψ0)
      exact hu_c.neg
  have hT₂_diff : DifferentiableOn ℂ T₂ U₂ := fun w₀ hw₀ ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hud := hu_dbar w₀ (Or.inr hw₀)
    by_cases h12 : w₀ ∈ U₁ ∩ U₂
    · have hev : T₂ =ᶠ[𝓝 w₀] fun z ↦ (-χc z) • G z - u z := by
        filter_upwards [(hU₁.inter hU₂).mem_nhds h12] with z hz
        simp only [T₂, hz, ↓reduceIte]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hG_c : DifferentiableAt ℂ G w₀ :=
        hG_diff.differentiableAt ((hU₁.inter hU₂).mem_nhds h12)
      have hnχ_r : DifferentiableAt ℝ (fun z ↦ -χc z) w₀ :=
        (hχc_diff1.differentiable one_ne_zero w₀).neg
      have hprod_r : DifferentiableAt ℝ (fun z ↦ (-χc z) • G z) w₀ :=
        hnχ_r.smul (hG_c.restrictScalars ℝ)
      change DifferentiableAt ℂ ((fun z ↦ (-χc z) • G z) - u) w₀
      rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hprod_r.sub hud.1)]
      rw [TauCeti.conjWirtingerDeriv_sub hprod_r hud.1]
      change TauCeti.conjWirtingerDeriv (fun z ↦ (-χc z) • G z) w₀ 1 -
          TauCeti.conjWirtingerDeriv u w₀ 1 = 0
      rw [TauCeti.conjWirtingerDeriv_smul_apply hnχ_r (hG_c.restrictScalars ℝ) 1,
        hG_c.conjWirtingerDeriv_eq_zero]
      simp only [zero_apply, smul_zero, zero_add, hud.2]
      have hneg1 : TauCeti.conjWirtingerDeriv (fun z ↦ -χc z) w₀ 1 =
          -TauCeti.conjWirtingerDeriv χc w₀ 1 := by
        rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
        have hfneg : fderiv ℝ (fun z ↦ -χc z) w₀ = -fderiv ℝ χc w₀ := fderiv_neg
        rw [hfneg]
        simp only [neg_apply, smul_eq_mul]
        ring
      rw [hneg1]
      simp only [ψ, h12, ↓reduceIte, sub_self]
    · have hmem : w₀ ∈ U₂ \ U₁ := ⟨hw₀, fun h1 ↦ h12 ⟨h1, hw₀⟩⟩
      have hev : T₂ =ᶠ[𝓝 w₀] fun z ↦ -u z := by
        filter_upwards [hχ_zero w₀ hmem] with z hz
        dsimp only [T₂]
        split_ifs
        · simp [χc, hz]
        · simp
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hψ0 : ψ w₀ = 0 := by simp only [ψ, h12, ↓reduceIte]
      have hu_c : DifferentiableAt ℂ u w₀ :=
        (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hud.1).mpr
          (hud.2.trans hψ0)
      exact hu_c.neg
  refine ⟨T₁, T₂, hT₁_diff, hT₂_diff, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [T₁, T₂, hz, ↓reduceIte, sub_sub_sub_cancel_right, ← sub_smul]
    ring_nf
    simp
  · intro z _
    dsimp only [T₁]
    have hfirst : ‖if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0‖ ≤ B := by
      split_ifs with h12
      · rw [norm_smul]
        have h1 : ‖1 - χc z‖ ≤ 1 := by
          have : (1 - χc z) = ((1 - χ z : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hχ_bound z).2)]
          linarith [(hχ_bound z).1]
        exact (mul_le_mul h1 (hG_bound z h12) (norm_nonneg _) zero_le_one).trans (by simp)
      · simpa using hB
    calc ‖(if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0) - u z‖
        ≤ ‖if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0‖ + ‖u z‖ := norm_sub_le _ _
      _ ≤ B + C₀ * Md * B := add_le_add hfirst (hu_bound z)
      _ = additiveSplitConst R Md * B := by dsimp only [additiveSplitConst, C₀]; ring
  · intro z _
    dsimp only [T₂]
    have hfirst : ‖if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0‖ ≤ B := by
      split_ifs with h12
      · rw [norm_smul, norm_neg]
        have h1 : ‖χc z‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hχ_bound z).1]
          exact (hχ_bound z).2
        exact (mul_le_mul h1 (hG_bound z h12) (norm_nonneg _) zero_le_one).trans (by simp)
      · simpa using hB
    calc ‖(if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0) - u z‖
        ≤ ‖if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0‖ + ‖u z‖ := norm_sub_le _ _
      _ ≤ B + C₀ * Md * B := add_le_add hfirst (hu_bound z)
      _ = additiveSplitConst R Md * B := by dsimp only [additiveSplitConst, C₀]; ring
  · intro hbdd
    have hev : T₂ =ᶠ[cobounded ℂ] fun z ↦ -u z := by
      filter_upwards [hbdd] with z hz
      simp only [T₂, hz, ↓reduceIte, zero_sub]
    have hlim : Tendsto (fun z ↦ -u z) (cobounded ℂ) (𝓝 0) := by
      simpa using (hψ_cpt.tendsto_cauchyTransform_cobounded hψ_int).neg
    exact hlim.congr' hev.symm

end AdditiveSplitting

section CartanLemma

/-- **Multiplicative Cartan splitting lemma**: given open $U_1, U_2 \subseteq \mathbb{C}$ and a
smooth cutoff $\chi$ transitioning inside $(U_1 \cap U_2) \cap \overline{B}(0, R)$, any
holomorphic matrix $F$ on $U_1 \cap U_2$ within `(8 * additiveSplitConst R Md)⁻¹` of $1$ factors
as $F = H_1 H_2^{-1}$ with $H_i$ holomorphic and pointwise invertible on all of $U_i$. Moreover,
if $U_1 \cap U_2$ is bounded and $U_2$ is cobounded, then $H_2(w) \to 1$ as $w \to \infty$. -/
theorem exists_cartan_splitting_of_cutoff {m : ℕ}
    {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {χ : ℂ → ℝ} (hχ_diff : ContDiff ℝ 2 χ) (hχ_bound : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) (hχ_zero : ∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0)
    {Md R : ℝ} (hMd : 0 ≤ Md) (hR : 0 < R)
    (hχ_deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ Md)
    (hχ_supp : ∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) R)
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF_diff : DifferentiableOn ℂ F (U₁ ∩ U₂))
    (hF_close : ∀ z ∈ U₁ ∩ U₂, ‖F z - 1‖ ≤ (8 * additiveSplitConst R Md)⁻¹) :
    ∃ (H₁ H₂ : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ H₁ U₁ ∧
      DifferentiableOn ℂ H₂ U₂ ∧
      (∀ z ∈ U₁, IsUnit (H₁ z)) ∧
      (∀ z ∈ U₂, IsUnit (H₂ z)) ∧
      (∀ z ∈ U₁ ∩ U₂, F z = H₁ z * (H₂ z)⁻¹) ∧
      ((∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂) → U₂ ∈ cobounded ℂ →
        Tendsto H₂ (cobounded ℂ) (𝓝 1)) := by
  let C : ℝ := additiveSplitConst R Md
  have hC1 : 1 ≤ C := one_le_additiveSplitConst hR hMd
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let ε : ℝ := (8 * C)⁻¹
  have hεpos : 0 < ε := inv_pos.mpr (by linarith)
  let InvPred (n : ℕ) (S : (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ)) : Prop :=
    let (Fn, Pn, Pin, Qn, Qin) := S
    DifferentiableOn ℂ Fn (U₁ ∩ U₂) ∧
    DifferentiableOn ℂ Pn U₁ ∧ DifferentiableOn ℂ Pin U₁ ∧
    DifferentiableOn ℂ Qn U₂ ∧ DifferentiableOn ℂ Qin U₂ ∧
    (∀ z ∈ U₁, Pn z * Pin z = 1 ∧ Pin z * Pn z = 1) ∧
    (∀ z ∈ U₂, Qn z * Qin z = 1 ∧ Qin z * Qn z = 1) ∧
    (∀ z ∈ U₁ ∩ U₂, F z = Pn z * Fn z * Qin z) ∧
    (∀ z ∈ U₁ ∩ U₂, ‖Fn z - 1‖ ≤ ε / 2 ^ n) ∧
    (∀ z ∈ U₁, ‖Pn z‖ ≤ 2 - (1 / 2 : ℝ) ^ n ∧ ‖Pin z‖ ≤ 2 - (1 / 2 : ℝ) ^ n) ∧
    (∀ z ∈ U₂, ‖Qn z‖ ≤ 2 - (1 / 2 : ℝ) ^ n ∧ ‖Qin z‖ ≤ 2 - (1 / 2 : ℝ) ^ n) ∧
    ((∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂) → U₂ ∈ cobounded ℂ →
      Tendsto Qn (cobounded ℂ) (𝓝 1) ∧ Tendsto Qin (cobounded ℂ) (𝓝 1))
  have hstep : ∀ n S, InvPred n S → ∃ S', InvPred (n + 1) S' ∧
      (∀ z ∈ U₁, ‖S'.2.1 z - S.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖S'.2.2.1 z - S.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ z ∈ U₂, ‖S'.2.2.2.1 z - S.2.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖S'.2.2.2.2 z - S.2.2.2.2 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
    rintro n ⟨Fn, Pn, Pin, Qn, Qin⟩
      ⟨hFn_d, hPn_d, hPin_d, hQn_d, hQin_d, hPinv, hQinv, hfac, hFn_cl, hPn_bd, hQn_bd, hQ_cob⟩
    have hB : 0 ≤ ε / 2 ^ n := div_nonneg hεpos.le (by positivity)
    obtain ⟨An, Bn, hAn_d, hBn_d, hAB, hAn_bd, hBn_bd, hBn_cob⟩ :=
      exists_additive_splitting_of_cutoff hU₁ hU₂ hχ_diff hχ_bound hχ_one hχ_zero
        hMd hR hχ_deriv hχ_supp (hFn_d.sub (differentiableOn_const 1)) hB hFn_cl
    have hCε : C * (ε / 2 ^ n) = (1 / 8 : ℝ) / 2 ^ n := by
      dsimp only [ε]; field_simp [ne_of_gt hCpos]
    have hAn_le : ∀ z ∈ U₁, ‖An z‖ ≤ (1 / 8 : ℝ) / 2 ^ n := fun z hz ↦ by
      rw [← hCε]; exact hAn_bd z hz
    have hBn_le : ∀ z ∈ U₂, ‖Bn z‖ ≤ (1 / 8 : ℝ) / 2 ^ n := fun z hz ↦ by
      rw [← hCε]; exact hBn_bd z hz
    have hpow_ge : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h2p : (0 : ℝ) < 2 ^ n := by positivity
    have hAn_lt : ∀ z ∈ U₁, ‖An z‖ < 1 := fun z hz ↦
      lt_of_le_of_lt (hAn_le z hz) (by rw [div_lt_one h2p]; linarith)
    have hBn_lt : ∀ z ∈ U₂, ‖Bn z‖ < 1 := fun z hz ↦
      lt_of_le_of_lt (hBn_le z hz) (by rw [div_lt_one h2p]; linarith)
    let Un : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ 1 + An z
    let Vn : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ 1 + Bn z
    have hUn_u : ∀ z ∈ U₁, IsUnit (Un z) := fun z hz ↦
      (isUnit_one_add_of_norm_lt_one (hAn_lt z hz)).1
    have hVn_u : ∀ z ∈ U₂, IsUnit (Vn z) := fun z hz ↦
      (isUnit_one_add_of_norm_lt_one (hBn_lt z hz)).1
    have hUn_inv_sub : ∀ z ∈ U₁, ‖(Un z)⁻¹ - 1‖ ≤ (1 / 4 : ℝ) / 2 ^ n := fun z hz ↦ by
      have h1 := (isUnit_one_add_of_norm_lt_one (hAn_lt z hz)).2.1
      have h2 := hAn_le z hz
      have h3 : (7 / 8 : ℝ) ≤ 1 - ‖An z‖ := by
        have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
        linarith
      calc ‖(Un z)⁻¹ - 1‖ ≤ ‖An z‖ / (1 - ‖An z‖) := h1
        _ ≤ ((1 / 8 : ℝ) / 2 ^ n) / (7 / 8) :=
            div_le_div₀ (by positivity) h2 (by norm_num) h3
        _ ≤ (1 / 4 : ℝ) / 2 ^ n := by
            rw [div_div, div_le_div_iff₀ (by positivity) h2p]
            nlinarith [hpow_ge]
    have hVn_inv_sub : ∀ z ∈ U₂, ‖(Vn z)⁻¹ - 1‖ ≤ (1 / 4 : ℝ) / 2 ^ n := fun z hz ↦ by
      have h1 := (isUnit_one_add_of_norm_lt_one (hBn_lt z hz)).2.1
      have h2 := hBn_le z hz
      have h3 : (7 / 8 : ℝ) ≤ 1 - ‖Bn z‖ := by
        have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
        linarith
      calc ‖(Vn z)⁻¹ - 1‖ ≤ ‖Bn z‖ / (1 - ‖Bn z‖) := h1
        _ ≤ ((1 / 8 : ℝ) / 2 ^ n) / (7 / 8) :=
            div_le_div₀ (by positivity) h2 (by norm_num) h3
        _ ≤ (1 / 4 : ℝ) / 2 ^ n := by
            rw [div_div, div_le_div_iff₀ (by positivity) h2p]
            nlinarith [hpow_ge]
    have hUn_inv_le : ∀ z ∈ U₁, ‖(Un z)⁻¹‖ ≤ 2 := fun z hz ↦ by
      have h1 := (isUnit_one_add_of_norm_lt_one (hAn_lt z hz)).2.2
      have h2 : (1 / 2 : ℝ) ≤ 1 - ‖An z‖ := by
        have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
        linarith [hAn_le z hz]
      calc ‖(Un z)⁻¹‖ ≤ 1 / (1 - ‖An z‖) := h1
        _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) h2
        _ = 2 := by norm_num
    let Fn' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ (Un z)⁻¹ * Fn z * Vn z
    let Pn' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Pn z * Un z
    let Pin' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ (Un z)⁻¹ * Pin z
    let Qn' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Qn z * Vn z
    let Qin' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ (Vn z)⁻¹ * Qin z
    have hUn_d : DifferentiableOn ℂ Un U₁ := (differentiableOn_const 1).add hAn_d
    have hVn_d : DifferentiableOn ℂ Vn U₂ := (differentiableOn_const 1).add hBn_d
    have hUni_d : DifferentiableOn ℂ (fun z ↦ (Un z)⁻¹) U₁ :=
      differentiableOn_matrix_inv hUn_d hUn_u
    have hVni_d : DifferentiableOn ℂ (fun z ↦ (Vn z)⁻¹) U₂ :=
      differentiableOn_matrix_inv hVn_d hVn_u
    have h2_eighth : 2 * ((1 / 8 : ℝ) / 2 ^ n) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      rw [one_div_pow, pow_succ]
      have : (2 : ℝ) * (1 / 8 / 2 ^ n) = 1 / (4 * 2 ^ n) := by field_simp [ne_of_gt h2p]; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpow_ge]
    have h4_two : ((1 / 4 : ℝ) / 2 ^ n) * 2 = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [one_div_pow, pow_succ]
      field_simp [ne_of_gt h2p]
      ring
    have hPn_step : ∀ z ∈ U₁, ‖Pn' z - Pn z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Pn' z - Pn z = Pn z * An z := by
        dsimp only [Pn', Un]; rw [mul_add, mul_one, add_sub_cancel_left]
      rw [hdiff]
      have h2 : ‖Pn z‖ ≤ 2 :=
        (hPn_bd z hz).1.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖Pn z * An z‖ ≤ ‖Pn z‖ * ‖An z‖ := norm_mul_le _ _
        _ ≤ 2 * ((1 / 8 : ℝ) / 2 ^ n) := mul_le_mul h2 (hAn_le z hz) (norm_nonneg _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := h2_eighth
    have hPin_step : ∀ z ∈ U₁, ‖Pin' z - Pin z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Pin' z - Pin z = ((Un z)⁻¹ - 1) * Pin z := by
        dsimp only [Pin']; rw [sub_mul, one_mul]
      rw [hdiff]
      have h2 : ‖Pin z‖ ≤ 2 :=
        (hPn_bd z hz).2.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖((Un z)⁻¹ - 1) * Pin z‖ ≤ ‖(Un z)⁻¹ - 1‖ * ‖Pin z‖ := norm_mul_le _ _
        _ ≤ ((1 / 4 : ℝ) / 2 ^ n) * 2 :=
            mul_le_mul (hUn_inv_sub z hz) h2 (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) := h4_two
    have hQn_step : ∀ z ∈ U₂, ‖Qn' z - Qn z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Qn' z - Qn z = Qn z * Bn z := by
        dsimp only [Qn', Vn]; rw [mul_add, mul_one, add_sub_cancel_left]
      rw [hdiff]
      have h2 : ‖Qn z‖ ≤ 2 :=
        (hQn_bd z hz).1.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖Qn z * Bn z‖ ≤ ‖Qn z‖ * ‖Bn z‖ := norm_mul_le _ _
        _ ≤ 2 * ((1 / 8 : ℝ) / 2 ^ n) := mul_le_mul h2 (hBn_le z hz) (norm_nonneg _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := h2_eighth
    have hQin_step : ∀ z ∈ U₂, ‖Qin' z - Qin z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Qin' z - Qin z = ((Vn z)⁻¹ - 1) * Qin z := by
        dsimp only [Qin']; rw [sub_mul, one_mul]
      rw [hdiff]
      have h2 : ‖Qin z‖ ≤ 2 :=
        (hQn_bd z hz).2.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖((Vn z)⁻¹ - 1) * Qin z‖ ≤ ‖(Vn z)⁻¹ - 1‖ * ‖Qin z‖ := norm_mul_le _ _
        _ ≤ ((1 / 4 : ℝ) / 2 ^ n) * 2 :=
            mul_le_mul (hVn_inv_sub z hz) h2 (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) := h4_two
    have hhalf_eq : (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) = 2 - (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; ring
    refine ⟨(Fn', Pn', Pin', Qn', Qin'), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun z hz ↦ ⟨hPn_step z hz, hPin_step z hz⟩,
      fun z hz ↦ ⟨hQn_step z hz, hQin_step z hz⟩⟩
    · exact ((hUni_d.mono inter_subset_left).mul hFn_d).mul (hVn_d.mono inter_subset_right)
    · exact hPn_d.mul hUn_d
    · exact hUni_d.mul hPin_d
    · exact hQn_d.mul hVn_d
    · exact hVni_d.mul hQin_d
    · intro z hz
      have hUlr := Matrix.mul_nonsing_inv (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz))
      have hUrl := Matrix.nonsing_inv_mul (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz))
      refine ⟨?_, ?_⟩
      · calc Pn z * Un z * ((Un z)⁻¹ * Pin z) = Pn z * (Un z * (Un z)⁻¹) * Pin z := by
              simp only [Matrix.mul_assoc]
          _ = Pn z * Pin z := by rw [hUlr, Matrix.mul_one]
          _ = 1 := (hPinv z hz).1
      · calc (Un z)⁻¹ * Pin z * (Pn z * Un z) = (Un z)⁻¹ * (Pin z * Pn z) * Un z := by
              simp only [Matrix.mul_assoc]
          _ = (Un z)⁻¹ * Un z := by rw [(hPinv z hz).2, Matrix.mul_one]
          _ = 1 := hUrl
    · intro z hz
      have hVlr := Matrix.mul_nonsing_inv (Vn z) ((Matrix.isUnit_iff_isUnit_det _).mp (hVn_u z hz))
      have hVrl := Matrix.nonsing_inv_mul (Vn z) ((Matrix.isUnit_iff_isUnit_det _).mp (hVn_u z hz))
      refine ⟨?_, ?_⟩
      · calc Qn z * Vn z * ((Vn z)⁻¹ * Qin z) = Qn z * (Vn z * (Vn z)⁻¹) * Qin z := by
              simp only [Matrix.mul_assoc]
          _ = Qn z * Qin z := by rw [hVlr, Matrix.mul_one]
          _ = 1 := (hQinv z hz).1
      · calc (Vn z)⁻¹ * Qin z * (Qn z * Vn z) = (Vn z)⁻¹ * (Qin z * Qn z) * Vn z := by
              simp only [Matrix.mul_assoc]
          _ = (Vn z)⁻¹ * Vn z := by rw [(hQinv z hz).2, Matrix.mul_one]
          _ = 1 := hVrl
    · intro z hz
      have hUlr :=
        Matrix.mul_nonsing_inv (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz.1))
      have hVlr :=
        Matrix.mul_nonsing_inv (Vn z) ((Matrix.isUnit_iff_isUnit_det _).mp (hVn_u z hz.2))
      calc F z = Pn z * Fn z * Qin z := hfac z hz
        _ = Pn z * (Un z * (Un z)⁻¹) * Fn z * (Vn z * (Vn z)⁻¹) * Qin z := by
            rw [hUlr, hVlr, Matrix.mul_one, Matrix.mul_one]
        _ = Pn' z * Fn' z * Qin' z := by dsimp only [Pn', Fn', Qin']; simp only [Matrix.mul_assoc]
    · intro z hz
      have hUrl :=
        Matrix.nonsing_inv_mul (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz.1))
      have hkey : Fn' z - 1 = (Un z)⁻¹ * ((Fn z - 1) * Bn z) := by
        have hmid : Fn z * Vn z - Un z = (Fn z - 1) * Bn z := by
          have hab : An z - Bn z = Fn z - 1 := hAB z hz
          dsimp only [Un, Vn]
          calc Fn z * (1 + Bn z) - (1 + An z)
              = (Fn z - 1 - (An z - Bn z)) + (Fn z - 1) * Bn z := by noncomm_ring
            _ = (Fn z - 1) * Bn z := by rw [hab, sub_self, zero_add]
        calc Fn' z - 1 = (Un z)⁻¹ * (Fn z * Vn z) - (Un z)⁻¹ * Un z := by
              dsimp only [Fn']; rw [hUrl, Matrix.mul_assoc]
          _ = (Un z)⁻¹ * (Fn z * Vn z - Un z) := (mul_sub _ _ _).symm
          _ = (Un z)⁻¹ * ((Fn z - 1) * Bn z) := by rw [hmid]
      rw [hkey]
      calc ‖(Un z)⁻¹ * ((Fn z - 1) * Bn z)‖
          ≤ ‖(Un z)⁻¹‖ * (‖Fn z - 1‖ * ‖Bn z‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 2 * ((ε / 2 ^ n) * ((1 / 8 : ℝ) / 2 ^ n)) := by
            refine mul_le_mul (hUn_inv_le z hz.1)
              (mul_le_mul (hFn_cl z hz) (hBn_le z hz.2) (norm_nonneg _) hB)
              (by positivity) (by norm_num)
        _ ≤ ε / 2 ^ (n + 1) := by
            have hlhs : 2 * ((ε / 2 ^ n) * ((1 / 8 : ℝ) / 2 ^ n)) = ε / (4 * (2 ^ n) ^ 2) := by
              field_simp [ne_of_gt h2p]; ring
            rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq : (2 : ℝ) ^ (n + 1) ≤ 4 * ((2 : ℝ) ^ n) ^ 2 := by
              rw [pow_succ, sq]; nlinarith [hpow_ge]
            exact mul_le_mul_of_nonneg_left hsq hεpos.le
    · intro z hz
      refine ⟨?_, ?_⟩
      · calc ‖Pn' z‖ = ‖Pn z + (Pn' z - Pn z)‖ := by abel_nf
          _ ≤ ‖Pn z‖ + ‖Pn' z - Pn z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hPn_bd z hz).1 (hPn_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
      · calc ‖Pin' z‖ = ‖Pin z + (Pin' z - Pin z)‖ := by abel_nf
          _ ≤ ‖Pin z‖ + ‖Pin' z - Pin z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hPn_bd z hz).2 (hPin_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
    · intro z hz
      refine ⟨?_, ?_⟩
      · calc ‖Qn' z‖ = ‖Qn z + (Qn' z - Qn z)‖ := by abel_nf
          _ ≤ ‖Qn z‖ + ‖Qn' z - Qn z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hQn_bd z hz).1 (hQn_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
      · calc ‖Qin' z‖ = ‖Qin z + (Qin' z - Qin z)‖ := by abel_nf
          _ ≤ ‖Qin z‖ + ‖Qin' z - Qin z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hQn_bd z hz).2 (hQin_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
    · intro hbdd hU₂_cob
      have hBn0 : Tendsto Bn (cobounded ℂ) (𝓝 0) := hBn_cob hbdd
      have hVn1 : Tendsto Vn (cobounded ℂ) (𝓝 1) := by
        simpa [Vn] using tendsto_const_nhds.add hBn0
      have hVni1 : Tendsto (fun w ↦ (Vn w)⁻¹) (cobounded ℂ) (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa using hBn0.norm.const_mul (2 : ℝ))
        filter_upwards [hU₂_cob] with w hw
        have h1 := (isUnit_one_add_of_norm_lt_one (hBn_lt w hw)).2.1
        have h2 : (1 / 2 : ℝ) ≤ 1 - ‖Bn w‖ := by
          have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
          linarith [hBn_le w hw]
        calc ‖(Vn w)⁻¹ - 1‖ ≤ ‖Bn w‖ / (1 - ‖Bn w‖) := h1
          _ ≤ ‖Bn w‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h2
          _ = 2 * ‖Bn w‖ := by ring
      exact ⟨by simpa using (hQ_cob hbdd hU₂_cob).1.mul hVn1,
        by simpa using hVni1.mul (hQ_cob hbdd hU₂_cob).2⟩
  let S0 : (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ) :=
    (F, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)
  have hS0 : InvPred 0 S0 := by
    refine ⟨hF_diff, differentiableOn_const 1, differentiableOn_const 1,
      differentiableOn_const 1, differentiableOn_const 1,
      fun _ _ ↦ ⟨Matrix.mul_one 1, Matrix.mul_one 1⟩,
      fun _ _ ↦ ⟨Matrix.mul_one 1, Matrix.mul_one 1⟩,
      fun z _ ↦ by simp,
      fun z hz ↦ by simpa [ε, C] using hF_close z hz,
      fun _ _ ↦ ⟨by linarith [norm_one_matrix_le m], by linarith [norm_one_matrix_le m]⟩,
      fun _ _ ↦ ⟨by linarith [norm_one_matrix_le m], by linarith [norm_one_matrix_le m]⟩,
      fun _ _ ↦ ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩
  let seq : ∀ n : ℕ, { S // InvPred n S } :=
    Nat.rec ⟨S0, hS0⟩ fun n prev ↦
      ⟨Classical.choose (hstep n prev.1 prev.2),
        (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩
  have hseq_diff : ∀ n,
      (∀ z ∈ U₁, ‖(seq (n + 1)).1.2.1 z - (seq n).1.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖(seq (n + 1)).1.2.2.1 z - (seq n).1.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ z ∈ U₂, ‖(seq (n + 1)).1.2.2.2.1 z - (seq n).1.2.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖(seq (n + 1)).1.2.2.2.2 z - (seq n).1.2.2.2.2 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) := fun n ↦
    ⟨(Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.1,
      (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2⟩
  obtain ⟨H₁, hH₁_d, _, hH₁_t⟩ := exists_differentiableOn_of_norm_step_le hU₁
    (fun n ↦ (seq n).2.2.1) (fun n z hz ↦ (hseq_diff n).1 z hz |>.1)
  obtain ⟨H₁i, _, _, hH₁i_t⟩ := exists_differentiableOn_of_norm_step_le hU₁
    (fun n ↦ (seq n).2.2.2.1) (fun n z hz ↦ (hseq_diff n).1 z hz |>.2)
  obtain ⟨H₂, hH₂_d, hH₂_bd, hH₂_t⟩ := exists_differentiableOn_of_norm_step_le hU₂
    (fun n ↦ (seq n).2.2.2.2.1) (fun n z hz ↦ (hseq_diff n).2 z hz |>.1)
  obtain ⟨H₂i, _, _, hH₂i_t⟩ := exists_differentiableOn_of_norm_step_le hU₂
    (fun n ↦ (seq n).2.2.2.2.2.1) (fun n z hz ↦ (hseq_diff n).2 z hz |>.2)
  have hH₁_inv : ∀ z ∈ U₁, H₁ z * H₁i z = 1 ∧ H₁i z * H₁ z = 1 := fun z hz ↦ by
    have hp1 := hH₁_t z hz
    have hp2 := hH₁i_t z hz
    have hmul1 : (fun n ↦ (seq n).1.2.1 z * (seq n).1.2.2.1 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.1 z hz).1
    have hmul2 : (fun n ↦ (seq n).1.2.2.1 z * (seq n).1.2.1 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.1 z hz).2
    exact ⟨tendsto_nhds_unique (hp1.mul hp2) (by rw [hmul1]; exact tendsto_const_nhds),
      tendsto_nhds_unique (hp2.mul hp1) (by rw [hmul2]; exact tendsto_const_nhds)⟩
  have hH₂_inv : ∀ z ∈ U₂, H₂ z * H₂i z = 1 ∧ H₂i z * H₂ z = 1 := fun z hz ↦ by
    have hp1 := hH₂_t z hz
    have hp2 := hH₂i_t z hz
    have hmul1 : (fun n ↦ (seq n).1.2.2.2.1 z * (seq n).1.2.2.2.2 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.2.1 z hz).1
    have hmul2 : (fun n ↦ (seq n).1.2.2.2.2 z * (seq n).1.2.2.2.1 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.2.1 z hz).2
    exact ⟨tendsto_nhds_unique (hp1.mul hp2) (by rw [hmul1]; exact tendsto_const_nhds),
      tendsto_nhds_unique (hp2.mul hp1) (by rw [hmul2]; exact tendsto_const_nhds)⟩
  refine ⟨H₁, H₂, hH₁_d, hH₂_d,
    fun z hz ↦ Units.isUnit ⟨H₁ z, H₁i z, (hH₁_inv z hz).1, (hH₁_inv z hz).2⟩,
    fun z hz ↦ Units.isUnit ⟨H₂ z, H₂i z, (hH₂_inv z hz).1, (hH₂_inv z hz).2⟩, ?_, ?_⟩
  · intro z hz
    have hFn1 : Tendsto (fun n ↦ (seq n).1.1 z) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hgeom : Tendsto (fun n : ℕ ↦ ε / 2 ^ n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, one_div] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ε
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (seq n).2.2.2.2.2.2.2.2.2.1 z hz) hgeom
    have hprod := ((hH₁_t z hz.1).mul hFn1).mul (hH₂i_t z hz.2)
    have hconst : (fun n ↦ (seq n).1.2.1 z * (seq n).1.1 z * (seq n).1.2.2.2.2 z) = fun _ ↦ F z :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.2.2.1 z hz).symm
    rw [hconst] at hprod
    have heq : F z = H₁ z * 1 * H₂i z := tendsto_nhds_unique tendsto_const_nhds hprod
    have hinv_eq : H₂i z = (H₂ z)⁻¹ := by
      have hdet := (Matrix.isUnit_iff_isUnit_det (H₂ z)).mp
        (Units.isUnit ⟨H₂ z, H₂i z, (hH₂_inv z hz.2).1, (hH₂_inv z hz.2).2⟩)
      calc H₂i z = H₂i z * (H₂ z * (H₂ z)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = (H₂i z * H₂ z) * (H₂ z)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (H₂ z)⁻¹ := by rw [(hH₂_inv z hz.2).2, Matrix.one_mul]
    rw [heq, Matrix.mul_one, hinv_eq]
  · intro hbdd hU₂_cob
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
    have hQN : Tendsto (fun w ↦ (seq N).1.2.2.2.1 w) (cobounded ℂ) (𝓝 1) :=
      ((seq N).2.2.2.2.2.2.2.2.2.2.2.2 hbdd hU₂_cob).1
    filter_upwards [hU₂_cob, Metric.tendsto_nhds.mp hQN (δ / 2) (half_pos hδ)] with w hw hQw
    calc dist (H₂ w) 1 ≤ dist (H₂ w) ((seq N).1.2.2.2.1 w) + dist ((seq N).1.2.2.2.1 w) 1 :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by
          rw [dist_eq_norm]
          exact (hH₂_bd N w hw).trans_lt hN) hQw
      _ = δ := add_halves δ

end CartanLemma

end TauCeti.RiemannSurface.MeromorphicFunction

end

end

section

set_option maxSynthPendingDepth 3

section

noncomputable section

open Filter Set

open scoped ContDiff NNReal Topology

namespace Real.smoothTransition

/-- The smooth transition function has derivative zero to the left of `0`, where it is
identically zero. -/
theorem deriv_of_neg {x : ℝ} (hx : x < 0) : deriv smoothTransition x = 0 := by
  have h : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (Iio_mem_nhds hx) fun _ ht => zero_of_nonpos (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

/-- The smooth transition function has derivative zero to the right of `1`, where it is
identically one. -/
theorem deriv_of_one_lt {x : ℝ} (hx : 1 < x) : deriv smoothTransition x = 0 := by
  have h : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
    eventually_of_mem (Ioi_mem_nhds hx) fun _ ht => one_of_one_le (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

/-- The derivative of the smooth transition function is supported in `[0, 1]`. -/
theorem hasCompactSupport_deriv : HasCompactSupport (deriv smoothTransition) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx => by
    rcases not_and_or.1 hx with h | h
    · exact deriv_of_neg (not_le.1 h)
    · exact deriv_of_one_lt (not_le.1 h)

end Real.smoothTransition

namespace TauCeti

/-- The function `t ↦ s((4t - m)/m) g(t)`, where `s` is `Real.smoothTransition`. For `m > 0` it
vanishes for `t ≤ m/4` and agrees with `g` for `t ≥ m/2`, so it is a globally defined replacement
for a function `g` that is only well behaved on `(0, ∞)`. -/
def positiveCutoff (m : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((4 * t - m) / m) * g t

/-- The cutoff vanishes on `(-∞, m/4]`. -/
@[simp]
theorem positiveCutoff_of_le {m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ m / 4) : positiveCutoff m g t = 0 := by
  rw [positiveCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le), zero_mul]

/-- The cutoff agrees with `g` on `[m/2, ∞)`. -/
@[simp]
theorem positiveCutoff_of_ge {m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) {t : ℝ}
    (ht : m / 2 ≤ t) : positiveCutoff m g t = g t := by
  rw [positiveCutoff, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ hm]; linarith), one_mul]

end TauCeti

end

end

end

section

set_option linter.unusedSectionVars false

open Metric Set Filter Topology Bornology MeasureTheory Function

open scoped ENNReal

noncomputable section

namespace NCL.Rg

/-- Taylor: polynomial approximation on a smaller disc -/
theorem polyDisc {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ z ∈ closedBall c r, ‖f z - P.eval z‖ < ε := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, fun z hz => by rw [closedBall_eq_empty.mpr hr] at hz; exact hz.elim⟩
  let r2 : NNReal := ⟨(r + R) / 2, by linarith⟩
  have h2 : (r2 : ℝ) = (r + R) / 2 := rfl
  have hfb : DifferentiableOn ℂ f (closedBall c r2) := hf.mono (closedBall_subset_ball (by rw [h2]; linarith))
  have hp := hfb.hasFPowerSeriesOnBall (show (0 : NNReal) < r2 by rw [← NNReal.coe_pos, h2]; linarith)
  let r1 : NNReal := ⟨(r + r2) / 2, by rw [h2]; linarith⟩
  have h1 : (r1 : ℝ) = (r + r2) / 2 := rfl
  have hlt : (r1 : ℝ≥0∞) < r2 := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, h1, h2]; linarith
  have hu := hp.tendstoUniformlyOn' hlt
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu ε hε)
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (cauchyPowerSeries f c r2 n fun _ => 1) * (Polynomial.X - Polynomial.C c) ^ n, fun z hz => ?_⟩
  have h3 := hN N le_rfl z (closedBall_subset_ball (by rw [h1, h2]; linarith) hz)
  rw [dist_eq_norm] at h3
  convert h3 using 3
  rw [Polynomial.eval_finsetSum, FormalMultilinearSeries.partialSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h4 : (fun _ : Fin n => z - c) = fun _ : Fin n => (z - c) • (1 : ℂ) := by simp
  rw [h4, ContinuousMultilinearMap.map_smul_univ]
  simp [mul_comm]

/-- cutoff in the direction of a real linear functional -/
theorem cut (l : ℂ →L[ℝ] ℝ) {a b : ℝ} (hab : a < b) : ∃ (χ : ℂ → ℝ) (Md : ℝ), ContDiff ℝ 2 χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ 0 ≤ Md ∧ (∀ z, ‖fderiv ℝ χ z‖ ≤ Md) ∧
    (∀ z, l z ≤ a → χ z = 1) ∧ (∀ z, b ≤ l z → χ z = 0) := by
  let φ : ℂ → ℝ := fun w => (b - a)⁻¹ * (b - l w)
  have hφ : ContDiff ℝ 2 φ := contDiff_const.mul (contDiff_const.sub l.contDiff)
  obtain ⟨L0, hL0⟩ : ∃ C, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C := by
    have h1 : Continuous (deriv Real.smoothTransition) := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    exact h1.bounded_above_of_compact_support Real.smoothTransition.hasCompactSupport_deriv
  have hφd : ∀ z, HasFDerivAt φ ((b - a)⁻¹ • (-l)) z := fun z => by
    have h1 : HasFDerivAt (fun w => b - l w) (-l) z := l.hasFDerivAt.const_sub b
    exact h1.const_mul _
  refine ⟨fun w => Real.smoothTransition (φ w), max L0 0 * ‖(b - a)⁻¹ • (-l)‖, Real.smoothTransition.contDiff.comp hφ,
    fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, by positivity, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : HasFDerivAt (fun w => Real.smoothTransition (φ w)) (deriv Real.smoothTransition (φ z) • ((b - a)⁻¹ • (-l))) z :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (φ z)).hasDerivAt).comp_hasFDerivAt z (hφd z)
    rw [h1.fderiv, norm_smul]
    exact mul_le_mul_of_nonneg_right ((hL0 _).trans (le_max_left _ _)) (norm_nonneg _)
  · refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 0 < b - a := by linarith
    change 1 ≤ (b - a)⁻¹ * (b - l z)
    rw [inv_mul_eq_div, one_le_div h1]; linarith
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : 0 < b - a := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1.le) (by linarith)

/-- closed and open rectangles -/
def cR (a b c d : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

def oR (a b c d : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}

theorem oR_open (a b c d : ℝ) : IsOpen (oR a b c d) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))

theorem cR_closed (a b c d : ℝ) : IsClosed (cR a b c d) :=
  (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))

theorem cR_bdd (a b c d : ℝ) : cR a b c d ⊆ closedBall 0 (|a| + |b| + |c| + |d|) := by
  rintro z ⟨h1, h2, h3, h4⟩
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have e1 : |z.re| ≤ |a| + |b| := abs_le.mpr ⟨by have := neg_abs_le a; have := abs_nonneg b; linarith, by have := le_abs_self b; have := abs_nonneg a; linarith⟩
  have e2 : |z.im| ≤ |c| + |d| := abs_le.mpr ⟨by have := neg_abs_le c; have := abs_nonneg d; linarith, by have := le_abs_self d; have := abs_nonneg c; linarith⟩
  linarith

theorem cR_compact (a b c d : ℝ) : IsCompact (cR a b c d) := (isCompact_closedBall 0 _).of_isClosed_subset (cR_closed a b c d) (cR_bdd a b c d)

/-- a compact set in an open half plane is in a disc of the half plane -/
theorem half {e : ℂ} (he : ‖e‖ = 1) {t s B : ℝ} (hts : t < s) : ∃ (c : ℂ) (r R : ℝ), r < R ∧ (∀ z, ‖z‖ ≤ B → s ≤ (z * e).re → z ∈ closedBall c r) ∧ ball c R ⊆ {z | t < (z * e).re} := by
  have hee : e * (starRingEnd ℂ) e = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  let B' := max B 0
  let R : ℝ := (B' + |t| + 1) ^ 2 / (s - t) + (s - t) + 1
  have hst : 0 < s - t := by linarith
  have hB' : 0 ≤ B' := le_max_right _ _
  have hR : 0 < R := by positivity
  let c : ℂ := ((t + R : ℝ) : ℂ) * (starRingEnd ℂ) e
  have hc : c * e = ((t + R : ℝ) : ℂ) := by change _ * _ * _ = _; rw [mul_assoc, mul_comm _ e, hee, mul_one]
  have hdist : ∀ z, ‖z - c‖ = ‖z * e - ((t + R : ℝ) : ℂ)‖ := fun z => by
    rw [← hc, ← sub_mul, norm_mul, he, mul_one]
  have key : ∀ z, ‖z‖ ≤ B → s ≤ (z * e).re → ‖z - c‖ ^ 2 ≤ R ^ 2 - R * (s - t) := by
    intro z hz hs
    have hn : ‖z * e‖ ≤ B' := by rw [norm_mul, he, mul_one]; exact hz.trans (le_max_left _ _)
    have h1 : ‖z * e‖ ^ 2 = (z * e).re ^ 2 + (z * e).im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖z * e - ((t + R : ℝ) : ℂ)‖ ^ 2 = ((z * e).re - (t + R)) ^ 2 + (z * e).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hdist, h2]
    set x := (z * e).re
    set y := (z * e).im
    have h3 : (x - t) ^ 2 + y ^ 2 ≤ (B' + |t| + 1) ^ 2 := by
      have a1 : |x| ≤ B' := (Complex.abs_re_le_norm _).trans hn
      have a2 : x ^ 2 + y ^ 2 ≤ B' ^ 2 := by rw [← h1]; exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      have a3 : -(2 * x * t) ≤ 2 * B' * |t| := by
        have := neg_abs_le (x * t); rw [abs_mul] at this
        nlinarith [mul_le_mul_of_nonneg_right a1 (abs_nonneg t)]
      have a4 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      nlinarith [abs_nonneg t]
    have h4 : (B' + |t| + 1) ^ 2 ≤ R * (s - t) := by
      have : (B' + |t| + 1) ^ 2 / (s - t) * (s - t) = (B' + |t| + 1) ^ 2 := by field_simp
      change _ ≤ (_ / (s - t) + (s - t) + 1) * (s - t)
      nlinarith
    nlinarith
  have hsub : R * (s - t) ≤ R ^ 2 := by
    have : s - t ≤ R := by change _ ≤ _ / _ + _ + 1; have : 0 ≤ (B' + |t| + 1) ^ 2 / (s - t) := by positivity
                           linarith
    nlinarith
  refine ⟨c, Real.sqrt (R ^ 2 - R * (s - t)), R, ?_, fun z hz hs => ?_, fun z hz => ?_⟩
  · rw [Real.sqrt_lt' hR]; nlinarith [mul_pos hR hst]
  · rw [mem_closedBall, dist_eq_norm]; exact Real.le_sqrt_of_sq_le (key z hz hs)
  · rw [mem_ball, dist_eq_norm, hdist] at hz
    have h1 := (Complex.abs_re_le_norm _).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have := (abs_lt.mp h1).1
    change t < _; linarith

open TauCeti in
/-- Runge on a rectangle -/
theorem polyRect {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) {a b c d η : ℝ} (hη : 0 < η)
    (hKV : cR (a - 3 * η) (b + 3 * η) (c - 3 * η) (d + 3 * η) ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ z ∈ cR a b c d, ‖f z - P.eval z‖ < ε := by
  classical
  obtain ⟨χ1, -, x1, x2, -, -, x3, x4⟩ := cut Complex.reCLM (show b + η < b + 2 * η by linarith)
  obtain ⟨χ2, -, y1, y2, -, -, y3, y4⟩ := cut (-Complex.reCLM) (show -(a - η) < -(a - 2 * η) by linarith)
  obtain ⟨χ3, -, z1, z2, -, -, z3, z4⟩ := cut Complex.imCLM (show d + η < d + 2 * η by linarith)
  obtain ⟨χ4, -, w1, w2, -, -, w3, w4⟩ := cut (-Complex.imCLM) (show -(c - η) < -(c - 2 * η) by linarith)
  let χ : ℂ → ℂ := fun z => ((χ1 z * χ2 z * χ3 z * χ4 z : ℝ) : ℂ)
  have hχ : ContDiff ℝ 2 χ := Complex.ofRealCLM.contDiff.comp (((x1.mul y1).mul z1).mul w1)
  have hχ1 : ∀ z ∈ cR (a - η) (b + η) (c - η) (d + η), χ z = 1 := by
    rintro z ⟨h1, h2, h3, h4⟩
    simp only [χ, x3 z h2, y3 z (show -z.re ≤ _ by linarith), z3 z h4, w3 z (show -z.im ≤ _ by linarith)]; norm_num
  have hχ0 : ∀ z, z ∉ cR (a - 2 * η) (b + 2 * η) (c - 2 * η) (d + 2 * η) → χ z = 0 := by
    intro z hz
    simp only [χ]
    by_cases h1 : b + 2 * η ≤ z.re
    · rw [x4 z h1]; simp
    by_cases h2 : z.re ≤ a - 2 * η
    · rw [y4 z (show _ ≤ -z.re by linarith)]; simp
    by_cases h3 : d + 2 * η ≤ z.im
    · rw [z4 z h3]; simp
    by_cases h4 : z.im ≤ c - 2 * η
    · rw [w4 z (show _ ≤ -z.im by linarith)]; simp
    push Not at h1 h2 h3 h4
    exact absurd ⟨h2.le, h1.le, h4.le, h3.le⟩ hz
  let g : ℂ → ℂ := fun z => χ z * f z
  have hgs : HasCompactSupport g := HasCompactSupport.intro (cR_compact (a - 2 * η) (b + 2 * η) (c - 2 * η) (d + 2 * η)) fun z hz => by simp only [g, hχ0 z hz, zero_mul]
  have hgc : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ V
    · exact hχ.contDiffAt.mul (((hf.analyticAt (hV.mem_nhds hz)).contDiffAt (n := 2)).restrict_scalars ℝ)
    · have h1 : z ∉ cR (a - 2 * η) (b + 2 * η) (c - 2 * η) (d + 2 * η) := fun h => hz (hKV ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩)
      refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(cR_closed _ _ _ _).isOpen_compl.mem_nhds h1] with w hw
      simp only [g, hχ0 w hw, zero_mul]
  let h : ℂ → ℂ := fun z => conjWirtingerDeriv g z 1
  have hrep : ∀ w, cauchyTransform h w = g w := fun w => hgs.cauchyTransform_conjWirtingerDeriv (hgc.of_le (by norm_num)) w
  have hhc : Continuous h := by
    have h1 : Continuous (fderiv ℝ g) := hgc.continuous_fderiv (by norm_num)
    have : h = fun z => (2 : ℂ)⁻¹ • (fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z (Complex.I * 1)) := funext fun z => conjWirtingerDeriv_apply _ _ _
    rw [this]; fun_prop
  have hhs : HasCompactSupport h := by
    refine (hgs.fderiv ℝ).mono' ?_
    intro z hz
    refine subset_tsupport _ ?_
    intro h0
    exact hz (by simp only [h, conjWirtingerDeriv_apply]; rw [h0]; simp)
  have hhi : Integrable h volume := hhc.integrable_of_hasCompactSupport hhs
  have hh0 : ∀ z ∈ oR (a - η) (b + η) (c - η) (d + η), h z = 0 := by
    intro z hz
    have h1 : DifferentiableAt ℂ g z := by
      have hzV : z ∈ V := hKV ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
      refine (hf.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq ?_
      filter_upwards [(oR_open _ _ _ _).mem_nhds hz] with w hw
      simp only [g, hχ1 w ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩, one_mul]
    simp only [h, h1.conjWirtingerDeriv_eq_zero]; rfl
  let e : Fin 4 → ℂ := ![1, -1, -Complex.I, Complex.I]
  let t : Fin 4 → ℝ := ![a - η, -(b + η), c - η, -(d + η)]
  let s : Fin 4 → ℝ := ![a, -b, c, -d]
  have he : ∀ i, ‖e i‖ = 1 := fun i => by fin_cases i <;> simp [e]
  have hts : ∀ i, t i < s i := fun i => by fin_cases i <;> simp [t, s] <;> linarith
  let A : Fin 4 → Set ℂ := fun i => {z | (z * e i).re ≤ t i} \ ⋃ j, ⋃ (_ : j < i), {z | (z * e j).re ≤ t j}
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i
    have h1 : ∀ i, MeasurableSet {z : ℂ | (z * e i).re ≤ t i} := fun i => (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact (h1 i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => h1 j)
  let hi : Fin 4 → ℂ → ℂ := fun i => (A i).indicator h
  have hii : ∀ i, Integrable (hi i) volume := fun i => hhi.indicator (hAm i)
  have hsum : ∀ z, h z = ∑ i, hi i z := by
    intro z
    by_cases hz : ∃ i, (z * e i).re ≤ t i
    · obtain ⟨i, h1, h2⟩ := WellFounded.has_min (wellFounded_lt (α := Fin 4)) {i | (z * e i).re ≤ t i} hz
      have h3 : z ∈ A i := ⟨h1, by simp only [mem_iUnion, not_exists]; exact fun j hj h' => h2 j h' hj⟩
      rw [Finset.sum_eq_single i]
      · simp only [hi]; rw [indicator_of_mem h3]
      · intro j _ hj
        refine indicator_of_notMem (fun h4 => ?_) _
        rcases lt_or_gt_of_ne hj with h5 | h5
        · exact h2 j h4.1 h5
        · exact h4.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨h5, h1⟩⟩)
      · simp
    · push Not at hz
      have h1 := hz 0; have h2 := hz 1; have h3 := hz 2; have h4 := hz 3
      simp [e, t] at h1 h2 h3 h4
      rw [hh0 z ⟨by linarith, by linarith, by linarith, by linarith⟩]
      refine (Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h' => ?_) _).symm
      exact absurd h'.1 (not_le.mpr (hz i))
  have hker : ∀ i w, Integrable (fun z => (w - z)⁻¹ • hi i z) volume := by
    intro i w
    have h1 : Integrable (fun z => (w - z)⁻¹ • h z) volume := by
      obtain ⟨R, hR⟩ := hhs.isCompact.isBounded.subset_closedBall (0 : ℂ)
      exact integrable_sub_inv_smul_of_memLp (hhc.memLp_of_hasCompactSupport hhs) ((subset_tsupport h).trans hR) w
    have h2 : (fun z => (w - z)⁻¹ • hi i z) = (A i).indicator fun z => (w - z)⁻¹ • h z := by
      funext z; by_cases hz : z ∈ A i
      · simp only [hi]; rw [indicator_of_mem hz, indicator_of_mem hz]
      · simp only [hi]; rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
    rw [h2]; exact h1.indicator (hAm i)
  have hTsum : ∀ w, cauchyTransform h w = ∑ i, cauchyTransform (hi i) w := by
    intro w
    simp only [cauchyTransform_apply]
    rw [← Finset.smul_sum, ← integral_finsetSum _ fun i _ => hker i w]
    congr 2; funext z; rw [hsum z, Finset.smul_sum]
  have hTd : ∀ i, DifferentiableOn ℂ (cauchyTransform (hi i)) {z | t i < (z * e i).re} := by
    intro i w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    have ho : IsOpen {z : ℂ | t i < (z * e i).re} := isOpen_lt continuous_const (by fun_prop)
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp ho w hw
    refine TauCeti.RiemannSurface.MeromorphicFunction.differentiableAt_cauchyTransform_of_eq_zero_on_ball (hii i) (half_pos hρ) fun z hz => ?_
    have h1 : t i < (z * e i).re := hb (closedBall_subset_ball (by linarith) hz)
    exact indicator_of_notMem (fun h' : z ∈ A i => absurd h'.1 (not_le.mpr h1)) _
  have hP : ∀ i, ∃ P : Polynomial ℂ, ∀ z ∈ cR a b c d, ‖cauchyTransform (hi i) z - P.eval z‖ < ε / 4 := by
    intro i
    obtain ⟨c0, r, R, h1, h2, h3⟩ := half (he i) (B := |a| + |b| + |c| + |d|) (hts i)
    obtain ⟨P, hP⟩ := polyDisc h1 ((hTd i).mono h3) (show 0 < ε / 4 by linarith)
    refine ⟨P, fun z hz => hP z (h2 z (mem_closedBall_zero_iff.mp (cR_bdd a b c d hz)) ?_)⟩
    obtain ⟨k1, k2, k3, k4⟩ := hz
    fin_cases i <;> simp [e, s] <;> assumption
  choose P hP using hP
  refine ⟨∑ i, P i, fun z hz => ?_⟩
  have h1 : f z = ∑ i, cauchyTransform (hi i) z := by
    rw [← hTsum, hrep]; simp only [g]
    rw [hχ1 z ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩, one_mul]
  rw [h1, Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc _ < ∑ _i : Fin 4, ε / 4 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hP i z hz
    _ = ε := by simp; ring

/-- Laurent approximation on an annulus -/
theorem polyAnn {f : ℂ → ℂ} {r₁ t₁ t₂ r₂ : ℝ} (h0 : 0 < r₁) (h1 : r₁ < t₁) (h12 : t₁ < t₂) (h2 : t₂ < r₂) (hf : DifferentiableOn ℂ f {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    {χ : ℂ → ℝ} {Md s₁ s₂ : ℝ} (hs1 : r₁ < s₁) (hs1' : s₁ < t₁) (hs2 : t₂ < s₂) (hs2' : s₂ < r₂)
    (hχ_cd : ContDiff ℝ 2 χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hχ_one : ∀ z ∈ ball (0 : ℂ) s₂ \ {w : ℂ | s₁ < ‖w‖}, χ =ᶠ[𝓝 z] 1)
    (hχ_zero : ∀ z ∈ {w : ℂ | s₁ < ‖w‖} \ ball (0 : ℂ) s₂, χ =ᶠ[𝓝 z] 0) (hMd : 0 ≤ Md) (hχ_deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ Md)
    (hχ_supp : ∀ z ∈ ball (0 : ℂ) s₂ ∩ {w : ℂ | s₁ < ‖w‖}, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) s₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Polynomial ℂ, ∀ w, t₁ ≤ ‖w‖ → ‖w‖ ≤ t₂ → ‖f w - (P.eval w + Q.eval w⁻¹)‖ < ε := by
  have hK : IsCompact {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} := by
    have : {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂} = closedBall 0 s₂ ∩ {w | s₁ ≤ ‖w‖} := by ext w; simp [and_comm]
    rw [this]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono fun w hw => ⟨hs1.trans_le hw.1, hw.2.trans_lt hs2'⟩)
  obtain ⟨T1, T2, a1, a2, a3, a4, a5, a6⟩ := TauCeti.RiemannSurface.MeromorphicFunction.exists_additive_splitting_of_cutoff isOpen_ball (isOpen_lt continuous_const continuous_norm)
    hχ_cd hχ_bd hχ_one hχ_zero hMd (show 0 < s₂ by linarith) hχ_deriv hχ_supp (G := f) (hf.mono fun w hw => ⟨hs1.trans hw.2, (mem_ball_zero_iff.mp hw.1).trans hs2'⟩) (le_max_right B 0)
    (fun z hz => (hB z ⟨hz.2.le, (mem_ball_zero_iff.mp hz.1).le⟩).trans (le_max_left _ _))
  have a7 : Tendsto T2 (cobounded ℂ) (𝓝 0) := a6 (by
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop s₂] with w hw h'
    exact absurd (mem_ball_zero_iff.mp h'.1) (not_lt.mpr hw))
  obtain ⟨P, hP⟩ := polyDisc hs2 a1 (half_pos hε)
  let u : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else T2 ζ⁻¹
  have hs1p : 0 < s₁ := h0.trans hs1
  have hu1 : DifferentiableOn ℂ u (ball 0 s₁⁻¹ \ {0}) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := hζ.2
    have h3 : s₁ < ‖ζ⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ hs1p (norm_pos_iff.mpr hζ0)]; exact mem_ball_zero_iff.mp hζ.1
    have h4 : DifferentiableAt ℂ (fun ζ => T2 ζ⁻¹) ζ :=
      (a2.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds h3)).comp ζ (differentiableAt_inv hζ0)
    refine (h4.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hζ0] with x hx
    exact if_neg hx
  have hu2 : ContinuousAt u 0 := by
    have h3 : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
      refine (a7.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (if_neg hx).symm
    rw [continuousAt_iff_punctured_nhds]
    simpa [u] using h3
  have hu : DifferentiableOn ℂ u (ball 0 s₁⁻¹) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 (inv_pos.mpr hs1p))).mp ⟨hu1, hu2⟩
  obtain ⟨Q, hQ⟩ := polyDisc (show t₁⁻¹ < s₁⁻¹ from inv_strictAnti₀ hs1p hs1') hu (half_pos hε)
  refine ⟨P, -Q, fun w hw1 hw2 => ?_⟩
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (hs1p.trans hs1') hw1
  have hwn : w⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.mp hw0)
  have b1 := hP w (mem_closedBall_zero_iff.mpr hw2)
  have b2 := hQ w⁻¹ (mem_closedBall_zero_iff.mpr (by rw [norm_inv]; exact inv_anti₀ (hs1p.trans hs1') hw1))
  have b3 : u w⁻¹ = T2 w := by simp only [u]; rw [if_neg hwn, inv_inv]
  rw [b3] at b2
  rw [← a3 w ⟨mem_ball_zero_iff.mpr (hw2.trans_lt hs2), lt_of_lt_of_le hs1' hw1⟩, Polynomial.eval_neg]
  calc _ = ‖(T1 w - P.eval w) - (T2 w - Q.eval w⁻¹)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ < ε := by linarith

end NCL.Rg

end

end

section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology

open scoped ENNReal Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.RiemannSurface.MeromorphicFunction

section DiskApproximation

/-- Matrix Mercator logarithm `log (1 + X) = ∑' n, ((-1)^n / (n + 1)) • X^(n + 1)`,
convergent for `‖X‖ < 1`. -/
def matrixLog {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑' n : ℕ, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • X ^ (n + 1))

theorem summable_matrixLog {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ‖X‖ < 1) :
    Summable fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • X ^ (n + 1) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖X‖ ^ (n + 1))
    ((summable_geometric_of_lt_one (norm_nonneg X) hX).comp_injective Nat.succ_injective)
    fun n ↦ ?_
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos n
  calc 1 / ((n + 1 : ℕ) : ℝ) * ‖X ^ (n + 1)‖
      ≤ 1 * ‖X‖ ^ (n + 1) :=
        mul_le_mul h1 (norm_pow_le' X (Nat.succ_pos n)) (norm_nonneg _) zero_le_one
    _ = ‖X‖ ^ (n + 1) := one_mul _

/-- Composition of `matrixLog` with a holomorphic matrix function of norm `< 1` is holomorphic. -/
theorem differentiableOn_matrixLog_comp {m : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → Matrix (Fin m) (Fin m) ℂ} (hA : DifferentiableOn ℂ A U)
    (hA_lt : ∀ z ∈ U, ‖A z‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ matrixLog (A z)) U := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  let r : ℝ := (‖A z₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg (A z₀)]
  have hr1 : r < 1 := by dsimp only [r]; linarith [hA_lt z₀ hz₀]
  have hcont : ContinuousAt A z₀ := hA.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hlt : ‖A z₀‖ < r := by dsimp only [r]; linarith [hA_lt z₀ hz₀]
  have hnhds : {z | z ∈ U ∧ ‖A z‖ < r} ∈ 𝓝 z₀ :=
    Filter.inter_mem (hU.mem_nhds hz₀) (hcont.norm.eventually (Iio_mem_nhds hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let S : ℕ → ℂ → Matrix (Fin m) (Fin m) ℂ := fun N z ↦
    ∑ n ∈ Finset.range N, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (A z) ^ (n + 1))
  have hS_diff : ∀ N, DifferentiableOn ℂ (S N) (ball z₀ δ) := fun N ↦ by
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    intro z hz
    have hpow := ((hA z (hball hz).1).mono (fun w hw ↦ (hball hw).1)).pow (n + 1)
    exact hpow.const_smul (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)))
  have hS_tail : ∀ N, ∀ z ∈ ball z₀ δ,
      ‖matrixLog (A z) - S N z‖ ≤ r ^ (N + 1) / (1 - r) := by
    intro N z hz
    have hAz_le : ‖A z‖ ≤ r := le_of_lt (hball hz).2
    have hAz_lt : ‖A z‖ < 1 := lt_of_le_of_lt hAz_le hr1
    have hsum := summable_matrixLog hAz_lt
    rw [matrixLog, ← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hdom : ∀ k : ℕ,
        ‖((-1 : ℂ) ^ (k + N) / ((k + N + 1 : ℕ) : ℂ)) • (A z) ^ (k + N + 1)‖ ≤
          r ^ (N + 1) * r ^ k := fun k ↦ by
      rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      have h1 : (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos (k + N)
      calc 1 / ((k + N + 1 : ℕ) : ℝ) * ‖(A z) ^ (k + N + 1)‖
          ≤ 1 * ‖A z‖ ^ (k + N + 1) :=
            mul_le_mul h1 (norm_pow_le' (A z) (Nat.succ_pos _)) (norm_nonneg _) zero_le_one
        _ = ‖A z‖ ^ (N + 1) * ‖A z‖ ^ k := by rw [one_mul, ← pow_add]; congr 1; omega
        _ ≤ r ^ (N + 1) * r ^ k :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hAz_le _)
              (pow_le_pow_left₀ (norm_nonneg _) hAz_le _) (by positivity) (by positivity)
    have hgeom : Summable fun k : ℕ ↦ r ^ (N + 1) * r ^ k :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle :
        ‖∑' k : ℕ,
          ((-1 : ℂ) ^ (k + N) / ((k + N + 1 : ℕ) : ℂ)) • (A z) ^ (k + N + 1)‖ ≤
          ∑' k : ℕ, r ^ (N + 1) * r ^ k :=
      (norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective N)).norm).trans
        (Summable.tsum_le_tsum hdom (hsum.comp_injective (add_left_injective N)).norm hgeom)
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at hle
  have hlog_diff : DifferentiableOn ℂ (fun z ↦ matrixLog (A z)) (ball z₀ δ) := by
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    have hunif : TendstoUniformlyOn (fun N z ↦ S N z i j) (fun z ↦ matrixLog (A z) i j) atTop
        (ball z₀ δ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htail_lim : Tendsto (fun N : ℕ ↦ r ^ (N + 1) / (1 - r)) atTop (𝓝 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
        simpa using h1.div_const (1 - r)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htail_lim).2 ε hε)
      refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN z hz ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖matrixLog (A z) i j - S N z i j‖ = ‖(matrixLog (A z) - S N z) i j‖ := rfl
        _ ≤ ‖matrixLog (A z) - S N z‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
        _ ≤ r ^ (N + 1) / (1 - r) := hS_tail N z hz
        _ < ε := hN₀ N hN
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun N ↦ (differentiableOn_matrix_iff.mp (hS_diff N)) i j)
      isOpen_ball
  exact hlog_diff.differentiableAt (ball_mem_nhds z₀ hδ)

lemma norm_exp_sub_one_sub_le {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    ‖NormedSpace.exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  have hsum : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • Z ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Z).of_norm
  have hexp : NormedSpace.exp Z = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • Z ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [hexp, ← hsum.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹ • Z ^ i) = 1 + Z := by
    simp [Finset.sum_range_succ]
  rw [h01, show (1 + Z + ∑' i, (((i + 2).factorial : ℂ)⁻¹ • Z ^ (i + 2))) - 1 - Z =
    ∑' i, (((i + 2).factorial : ℂ)⁻¹ • Z ^ (i + 2)) by abel]
  have hdom : ∀ i : ℕ, ‖(((i + 2).factorial : ℂ)⁻¹ • Z ^ (i + 2))‖ ≤
      ‖Z‖ ^ 2 * (‖Z‖ ^ i / (i.factorial : ℝ)) := fun i ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (i.factorial : ℝ) ≤ ((i + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right i 2)
    have hinv : (((i + 2).factorial : ℝ))⁻¹ ≤ (i.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    calc (((i + 2).factorial : ℝ))⁻¹ * ‖Z ^ (i + 2)‖
        ≤ (i.factorial : ℝ)⁻¹ * ‖Z‖ ^ (i + 2) :=
          mul_le_mul hinv (norm_pow_le' Z (by omega)) (norm_nonneg _) (by positivity)
      _ = ‖Z‖ ^ 2 * (‖Z‖ ^ i / (i.factorial : ℝ)) := by rw [pow_add]; ring
  have hgs : Summable fun i : ℕ ↦ ‖Z‖ ^ 2 * (‖Z‖ ^ i / (i.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖Z‖).mul_left _
  have hle := (norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective 2)).norm).trans
    (Summable.tsum_le_tsum hdom (hsum.comp_injective (add_left_injective 2)).norm hgs)
  rw [tsum_mul_left] at hle
  have hexpR : Real.exp ‖Z‖ = ∑' i : ℕ, ‖Z‖ ^ i / (i.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [hexpR]

theorem exp_matrixLog {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ‖X‖ < 1) :
    NormedSpace.exp (matrixLog X) = 1 + X := by
  by_cases hX0 : X = 0
  · subst hX0
    simp [matrixLog, NormedSpace.exp_zero]
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  let r₀ : ℝ := (1 + ‖X‖⁻¹) / 2
  have hr₀_gt1 : 1 < r₀ := by
    have : 1 < ‖X‖⁻¹ := (one_lt_inv₀ hXpos).mpr hX
    dsimp only [r₀]; linarith
  have hr₀_mul : r₀ * ‖X‖ < 1 := by
    have : r₀ * ‖X‖ = (‖X‖ + 1) / 2 := by dsimp only [r₀]; field_simp [ne_of_gt hXpos]
    linarith
  have ht_lt : ∀ t ∈ Ioo (-r₀) r₀, ‖(t : ℂ) • X‖ < 1 := fun t ht ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |t| < r₀ := abs_lt.mpr ht
    calc |t| * ‖X‖ < r₀ * ‖X‖ := mul_lt_mul_of_pos_right habs hXpos
      _ < 1 := hr₀_mul
  let g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ matrixLog ((t : ℂ) • X)
  let k : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ (1 + (t : ℂ) • X)⁻¹
  have hk_tsum : ∀ t ∈ Ioo (-r₀) r₀,
      k t = ∑' n : ℕ, ((-(t : ℂ)) ^ n • X ^ n) := fun t ht ↦ by
    let Y : Matrix (Fin m) (Fin m) ℂ := -((t : ℂ) • X)
    have hYlt : ‖Y‖ < 1 := by simpa [Y] using ht_lt t ht
    have hYsum : Summable fun n : ℕ ↦ Y ^ n :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg Y) hYlt)
        fun n ↦ by
          rcases n with _ | n
          · simp [norm_one_matrix_le m]
          · exact norm_pow_le' Y (Nat.succ_pos n)
    have hprod : (1 - Y) * (∑' n : ℕ, Y ^ n) = 1 := by
      have h1 : (1 - Y) * (∑' n : ℕ, Y ^ n) =
          (∑' n : ℕ, Y ^ n) - ∑' n : ℕ, Y ^ (n + 1) := by
        rw [sub_mul, one_mul, ← (hYsum.hasSum.mul_left Y).tsum_eq]
        congr 1; refine tsum_congr fun n ↦ by rw [pow_succ']
      rw [h1, hYsum.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
    have h1Y : 1 - Y = 1 + (t : ℂ) • X := by simp [Y]
    have hunit := (isUnit_one_add_of_norm_lt_one (ht_lt t ht)).1
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hS : k t = ∑' n : ℕ, Y ^ n := by
      calc k t = k t * ((1 + (t : ℂ) • X) * ∑' n : ℕ, Y ^ n) := by
            rw [← h1Y, hprod, Matrix.mul_one]
        _ = (k t * (1 + (t : ℂ) • X)) * ∑' n : ℕ, Y ^ n := (Matrix.mul_assoc _ _ _).symm
        _ = ∑' n : ℕ, Y ^ n := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [hS]
    refine tsum_congr fun n ↦ ?_
    rw [show Y = (-(t : ℂ)) • X by simp [Y, neg_smul], smul_pow]
  have hg_deriv : ∀ t ∈ Ioo (-r₀) r₀, HasDerivAt g (k t * X) t := fun t ht ↦ by
    let term : ℕ → ℝ → Matrix (Fin m) (Fin m) ℂ := fun n s ↦
      (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * (s : ℂ) ^ (n + 1)) • X ^ (n + 1)
    let term' : ℕ → ℝ → Matrix (Fin m) (Fin m) ℂ := fun n s ↦
      (((-1 : ℂ) ^ n * (s : ℂ) ^ n)) • X ^ (n + 1)
    have hg_eq : g = fun s ↦ ∑' n : ℕ, term n s := by
      funext s
      dsimp only [g, matrixLog, term]
      refine tsum_congr fun n ↦ ?_
      rw [smul_pow, smul_smul]
    have hdom : Summable fun n : ℕ ↦ (r₀ * ‖X‖) ^ n * ‖X‖ :=
      (summable_geometric_of_lt_one (by positivity) hr₀_mul).mul_right ‖X‖
    have hd_term : ∀ n, ∀ s ∈ Ioo (-r₀) r₀, HasDerivAt (term n) (term' n s) s :=
      fun n s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n) s := by
        have hR : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * s ^ n) s := by
          simpa using hasDerivAt_pow (n + 1) s
        have hC := hR.ofReal_comp
        simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using hC
      have h2 := h1.const_mul ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ))
      have hcoeff :
          (-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n) =
            (-1 : ℂ) ^ n * (s : ℂ) ^ n := by
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hne]
      rw [hcoeff] at h2
      simpa [term, term'] using h2.smul_const (X ^ (n + 1))
    have hbd_term : ∀ n, ∀ s ∈ Ioo (-r₀) r₀,
        ‖term' n s‖ ≤ (r₀ * ‖X‖) ^ n * ‖X‖ := fun n s hs ↦ by
      rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      have habs : |s| ≤ r₀ := le_of_lt (abs_lt.mpr hs)
      calc |s| ^ n * ‖X ^ (n + 1)‖
          ≤ r₀ ^ n * ‖X‖ ^ (n + 1) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) habs n)
              (norm_pow_le' X (Nat.succ_pos n)) (norm_nonneg _) (by positivity)
        _ = (r₀ * ‖X‖) ^ n * ‖X‖ := by rw [mul_pow, pow_succ]; ring
    have hsum0 : Summable fun n : ℕ ↦ term n 0 := by
      simp [term]
    have hres := hasDerivAt_tsum_of_isPreconnected hdom isOpen_Ioo isPreconnected_Ioo
      hd_term hbd_term ⟨by linarith, by linarith⟩ hsum0 ht
    rw [hg_eq]
    convert hres using 1
    rw [hk_tsum t ht]
    have hsum_k : Summable fun n : ℕ ↦ ((-(t : ℂ)) ^ n • X ^ n) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr₀_mul)
        fun n ↦ ?_
      rw [norm_smul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have habs : |t| ≤ r₀ := le_of_lt (abs_lt.mpr ht)
      rcases n with _ | n
      · simpa using norm_one_matrix_le m
      · calc |t| ^ (n + 1) * ‖X ^ (n + 1)‖
            ≤ r₀ ^ (n + 1) * ‖X‖ ^ (n + 1) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) habs _)
                (norm_pow_le' X (Nat.succ_pos n)) (norm_nonneg _) (by positivity)
          _ = (r₀ * ‖X‖) ^ (n + 1) := (mul_pow _ _ _).symm
    rw [← (hsum_k.hasSum.mul_right X).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [term']
    rw [smul_mul_assoc, ← pow_succ,
      show (-(t : ℂ)) ^ n = (-1 : ℂ) ^ n * (t : ℂ) ^ n by rw [← mul_pow, neg_one_mul]]
  have hcomm_X_g : ∀ s, Commute X (g s) := fun s ↦ by
    by_cases hs : Summable fun n : ℕ ↦
        ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • ((s : ℂ) • X) ^ (n + 1)
    · dsimp only [g, matrixLog]
      rw [Commute, SemiconjBy, ← (hs.hasSum.mul_left X).tsum_eq,
        ← (hs.hasSum.mul_right X).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp only [smul_pow, mul_smul_comm, smul_mul_assoc]
      congr 2; exact (Commute.refl X).pow_right (n + 1)
    · dsimp only [g]
      rw [Commute, SemiconjBy, matrixLog, tsum_eq_zero_of_not_summable hs, mul_zero, zero_mul]
  have hcomm_g_g : ∀ s t, Commute (g s) (g t) := fun s t ↦ by
    by_cases ht' : Summable fun n : ℕ ↦
        ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • ((t : ℂ) • X) ^ (n + 1)
    · change g s * matrixLog ((t : ℂ) • X) = matrixLog ((t : ℂ) • X) * g s
      rw [matrixLog, ← (ht'.hasSum.mul_left (g s)).tsum_eq,
        ← (ht'.hasSum.mul_right (g s)).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp only [smul_pow, mul_smul_comm, smul_mul_assoc]
      congr 2; exact (hcomm_X_g s).symm.pow_right (n + 1)
    · change g s * matrixLog ((t : ℂ) • X) = matrixLog ((t : ℂ) • X) * g s
      rw [matrixLog, tsum_eq_zero_of_not_summable ht', mul_zero, zero_mul]
  have hexp_deriv : ∀ t ∈ Ioo (-r₀) r₀,
      HasDerivAt (fun s ↦ NormedSpace.exp (g s)) (NormedSpace.exp (g t) * (k t * X)) t :=
    fun t ht ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hgd := hasDerivAt_iff_tendsto_slope.mp (hg_deriv t ht)
    have hg_cont : ContinuousAt g t := (hg_deriv t ht).continuousAt
    have hfactor : slope (fun x ↦ NormedSpace.exp (g x)) t =
        fun s ↦ NormedSpace.exp (g t) *
          ((s - t)⁻¹ • (NormedSpace.exp (g s - g t) - 1)) := by
      funext s
      rw [slope_def_module, mul_smul_comm]
      congr 1
      have hadd : g s = g t + (g s - g t) := (add_sub_cancel _ _).symm
      have hcm : Commute (g t) (g s - g t) := (hcomm_g_g t s).sub_right (Commute.refl _)
      rw [hadd, NormedSpace.exp_add_of_commute hcm, mul_sub, mul_one, add_sub_cancel_left]
    rw [hfactor]
    refine tendsto_const_nhds.mul ?_
    have hsplit : (fun s : ℝ ↦ (s - t)⁻¹ • (NormedSpace.exp (g s - g t) - 1)) =
        fun s : ℝ ↦ slope g t s +
          (s - t)⁻¹ • (NormedSpace.exp (g s - g t) - 1 - (g s - g t)) := by
      funext s; rw [slope_def_module, ← smul_add]; congr 1; abel
    rw [hsplit, ← add_zero (k t * X)]
    refine hgd.add ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrem_lim :
        Tendsto (fun s : ℝ ↦ ‖slope g t s‖ * ‖g s - g t‖ * Real.exp ‖g s - g t‖)
          (𝓝[≠] t) (𝓝 (‖k t * X‖ * 0 * Real.exp 0)) := by
      have h1 : Tendsto (fun s ↦ ‖slope g t s‖) (𝓝[≠] t) (𝓝 ‖k t * X‖) := hgd.norm
      have h2 : Tendsto (fun s ↦ ‖g s - g t‖) (𝓝[≠] t) (𝓝 0) := by
        simpa using ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).sub_const (g t)).norm
      exact (h1.mul h2).mul (Real.continuous_exp.continuousAt.tendsto.comp h2)
    simp only [mul_zero, zero_mul] at hrem_lim
    refine squeeze_zero_norm' ?_ hrem_lim
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |s - t|⁻¹ * ‖NormedSpace.exp (g s - g t) - 1 - (g s - g t)‖
        ≤ |s - t|⁻¹ * (‖g s - g t‖ ^ 2 * Real.exp ‖g s - g t‖) :=
          mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_le _) (by positivity)
      _ = (|s - t|⁻¹ * ‖g s - g t‖) * ‖g s - g t‖ * Real.exp ‖g s - g t‖ := by ring
      _ = ‖slope g t s‖ * ‖g s - g t‖ * Real.exp ‖g s - g t‖ := by
          rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
  have hk_cont : ContinuousOn k (Ioo (-r₀) r₀) :=
    continuousOn_matrix_inv
      (continuousOn_const.add ((Complex.ofRealCLM.continuous.smul continuous_const).continuousOn))
      fun s hs ↦ (isUnit_one_add_of_norm_lt_one (ht_lt s hs)).1
  have hk_deriv : ∀ t ∈ Ioo (-r₀) r₀, HasDerivAt k (-(k t * X * k t)) t := fun t ht ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hev : ∀ᶠ s in 𝓝[≠] t, slope k t s = -(k s * X * k t) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht), self_mem_nhdsWithin]
        with s hs hst
      have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
      have hds :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_norm_lt_one (ht_lt s hs)).1
      have hdt :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_norm_lt_one (ht_lt t ht)).1
      have hdiff : k s - k t = -((s - t : ℝ) : ℂ) • (k s * X * k t) := by
        calc k s - k t = k s * (1 + (t : ℂ) • X) * k t - k s * (1 + (s : ℂ) • X) * k t := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one,
                Matrix.nonsing_inv_mul _ hds, Matrix.one_mul]
          _ = k s * ((1 + (t : ℂ) • X) - (1 + (s : ℂ) • X)) * k t := by
              rw [← sub_mul, ← mul_sub]
          _ = k s * (-((s - t : ℝ) : ℂ) • X) * k t := by
              congr 2
              calc (1 + (t : ℂ) • X) - (1 + (s : ℂ) • X)
                  = (t : ℂ) • X - (s : ℂ) • X := by abel
                _ = ((t : ℂ) - (s : ℂ)) • X := (sub_smul _ _ _).symm
                _ = -((s - t : ℝ) : ℂ) • X := by push_cast; congr 1; ring
          _ = -((s - t : ℝ) : ℂ) • (k s * X * k t) := by
              simp only [mul_smul_comm, smul_mul_assoc]
      rw [slope_def_module, hdiff]
      have hcan :
          (s - t)⁻¹ • (-((s - t : ℝ) : ℂ) • (k s * X * k t)) = -(k s * X * k t) := by
        rw [← Complex.coe_smul, smul_smul]
        have hneC : ((s - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
        have hmul : (((s - t)⁻¹ : ℝ) : ℂ) * -((s - t : ℝ) : ℂ) = -1 := by
          rw [Complex.ofReal_inv, mul_neg, inv_mul_cancel₀ hneC]
        rw [hmul, neg_one_smul]
      exact hcan
    have hlim : Tendsto (fun s ↦ -(k s * X * k t)) (𝓝[≠] t) (𝓝 (-(k t * X * k t))) :=
      ((((hk_cont.continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.mono_left
        nhdsWithin_le_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds).neg
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  let φ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ NormedSpace.exp (g t) * k t
  have hφ_deriv : ∀ t ∈ Ioo (-r₀) r₀, HasDerivAt φ 0 t := fun t ht ↦ by
    have hprod := (hexp_deriv t ht).mul (hk_deriv t ht)
    convert hprod using 1
    simp only [mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hφ_const : φ 1 = φ 0 := by
    exact (convex_Ioo (-r₀) r₀).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht)
          (hφ_deriv t ht).differentiableAt, (hφ_deriv t ht).hasFDerivAt.fderiv]
        simp)
      ⟨by linarith, hr₀_gt1⟩ ⟨by linarith, by linarith⟩
  have hφ0 : φ 0 = 1 := by
    simp [φ, g, k, matrixLog, NormedSpace.exp_zero]
  rw [hφ0] at hφ_const
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_norm_lt_one hX).1
  calc NormedSpace.exp (matrixLog X)
      = NormedSpace.exp (matrixLog X) * ((1 + X)⁻¹ * (1 + X)) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    _ = φ 1 * (1 + X) := by simp [φ, g, k, Matrix.mul_assoc]
    _ = 1 + X := by rw [hφ_const, Matrix.one_mul]

/-- Uniform continuity on a compact metric space for a continuous matrix-valued function,
stated directly in terms of `‖·‖` to avoid `Matrix.instUniformSpace` unification. -/
theorem metric_uniform_of_continuousOn_compact {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsCompact s) {m : ℕ} {f : X → Matrix (Fin m) (Fin m) ℂ}
    (hf : ContinuousOn f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → ‖f x - f y‖ < ε := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ,
      ∃ x ∈ s, ∃ y ∈ s, dist x y < ((n : ℝ) + 1)⁻¹ ∧ ε ≤ ‖f x - f y‖ :=
    fun n ↦ h ((n : ℝ) + 1)⁻¹ (by positivity)
  choose x hx y hy hdist hnorm using hseq
  obtain ⟨a, ha, φ, hφ_mono, hx_lim⟩ := hs.isSeqCompact hx
  have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds] at hx_lim ⊢
    intro r hr
    have h1 := hx_lim (r / 2) (half_pos hr)
    have h2 : ∀ᶠ n in atTop, dist (x (φ n)) (y (φ n)) < r / 2 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ (hdist (φ n)).trans ?_⟩
      have hlt : 2 / r < (φ n : ℝ) + 1 := by
        have hle : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
        linarith
      have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos (half_pos hr)]
      simpa [one_div_div] using hlt
    filter_upwards [h1, h2] with n hn1 hn2
    calc dist (y (φ n)) a ≤ dist (y (φ n)) (x (φ n)) + dist (x (φ n)) a := dist_triangle _ _ _
      _ = dist (x (φ n)) (y (φ n)) + dist (x (φ n)) a := by rw [dist_comm]
      _ < r / 2 + r / 2 := add_lt_add hn2 hn1
      _ = r := add_halves r
  have hfx : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f a)) :=
    (hf a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall fun n ↦ hx (φ n)))
  have hfy : Tendsto (fun n ↦ f (y (φ n))) atTop (𝓝 (f a)) :=
    (hf a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
      (Eventually.of_forall fun n ↦ hy (φ n)))
  have hdiff0 : Tendsto (fun n ↦ ‖f (x (φ n)) - f (y (φ n))‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hfx.sub hfy).norm
  have hle0 : ε ≤ 0 := ge_of_tendsto hdiff0 (Eventually.of_forall fun n ↦ hnorm (φ n))
  linarith

/-- Norm bound for the matrix exponential: `‖exp X‖ ≤ exp ‖X‖`. -/
theorem norm_exp_matrix_le {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ • X ^ n‖ := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  refine (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum (fun n ↦ ?_) hsum (Real.summable_pow_div_factorial ‖X‖))
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases n with
  | zero => simpa using norm_one_matrix_le m
  | succ k => exact norm_pow_le' X (Nat.succ_pos k)

/-- Quantitative Lipschitz estimate for the matrix exponential. -/
theorem norm_exp_sub_exp_le {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) :
    ‖NormedSpace.exp X - NormedSpace.exp Y‖ ≤
      ‖X - Y‖ * Real.exp (max ‖X‖ ‖Y‖) := by
  have hsumX : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • X ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).of_norm
  have hsumY : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • Y ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y).of_norm
  have hexpX : NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • X ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hexpY : NormedSpace.exp Y = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • Y ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [hexpX, hexpY, ← (hsumX.hasSum.sub hsumY.hasSum).tsum_eq]
  let M : ℝ := max ‖X‖ ‖Y‖
  have hXM : ‖X‖ ≤ M := le_max_left _ _
  have hYM : ‖Y‖ ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (norm_nonneg X).trans hXM
  have hpow_sub : ∀ n : ℕ, ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤
      ((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : X ^ (n + 2) - Y ^ (n + 2) =
          X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1) := by
        rw [pow_succ' X (n + 1), pow_succ' Y (n + 1)]
        noncomm_ring
      rw [hsplit]
      have h1 : ‖X * (X ^ (n + 1) - Y ^ (n + 1))‖ ≤
          M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖) :=
        (norm_mul_le _ _).trans (mul_le_mul hXM ih (norm_nonneg _) hM0)
      have h2 : ‖(X - Y) * Y ^ (n + 1)‖ ≤ ‖X - Y‖ * M ^ (n + 1) := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((norm_pow_le' Y (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg Y) hYM _))
          (norm_nonneg _)
      calc ‖X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1)‖
          ≤ ‖X * (X ^ (n + 1) - Y ^ (n + 1))‖ + ‖(X - Y) * Y ^ (n + 1)‖ := norm_add_le _ _
        _ ≤ M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖) + ‖X - Y‖ * M ^ (n + 1) :=
            add_le_add h1 h2
        _ = ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * ‖X - Y‖ := by push_cast; rw [pow_succ]; ring
  rw [(hsumX.sub hsumY).tsum_eq_zero_add]
  simp only [pow_zero, sub_self, zero_add]
  have hdom : ∀ n : ℕ, ‖(((n + 1).factorial : ℂ)⁻¹ • X ^ (n + 1) -
      ((n + 1).factorial : ℂ)⁻¹ • Y ^ (n + 1))‖ ≤
      ‖X - Y‖ * (M ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    calc (((n + 1).factorial : ℝ))⁻¹ * ‖X ^ (n + 1) - Y ^ (n + 1)‖
        ≤ (((n + 1).factorial : ℝ))⁻¹ * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖) :=
          mul_le_mul_of_nonneg_left (hpow_sub n) (by positivity)
      _ = ‖X - Y‖ * (M ^ n / (n.factorial : ℝ)) := by
          rw [hfac]
          have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hne1, hne2]
  have hsub_s := ((hsumX.sub hsumY).comp_injective Nat.succ_injective).norm
  have hgs : Summable fun n : ℕ ↦ ‖X - Y‖ * (M ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial M).mul_left _
  have hle := (norm_tsum_le_tsum_norm hsub_s).trans (Summable.tsum_le_tsum hdom hsub_s hgs)
  rw [tsum_mul_left] at hle
  have hexpM : Real.exp M = ∑' n : ℕ, M ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [hexpM]

/-- Perturbation bound for finite products of bounded matrices. -/
theorem norm_list_prod_sub_le {m : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    ∀ {s : ℕ} {f g : Fin s → Matrix (Fin m) (Fin m) ℂ} {δ : ℝ},
      (∀ j, ‖f j‖ ≤ B) → (∀ j, ‖g j‖ ≤ B) → (∀ j, ‖f j - g j‖ ≤ δ) →
      ‖(List.ofFn f).prod - (List.ofFn g).prod‖ ≤ (s : ℝ) * B ^ s * δ := by
  intro s
  induction s with
  | zero => intro _ _ _ _ _ _; simp
  | succ s ih =>
    intro f g δ hf hg hfg
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hfg 0)
    let Pf := (List.ofFn (fun j : Fin s ↦ f j.succ)).prod
    let Pg := (List.ofFn (fun j : Fin s ↦ g j.succ)).prod
    have hsplit : f 0 * Pf - g 0 * Pg = (f 0 - g 0) * Pf + g 0 * (Pf - Pg) := by noncomm_ring
    change ‖f 0 * Pf - g 0 * Pg‖ ≤ _
    rw [hsplit]
    have hprod_le : ∀ (L : List (Matrix (Fin m) (Fin m) ℂ)),
        (∀ X ∈ L, ‖X‖ ≤ B) → ‖L.prod‖ ≤ B ^ L.length := by
      intro L
      induction L with
      | nil => intro _; simpa using norm_one_matrix_le m
      | cons X Xs ihL =>
        intro hL
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact (norm_mul_le _ _).trans (mul_le_mul (hL X List.mem_cons_self)
          (ihL fun Y hY ↦ hL Y (List.mem_cons_of_mem X hY)) (norm_nonneg _) (by linarith))
    have hfp : ‖Pf‖ ≤ B ^ s := by
      have h1 := hprod_le (List.ofFn fun j : Fin s ↦ f j.succ) fun X hX ↦ by
        rw [List.mem_ofFn] at hX; rcases hX with ⟨j, rfl⟩; exact hf j.succ
      simpa [Pf] using h1
    have h1 : ‖(f 0 - g 0) * Pf‖ ≤ B ^ (s + 1) * δ := by
      have hBpow : B ^ s ≤ B ^ (s + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ B) s]
      calc ‖(f 0 - g 0) * Pf‖ ≤ ‖f 0 - g 0‖ * ‖Pf‖ := norm_mul_le _ _
        _ ≤ δ * B ^ s := mul_le_mul (hfg 0) hfp (norm_nonneg _) hδ0
        _ ≤ δ * B ^ (s + 1) := mul_le_mul_of_nonneg_left hBpow hδ0
        _ = B ^ (s + 1) * δ := mul_comm _ _
    have h2 : ‖g 0 * (Pf - Pg)‖ ≤ (s : ℝ) * B ^ (s + 1) * δ := by
      have hih := ih (fun j ↦ hf j.succ) (fun j ↦ hg j.succ) (fun j ↦ hfg j.succ)
      calc ‖g 0 * (Pf - Pg)‖ ≤ ‖g 0‖ * ‖Pf - Pg‖ := norm_mul_le _ _
        _ ≤ B * ((s : ℝ) * B ^ s * δ) := mul_le_mul (hg 0) hih (norm_nonneg _) (by linarith)
        _ = (s : ℝ) * B ^ (s + 1) * δ := by rw [pow_succ']; ring
    calc ‖(f 0 - g 0) * Pf + g 0 * (Pf - Pg)‖
        ≤ ‖(f 0 - g 0) * Pf‖ + ‖g 0 * (Pf - Pg)‖ := norm_add_le _ _
      _ ≤ B ^ (s + 1) * δ + (s : ℝ) * B ^ (s + 1) * δ := add_le_add h1 h2
      _ = ((s + 1 : ℕ) : ℝ) * B ^ (s + 1) * δ := by push_cast; ring

/-- Algebraic telescoping of a reversed step product
`∏_{j=0}^{s-1} M (s - j) * (M (s - 1 - j))⁻¹ = M s`. -/
lemma list_ofFn_rev_step_prod {m : ℕ} (M : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (h0 : M 0 = 1) :
    ∀ s : ℕ, (∀ k < s, IsUnit (M k)) →
      (List.ofFn fun j : Fin s ↦ M (s - j.1) * (M (s - 1 - j.1))⁻¹).prod = M s := by
  intro s
  induction s with
  | zero => intro _; simp [h0]
  | succ s ih =>
    intro hu
    rw [List.ofFn_succ, List.prod_cons]
    have htail :
        (List.ofFn fun j : Fin s ↦
          M (s + 1 - j.succ.1) * (M (s + 1 - 1 - j.succ.1))⁻¹) =
          List.ofFn fun j : Fin s ↦ M (s - j.1) * (M (s - 1 - j.1))⁻¹ := by
      congr 1; funext j
      have h1 : s + 1 - j.succ.1 = s - j.1 := by simp [Nat.succ_sub_succ_eq_sub]
      have h2 : s + 1 - 1 - j.succ.1 = s - 1 - j.1 := by
        simp only [Fin.val_succ]; omega
      rw [h1, h2]
    rw [htail, ih (fun k hk ↦ hu k (Nat.lt_succ_of_lt hk))]
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hu s (Nat.lt_succ_self s))
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-- Uniform small-step subdivision along straight-line paths from `w₀` in a compact star-convex
set `K ⊆ U`. -/
lemma exists_starConvex_subdivision {m : ℕ} {U K : Set ℂ} {w₀ : ℂ}
    (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (hK_star : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ K,
      ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w ∈ K)
    {M : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hM_cont : ContinuousOn M U) (hM_unit : ∀ w ∈ U, IsUnit (M w)) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ k : ℕ, k < N₁ → ∀ w ∈ K,
      let t0 : ℝ := (k : ℝ) / (N₁ : ℝ)
      let t1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N₁ : ℝ)
      ‖M (((1 - t1 : ℝ) : ℂ) * w₀ + (t1 : ℂ) * w) *
        (M (((1 - t0 : ℝ) : ℂ) * w₀ + (t0 : ℂ) * w))⁻¹ - 1‖ < 1 / 2 := by
  have hMi_cont : ContinuousOn (fun w ↦ (M w)⁻¹) U := continuousOn_matrix_inv hM_cont hM_unit
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hMi_cont.mono hKU)
  let K₀ : ℝ := max B 0 + 1
  have hK₀_pos : 0 < K₀ := by positivity
  have hMi_bd : ∀ w ∈ K, ‖(M w)⁻¹‖ ≤ K₀ := fun w hw ↦
    (hB w hw).trans (by dsimp only [K₀]; linarith [le_max_left B 0])
  let γ : ℝ × ℂ → ℂ := fun p ↦ ((1 - p.1 : ℝ) : ℂ) * w₀ + (p.1 : ℂ) * p.2
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1 ×ˢ K) K := fun p hp ↦ hK_star p.1 hp.1 p.2 hp.2
  have hγ_cont : Continuous γ := by
    have h1 : Continuous fun p : ℝ × ℂ ↦ ((1 - p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.continuous.comp (continuous_const.sub continuous_fst)
    have h2 : Continuous fun p : ℝ × ℂ ↦ (p.1 : ℂ) :=
      Complex.ofRealCLM.continuous.comp continuous_fst
    exact (h1.mul continuous_const).add (h2.mul continuous_snd)
  have hΦ_cont : ContinuousOn (M ∘ γ) (Icc (0 : ℝ) 1 ×ˢ K) :=
    (hM_cont.mono hKU).comp hγ_cont.continuousOn hγ_maps
  obtain ⟨δ, hδ, hδ_uc⟩ := metric_uniform_of_continuousOn_compact
    (isCompact_Icc.prod hK_comp) hΦ_cont (ε := 1 / (2 * K₀)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
  refine ⟨N + 1, Nat.succ_pos N, fun k hk w hw ↦ ?_⟩
  let N₁ : ℕ := N + 1
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hinv_lt : (N₁ : ℝ)⁻¹ < δ := by
    have hgt : δ⁻¹ < (N₁ : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    exact (inv_lt_comm₀ hδ hN₁_pos).mp hgt
  let t0 : ℝ := (k : ℝ) / (N₁ : ℝ)
  let t1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N₁ : ℝ)
  have ht0 : t0 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN₁_pos).mpr (by exact_mod_cast le_of_lt hk)⟩
  have ht1 : t1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN₁_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk)⟩
  have hw0 : γ (t0, w) ∈ K := hγ_maps ⟨ht0, hw⟩
  have hdist : dist (t1, w) (t0, w) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have hsub : t1 - t0 = (N₁ : ℝ)⁻¹ := by
      dsimp only [t0, t1]; push_cast; field_simp [ne_of_gt hN₁_pos]; ring
    rw [hsub, abs_of_pos (inv_pos.mpr hN₁_pos)]
    exact hinv_lt
  have hdiff_M := hδ_uc (t1, w) ⟨ht1, hw⟩ (t0, w) ⟨ht0, hw⟩ hdist
  have hd0 := (Matrix.isUnit_iff_isUnit_det _).mp (hM_unit _ (hKU hw0))
  have hrew : M (γ (t1, w)) * (M (γ (t0, w)))⁻¹ - 1 =
      (M (γ (t1, w)) - M (γ (t0, w))) * (M (γ (t0, w)))⁻¹ := by
    rw [sub_mul, Matrix.mul_nonsing_inv _ hd0]
  change ‖M (γ (t1, w)) * (M (γ (t0, w)))⁻¹ - 1‖ < 1 / 2
  rw [hrew]
  calc ‖(M (γ (t1, w)) - M (γ (t0, w))) * (M (γ (t0, w)))⁻¹‖
      ≤ ‖M (γ (t1, w)) - M (γ (t0, w))‖ * ‖(M (γ (t0, w)))⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖M (γ (t1, w)) - M (γ (t0, w))‖ * K₀ :=
        mul_le_mul_of_nonneg_left (hMi_bd _ hw0) (norm_nonneg _)
    _ < (1 / (2 * K₀)) * K₀ := mul_lt_mul_of_pos_right hdiff_M hK₀_pos
    _ = 1 / 2 := by field_simp [ne_of_gt hK₀_pos]

/-- **Star-convex homotopy-logarithm factorization**: if `G` is holomorphic and pointwise
invertible on `U`, and `V ⊆ K ⊆ U` with `V` open, `K` compact, and `K` star-convex at `w₀`,
then on `V`, `G w = (∏_j exp (L j w)) * G w₀` for finitely many holomorphic matrix functions
`L j` on `V`. -/
theorem exists_homotopy_log_factorization_of_starConvex {m : ℕ}
    {U K V : Set ℂ} {w₀ : ℂ} (hV : IsOpen V) (hK_comp : IsCompact K)
    (hVK : V ⊆ K) (hKU : K ⊆ U) (hw₀U : w₀ ∈ U)
    (hK_star : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ K,
      ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w ∈ K)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G U) (hG_unit : ∀ w ∈ U, IsUnit (G w)) :
    ∃ (N₁ : ℕ) (L : Fin N₁ → ℂ → Matrix (Fin m) (Fin m) ℂ),
      (∀ k : Fin N₁, DifferentiableOn ℂ (L k) V) ∧
      (∀ w ∈ V,
        (List.ofFn fun j : Fin N₁ ↦ NormedSpace.exp (L j w)).prod * G w₀ = G w) := by
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ G w * (G w₀)⁻¹
  have hd0 : IsUnit (G w₀).det := (Matrix.isUnit_iff_isUnit_det (G w₀)).mp (hG_unit w₀ hw₀U)
  have hM_diff : DifferentiableOn ℂ M U := hG_diff.mul (differentiableOn_const _)
  have hM_unit : ∀ w ∈ U, IsUnit (M w) := fun w hw ↦
    (hG_unit w hw).mul (Units.isUnit
      ⟨(G w₀)⁻¹, G w₀, Matrix.nonsing_inv_mul _ hd0, Matrix.mul_nonsing_inv _ hd0⟩)
  have hM0 : M w₀ = 1 := Matrix.mul_nonsing_inv (G w₀) hd0
  have hMi_diff : DifferentiableOn ℂ (fun w ↦ (M w)⁻¹) U :=
    differentiableOn_matrix_inv hM_diff hM_unit
  obtain ⟨N₁, hN₁_pos_nat, hstep_lt⟩ := exists_starConvex_subdivision hK_comp hKU hK_star
    hM_diff.continuousOn hM_unit
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos_nat
  let tPt : ℕ → ℝ := fun k ↦ (k : ℝ) / (N₁ : ℝ)
  let seg : ℕ → ℂ → ℂ := fun k w ↦ ((1 - tPt k : ℝ) : ℂ) * w₀ + (tPt k : ℂ) * w
  let step : ℕ → ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun k w ↦ M (seg (k + 1) w) * (M (seg k w))⁻¹
  have hseg_maps : ∀ k ≤ N₁, MapsTo (seg k) V U := fun k hk w hw ↦ by
    have ht : tPt k ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN₁_pos).mpr (by exact_mod_cast hk)⟩
    exact hKU (hK_star (tPt k) ht w (hVK hw))
  have hseg_diff : ∀ k : ℕ, DifferentiableOn ℂ (seg k) V := fun k ↦
    (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
  have hstep_diff : ∀ k < N₁, DifferentiableOn ℂ (step k) V := fun k hk ↦
    (hM_diff.comp (hseg_diff (k + 1)) (hseg_maps (k + 1) (Nat.succ_le_of_lt hk))).mul
      (hMi_diff.comp (hseg_diff k) (hseg_maps k (le_of_lt hk)))
  let L : Fin N₁ → ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun j w ↦ matrixLog (step (N₁ - 1 - j.1) w - 1)
  refine ⟨N₁, L, fun j ↦ ?_, fun w hw ↦ ?_⟩
  · have hlt : N₁ - 1 - j.1 < N₁ := by omega
    exact differentiableOn_matrixLog_comp hV
      ((hstep_diff _ hlt).sub (differentiableOn_const 1))
      fun w hw ↦ (hstep_lt _ hlt w (hVK hw)).trans (by norm_num)
  · have hlist : (List.ofFn fun j : Fin N₁ ↦ NormedSpace.exp (L j w)) =
        List.ofFn fun j : Fin N₁ ↦
          M (seg (N₁ - j.1) w) * (M (seg (N₁ - 1 - j.1) w))⁻¹ := by
      congr 1; funext j
      have hlt : N₁ - 1 - j.1 < N₁ := by omega
      have hsucc : N₁ - 1 - j.1 + 1 = N₁ - j.1 := by omega
      have hbd : ‖step (N₁ - 1 - j.1) w - 1‖ < 1 :=
        (hstep_lt _ hlt w (hVK hw)).trans (by norm_num)
      dsimp only [L]
      rw [exp_matrixLog hbd, add_sub_cancel]
      dsimp only [step]
      rw [hsucc]
    rw [hlist]
    have h0 : M (seg 0 w) = 1 := by simp [seg, tPt, hM0]
    have htele := list_ofFn_rev_step_prod (fun k ↦ M (seg k w)) h0 N₁
      (fun k hk ↦ hM_unit _ (hseg_maps k (le_of_lt hk) hw))
    rw [htele]
    have htN : tPt N₁ = 1 := div_self (ne_of_gt hN₁_pos)
    have hsegN : seg N₁ w = w := by simp [seg, htN]
    rw [hsegN]
    dsimp only [M]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd0, Matrix.mul_one]

end DiskApproximation

end TauCeti.RiemannSurface.MeromorphicFunction

end

end

section

open Metric Set Filter Topology Bornology MeasureTheory Function

open scoped ENNReal Matrix Matrix.Norms.Operator

noncomputable section

namespace TauCeti.RiemannSurface.MeromorphicFunction

open NCL.Rg

theorem matRect {m : ℕ} {a b c d η : ℝ} (hη : 0 < η) {L : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hL : DifferentiableOn ℂ L (oR (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η))) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ → Matrix (Fin m) (Fin m) ℂ, Differentiable ℂ Q ∧ ∀ w ∈ cR a b c d, ‖Q w - L w‖ < ε := by
  have hηm : 0 < ε / ((m : ℝ) + 1) := div_pos hε (by positivity)
  have hentry : ∀ i j : Fin m, ∃ P : Polynomial ℂ, ∀ w ∈ cR a b c d, ‖L w i j - P.eval w‖ < ε / ((m : ℝ) + 1) := fun i j =>
    polyRect (oR_open _ _ _ _) (differentiableOn_matrix_iff.mp hL i j) hη (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩) hηm
  choose P hP using hentry
  refine ⟨fun w => Matrix.of fun i j => (P i j).eval w, differentiable_matrix_iff.mpr fun i j => (P i j).differentiable, fun w hw => ?_⟩
  have hle : ‖(Matrix.of fun i j => (P i j).eval w) - L w‖ ≤ (m : ℝ) * (ε / ((m : ℝ) + 1)) :=
    matrix_norm_le_of_entry_le hηm.le fun i j => by
      have := (hP i j w hw).le
      rw [norm_sub_rev] at this; exact this
  refine hle.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [hε]

/-- approximation of an invertible holomorphic matrix family on a closed rectangle by an entire invertible one
(the rectangle form of the DeepMind theorem `exists_entire_isUnit_approx_on_closedBall`; same proof) -/
theorem glRect {m : ℕ} {a b c d η : ℝ} (hη : 0 < η) (hab : a ≤ b) (hcd : c ≤ d) {U : Set ℂ}
    (hKU : cR (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η) ⊆ U)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ} (hG_diff : DifferentiableOn ℂ G U) (hG_unit : ∀ w ∈ U, IsUnit (G w))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → Matrix (Fin m) (Fin m) ℂ, Differentiable ℂ H ∧ (∀ w : ℂ, IsUnit (H w)) ∧ (∀ w ∈ cR a b c d, ‖H w - G w‖ < ε) := by
  let w₀ : ℂ := ⟨a, c⟩
  have hw₀ : w₀ ∈ cR (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η) := ⟨by simp only [w₀]; linarith, by simp only [w₀]; linarith, by simp only [w₀]; linarith, by simp only [w₀]; linarith⟩
  have h0R : w₀ ∈ U := hKU hw₀
  have hstar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ cR (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η),
      ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w ∈ cR (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η) := by
    rintro t ⟨ht0, ht1⟩ w ⟨h1, h2, h3, h4⟩
    obtain ⟨k1, k2, k3, k4⟩ := hw₀
    have e1 : (((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w).re = (1 - t) * w₀.re + t * w.re := by simp
    have e2 : (((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w).im = (1 - t) * w₀.im + t * w.im := by simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rw [e1] | rw [e2]
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have hrr₁ : cR a b c d ⊆ oR (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η) := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  obtain ⟨N₁, L, hL_diff, hL_prod⟩ :=
    exists_homotopy_log_factorization_of_starConvex (oR_open (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η))
      (cR_compact _ _ _ _) (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩) hKU h0R hstar hG_diff hG_unit
  have hL_bd_ex : ∀ k : Fin N₁,
      ∃ B : ℝ, ∀ w ∈ cR a b c d, ‖L k w‖ ≤ B := fun k ↦
    (cR_compact a b c d).exists_bound_of_continuousOn
      ((hL_diff k).continuousOn.mono hrr₁)
  choose Bk hBk using hL_bd_ex
  let S_B : ℝ := ∑ k : Fin N₁, max (Bk k) 0
  let B₀ : ℝ := max 0 S_B + 1
  have hB₀_ge : 1 ≤ B₀ := by dsimp only [B₀]; linarith [le_max_left 0 S_B]
  have hL_le : ∀ k : Fin N₁, ∀ w ∈ cR a b c d, ‖L k w‖ ≤ B₀ :=
    fun k w hw ↦ by
    have h1 : max (Bk k) 0 ≤ S_B :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (Bk j) 0) (Finset.mem_univ k)
    have h2 : Bk k ≤ max (Bk k) 0 := le_max_left _ _
    have h3 : S_B ≤ max 0 S_B := le_max_right _ _
    dsimp only [B₀]
    linarith [hBk k w hw]
  let Bexp : ℝ := Real.exp (B₀ + 1)
  have hBexp_ge1 : 1 ≤ Bexp := Real.one_le_exp (by linarith)
  let G0bd : ℝ := ‖G w₀‖ + 1
  have hG0bd_pos : 0 < G0bd := by positivity
  let η' : ℝ := min 1 (ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1))
  have hη'_pos : 0 < η' := lt_min zero_lt_one (div_pos hε (by positivity))
  have happrox : ∀ k : Fin N₁, ∃ Q : ℂ → Matrix (Fin m) (Fin m) ℂ,
      Differentiable ℂ Q ∧ ∀ w ∈ cR a b c d, ‖Q w - L k w‖ < η' :=
    fun k ↦ matRect hη (hL_diff k) hη'_pos
  choose Q hQ_diff hQ_close using happrox
  let H : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun w ↦ (List.ofFn fun j : Fin N₁ ↦ NormedSpace.exp (Q j w)).prod * G w₀
  refine ⟨H, ?_, ?_, ?_⟩
  · have hexp_d : Differentiable ℂ (NormedSpace.exp : Matrix (Fin m) (Fin m) ℂ →
        Matrix (Fin m) (Fin m) ℂ) := fun X ↦ (NormedSpace.exp_analytic X).differentiableAt
    have hprod_d : ∀ s : ℕ, ∀ (f : Fin s → ℂ → Matrix (Fin m) (Fin m) ℂ),
        (∀ j, Differentiable ℂ (f j)) →
          Differentiable ℂ fun w ↦ (List.ofFn fun j ↦ f j w).prod := by
      intro s
      induction s with
      | zero => intro _ _; simp
      | succ s ih =>
        intro f hf
        have : (fun w ↦ (List.ofFn fun j : Fin (s + 1) ↦ f j w).prod) =
            fun w ↦ f 0 w * (List.ofFn fun j : Fin s ↦ f j.succ w).prod :=
          funext fun w ↦ by rw [List.ofFn_succ, List.prod_cons]
        rw [this]
        exact (hf 0).mul (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ))
    exact (hprod_d N₁ (fun j w ↦ NormedSpace.exp (Q j w))
      (fun j ↦ hexp_d.comp (hQ_diff j))).mul (differentiable_const _)
  · intro w
    have hprod_u : ∀ (L₀ : List (Matrix (Fin m) (Fin m) ℂ)),
        (∀ X ∈ L₀, IsUnit X) → IsUnit L₀.prod := by
      intro L₀
      induction L₀ with
      | nil => intro _; exact isUnit_one
      | cons X Xs ih =>
        intro h
        rw [List.prod_cons]
        exact (h X List.mem_cons_self).mul (ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))
    refine (hprod_u _ fun X hX ↦ ?_).mul (hG_unit w₀ h0R)
    rw [List.mem_ofFn] at hX
    rcases hX with ⟨j, rfl⟩
    exact NormedSpace.isUnit_exp _
  · intro w hw
    let f : Fin N₁ → Matrix (Fin m) (Fin m) ℂ := fun j ↦ NormedSpace.exp (Q j w)
    let g : Fin N₁ → Matrix (Fin m) (Fin m) ℂ := fun j ↦ NormedSpace.exp (L j w)
    have hG_eq : (List.ofFn g).prod * G w₀ = G w := hL_prod w (hrr₁ hw)
    have hQ_le : ∀ j : Fin N₁, ‖Q j w‖ ≤ B₀ + 1 := fun j ↦ by
      have h1 : ‖Q j w - L j w‖ ≤ 1 := (hQ_close j w hw).le.trans (min_le_left _ _)
      calc ‖Q j w‖ = ‖(Q j w - L j w) + L j w‖ := by abel_nf
        _ ≤ ‖Q j w - L j w‖ + ‖L j w‖ := norm_add_le _ _
        _ ≤ 1 + B₀ := add_le_add h1 (hL_le j w hw)
        _ = B₀ + 1 := add_comm _ _
    have hf_le : ∀ j : Fin N₁, ‖f j‖ ≤ Bexp := fun j ↦
      (norm_exp_matrix_le _).trans (Real.exp_le_exp.mpr (hQ_le j))
    have hg_le : ∀ j : Fin N₁, ‖g j‖ ≤ Bexp := fun j ↦
      (norm_exp_matrix_le _).trans
        (Real.exp_le_exp.mpr ((hL_le j w hw).trans (by linarith)))
    have hfg_le : ∀ j : Fin N₁, ‖f j - g j‖ ≤ η' * Bexp := fun j ↦ by
      have hmax : max ‖Q j w‖ ‖L j w‖ ≤ B₀ + 1 :=
        max_le (hQ_le j) ((hL_le j w hw).trans (by linarith))
      exact (norm_exp_sub_exp_le _ _).trans
        (mul_le_mul (hQ_close j w hw).le (Real.exp_le_exp.mpr hmax)
          (Real.exp_pos _).le hη'_pos.le)
    have hprod_diff := norm_list_prod_sub_le hBexp_ge1 hf_le hg_le hfg_le
    have hHG : H w - G w = ((List.ofFn f).prod - (List.ofFn g).prod) * G w₀ := by
      dsimp only [H]; rw [← hG_eq, sub_mul]
    rw [hHG]
    have hη_le : η' ≤ ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1) := min_le_right _ _
    have hden_pos : 0 < (N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1 := by positivity
    calc ‖((List.ofFn f).prod - (List.ofFn g).prod) * G w₀‖
        ≤ ‖(List.ofFn f).prod - (List.ofFn g).prod‖ * ‖G w₀‖ := norm_mul_le _ _
      _ ≤ ((N₁ : ℝ) * Bexp ^ N₁ * (η' * Bexp)) * G0bd :=
          mul_le_mul hprod_diff (by dsimp only [G0bd]; linarith) (norm_nonneg _) (by positivity)
      _ = η' * ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd) := by ring
      _ ≤ (ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1)) *
            ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd) :=
          mul_le_mul_of_nonneg_right hη_le (by positivity)
      _ < (ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1)) *
            ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
      _ = ε := div_mul_cancel₀ ε hden_pos.ne'

end TauCeti.RiemannSurface.MeromorphicFunction

end

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module

namespace NCBez

variable {K : Type*} [Field K] {σ τ : Type} [Fintype σ] [Fintype τ]

theorem sum_multichoose (d n : ℕ) : ∑ k ∈ Finset.range (n + 1), Nat.multichoose d k = Nat.multichoose (d + 1) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.multichoose_succ_succ]; ring

theorem finrank_rtd (n : ℕ) :
    finrank K (restrictTotalDegree σ K n) = (n + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let S : Finset (σ →₀ ℕ) := (Finset.range (n + 1)).biUnion fun k => Finset.univ.finsuppAntidiag k
  have hS : ∀ m : σ →₀ ℕ, m ∈ S ↔ (m.sum fun _ e => e) ≤ n := by
    intro m
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact ⟨fun ⟨a, h1, h2⟩ => h2.trans_le (Nat.lt_succ_iff.mp h1), fun h => ⟨_, Nat.lt_succ_iff.mpr h, rfl⟩⟩
  have e : restrictTotalDegree σ K n = restrictSupport K (S : Set (σ →₀ ℕ)) := by
    unfold restrictTotalDegree
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS]
  rw [e, finrank_eq_card_basis (basisRestrictSupport K (S : Set (σ →₀ ℕ)))]
  simp only [Fintype.card_coe, Finset.coe_sort_coe]
  rw [Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    rw [sum_multichoose, Nat.multichoose_eq]
    rw [← Nat.choose_symm_of_eq_add (n := n + Fintype.card σ) (a := n) (b := Fintype.card σ) rfl]
    congr 1; omega
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_finsuppAntidiag] at h1 h2
    exact hab (h1.1.symm.trans h2.1)

theorem le_of_growth (d a b c e : ℕ) (h : ∀ m : ℕ, a * (m + 1) ^ d ≤ b * (c * m + e) ^ d) : a ≤ b * c ^ d := by
  have h1 : Filter.Tendsto (fun m : ℕ => (b : ℝ) * ((c * m + e : ℝ) / (m + 1)) ^ d) Filter.atTop (nhds (b * (c : ℝ) ^ d)) := by
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.pow ?_ d)
    have h2 : (fun m : ℕ => (c * m + e : ℝ) / (m + 1)) = fun m : ℕ => (c : ℝ) + ((e : ℝ) - c) * (1 / ((m : ℝ) + 1)) := by
      funext m
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [h2]
    simpa using (tendsto_const_nhds (x := (c : ℝ))).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((e : ℝ) - c))
  have h3 : (a : ℝ) ≤ b * (c : ℝ) ^ d := by
    refine ge_of_tendsto' h1 fun m => ?_
    have h4 : (a : ℝ) * (m + 1) ^ d ≤ b * (c * m + e) ^ d := by exact_mod_cast h m
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact h4
  exact_mod_cast h3

theorem choose_lower (n d : ℕ) : (n + 1) ^ d ≤ d.factorial * (n + d).choose d := by
  have := Nat.pow_sub_le_descFactorial (n + d) d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at this
  simpa [show n + d + 1 - d = n + 1 by omega] using this

theorem choose_upper (n d : ℕ) : d.factorial * (n + d).choose d ≤ (n + d) ^ d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _

/-- dimension comparison -/
theorem growth (d a b c c' e : ℕ) (h : ∀ m : ℕ, a * (c' * m + d).choose d ≤ b * (c * m + e + d).choose d) :
    ∀ m : ℕ, a * (c' * m + 1) ^ d ≤ b * (c * m + (e + d)) ^ d := by
  intro m
  calc a * (c' * m + 1) ^ d ≤ a * (d.factorial * (c' * m + d).choose d) := Nat.mul_le_mul_left _ (choose_lower _ _)
    _ = d.factorial * (a * (c' * m + d).choose d) := by ring
    _ ≤ d.factorial * (b * (c * m + e + d).choose d) := Nat.mul_le_mul_left _ (h m)
    _ = b * (d.factorial * (c * m + e + d).choose d) := by ring
    _ ≤ b * (c * m + (e + d)) ^ d := by
      refine Nat.mul_le_mul_left _ ((choose_upper _ _).trans (le_of_eq ?_)); ring

theorem hcomp_mul (g T : MvPolynomial σ K) (D n : ℕ) (hT : T.IsHomogeneous D) (hn : D ≤ n) :
    homogeneousComponent n (g * T) = homogeneousComponent (n - D) g * T := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
  have h : ∀ i, homogeneousComponent n (homogeneousComponent i g * T) =
      if i = n - D then homogeneousComponent i g * T else 0 := by
    intro i
    have h1 := (homogeneousComponent_isHomogeneous i g).mul hT
    rw [homogeneousComponent_of_mem h1]
    by_cases h2 : i = n - D
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]
  simp only [h, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h3
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

theorem exists_deg_bound [IsAlgClosed K] (T : τ → MvPolynomial σ K) (D : ℕ) (hT : ∀ t, (T t).IsHomogeneous D)
    (h0 : ∀ x : σ → K, (∀ t, eval x (T t) = 0) → x = 0) :
    ∃ N, D ≤ N ∧ ∀ n, N ≤ n → ∀ f : MvPolynomial σ K, f.IsHomogeneous n →
      ∃ g : τ → MvPolynomial σ K, (∀ t, (g t).IsHomogeneous (n - D)) ∧ f = ∑ t, g t * T t := by
  set I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range T) with hI
  have h1 : idealOfVars σ K ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    rw [idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩ x hx
    have : x = 0 := h0 x fun t => by
      have := hx (T t) (Ideal.subset_span ⟨t, rfl⟩)
      simpa using this
    simp [this]
  obtain ⟨N, hN⟩ := I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing
  refine ⟨max N D, le_max_right _ _, fun n hn f hf => ?_⟩
  have h2 : f ∈ I := by
    refine hN (Ideal.pow_right_mono h1 N ?_)
    rw [mem_pow_idealOfVars_iff]
    intro x hx
    have := hf (mem_support_iff.mp hx)
    rw [show Finsupp.weight (1 : σ → ℕ) x = x.degree by rw [Finsupp.degree_eq_weight_one]; rfl] at this
    omega
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h2
  refine ⟨fun t => homogeneousComponent (n - D) (g t), fun t => homogeneousComponent_isHomogeneous _ _, ?_⟩
  conv_lhs => rw [← homogeneousComponent_eq_self hf, ← hg, map_sum]
  exact Finset.sum_congr rfl fun t _ => hcomp_mul _ _ _ _ (hT t) (by omega)

/-- filtered finiteness -/
theorem filt [IsAlgClosed K] (T : τ → MvPolynomial σ K) (e : τ → σ) (D : ℕ) (hD : 2 ≤ D)
    (hT : ∀ t, (T t).IsHomogeneous D) (h0 : ∀ x : σ → K, (∀ t, eval x (T t) = 0) → x = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → MvPolynomial σ K), ∀ n f, f.totalDegree ≤ n →
      ∃ c : κ → MvPolynomial τ K, (∀ k, D * (c k).totalDegree ≤ n) ∧
        f = ∑ k, aeval (fun t => T t - X (e t)) (c k) * a k := by
  classical
  obtain ⟨N, hDN, hN⟩ := exists_deg_bound T D hT h0
  let S : Finset (σ →₀ ℕ) := (Finset.range N).biUnion fun k => Finset.univ.finsuppAntidiag k
  have hS : ∀ m : σ →₀ ℕ, m.degree < N → m ∈ S := by
    intro m hm
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    refine ⟨_, hm, ?_⟩
    rw [Finsupp.degree_eq_sum]
  let a : S → MvPolynomial σ K := fun m => monomial m.1 1
  let G : ℕ → Submodule K (MvPolynomial σ K) := fun n =>
    { carrier := {f | ∃ c : S → MvPolynomial τ K, (∀ k, D * (c k).totalDegree ≤ n) ∧
        f = ∑ k, aeval (fun t => T t - X (e t)) (c k) * a k}
      add_mem' := by
        rintro f g ⟨c, h1, rfl⟩ ⟨c', h2, rfl⟩
        refine ⟨c + c', fun k => ?_, by simp [add_mul, Finset.sum_add_distrib]⟩
        have := Nat.mul_le_mul_left D (totalDegree_add (c k) (c' k))
        rcases max_cases (c k).totalDegree (c' k).totalDegree with h | h
        · exact this.trans (by rw [h.1]; exact h1 k)
        · exact this.trans (by rw [h.1]; exact h2 k)
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro r f ⟨c, h1, rfl⟩
        refine ⟨r • c, fun k => (Nat.mul_le_mul_left D (totalDegree_smul_le r (c k))).trans (h1 k), ?_⟩
        simp [Finset.smul_sum] }
  have Gmono : ∀ {m n}, m ≤ n → G m ≤ G n := by
    rintro m n h f ⟨c, h1, h2⟩; exact ⟨c, fun k => (h1 k).trans h, h2⟩
  have Gmul : ∀ n t f, f ∈ G n → f * (T t - X (e t)) ∈ G (n + D) := by
    rintro n t f ⟨c, h1, rfl⟩
    refine ⟨fun k => c k * X t, fun k => ?_, ?_⟩
    · have := (totalDegree_mul (c k) (X t)).trans_eq (by rw [totalDegree_X])
      calc _ ≤ D * ((c k).totalDegree + 1) := Nat.mul_le_mul_left _ this
        _ ≤ _ := by have := h1 k; rw [mul_add]; omega
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, aeval_X]; ring
  have hom : ∀ n f, f.IsHomogeneous n → f ∈ G n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf
      by_cases hn : n < N
      · refine ⟨fun k => C (f.coeff k.1), fun k => by simp, ?_⟩
        have h1 : f = ∑ m ∈ S, monomial m (f.coeff m) := by
          conv_lhs => rw [f.as_sum]
          refine Finset.sum_subset (fun m hm => hS m ?_) (fun m _ hm => ?_)
          · have := hf (mem_support_iff.mp hm)
            rw [show Finsupp.weight (1 : σ → ℕ) m = m.degree by rw [Finsupp.degree_eq_weight_one]; rfl] at this
            omega
          · rw [notMem_support_iff.mp hm, monomial_zero]
        conv_lhs => rw [h1, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [a, C_mul_monomial, algebraMap_eq]
      · obtain ⟨g, hg, h1⟩ := hN n (by omega) f hf
        have h2 : f = ∑ t, (g t * (T t - X (e t)) + g t * X (e t)) := by
          rw [h1]; exact Finset.sum_congr rfl fun t _ => by ring
        rw [h2]
        refine Submodule.sum_mem _ fun t _ => Submodule.add_mem _ ?_ ?_
        · have := Gmul (n - D) t _ (ih (n - D) (by omega) _ (hg t))
          rwa [Nat.sub_add_cancel (by omega)] at this
        · exact Gmono (by omega) (ih (n - D + 1) (by omega) _ ((hg t).mul (isHomogeneous_X K (e t))))
  refine ⟨S, inferInstance, a, fun n f hf => ?_⟩
  change f ∈ G n
  rw [← sum_homogeneousComponent f]
  refine Submodule.sum_mem _ fun i hi => Gmono ?_ (hom i _ (homogeneousComponent_isHomogeneous i f))
  have := Finset.mem_range.mp hi; omega

theorem deg_aeval (F : τ → MvPolynomial σ K) (D : ℕ) (hF : ∀ t, (F t).totalDegree ≤ D) (c : MvPolynomial τ K) :
    (aeval F c).totalDegree ≤ D * c.totalDegree := by
  classical
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun s hs => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ t, (F t ^ s t).totalDegree ≤ ∑ t, D * s t := by
        refine Finset.sum_le_sum fun t _ => (totalDegree_pow _ _).trans ?_
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (hF t)
    _ = D * s.degree := by rw [← Finset.mul_sum, Finsupp.degree_eq_sum]
    _ ≤ _ := by
        refine Nat.mul_le_mul_left _ ?_
        have := le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finsupp.degree_eq_sum] at this

theorem interp (Z : Finset (σ → K)) (z : σ → K) (hz : z ∈ Z) :
    ∃ f : MvPolynomial σ K, eval z f = 1 ∧ ∀ y ∈ Z, y ≠ z → eval y f = 0 := by
  classical
  have h : ∀ y : σ → K, ∃ g : MvPolynomial σ K, y ≠ z → eval z g = 1 ∧ eval y g = 0 := by
    intro y
    by_cases hy : y = z
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      refine ⟨C (z i - y i)⁻¹ * (X i - C (y i)), fun _ => ⟨?_, by simp⟩⟩
      simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hi))]
  choose g hg using h
  refine ⟨∏ y ∈ Z.erase z, g y, ?_, fun y hy hne => ?_⟩
  · rw [map_prod]; exact Finset.prod_eq_one fun y hy => (hg y (Finset.ne_of_mem_erase hy)).1
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hy⟩) (hg y hne).2

theorem interp' (Z : Finset (σ → K)) (v : (σ → K) → K) :
    ∃ f : MvPolynomial σ K, ∀ y ∈ Z, eval y f = v y := by
  classical
  choose g hg using fun z : Z => interp Z z.1 z.2
  refine ⟨∑ z : Z, C (v z.1) * g z, fun y hy => ?_⟩
  rw [map_sum, Finset.sum_eq_single ⟨y, hy⟩]
  · simp [(hg ⟨y, hy⟩).1]
  · intro z _ hz
    rw [map_mul, (hg z).2 y hy (fun h => hz (Subtype.ext h.symm)), mul_zero]
  · simp

theorem finite_of_filt (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) {κ : Type} [Fintype κ] (a : κ → MvPolynomial σ K)
    (h : ∀ f, ∃ c : κ → MvPolynomial τ K, f = ∑ k, φ (c k) * a k) :
    letI := φ.toRingHom.toAlgebra
    Module.Finite (MvPolynomial τ K) (MvPolynomial σ K) := by
  letI := φ.toRingHom.toAlgebra
  refine Module.Finite.of_surjective (Fintype.linearCombination (MvPolynomial τ K) a) fun f => ?_
  obtain ⟨c, hc⟩ := h f
  exact ⟨c, by rw [hc]; rfl⟩

theorem inj_of_filt (F : τ → MvPolynomial σ K) (hc : Fintype.card τ = Fintype.card σ) {κ : Type} [Fintype κ]
    (a : κ → MvPolynomial σ K) (h : ∀ f, ∃ c : κ → MvPolynomial τ K, f = ∑ k, aeval F (c k) * a k) :
    Function.Injective (aeval F : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) := by
  letI alg := (aeval F : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom.toAlgebra
  haveI := finite_of_filt (aeval F) a h
  have hint : Algebra.IsIntegral (MvPolynomial τ K) (MvPolynomial σ K) := Algebra.IsIntegral.of_finite _ _
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range F)) (MvPolynomial σ K) := by
    refine ⟨fun x => ?_⟩
    have hr : ∀ p : MvPolynomial τ K, aeval F p ∈ Algebra.adjoin K (Set.range F) := fun p => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    let ψ : MvPolynomial τ K →+* Algebra.adjoin K (Set.range F) := ((aeval F).codRestrict _ hr).toRingHom
    exact ((hint.isIntegral x).map_of_comp_eq ψ (RingHom.id _) (by ext <;> rfl)).isAlgebraic
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K F (by
    rw [MvPolynomial.trdeg_of_isDomain]; simp [hc])
  exact this.1

theorem upper [IsAlgClosed K] (F : τ → MvPolynomial σ K) (D : ℕ) (hF : ∀ t, (F t).totalDegree ≤ D)
    (hc : Fintype.card τ = Fintype.card σ) {κ : Type} [Fintype κ]
    (a : κ → MvPolynomial σ K) (h : ∀ f, ∃ c : κ → MvPolynomial τ K, f = ∑ k, aeval F (c k) * a k)
    (Z : Finset (σ → K)) (hZ : ∀ z ∈ Z, ∀ t, eval z (F t) = 0)
    (growth : ∀ (k : ℕ), finrank K (restrictTotalDegree σ K k) = (k + Fintype.card σ).choose (Fintype.card σ)
      ∧ finrank K (restrictTotalDegree τ K k) = (k + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ m e : ℕ, Z.card ≤ m ∧ ∀ k, m * (k + Fintype.card σ).choose (Fintype.card σ) ≤
      (D * k + e + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  have hinj := inj_of_filt F hc a h
  letI alg := (aeval F : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom.toAlgebra
  have hmap : ∀ p : MvPolynomial τ K, algebraMap (MvPolynomial τ K) (MvPolynomial σ K) p = aeval F p := fun _ => rfl
  haveI : Module.Finite (MvPolynomial τ K) (MvPolynomial σ K) := finite_of_filt (aeval F) a h
  haveI : FaithfulSMul (MvPolynomial τ K) (MvPolynomial σ K) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsTorsionFree (MvPolynomial τ K) (MvPolynomial σ K) := inferInstance
  obtain ⟨v, hv⟩ : ∃ v : (σ → K) → K, Set.InjOn v Z := by
    haveI := IsAlgClosed.instInfinite (K := K)
    refine ⟨fun z => if hz : z ∈ Z then Infinite.natEmbedding K (Fintype.equivFin Z ⟨z, hz⟩) else 0, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    simp only [hx, hy, dite_true] at hxy
    have := (Fintype.equivFin Z).injective (Fin.ext ((Infinite.natEmbedding K).injective hxy))
    exact congrArg Subtype.val this
  obtain ⟨l, hl⟩ := interp' Z v
  have hli : IsIntegral (MvPolynomial τ K) l := (Algebra.IsIntegral.of_finite _ _).isIntegral l
  set q := minpoly (MvPolynomial τ K) l with hq
  have hqm : q.Monic := minpoly.monic hli
  refine ⟨q.natDegree, q.natDegree * l.totalDegree, ?_, fun k => ?_⟩
  · set q0 := q.map (eval (0 : τ → K)) with hq0
    have h1 : ∀ z ∈ Z, q0.eval (v z) = 0 := by
      intro z hz
      have h2 := congrArg (eval z) (minpoly.aeval (MvPolynomial τ K) l)
      rw [← hq, Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, hl z hz] at h2
      rw [hq0, Polynomial.eval_map, ← h2]
      congr 1
      ext p
      · simp [hmap]
      · simp [hmap, hZ z hz]
    calc Z.card = (Z.image v).card := (Finset.card_image_of_injOn hv).symm
      _ ≤ q0.roots.toFinset.card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hqm.map _).ne_zero]
        exact h1 z hz
      _ ≤ q0.roots.card := Multiset.toFinset_card_le _
      _ ≤ q0.natDegree := Polynomial.card_roots' _
      _ = q.natDegree := hqm.natDegree_map _
  · let L : (Fin q.natDegree → restrictTotalDegree τ K k) →ₗ[K] MvPolynomial σ K :=
      { toFun := fun c => ∑ i, aeval F (c i).1 * l ^ (i : ℕ)
        map_add' := by intro c c'; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r c; simp [Finset.smul_sum] }
    have hL : ∀ c, L c ∈ restrictTotalDegree σ K (D * k + q.natDegree * l.totalDegree) := by
      intro c
      rw [mem_restrictTotalDegree]
      refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (deg_aeval F D hF _).trans (Nat.mul_le_mul_left _ ?_)
        exact (mem_restrictTotalDegree _ _ _).mp (c i).2
      · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ i.2.le)
    have hLi : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro c hc0
      by_contra hne
      let p : Polynomial (MvPolynomial τ K) := ∑ i : Fin q.natDegree, Polynomial.monomial (i : ℕ) (c i).1
      have hp : Polynomial.aeval l p = 0 := by
        rw [← hc0]
        simp only [p, map_sum, Polynomial.aeval_monomial]
        rfl
      have hpc : ∀ i : Fin q.natDegree, p.coeff i = (c i).1 := by
        intro i
        simp only [p, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ (fun h => hj (Fin.ext h.symm))
        · simp
      have hp0 : p ≠ 0 := by
        intro h0; apply hne; funext i
        exact Subtype.ext (by rw [← hpc i, h0]; simp)
      have hd : p.degree < q.natDegree := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => ?_)
        exact (Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast i.2)
      have := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (R := MvPolynomial τ K) hp0 hp
      rw [← hq, Polynomial.degree_eq_natDegree hqm.ne_zero] at this
      exact absurd (this.trans_lt hd) (lt_irrefl _)
    have := LinearMap.finrank_le_finrank_of_injective (f := L.codRestrict _ hL) (fun x y hxy => hLi (congrArg Subtype.val hxy))
    rw [(growth _).1, finrank_pi_fintype] at this
    simpa [(growth _).2] using this

theorem cramer_smul {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M] [DecidableEq σ] (A : Matrix σ σ B)
    (hA : IsUnit A.det) (v : σ → M) (h : ∀ i, ∑ j, A i j • v j = 0) (k : σ) : v k = 0 := by
  have h1 : ∑ i, A.adjugate k i • ∑ j, A i j • v j = A.det • v k := by
    calc _ = ∑ i, ∑ j, (A.adjugate k i * A i j) • v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
      _ = ∑ j, (A.adjugate * A) k j • v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
      _ = _ := by
          rw [Matrix.adjugate_mul, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Matrix.one_apply_ne hj.symm]
          · simp
  simp only [h, smul_zero, Finset.sum_const_zero] at h1
  exact (hA.smul_eq_zero).mp h1.symm

/-- the ideal of the system is radical when the Jacobian is not zero at each zero -/
theorem rad_of_simple [IsAlgClosed K] [DecidableEq σ] (F : σ → MvPolynomial σ K)
    (hs : ∀ x : σ → K, (∀ t, eval x (F t) = 0) → (Matrix.of fun i j => eval x (pderiv j (F i))).det ≠ 0)
    (f : MvPolynomial σ K) (hf : ∀ x : σ → K, (∀ t, eval x (F t) = 0) → eval x f = 0) :
    f ∈ Ideal.span (Set.range F) := by
  classical
  set I := Ideal.span (Set.range F) with hI
  have hz : ∀ x : σ → K, x ∈ zeroLocus K I ↔ ∀ t, eval x (F t) = 0 := by
    intro x
    constructor
    · intro h t; simpa using h (F t) (Ideal.subset_span ⟨t, rfl⟩)
    · intro h p hp
      have : I ≤ RingHom.ker (eval x) := by
        rw [hI, Ideal.span_le]; rintro _ ⟨t, rfl⟩; exact h t
      simpa using this hp
  let B := MvPolynomial σ K ⧸ I
  let J : Matrix σ σ (MvPolynomial σ K) := Matrix.of fun i j => pderiv j (F i)
  have hu : IsUnit (Ideal.Quotient.mk I J.det) := by
    have htop : I ⊔ Ideal.span {J.det} = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
      have h1 : ∀ t, eval x (F t) = 0 := by
        intro t
        have : F t ∈ vanishingIdeal K {x} := hx ▸ hle (Ideal.mem_sup_left (Ideal.subset_span ⟨t, rfl⟩))
        simpa using (mem_vanishingIdeal_singleton_iff x _).mp this
      have h2 : eval x J.det = 0 := by
        have : J.det ∈ vanishingIdeal K {x} := hx ▸ hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
        simpa using (mem_vanishingIdeal_singleton_iff x _).mp this
      apply hs x h1
      rw [← h2, RingHom.map_det]; rfl
    have h1 : (1 : MvPolynomial σ K) ∈ I ⊔ Ideal.span {J.det} := by rw [htop]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I c) ?_
    rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk I), ← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
  have hΩ : Subsingleton (Ω[B⁄K]) := by
    let D : Derivation K (MvPolynomial σ K) (Ω[B⁄K]) := (KaehlerDifferential.D K B).compAlgebraMap (MvPolynomial σ K)
    have hD : ∀ p, D p = ∑ j, pderiv j p • D (X j) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r => simp [← algebraMap_eq]
      | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
      | mul_X p i hp =>
        rw [Derivation.leibniz, hp]
        have : ∀ j, (pderiv j (p * X i) : MvPolynomial σ K) • D (X j) = (if j = i then p • D (X i) else 0) + (X i : MvPolynomial σ K) • (pderiv j p : MvPolynomial σ K) • D (X j) := by
          intro j
          rw [Derivation.leibniz, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
          congr 1
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, pderiv_X_of_ne (Ne.symm hj)]
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.smul_sum]
    have h0 : ∀ i, ∑ j, Ideal.Quotient.mk I (J i j) • D (X j) = 0 := by
      intro i
      have h1 : D (F i) = 0 := by
        change KaehlerDifferential.D K B (algebraMap _ B (F i)) = 0
        have : algebraMap (MvPolynomial σ K) B (F i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        rw [this, map_zero]
      rw [hD] at h1
      exact h1
    have hX : ∀ j, D (X j) = 0 := by
      intro j
      let JB : Matrix σ σ B := J.map (Ideal.Quotient.mk I)
      have hJB : IsUnit JB.det := by
        have : JB.det = Ideal.Quotient.mk I J.det := by rw [RingHom.map_det]; rfl
        rwa [this]
      exact cramer_smul JB hJB (fun j => D (X j)) h0 j
    have hall : ∀ b : B, KaehlerDifferential.D K B b = 0 := by
      intro b
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
      change D p = 0
      rw [hD]; simp [hX]
    have h6 : (⊤ : Submodule B (Ω[B⁄K])) = ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
      rintro _ ⟨b, rfl⟩; exact hall b
    exact subsingleton_of_forall_eq 0 fun x => (Submodule.mem_bot B).mp (h6 ▸ Submodule.mem_top)
  haveI : Algebra.FormallyUnramified K B := ⟨hΩ⟩
  haveI : Algebra.FiniteType K B := inferInstance
  haveI : IsReduced B := Algebra.FormallyUnramified.isReduced_of_field K B
  have hr : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).mpr inferInstance
  rw [← hr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  intro x hx
  simpa using hf x ((hz x).mp hx)

theorem lower (F : τ → MvPolynomial σ K) (D : ℕ)
    {κ : Type} [Fintype κ] (a : κ → MvPolynomial σ K)
    (h : ∀ n f, f.totalDegree ≤ n → ∃ c : κ → MvPolynomial τ K, (∀ k, D * (c k).totalDegree ≤ n) ∧ f = ∑ k, aeval F (c k) * a k)
    (hD : 0 < D) (Z : Finset (σ → K)) (hZ : ∀ z, z ∈ Z ↔ ∀ t, eval z (F t) = 0) (hne : Z.Nonempty)
    (hrad : ∀ f : MvPolynomial σ K, (∀ z ∈ Z, eval z f = 0) → f ∈ Ideal.span (Set.range F))
    (fin : ∀ f, ∃ c : κ → MvPolynomial τ K, f = ∑ k, aeval F (c k) * a k)
    (finite : letI := (aeval F : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom.toAlgebra
      Module.Finite (MvPolynomial τ K) (MvPolynomial σ K))
    (interp : ∀ z ∈ Z, ∃ f : MvPolynomial σ K, eval z f = 1 ∧ ∀ y ∈ Z, y ≠ z → eval y f = 0)
    (growth : ∀ (k : ℕ), finrank K (restrictTotalDegree σ K k) = (k + Fintype.card σ).choose (Fintype.card σ)
      ∧ finrank K (restrictTotalDegree τ K k) = (k + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ e : ℕ, ∀ k, (D * k + Fintype.card σ).choose (Fintype.card σ) ≤
      Z.card * (k + e + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  letI alg := (aeval F : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom.toAlgebra
  have hmap : ∀ (p : MvPolynomial τ K) (x : MvPolynomial σ K), p • x = aeval F p * x := fun _ _ => rfl
  haveI := finite
  choose g hg using fun z : Z => interp z.1 z.2
  let N : Submodule (MvPolynomial τ K) (MvPolynomial σ K) := Submodule.span _ (Set.range g)
  let I0 : Ideal (MvPolynomial τ K) := RingHom.ker (eval (0 : τ → K))
  have hev : ∀ (z) (_ : z ∈ Z) (p : MvPolynomial τ K), eval z (aeval F p) = eval 0 p := by
    intro z hz p
    have : (eval z).comp (aeval F : MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom = eval (0 : τ → K) := by
      ext t
      · simp
      · simp [(hZ z).mp hz t]
    exact congrArg (fun φ : MvPolynomial τ K →+* K => φ p) this
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I0
    (⊤ : Submodule (MvPolynomial τ K) (MvPolynomial σ K ⧸ N)) Module.Finite.fg_top (by
      rintro x -
      obtain ⟨f, rfl⟩ := N.mkQ_surjective x
      let f' := f - ∑ z : Z, (C (eval z.1 f) : MvPolynomial τ K) • g z
      have h1 : N.mkQ f = N.mkQ f' := by
        rw [map_sub, eq_comm, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
      have h2 : f' ∈ Ideal.span (Set.range F) := by
        refine hrad _ fun y hy => ?_
        simp only [f', map_sub, map_sum, hmap, map_mul]
        rw [Finset.sum_eq_single ⟨y, hy⟩]
        · simp [(hg ⟨y, hy⟩).1]
        · intro z _ hz
          rw [(hg z).2 y hy (fun h => hz (Subtype.ext h.symm)), mul_zero]
        · simp
      obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h2
      rw [h1, ← hc, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      have h3 : c t * F t = (X t : MvPolynomial τ K) • c t := by rw [hmap, aeval_X, mul_comm]
      rw [h3, map_smul]
      exact Submodule.smul_mem_smul (by simp [I0, RingHom.mem_ker]) trivial)
  have hr' : ∀ f : MvPolynomial σ K, aeval F r * f ∈ N := by
    intro f
    have := hr (N.mkQ f) trivial
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have hr0 : aeval F r ≠ 0 := by
    obtain ⟨z, hz⟩ := hne
    intro h0
    have h1 := hev z hz r
    have h2 : eval (0 : τ → K) (r - 1) = 0 := hr1
    rw [h0, map_zero] at h1
    rw [map_sub, ← h1, map_one] at h2
    simp at h2
  have hN : ∀ k, ∃ c : Z → MvPolynomial τ K, aeval F r * a k = ∑ z, aeval F (c z) * g z := by
    intro k
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hr' (a k))
    exact ⟨c, hc.symm⟩
  choose b hb using hN
  let E := Finset.univ.sup fun k => Finset.univ.sup fun z => (b k z).totalDegree
  have hE : ∀ k z, (b k z).totalDegree ≤ E := fun k z =>
    (Finset.le_sup (f := fun z => (b k z).totalDegree) (Finset.mem_univ z)).trans
      (Finset.le_sup (f := fun k => Finset.univ.sup fun z => (b k z).totalDegree) (Finset.mem_univ k))
  refine ⟨E, fun m => ?_⟩
  let L : (Z → restrictTotalDegree τ K (m + E)) →ₗ[K] MvPolynomial σ K :=
    { toFun := fun c => ∑ z, aeval F (c z).1 * g z
      map_add' := by intro c c'; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r c; simp [Finset.smul_sum] }
  let M : restrictTotalDegree σ K (D * m) →ₗ[K] MvPolynomial σ K :=
    (LinearMap.mulLeft K (aeval F r)).comp (Submodule.subtype _)
  have hM : ∀ f, M f ∈ LinearMap.range L := by
    rintro ⟨f, hf⟩
    obtain ⟨c, hc1, hc2⟩ := h (D * m) f ((mem_restrictTotalDegree _ _ _).mp hf)
    refine ⟨fun z => ⟨∑ k, c k * b k z, ?_⟩, ?_⟩
    · rw [mem_restrictTotalDegree]
      refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hE k z))
      exact Nat.le_of_mul_le_mul_left (hc1 k) hD
    · change ∑ z, aeval F (∑ k, c k * b k z) * g z = aeval F r * f
      rw [hc2, Finset.mul_sum]
      have : ∀ k, aeval F r * (aeval F (c k) * a k) = ∑ z, aeval F (c k) * (aeval F (b k z) * g z) := by
        intro k; rw [mul_left_comm, hb, Finset.mul_sum]
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
  have hMi : Function.Injective (M.codRestrict _ hM) := by
    intro x y hxy
    exact Subtype.ext (mul_left_cancel₀ hr0 (congrArg Subtype.val hxy))
  have h1 := LinearMap.finrank_le_finrank_of_injective hMi
  have h2 := LinearMap.finrank_range_le L
  rw [(growth _).1] at h1
  rw [finrank_pi_fintype] at h2
  simpa [(growth _).2] using h1.trans h2

/-- Bezout with simple zeros: the system `T s = X s`, `T` homogeneous of degree `D ≥ 2` with the only common zero 0. -/
theorem bez [IsAlgClosed K] [DecidableEq σ] (T : σ → MvPolynomial σ K) (D : ℕ) (hD : 2 ≤ D)
    (hT : ∀ t, (T t).IsHomogeneous D) (h0 : ∀ x : σ → K, (∀ t, eval x (T t) = 0) → x = 0)
    (hs : ∀ x : σ → K, (∀ t, eval x (T t) = x t) →
      (Matrix.of fun i j => eval x (pderiv j (T i - X i))).det ≠ 0) :
    Set.ncard {x : σ → K | ∀ t, eval x (T t) = x t} = D ^ Fintype.card σ := by
  classical
  set F : σ → MvPolynomial σ K := fun t => T t - X t with hF
  have hz : ∀ x : σ → K, (∀ t, eval x (F t) = 0) ↔ ∀ t, eval x (T t) = x t := by
    intro x; simp [hF, sub_eq_zero]
  obtain ⟨κ, _, a, ha⟩ := filt T (fun t => t) D hD hT h0
  have fin : ∀ f, ∃ c : κ → MvPolynomial σ K, f = ∑ k, aeval F (c k) * a k := fun f => by
    obtain ⟨c, -, hc⟩ := ha _ f le_rfl; exact ⟨c, hc⟩
  have hFd : ∀ t, (F t).totalDegree ≤ D := fun t =>
    (totalDegree_sub _ _).trans (max_le (hT t).totalDegree_le (by rw [totalDegree_X]; omega))
  have hup : ∀ Z : Finset (σ → K), (∀ z ∈ Z, ∀ t, eval z (F t) = 0) → Z.card ≤ D ^ Fintype.card σ := by
    intro Z hZ
    obtain ⟨m, e, h1, h2⟩ := upper F D hFd rfl a fin Z hZ (fun k => ⟨finrank_rtd k, finrank_rtd k⟩)
    refine h1.trans ?_
    have := growth (Fintype.card σ) m 1 D 1 e (fun k => by simpa using h2 k)
    simpa using le_of_growth (Fintype.card σ) m 1 D (e + Fintype.card σ) (by simpa using this)
  have hfin : {x : σ → K | ∀ t, eval x (T t) = x t}.Finite := by
    by_contra hinf
    obtain ⟨Z, hZ, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (D ^ Fintype.card σ + 1)
    have := hup Z fun z hz' => (hz z).mpr (hZ hz')
    omega
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set Z := hfin.toFinset with hZdef
  have hZ : ∀ z, z ∈ Z ↔ ∀ t, eval z (F t) = 0 := fun z => by rw [hz, hZdef, Set.Finite.mem_toFinset]; rfl
  refine le_antisymm (hup Z fun z h => (hZ z).mp h) ?_
  have h00 : (0 : σ → K) ∈ Z := by
    rw [hZ, hz]; intro t
    have h1 : eval (0 : σ → K) (T t) = 0 := by
      have h2 : (eval (0 : σ → K)) = constantCoeff := by ext <;> simp
      rw [h2, constantCoeff_eq]
      exact (hT t).coeff_eq_zero (by simp; omega)
    simpa using h1
  obtain ⟨e, he⟩ := lower F D a ha (by omega) Z hZ ⟨0, h00⟩
    (fun f hf => rad_of_simple F (fun x hx => hs x ((hz x).mp hx)) f fun x hx => hf x ((hZ x).mpr hx))
    fin (finite_of_filt (aeval F) a fin) (interp Z) (fun k => ⟨finrank_rtd k, finrank_rtd k⟩)
  have h1 := growth (Fintype.card σ) 1 Z.card 1 D e (fun k => by simpa using he k)
  refine (le_of_growth (Fintype.card σ) (D ^ Fintype.card σ) Z.card 1 (1 + e + Fintype.card σ) fun m => ?_).trans (by simp)
  have h2 := h1 (m + 1)
  calc D ^ Fintype.card σ * (m + 1) ^ Fintype.card σ = (D * (m + 1)) ^ Fintype.card σ := (mul_pow _ _ _).symm
    _ ≤ (D * (m + 1) + 1) ^ Fintype.card σ := Nat.pow_le_pow_left (by omega) _
    _ ≤ Z.card * (m + 1 + (e + Fintype.card σ)) ^ Fintype.card σ := by simpa using h2
    _ = _ := by ring_nf

theorem pderiv_aeval (P : σ → MvPolynomial τ K) (i : τ) (f : MvPolynomial σ K) :
    pderiv i (aeval P f) = ∑ t, aeval P (pderiv t f) * pderiv i (P t) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have : ∀ t, aeval P (pderiv t (p * X s)) * pderiv i (P t) =
        (if t = s then aeval P p * pderiv i (P s) else 0) + P s * (aeval P (pderiv t p) * pderiv i (P t)) := by
      intro t
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases ht : t = s
      · subst ht; simp; ring
      · simp [ht, pderiv_X_of_ne (Ne.symm ht)]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem lin_sum {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (f : (ι → K) →ₗ[K] M) (x : ι → K) :
    f x = ∑ i, x i • f (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]; congr 1; ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- the same count on each stable subspace -/
theorem bez_sub [IsAlgClosed K] (T : σ → MvPolynomial σ K) (D : ℕ) (hD : 2 ≤ D)
    (hT : ∀ t, (T t).IsHomogeneous D) (h0 : ∀ x : σ → K, (∀ t, eval x (T t) = 0) → x = 0)
    (hs : ∀ x : σ → K, (∀ t, eval x (T t) = x t) → ∀ x' : σ → K,
      (∀ t, ∑ j, eval x (pderiv j (T t)) * x' j = x' t) → x' = 0)
    (E : Submodule K (σ → K)) (hE : ∀ x ∈ E, (fun t => eval x (T t)) ∈ E) :
    Set.ncard {x : σ → K | x ∈ E ∧ ∀ t, eval x (T t) = x t} = D ^ finrank K E := by
  classical
  let b := Module.finBasis K E
  obtain ⟨π, hπ⟩ := E.subtype.exists_leftInverse_of_injective (by simp)
  have hπ' : ∀ x : E, π x.1 = x := fun x => LinearMap.congr_fun hπ x
  let ι : (Fin (finrank K E) → K) →ₗ[K] (σ → K) := E.subtype.comp b.equivFun.symm.toLinearMap
  let l : (σ → K) →ₗ[K] (Fin (finrank K E) → K) := b.equivFun.toLinearMap.comp π
  have hl : ∀ y, l (ι y) = y := fun y => by
    change b.equivFun (π (b.equivFun.symm y).1) = y
    rw [hπ', LinearEquiv.apply_symm_apply]
  have hιE : ∀ y, ι y ∈ E := fun y => (b.equivFun.symm y).2
  have hl' : ∀ x ∈ E, ι (l x) = x := fun x hx => by
    have := hπ' ⟨x, hx⟩
    simp only [l, ι, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val this
  let P : σ → MvPolynomial (Fin (finrank K E)) K := fun s => ∑ i, C (ι (Pi.single i 1) s) * X i
  have hP : ∀ y s, eval y (P s) = ι y s := by
    intro y s
    rw [lin_sum ι y]
    simp only [P, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hPh : ∀ s, (P s).IsHomogeneous 1 := fun s => IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K i)
  have hPd : ∀ s i, pderiv i (P s) = C (ι (Pi.single i 1) s) := by
    intro s i
    simp only [P, map_sum, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [pderiv_X_of_ne hj]
    · simp
  let TE : Fin (finrank K E) → MvPolynomial (Fin (finrank K E)) K :=
    fun j => ∑ s, C (l (Pi.single s 1) j) * aeval P (T s)
  have hlsum : ∀ (x : σ → K) j, ∑ s, l (Pi.single s 1) j * x s = l x j := by
    intro x j
    rw [lin_sum l x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hev : ∀ y (f : MvPolynomial σ K), eval y (aeval P f) = eval (ι y) f := by
    intro y f
    have : (eval y).comp (aeval P : MvPolynomial σ K →ₐ[K] _).toRingHom = eval (ι y) := by
      ext s
      · simp
      · simp [hP]
    exact congrArg (fun φ : MvPolynomial σ K →+* K => φ f) this
  have hTE : ∀ y j, eval y (TE j) = l (fun t => eval (ι y) (T t)) j := by
    intro y j
    rw [← hlsum]; simp only [TE, map_sum, map_mul, eval_C, hev]
  have hTι : ∀ y, ι (fun j => eval y (TE j)) = fun t => eval (ι y) (T t) := by
    intro y; simp only [hTE]; exact hl' _ (hE _ (hιE y))
  have key := bez TE D hD (fun j => IsHomogeneous.sum _ _ _ fun s _ => by
      simpa using (isHomogeneous_C _ _).mul ((hT s).aeval P hPh)) (fun y hy => by
      have h1 := hTι y
      rw [show (fun j => eval y (TE j)) = 0 from funext hy, map_zero] at h1
      have := h0 (ι y) fun t => (congrFun h1 t).symm
      rw [← hl y, this, map_zero]) (fun y hy => by
      have h1 : (fun j => eval y (TE j)) = y := funext hy
      have h2 := hTι y; rw [h1] at h2
      intro hdet
      obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      apply hu
      have hpoly : ∀ t, aeval P (T t) = ∑ j, C (ι (Pi.single j 1) t) * TE j := by
        haveI := IsAlgClosed.instInfinite (K := K)
        intro t
        refine MvPolynomial.funext fun z => ?_
        rw [hev, ← congrFun (hTι z) t, lin_sum ι]
        simp only [map_sum, map_mul, eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h4 : ∀ j, ∑ i, eval y (pderiv i (TE j)) * u i = u j := by
        intro j
        have h5 := congrFun hu0 j
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sub, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, sub_eq_zero] at h5
        rw [h5, Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [pderiv_X_of_ne hi.symm]
        · simp
      have h6 : ι u = 0 := by
        refine hs (ι y) (fun t => (congrFun h2 t).symm) (ι u) fun t => ?_
        have h7 : ∀ i, ∑ s, eval (ι y) (pderiv s (T t)) * ι (Pi.single i 1) s =
            ∑ j, ι (Pi.single j 1) t * eval y (pderiv i (TE j)) := by
          intro i
          have h8 := congrArg (fun q => eval y (pderiv i q)) (hpoly t)
          simp only [pderiv_aeval, map_sum, map_mul, hev, hPd, eval_C, pderiv_C_mul] at h8
          exact h8
        have h9 : ∀ s, ι u s = ∑ i, u i * ι (Pi.single i 1) s := fun s => by
          rw [lin_sum ι u]; simp
        simp only [h9, Finset.mul_sum]
        rw [Finset.sum_comm]
        calc _ = ∑ i, u i * ∑ s, eval (ι y) (pderiv s (T t)) * ι (Pi.single i 1) s := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ j, (∑ i, eval y (pderiv i (TE j)) * u i) * ι (Pi.single j 1) t := by
              simp only [h7, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by simp only [h4]
      rw [← hl u, h6, map_zero])
  rw [Fintype.card_fin] at key
  rw [← key]
  refine Set.ncard_congr (fun x _ => l x) ?_ ?_ ?_
  · rintro x ⟨hx, h⟩ j
    rw [hTE, hl' x hx]; rw [show (fun t => eval x (T t)) = x from funext h]
  · rintro x y ⟨hx, _⟩ ⟨hy, _⟩ h; rw [← hl' x hx, ← hl' y hy, h]
  · intro y hy
    refine ⟨ι y, ⟨hιE y, fun t => ?_⟩, hl y⟩
    have := hTι y
    rw [show (fun j => eval y (TE j)) = y from funext hy] at this
    exact (congrFun this t).symm

end NCBez

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- order at least `M` at the origin -/
noncomputable abbrev O (σ : Type) (M : ℕ) : Ideal (MvPolynomial σ ℂ) := idealOfVars σ ℂ ^ M

/-- linear substitution -/
noncomputable def sub (A : Matrix σ σ ℂ) (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  aeval (fun i => ∑ j, C (A i j) * X j) f

/-- translation -/
noncomputable def tr (y : σ → ℂ) (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ := aeval (fun i => X i + C (y i)) f

theorem eval_sub (A : Matrix σ σ ℂ) (f : MvPolynomial σ ℂ) (x : σ → ℂ) : eval x (sub A f) = eval (A *ᵥ x) f := by
  have : (eval x).comp (aeval (fun i => ∑ j, C (A i j) * X j) : MvPolynomial σ ℂ →ₐ[ℂ] _).toRingHom = eval (A *ᵥ x) := by
    ext s <;> simp [mulVec, dotProduct]
  exact congrArg (fun φ : MvPolynomial σ ℂ →+* ℂ => φ f) this

theorem eval_tr (y : σ → ℂ) (f : MvPolynomial σ ℂ) (x : σ → ℂ) : eval x (tr y f) = eval (x + y) f := by
  have : (eval x).comp (aeval (fun i => X i + C (y i)) : MvPolynomial σ ℂ →ₐ[ℂ] _).toRingHom = eval (x + y) := by
    ext s <;> simp
  exact congrArg (fun φ : MvPolynomial σ ℂ →+* ℂ => φ f) this

theorem eval_aeval {τ : Type} (P : τ → MvPolynomial σ ℂ) (φ : MvPolynomial τ ℂ) (x : σ → ℂ) :
    eval x (aeval P φ) = eval (fun j => eval x (P j)) φ := by
  have : (eval x).comp (aeval P : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom = eval (fun j => eval x (P j)) := by
    ext s <;> simp
  exact congrArg (fun φ' : MvPolynomial τ ℂ →+* ℂ => φ' φ) this

theorem pext {f g : MvPolynomial σ ℂ} (h : ∀ x, eval x f = eval x g) : f = g := MvPolynomial.funext h

theorem sub_mul' (A : Matrix σ σ ℂ) (f g : MvPolynomial σ ℂ) : sub A (f * g) = sub A f * sub A g := map_mul _ _ _

theorem tr_mul (y : σ → ℂ) (f g : MvPolynomial σ ℂ) : tr y (f * g) = tr y f * tr y g := map_mul _ _ _

theorem pderiv_tr (y : σ → ℂ) (f : MvPolynomial σ ℂ) (s : σ) : pderiv s (tr y f) = tr y (pderiv s f) := by
  simp only [tr, NCBez.pderiv_aeval]
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hj; simp [pderiv_X_of_ne hj]
  · simp

theorem mem_O_one (f : MvPolynomial σ ℂ) : f ∈ idealOfVars σ ℂ ↔ eval 0 f = 0 := by
  have := mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at this
  rw [this, eval_zero, constantCoeff_eq]
  constructor
  · intro h; exact h 0 (by simp)
  · intro h x hx
    have : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (Nat.lt_one_iff.mp hx)
    rw [this, h]

theorem pow_mem_O {f : MvPolynomial σ ℂ} (h : eval 0 f = 0) (M : ℕ) : f ^ M ∈ O σ M :=
  Ideal.pow_mem_pow ((mem_O_one f).mpr h) M

theorem pderiv_mem_O (f : MvPolynomial σ ℂ) (M : ℕ) (hf : f ∈ O σ (M + 1)) (s : σ) : pderiv s f ∈ O σ M := by
  have h1 : ∀ (I : Ideal (MvPolynomial σ ℂ)) (N : ℕ) (f), f ∈ I ^ (N + 1) → pderiv s f ∈ I ^ N := by
    intro I N
    induction N with
    | zero => intro f _; simp
    | succ N ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        rw [mul_comm, pow_succ]; exact Ideal.mul_mem_mul (ih a ha) hb
      · intro a b ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
  exact h1 _ M f hf

theorem unit_mod_O {u Δ : MvPolynomial σ ℂ} {N : ℕ} (hu : eval 0 u ≠ 0) (h : Δ * u ∈ O σ N) : Δ ∈ O σ N := by
  have h1 : (1 - C (eval 0 u)⁻¹ * u) ^ N ∈ O σ N := pow_mem_O (by rw [map_sub, map_one, map_mul, eval_C, inv_mul_cancel₀ hu, sub_self]) N
  obtain ⟨b, hb⟩ : ∃ b, (1 - C (eval 0 u)⁻¹ * u) ^ N = 1 - b * u := by
    have : (1 - (1 - C (eval 0 u)⁻¹ * u)) ∣ 1 ^ N - (1 - C (eval 0 u)⁻¹ * u) ^ N := sub_dvd_pow_sub_pow _ _ _
    obtain ⟨q, hq⟩ := this
    refine ⟨C (eval 0 u)⁻¹ * q, ?_⟩
    rw [one_pow] at hq
    linear_combination -hq
  have h2 : Δ = b * (Δ * u) + Δ * (1 - C (eval 0 u)⁻¹ * u) ^ N := by rw [hb]; ring
  rw [h2]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ h1)

theorem not_mem_O_of_ne_zero {Δ : MvPolynomial σ ℂ} (h : Δ ≠ 0) : ∃ N, Δ ∉ O σ N := by
  obtain ⟨m, hm⟩ := ne_zero_iff.mp h
  refine ⟨m.degree + 1, fun h1 => hm ?_⟩
  exact (mem_pow_idealOfVars_iff' _ _).mp h1 m (Nat.lt_succ_self _)

structure Dat (σ : Type) [Fintype σ] [DecidableEq σ] (W : Type) [Group W] [Fintype W] where
  ρ : W →* Matrix σ σ ℝ
  orth : ∀ w, (ρ w)ᵀ * ρ w = 1
  inj : Function.Injective ρ
  p : σ → MvPolynomial σ ℂ
  d : σ → ℕ
  one : σ
  last : σ
  h : ℕ
  hom : ∀ j, (p j).IsHomogeneous (d j)
  inv : ∀ w x j, eval ((ρ w).map (algebraMap ℝ ℂ) *ᵥ x) (p j) = eval x (p j)
  gen : ∀ f : MvPolynomial σ ℂ, (∀ w x, eval ((ρ w).map (algebraMap ℝ ℂ) *ᵥ x) f = eval x f) → ∃ q : MvPolynomial σ ℂ, f = aeval p q
  p_one : ∀ x, eval x (p one) = (x ⬝ᵥ x) / 2
  d_ge : ∀ j, 2 ≤ d j
  d_last : d last = h
  d_lt : ∀ j, j ≠ last → d j < h
  d_sum : 2 * ∑ j, d j = Fintype.card σ * (h + 2)
  c : W
  v : σ → ℂ
  cv : (ρ c).map (algebraMap ℝ ℂ) *ᵥ v = Complex.exp (2 * Real.pi * Complex.I / h) • v
  v_reg : ∀ w, (ρ w).map (algebraMap ℝ ℂ) *ᵥ v = v → w = 1
  c_mult : ∀ x, (ρ c).map (algebraMap ℝ ℂ) *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / h) • x → ∃ a : ℂ, x = a • v
  c_fix : ∀ x, (ρ c).map (algebraMap ℝ ℂ) *ᵥ x = x → x = 0
  c_ord : orderOf c = h
  stab : ∀ (y : σ → ℂ) (g : W), (ρ g).map (algebraMap ℝ ℂ) *ᵥ y = y →
    g ∈ Subgroup.closure {s : W | (ρ s).map (algebraMap ℝ ℂ) *ᵥ y = y ∧
      ∃ α : σ → ℝ, α ≠ 0 ∧ ∀ x, ρ s *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α}

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

noncomputable def R (w : W) : Matrix σ σ ℂ := (D.ρ w).map (algebraMap ℝ ℂ)

theorem R_mul (w u : W) : D.R (w * u) = D.R w * D.R u := by
  change (algebraMap ℝ ℂ).mapMatrix (D.ρ (w * u)) = _
  rw [map_mul, map_mul]; rfl

theorem R_one : D.R 1 = 1 := by simp [R]

theorem R_orth (w : W) : (D.R w)ᵀ * D.R w = 1 := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (D.orth w)
  rw [map_mul, map_one] at this
  exact this

theorem R_inv (w : W) : D.R w⁻¹ = (D.R w)ᵀ := by
  have h1 : D.R w * D.R w⁻¹ = 1 := by rw [← R_mul, mul_inv_cancel, R_one]
  calc D.R w⁻¹ = ((D.R w)ᵀ * D.R w) * D.R w⁻¹ := by rw [R_orth, one_mul]
    _ = _ := by rw [mul_assoc, h1, mul_one]

noncomputable def act (w : W) : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) := (D.R w).mulVecLin

theorem act_apply (w : W) (x : σ → ℂ) : D.act w x = D.R w *ᵥ x := rfl

theorem act_mul (w u : W) (x : σ → ℂ) : D.act (w * u) x = D.act w (D.act u x) := by
  simp [act_apply, R_mul, mulVec_mulVec]

theorem act_one (x : σ → ℂ) : D.act 1 x = x := by simp [act_apply, R_one]

theorem act_inv_act (w : W) (x : σ → ℂ) : D.act w⁻¹ (D.act w x) = x := by rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (w : W) (x : σ → ℂ) : D.act w (D.act w⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

theorem dot_act (w : W) (x y : σ → ℂ) : D.act w x ⬝ᵥ D.act w y = x ⬝ᵥ y := by
  rw [act_apply, act_apply, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, R_orth, one_mulVec]

theorem act_injective (w : W) : Function.Injective (D.act w) := fun x y h => by
  rw [← D.act_inv_act w x, h, act_inv_act]

/-- the quotient map `V → V/W = C^n` -/
noncomputable def P (x : σ → ℂ) : σ → ℂ := fun j => eval x (D.p j)

theorem P_act (w : W) (x : σ → ℂ) : D.P (D.act w x) = D.P x := funext fun j => D.inv w x j

noncomputable def grad (f : MvPolynomial σ ℂ) (x : σ → ℂ) : σ → ℂ := fun s => eval x (pderiv s f)

noncomputable def J (x : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun j s => eval x (pderiv s (D.p j))

theorem grad_sub (A : Matrix σ σ ℂ) (f : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (sub A f) x = Aᵀ *ᵥ grad f (A *ᵥ x) := by
  funext s
  have h : ∀ i, pderiv s (∑ j, C (A i j) * X j : MvPolynomial σ ℂ) = C (A i s) := by
    intro i
    rw [map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  simp only [grad, sub, NCBez.pderiv_aeval, map_sum, map_mul, h, eval_C, mulVec, dotProduct, transpose_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]; congr 1
  exact eval_sub A _ x

theorem grad_inv (f : MvPolynomial σ ℂ) (w : W) (hf : ∀ x, eval (D.act w x) f = eval x f) (x : σ → ℂ) :
    grad f (D.act w x) = D.act w (grad f x) := by
  have h1 : sub (D.R w) f = f := pext fun x => by rw [eval_sub]; exact hf x
  have h2 := grad_sub (D.R w) f x
  rw [h1] at h2
  rw [h2, ← R_inv]
  exact (D.act_act_inv w _).symm

theorem grad_comp (φ : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (aeval D.p φ) x = (D.J x)ᵀ *ᵥ grad φ (D.P x) := by
  funext s
  simp only [grad, NCBez.pderiv_aeval, map_sum, map_mul, mulVec, dotProduct, transpose_apply, eval_aeval]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- approximation of a function that is invariant under the stabilizer of `y` by an invariant of `W` -/
theorem loc1 (y : σ → ℂ) (M : ℕ) (f : MvPolynomial σ ℂ)
    (hf : ∀ w, D.act w y = y → ∀ x, eval (D.act w x) f = eval x f) :
    ∃ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) - f ∈ O σ M := by
  classical
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y) y
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y⟩)
  let χ : MvPolynomial σ ℂ := 1 - (1 - g ^ M) ^ M
  let f' := χ * tr (-y) f
  let F := ∑ w : W, sub (D.R w) f'
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u x
    simp only [F, map_sum, eval_sub]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, R_mul, mulVec_mulVec]; rfl)
  let S := Finset.univ.filter fun w : W => D.act w y = y
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have h1 : ∀ w, tr y (sub (D.R w) f') - (if D.act w y = y then f else 0) ∈ O σ M := by
    intro w
    have h2 : tr y (sub (D.R w) f') = tr y (sub (D.R w) χ) * sub (D.R w) (tr (D.act w y - y) f) := by
      refine pext fun x => ?_
      simp only [f', map_mul, eval_tr, eval_sub, mulVec_add, act_apply]
      congr 2; ext i; simp; ring
    rw [h2]
    split_ifs with hw
    · have h3 : sub (D.R w) (tr (D.act w y - y) f) = f := by
        refine pext fun x => ?_
        rw [eval_sub, eval_tr, hw, sub_self, add_zero]; exact hf w hw x
      have h4 : tr y (sub (D.R w) χ) = 1 - (tr y (sub (D.R w) (1 - g ^ M))) ^ M := by
        simp only [χ, tr, sub, map_sub, map_one, map_pow]
      rw [h3, h4]
      have h5 : (tr y (sub (D.R w) (1 - g ^ M))) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply, hw]; simp [hg1]
      have := Ideal.mul_mem_left _ (-f) h5
      convert this using 1; ring
    · have h4 : tr y (sub (D.R w) g) ^ M ∣ tr y (sub (D.R w) χ) := by
        have : g ^ M ∣ χ := by
          have := sub_dvd_pow_sub_pow (1 : MvPolynomial σ ℂ) (1 - g ^ M) M
          simpa [χ] using this
        obtain ⟨q, hq⟩ := this
        exact ⟨tr y (sub (D.R w) q), by rw [hq, sub_mul', tr_mul]; simp only [tr, sub, map_pow]⟩
      have h5 : (tr y (sub (D.R w) g)) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply]
        exact hg0 _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩) hw
      obtain ⟨q, hq⟩ := h4
      rw [sub_zero, hq, mul_assoc]
      exact Ideal.mul_mem_right _ _ h5
  refine ⟨C (S.card : ℂ)⁻¹ * φ, ?_⟩
  have h6 : tr y (aeval D.p (C (S.card : ℂ)⁻¹ * φ)) - f =
      C (S.card : ℂ)⁻¹ * ∑ w, (tr y (sub (D.R w) f') - (if D.act w y = y then f else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, map_mul, ← hφ, tr_mul, mul_sub]
    congr 1
    · simp only [F, tr, map_sum, aeval_C, algebraMap_eq]
    · have : (C (S.card : ℂ)⁻¹ : MvPolynomial σ ℂ) * C (S.card : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hS, C_1]
      rw [nsmul_eq_mul, ← mul_assoc]
      have h7 : ((S.card : ℕ) : MvPolynomial σ ℂ) = C (S.card : ℂ) := by simp
      change f = C (S.card : ℂ)⁻¹ * ((S.card : ℕ) : MvPolynomial σ ℂ) * f
      rw [h7, this, one_mul]
  rw [h6]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => h1 w)

/-- the gradients at `y` of the invariants span the fixed space of the stabilizer -/
theorem grad_span (y u : σ → ℂ) (hu : ∀ w, D.act w y = y → D.act w u = u) : ∃ a : σ → ℂ, (D.J y)ᵀ *ᵥ a = u := by
  obtain ⟨φ, hφ⟩ := D.loc1 y 2 (∑ i, C (u i) * X i) (by
    intro w hw x
    have : ∀ x : σ → ℂ, eval x (∑ i, C (u i) * X i) = u ⬝ᵥ x := fun x => by simp [dotProduct]
    rw [this, this, ← D.dot_act w u x, hu w hw])
  refine ⟨grad φ (D.P y), ?_⟩
  rw [← grad_comp]
  funext s
  have h1 := pderiv_mem_O _ 1 hφ s
  rw [O, pow_one, mem_O_one, map_sub, map_sub] at h1
  have h2 : eval 0 (pderiv s (∑ i, C (u i) * X i : MvPolynomial σ ℂ)) = u s := by
    rw [map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  have h3 : eval 0 (pderiv s (tr y (aeval D.p φ))) = grad (aeval D.p φ) y s := by
    rw [pderiv_tr, eval_tr, zero_add]; rfl
  rw [h2, h3, sub_eq_zero] at h1
  exact h1

theorem grad_fixed (y : σ → ℂ) (a : σ → ℂ) (w : W) (hw : D.act w y = y) : D.act w ((D.J y)ᵀ *ᵥ a) = (D.J y)ᵀ *ᵥ a := by
  have h := D.grad_comp (∑ i, C (a i) * X i) y
  have h1 : grad (∑ i, C (a i) * X i) (D.P y) = a := by
    funext s
    rw [grad, map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  rw [h1] at h
  rw [← h, ← D.grad_inv _ w, hw]
  intro x
  rw [eval_aeval, eval_aeval]; exact congrArg (fun z => eval z _) (D.P_act w x)

theorem det_J_ne_zero (y : σ → ℂ) (hy : ∀ w, D.act w y = y → w = 1) : (D.J y).det ≠ 0 := by
  intro h0
  rw [← det_transpose] at h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨a, ha⟩ := D.grad_span y (star u) (fun w hw => by rw [hy w hw, act_one])
  have : u ⬝ᵥ star u = 0 := by rw [← ha, dotProduct_mulVec, hu0, zero_dotProduct]
  exact hu (dotProduct_self_star_eq_zero.mp this)

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

noncomputable def detJ : MvPolynomial σ ℂ := (Matrix.of fun j s => pderiv s (D.p j)).det

theorem eval_detJ (x : σ → ℂ) : eval x D.detJ = (D.J x).det := by rw [detJ, RingHom.map_det]; rfl

theorem grad_tr (y : σ → ℂ) (f : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (tr y f) x = grad f (x + y) := by
  funext s; simp only [grad, pderiv_tr, eval_tr]

theorem loc2 (y : σ → ℂ) : ∃ N, ∀ M, N ≤ M → ∀ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) ∈ O σ M → grad φ (D.P y) = 0 := by
  have h1 : tr y D.detJ ≠ 0 := by
    intro h
    have := congrArg (eval (D.v - y)) h
    rw [eval_tr, sub_add_cancel, eval_detJ, map_zero] at this
    exact D.det_J_ne_zero D.v D.v_reg this
  obtain ⟨N, hN⟩ := not_mem_O_of_ne_zero h1
  refine ⟨N + 1, fun M hM φ hφ => funext fun j => by_contra fun hj => hN ?_⟩
  have hφ' : tr y (aeval D.p φ) ∈ O σ (N + 1) := Ideal.pow_le_pow_right hM hφ
  refine unit_mod_O (u := tr y (aeval D.p (pderiv j φ))) ?_ ?_
  · rw [eval_tr, zero_add, eval_aeval]; exact hj
  · let A : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun j s => pderiv s (D.p j)
    have h2 : D.detJ * aeval D.p (pderiv j φ) = ∑ s, A.adjugate s j * pderiv s (aeval D.p φ) := by
      have h3 : ∀ k, ∑ s, A.adjugate s j * A k s = if k = j then A.det else 0 := by
        intro k
        have := congrFun (congrFun A.mul_adjugate k) j
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
        rw [← Finset.sum_congr rfl fun s _ => mul_comm (A k s) (A.adjugate s j), this]
        split_ifs <;> simp
      simp only [NCBez.pderiv_aeval, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ s, A.adjugate s j * (aeval D.p (pderiv k φ) * pderiv s (D.p k)) =
          (if k = j then D.detJ * aeval D.p (pderiv j φ) else 0) := by
        intro k
        calc _ = aeval D.p (pderiv k φ) * ∑ s, A.adjugate s j * A k s := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [A, of_apply]; ring
          _ = _ := by
              rw [h3]; split_ifs with hk
              · subst hk; rw [mul_comm]; rfl
              · simp
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← tr_mul, h2, tr, map_sum]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [map_mul]
    refine Ideal.mul_mem_left _ _ ?_
    have := pderiv_mem_O _ N hφ' s
    rwa [pderiv_tr] at this

theorem integral (x : MvPolynomial σ ℂ) : (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom.IsIntegralElem x := by
  classical
  let Q : Polynomial (MvPolynomial σ ℂ) := ∏ w : W, (Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _
  have hss : ∀ u w, sub (D.R u) (sub (D.R w) x) = sub (D.R (w * u)) x := by
    intro u w; refine pext fun z => ?_
    rw [eval_sub, eval_sub, eval_sub, R_mul, mulVec_mulVec]
  have hg : ∀ u, ∃ g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ, ∀ f, g f = sub (D.R u) f := fun u =>
    ⟨(aeval (fun i => ∑ j, C (D.R u i j) * X j) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom, fun _ => rfl⟩
  have hQi : ∀ u (g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ), (∀ f, g f = sub (D.R u) f) → Q.map g = Q := by
    intro u g hg
    have key : ∀ w, (Polynomial.X - Polynomial.C (sub (D.R w) x)).map g = Polynomial.X - Polynomial.C (sub (D.R (w * u)) x) := by
      intro w
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hg, hss]
    simp only [Q, Polynomial.map_prod, key]
    exact Equiv.prod_comp (Equiv.mulRight u) (fun w => Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hl : Q ∈ Polynomial.lifts (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨q, hq⟩ := D.gen (Q.coeff n) (by
      intro u z
      obtain ⟨g, hg⟩ := hg u
      have h1 := congrArg (fun q => Polynomial.coeff q n) (hQi u g hg)
      simp only [Polynomial.coeff_map, hg] at h1
      rw [show (D.ρ u).map (algebraMap ℝ ℂ) = D.R u from rfl, ← eval_sub, h1])
    exact ⟨q, hq.symm⟩
  obtain ⟨q, hq1, -, hq2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQm
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
  have : sub (D.R 1) x = x := pext fun z => by rw [eval_sub, R_one, one_mulVec]
  simp [this]

theorem aeval_inj : Function.Injective (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range D.p)) (MvPolynomial σ ℂ) := by
    refine ⟨fun x => ?_⟩
    have hr : ∀ p : MvPolynomial σ ℂ, aeval D.p p ∈ Algebra.adjoin ℂ (Set.range D.p) := fun p => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    let ψ : MvPolynomial σ ℂ →+* Algebra.adjoin ℂ (Set.range D.p) := ((aeval D.p).codRestrict _ hr).toRingHom
    obtain ⟨q, hq, h0⟩ := D.integral x
    have : IsIntegral (Algebra.adjoin ℂ (Set.range D.p)) x := by
      refine ⟨q.map ψ, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact h0
    exact this.isAlgebraic
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ D.p (by
    rw [MvPolynomial.trdeg_of_isDomain]; simp)
  exact this.1

theorem P_surj : Function.Surjective D.P := by
  intro q
  let f := (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
  have hI : (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)).IsMaximal := inferInstance
  have hf : f.IsIntegral := D.integral
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) := ⟨fun x => hf x⟩
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial σ ℂ)
    (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) (by
      intro x hx
      have : x = 0 := D.aeval_inj (by rw [map_zero]; exact hx)
      rw [this]; exact Ideal.zero_mem _)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, funext fun j => ?_⟩
  have h1 : (X j - C (q j) : MvPolynomial σ ℂ) ∈ (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) :=
    (mem_vanishingIdeal_singleton_iff q _).mpr (by simp)
  rw [← hMc] at h1
  have h2 : f (X j - C (q j)) ∈ M := h1
  rw [hx, mem_vanishingIdeal_singleton_iff] at h2
  have h3 : f (X j - C (q j)) = D.p j - C (q j) := by simp [f, algebraMap_eq]
  rw [h3] at h2
  simpa [sub_eq_zero, P] using h2

theorem orbit {x x' : σ → ℂ} (h : D.P x = D.P x') : ∃ w, D.act w x = x' := by
  classical
  by_contra hne
  push Not at hne
  let Z := (Finset.univ.image fun w => D.act w x) ∪ (Finset.univ.image fun w => D.act w x')
  obtain ⟨f, hf⟩ := NCBez.interp' Z (fun z => if z ∈ Finset.univ.image (fun w => D.act w x) then (1 : ℂ) else 0)
  let F := ∏ w : W, sub (D.R w) f
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u z
    simp only [F, map_prod, eval_sub]
    refine Fintype.prod_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, R_mul, mulVec_mulVec]; rfl)
  have h1 : eval x F = 1 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_one fun w _ => ?_
    have hm : D.act w x ∈ Finset.univ.image (fun w => D.act w x) := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    rw [← act_apply, hf _ (Finset.mem_union_left _ hm)]; simp only [hm, if_true]
  have h2 : eval x' F = 0 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [← act_apply]
    have hm : D.act 1 x' ∉ Finset.univ.image (fun w => D.act w x) := by
      rw [D.act_one]; intro hm
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hm
      exact hne w hw
    rw [hf _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))]; simp only [hm, if_false]
  rw [hφ, eval_aeval] at h1 h2
  have h3 : (fun j => eval x (D.p j)) = fun j => eval x' (D.p j) := h
  rw [h3, h2] at h1
  exact zero_ne_one h1

/-- the matrix `B(p)` -/
theorem exists_Bp : ∃ Bp : σ → σ → MvPolynomial σ ℂ, ∀ i j, ∑ s, pderiv s (D.p i) * pderiv s (D.p j) = aeval D.p (Bp i j) := by
  have : ∀ i j, ∃ q : MvPolynomial σ ℂ, ∑ s, pderiv s (D.p i) * pderiv s (D.p j) = aeval D.p q := by
    intro i j
    refine D.gen _ fun w x => ?_
    have h : ∀ x, eval x (∑ s, pderiv s (D.p i) * pderiv s (D.p j)) = grad (D.p i) x ⬝ᵥ grad (D.p j) x := by
      intro x; simp [grad, dotProduct]
    have h1 := D.grad_inv (D.p i) w (fun x => D.inv w x i) x
    have h2 := D.grad_inv (D.p j) w (fun x => D.inv w x j) x
    rw [h, h]
    change grad (D.p i) (D.act w x) ⬝ᵥ grad (D.p j) (D.act w x) = _
    rw [h1, h2, D.dot_act]
  choose q hq using this
  exact ⟨q, hq⟩

noncomputable def Bp : σ → σ → MvPolynomial σ ℂ := D.exists_Bp.choose

noncomputable def B (z : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun i j => eval z (D.Bp i j)

theorem B_P (x : σ → ℂ) : D.B (D.P x) = D.J x * (D.J x)ᵀ := by
  ext i j
  have := congrArg (eval x) (D.exists_Bp.choose_spec i j)
  rw [eval_aeval] at this
  change eval (D.P x) (D.exists_Bp.choose i j) = _
  rw [← show eval x (∑ s, pderiv s (D.p i) * pderiv s (D.p j)) = eval (D.P x) (D.exists_Bp.choose i j) from this]
  simp [Matrix.mul_apply, J]

theorem B_symm (z : σ → ℂ) : (D.B z)ᵀ = D.B z := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [B_P, transpose_mul, transpose_transpose]

/-- weighted scaling -/
noncomputable def sc (t : ℂ) (z : σ → ℂ) : σ → ℂ := fun j => t ^ D.d j * z j

theorem hom_eval {f : MvPolynomial σ ℂ} {n : ℕ} (hf : f.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) :
    eval (t • x) f = t ^ n * eval x f := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hf (mem_support_iff.mp hm)
  rw [show Finsupp.weight (1 : σ → ℕ) m = m.degree by rw [Finsupp.degree_eq_weight_one]; rfl, Finsupp.degree_eq_sum] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]; ring

theorem P_smul (t : ℂ) (x : σ → ℂ) : D.P (t • x) = D.sc t (D.P x) := funext fun j => hom_eval (D.hom j) t x

theorem J_smul (t : ℂ) (x : σ → ℂ) (j s : σ) : D.J (t • x) j s = t ^ (D.d j - 1) * D.J x j s :=
  hom_eval ((D.hom j).pderiv) t x

theorem B_sc (t : ℂ) (z : σ → ℂ) (i j : σ) : D.B (D.sc t z) i j = t ^ (D.d i + D.d j - 2) * D.B z i j := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [← P_smul, B_P, B_P, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := D.d_ge i; have h2 := D.d_ge j
  rw [transpose_apply, transpose_apply, J_smul, J_smul, show D.d i + D.d j - 2 = (D.d i - 1) + (D.d j - 1) by omega, pow_add]
  ring

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

noncomputable def e : σ → ℂ := Pi.single D.last 1

theorem last_deg (i j : σ) : ∀ m ∈ (D.Bp i j).support, m D.last ≤ 1 := by
  intro m hm
  set f := D.Bp i j
  set D0 := D.d i + D.d j - 2
  let wt : (σ →₀ ℕ) → ℕ := fun m => ∑ k, D.d k * m k
  let g : MvPolynomial σ ℂ := ∑ m ∈ f.support, monomial m (f.coeff m * ((2 : ℂ) ^ wt m - 2 ^ D0))
  have hg : g = 0 := by
    refine pext fun z => ?_
    have h1 : eval (D.sc 2 z) f = 2 ^ D0 * eval z f := D.B_sc 2 z i j
    rw [eval_eq', eval_eq', Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, D.sc 2 z k ^ m k = 2 ^ wt m * ∏ k, z k ^ m k := by
      simp only [sc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
    rw [this]; ring
  have h2 := congrArg (fun q : MvPolynomial σ ℂ => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ wt m = 2 ^ D0 := by
    have h0 := mem_support_iff.mp hm
    exact sub_eq_zero.mp ((h2 h0).resolve_left h0)
  have h4 : wt m = D0 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)
  have h5 : D.d D.last * m D.last ≤ wt m := Finset.single_le_sum (f := fun k => D.d k * m k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hle : ∀ k, D.d k ≤ D.h := fun k => by
    by_cases hk : k = D.last
    · rw [hk, D.d_last]
    · exact (D.d_lt k hk).le
  have h6 := hle i; have h7 := hle j; have h8 := D.d_ge D.last
  rw [D.d_last] at h5 h8
  by_contra hc
  have : D.h * 2 ≤ D.h * m D.last := Nat.mul_le_mul_left _ (by omega)
  omega

theorem affine (f : MvPolynomial σ ℂ) (hf : ∀ m ∈ f.support, m D.last ≤ 1) (z : σ → ℂ) (s : ℂ) :
    eval (z + s • D.e) f = eval z f + s * (eval (z + D.e) f - eval z f) := by
  simp only [eval_eq', ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∀ s : ℂ, ∏ k, (z + s • D.e) k ^ m k = (z D.last + s) ^ m D.last * ∏ k ∈ Finset.univ.erase D.last, z k ^ m k := by
    intro s
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ D.last)]
    congr 1
    · simp [e]
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  have h2 := h1 s; have h3 := h1 1; have h4 := h1 0
  rw [one_smul] at h3
  rw [zero_smul, add_zero, add_zero] at h4
  rw [h2, h3, h4]
  have := hf m hm
  interval_cases m D.last <;> ring

noncomputable def eta (z : σ → ℂ) : Matrix σ σ ℂ := D.B (z + D.e) - D.B z

theorem B_line (z : σ → ℂ) (s : ℂ) : D.B (z + s • D.e) = D.B z + s • D.eta z := by
  ext i j
  exact D.affine _ (D.last_deg i j) z s

theorem eta_line (z : σ → ℂ) (s : ℂ) : D.eta (z + s • D.e) = D.eta z := by
  have : z + s • D.e + D.e = z + (s + 1) • D.e := by rw [add_smul, one_smul, add_assoc]
  rw [eta, this, B_line, B_line, add_smul, one_smul]; abel

theorem eta_symm (z : σ → ℂ) : (D.eta z)ᵀ = D.eta z := by rw [eta, transpose_sub, B_symm, B_symm]

theorem sc_line (t : ℂ) (z : σ → ℂ) (s : ℂ) : D.sc t (z + s • D.e) = D.sc t z + (t ^ D.h * s) • D.e := by
  funext k
  by_cases hk : k = D.last
  · subst hk; simp [sc, e, D.d_last]; ring
  · simp [sc, e, Pi.single_eq_of_ne hk]

theorem eta_sc (t : ℂ) (z : σ → ℂ) : t ^ (D.h + 2) • D.eta (D.sc t z) =
    diagonal (fun k => t ^ D.d k) * D.eta z * diagonal (fun k => t ^ D.d k) := by
  ext i j
  have h1 := D.sc_line t z 1
  have h2 := congrFun (congrFun (D.B_line (D.sc t z) (t ^ D.h * 1)) i) j
  rw [← h1, B_sc, one_smul, mul_one] at h2
  have h3 := D.B_sc t z i j
  rw [mul_diagonal, diagonal_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2 ⊢
  rw [h3] at h2
  have h4 : D.eta z i j = D.B (z + D.e) i j - D.B z i j := rfl
  have h5 := D.d_ge i; have h6 := D.d_ge j
  have h7 : t ^ D.d i * D.eta z i j * t ^ D.d j = t ^ 2 * (t ^ (D.d i + D.d j - 2) * D.eta z i j) := by
    have : t ^ D.d i * t ^ D.d j = t ^ 2 * t ^ (D.d i + D.d j - 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination D.eta z i j * this
  rw [h7, h4, pow_add]
  linear_combination -t ^ 2 * h2

theorem h_ge : 2 ≤ D.h := D.d_last ▸ D.d_ge D.last

theorem continuous_B : Continuous D.B := by
  refine continuous_matrix fun i j => MvPolynomial.continuous_eval _

theorem continuous_eta : Continuous D.eta := (D.continuous_B.comp (by fun_prop)).sub D.continuous_B

theorem det_eta (z : σ → ℂ) : (D.eta z).det = (D.eta 0).det := by
  have h1 : (fun t : ℂ => (D.eta (D.sc t z)).det) = fun _ => (D.eta z).det := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ?_ continuous_const ?_
    · refine (D.continuous_eta.comp ?_).matrix_det
      unfold sc; fun_prop
    · intro t ht
      have ht : t ≠ 0 := ht
      have h2 := congrArg det (D.eta_sc t z)
      rw [det_smul, det_mul, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum] at h2
      have h3 : (t ^ (D.h + 2)) ^ Fintype.card σ = t ^ (∑ k, D.d k) * t ^ (∑ k, D.d k) := by
        rw [← pow_mul, ← pow_add]; congr 1; have := D.d_sum; rw [mul_comm]; omega
      rw [h3] at h2
      have h4 : t ^ (∑ k, D.d k) * t ^ (∑ k, D.d k) ≠ 0 := by positivity
      exact mul_left_cancel₀ h4 (by linear_combination h2)
  have h2 := congrFun h1 0
  have h3 : D.sc 0 z = 0 := by funext k; have := D.d_ge k; simp [sc]; omega
  simp only [h3] at h2
  exact h2.symm

theorem B_zero : D.B 0 = 0 := by
  have h3 : D.sc 0 0 = 0 := by funext k; simp [sc]
  ext i j
  have := D.B_sc 0 0 i j
  rw [h3, zero_pow (by have := D.d_ge i; have := D.d_ge j; omega), zero_mul] at this
  exact this

theorem zeta_pow_ne {m : ℕ} (h0 : 0 < m) (h1 : m < D.h) : Complex.exp (2 * Real.pi * Complex.I / D.h) ^ m ≠ 1 := by
  have h2 := Complex.isPrimitiveRoot_exp D.h (by omega)
  exact h2.pow_ne_one_of_pos_of_lt h0.ne' h1

theorem P_v : D.P D.v = (D.P D.v D.last) • D.e := by
  funext j
  by_cases hj : j = D.last
  · subst hj; simp [e]
  · have h1 := congrFun (D.P_act D.c D.v) j
    have h2 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
    rw [h2, P_smul] at h1
    simp only [sc] at h1
    have h3 := D.zeta_pow_ne (by have := D.d_ge j; omega) (D.d_lt j hj)
    have : D.P D.v j = 0 := by
      have h4 : (Complex.exp (2 * Real.pi * Complex.I / D.h) ^ D.d j - 1) * D.P D.v j = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr h3)
    rw [this]; simp [e, Pi.single_eq_of_ne hj]

theorem det_eta_ne : (D.eta 0).det ≠ 0 ∧ D.P D.v D.last ≠ 0 := by
  have h1 : (D.B (D.P D.v)).det ≠ 0 := by
    rw [B_P, det_mul, det_transpose]
    exact mul_ne_zero (D.det_J_ne_zero _ D.v_reg) (D.det_J_ne_zero _ D.v_reg)
  rw [D.P_v, ← zero_add ((D.P D.v D.last) • D.e), B_line, B_zero, zero_add, det_smul] at h1
  haveI : Nonempty σ := ⟨D.last⟩
  exact ⟨right_ne_zero_of_mul h1, fun h => by rw [h, zero_pow Fintype.card_ne_zero, zero_mul] at h1; exact h1 rfl⟩

theorem det_eta_unit (z : σ → ℂ) : IsUnit (D.eta z).det := by rw [det_eta]; exact isUnit_iff_ne_zero.mpr D.det_eta_ne.1

/-- normalized regular eigenvector -/
theorem exists_v1 : ∃ v1 : σ → ℂ, D.P v1 = -D.e ∧ D.act D.c v1 = Complex.exp (2 * Real.pi * Complex.I / D.h) • v1 ∧
    (∀ w, D.act w v1 = v1 → w = 1) ∧ v1 ≠ 0 ∧
    (∀ x, D.act D.c x = Complex.exp (2 * Real.pi * Complex.I / D.h) • x → ∃ a : ℂ, x = a • v1) := by
  have h0 : D.h ≠ 0 := by have := D.h_ge; omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(D.P D.v D.last)⁻¹) (Nat.pos_of_ne_zero h0)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow h0] at ht
    exact D.det_eta_ne.2 (by simpa using ht.symm)
  refine ⟨t • D.v, ?_, ?_, ?_, ?_, ?_⟩
  · have := D.sc_line t 0 (D.P D.v D.last)
    rw [zero_add] at this
    rw [P_smul, P_v, this, ht, show D.sc t 0 = 0 from funext fun k => by simp [sc], zero_add]
    rw [neg_mul, inv_mul_cancel₀ D.det_eta_ne.2, neg_smul, one_smul]
  · rw [map_smul, show D.act D.c D.v = _ from D.cv, smul_comm]
  · intro w hw
    rw [map_smul] at hw
    exact D.v_reg w (smul_right_injective _ ht0 hw)
  · refine smul_ne_zero ht0 fun h => D.det_eta_ne.2 ?_
    rw [h]
    have := congrFun (D.P_smul 0 0) D.last
    rw [smul_zero] at this
    rw [this]; simp [sc, D.d_last, h0]
  · intro x hx
    obtain ⟨a, ha⟩ := D.c_mult x hx
    exact ⟨a * t⁻¹, by rw [ha, smul_smul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]⟩

noncomputable def U (z : σ → ℂ) : Matrix σ σ ℂ := (D.eta z)⁻¹ * D.B z

theorem eta_U (z : σ → ℂ) : D.eta z * D.U z = D.B z := by
  rw [U, ← mul_assoc, mul_nonsing_inv _ (D.det_eta_unit z), one_mul]

theorem eta_U_sub (z : σ → ℂ) (s : ℂ) : D.eta z * (D.U z - s • 1) = D.B (z - s • D.e) := by
  rw [mul_sub, eta_U, sub_eq_add_neg z, ← neg_smul, B_line, neg_smul, ← sub_eq_add_neg]; simp

theorem eta_inj (z : σ → ℂ) {a : σ → ℂ} (h : D.eta z *ᵥ a = 0) : a = 0 := by
  have := congrArg ((D.eta z)⁻¹ *ᵥ ·) h
  simpa [mulVec_mulVec, nonsing_inv_mul _ (D.det_eta_unit z)] using this

theorem eigen_iff (z : σ → ℂ) (s : ℂ) (a : σ → ℂ) : D.U z *ᵥ a = s • a ↔ D.B (z - s • D.e) *ᵥ a = 0 := by
  rw [← eta_U_sub, ← mulVec_mulVec]
  constructor
  · intro h; rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_self, mulVec_zero]
  · intro h
    have := D.eta_inj z h
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this

/-- the fixed space of the stabilizer of `y` -/
noncomputable def Fx (y : σ → ℂ) : Submodule ℂ (σ → ℂ) where
  carrier := {u | ∀ w, D.act w y = y → D.act w u = u}
  add_mem' := fun ha hb w hw => by rw [map_add, ha w hw, hb w hw]
  zero_mem' := fun w _ => map_zero _
  smul_mem' := fun c x hx w hw => by rw [map_smul, hx w hw]

theorem act_star (w : W) (x : σ → ℂ) : D.act w (star x) = star (D.act w x) := by
  funext i; simp [act_apply, R, mulVec, dotProduct]

theorem range_Jt (y : σ → ℂ) : LinearMap.range (D.J y)ᵀ.mulVecLin = D.Fx y := by
  ext u; constructor
  · rintro ⟨a, rfl⟩ w hw; exact D.grad_fixed y a w hw
  · intro hu; exact D.grad_span y u hu

/-- Lemma 2 -/
theorem ker_B (y a : σ → ℂ) : D.B (D.P y) *ᵥ a = 0 ↔ (D.J y)ᵀ *ᵥ a = 0 := by
  rw [B_P, ← mulVec_mulVec]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := D.grad_span y (star ((D.J y)ᵀ *ᵥ a)) (fun w hw => by
      rw [act_star, D.grad_fixed y a w hw])
    refine dotProduct_self_star_eq_zero.mp ?_
    rw [← hb, dotProduct_mulVec, vecMul_transpose, h, zero_dotProduct]
  · intro h; rw [h, mulVec_zero]

noncomputable def r (y : σ → ℂ) : ℕ := Fintype.card σ - finrank ℂ (D.Fx y)

theorem finrank_ker (y : σ → ℂ) : finrank ℂ (LinearMap.ker (D.B (D.P y)).mulVecLin) = D.r y := by
  have h1 : LinearMap.ker (D.B (D.P y)).mulVecLin = LinearMap.ker (D.J y)ᵀ.mulVecLin := by
    ext a; exact D.ker_B y a
  have h2 := LinearMap.finrank_range_add_finrank_ker (D.J y)ᵀ.mulVecLin
  rw [range_Jt, finrank_fintype_fun_eq_card] at h2
  rw [h1, r]; omega

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem hasStrictFDerivAt_eval (f : MvPolynomial σ ℂ) (x : σ → ℂ) :
    HasStrictFDerivAt (fun x : σ → ℂ => eval x f) (∑ s, Dat.grad f x s • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s) x := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [eval_C]
    refine (hasStrictFDerivAt_const r x).congr_fderiv ?_
    ext v; simp [Dat.grad]
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_fderiv ?_
    ext v; simp [Dat.grad, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
    simp only [map_mul, eval_X]
    refine (hp.mul (hasStrictFDerivAt_apply s x)).congr_fderiv ?_
    have h1 : ∀ j, Dat.grad (p * X s) x j = eval x p * (Pi.single j (1:ℂ) : σ → ℂ) s + x s * Dat.grad p x j := by
      intro j; simp [Dat.grad, Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite (eval x)]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [h1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

theorem hasStrictFDerivAt_P (x : σ → ℂ) : HasStrictFDerivAt D.P (LinearMap.toContinuousLinearMap (D.J x).mulVecLin) x := by
  rw [hasStrictFDerivAt_pi']
  intro j
  refine (hasStrictFDerivAt_eval (D.p j) x).congr_fderiv ?_
  ext v
  simp [mulVec, dotProduct, J, grad]

theorem continuous_P : Continuous D.P := continuous_pi fun j => MvPolynomial.continuous_eval _

/-- the complement of the discriminant -/
def Q : Set (σ → ℂ) := {z | (D.B z).det ≠ 0}

theorem act_eq_all {w : W} (h : ∀ x, D.act w x = x) : w = 1 := D.v_reg w (h D.v)

theorem mem_Q (x : σ → ℂ) : D.P x ∈ D.Q ↔ ∀ w, D.act w x = x → w = 1 := by
  constructor
  · intro h w hw
    have h1 : (D.J x).det ≠ 0 := by
      intro h0; apply h; rw [B_P, det_mul, h0, zero_mul]
    refine D.act_eq_all fun u => ?_
    have h2 : IsUnit (D.J x)ᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr h1
    have h3 : u = (D.J x)ᵀ *ᵥ (((D.J x)ᵀ)⁻¹ *ᵥ u) := by rw [mulVec_mulVec, mul_nonsing_inv _ h2, one_mulVec]
    rw [h3]; exact D.grad_fixed x _ w hw
  · intro h
    change (D.B (D.P x)).det ≠ 0
    rw [B_P, det_mul, det_transpose]
    exact mul_ne_zero (D.det_J_ne_zero x h) (D.det_J_ne_zero x h)

theorem P_zero : D.P 0 = 0 := by
  funext j
  have := congrFun (D.P_smul 0 0) j
  rw [smul_zero] at this
  rw [this]; have := D.d_ge j; simp [sc]; omega

theorem P_eq_zero {x : σ → ℂ} (h : D.P x = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := D.orbit (h.trans D.P_zero.symm)
  exact D.act_injective w (by rw [hw, map_zero])

theorem P_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ x : σ → ℂ, 1 ≤ ‖x‖ → δ * ‖x‖ ≤ ‖D.P x‖ := by
  haveI : Nonempty σ := ⟨D.last⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : σ → ℂ) 1).exists_isMinOn (NormedSpace.sphere_nonempty.mpr zero_le_one) D.continuous_P.norm.continuousOn
  have hu0 : 0 < ‖D.P u‖ := by
    rw [norm_pos_iff]; intro h
    rw [D.P_eq_zero h] at hu; simp at hu
  refine ⟨‖D.P u‖, hu0, fun x hx => ?_⟩
  have hx0 : ‖x‖ ≠ 0 := by linarith
  let y : σ → ℂ := ((‖x‖ : ℂ)⁻¹) • x
  have hy : y ∈ Metric.sphere (0 : σ → ℂ) 1 := by simp [y, norm_smul, inv_mul_cancel₀ hx0]
  have h1 : ‖D.P u‖ ≤ ‖D.P y‖ := hmin hy
  obtain ⟨j, hj⟩ : ∃ j, ‖D.P y‖ = ‖D.P y j‖ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := σ)) (fun j => ‖D.P y j‖)
    refine ⟨j, le_antisymm ?_ (norm_le_pi_norm _ j)⟩
    rw [← hj]
    exact (pi_norm_le_iff_of_nonempty _).mpr fun i => Finset.le_sup' (fun j => ‖D.P y j‖) (Finset.mem_univ i)
  have h2 : x = (‖x‖ : ℂ) • y := by simp only [y, smul_smul]; rw [mul_inv_cancel₀ (by exact_mod_cast hx0), one_smul]
  have h3 : ‖D.P x j‖ = ‖x‖ ^ D.d j * ‖D.P y j‖ := by
    conv_lhs => rw [h2, P_smul]
    simp [sc]
  calc ‖D.P u‖ * ‖x‖ ≤ ‖D.P y j‖ * ‖x‖ := by gcongr; rwa [← hj]
    _ ≤ ‖D.P y j‖ * ‖x‖ ^ D.d j := by
        gcongr; exact le_self_pow₀ hx (by have := D.d_ge j; omega)
    _ = ‖D.P x j‖ := by rw [h3]; ring
    _ ≤ _ := norm_le_pi_norm _ j

theorem isProperMap_P : IsProperMap D.P := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨D.continuous_P, ?_⟩
  obtain ⟨δ, hδ, h⟩ := D.P_bound
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop_mono' _ ?_ (Filter.Tendsto.const_mul_atTop hδ tendsto_norm_cobounded_atTop)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with x hx using h x hx

theorem fiber_finite (z : σ → ℂ) : (D.P ⁻¹' {z}).Finite := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  refine (Set.finite_range fun w => D.act w x).subset fun y hy => ?_
  obtain ⟨w, hw⟩ := D.orbit (Set.mem_singleton_iff.mp hy).symm
  exact ⟨w, hw⟩

noncomputable def dP (x : σ → ℂ) (hx : D.P x ∈ D.Q) : (σ → ℂ) ≃L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (LinearMap.toContinuousLinearMap (D.J x).mulVecLin) (by
    have h1 : (D.J x).det ≠ 0 := D.det_J_ne_zero x ((D.mem_Q x).mp hx)
    simpa [ContinuousLinearMap.det, LinearMap.det_toLin', ← Matrix.toLin'_apply'] using h1)

theorem hasStrict' (x : σ → ℂ) (hx : D.P x ∈ D.Q) : HasStrictFDerivAt D.P (D.dP x hx : (σ → ℂ) →L[ℂ] (σ → ℂ)) x :=
  (D.hasStrictFDerivAt_P x).congr_fderiv (by ext; rfl)

theorem covering : IsCoveringMapOn D.P D.Q := by
  refine D.isProperMap_P.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ => D.fiber_finite z) fun x hx => ?_
  exact ⟨(D.hasStrict' x hx).toOpenPartialHomeomorph D.P, (D.hasStrict' x hx).mem_toOpenPartialHomeomorph_source, rfl⟩

/-- a continuous lift of `q` on `Ω` -/
def IsLift (Ω : Set ℂ) (q f : ℂ → σ → ℂ) : Prop := ContinuousOn f Ω ∧ ∀ u ∈ Ω, D.P (f u) = q u

theorem exists_lift {Ω : Set ℂ} (hc : Convex ℝ Ω) (ho : IsOpen Ω) {q : ℂ → σ → ℂ} (hq : ContinuousOn q Ω)
    (hQ : ∀ u ∈ Ω, q u ∈ D.Q) {u0 : ℂ} (hu : u0 ∈ Ω) {x0 : σ → ℂ} (hx : D.P x0 = q u0) :
    ∃ f, D.IsLift Ω q f ∧ f u0 = x0 := by
  haveI : ContractibleSpace Ω := hc.contractibleSpace ⟨u0, hu⟩
  haveI : LocallyPathConnectedSpace Ω := ho.locallyPathConnectedSpace
  have cov := D.covering.isCoveringMap_restrictPreimage
  let q' : C(Ω, D.Q) := ⟨fun u => ⟨q u, hQ u u.2⟩, (hq.restrict).subtype_mk _⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts q' ⟨u0, hu⟩ ⟨x0, by rw [Set.mem_preimage, hx]; exact hQ u0 hu⟩ (Subtype.ext hx)
  classical
  refine ⟨fun u => if h : u ∈ Ω then (F ⟨u, h⟩).1 else 0, ⟨?_, ?_⟩, by simp [hu, hF0]⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun u => ?_
    simp
  · intro u hu
    simp only [hu, dite_true]
    exact congrArg Subtype.val (congrFun hF ⟨u, hu⟩)

theorem lift_unique {Ω : Set ℂ} (hc : IsPreconnected Ω) (hne : Ω.Nonempty) {q f g : ℂ → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) (hg : D.IsLift Ω q g) : ∃ w, ∀ u ∈ Ω, g u = D.act w (f u) := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨w, hw⟩ := D.orbit ((hf.2 u0 hu0).trans (hg.2 u0 hu0).symm)
  refine ⟨w, fun u hu => ?_⟩
  have cov := D.covering.isCoveringMap_restrictPreimage
  have hcont : Continuous (D.act w) := (D.act w).continuous_of_finiteDimensional
  haveI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hc
  let g' : Ω → D.P ⁻¹' D.Q := fun u => ⟨g u, by rw [Set.mem_preimage, hg.2 u u.2]; exact hQ u u.2⟩
  let f' : Ω → D.P ⁻¹' D.Q := fun u => ⟨D.act w (f u), by rw [Set.mem_preimage, P_act, hf.2 u u.2]; exact hQ u u.2⟩
  have := cov.eq_of_comp_eq (g₁ := g') (g₂ := f') (hg.1.restrict.subtype_mk _) ((hcont.comp hf.1.restrict).subtype_mk _)
    (by funext u; exact Subtype.ext ((hg.2 u u.2).trans ((D.P_act w _).trans (hf.2 u u.2)).symm)) ⟨u0, hu0⟩ (Subtype.ext hw.symm)
  exact congrArg Subtype.val (congrFun this ⟨u, hu⟩)

theorem act_unique {q : ℂ → σ → ℂ} {u : ℂ} (hQ : q u ∈ D.Q) {x : σ → ℂ} (hx : D.P x = q u) {w w' : W}
    (h : D.act w x = D.act w' x) : w = w' := by
  have h1 : D.act (w'⁻¹ * w) x = x := by rw [act_mul, h, act_inv_act]
  have := (D.mem_Q x).mp (hx ▸ hQ) _ h1
  exact (inv_mul_eq_one.mp this).symm

theorem lift_differentiable {Ω : Set ℂ} (ho : IsOpen Ω) {q f : ℂ → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hq : DifferentiableOn ℂ q Ω) (hf : D.IsLift Ω q f) : DifferentiableOn ℂ f Ω := by
  intro u hu
  have h1 : D.P (f u) ∈ D.Q := hf.2 u hu ▸ hQ u hu
  have hs := D.hasStrict' (f u) h1
  have hc : ContinuousAt f u := hf.1.continuousAt (ho.mem_nhds hu)
  have h2 : ∀ᶠ t in 𝓝 u, f t = hs.localInverse _ _ _ (q t) := by
    filter_upwards [hc.eventually hs.eventually_left_inverse, ho.mem_nhds hu] with t ht htΩ
    rw [← hf.2 t htΩ, ht]
  have h3 : DifferentiableAt ℂ (hs.localInverse _ _ _) (q u) := by
    rw [← hf.2 u hu]; exact hs.to_localInverse.hasFDerivAt.differentiableAt
  exact ((h3.comp u (hq.differentiableAt (ho.mem_nhds hu))).congr_of_eventuallyEq h2).differentiableWithinAt

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

theorem tube {z : σ → ℂ} {V : Set (σ → ℂ)} (hV : IsOpen V) (h : D.P ⁻¹' {z} ⊆ V) : ∃ N ∈ 𝓝 z, D.P ⁻¹' N ⊆ V := by
  refine ⟨(D.P '' Vᶜ)ᶜ, (D.isProperMap_P.isClosedMap _ hV.isClosed_compl).isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact hx (h rfl)
  · intro x hx; by_contra hc; exact hx ⟨x, hc, rfl⟩

/-- a lift on a convex set has a limit at each boundary point -/
theorem lift_limit {Ω : Set ℂ} (hc : Convex ℝ Ω) {q f : ℂ → σ → ℂ} {u0 : ℂ} (hq : ContinuousAt q u0)
    (hu : u0 ∈ closure Ω) (hf : D.IsLift Ω q f) : ∃ y, D.P y = q u0 ∧ Tendsto f (𝓝[Ω] u0) (𝓝 y) := by
  classical
  obtain ⟨U, hU, hdis⟩ := (D.fiber_finite (q u0)).t2_separation
  have key : ∀ V : Set (σ → ℂ), IsOpen V → D.P ⁻¹' {q u0} ⊆ V → ∃ ρ > 0, ∀ t ∈ Metric.ball u0 ρ ∩ Ω, f t ∈ V := by
    intro V hV h
    obtain ⟨N, hN, hNV⟩ := D.tube hV h
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp (hq hN)
    exact ⟨ρ, hρ, fun t ht => hNV (by rw [Set.mem_preimage, hf.2 t ht.2]; exact hb ht.1)⟩
  obtain ⟨ρ, hρ, h1⟩ := key (⋃ y ∈ D.P ⁻¹' {q u0}, U y) (isOpen_biUnion fun y _ => (hU y).2)
    (fun y hy => Set.mem_biUnion hy (hU y).1)
  obtain ⟨t0, ht0Ω, ht0⟩ := Metric.mem_closure_iff.mp hu ρ hρ
  have ht0' : t0 ∈ Metric.ball u0 ρ ∩ Ω := ⟨by rwa [Metric.mem_ball, dist_comm], ht0Ω⟩
  obtain ⟨y, hy, hty⟩ := Set.mem_iUnion₂.mp (h1 t0 ht0')
  let V' := ⋃ y' ∈ (D.P ⁻¹' {q u0}) \ {y}, U y'
  have hV' : IsOpen V' := isOpen_biUnion fun y _ => (hU y).2
  have hd : Disjoint (U y) V' := by
    rw [Set.disjoint_iUnion₂_right]
    intro y' hy'
    exact hdis hy hy'.1 (Ne.symm hy'.2)
  have hsub : ∀ t ∈ Metric.ball u0 ρ ∩ Ω, f t ∈ U y := by
    have hpre : IsPreconnected (f '' (Metric.ball u0 ρ ∩ Ω)) :=
      (((convex_ball u0 ρ).inter hc).isPreconnected).image f (hf.1.mono Set.inter_subset_right)
    have := hpre.subset_left_of_subset_union (hU y).2 hV' hd (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y', hy', hty'⟩ := Set.mem_iUnion₂.mp (h1 t ht)
      by_cases h : y' = y
      · left; rwa [← h]
      · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q u0}) \ {y} from ⟨hy', h⟩) hty') ⟨f t0, Set.mem_inter (Set.mem_image_of_mem f ht0') hty⟩
    exact fun t ht => this ⟨t, ht, rfl⟩
  refine ⟨y, hy, fun N hN => ?_⟩
  obtain ⟨N', hN'N, hN'o, hyN'⟩ := mem_nhds_iff.mp hN
  obtain ⟨ρ', hρ', h2⟩ := key (N' ∪ V') (hN'o.union hV') (fun y' hy' => by
    by_cases h : y' = y
    · left; rwa [h]
    · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q u0}) \ {y} from ⟨hy', h⟩) (hU y').1)
  rw [mem_map]
  refine mem_nhdsWithin.mpr ⟨Metric.ball u0 (min ρ ρ'), Metric.isOpen_ball, Metric.mem_ball_self (lt_min hρ hρ'), fun t ht => hN'N ?_⟩
  have ht1 : t ∈ Metric.ball u0 ρ ∩ Ω := ⟨Metric.ball_subset_ball (min_le_left _ _) ht.1, ht.2⟩
  have ht2 : t ∈ Metric.ball u0 ρ' ∩ Ω := ⟨Metric.ball_subset_ball (min_le_right _ _) ht.1, ht.2⟩
  exact (h2 t ht2).resolve_right fun h => Set.disjoint_left.mp hd (hsub t ht1) h

noncomputable def ze : ℂ := Complex.exp (2 * Real.pi * Complex.I / D.h)

theorem h_pos : 0 < D.h := by have := D.h_ge; omega

theorem ze_pow : D.ze ^ D.h = 1 := (Complex.isPrimitiveRoot_exp D.h D.h_pos.ne').pow_eq_one

theorem ze_ne : D.ze ≠ 0 := Complex.exp_ne_zero _

theorem ze_norm : ‖D.ze‖ = 1 := by
  have := D.ze_pow
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨D.h, D.h_pos, this⟩).norm_eq_one

theorem sc_mul (a b : ℂ) (z : σ → ℂ) : D.sc (a * b) z = D.sc a (D.sc b z) := by
  funext k; simp [sc, mul_pow, mul_assoc]

theorem sc_add (a : ℂ) (z z' : σ → ℂ) : D.sc a (z + z') = D.sc a z + D.sc a z' := by
  funext k; simp [sc, mul_add]

theorem sc_e (a : ℂ) : D.sc a (-D.e) = (-a ^ D.h) • D.e := by
  have := D.sc_line a 0 (-1)
  rw [show D.sc a 0 = 0 from funext fun k => by simp [sc], zero_add, zero_add, neg_one_smul] at this
  rw [this]; simp

/-- the chart at infinity -/
theorem infty (z : σ → ℂ) : ∃ (v1 : σ → ℂ) (R : ℝ) (F : ℂ → σ → ℂ), 0 < R ∧ v1 ≠ 0 ∧ D.P v1 = -D.e ∧
    D.act D.c v1 = D.ze • v1 ∧
    (∀ x, D.act D.c x = D.ze • x → ∃ a : ℂ, x = a • v1) ∧
    ContinuousOn F {t | R < ‖t‖} ∧
    (∀ t, R < ‖t‖ → D.P (F t) = z + (-t ^ D.h) • D.e ∧ F (D.ze * t) = D.act D.c (F t)) ∧
    Tendsto (fun t => t⁻¹ • F t) (Bornology.cobounded ℂ) (𝓝 v1) := by
  obtain ⟨v1, hP, hc, hreg, hne, hmul⟩ := D.exists_v1
  have hQ : D.P v1 ∈ D.Q := (D.mem_Q v1).mpr hreg
  have hs := D.hasStrict' v1 hQ
  let ψ := hs.toOpenPartialHomeomorph D.P
  have hψs : v1 ∈ ψ.source := hs.mem_toOpenPartialHomeomorph_source
  have hψ : ∀ x, ψ x = D.P x := fun _ => rfl
  let N : Set (σ → ℂ) := {x | x ∈ ψ.source ∧ D.ze • D.act D.c⁻¹ x ∈ ψ.source}
  have hcont : Continuous (fun x => D.ze • D.act D.c⁻¹ x) := ((D.act D.c⁻¹).continuous_of_finiteDimensional).const_smul D.ze
  have hNo : IsOpen N := ψ.open_source.inter (ψ.open_source.preimage hcont)
  have hvN : v1 ∈ N := by
    refine ⟨hψs, ?_⟩
    have : D.ze • D.act D.c⁻¹ v1 = v1 := by
      rw [← map_smul, show D.ze • v1 = D.act D.c v1 from hc.symm, act_inv_act]
    simpa only [this] using hψs
  let T : Set (σ → ℂ) := ψ.target ∩ ψ.symm ⁻¹' N
  have hTo : IsOpen T := ψ.isOpen_inter_preimage_symm hNo
  have hvT : -D.e ∈ T := by
    rw [← hP]
    refine ⟨ψ.map_source hψs, ?_⟩
    rw [Set.mem_preimage, ← hψ, ψ.left_inv hψs]; exact hvN
  let k : ℂ → σ → ℂ := fun t => -D.e + D.sc t⁻¹ z
  have hk : Tendsto k (Bornology.cobounded ℂ) (𝓝 (-D.e)) := by
    have h1 : Tendsto (fun t : ℂ => -D.e + D.sc t z) (𝓝 0) (𝓝 (-D.e)) := by
      have : Continuous (fun t : ℂ => -D.e + D.sc t z) := by unfold sc; fun_prop
      have h2 := this.tendsto 0
      rwa [show D.sc 0 z = 0 from funext fun k => by have := D.d_ge k; simp [sc]; omega, add_zero] at h2
    exact h1.comp tendsto_inv₀_cobounded
  have hev : ∀ᶠ t in Bornology.cobounded ℂ, k t ∈ T := hk (hTo.mem_nhds hvT)
  rw [← comap_norm_atTop, eventually_comap] at hev
  obtain ⟨R0, hR0⟩ := (hev.and (eventually_ge_atTop 0)).exists_forall_of_atTop
  have hkT : ∀ t : ℂ, R0 + 1 < ‖t‖ → k t ∈ T := fun t ht => (hR0 ‖t‖ (by linarith)).1 t rfl
  have hR00 := (hR0 R0 le_rfl).2
  have hnz : ∀ t : ℂ, R0 + 1 < ‖t‖ → t ≠ 0 := fun t ht h => by rw [h, norm_zero] at ht; linarith
  refine ⟨v1, R0 + 1, fun t => t • ψ.symm (k t), by linarith, hne, hP, hc, hmul, ?_, ?_, ?_⟩
  · refine continuousOn_id.smul (ψ.continuousOn_symm.comp ?_ fun t ht => (hkT t ht).1)
    have : ContinuousOn (fun t : ℂ => t⁻¹) {t | R0 + 1 < ‖t‖} := continuousOn_inv₀.mono fun t ht => hnz t ht
    have h2 : Continuous (fun t : ℂ => -D.e + D.sc t z) := by unfold sc; fun_prop
    exact h2.comp_continuousOn this
  · intro t ht
    have ht0 := hnz t ht
    have h1 : D.P (ψ.symm (k t)) = k t := ψ.right_inv (hkT t ht).1
    constructor
    · rw [P_smul, h1, sc_add, ← sc_mul, mul_inv_cancel₀ ht0, sc_e, add_comm]
      congr 1; funext j; simp [sc]
    · show (D.ze * t) • ψ.symm (k (D.ze * t)) = D.act D.c (t • ψ.symm (k t))
      have hzt : R0 + 1 < ‖D.ze * t‖ := by rw [norm_mul, D.ze_norm, one_mul]; exact ht
      have h2 : D.P (ψ.symm (k (D.ze * t))) = k (D.ze * t) := ψ.right_inv (hkT _ hzt).1
      have h3 : D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) ∈ ψ.source := (hkT _ hzt).2.2
      have h4 : D.P (D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t)))) = k t := by
        rw [P_smul, P_act, h2, sc_add, ← sc_mul, sc_e, D.ze_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ D.ze_ne, one_mul, neg_one_smul]
      have h5 : ψ.symm (k t) = D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) := by rw [← h4, ← hψ, ψ.left_inv h3]
      rw [h5, map_smul, map_smul, D.act_act_inv, smul_smul, mul_comm t]
  · have h1 : Tendsto (fun t => ψ.symm (k t)) (Bornology.cobounded ℂ) (𝓝 v1) := by
      have h2 := (ψ.continuousAt_symm hvT.1).tendsto
      rw [show ψ.symm (-D.e) = v1 by rw [← hP, ← hψ, ψ.left_inv hψs]] at h2
      exact h2.comp hk
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with t ht
    have ht : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def strip (a b : ℝ) : Set ℂ := {u | a < u.im ∧ u.im < b}

theorem strip_convex (a b : ℝ) : Convex ℝ (strip a b) := (convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)

theorem strip_open (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem left_convex (r : ℝ) : Convex ℝ {u : ℂ | u.re < r} := convex_halfSpace_re_lt r

theorem right_convex (r : ℝ) : Convex ℝ {u : ℂ | r < u.re} := convex_halfSpace_re_gt r

theorem left_open (r : ℝ) : IsOpen {u : ℂ | u.re < r} := isOpen_lt Complex.continuous_re continuous_const

theorem right_open (r : ℝ) : IsOpen {u : ℂ | r < u.re} := isOpen_lt continuous_const Complex.continuous_re

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

theorem IsLift.mono {D : Dat σ W} {Ω Ω' : Set ℂ} {q f : ℂ → σ → ℂ} (h : D.IsLift Ω q f) (hs : Ω' ⊆ Ω) : D.IsLift Ω' q f :=
  ⟨h.1.mono hs, fun u hu => h.2 u (hs hu)⟩

theorem IsLift.act {D : Dat σ W} {Ω : Set ℂ} {q f : ℂ → σ → ℂ} (h : D.IsLift Ω q f) (w : W) : D.IsLift Ω q (fun u => D.act w (f u)) :=
  ⟨((D.act w).continuous_of_finiteDimensional).comp_continuousOn h.1, fun u hu => by rw [P_act]; exact h.2 u hu⟩

def Ml (q la mu : ℂ → σ → ℂ) (R a b : ℝ) (w : W) : Prop :=
  ∃ f, D.IsLift (strip a b) q f ∧ (∀ u ∈ strip a b, u.re < -R → f u = la u) ∧ (∀ u ∈ strip a b, R < u.re → f u = D.act w (mu u))

structure Ends (q la mu : ℂ → σ → ℂ) (R : ℝ) (S : Finset ℂ) : Prop where
  hR : 0 < R
  hq : Continuous q
  hS : ∀ u, q u ∈ D.Q ↔ u ∉ S
  box : ∀ u ∈ S, |u.re| < R ∧ |u.im| < R
  inj : ∀ u ∈ S, ∀ u' ∈ S, u.im = u'.im → u = u'
  la : D.IsLift {u | u.re < -R} q la
  mu : D.IsLift {u | R < u.re} q mu

variable {D} {q la mu : ℂ → σ → ℂ} {R : ℝ} {S : Finset ℂ} (E : D.Ends q la mu R S)

include E

theorem Ends.Q_left {u : ℂ} (h : u.re < -R) : q u ∈ D.Q := (E.hS u).mpr fun hu => by
  have := (abs_lt.mp (E.box u hu).1).1; linarith

theorem Ends.Q_right {u : ℂ} (h : R < u.re) : q u ∈ D.Q := (E.hS u).mpr fun hu => by
  have := (abs_lt.mp (E.box u hu).1).2; linarith

theorem Ends.ex {a b : ℝ} (hab : a < b) (hn : ∀ u ∈ S, ¬ (a < u.im ∧ u.im < b)) : ∃ w, D.Ml q la mu R a b w := by
  have hR := E.hR
  have hQ : ∀ u ∈ strip a b, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => hn u h hu
  let u0 : ℂ := ⟨-R - 1, (a + b) / 2⟩
  have hu0 : u0 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu0' : u0.re < -R := by change -R - 1 < -R; linarith
  obtain ⟨f, hf, hf0⟩ := D.exists_lift (strip_convex a b) (strip_open a b) E.hq.continuousOn hQ hu0 (E.la.2 u0 hu0')
  obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a b ∩ {u | u.re < -R}) ((strip_convex a b).inter (left_convex _)).isPreconnected ⟨u0, hu0, hu0'⟩
    (fun u hu => hQ u hu.1) (hf.mono Set.inter_subset_left) (E.la.mono Set.inter_subset_right)
  have hw1 : w1 = 1 := by
    refine D.act_unique (hQ u0 hu0) (hf.2 u0 hu0) ?_
    rw [← h1 u0 ⟨hu0, hu0'⟩, act_one, hf0]
  let u1 : ℂ := ⟨R + 1, (a + b) / 2⟩
  have hu1 : u1 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu1' : R < u1.re := by change R < R + 1; linarith
  obtain ⟨w2, h2⟩ := D.lift_unique (Ω := strip a b ∩ {u | R < u.re}) ((strip_convex a b).inter (right_convex _)).isPreconnected ⟨u1, hu1, hu1'⟩
    (fun u hu => hQ u hu.1) (E.mu.mono Set.inter_subset_right) (hf.mono Set.inter_subset_left)
  refine ⟨w2, f, hf, fun u hu hu' => ?_, fun u hu hu' => h2 u ⟨hu, hu'⟩⟩
  have := h1 u ⟨hu, hu'⟩
  rw [hw1, act_one] at this; exact this.symm

theorem Ends.uniq {a b : ℝ} (hab : a < b) (hn : ∀ u ∈ S, ¬ (a < u.im ∧ u.im < b)) {w w' : W}
    (h : D.Ml q la mu R a b w) (h' : D.Ml q la mu R a b w') : w = w' := by
  have hR := E.hR
  have hQ : ∀ u ∈ strip a b, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => hn u h hu
  obtain ⟨f, hf, hl, hr⟩ := h
  obtain ⟨f', hf', hl', hr'⟩ := h'
  let u0 : ℂ := ⟨-R - 1, (a + b) / 2⟩
  have hu0 : u0 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu0' : u0.re < -R := by change -R - 1 < -R; linarith
  let u1 : ℂ := ⟨R + 1, (a + b) / 2⟩
  have hu1 : u1 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu1' : R < u1.re := by change R < R + 1; linarith
  obtain ⟨w1, h1⟩ := D.lift_unique (strip_convex a b).isPreconnected ⟨u0, hu0⟩ hQ hf hf'
  have hw1 : w1 = 1 := by
    refine D.act_unique (hQ u0 hu0) (hf.2 u0 hu0) ?_
    rw [← h1 u0 hu0, act_one, hl u0 hu0 hu0', hl' u0 hu0 hu0']
  have h2 := h1 u1 hu1
  rw [hw1, act_one, hr u1 hu1 hu1', hr' u1 hu1 hu1'] at h2
  exact (D.act_unique (hQ u1 hu1) (E.mu.2 u1 hu1') h2).symm

omit E in
theorem Ml.mono {a b a' b' : ℝ} {w : W} (h : D.Ml q la mu R a b w) (h1 : a ≤ a') (h2 : b' ≤ b) : D.Ml q la mu R a' b' w := by
  have hs : strip a' b' ⊆ strip a b := fun u hu => ⟨h1.trans_lt hu.1, hu.2.trans_le h2⟩
  obtain ⟨f, hf, hl, hr⟩ := h
  exact ⟨f, hf.mono hs, fun u hu => hl u (hs hu), fun u hu => hr u (hs hu)⟩

theorem Ends.jump {a b : ℝ} {u0 : ℂ} (h0 : u0 ∈ S) (ha : a < u0.im) (hb : u0.im < b)
    (hn1 : ∀ u ∈ S, ¬ (a < u.im ∧ u.im < u0.im)) (hn2 : ∀ u ∈ S, ¬ (u0.im < u.im ∧ u.im < b)) {w w' : W}
    (h : D.Ml q la mu R a u0.im w) (h' : D.Ml q la mu R u0.im b w') : ∃ y, D.P y = q u0 ∧ D.act (w' * w⁻¹) y = y := by
  have hR := E.hR
  have hbox := (abs_lt.mp (E.box u0 h0).1)
  have honly : ∀ u ∈ strip a b, u ∈ S → u = u0 := by
    intro u hu hS
    refine E.inj u hS u0 h0 ?_
    rcases lt_trichotomy u.im u0.im with h | h | h
    · exact absurd ⟨hu.1, h⟩ (hn1 u hS)
    · exact h
    · exact absurd ⟨h, hu.2⟩ (hn2 u hS)
  let L : Set ℂ := strip a b ∩ {u | u.re < u0.re}
  let G : Set ℂ := strip a b ∩ {u | u0.re < u.re}
  have hLc : Convex ℝ L := (strip_convex a b).inter (left_convex _)
  have hGc : Convex ℝ G := (strip_convex a b).inter (right_convex _)
  have hLo : IsOpen L := (strip_open a b).inter (left_open _)
  have hGo : IsOpen G := (strip_open a b).inter (right_open _)
  have hLQ : ∀ u ∈ L, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => by
    have := hu.2; rw [honly u hu.1 h] at this; exact lt_irrefl u0.re this
  have hGQ : ∀ u ∈ G, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => by
    have := hu.2; rw [honly u hu.1 h] at this; exact lt_irrefl u0.re this
  have hsub1 : strip a u0.im ⊆ strip a b := fun u hu => ⟨hu.1, hu.2.trans hb⟩
  have hsub2 : strip u0.im b ⊆ strip a b := fun u hu => ⟨ha.trans hu.1, hu.2⟩
  obtain ⟨f, hf, hl, hr⟩ := h
  obtain ⟨f', hf', hl', hr'⟩ := h'
  obtain ⟨m1, hm1, hm1'⟩ := exists_between ha
  obtain ⟨m2, hm2, hm2'⟩ := exists_between hb
  let a0 : ℂ := ⟨-R - 1, m1⟩
  let a1 : ℂ := ⟨-R - 1, m2⟩
  have ha0 : a0 ∈ strip a u0.im := ⟨hm1, hm1'⟩
  have ha1 : a1 ∈ strip u0.im b := ⟨hm2, hm2'⟩
  have ha0' : a0.re < -R := by change -R - 1 < -R; linarith
  have ha1' : a1.re < -R := by change -R - 1 < -R; linarith
  have ha0L : a0 ∈ L := ⟨hsub1 ha0, by change -R - 1 < u0.re; linarith⟩
  have ha1L : a1 ∈ L := ⟨hsub2 ha1, by change -R - 1 < u0.re; linarith⟩
  obtain ⟨g, hg, hg0⟩ := D.exists_lift hLc hLo E.hq.continuousOn hLQ ha0L (E.la.2 a0 ha0')
  have hgl : ∀ u ∈ strip a b, u.re < -R → g u = la u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a b ∩ {u | u.re < -R}) ((strip_convex a b).inter (left_convex _)).isPreconnected ⟨a0, hsub1 ha0, ha0'⟩
      (fun u hu => E.Q_left hu.2) (E.la.mono Set.inter_subset_right) (hg.mono fun u hu => ⟨hu.1, by have := hu.2; change u.re < -R at this; change u.re < u0.re; linarith⟩)
    have hw1 : w1 = 1 := by
      refine D.act_unique (E.Q_left ha0') (E.la.2 a0 ha0') ?_
      rw [← h1 a0 ⟨hsub1 ha0, ha0'⟩, act_one, hg0]
    intro u hu hu'
    rw [h1 u ⟨hu, hu'⟩, hw1, act_one]
  have hgf : ∀ u ∈ strip a u0.im ∩ {u | u.re < u0.re}, f u = g u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a u0.im ∩ {u | u.re < u0.re}) ((strip_convex _ _).inter (left_convex _)).isPreconnected ⟨a0, ha0, ha0L.2⟩
      (fun u hu => hLQ u ⟨hsub1 hu.1, hu.2⟩) (hg.mono fun u hu => ⟨hsub1 hu.1, hu.2⟩) (hf.mono Set.inter_subset_left)
    have hw1 : w1 = 1 := by
      refine D.act_unique (hLQ a0 ha0L) (hg.2 a0 ha0L) ?_
      rw [← h1 a0 ⟨ha0, ha0L.2⟩, act_one, hg0, hl a0 ha0 ha0']
    intro u hu; rw [h1 u hu, hw1, act_one]
  have hgf' : ∀ u ∈ strip u0.im b ∩ {u | u.re < u0.re}, f' u = g u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip u0.im b ∩ {u | u.re < u0.re}) ((strip_convex _ _).inter (left_convex _)).isPreconnected ⟨a1, ha1, ha1L.2⟩
      (fun u hu => hLQ u ⟨hsub2 hu.1, hu.2⟩) (hg.mono fun u hu => ⟨hsub2 hu.1, hu.2⟩) (hf'.mono Set.inter_subset_left)
    have hw1 : w1 = 1 := by
      refine D.act_unique (hLQ a1 ha1L) (hg.2 a1 ha1L) ?_
      rw [← h1 a1 ⟨ha1, ha1L.2⟩, act_one, hgl a1 (hsub2 ha1) ha1', hl' a1 ha1 ha1']
    intro u hu; rw [h1 u hu, hw1, act_one]
  let b0 : ℂ := ⟨R + 1, m1⟩
  let b1 : ℂ := ⟨R + 1, m2⟩
  have hb0 : b0 ∈ strip a u0.im := ⟨hm1, hm1'⟩
  have hb1 : b1 ∈ strip u0.im b := ⟨hm2, hm2'⟩
  have hb0' : R < b0.re := by change R < R + 1; linarith
  have hb1' : R < b1.re := by change R < R + 1; linarith
  have hb0G : b0 ∈ G := ⟨hsub1 hb0, by change u0.re < R + 1; linarith⟩
  have hb1G : b1 ∈ G := ⟨hsub2 hb1, by change u0.re < R + 1; linarith⟩
  obtain ⟨k, hk, hk0⟩ := D.exists_lift hGc hGo E.hq.continuousOn hGQ hb0G (E.mu.2 b0 hb0')
  have hkr : ∀ u ∈ strip a b, R < u.re → k u = mu u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a b ∩ {u | R < u.re}) ((strip_convex a b).inter (right_convex _)).isPreconnected ⟨b0, hsub1 hb0, hb0'⟩
      (fun u hu => E.Q_right hu.2) (E.mu.mono Set.inter_subset_right) (hk.mono fun u hu => ⟨hu.1, by have := hu.2; change R < u.re at this; change u0.re < u.re; linarith⟩)
    have hw1 : w1 = 1 := by
      refine D.act_unique (E.Q_right hb0') (E.mu.2 b0 hb0') ?_
      rw [← h1 b0 ⟨hsub1 hb0, hb0'⟩, act_one, hk0]
    intro u hu hu'
    rw [h1 u ⟨hu, hu'⟩, hw1, act_one]
  have hkf : ∀ u ∈ strip a u0.im ∩ {u | u0.re < u.re}, f u = D.act w (k u) := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a u0.im ∩ {u | u0.re < u.re}) ((strip_convex _ _).inter (right_convex _)).isPreconnected ⟨b0, hb0, hb0G.2⟩
      (fun u hu => hGQ u ⟨hsub1 hu.1, hu.2⟩) (hk.mono fun u hu => ⟨hsub1 hu.1, hu.2⟩) (hf.mono Set.inter_subset_left)
    have hw1 : w1 = w := by
      refine D.act_unique (hGQ b0 hb0G) (hk.2 b0 hb0G) ?_
      rw [← h1 b0 ⟨hb0, hb0G.2⟩, hr b0 hb0 hb0', hk0]
    intro u hu; rw [h1 u hu, hw1]
  have hkf' : ∀ u ∈ strip u0.im b ∩ {u | u0.re < u.re}, f' u = D.act w' (k u) := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip u0.im b ∩ {u | u0.re < u.re}) ((strip_convex _ _).inter (right_convex _)).isPreconnected ⟨b1, hb1, hb1G.2⟩
      (fun u hu => hGQ u ⟨hsub2 hu.1, hu.2⟩) (hk.mono fun u hu => ⟨hsub2 hu.1, hu.2⟩) (hf'.mono Set.inter_subset_left)
    have hw1 : w1 = w' := by
      refine D.act_unique (hGQ b1 hb1G) (hk.2 b1 hb1G) ?_
      rw [← h1 b1 ⟨hb1, hb1G.2⟩, hr' b1 hb1 hb1', hkr b1 (hsub2 hb1) hb1']
    intro u hu; rw [h1 u hu, hw1]
  have corner : ∀ (s1 s2 : ℝ), s1 ≠ 0 → s2 ≠ 0 → Tendsto (fun e : ℝ => u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 u0) := by
    intro s1 s2 _ _
    have : Continuous (fun e : ℝ => u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I)) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, Complex.ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < u0.im - a ∧ e < b - u0.im := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ha)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hb))] with e h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have tw : ∀ (s1 s2 : ℝ) (A : Set ℂ), s1 ≠ 0 → s2 ≠ 0 → (∀ᶠ e : ℝ in 𝓝[>] 0, u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I) ∈ A) →
      Tendsto (fun e : ℝ => u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝[A] u0) := fun s1 s2 A h1 h2 h =>
    tendsto_nhdsWithin_iff.mpr ⟨corner s1 s2 h1 h2, h⟩
  have cl : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] u0) → u0 ∈ closure A := fun {A g} h =>
    mem_closure_iff_nhdsWithin_neBot.mpr (h.neBot)
  have t1 := tw (-1) (-1) (strip a u0.im ∩ {u | u.re < u0.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have t2 := tw (-1) 1 (strip u0.im b ∩ {u | u.re < u0.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have t3 := tw 1 (-1) (strip a u0.im ∩ {u | u0.re < u.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have t4 := tw 1 1 (strip u0.im b ∩ {u | u0.re < u.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have mo : ∀ {A B : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] u0) → A ⊆ B → Tendsto g (𝓝[>] 0) (𝓝[B] u0) := fun h hs =>
    h.mono_right (nhdsWithin_mono _ hs)
  have aL1 : strip a u0.im ∩ {u | u.re < u0.re} ⊆ L := fun u hu => ⟨hsub1 hu.1, hu.2⟩
  have aL2 : strip u0.im b ∩ {u | u.re < u0.re} ⊆ L := fun u hu => ⟨hsub2 hu.1, hu.2⟩
  have aG1 : strip a u0.im ∩ {u | u0.re < u.re} ⊆ G := fun u hu => ⟨hsub1 hu.1, hu.2⟩
  have aG2 : strip u0.im b ∩ {u | u0.re < u.re} ⊆ G := fun u hu => ⟨hsub2 hu.1, hu.2⟩
  obtain ⟨yg, hyg, tg⟩ := D.lift_limit hLc E.hq.continuousAt (cl (mo t1 aL1)) hg
  obtain ⟨yk, hyk, tk⟩ := D.lift_limit hGc E.hq.continuousAt (cl (mo t3 aG1)) hk
  obtain ⟨yf, hyf, tf⟩ := D.lift_limit (strip_convex a u0.im) E.hq.continuousAt (cl (mo t1 Set.inter_subset_left)) hf
  obtain ⟨yf', hyf', tf'⟩ := D.lift_limit (strip_convex u0.im b) E.hq.continuousAt (cl (mo t2 Set.inter_subset_left)) hf'
  have ev : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] u0) → ∀ᶠ e in 𝓝[>] 0, g e ∈ A := fun h => (tendsto_nhdsWithin_iff.mp h).2
  have e1 : yf = yg := tendsto_nhds_unique (tf.comp (mo t1 Set.inter_subset_left))
    ((tg.comp (mo t1 aL1)).congr' (by filter_upwards [ev t1] with e he using (hgf _ he).symm))
  have e2 : yf' = yg := tendsto_nhds_unique (tf'.comp (mo t2 Set.inter_subset_left))
    ((tg.comp (mo t2 aL2)).congr' (by filter_upwards [ev t2] with e he using (hgf' _ he).symm))
  have ca : ∀ w, Tendsto (D.act w) (𝓝 yk) (𝓝 (D.act w yk)) := fun w => ((D.act w).continuous_of_finiteDimensional).tendsto _
  have e3 : yf = D.act w yk := tendsto_nhds_unique (tf.comp (mo t3 Set.inter_subset_left))
    (((ca w).comp (tk.comp (mo t3 aG1))).congr' (by filter_upwards [ev t3] with e he using (hkf _ he).symm))
  have e4 : yf' = D.act w' yk := tendsto_nhds_unique (tf'.comp (mo t4 Set.inter_subset_left))
    (((ca w').comp (tk.comp (mo t4 aG2))).congr' (by filter_upwards [ev t4] with e he using (hkf' _ he).symm))
  refine ⟨yg, hyg, ?_⟩
  rw [act_mul, ← e1, e3, act_inv_act, ← e4, e2, ← e1, e3]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

noncomputable def fixS (w : W) : Submodule ℂ (σ → ℂ) := LinearMap.ker (D.act w - LinearMap.id)

theorem mem_fixS {w : W} {x : σ → ℂ} : x ∈ D.fixS w ↔ D.act w x = x := by simp [fixS, sub_eq_zero]

variable {D} {q la mu : ℂ → σ → ℂ} {R : ℝ} {S : Finset ℂ}

theorem Ends.count (E : D.Ends q la mu R S) {c0 : W} (hbot : D.Ml q la mu R (-R - 1) (-R) c0) : ∀ n : ℕ, ∀ (a b : ℝ) (w : W), -R - 1 ≤ a → a < b →
    (∀ u ∈ S, ¬ (a < u.im ∧ u.im < b)) → (S.filter fun u => u.im ≤ a).card = n → D.Ml q la mu R a b w →
    Fintype.card σ ≤ finrank ℂ (D.fixS (w * c0⁻¹)) + ∑ u ∈ S.filter (fun u => u.im ≤ a), finrank ℂ (LinearMap.ker (D.B (q u)).mulVecLin) := by
  intro n
  have hR := E.hR
  induction n with
  | zero =>
    intro a b w ha hab hn hcard hw
    have hT : ∀ u ∈ S, ¬ u.im ≤ a := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard; exact fun u hu => hcard hu
    have hn' : ∀ u ∈ S, ¬ (-R - 1 < u.im ∧ u.im < b) := fun u hu h => hn u hu ⟨not_le.mp (hT u hu), h.2⟩
    have hb : -R - 1 < b := by linarith
    obtain ⟨w2, h2⟩ := E.ex hb hn'
    have e1 := E.uniq hab hn hw (h2.mono ha le_rfl)
    have hm : -R - 1 < min b (-R) := lt_min hb (by linarith)
    have e2 := E.uniq hm (fun u hu h => hn' u hu ⟨h.1, h.2.trans_le (min_le_left _ _)⟩) (h2.mono le_rfl (min_le_left _ _)) (hbot.mono le_rfl (min_le_right _ _))
    have : D.fixS (w * c0⁻¹) = ⊤ := by
      rw [e1, e2, mul_inv_cancel, eq_top_iff]; intro x _; rw [mem_fixS, act_one]
    rw [this, finrank_top, finrank_fintype_fun_eq_card]; omega
  | succ n ih =>
    intro a b w ha hab hn hcard hw
    set T := S.filter fun u => u.im ≤ a with hTdef
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0, hmax⟩ := T.exists_max_image (fun u => u.im) hTne
    obtain ⟨hu0S, hu0a⟩ := Finset.mem_filter.mp hu0
    have hbox := abs_lt.mp (E.box u0 hu0S).2
    let A : Finset ℝ := insert (-R - 1) ((T.erase u0).image fun u => u.im)
    have hAne : A.Nonempty := Finset.insert_nonempty _ _
    let a' := A.max' hAne
    have ha' : -R - 1 ≤ a' := A.le_max' _ (Finset.mem_insert_self _ _)
    have hlt : a' < u0.im := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · linarith
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hne, huT⟩ := Finset.mem_erase.mp hu
        exact lt_of_le_of_ne (hmax u huT) fun h => hne (E.inj u (Finset.mem_filter.mp huT).1 u0 hu0S h)
    have hin : ∀ u ∈ S, u.im < u0.im → u ∈ T.erase u0 := fun u hu h =>
      Finset.mem_erase.mpr ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, Finset.mem_filter.mpr ⟨hu, h.le.trans hu0a⟩⟩
    have hle : ∀ u ∈ T.erase u0, u.im ≤ a' := fun u hu =>
      A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
    have hT' : S.filter (fun u => u.im ≤ a') = T.erase u0 := by
      ext u; constructor
      · intro hu
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
        exact hin u h1 (h2.trans_lt hlt)
      · intro hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).1, hle u hu⟩
    have hn1 : ∀ u ∈ S, ¬ (a' < u.im ∧ u.im < u0.im) := fun u hu h => not_lt.mpr (hle u (hin u hu h.2)) h.1
    have hub : u0.im < b := hu0a.trans_lt hab
    have hn2 : ∀ u ∈ S, ¬ (u0.im < u.im ∧ u.im < b) := fun u hu h => by
      by_cases h' : u.im ≤ a
      · exact not_lt.mpr (hmax u (Finset.mem_filter.mpr ⟨hu, h'⟩)) h.1
      · exact hn u hu ⟨not_le.mp h', h.2⟩
    obtain ⟨w', hw'⟩ := E.ex hlt hn1
    obtain ⟨w2, hw2⟩ := E.ex hub hn2
    have e := E.uniq hab hn hw (hw2.mono hu0a le_rfl)
    subst e
    obtain ⟨y, hy, hfix⟩ := E.jump hu0S hlt hub hn1 hn2 hw' hw2
    have hI := ih a' u0.im w' ha' hlt hn1 (by rw [hT', Finset.card_erase_of_mem hu0]; omega) hw'
    rw [hT'] at hI
    rw [← Finset.add_sum_erase T _ hu0]
    have h1 : D.fixS (w' * c0⁻¹) ⊓ D.Fx y ≤ D.fixS (w * c0⁻¹) := by
      rintro x ⟨hx1, hx2⟩
      have hx1 := D.mem_fixS.mp hx1
      have hx2 : ∀ g, D.act g y = y → D.act g x = x := hx2
      rw [mem_fixS]
      have : w * c0⁻¹ = (w * w'⁻¹) * (w' * c0⁻¹) := by group
      rw [this, act_mul, hx1, hx2 _ hfix]
    have h2 := Submodule.finrank_mono h1
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (D.fixS (w' * c0⁻¹)) (D.Fx y)
    have h4 := Submodule.finrank_le (D.fixS (w' * c0⁻¹) ⊔ D.Fx y)
    have h5 := D.finrank_ker y
    have h6 := Submodule.finrank_le (D.Fx y)
    rw [finrank_fintype_fun_eq_card] at h4 h6
    rw [← hy, h5, r]
    omega

variable (D)

theorem exists_ends (z : σ → ℂ) (κ : ℂ) (S : Finset ℂ) (hS : ∀ u, z + (Complex.exp κ * u) • D.e ∈ D.Q ↔ u ∉ S)
    (inj : ∀ u ∈ S, ∀ u' ∈ S, u.im = u'.im → u = u') :
    ∃ la mu R, D.Ends (fun u => z + (Complex.exp κ * u) • D.e) la mu R S ∧
      D.Ml (fun u => z + (Complex.exp κ * u) • D.e) la mu R R (R + 1) 1 ∧
      D.Ml (fun u => z + (Complex.exp κ * u) • D.e) la mu R (-R - 1) (-R) D.c := by
  obtain ⟨v1, R0, F, hR0, -, -, -, -, hFc, hF, -⟩ := D.infty z
  set q : ℂ → σ → ℂ := fun u => z + (Complex.exp κ * u) • D.e with hqdef
  have hw : 0 < ‖Complex.exp κ‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hh := D.h_pos
  have hhC : (D.h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let R := R0 ^ D.h / ‖Complex.exp κ‖ + ∑ u ∈ S, ‖u‖ + 1
  have hsum : 0 ≤ ∑ u ∈ S, ‖u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR1 : 0 < R0 ^ D.h / ‖Complex.exp κ‖ := by positivity
  have hR : 0 < R := by positivity
  have hbox : ∀ u ∈ S, ‖u‖ < R := fun u hu => by
    have := Finset.single_le_sum (f := fun u : ℂ => ‖u‖) (fun _ _ => norm_nonneg _) hu
    change ‖u‖ ≤ _ at this
    change ‖u‖ < R0 ^ D.h / ‖Complex.exp κ‖ + ∑ u ∈ S, ‖u‖ + 1; linarith
  let gg : (ℂ → ℂ) → ℂ → σ → ℂ := fun l u => F (Complex.exp ((l u + κ) / D.h))
  have hpow : ∀ (l : ℂ → ℂ) u, Complex.exp (l u) = -u → Complex.exp ((l u + κ) / D.h) ^ D.h = -u * Complex.exp κ := by
    intro l u h
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hhC, Complex.exp_add, h]
  have hbig : ∀ (l : ℂ → ℂ) u, Complex.exp (l u) = -u → R < ‖u‖ → R0 < ‖Complex.exp ((l u + κ) / D.h)‖ := by
    intro l u h hu
    refine lt_of_pow_lt_pow_left₀ D.h (norm_nonneg _) ?_
    rw [← norm_pow, hpow l u h, norm_mul, norm_neg]
    rw [← div_lt_iff₀ hw]
    have : R0 ^ D.h / ‖Complex.exp κ‖ < R := by
      change _ < R0 ^ D.h / ‖Complex.exp κ‖ + ∑ u ∈ S, ‖u‖ + 1; linarith
    linarith
  have hlift : ∀ (l : ℂ → ℂ) (Ω : Set ℂ), ContinuousOn l Ω → (∀ u ∈ Ω, Complex.exp (l u) = -u ∧ R < ‖u‖) → D.IsLift Ω q (gg l) := by
    intro l Ω hl hΩ
    refine ⟨hFc.comp (by fun_prop) fun u hu => hbig l u (hΩ u hu).1 (hΩ u hu).2, fun u hu => ?_⟩
    change D.P (F _) = _
    rw [(hF _ (hbig l u (hΩ u hu).1 (hΩ u hu).2)).1, hpow l u (hΩ u hu).1]
    simp only [hqdef]; congr 2; ring
  have hshift : ∀ (l : ℂ → ℂ) u, Complex.exp (l u) = -u → R < ‖u‖ →
      gg (fun u => l u + 2 * Real.pi * Complex.I) u = D.act D.c (gg l u) := by
    intro l u h hu
    change F _ = D.act D.c (F _)
    rw [← (hF _ (hbig l u h hu)).2, ze, ← Complex.exp_add]
    congr 2; field_simp; ring
  let l0 : ℂ → ℂ := fun u => Complex.log (-u)
  let l1 : ℂ → ℂ := fun u => Complex.log u - Real.pi * Complex.I
  let l2 : ℂ → ℂ := fun u => l1 u + 2 * Real.pi * Complex.I
  have e0 : ∀ u, u ≠ 0 → Complex.exp (l0 u) = -u := fun u hu => Complex.exp_log (neg_ne_zero.mpr hu)
  have e1 : ∀ u, u ≠ 0 → Complex.exp (l1 u) = -u := fun u hu => by
    change Complex.exp (Complex.log u - Real.pi * Complex.I) = -u
    rw [Complex.exp_sub, Complex.exp_log hu, Complex.exp_pi_mul_I, div_neg, div_one]
  have e2 : ∀ u, u ≠ 0 → Complex.exp (l2 u) = -u := fun u hu => by
    change Complex.exp (l1 u + 2 * Real.pi * Complex.I) = -u
    rw [Complex.exp_add, e1 u hu, Complex.exp_two_pi_mul_I, mul_one]
  have c1 : ContinuousOn l1 Complex.slitPlane := (continuousOn_id.clog fun u hu => hu).sub continuousOn_const
  have c2 : ContinuousOn l2 Complex.slitPlane := c1.add continuousOn_const
  have c0 : ContinuousOn l0 {u | -u ∈ Complex.slitPlane} := continuous_neg.continuousOn.clog fun u hu => hu
  have nR : ∀ u : ℂ, R < u.re → R < ‖u‖ := fun u hu => hu.trans_le (Complex.re_le_norm u)
  have nL : ∀ u : ℂ, u.re < -R → R < ‖u‖ := fun u hu => by
    have := Complex.abs_re_le_norm u; have := neg_abs_le u.re; linarith
  have nU : ∀ u : ℂ, R < u.im → R < ‖u‖ := fun u hu => hu.trans_le (Complex.im_le_norm u)
  have nD : ∀ u : ℂ, u.im < -R → R < ‖u‖ := fun u hu => by
    have := Complex.abs_im_le_norm u; have := neg_abs_le u.im; linarith
  have nz : ∀ u : ℂ, R < ‖u‖ → u ≠ 0 := fun u hu h => by rw [h, norm_zero] at hu; linarith
  have ul : ∀ u : ℂ, 0 < u.im → l0 u = l1 u := fun u hu => by
    apply Complex.ext
    · simp [l0, l1, Complex.log_re]
    · change (Complex.log (-u)).im = (Complex.log u - Real.pi * Complex.I).im
      rw [Complex.sub_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]; simp
  have dl : ∀ u : ℂ, u.im < 0 → l0 u = l2 u := fun u hu => by
    apply Complex.ext
    · simp [l0, l1, l2, Complex.log_re]
    · change (Complex.log (-u)).im = (Complex.log u - Real.pi * Complex.I + 2 * Real.pi * Complex.I).im
      rw [Complex.add_im, Complex.sub_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hu]; simp; ring
  refine ⟨gg l0, gg l1, R, ⟨hR, ?_, hS, ?_, inj, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hqdef]; fun_prop
  · exact fun u hu => ⟨(Complex.abs_re_le_norm u).trans_lt (hbox u hu), (Complex.abs_im_le_norm u).trans_lt (hbox u hu)⟩
  · refine hlift _ _ (c0.mono fun u hu => ?_) fun u hu => ⟨e0 u (nz u (nL u hu)), nL u hu⟩
    left; have : u.re < -R := hu; rw [Complex.neg_re]; linarith
  · refine hlift _ _ (c1.mono fun u hu => ?_) fun u hu => ⟨e1 u (nz u (nR u hu)), nR u hu⟩
    left; exact hR.trans hu
  · refine ⟨gg l1, hlift _ _ (c1.mono fun u hu => ?_) fun u hu => ⟨e1 u (nz u (nU u hu.1)), nU u hu.1⟩, ?_, ?_⟩
    · right; exact (hR.trans hu.1).ne'
    · intro u hu _
      change F _ = F _; rw [ul u (hR.trans hu.1)]
    · intro u _ _; rw [act_one]
  · refine ⟨gg l2, hlift _ _ (c2.mono fun u hu => ?_) fun u hu => ⟨e2 u (nz u (nD u hu.2)), nD u hu.2⟩, ?_, ?_⟩
    · right; have := hu.2; intro h; linarith
    · intro u hu _
      change F _ = F _; rw [dl u (by linarith [hu.2])]
    · intro u _ hu; exact hshift l1 u (e1 u (nz u (nR u hu))) (nR u hu)

/-- eigenspace of `U z` -/
noncomputable def K (z : σ → ℂ) (s : ℂ) : Submodule ℂ (σ → ℂ) := End.eigenspace ((D.U z).mulVecLin : End ℂ (σ → ℂ)) s

theorem mem_K {z : σ → ℂ} {s : ℂ} {a : σ → ℂ} : a ∈ D.K z s ↔ D.U z *ᵥ a = s • a := by rw [K, End.mem_eigenspace_iff]; rfl

theorem K_eq (z : σ → ℂ) (s : ℂ) : D.K z s = LinearMap.ker (D.B (z - s • D.e)).mulVecLin := by
  ext a; rw [mem_K, eigen_iff]; rfl

theorem K_indep (z : σ → ℂ) : iSupIndep (D.K z) := End.eigenspaces_iSupIndep _

theorem mem_Q_iff_K (z : σ → ℂ) (s : ℂ) : z - s • D.e ∈ D.Q ↔ D.K z s = ⊥ := by
  rw [K_eq, LinearMap.ker_eq_bot', Q, Set.mem_ofPred_eq, ne_eq, ← exists_mulVec_eq_zero_iff]
  push Not
  exact ⟨fun h a ha => by_contra fun h' => h a h' ha, fun h a ha h' => ha (h a h')⟩

theorem generic (T : Finset ℂ) : ∃ κ : ℂ, ∀ s ∈ T, ∀ s' ∈ T, (-s * Complex.exp (-κ)).im = (-s' * Complex.exp (-κ)).im → s = s' := by
  classical
  let bad : Finset ℝ := (T ×ˢ T).image fun x => -(x.1 - x.2).im / (x.1 - x.2).re
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset bad
  have h1 : (1 : ℂ) + τ * Complex.I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  refine ⟨-Complex.log (1 + τ * Complex.I), fun s hs s' hs' h => ?_⟩
  rw [neg_neg, Complex.exp_log h1] at h
  have h2 : (s - s').im + τ * (s - s').re = 0 := by simp at h ⊢; linarith
  by_contra hne
  by_cases h3 : (s - s').re = 0
  · rw [h3, mul_zero, add_zero] at h2
    exact hne (sub_eq_zero.mp (Complex.ext h3 h2))
  · refine hτ (Finset.mem_image.mpr ⟨(s, s'), Finset.mem_product.mpr ⟨hs, hs'⟩, ?_⟩)
    change -(s - s').im / (s - s').re = τ
    rw [div_eq_iff h3]; linarith

/-- Lemma 3: every `U z` is diagonalizable. -/
theorem diagonalizable (z : σ → ℂ) : ⨆ s, D.K z s = ⊤ := by
  classical
  have hfin : {s | D.K z s ≠ ⊥}.Finite := End.finite_hasEigenvalue ((D.U z).mulVecLin : End ℂ (σ → ℂ))
  let T := hfin.toFinset
  have hT : ∀ s, s ∈ T ↔ D.K z s ≠ ⊥ := fun s => hfin.mem_toFinset
  obtain ⟨κ, hκ⟩ := generic T
  let S := T.image fun s => -s * Complex.exp (-κ)
  have hee : Complex.exp κ * Complex.exp (-κ) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hinj : ∀ s s', -s * Complex.exp (-κ) = -s' * Complex.exp (-κ) → s = s' := fun s s' h =>
    neg_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h)
  have hq : ∀ u, z + (Complex.exp κ * u) • D.e = z - (-(Complex.exp κ * u)) • D.e := fun u => by rw [neg_smul, sub_neg_eq_add]
  have hS : ∀ u, z + (Complex.exp κ * u) • D.e ∈ D.Q ↔ u ∉ S := by
    intro u
    rw [hq, mem_Q_iff_K, ← not_iff_not, not_not, ← ne_eq, ← hT, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, by linear_combination u * hee⟩
    · rintro ⟨s, hs, rfl⟩
      have : -(Complex.exp κ * (-s * Complex.exp (-κ))) = s := by linear_combination s * hee
      rwa [this]
  obtain ⟨la, mu, R, E, htop, hbot⟩ := D.exists_ends z κ S hS (by
    intro u hu u' hu' h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hu'
    skip
    rw [hκ s hs s' hs' h])
  have hR := E.hR
  have hc := E.count hbot _ R (R + 1) 1 (by linarith) (by linarith) (fun u hu h => by
    have := (abs_lt.mp (E.box u hu).2).2; linarith [h.1]) rfl htop
  have hall : S.filter (fun u => u.im ≤ R) = S := Finset.filter_true_of_mem fun u hu => ((abs_lt.mp (E.box u hu).2).2).le
  have hbotfix : D.fixS (1 * D.c⁻¹) = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    rw [one_mul, mem_fixS] at hx
    have : D.act D.c x = x := by conv_lhs => rw [← hx]
                                 rw [act_act_inv]
    exact D.c_fix x this
  rw [hall, hbotfix, finrank_bot, zero_add, Finset.sum_image fun s _ s' _ h => hinj s s' h] at hc
  have hc2 : Fintype.card σ ≤ ∑ s ∈ T, finrank ℂ (D.K z s) := by
    refine hc.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
    rw [hq, show -(Complex.exp κ * (-s * Complex.exp (-κ))) = s by linear_combination s * hee, ← K_eq]
  have hind : iSupIndep (fun s : T => D.K z s) := (D.K_indep z).comp Subtype.coe_injective
  have h1 := hind.dfinsupp_lsum_injective
  have h2 := LinearMap.finrank_range_of_inj h1
  rw [← Submodule.iSup_eq_range_dfinsupp_lsum] at h2
  have h3 : finrank ℂ (Π₀ s : T, D.K z s) = ∑ s : T, finrank ℂ (D.K z s) := finrank_directSum (R := ℂ) (fun s : T => D.K z s)
  rw [h3, Finset.sum_coe_sort T fun s => finrank ℂ (D.K z s)] at h2
  have h4 : (⨆ s : T, D.K z s) = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by
    rw [h2, finrank_fintype_fun_eq_card]; exact hc2))
  rw [eq_top_iff, ← h4]
  exact iSup_le fun s => le_iSup (D.K z) s

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem O_mono {M N : ℕ} (h : M ≤ N) {f : MvPolynomial σ ℂ} (hf : f ∈ O σ N) : f ∈ O σ M := Ideal.pow_le_pow_right h hf

theorem O_mul {M N : ℕ} {f g : MvPolynomial σ ℂ} (hf : f ∈ O σ M) (hg : g ∈ O σ N) : f * g ∈ O σ (M + N) := by
  rw [O, pow_add]; exact Ideal.mul_mem_mul hf hg

theorem mem_O1 {f : MvPolynomial σ ℂ} : f ∈ O σ 1 ↔ eval 0 f = 0 := by rw [O, pow_one]; exact mem_O_one f

theorem mem_O2 {f : MvPolynomial σ ℂ} : f ∈ O σ 2 ↔ eval 0 f = 0 ∧ Dat.grad f 0 = 0 := by
  constructor
  · intro h
    refine ⟨mem_O1.mp (O_mono (by norm_num) h), ?_⟩
    funext s
    have h2 : pderiv s f ∈ O σ 1 := pderiv_mem_O f 1 h s
    have h3 : eval 0 (pderiv s f) = 0 := (mem_O1 (f := pderiv s f)).mp h2
    exact h3
  · rintro ⟨h0, h1⟩
    obtain ⟨c, hc⟩ : ∃ c : σ → MvPolynomial σ ℂ, f = ∑ s, c s * X s := by
      have := (mem_O_one f).mpr h0
      rw [idealOfVars] at this
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp this
      exact ⟨c, hc.symm⟩
    have hc0 : ∀ s, eval 0 (c s) = 0 := by
      intro s
      have h2 := congrFun h1 s
      simp only [Dat.grad, hc, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, Pi.zero_apply, zero_mul, add_zero] at h2
      rw [Finset.sum_eq_single s] at h2
      · simpa using h2
      · intro j _ hj; rw [pderiv_X_of_ne hj]; simp
      · simp
    rw [hc]
    refine Ideal.sum_mem _ fun s _ => ?_
    have h3 : c s ∈ O σ 1 := (mem_O1 (f := c s)).mpr (hc0 s)
    have h4 : (X s : MvPolynomial σ ℂ) ∈ O σ 1 := (mem_O1 (f := X s)).mpr (by simp)
    exact O_mul h3 h4

/-- `⟨∇f, ∇g⟩` -/
noncomputable def dg (f g : MvPolynomial σ ℂ) : MvPolynomial σ ℂ := ∑ s, pderiv s f * pderiv s g

theorem eval_dg (f g : MvPolynomial σ ℂ) (x : σ → ℂ) : eval x (dg f g) = Dat.grad f x ⬝ᵥ Dat.grad g x := by
  simp [dg, Dat.grad, dotProduct]

theorem dg_mem {M N : ℕ} {f g : MvPolynomial σ ℂ} (hf : f ∈ O σ (M + 1)) (hg : g ∈ O σ (N + 1)) : dg f g ∈ O σ (M + N) :=
  Ideal.sum_mem _ fun s _ => O_mul (pderiv_mem_O f M hf s) (pderiv_mem_O g N hg s)

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

/-- invariance under the stabilizer of `y` -/
def Inv (y : σ → ℂ) (f : MvPolynomial σ ℂ) : Prop := ∀ w, D.act w y = y → ∀ x, eval (D.act w x) f = eval x f

noncomputable def NN (y : σ → ℂ) : ℕ := max 3 (D.loc2 y).choose

theorem NN_ge3 (y : σ → ℂ) : 3 ≤ D.NN y := le_max_left _ _

theorem NN_ge (y : σ → ℂ) : 2 ≤ D.NN y := le_trans (by norm_num) (D.NN_ge3 y)

theorem NN_spec (y : σ → ℂ) (φ : MvPolynomial σ ℂ) (h : tr y (aeval D.p φ) ∈ O σ (D.NN y)) : grad φ (D.P y) = 0 :=
  (D.loc2 y).choose_spec _ (le_max_right _ _) φ h

open Classical in
noncomputable def lin (y : σ → ℂ) (f : MvPolynomial σ ℂ) : σ → ℂ :=
  if h : ∃ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) - f ∈ O σ (D.NN y) then grad h.choose (D.P y) else 0

variable {D} {y : σ → ℂ}

theorem grad_sub' (f g : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (f - g) x = grad f x - grad g x := by
  funext s; simp [grad]

theorem grad_add (f g : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (f + g) x = grad f x + grad g x := by
  funext s; simp [grad]

theorem grad_mul (f g : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (f * g) x = eval x f • grad g x + eval x g • grad f x := by
  funext s; simp [grad]

theorem grad_C (a : ℂ) (x : σ → ℂ) : grad (C a) x = 0 := by
  funext s; simp [grad]

theorem tr_sub (y : σ → ℂ) (f g : MvPolynomial σ ℂ) : tr y (f - g) = tr y f - tr y g := map_sub _ _ _

theorem tr_add (y : σ → ℂ) (f g : MvPolynomial σ ℂ) : tr y (f + g) = tr y f + tr y g := map_add _ _ _

theorem lin_eq {f φ : MvPolynomial σ ℂ} (h : tr y (aeval D.p φ) - f ∈ O σ (D.NN y)) : D.lin y f = grad φ (D.P y) := by
  have h' : ∃ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) - f ∈ O σ (D.NN y) := ⟨φ, h⟩
  rw [lin, dif_pos h', ← sub_eq_zero, ← grad_sub']
  refine D.NN_spec y _ ?_
  have := Ideal.sub_mem _ h'.choose_spec h
  rw [map_sub, tr_sub]
  convert this using 1; ring

theorem lin_ex {f : MvPolynomial σ ℂ} (hf : D.Inv y f) : ∃ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) - f ∈ O σ (D.NN y) ∧ D.lin y f = grad φ (D.P y) := by
  obtain ⟨φ, h⟩ := D.loc1 y (D.NN y) f hf
  exact ⟨φ, h, lin_eq h⟩

theorem Inv.sub {f g : MvPolynomial σ ℂ} (hf : D.Inv y f) (hg : D.Inv y g) : D.Inv y (f - g) := fun w hw x => by
  rw [map_sub, map_sub, hf w hw, hg w hw]

theorem Inv.mul {f g : MvPolynomial σ ℂ} (hf : D.Inv y f) (hg : D.Inv y g) : D.Inv y (f * g) := fun w hw x => by
  rw [map_mul, map_mul, hf w hw, hg w hw]

theorem Inv.C (a : ℂ) : D.Inv y (C a) := fun w _ x => by rw [eval_C, eval_C]

theorem Inv.sum {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℂ} (h : ∀ i ∈ s, D.Inv y (f i)) : D.Inv y (∑ i ∈ s, f i) := fun w hw x => by
  rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi w hw x

theorem Inv.dg {f g : MvPolynomial σ ℂ} (hf : D.Inv y f) (hg : D.Inv y g) : D.Inv y (dg f g) := fun w hw x => by
  rw [eval_dg, eval_dg, D.grad_inv f w (hf w hw), D.grad_inv g w (hg w hw), D.dot_act]

theorem Inv.tr {φ : MvPolynomial σ ℂ} : D.Inv y (tr y (aeval D.p φ)) := fun w hw x => by
  rw [eval_tr, eval_tr, eval_aeval, eval_aeval]
  have : D.act w x + y = D.act w (x + y) := by rw [map_add, hw]
  rw [this]
  exact congrArg (fun z => eval z φ) (D.P_act w (x + y))

theorem lin_tr (φ : MvPolynomial σ ℂ) : D.lin y (tr y (aeval D.p φ)) = grad φ (D.P y) := lin_eq (by rw [sub_self]; exact Ideal.zero_mem _)

theorem lin_add {f g : MvPolynomial σ ℂ} (hf : D.Inv y f) (hg : D.Inv y g) : D.lin y (f + g) = D.lin y f + D.lin y g := by
  obtain ⟨φ, h1, h2⟩ := lin_ex hf
  obtain ⟨ψ, h3, h4⟩ := lin_ex hg
  rw [h2, h4, ← grad_add]
  refine lin_eq ?_
  rw [map_add, tr_add]
  convert Ideal.add_mem _ h1 h3 using 1; ring

theorem lin_mul {f g : MvPolynomial σ ℂ} (hf : D.Inv y f) (hg : D.Inv y g) :
    D.lin y (f * g) = eval 0 f • D.lin y g + eval 0 g • D.lin y f := by
  obtain ⟨φ, h1, h2⟩ := lin_ex hf
  obtain ⟨ψ, h3, h4⟩ := lin_ex hg
  have e : ∀ {f φ : MvPolynomial σ ℂ}, tr y (aeval D.p φ) - f ∈ O σ (D.NN y) → eval 0 f = eval (D.P y) φ := fun {f φ} h => by
    have := mem_O1.mp (O_mono (by have := D.NN_ge y; omega) h)
    rw [map_sub, eval_tr, zero_add, eval_aeval, sub_eq_zero] at this
    exact this.symm
  rw [h2, h4, e h1, e h3, ← grad_mul]
  refine lin_eq ?_
  rw [map_mul, tr_mul]
  convert Ideal.add_mem _ (Ideal.mul_mem_right (tr y (aeval D.p ψ)) _ h1) (Ideal.mul_mem_left _ f h3) using 1; ring

theorem lin_O {f : MvPolynomial σ ℂ} (hf : f ∈ O σ (D.NN y)) : D.lin y f = 0 := by
  rw [lin_eq (φ := 0), show (0 : MvPolynomial σ ℂ) = C 0 by simp, grad_C]
  rw [map_zero, tr, map_zero, zero_sub]; exact (Ideal.neg_mem_iff _).mpr hf

theorem lin_C (a : ℂ) : D.lin y (C a) = 0 := by
  rw [lin_eq (φ := C a), grad_C]
  rw [aeval_C, tr, algebraMap_eq, aeval_C, algebraMap_eq, sub_self]; exact Ideal.zero_mem _

theorem lin_smul (a : ℂ) {f : MvPolynomial σ ℂ} (hf : D.Inv y f) : D.lin y (C a * f) = a • D.lin y f := by
  rw [lin_mul (Inv.C a) hf, lin_C, smul_zero, add_zero, eval_C]

theorem lin_sub {f g : MvPolynomial σ ℂ} (hf : D.Inv y f) (hg : D.Inv y g) : D.lin y (f - g) = D.lin y f - D.lin y g := by
  have := lin_add (hf.sub hg) hg
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem lin_sum {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℂ} (h : ∀ i ∈ s, D.Inv y (f i)) :
    D.lin y (∑ i ∈ s, f i) = ∑ i ∈ s, D.lin y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, show (0 : MvPolynomial σ ℂ) = C 0 by simp, lin_C]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add (h a (Finset.mem_insert_self _ _)) (Inv.sum fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem lin_grad {f : MvPolynomial σ ℂ} (hf : D.Inv y f) : (D.J y)ᵀ *ᵥ D.lin y f = grad f 0 := by
  obtain ⟨φ, h1, h2⟩ := lin_ex hf
  have h3 := (mem_O2.mp (O_mono (D.NN_ge y) h1)).2
  rw [grad_sub', sub_eq_zero, grad_tr, zero_add, grad_comp] at h3
  rw [h2, ← h3]

theorem lin_dg {f g : MvPolynomial σ ℂ} (hf : D.Inv y f) (hg : D.Inv y g) (hf2 : f ∈ O σ 2) (hg2 : g ∈ O σ 2) (k : σ) :
    D.lin y (dg f g) k = ∑ i, ∑ j, D.lin y f i * D.lin y g j * grad (D.Bp i j) (D.P y) k := by
  have hK : ∀ {f : MvPolynomial σ ℂ}, D.Inv y f → f ∈ O σ 2 → D.B (D.P y) *ᵥ D.lin y f = 0 := fun {f} h h2 =>
    (D.ker_B y _).mpr (by rw [lin_grad h, (mem_O2.mp h2).2])
  have hKf := hK hf hf2
  have hKg := hK hg hg2
  obtain ⟨φ, h1, h2⟩ := lin_ex hf
  obtain ⟨ψ, h3, h4⟩ := lin_ex hg
  let Φ : MvPolynomial σ ℂ := ∑ i, ∑ j, pderiv i φ * pderiv j ψ * D.Bp i j
  have hNN := D.NN_ge y
  obtain ⟨M, hM⟩ : ∃ M, D.NN y = M + 1 := ⟨D.NN y - 1, by omega⟩
  have e1 : tr y (aeval D.p Φ) = dg (tr y (aeval D.p φ)) (tr y (aeval D.p ψ)) := by
    refine pext fun x => ?_
    rw [eval_dg, grad_tr, grad_tr, grad_comp, grad_comp, eval_tr, eval_aeval]
    change eval (D.P (x + y)) Φ = _
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, ← B_P]
    simp only [Φ, map_sum, map_mul, dotProduct, mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have := congrFun (congrFun (D.B_symm (D.P (x + y))) i) j
    rw [transpose_apply] at this
    rw [this]; simp only [grad, B, of_apply]; ring
  have e2 : tr y (aeval D.p Φ) - dg f g ∈ O σ (D.NN y) := by
    have : tr y (aeval D.p Φ) - dg f g = dg (tr y (aeval D.p φ) - f) (tr y (aeval D.p ψ)) + dg f (tr y (aeval D.p ψ) - g) := by
      rw [e1]; simp only [dg, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [this]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.sum_mem _ fun s _ => ?_
      rw [hM]
      refine O_mul (pderiv_mem_O _ M (hM ▸ h1) s) (mem_O1.mpr ?_)
      have h5 := (mem_O2.mp (O_mono hNN h3)).2
      rw [grad_sub', (mem_O2.mp hg2).2, sub_zero] at h5
      exact congrFun h5 s
    · refine Ideal.sum_mem _ fun s _ => ?_
      rw [hM, add_comm]
      exact O_mul (pderiv_mem_O _ 1 hf2 s) (pderiv_mem_O _ M (hM ▸ h3) s)
  rw [lin_eq e2]
  have hB : ∀ i j, eval (D.P y) (D.Bp i j) = D.B (D.P y) i j := fun _ _ => rfl
  have hB' : ∀ i j, D.B (D.P y) i j = D.B (D.P y) j i := fun i j => (congrFun (congrFun (D.B_symm (D.P y)) i) j).symm
  have hg0 : ∀ i, ∑ j, D.B (D.P y) i j * D.lin y g j = 0 := fun i => congrFun hKg i
  have hf0 : ∀ j, ∑ i, D.B (D.P y) i j * D.lin y f i = 0 := fun j => by
    simp only [hB' _ j]; exact congrFun hKf j
  have hφ : ∀ i, eval (D.P y) (pderiv i φ) = D.lin y f i := fun i => by rw [h2]; rfl
  have hψ : ∀ i, eval (D.P y) (pderiv i ψ) = D.lin y g i := fun i => by rw [h4]; rfl
  simp only [Φ, grad, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hφ, hψ, hB]
  simp only [Finset.sum_add_distrib, mul_add]
  have z1 : ∑ i, ∑ j, D.B (D.P y) i j * (D.lin y f i * eval (D.P y) (pderiv k (pderiv j ψ))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hf0 j
    rw [← zero_mul (eval (D.P y) (pderiv k (pderiv j ψ))), ← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have z2 : ∑ i, ∑ j, D.B (D.P y) i j * (D.lin y g j * eval (D.P y) (pderiv k (pderiv i φ))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← zero_mul (eval (D.P y) (pderiv k (pderiv i φ))), ← hg0 i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [z1, z2, add_zero, add_zero]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem euler {m : ℕ} {f : MvPolynomial σ ℂ} (hf : f ∈ O σ m) : ∑ s, X s * pderiv s f - C (m : ℂ) * f ∈ O σ (m + 1) := by
  let Eu : MvPolynomial σ ℂ → MvPolynomial σ ℂ := fun f => ∑ s, X s * pderiv s f
  have hadd : ∀ a b, Eu (a + b) = Eu a + Eu b := fun a b => by simp [Eu, mul_add, Finset.sum_add_distrib]
  have hmul : ∀ a b, Eu (a * b) = a * Eu b + b * Eu a := fun a b => by
    simp only [Eu, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hX : ∀ i, Eu (X i) = X i := fun i => by
    simp only [Eu]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj), mul_zero]
    · simp
  have hO : ∀ a, Eu a ∈ O σ 1 := fun a => Ideal.sum_mem _ fun s _ => Ideal.mul_mem_right _ _ ((mem_O1 (f := X s)).mpr (by simp))
  have h1 : ∀ b, b ∈ O σ 1 → Eu b - b ∈ O σ 2 := by
    intro b hb
    rw [O, pow_one, idealOfVars] at hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨i, rfl⟩; rw [hX, sub_self]; exact Ideal.zero_mem _
    · simp [Eu]
    · intro a b _ _ ha hb; rw [hadd]; convert Ideal.add_mem _ ha hb using 1; ring
    · intro a b hb' hb
      have hb2 : b ∈ O σ 1 := by rw [O, pow_one]; exact hb'
      rw [smul_eq_mul, hmul]
      have h2 : b * Eu a ∈ O σ (1 + 1) := O_mul hb2 (hO a)
      convert Ideal.add_mem _ (Ideal.mul_mem_left _ a hb) h2 using 1; ring
  induction m generalizing f with
  | zero => simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero]; exact hO f
  | succ m ih =>
    rw [O, pow_succ] at hf
    change Eu f - _ ∈ _
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      have hb' : b ∈ O σ 1 := by rw [O, pow_one]; exact hb
      have e1 := O_mul (ih ha) hb'
      have e2 := O_mul (M := m) ha (h1 b hb')
      rw [hmul]
      convert Ideal.add_mem _ e1 e2 using 1
      simp only [Eu]; push_cast; rw [map_add, map_one]; ring
    · intro a b ha hb; rw [hadd]; convert Ideal.add_mem _ ha hb using 1; ring

theorem split2 (f : MvPolynomial σ ℂ) : ∃ (n : ℕ) (a b : Fin n → MvPolynomial σ ℂ), ∀ u v, eval (u + v) f = ∑ i, eval u (a i) * eval v (b i) := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨1, fun _ => C r, fun _ => 1, fun u v => by simp⟩
  | add p q hp hq =>
    obtain ⟨n, a, b, h⟩ := hp
    obtain ⟨m, a', b', h'⟩ := hq
    exact ⟨n + m, Fin.append a a', Fin.append b b', fun u v => by rw [map_add, h, h', Fin.sum_univ_add]; simp⟩
  | mul_X p s hp =>
    obtain ⟨n, a, b, h⟩ := hp
    refine ⟨n + n, Fin.append (fun i => a i * X s) a, Fin.append b (fun i => b i * X s), fun u v => ?_⟩
    rw [map_mul, h, Fin.sum_univ_add, eval_X, Pi.add_apply, mul_add, Finset.sum_mul, Finset.sum_mul]
    simp only [Fin.append_left, Fin.append_right, map_mul, eval_X]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

/-- `α` is a root of a reflection that fixes `y` -/
def Rt (y : σ → ℂ) (s : W) (α : σ → ℂ) : Prop :=
  D.act s y = y ∧ α ≠ 0 ∧ α ⬝ᵥ α ≠ 0 ∧ ∀ x, D.act s x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α

theorem stab' (y : σ → ℂ) (g : W) (hg : D.act g y = y) : g ∈ Subgroup.closure {s : W | ∃ α, D.Rt y s α} := by
  refine Subgroup.closure_mono ?_ (D.stab y g hg)
  rintro s ⟨hs, α, hα, h⟩
  let a : σ → ℂ := fun i => (α i : ℂ)
  have haa : a ⬝ᵥ a = ((α ⬝ᵥ α : ℝ) : ℂ) := by simp [a, dotProduct]
  have hα2 : α ⬝ᵥ α ≠ 0 := fun h => hα (dotProduct_self_eq_zero.mp h)
  refine ⟨a, hs, fun h => hα (funext fun i => by simpa [a] using congrFun h i), by rw [haa]; exact_mod_cast hα2, fun x => ?_⟩
  have hreal : ∀ t : σ → ℝ, D.act s (fun i => (t i : ℂ)) = (fun i => (t i : ℂ)) - (2 * (a ⬝ᵥ fun i => (t i : ℂ)) / (a ⬝ᵥ a)) • a := by
    intro t
    have h1 := h t
    funext i
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) (congrFun h1 i)
    have e1 : (a ⬝ᵥ fun i => (t i : ℂ)) = ((α ⬝ᵥ t : ℝ) : ℂ) := by simp [a, dotProduct]
    rw [haa, e1]
    simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    simp only [act_apply, R, mulVec, dotProduct, map_apply, a]
    push_cast at h2 ⊢
    exact h2
  have hx : x = (fun i => ((x i).re : ℂ)) + Complex.I • (fun i => ((x i).im : ℂ)) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_comm]; exact (Complex.re_add_im _).symm
  rw [hx, map_add, map_smul, hreal, hreal, dotProduct_add, dotProduct_smul, smul_eq_mul]
  funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- a splitting projection for the stabilizer of `y` -/
structure Spl (y : σ → ℂ) (q : Matrix σ σ ℂ) : Prop where
  idem : q * q = q
  symm : qᵀ = q
  comm : ∀ g, D.act g y = y → q * D.R g = D.R g * q
  root : ∀ s α, D.Rt y s α → q *ᵥ α = α ∨ q *ᵥ α = 0

variable {D} {y : σ → ℂ}

theorem Inv.sub_q {f : MvPolynomial σ ℂ} (h : D.Inv y f) {q : Matrix σ σ ℂ} (hc : ∀ g, D.act g y = y → q * D.R g = D.R g * q) :
    D.Inv y (NCL.sub q f) := fun w hw x => by
  rw [eval_sub, eval_sub, act_apply, mulVec_mulVec, hc w hw, ← mulVec_mulVec]; exact h w hw _

/-- the action on one block only leaves invariants fixed -/
theorem Spl.part {q : Matrix σ σ ℂ} (hq : D.Spl y q) {f : MvPolynomial σ ℂ} (hf : D.Inv y f) :
    ∀ g, D.act g y = y → ∀ x x', eval (q *ᵥ (D.act g x) + (1 - q) *ᵥ x') f = eval (q *ᵥ x + (1 - q) *ᵥ x') f := by
  intro g hg
  have hmem := D.stab' y g hg
  have key : ∀ g ∈ Subgroup.closure {s : W | ∃ α, D.Rt y s α}, ∀ x x', eval (q *ᵥ (D.act g x) + (1 - q) *ᵥ x') f = eval (q *ᵥ x + (1 - q) *ᵥ x') f := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | one => intro x x'; rw [act_one]
    | mul a b _ _ ha hb => intro x x'; rw [act_mul, ha, hb]
    | inv a _ ha => intro x x'; have := ha (D.act a⁻¹ x) x'; rw [act_act_inv] at this; exact this.symm
    | mem s hs =>
      obtain ⟨α, hs⟩ := hs
      intro x x'
      have hid : ∀ v, q *ᵥ (q *ᵥ v) = q *ᵥ v := fun v => by rw [mulVec_mulVec, hq.idem]
      have hsy : ∀ u v, u ⬝ᵥ (q *ᵥ v) = (q *ᵥ u) ⬝ᵥ v := fun u v => by rw [dotProduct_mulVec, ← mulVec_transpose, hq.symm]
      rcases hq.root s α hs with h | h
      · have h1 : D.act s (q *ᵥ x + (1 - q) *ᵥ x') = q *ᵥ (D.act s x) + (1 - q) *ᵥ x' := by
          rw [hs.2.2.2, hs.2.2.2, mulVec_sub, mulVec_smul, h]
          have : α ⬝ᵥ (q *ᵥ x + (1 - q) *ᵥ x') = α ⬝ᵥ x := by
            rw [dotProduct_add, hsy, h, sub_mulVec, one_mulVec, dotProduct_sub, hsy, h, sub_self, add_zero]
          rw [this]; abel
        rw [← h1]; exact hf s hs.1 _
      · rw [hs.2.2.2, mulVec_sub, mulVec_smul, h, smul_zero, sub_zero]
  exact key g hmem

theorem Spl.lin_split {q : Matrix σ σ ℂ} (hq : D.Spl y q) {f : MvPolynomial σ ℂ} (hf : D.Inv y f) :
    D.lin y f = D.lin y (NCL.sub q f) + D.lin y (NCL.sub (1 - q) f) := by
  classical
  obtain ⟨n, a, b, hab⟩ := split2 f
  let G := Finset.univ.filter fun w : W => D.act w y = y
  have hG1 : (1 : W) ∈ G := by simp [G, D.act_one]
  have hGmem : ∀ {w}, w ∈ G ↔ D.act w y = y := by simp [G]
  have hGc : (G.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨1, hG1⟩).ne'
  have hc' : ∀ g, D.act g y = y → (1 - q) * D.R g = D.R g * (1 - q) := fun g hg => by rw [sub_mul, mul_sub, one_mul, mul_one, hq.comm g hg]
  let av : MvPolynomial σ ℂ → MvPolynomial σ ℂ := fun f => C (G.card : ℂ)⁻¹ * ∑ w ∈ G, NCL.sub (D.R w) f
  have hav : ∀ f, D.Inv y (av f) := by
    intro f u hu x
    simp only [av, map_mul, map_sum, eval_sub, eval_C]
    congr 1
    refine Finset.sum_bij (fun w _ => w * u) ?_ ?_ ?_ ?_
    · intro w hw; rw [hGmem] at hw ⊢; rw [act_mul, hu, hw]
    · intro w _ w' _ h; exact mul_right_cancel h
    · intro w hw; refine ⟨w * u⁻¹, ?_, by group⟩
      rw [hGmem] at hw ⊢; rw [act_mul]
      have : D.act u⁻¹ y = y := by conv_lhs => rw [← hu]
                                   rw [act_inv_act]
      rw [this, hw]
    · intro w _; rw [R_mul, ← mulVec_mulVec]; rfl
  have hinvG : ∀ {w}, w ∈ G → D.act w y = y := fun h => hGmem.mp h
  have key : ∀ u v, eval (q *ᵥ u + (1 - q) *ᵥ v) f = ∑ i, eval (q *ᵥ u) (av (a i)) * eval ((1 - q) *ᵥ v) (av (b i)) := by
    intro u v
    have hv : ∀ g, D.act g y = y → ∀ x x', eval (q *ᵥ x + (1 - q) *ᵥ (D.act g x')) f = eval (q *ᵥ x + (1 - q) *ᵥ x') f := by
      intro g hg x x'
      have h1 := hq.part hf g hg (D.act g⁻¹ x) (D.act g x')
      rw [act_act_inv] at h1
      have h2 : q *ᵥ (D.act g⁻¹ x) + (1 - q) *ᵥ x' = D.act g⁻¹ (q *ᵥ x + (1 - q) *ᵥ (D.act g x')) := by
        have hg' : D.act g⁻¹ y = y := by conv_lhs => rw [← hg]
                                         rw [act_inv_act]
        rw [map_add, act_apply, act_apply, act_apply, mulVec_mulVec, hq.comm _ hg', ← mulVec_mulVec, mulVec_mulVec _ (D.R g⁻¹) (1 - q), ← hc' _ hg',
          ← mulVec_mulVec, ← act_apply _ g⁻¹ (D.act g x'), act_inv_act]
      have hg' : D.act g⁻¹ y = y := by conv_lhs => rw [← hg]
                                       rw [act_inv_act]
      have h3 := hq.part hf g⁻¹ hg' x x'
      rw [← h3, h2, hf g⁻¹ hg']
    have h1 : ∀ g ∈ G, ∀ g' ∈ G, eval (q *ᵥ u + (1 - q) *ᵥ v) f = ∑ i, eval (D.R g *ᵥ (q *ᵥ u)) (a i) * eval (D.R g' *ᵥ ((1 - q) *ᵥ v)) (b i) := by
      intro g hg g' hg'
      rw [← hab, ← hq.part hf g (hinvG hg), ← hv g' (hinvG hg')]
      rw [act_apply, act_apply, mulVec_mulVec, mulVec_mulVec, hq.comm g (hinvG hg), hc' g' (hinvG hg'), ← mulVec_mulVec, ← mulVec_mulVec]
    have h2 : ∑ g ∈ G, ∑ g' ∈ G, eval (q *ᵥ u + (1 - q) *ᵥ v) f = ∑ i, (∑ g ∈ G, eval (D.R g *ᵥ (q *ᵥ u)) (a i)) * (∑ g' ∈ G, eval (D.R g' *ᵥ ((1 - q) *ᵥ v)) (b i)) := by
      rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun g' hg' => h1 g hg g' hg']
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm]
    simp only [Finset.sum_const, nsmul_eq_mul] at h2
    simp only [av, map_mul, map_sum, eval_sub, eval_C]
    have h3 : ∀ A B : ℂ, (G.card : ℂ)⁻¹ * A * ((G.card : ℂ)⁻¹ * B) = ((G.card : ℂ)⁻¹ * (G.card : ℂ)⁻¹) * (A * B) := fun A B => by ring
    simp only [h3, ← Finset.mul_sum, ← h2]
    field_simp
  let A := fun i => NCL.sub q (av (a i))
  let B := fun i => NCL.sub (1 - q) (av (b i))
  have hA : ∀ i, D.Inv y (A i) := fun i => (hav _).sub_q hq.comm
  have hB : ∀ i, D.Inv y (B i) := fun i => (hav _).sub_q hc'
  have e1 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.idem, sub_self]
  have e2 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.idem, sub_self]
  have e3 : (1 - q) * (1 - q) = 1 - q := by rw [mul_sub, mul_one, e1, sub_zero]
  have f0 : f = ∑ i, A i * B i := pext fun x => by
    have := key x x
    rw [← add_mulVec, add_sub_cancel, one_mulVec] at this
    rw [this]; simp only [map_sum, map_mul, A, B, eval_sub]
  have f1 : NCL.sub q f = ∑ i, A i * C (eval 0 (B i)) := pext fun x => by
    have := key (q *ᵥ x) (q *ᵥ x)
    rw [← add_mulVec, add_sub_cancel, one_mulVec, mulVec_mulVec, mulVec_mulVec, hq.idem, e1, zero_mulVec] at this
    rw [eval_sub, this]; simp only [map_sum, map_mul, A, B, eval_sub, eval_C, mulVec_zero]
  have f2 : NCL.sub (1 - q) f = ∑ i, C (eval 0 (A i)) * B i := pext fun x => by
    have := key ((1 - q) *ᵥ x) ((1 - q) *ᵥ x)
    rw [← add_mulVec, add_sub_cancel, one_mulVec, mulVec_mulVec, mulVec_mulVec, e3, e2, zero_mulVec] at this
    rw [eval_sub, this]; simp only [map_sum, map_mul, A, B, eval_sub, eval_C, mulVec_zero]
  rw [f1, f2, lin_sum fun i _ => (hA i).mul (Inv.C _), lin_sum fun i _ => (Inv.C _).mul (hB i)]
  conv_lhs => rw [f0]
  rw [lin_sum fun i _ => (hA i).mul (hB i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin_mul (hA i) (hB i), lin_mul (hA i) (Inv.C _), lin_mul (Inv.C _) (hB i), lin_C, lin_C, eval_C, eval_C, smul_zero, smul_zero]
  abel

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def hs (f : MvPolynomial σ ℂ) : Matrix σ σ ℂ := Matrix.of fun s t => Dat.grad (pderiv s f) 0 t

theorem hs_O3 {f : MvPolynomial σ ℂ} (h : f ∈ O σ 3) : hs f = 0 := by
  ext s t; exact congrFun (mem_O2.mp (pderiv_mem_O f 2 h s)).2 t

theorem hs_sub' (f g : MvPolynomial σ ℂ) : hs (f - g) = hs f - hs g := by
  ext s t; simp [hs, Dat.grad]

theorem pderiv_comm' (s t : σ) (f : MvPolynomial σ ℂ) : pderiv s (pderiv t f) = pderiv t (pderiv s f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, pderiv_X]
    have : ∀ a b c : σ, pderiv a ((Pi.single b 1 : σ → MvPolynomial σ ℂ) c) = 0 := fun a b c => by
      by_cases h : c = b
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, map_zero]
    simp only [this]; ring

theorem hs_symm (f : MvPolynomial σ ℂ) : (hs f)ᵀ = hs f := by
  ext s t; simp only [hs, transpose_apply, of_apply, Dat.grad]; rw [pderiv_comm']

theorem hs_sub (A : Matrix σ σ ℂ) (f : MvPolynomial σ ℂ) : hs (sub A f) = Aᵀ * hs f * A := by
  have h1 : ∀ s, pderiv s (sub A f) = ∑ i, C (A i s) * sub A (pderiv i f) := fun s => pext fun x => by
    have := congrFun (Dat.grad_sub A f x) s
    rw [show eval x (pderiv s (sub A f)) = _ from this]
    simp [mulVec, dotProduct, eval_sub, Dat.grad]
  ext s t
  have h2 : Dat.grad (pderiv s (sub A f)) 0 t = ∑ i, A i s * (Aᵀ *ᵥ Dat.grad (pderiv i f) 0) t := by
    rw [h1]
    simp only [Dat.grad, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := congrFun (Dat.grad_sub A (pderiv i f) 0) t
    rw [mulVec_zero] at h3
    rw [pderiv_C_mul, map_mul, eval_C]
    exact congrArg _ h3
  change Dat.grad (pderiv s (sub A f)) 0 t = _
  rw [h2, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_apply, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [hs, mul_comm]

theorem taylor {f : MvPolynomial σ ℂ} (h : f ∈ O σ 2) (s : σ) : pderiv s f - ∑ t, C (hs f s t) * X t ∈ O σ 2 := by
  rw [mem_O2]
  constructor
  · rw [map_sub, map_sum]
    have := congrFun (mem_O2.mp h).2 s
    rw [show eval 0 (pderiv s f) = 0 from this]; simp
  · rw [Dat.grad_sub', sub_eq_zero]
    funext t
    have : Dat.grad (∑ t, C (hs f s t) * X t) 0 t = hs f s t := by
      rw [Dat.grad, map_sum, map_sum, Finset.sum_eq_single t]
      · simp [pderiv_C_mul]
      · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj]; simp
      · simp
    rw [this]; rfl

theorem sub_sub (A B : Matrix σ σ ℂ) (f : MvPolynomial σ ℂ) : sub A (sub B f) = sub (B * A) f := pext fun x => by
  rw [eval_sub, eval_sub, eval_sub, mulVec_mulVec]

theorem aeval_mulVec {A : Matrix σ σ ℂ} {x : σ → ℂ} {μ : ℂ} (h : A *ᵥ x = μ • x) (p : Polynomial ℂ) :
    Polynomial.aeval A p *ᵥ x = p.eval μ • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hn : ∀ n : ℕ, A ^ n *ᵥ x = μ ^ n • x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← mulVec_mulVec, hn, mul_smul, Matrix.algebraMap_eq_diagonal]
    funext i; simp [mulVec_diagonal]

theorem aeval_symm {A : Matrix σ σ ℂ} (h : Aᵀ = A) (p : Polynomial ℂ) : (Polynomial.aeval A p)ᵀ = Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, transpose_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, transpose_mul, transpose_pow, h, Matrix.algebraMap_eq_diagonal, diagonal_transpose]
    exact (Algebra.commutes a (A ^ n)).symm

theorem aeval_comm {A R : Matrix σ σ ℂ} (h : A * R = R * A) (p : Polynomial ℂ) : Polynomial.aeval A p * R = R * Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    have h1 : A ^ n * R = R * A ^ n := (Commute.pow_left (show Commute A R from h) n).eq
    rw [Polynomial.aeval_monomial, mul_assoc, h1, ← mul_assoc, Algebra.commutes, mul_assoc]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

open Classical in
noncomputable def Gy (y : σ → ℂ) : Finset W := Finset.univ.filter fun w => D.act w y = y

noncomputable def Ey (y : σ → ℂ) : Matrix σ σ ℂ := ((D.Gy y).card : ℂ)⁻¹ • ∑ g ∈ D.Gy y, D.R g

variable {D} {y : σ → ℂ}

theorem mem_Gy {w : W} : w ∈ D.Gy y ↔ D.act w y = y := by simp [Gy]

theorem one_Gy : (1 : W) ∈ D.Gy y := mem_Gy.mpr (D.act_one y)

theorem card_Gy : ((D.Gy y).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨1, one_Gy⟩).ne'

theorem mul_Gy {a b : W} (ha : a ∈ D.Gy y) (hb : b ∈ D.Gy y) : a * b ∈ D.Gy y := by
  rw [mem_Gy] at *; rw [act_mul, hb, ha]

theorem inv_Gy {a : W} (ha : a ∈ D.Gy y) : a⁻¹ ∈ D.Gy y := by
  rw [mem_Gy] at *; have := D.act_inv_act a y; rwa [ha] at this

theorem R_Ey {g : W} (hg : g ∈ D.Gy y) : D.R g * D.Ey y = D.Ey y := by
  rw [Ey, mul_smul_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_bij (fun a _ => g * a) (fun a ha => mul_Gy hg ha) (fun a _ b _ h => mul_left_cancel h) (fun a ha => ⟨g⁻¹ * a, mul_Gy (inv_Gy hg) ha, by group⟩) (fun a _ => (R_mul _ _ _).symm)

theorem Ey_R {g : W} (hg : g ∈ D.Gy y) : D.Ey y * D.R g = D.Ey y := by
  rw [Ey, smul_mul_assoc, Finset.sum_mul]; congr 1
  refine Finset.sum_bij (fun a _ => a * g) (fun a ha => mul_Gy ha hg) (fun a _ b _ h => mul_right_cancel h) (fun a ha => ⟨a * g⁻¹, mul_Gy ha (inv_Gy hg), by group⟩) (fun a _ => (R_mul _ _ _).symm)

theorem Ey_symm : (D.Ey y)ᵀ = D.Ey y := by
  rw [Ey, transpose_smul, transpose_sum]; congr 1
  refine Finset.sum_bij (fun a _ => a⁻¹) (fun a ha => inv_Gy ha) (fun a _ b _ h => inv_injective h) (fun a ha => ⟨a⁻¹, inv_Gy ha, inv_inv a⟩) (fun a _ => (R_inv _ _).symm)

theorem Ey_fix {v : σ → ℂ} (h : ∀ g, D.act g y = y → D.act g v = v) : D.Ey y *ᵥ v = v := by
  rw [Ey, smul_mulVec, sum_mulVec, Finset.sum_congr rfl fun g hg => show D.R g *ᵥ v = v from h g (mem_Gy.mp hg), Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ card_Gy, one_smul]

theorem fix_Ey (v : σ → ℂ) : ∀ g, D.act g y = y → D.act g (D.Ey y *ᵥ v) = D.Ey y *ᵥ v := fun g hg => by
  rw [act_apply, mulVec_mulVec, R_Ey (mem_Gy.mpr hg)]

theorem Rt.neg {s : W} {α : σ → ℂ} (h : D.Rt y s α) : D.act s α = -α := by
  rw [h.2.2.2, mul_div_assoc, div_self h.2.2.1, mul_one, two_smul]; abel

theorem Rt.perp {s : W} {α u : σ → ℂ} (h : D.Rt y s α) (hu : ∀ g, D.act g y = y → D.act g u = u) : α ⬝ᵥ u = 0 := by
  have h1 := hu s h.1
  rw [h.2.2.2, sub_eq_self] at h1
  have h2 := (smul_eq_zero.mp h1).resolve_right h.2.1
  rw [div_eq_zero_iff] at h2
  simpa using h2.resolve_right h.2.2.1

theorem Rt.Ey {s : W} {α : σ → ℂ} (h : D.Rt y s α) : D.Ey y *ᵥ α = 0 := by
  have h1 : D.Ey y *ᵥ (D.act s α) = D.Ey y *ᵥ α := by rw [act_apply, mulVec_mulVec, Ey_R (mem_Gy.mpr h.1)]
  rw [h.neg, mulVec_neg] at h1
  funext i; have := congrFun h1 i
  simp only [Pi.neg_apply, Pi.zero_apply] at *
  linear_combination (-1/2 : ℂ) * this

theorem ext_span {M M' : Matrix σ σ ℂ} (h1 : ∀ v, (∀ g, D.act g y = y → D.act g v = v) → M *ᵥ v = M' *ᵥ v)
    (h2 : ∀ s α, D.Rt y s α → M *ᵥ α = M' *ᵥ α) : M = M' := by
  let T : Submodule ℂ (σ → ℂ) := LinearMap.ker (M - M').mulVecLin
  have hT : ∀ v, v ∈ T ↔ M *ᵥ v = M' *ᵥ v := fun v => by simp [T, sub_mulVec, sub_eq_zero]
  have key : ∀ g ∈ Subgroup.closure {s : W | ∃ α, D.Rt y s α}, ∀ v, v - D.act g v ∈ T := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | one => intro v; rw [act_one, sub_self]; exact T.zero_mem
    | mul a b _ _ ha hb =>
      intro v; rw [act_mul]
      have := T.add_mem (hb v) (ha (D.act b v))
      convert this using 1; abel
    | inv a _ ha =>
      intro v; have := T.neg_mem (ha (D.act a⁻¹ v)); rw [act_act_inv] at this; convert this using 1; abel
    | mem s hs =>
      obtain ⟨α, hs⟩ := hs
      intro v; rw [hs.2.2.2, sub_sub_cancel]; exact T.smul_mem _ ((hT α).mpr (h2 s α hs))
  have hall : ∀ v, v ∈ T := by
    intro v
    have e1 : D.Ey y *ᵥ v ∈ T := (hT _).mpr (h1 _ (fix_Ey v))
    have e2 : v - D.Ey y *ᵥ v = ((D.Gy y).card : ℂ)⁻¹ • ∑ g ∈ D.Gy y, (v - D.act g v) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ card_Gy, one_smul, Ey, smul_mulVec, sum_mulVec]; rfl
    have e3 : v - D.Ey y *ᵥ v ∈ T := by
      rw [e2]; exact T.smul_mem _ (T.sum_mem fun g hg => key g (D.stab' y g (mem_Gy.mp hg)) v)
    have := T.add_mem e3 e1
    rwa [sub_add_cancel] at this
  exact Matrix.mulVec_injective (funext fun v => (hT v).mp (hall v))

theorem Inv.sub_eq {f : MvPolynomial σ ℂ} (h : D.Inv y f) {g : W} (hg : D.act g y = y) : NCL.sub (D.R g) f = f :=
  pext fun x => by rw [eval_sub]; exact h g hg x

theorem hs_comm {f : MvPolynomial σ ℂ} (h : D.Inv y f) {g : W} (hg : D.act g y = y) : hs f * D.R g = D.R g * hs f := by
  have h1 := hs_sub (D.R g) f
  rw [h.sub_eq hg] at h1
  have h2 : D.R g * (D.R g)ᵀ = 1 := by rw [← R_inv, ← R_mul, mul_inv_cancel, R_one]
  conv_rhs => rw [h1]
  rw [← mul_assoc, ← mul_assoc, h2, one_mul]

theorem hs_root {f : MvPolynomial σ ℂ} (h : D.Inv y f) {s : W} {α : σ → ℂ} (hs' : D.Rt y s α) : ∃ l : ℂ, hs f *ᵥ α = l • α := by
  refine ⟨(α ⬝ᵥ (hs f *ᵥ α)) / (α ⬝ᵥ α), ?_⟩
  have h1 : D.act s (hs f *ᵥ α) = -(hs f *ᵥ α) := by
    rw [act_apply, mulVec_mulVec, ← hs_comm h hs'.1, ← mulVec_mulVec, ← act_apply, hs'.neg, mulVec_neg]
  rw [hs'.2.2.2] at h1
  funext i; have := congrFun h1 i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination (1/2 : ℂ) * this

/-- block decomposition for the Hessian of an invariant -/
theorem blocks {f : MvPolynomial σ ℂ} (h : D.Inv y f) : ∃ (L : Finset ℂ) (q : ℂ → Matrix σ σ ℂ),
    (∀ l ∈ L, D.Spl y (q l) ∧ hs f * q l = l • q l ∧ q l * D.Ey y = 0 ∧
      (∀ s α, D.Rt y s α → q l *ᵥ α = α → hs f *ᵥ α = l • α) ∧ (∀ s α, D.Rt y s α → hs f *ᵥ α = l • α → q l *ᵥ α = α)) ∧
    (∀ s α, D.Rt y s α → ∀ l, hs f *ᵥ α = l • α → l ∈ L) ∧
    (∑ l ∈ L, q l = 1 - D.Ey y) ∧ (∀ l ∈ L, ∀ m ∈ L, l ≠ m → q l * q m = 0) := by
  classical
  set S := hs f with hS
  set E := D.Ey y with hE
  have hSc : ∀ g, D.act g y = y → S * D.R g = D.R g * S := fun g hg => hs_comm h hg
  have hSE : S * E = E * S := by
    rw [hE, Ey, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun g hg => hSc g (mem_Gy.mp hg)
  let A := S * (1 - E)
  have hAs : Aᵀ = A := by
    simp only [A]; rw [transpose_mul, transpose_sub, transpose_one, Ey_symm, hs_symm, sub_mul, one_mul, mul_sub, mul_one, ← hSE]
  have hAc : ∀ g, D.act g y = y → A * D.R g = D.R g * A := fun g hg => by
    simp only [A]; rw [mul_assoc, sub_mul, one_mul, Ey_R (mem_Gy.mpr hg), ← mul_assoc, ← hSc g hg, mul_assoc, mul_sub (D.R g), mul_one, R_Ey (mem_Gy.mpr hg)]
  have hAα : ∀ s α, D.Rt y s α → A *ᵥ α = S *ᵥ α := fun s α hs => by
    simp only [A]; rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hs.Ey, sub_zero]
  have hfin : {l | End.eigenspace (A.mulVecLin : End ℂ (σ → ℂ)) l ≠ ⊥}.Finite := End.finite_hasEigenvalue (A.mulVecLin : End ℂ (σ → ℂ))
  let L := hfin.toFinset
  have hL : ∀ s α, D.Rt y s α → ∀ l, S *ᵥ α = l • α → l ∈ L := by
    intro s α hs l hl
    rw [Set.Finite.mem_toFinset]
    intro h0
    have : α ∈ End.eigenspace (A.mulVecLin : End ℂ (σ → ℂ)) l := by
      rw [End.mem_eigenspace_iff, mulVecLin_apply, hAα s α hs, hl]
    rw [h0] at this; exact hs.2.1 ((Submodule.mem_bot ℂ).mp this)
  let q : ℂ → Matrix σ σ ℂ := fun l => Polynomial.aeval A (Lagrange.basis L id l) * (1 - E)
  have qf : ∀ l v, (∀ g, D.act g y = y → D.act g v = v) → q l *ᵥ v = 0 := fun l v hv => by
    simp only [q]; rw [← mulVec_mulVec, sub_mulVec, one_mulVec, Ey_fix hv, sub_self, mulVec_zero]
  have qr : ∀ l ∈ L, ∀ s α, D.Rt y s α → ∀ m, S *ᵥ α = m • α → q l *ᵥ α = if l = m then α else 0 := by
    intro l hl s α hs m hm
    have h1 : A *ᵥ α = m • α := (hAα s α hs).trans hm
    simp only [q]; rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hs.Ey, sub_zero, aeval_mulVec h1]
    split_ifs with hlm
    · subst hlm
      have := Lagrange.eval_basis_self (v := id) (s := L) Function.injective_id.injOn hl
      rw [id] at this; rw [this, one_smul]
    · have := Lagrange.eval_basis_of_ne (v := id) (s := L) (F := ℂ) hlm (hL s α hs m hm)
      rw [id] at this; rw [this, zero_smul]
  have hEc : ∀ g, D.act g y = y → (1 - E) * D.R g = D.R g * (1 - E) := fun g hg => by
    rw [sub_mul, one_mul, mul_sub, mul_one, Ey_R (mem_Gy.mpr hg), R_Ey (mem_Gy.mpr hg)]
  have hAE : A * (1 - E) = (1 - E) * A := by
    have : A * E = E * A := by
      rw [hE, Ey, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun g hg => hAc g (mem_Gy.mp hg)
    rw [mul_sub, sub_mul, mul_one, one_mul, this]
  refine ⟨L, q, fun l hl => ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, hL, ?_, ?_⟩
  · refine ext_span (D := D) (y := y) (fun v hv => ?_) fun s α hs => ?_
    · rw [← mulVec_mulVec, qf l v hv, mulVec_zero]
    · obtain ⟨m, hm⟩ := hs_root h hs
      rw [← mulVec_mulVec, qr l hl s α hs m hm]; split_ifs with e
      · rw [qr l hl s α hs m hm, if_pos e]
      · rw [mulVec_zero]
  · simp only [q]
    rw [transpose_mul, aeval_symm hAs, transpose_sub, transpose_one, Ey_symm]
    exact (aeval_comm hAE _).symm
  · intro g hg
    simp only [q]; rw [mul_assoc, hEc g hg, ← mul_assoc, aeval_comm (hAc g hg), mul_assoc]
  · intro s α hs
    obtain ⟨m, hm⟩ := hs_root h hs
    rw [qr l hl s α hs m hm]; split_ifs
    · left; rfl
    · right; rfl
  · refine ext_span (D := D) (y := y) (fun v hv => ?_) fun s α hs => ?_
    · rw [← mulVec_mulVec, smul_mulVec, qf l v hv, mulVec_zero, smul_zero]
    · obtain ⟨m, hm⟩ := hs_root h hs
      rw [← mulVec_mulVec, smul_mulVec, qr l hl s α hs m hm]; split_ifs with e
      · rw [e]; exact hm
      · rw [mulVec_zero, smul_zero]
  · refine Matrix.mulVec_injective (funext fun v => ?_)
    rw [← mulVec_mulVec, qf l _ (fix_Ey v), zero_mulVec]
  · intro s α hs hq
    obtain ⟨m, hm⟩ := hs_root h hs
    rw [qr l hl s α hs m hm] at hq
    split_ifs at hq with e
    · rw [e]; exact hm
    · exact absurd hq.symm hs.2.1
  · intro s α hs hq
    rw [qr l hl s α hs l hq, if_pos rfl]
  · refine ext_span (D := D) (y := y) (fun v hv => ?_) fun s α hs => ?_
    · rw [sum_mulVec, Finset.sum_eq_zero fun l _ => qf l v hv, sub_mulVec, one_mulVec, Ey_fix hv, sub_self]
    · obtain ⟨m, hm⟩ := hs_root h hs
      rw [sum_mulVec, Finset.sum_congr rfl fun l hl => qr l hl s α hs m hm, Finset.sum_ite_eq', if_pos (hL s α hs m hm), sub_mulVec, one_mulVec, hs.Ey, sub_zero]
  · intro l hl m hm hlm
    refine ext_span (D := D) (y := y) (fun v hv => ?_) fun s α hs => ?_
    · rw [← mulVec_mulVec, qf m v hv, mulVec_zero, zero_mulVec]
    · obtain ⟨k, hk⟩ := hs_root h hs
      rw [← mulVec_mulVec, qr m hm s α hs k hk, zero_mulVec]; split_ifs with e
      · rw [qr l hl s α hs k hk, if_neg (fun h' => hlm (h'.trans e.symm))]
      · rw [mulVec_zero]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] {D : Dat σ W} {y : σ → ℂ}

theorem sub_mem_O2 {f : MvPolynomial σ ℂ} (hf : f ∈ O σ 2) (A : Matrix σ σ ℂ) : NCL.sub A f ∈ O σ 2 := by
  obtain ⟨h1, h2⟩ := mem_O2.mp hf
  refine mem_O2.mpr ⟨by rw [eval_sub, mulVec_zero, h1], by rw [Dat.grad_sub, mulVec_zero, h2, mulVec_zero]⟩

theorem Spl.compl {q : Matrix σ σ ℂ} (hq : D.Spl y q) : ∀ g, D.act g y = y → (1 - q) * D.R g = D.R g * (1 - q) := fun g hg => by
  rw [_root_.sub_mul, mul_sub, one_mul, mul_one, hq.comm g hg]

/-- gradient of a block function -/
theorem Spl.grad_block {q : Matrix σ σ ℂ} (hq : D.Spl y q) {f : MvPolynomial σ ℂ} (hf : NCL.sub q f = f) (x : σ → ℂ) :
    Dat.grad f x = q *ᵥ Dat.grad f (q *ᵥ x) ∧ q *ᵥ Dat.grad f x = Dat.grad f x ∧ Dat.grad f (q *ᵥ x) = Dat.grad f x := by
  have h1 : ∀ x, Dat.grad f x = q *ᵥ Dat.grad f (q *ᵥ x) := fun x => by
    have := Dat.grad_sub q f x; rwa [hf, hq.symm] at this
  have h2 : q *ᵥ Dat.grad f x = Dat.grad f x := by rw [h1 x, mulVec_mulVec, hq.idem]
  refine ⟨h1 x, h2, ?_⟩
  have h3 := h1 (q *ᵥ x)
  rw [mulVec_mulVec, hq.idem, ← h1 x] at h3; exact h3

theorem Spl.dg_block {q : Matrix σ σ ℂ} (hq : D.Spl y q) {f g : MvPolynomial σ ℂ} (hf : NCL.sub q f = f) (hg : NCL.sub q g = g) :
    NCL.sub q (NCL.dg f g) = NCL.dg f g := pext fun x => by
  rw [eval_sub, eval_dg, eval_dg, (hq.grad_block hf x).2.2, (hq.grad_block hg x).2.2]

theorem Spl.dg_cross {q : Matrix σ σ ℂ} (hq : D.Spl y q) (f : MvPolynomial σ ℂ) {g : MvPolynomial σ ℂ} (hg : NCL.sub q g = g) :
    NCL.dg (NCL.sub (1 - q) f) g = 0 := pext fun x => by
  rw [eval_dg, map_zero, Dat.grad_sub, ← (hq.grad_block hg x).2.1, transpose_sub, transpose_one, hq.symm, dotProduct_mulVec, ← mulVec_transpose, hq.symm,
    mulVec_mulVec, mul_sub, mul_one, hq.idem, sub_self, zero_mulVec, zero_dotProduct]

theorem Spl.block_idem {q : Matrix σ σ ℂ} (hq : D.Spl y q) (f : MvPolynomial σ ℂ) : NCL.sub q (NCL.sub q f) = NCL.sub q f := by
  rw [sub_sub, hq.idem]

noncomputable def BB (D : Dat σ W) (y : σ → ℂ) (a b : σ → ℂ) (k : σ) : ℂ := ∑ i, ∑ j, a i * b j * Dat.grad (D.Bp i j) (D.P y) k

theorem BB_add (a a' b : σ → ℂ) (k : σ) : D.BB y (a + a') b k = D.BB y a b k + D.BB y a' b k := by
  simp [BB, add_mul, Finset.sum_add_distrib]

/-- the core computation: the pairing with an invariant `F`, on a block with Hessian eigenvalue `l` -/
theorem core {F : MvPolynomial σ ℂ} (hF : D.Inv y F) (hF2 : F ∈ O σ 2) {q : Matrix σ σ ℂ} (hq : D.Spl y q) {l : ℂ} (hl : hs F * q = l • q)
    {m : ℕ} (hm : 2 ≤ m) {f : MvPolynomial σ ℂ} (hf : D.Inv y f) (hfm : f ∈ O σ m) (hfq : NCL.sub q f = f) :
    ∃ r, D.Inv y r ∧ r ∈ O σ (m + 1) ∧ NCL.sub q r = r ∧ ∀ k, D.BB y (D.lin y F) (D.lin y f) k = l * m * D.lin y f k + D.lin y r k := by
  have hf2 : f ∈ O σ 2 := O_mono hm hfm
  let F0 := NCL.sub q F
  let F1 := NCL.sub (1 - q) F
  have hF0 : D.Inv y F0 := hF.sub_q hq.comm
  have hF1 : D.Inv y F1 := hF.sub_q hq.compl
  have hF02 : F0 ∈ O σ 2 := sub_mem_O2 hF2 _
  have hF12 : F1 ∈ O σ 2 := sub_mem_O2 hF2 _
  have hF0q : NCL.sub q F0 = F0 := hq.block_idem F
  have e1 : ∀ k, D.BB y (D.lin y F) (D.lin y f) k = D.lin y (NCL.dg F0 f) k := by
    intro k
    rw [hq.lin_split hF, BB_add]
    have h1 := lin_dg hF0 hf hF02 hf2 k
    have h2 := lin_dg hF1 hf hF12 hf2 k
    rw [hq.dg_cross F hfq, show (0 : MvPolynomial σ ℂ) = C 0 by simp, lin_C] at h2
    change D.BB y (D.lin y F0) _ k + D.BB y (D.lin y F1) _ k = _
    rw [show D.BB y (D.lin y F0) (D.lin y f) k = _ from h1.symm, show D.BB y (D.lin y F1) (D.lin y f) k = _ from h2.symm]; simp
  refine ⟨NCL.dg F0 f - C (l * m) * f, (hF0.dg hf).sub ((Inv.C _).mul hf), ?_, ?_, ?_⟩
  · have hH : hs F0 = l • q := by
      rw [show F0 = NCL.sub q F from rfl, hs_sub, hq.symm, mul_assoc, hl, mul_smul_comm, hq.idem]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : NCL.dg F0 f - C l * ∑ s, X s * pderiv s f = ∑ s, (pderiv s F0 - ∑ t, C (hs F0 s t) * X t) * pderiv s f := by
      refine pext fun x => ?_
      have h2 : ∑ s, x s * Dat.grad f x s = ∑ s, (∑ t, q s t * x t) * Dat.grad f x s := by
        change x ⬝ᵥ Dat.grad f x = (q *ᵥ x) ⬝ᵥ Dat.grad f x
        conv_lhs => rw [← (hq.grad_block hfq x).2.1]
        rw [dotProduct_mulVec, ← mulVec_transpose, hq.symm]
      simp only [Dat.grad] at h2
      simp only [NCL.dg, map_sub, map_sum, map_mul, eval_C, eval_X, hH, Matrix.smul_apply, smul_eq_mul, _root_.sub_mul, Finset.sum_sub_distrib]
      rw [h2, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun t _ => by ring
    have h3 : NCL.dg F0 f - C l * ∑ s, X s * pderiv s f ∈ O σ (m' + 1 + 1) := by
      rw [h1]
      refine Ideal.sum_mem _ fun s _ => ?_
      have := O_mul (taylor hF02 s) (pderiv_mem_O f m' hfm s)
      rwa [show 2 + m' = m' + 1 + 1 by ring] at this
    have h4 := Ideal.mul_mem_left _ (C l) (euler hfm)
    convert Ideal.add_mem _ h3 h4 using 1
    rw [map_mul]; ring
  · have := hq.dg_block hF0q hfq
    rw [NCL.sub, map_sub, map_mul, aeval_C, algebraMap_eq]
    rw [NCL.sub] at this hfq
    rw [this, hfq]
  · intro k
    rw [e1, lin_sub (hF0.dg hf) ((Inv.C _).mul hf), lin_smul _ hf]
    simp

/-- the kernel covectors are the linear parts of invariants of order two -/
theorem lin_of_ker (b : σ → ℂ) (hb : (D.J y)ᵀ *ᵥ b = 0) : ∃ F, D.Inv y F ∧ F ∈ O σ 2 ∧ D.lin y F = b ∧
    hs F = Matrix.of fun s t => ∑ i, b i * eval y (pderiv t (pderiv s (D.p i))) := by
  let φ : MvPolynomial σ ℂ := ∑ i, C (b i) * X i
  have h1 : Dat.grad φ (D.P y) = b := by
    funext s
    rw [Dat.grad, map_sum, map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj]; simp
    · simp
  let G := tr y (aeval D.p φ)
  have hG : D.lin y G = b := by rw [lin_tr, h1]
  have hF : D.Inv y (G - C (eval 0 G)) := Inv.tr.sub (Inv.C _)
  refine ⟨G - C (eval 0 G), hF, ?_, by rw [lin_sub Inv.tr (Inv.C _), lin_C, sub_zero, hG], ?_⟩
  · refine mem_O2.mpr ⟨by simp, ?_⟩
    rw [← lin_grad hF, lin_sub Inv.tr (Inv.C _), lin_C, sub_zero, hG, hb]
  · ext s t
    rw [hs, of_apply, of_apply, map_sub, pderiv_C, sub_zero, pderiv_tr, Dat.grad_tr, zero_add]
    simp [φ, Dat.grad, pderiv_C_mul, algebraMap_eq]

theorem fix_ker {u : σ → ℂ} (hu : ∀ g, D.act g y = y → D.act g u = u) {x : σ → ℂ} (hx : D.J y *ᵥ x = 0) : u ⬝ᵥ x = 0 := by
  obtain ⟨a, rfl⟩ := D.grad_span y u hu
  rw [mulVec_transpose, ← dotProduct_mulVec, hx, dotProduct_zero]

theorem ker_of_perp {x : σ → ℂ} (h : ∀ u, (∀ g, D.act g y = y → D.act g u = u) → u ⬝ᵥ x = 0) : D.J y *ᵥ x = 0 := by
  funext i
  have := h ((D.J y)ᵀ *ᵥ Pi.single i 1) (D.grad_fixed y _)
  rw [mulVec_transpose, ← dotProduct_mulVec] at this
  simpa using this

/-- the Hessian of an invariant with zero linear part vanishes on the normal space -/
theorem hs_lin_zero {f : MvPolynomial σ ℂ} (hf : D.Inv y f) (h0 : D.lin y f = 0) {u : σ → ℂ} (hu : D.J y *ᵥ u = 0) : hs f *ᵥ u = 0 := by
  obtain ⟨φ, h1, h2⟩ := lin_ex hf
  rw [h0] at h2
  have h3 := hs_O3 (O_mono (D.NN_ge3 y) h1)
  rw [hs_sub', sub_eq_zero] at h3
  rw [← h3]
  funext s
  have h4 : ∀ t, hs (tr y (aeval D.p φ)) s t = ∑ i, D.J y i t * (∑ k, eval (D.P y) (pderiv i (pderiv k φ)) * D.J y k s) := by
    intro t
    rw [hs, of_apply, pderiv_tr, Dat.grad_tr, zero_add, NCBez.pderiv_aeval]
    have h5 : ∀ k, eval (D.P y) (pderiv k φ) = 0 := fun k => (congrFun h2 k).symm
    have h6 : ∀ k, eval y (pderiv t (aeval D.p (pderiv k φ))) = ∑ i, D.J y i t * eval (D.P y) (pderiv i (pderiv k φ)) := fun k => by
      have := congrFun (D.grad_comp (pderiv k φ) y) t
      exact this
    rw [Dat.grad, map_sum, map_sum]
    have h7 : ∀ k, eval y (pderiv t (aeval D.p (pderiv k φ) * pderiv s (D.p k))) = D.J y k s * ∑ i, D.J y i t * eval (D.P y) (pderiv i (pderiv k φ)) := fun k => by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h6, eval_aeval, show eval (fun j => eval y (D.p j)) (pderiv k φ) = 0 from h5 k, zero_mul, zero_add]; rfl
    simp only [h7, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [mulVec, dotProduct]
  simp only [h4, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h8 : ∑ t, D.J y i t * u t = 0 := congrFun hu i
  rw [← mul_zero (∑ k, eval (D.P y) (pderiv i (pderiv k φ)) * D.J y k s), ← h8, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- no reflection root is in the kernel of the Hessian (Lemma 4) -/
theorem C1 {F : MvPolynomial σ ℂ} (hF : D.Inv y F) (hF2 : F ∈ O σ 2) (c : ℂ) (hc : c ≠ 0)
    (h1 : ∀ b, (D.J y)ᵀ *ᵥ b = 0 → D.BB y (D.lin y F) b D.last = c * b D.last)
    (h2 : ∀ a, (D.J y)ᵀ *ᵥ a = 0 → (∀ b, (D.J y)ᵀ *ᵥ b = 0 → D.BB y b a D.last = 0) → a = 0)
    {s : W} {α : σ → ℂ} (hα : D.Rt y s α) : hs F *ᵥ α ≠ 0 := by
  intro h0
  obtain ⟨L, q, hq, hL, -, -⟩ := blocks hF
  have h0L : (0 : ℂ) ∈ L := hL s α hα 0 (by rw [h0, zero_smul])
  obtain ⟨hS, hH, -, -, hr⟩ := hq 0 h0L
  have hqα := hr s α hα (by rw [h0, zero_smul])
  have hker : ∀ {f : MvPolynomial σ ℂ}, D.Inv y f → f ∈ O σ 2 → (D.J y)ᵀ *ᵥ D.lin y f = 0 := fun h h' => by rw [lin_grad h, (mem_O2.mp h').2]
  have key : ∀ k m, 2 ≤ m → D.NN y ≤ m + k → ∀ f, D.Inv y f → f ∈ O σ m → NCL.sub (q 0) f = f → D.lin y f = 0 := by
    intro k
    induction k with
    | zero => intro m _ hm f _ hfm _; exact lin_O (O_mono (by omega) hfm)
    | succ k ih =>
      intro m hm hmk
      have stepa : ∀ f, D.Inv y f → f ∈ O σ m → NCL.sub (q 0) f = f → D.lin y f D.last = 0 := by
        intro f hf hfm hfq
        obtain ⟨r, r1, r2, r3, r4⟩ := core hF hF2 hS hH hm hf hfm hfq
        have h5 := r4 D.last
        rw [ih (m + 1) (by omega) (by omega) r r1 r2 r3, h1 _ (hker hf (O_mono hm hfm))] at h5
        simpa [hc] using h5
      intro f hf hfm hfq
      refine h2 _ (hker hf (O_mono hm hfm)) fun b hb => ?_
      obtain ⟨G, g1, g2, g3, -⟩ := lin_of_ker b hb
      have hG0 : D.Inv y (NCL.sub (q 0) G) := g1.sub_q hS.comm
      have hG1 : D.Inv y (NCL.sub (1 - q 0) G) := g1.sub_q hS.compl
      rw [← g3, hS.lin_split g1, BB_add]
      have e1 := lin_dg hG0 hf (sub_mem_O2 g2 _) (O_mono hm hfm) D.last
      have e2 := lin_dg hG1 hf (sub_mem_O2 g2 _) (O_mono hm hfm) D.last
      rw [hS.dg_cross G hfq, show (0 : MvPolynomial σ ℂ) = C 0 by simp, lin_C] at e2
      rw [stepa _ (hG0.dg hf) (by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have := dg_mem (M := 1) (sub_mem_O2 g2 (q 0)) hfm
        rwa [add_comm] at this) (hS.dg_block (hS.block_idem G) hfq)] at e1
      rw [show D.BB y (D.lin y (NCL.sub (q 0) G)) (D.lin y f) D.last = 0 from e1.symm, show D.BB y (D.lin y (NCL.sub (1 - q 0) G)) (D.lin y f) D.last = 0 from e2.symm, add_zero]
  let N2 : MvPolynomial σ ℂ := ∑ s, C (1 / 2) * (X s * X s)
  have hN : ∀ x, eval x N2 = (1 / 2) * (x ⬝ᵥ x) := fun x => by simp [N2, dotProduct, Finset.mul_sum]
  have hNi : D.Inv y N2 := fun w _ x => by rw [hN, hN, D.dot_act]
  have hN2 : N2 ∈ O σ 2 := Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (by
    have h4 : (X s : MvPolynomial σ ℂ) ∈ O σ 1 := (mem_O1 (f := X s)).mpr (by simp)
    exact O_mul h4 h4)
  have hNh : hs N2 = 1 := by
    ext s t
    have : pderiv s N2 = X s := by
      simp only [N2, map_sum, pderiv_C_mul, Derivation.leibniz, smul_eq_mul]
      rw [Finset.sum_eq_single s]
      · rw [pderiv_X_self, mul_one, ← two_mul, ← mul_assoc]
        rw [show (2 : MvPolynomial σ ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
      · intro j _ hj; rw [pderiv_X_of_ne hj]; simp
      · simp
    rw [hs, of_apply, this, Dat.grad, Matrix.one_apply]
    split_ifs with h
    · subst h; simp
    · rw [pderiv_X_of_ne h, map_zero]
  have h3 := key (D.NN y) 2 le_rfl (by omega) _ (hNi.sub_q hS.comm) (sub_mem_O2 hN2 _) (hS.block_idem N2)
  have h4 := hs_lin_zero (hNi.sub_q hS.comm) h3 (u := α) (ker_of_perp fun u hu => by rw [dotProduct_comm]; exact hα.perp hu)
  rw [hs_sub, hNh, mul_one, hS.symm, hS.idem, hqα] at h4
  exact hα.2.1 h4

/-- Lemma 7 (a): the derivative of the pencil detects tangent directions -/
theorem C2 {F : MvPolynomial σ ℂ} (hF : D.Inv y F) (hF2 : F ∈ O σ 2) (hno : ∀ s α, D.Rt y s α → hs F *ᵥ α ≠ 0) (p' : σ → ℂ)
    (h1 : ∀ b, (D.J y)ᵀ *ᵥ b = 0 → ∑ k, D.BB y (D.lin y F) b k * p' k = 0) (b : σ → ℂ) (hb : (D.J y)ᵀ *ᵥ b = 0) : b ⬝ᵥ p' = 0 := by
  classical
  obtain ⟨L, q, hq, hL, hsum, horth⟩ := blocks hF
  have hker : ∀ {f : MvPolynomial σ ℂ}, D.Inv y f → f ∈ O σ 2 → (D.J y)ᵀ *ᵥ D.lin y f = 0 := fun h h' => by rw [lin_grad h, (mem_O2.mp h').2]
  have key : ∀ l ∈ L, l ≠ 0 → ∀ k m, 2 ≤ m → D.NN y ≤ m + k → ∀ f, D.Inv y f → f ∈ O σ m → NCL.sub (q l) f = f → D.lin y f ⬝ᵥ p' = 0 := by
    intro l hl hl0 k
    obtain ⟨hS, hH, -, -, -⟩ := hq l hl
    induction k with
    | zero => intro m _ hm f _ hfm _; rw [lin_O (O_mono (by omega) hfm), zero_dotProduct]
    | succ k ih =>
      intro m hm hmk f hf hfm hfq
      obtain ⟨r, r1, r2, r3, r4⟩ := core hF hF2 hS hH hm hf hfm hfq
      have h5 := h1 _ (hker hf (O_mono hm hfm))
      have h6 := ih (m + 1) (by omega) (by omega) r r1 r2 r3
      simp only [r4, add_mul, Finset.sum_add_distrib] at h5
      rw [show ∑ k, D.lin y r k * p' k = 0 from h6, add_zero] at h5
      have h7 : l * m * (D.lin y f ⬝ᵥ p') = 0 := by
        rw [← h5, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h8 : l * (m : ℂ) ≠ 0 := mul_ne_zero hl0 (by exact_mod_cast (by omega : m ≠ 0))
      exact (mul_eq_zero.mp h7).resolve_left h8
  obtain ⟨G, g1, g2, g3, -⟩ := lin_of_ker b hb
  have q0 : ∀ l ∈ L, l = 0 → q l = 0 := by
    intro l hl h0
    obtain ⟨hS, hH, hE, hr1, -⟩ := hq l hl
    refine ext_span (D := D) (y := y) (fun v hv => ?_) fun s α hs => ?_
    · rw [zero_mulVec]
      have := congrArg (· *ᵥ v) hE
      simp only [← mulVec_mulVec, zero_mulVec] at this
      rwa [Ey_fix hv] at this
    · rw [zero_mulVec]
      refine (hS.root s α hs).resolve_left fun h => hno s α hs ?_
      rw [hr1 s α hs h, h0, zero_smul]
  have piece : ∀ l ∈ L, D.lin y (NCL.sub (q l) G) ⬝ᵥ p' = 0 := by
    intro l hl
    by_cases h0 : l = 0
    · rw [q0 l hl h0]
      have : NCL.sub (0 : Matrix σ σ ℂ) G = C (eval 0 G) := pext fun x => by rw [eval_sub, zero_mulVec, eval_C]
      rw [this, lin_C, zero_dotProduct]
    · exact key l hl h0 (D.NN y) 2 le_rfl (by omega) _ (g1.sub_q (hq l hl).1.comm) (sub_mem_O2 g2 _) ((hq l hl).1.block_idem G)
  have main : ∀ L' ⊆ L, D.lin y G ⬝ᵥ p' = D.lin y (NCL.sub (1 - ∑ l ∈ L', q l) G) ⬝ᵥ p' := by
    intro L'
    induction L' using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, sub_zero, show NCL.sub (1 : Matrix σ σ ℂ) G = G from pext fun x => by rw [eval_sub, one_mulVec]]
    | insert m L' hm ih =>
      intro hsub
      have hmL := hsub (Finset.mem_insert_self _ _)
      have hsub' : L' ⊆ L := fun l hl => hsub (Finset.mem_insert_of_mem hl)
      have hS := (hq m hmL).1
      have hMc : ∀ g, D.act g y = y → (1 - ∑ l ∈ L', q l) * D.R g = D.R g * (1 - ∑ l ∈ L', q l) := fun g hg => by
        rw [_root_.sub_mul, mul_sub, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun l hl => (hq l (hsub' hl)).1.comm g hg
      have hMq : (1 - ∑ l ∈ L', q l) * q m = q m := by
        rw [_root_.sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero, sub_zero]
        intro l hl; exact horth l (hsub' hl) m hmL (fun h => hm (h ▸ hl))
      rw [ih hsub', hS.lin_split (g1.sub_q hMc), add_dotProduct, sub_sub, sub_sub, hMq, piece m hmL, zero_add, mul_sub, mul_one, hMq,
        Finset.sum_insert hm, _root_.sub_sub, add_comm (q m)]
  rw [← g3, main L subset_rfl, hsum, sub_sub_cancel]
  have hEi : D.Inv y (NCL.sub (D.Ey y) G) := g1.sub_q fun g hg => by rw [Ey_R (mem_Gy.mpr hg), R_Ey (mem_Gy.mpr hg)]
  have hfix : ∀ f, D.Inv y (NCL.sub (D.Ey y) f) := fun f w hw x => by
    rw [eval_sub, eval_sub, act_apply, mulVec_mulVec, Ey_R (mem_Gy.mpr hw)]
  have : D.lin y (NCL.sub (D.Ey y) G) = 0 := by
    have g2' : G ∈ idealOfVars σ ℂ * idealOfVars σ ℂ := by rw [← pow_two]; exact g2
    refine Submodule.mul_induction_on g2' ?_ ?_
    · intro a ha b hb
      have ha0 := (mem_O_one a).mp ha
      have hb0 := (mem_O_one b).mp hb
      rw [sub_mul', lin_mul (hfix a) (hfix b), eval_sub, eval_sub, mulVec_zero, ha0, hb0, zero_smul, zero_smul, add_zero]
    · intro a b ha hb
      rw [show NCL.sub (D.Ey y) (a + b) = NCL.sub (D.Ey y) a + NCL.sub (D.Ey y) b from map_add _ _ _, lin_add (hfix a) (hfix b), ha, hb, add_zero]
  rw [this, zero_dotProduct]

/-- Lemma 7 (b) -/
theorem C3 {F : MvPolynomial σ ℂ} (hF : D.Inv y F) (hno : ∀ s α, D.Rt y s α → hs F *ᵥ α ≠ 0) {x : σ → ℂ}
    (hx : D.J y *ᵥ x = 0) (hSx : hs F *ᵥ x = 0) : x = 0 := by
  obtain ⟨L, q, hq, hL, hsum, horth⟩ := blocks hF
  have hE : D.Ey y *ᵥ x = 0 := by
    funext i
    have h1 := fix_ker (fix_Ey (D := D) (y := y) (Pi.single i 1)) hx
    rw [← Ey_symm, mulVec_transpose, ← dotProduct_mulVec] at h1
    simpa using h1
  have h2 : x = ∑ l ∈ L, q l *ᵥ x := by rw [← sum_mulVec, hsum, sub_mulVec, one_mulVec, hE, sub_zero]
  rw [h2]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨hS, hH, hE', hr1, -⟩ := hq l hl
  by_cases h0 : l = 0
  · have : q l = 0 := by
      refine ext_span (D := D) (y := y) (fun v hv => ?_) fun s α hs => ?_
      · rw [zero_mulVec]
        have := congrArg (· *ᵥ v) hE'
        simp only [← mulVec_mulVec, zero_mulVec] at this
        rwa [Ey_fix hv] at this
      · rw [zero_mulVec]
        refine (hS.root s α hs).resolve_left fun h => hno s α hs ?_
        rw [hr1 s α hs h, h0, zero_smul]
    rw [this, zero_mulVec]
  · have h3 : q l * hs F = l • q l := by
      have := congrArg transpose hH
      rwa [transpose_mul, transpose_smul, hS.symm, hs_symm] at this
    have h4 : l • (q l *ᵥ x) = 0 := by rw [← smul_mulVec, ← h3, ← mulVec_mulVec, hSx, mulVec_zero]
    exact (smul_eq_zero.mp h4).resolve_left h0

/-- if there is no root at `y` then the Jacobian is invertible -/
theorem J_inj_of_no_root (h : ∀ s α, ¬ D.Rt y s α) {a : σ → ℂ} (ha : (D.J y)ᵀ *ᵥ a = 0) : a = 0 := by
  have h1 : ∀ w, D.act w y = y → w = 1 := fun w hw => by
    have h2 := D.stab' y w hw
    have : {s : W | ∃ α, D.Rt y s α} = ∅ := by ext s; simp [h]
    rw [this, Subgroup.closure_empty] at h2; exact h2
  have h2 := D.det_J_ne_zero y h1
  by_contra hne
  exact h2 (by rw [← det_transpose]; exact exists_mulVec_eq_zero_iff.mp ⟨a, hne, ha⟩)

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem hom_of_eval {f : MvPolynomial σ ℂ} {n : ℕ} (h : ∀ x, eval ((2 : ℂ) • x) f = 2 ^ n * eval x f) : f.IsHomogeneous n := by
  let g : MvPolynomial σ ℂ := ∑ m ∈ f.support, monomial m (f.coeff m * ((2 : ℂ) ^ m.degree - 2 ^ n))
  have hg : g = 0 := by
    refine pext fun z => ?_
    have h1 := h z
    rw [eval_eq', eval_eq', Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, ((2 : ℂ) • z) k ^ m k = 2 ^ m.degree * ∏ k, z k ^ m k := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [Finsupp.degree_eq_sum]
    rw [this]; ring
  intro m hm
  have h2 := congrArg (fun q : MvPolynomial σ ℂ => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ m.degree = 2 ^ n := sub_eq_zero.mp ((h2 hm).resolve_left hm)
  have h4 : m.degree = n := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)
  rw [show Finsupp.weight (1 : σ → ℕ) m = m.degree by rw [Finsupp.degree_eq_weight_one]; rfl, h4]

/-- first order term of `U^k` -/
def dpow (U A : Matrix σ σ ℂ) : ℕ → Matrix σ σ ℂ
  | 0 => 0
  | k + 1 => dpow U A k * U + U ^ k * A

def geo (s t : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => t * geo s t k + s ^ k

theorem geo_ne (s t : ℂ) (k : ℕ) : (s - t) * geo s t k = s ^ k - t ^ k := by
  induction k with
  | zero => simp [geo]
  | succ k ih => simp only [geo]; linear_combination t * ih

theorem geo_eq (s : ℂ) (k : ℕ) : geo s s (k + 1) = (k + 1) * s ^ k := by
  induction k with
  | zero => simp [geo]
  | succ k ih => rw [geo, ih]; push_cast; ring

theorem dpow_pair {U A : Matrix σ σ ℂ} {s t : ℂ} {l κ : σ → ℂ} (hl : l ᵥ* U = s • l) (hk : U *ᵥ κ = t • κ) (k : ℕ) :
    l ⬝ᵥ (dpow U A k *ᵥ κ) = geo s t k * (l ⬝ᵥ (A *ᵥ κ)) := by
  have hp : ∀ k : ℕ, l ᵥ* U ^ k = s ^ k • l := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hl, smul_smul, pow_succ]
  induction k with
  | zero => simp [dpow, geo]
  | succ k ih =>
    rw [dpow, add_mulVec, dotProduct_add, ← mulVec_mulVec, hk, mulVec_smul, dotProduct_smul, ih, ← mulVec_mulVec, dotProduct_mulVec l (U ^ k), hp, smul_dotProduct, geo]
    simp only [smul_eq_mul]; ring

/-- value at `x` and derivative at `x` in the direction `x'` for matrices of polynomials -/
noncomputable def ev (x : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) : Matrix σ σ ℂ := (eval x).mapMatrix A

noncomputable def de (x x' : σ → ℂ) (f : MvPolynomial σ ℂ) : ℂ := ∑ k, eval x (pderiv k f) * x' k

noncomputable def dv (x x' : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) : Matrix σ σ ℂ := A.map (de x x')

theorem de_add (x x' : σ → ℂ) (f g : MvPolynomial σ ℂ) : de x x' (f + g) = de x x' f + de x x' g := by
  simp [de, add_mul, Finset.sum_add_distrib]

theorem de_mul (x x' : σ → ℂ) (f g : MvPolynomial σ ℂ) : de x x' (f * g) = de x x' f * eval x g + eval x f * de x x' g := by
  simp only [de, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [add_comm]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem de_C (x x' : σ → ℂ) (a : ℂ) : de x x' (C a) = 0 := by simp [de]

theorem de_sum (x x' : σ → ℂ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) : de x x' (∑ i ∈ s, f i) = ∑ i ∈ s, de x x' (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [de]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, de_add, ih]

theorem de_X (x x' : σ → ℂ) (i : σ) : de x x' (X i) = x' i := by
  rw [de, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
  · simp

theorem ev_mul (x : σ → ℂ) (A B : Matrix σ σ (MvPolynomial σ ℂ)) : ev x (A * B) = ev x A * ev x B := map_mul _ _ _

theorem dv_mul (x x' : σ → ℂ) (A B : Matrix σ σ (MvPolynomial σ ℂ)) : dv x x' (A * B) = dv x x' A * ev x B + ev x A * dv x x' B := by
  ext i j
  simp only [dv, map_apply, Matrix.mul_apply, Matrix.add_apply, de_sum, de_mul, Finset.sum_add_distrib]
  rfl

theorem ev_pow (x : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) (k : ℕ) : ev x (A ^ k) = ev x A ^ k := map_pow _ _ _

theorem dv_one (x x' : σ → ℂ) : dv x x' 1 = 0 := by
  ext i j; simp only [dv, map_apply, Matrix.one_apply]
  split_ifs
  · simpa using de_C x x' 1
  · simpa using de_C x x' 0

theorem dv_pow (x x' : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) (k : ℕ) : dv x x' (A ^ k) = dpow (ev x A) (dv x x' A) k := by
  induction k with
  | zero => rw [pow_zero, dv_one]; rfl
  | succ k ih => rw [pow_succ, dv_mul, ih, ev_pow]; rfl

theorem dv_sub (x x' : σ → ℂ) (A B : Matrix σ σ (MvPolynomial σ ℂ)) : dv x x' (A - B) = dv x x' A - dv x x' B := by
  ext i j; have := de_add x x' (A i j - B i j) (B i j)
  rw [sub_add_cancel] at this
  simp only [dv, map_apply, Matrix.sub_apply]; rw [this]; ring

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

noncomputable def e1 : σ → ℂ := Pi.single D.one 1

theorem p_one_eq : D.p D.one = ∑ s, C (1 / 2) * (X s * X s) := pext fun x => by
  rw [D.p_one]; simp [dotProduct, Finset.mul_sum, div_eq_inv_mul]

theorem grad_one (x : σ → ℂ) : Dat.grad (D.p D.one) x = x := by
  funext s
  rw [p_one_eq]
  simp only [Dat.grad, map_sum, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, map_mul, map_add, eval_C, eval_X]
  rw [Finset.sum_eq_single s]
  · simp; ring
  · intro j _ hj; rw [pderiv_X_of_ne hj]; simp
  · simp

theorem Jt_e1 (x : σ → ℂ) : (D.J x)ᵀ *ᵥ D.e1 = x := by
  funext s; rw [e1, mulVec_single_one]; exact congrFun (D.grad_one x) s

theorem d_one : D.d D.one = 2 := by
  have h1 := hom_eval (D.hom D.one) 2 (Pi.single D.one 1)
  rw [D.p_one, D.p_one] at h1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h1
  have h2 : (2 : ℂ) ^ D.d D.one = 2 ^ 2 := by linear_combination -2 * h1
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2)

theorem euler_eval {f : MvPolynomial σ ℂ} {n : ℕ} (hf : f.IsHomogeneous n) (x : σ → ℂ) : x ⬝ᵥ Dat.grad f x = n * eval x f := by
  have h := hf.sum_X_mul_pderiv
  have := congrArg (eval x) h
  simpa [dotProduct, Dat.grad] using this

theorem B_one (z : σ → ℂ) (j : σ) : D.B z D.one j = D.d j * z j := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [B_P, Matrix.mul_apply]
  have := euler_eval (D.hom j) x
  rw [P, ← this]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : D.J x D.one s = x s := congrFun (D.grad_one x) s
  rw [h1]; rfl

theorem eta_one (z b : σ → ℂ) : D.e1 ⬝ᵥ (D.eta z *ᵥ b) = D.h * b D.last := by
  rw [e1, single_dotProduct, one_mul, mulVec, dotProduct, Finset.sum_eq_single D.last]
  · rw [eta, Matrix.sub_apply, B_one, B_one, D.d_last]; simp only [e, Pi.add_apply, Pi.single_eq_same]; ring
  · intro j _ hj; rw [eta, Matrix.sub_apply, B_one, B_one]; simp [e, Pi.single_eq_of_ne hj]
  · simp

/-- polynomial matrices -/
noncomputable def Jp : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun j s => pderiv s (D.p j)

noncomputable def etap : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun i j => tr D.e (D.Bp i j) - D.Bp i j

noncomputable def Up : Matrix σ σ (MvPolynomial σ ℂ) := (C ((D.eta 0).det)⁻¹ : MvPolynomial σ ℂ) • (D.etap.adjugate * Matrix.of D.Bp)

noncomputable def cp (A : Matrix σ σ (MvPolynomial σ ℂ)) : Matrix σ σ (MvPolynomial σ ℂ) := A.map (aeval D.p)

noncomputable def Tp (M : ℕ) (s : σ) : MvPolynomial σ ℂ := (D.Jpᵀ * (D.cp D.Up) ^ M) s D.one

theorem ev_etap (z : σ → ℂ) : ev z D.etap = D.eta z := by
  ext i j; change eval z (tr D.e (D.Bp i j) - D.Bp i j) = _
  rw [map_sub, eval_tr]; rfl

theorem ev_Up (z : σ → ℂ) : ev z D.Up = D.U z := by
  have h1 : ev z (D.etap.adjugate) = (D.eta z).adjugate := by
    rw [ev, RingHom.map_adjugate]; exact congrArg adjugate (D.ev_etap z)
  have h2 : ev z D.Up = ((D.eta 0).det)⁻¹ • ev z (D.etap.adjugate * Matrix.of D.Bp) := by
    ext i j
    change eval z (((C ((D.eta 0).det)⁻¹ : MvPolynomial σ ℂ) • (D.etap.adjugate * Matrix.of D.Bp)) i j) = _
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, eval_C]; rfl
  rw [h2, ev_mul, h1, U, Matrix.inv_def, D.det_eta z, smul_mul_assoc, Ring.inverse_eq_inv']; rfl

theorem ev_cp (x : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) : ev x (D.cp A) = ev (D.P x) A := by
  ext i j; exact eval_aeval _ _ _

/-- the map Theta -/
noncomputable def Th (M : ℕ) (x : σ → ℂ) : σ → ℂ := fun s => eval x (D.Tp M s)

theorem Th_eq (M : ℕ) (x : σ → ℂ) : D.Th M x = (D.J x)ᵀ *ᵥ (D.U (D.P x) ^ M *ᵥ D.e1) := by
  funext s
  have : ev x (D.Jpᵀ * (D.cp D.Up) ^ M) = (D.J x)ᵀ * D.U (D.P x) ^ M := by
    rw [ev_mul, ev_pow, ev_cp, ev_Up]; rfl
  have h2 := congrFun (congrFun this s) D.one
  rw [mulVec_mulVec, e1, mulVec_single_one]; exact h2

theorem Th_act (M : ℕ) (w : W) (x : σ → ℂ) : D.Th M (D.act w x) = D.act w (D.Th M x) := by
  have h : ∀ a : σ → ℂ, (D.J (D.act w x))ᵀ *ᵥ a = D.act w ((D.J x)ᵀ *ᵥ a) := by
    intro a
    have h1 : ∀ i, Dat.grad (D.p i) (D.act w x) = D.act w (Dat.grad (D.p i) x) := fun i => D.grad_inv _ w (fun x => congrFun (D.P_act w x) i) x
    have h2 : ∀ x, (D.J x)ᵀ *ᵥ a = ∑ i, a i • Dat.grad (D.p i) x := fun x => by
      funext s; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2, h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h1, map_smul]
  rw [Th_eq, Th_eq, P_act, h]

theorem U_sc (z : σ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    diagonal (fun k => t ^ D.d k) * D.U (D.sc t z) = t ^ D.h • (D.U z * diagonal (fun k => t ^ D.d k)) := by
  set Δ : Matrix σ σ ℂ := diagonal (fun k => t ^ D.d k)
  have h1 : t ^ (D.h + 2) • D.eta (D.sc t z) = Δ * D.eta z * Δ := D.eta_sc t z
  have h2 : t ^ 2 • D.B (D.sc t z) = Δ * D.B z * Δ := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, B_sc, smul_eq_mul]
    have h5 := D.d_ge i; have h6 := D.d_ge j
    have : t ^ D.d i * t ^ D.d j = t ^ 2 * t ^ (D.d i + D.d j - 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination -D.B z i j * this
  have hΔ : IsUnit Δ.det := by
    rw [det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ht)
  have hu : IsUnit (Δ * D.eta z).det := by rw [det_mul]; exact hΔ.mul (D.det_eta_unit z)
  have h3 : Δ * D.eta z * (Δ * D.U (D.sc t z)) = Δ * D.eta z * (t ^ D.h • (D.U z * Δ)) := by
    rw [← mul_assoc, ← h1, smul_mul_assoc, eta_U, mul_smul_comm, mul_assoc, ← mul_assoc (D.eta z), eta_U, ← mul_assoc, ← h2, smul_smul, pow_add]
  have := congrArg ((Δ * D.eta z)⁻¹ * ·) h3
  simpa only [← mul_assoc, nonsing_inv_mul _ hu, one_mul] using this

theorem Th_smul (M : ℕ) (x : σ → ℂ) {t : ℂ} (ht : t ≠ 0) : D.Th M (t • x) = t ^ (M * D.h + 1) • D.Th M x := by
  set Δ : Matrix σ σ ℂ := diagonal (fun k => t ^ D.d k) with hΔ
  have h1 : ∀ k : ℕ, Δ * D.U (D.sc t (D.P x)) ^ k = t ^ (k * D.h) • (D.U (D.P x) ^ k * Δ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, D.U_sc _ ht, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_add, add_mul, one_mul]
  have h2 : t • (D.J (t • x))ᵀ = (D.J x)ᵀ * Δ := by
    ext s j
    rw [Matrix.smul_apply, transpose_apply, J_smul, hΔ, mul_diagonal, transpose_apply, smul_eq_mul]
    have h5 := D.d_ge j
    have : t ^ D.d j = t * t ^ (D.d j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  have h3 : Δ *ᵥ D.e1 = t ^ 2 • D.e1 := by
    funext i; rw [hΔ, mulVec_diagonal]
    by_cases hi : i = D.one
    · subst hi; simp [e1, D.d_one]
    · simp [e1, Pi.single_eq_of_ne hi]
  have h4 : t • D.Th M (t • x) = t • (t ^ (M * D.h + 1) • D.Th M x) := by
    rw [Th_eq, Th_eq, P_smul, ← smul_mulVec, h2, ← mulVec_mulVec, mulVec_mulVec _ Δ, h1, smul_mulVec, ← mulVec_mulVec, h3]
    simp only [mulVec_smul, smul_smul]
    congr 1; ring
  exact smul_right_injective _ ht h4

theorem Tp_hom (M : ℕ) (s : σ) : (D.Tp M s).IsHomogeneous (M * D.h + 1) := hom_of_eval fun x =>
  congrFun (D.Th_smul M x two_ne_zero) s

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

/-- decomposition of `dp_1` along the eigenspaces -/
theorem exists_kap (z : σ → ℂ) : ∃ (T : Finset ℂ) (κ : ℂ → σ → ℂ), (∀ s ∈ T, κ s ∈ D.K z s) ∧ (∀ s, D.K z s ≠ ⊥ → s ∈ T) ∧ ∑ s ∈ T, κ s = D.e1 := by
  classical
  have h1 : D.e1 ∈ ⨆ s, D.K z s := by rw [D.diagonalizable z]; trivial
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h1
  have hfin : {s | D.K z s ≠ ⊥}.Finite := End.finite_hasEigenvalue ((D.U z).mulVecLin : End ℂ (σ → ℂ))
  refine ⟨hfin.toFinset ∪ f.support, f, fun s _ => hf s, fun s hs => Finset.mem_union_left _ (hfin.mem_toFinset.mpr hs), ?_⟩
  rw [← hs, Finsupp.sum]
  exact (Finset.sum_subset Finset.subset_union_right fun s _ h => by simpa using h).symm

theorem eta_sym (z a b : σ → ℂ) : a ⬝ᵥ (D.eta z *ᵥ b) = b ⬝ᵥ (D.eta z *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, D.eta_symm, dotProduct_comm]

/-- `U` is self-adjoint for `eta` -/
theorem U_self (z a : σ → ℂ) : (D.eta z *ᵥ a) ᵥ* D.U z = D.eta z *ᵥ (D.U z *ᵥ a) := by
  have h1 : (D.U z)ᵀ * D.eta z = D.eta z * D.U z := by
    have := congrArg transpose (D.eta_U z)
    rwa [transpose_mul, D.eta_symm, D.B_symm, ← D.eta_U z] at this
  rw [← mulVec_transpose, mulVec_mulVec, h1, mulVec_mulVec]

theorem K_orth {z : σ → ℂ} {s t : ℂ} (h : s ≠ t) {a b : σ → ℂ} (ha : a ∈ D.K z s) (hb : b ∈ D.K z t) : a ⬝ᵥ (D.eta z *ᵥ b) = 0 := by
  rw [mem_K] at ha hb
  have h1 : (D.eta z *ᵥ a) ⬝ᵥ (D.U z *ᵥ b) = s * (a ⬝ᵥ (D.eta z *ᵥ b)) := by
    rw [dotProduct_mulVec, U_self, ha, mulVec_smul, smul_dotProduct, dotProduct_comm, D.eta_sym z b a]; rfl
  rw [hb, dotProduct_smul, dotProduct_comm, D.eta_sym z b a, smul_eq_mul] at h1
  have h2 : (s - t) * (a ⬝ᵥ (D.eta z *ᵥ b)) = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h)

theorem kap_pair {z : σ → ℂ} {T : Finset ℂ} {κ : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, κ s ∈ D.K z s) (h3 : ∑ s ∈ T, κ s = D.e1)
    {s : ℂ} (hs : s ∈ T) {b : σ → ℂ} (hb : b ∈ D.K z s) : κ s ⬝ᵥ (D.eta z *ᵥ b) = D.h * b D.last := by
  rw [← D.eta_one z b, ← h3, sum_dotProduct, Finset.sum_eq_single s]
  · intro t ht hts; exact D.K_orth hts (h1 t ht) hb
  · exact fun h => absurd hs h

theorem K_nondeg {z : σ → ℂ} {s : ℂ} {a : σ → ℂ} (ha : a ∈ D.K z s) (h : ∀ b ∈ D.K z s, b ⬝ᵥ (D.eta z *ᵥ a) = 0) : a = 0 := by
  have h1 : ∀ b : σ → ℂ, b ⬝ᵥ (D.eta z *ᵥ a) = 0 := by
    intro b
    have hb : b ∈ ⨆ s, D.K z s := by rw [D.diagonalizable z]; trivial
    refine Submodule.iSup_induction _ (motive := fun b => b ⬝ᵥ (D.eta z *ᵥ a) = 0) hb (fun t x hx => ?_) (zero_dotProduct _) fun x y hx hy => by rw [add_dotProduct, hx, hy, add_zero]
    by_cases hts : t = s
    · subst hts; exact h x hx
    · exact D.K_orth hts hx ha
  refine D.eta_inj z (funext fun i => ?_)
  have := h1 (Pi.single i 1)
  simpa using this

theorem eta_line' (z : σ → ℂ) (s : ℂ) : D.eta (z - s • D.e) = D.eta z := by
  rw [sub_eq_add_neg, ← neg_smul, eta_line]

/-- the derivative of `B` in the last direction -/
theorem grad_last (z : σ → ℂ) (i j : σ) : Dat.grad (D.Bp i j) z D.last = D.eta z i j := by
  have h1 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) (D.eta z i j) 0 := by
    have : (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) = fun s => D.B z i j + s * D.eta z i j := by
      funext s; exact congrFun (congrFun (D.B_line z s) i) j
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (D.eta z i j)).const_add (D.B z i j)
  have h2 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) (Dat.grad (D.Bp i j) z D.last) 0 := by
    have hf := (hasStrictFDerivAt_eval (D.Bp i j) (z + (0 : ℂ) • D.e)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℂ => z + s • D.e) D.e 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D.e).const_add z
    have := hf.comp_hasDerivAt (0 : ℂ) hg
    refine this.congr_deriv ?_
    rw [zero_smul, add_zero]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single D.last]
    · simp [e]
    · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
    · simp
  exact h2.unique h1

theorem BB_last (y a b : σ → ℂ) : D.BB y a b D.last = a ⬝ᵥ (D.eta (D.P y) *ᵥ b) := by
  simp only [BB, grad_last, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem K_ker {z y : σ → ℂ} {s : ℂ} (hy : D.P y = z - s • D.e) (a : σ → ℂ) : a ∈ D.K z s ↔ (D.J y)ᵀ *ᵥ a = 0 := by
  rw [K_eq, ← hy, LinearMap.mem_ker, mulVecLin_apply, ker_B]

/-- the package of Lemma 4 at one root -/
theorem root_pack {z y : σ → ℂ} {s : ℂ} (hy : D.P y = z - s • D.e) {T : Finset ℂ} {κ : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, κ s ∈ D.K z s) (h3 : ∑ s ∈ T, κ s = D.e1)
    (hs : s ∈ T) : ∃ F, D.Inv y F ∧ F ∈ O σ 2 ∧ D.lin y F = κ s ∧
      NCL.hs F = Matrix.of (fun t t' => ∑ i, κ s i * eval y (pderiv t' (pderiv t (D.p i)))) ∧ ∀ g α, D.Rt y g α → NCL.hs F *ᵥ α ≠ 0 := by
  have hη : D.eta (D.P y) = D.eta z := by rw [hy, eta_line']
  obtain ⟨F, f1, f2, f3, f4⟩ := lin_of_ker (D := D) (κ s) ((D.K_ker hy _).mp (h1 s hs))
  refine ⟨F, f1, f2, f3, f4, fun g α hα => ?_⟩
  refine C1 f1 f2 D.h (by exact_mod_cast D.h_pos.ne') (fun b hb => ?_) (fun a ha h => ?_) hα
  · rw [BB_last, hη, f3]; exact D.kap_pair h1 h3 hs ((D.K_ker hy b).mpr hb)
  · refine D.K_nondeg ((D.K_ker hy a).mpr ha) fun b hb => ?_
    have := h b ((D.K_ker hy b).mp hb)
    rwa [BB_last, hη] at this

/-- Lemma 4: `kappa` is not zero at a root -/
theorem kap_ne {z : σ → ℂ} {s : ℂ} {T : Finset ℂ} {κ : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, κ s ∈ D.K z s) (h3 : ∑ s ∈ T, κ s = D.e1)
    (hs : s ∈ T) (hK : D.K z s ≠ ⊥) : κ s ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
  obtain ⟨F, -, -, -, f4, f5⟩ := D.root_pack hy h1 h3 hs
  have hz : NCL.hs F = 0 := by rw [f4, h0]; ext; simp
  apply hK
  rw [eq_bot_iff]; intro a ha
  exact J_inj_of_no_root (D := D) (y := y) (fun g α hα => f5 g α hα (by rw [hz, zero_mulVec])) ((D.K_ker hy a).mp ha)

theorem K_pow {z : σ → ℂ} {s : ℂ} {a : σ → ℂ} (ha : a ∈ D.K z s) (k : ℕ) : D.U z ^ k *ᵥ a = s ^ k • a := by
  rw [mem_K] at ha
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, ha, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem K_sum_zero {z : σ → ℂ} {T : Finset ℂ} {v : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, v s ∈ D.K z s) (h : ∑ s ∈ T, v s = 0) : ∀ s ∈ T, v s = 0 := by
  have := (iSupIndep_iff_forall_dfinsupp _).mp (D.K_indep z)
  classical
  intro s hs
  have hd := (D.K_indep z) s
  rw [Submodule.disjoint_def] at hd
  refine hd _ (h1 s hs) ?_
  have h2 : v s = -∑ t ∈ T.erase s, v t := by rw [← Finset.add_sum_erase T v hs] at h; exact eq_neg_of_add_eq_zero_left h
  rw [h2]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun t ht => ?_)
  obtain ⟨hts, htT⟩ := Finset.mem_erase.mp ht
  exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem hts (h1 t htT))

theorem Bx (x a : σ → ℂ) (h : (D.J x)ᵀ *ᵥ a = 0) : D.U (D.P x) *ᵥ a = 0 := by
  have h1 := (D.ker_B x a).mpr h
  rw [← eta_U, ← mulVec_mulVec] at h1
  exact D.eta_inj _ h1

/-- Lemma 6, fixed points: the eigenvalues are 0 or `M`-th roots of unity -/
theorem Th_fix (M : ℕ) (x : σ → ℂ) : D.Th M x = x ↔ ∀ s, D.K (D.P x) s ≠ ⊥ → s * (s ^ M - 1) = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  have e0 : D.Th M x = x ↔ (D.J x)ᵀ *ᵥ (D.U (D.P x) ^ M *ᵥ D.e1 - D.e1) = 0 := by
    rw [Th_eq, mulVec_sub, Jt_e1, sub_eq_zero]
  have e2 : D.U (D.P x) ^ M *ᵥ D.e1 - D.e1 = ∑ s ∈ T, (s ^ M - 1) • κ s := by
    rw [← h3, mulVec_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s hs => by rw [D.K_pow (h1 s hs), sub_smul, one_smul]
  rw [e0, e2]
  constructor
  · intro h s hs
    have h4 := D.Bx x _ h
    rw [mulVec_sum] at h4
    have h5 := D.K_sum_zero (v := fun s => D.U (D.P x) *ᵥ ((s ^ M - 1) • κ s)) (fun s hs => by
      rw [mulVec_smul, (D.mem_K).mp (h1 s hs)]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 s hs))) h4 s (h2 s hs)
    simp only [mulVec_smul, (D.mem_K).mp (h1 s (h2 s hs)), smul_smul] at h5
    rw [mul_comm]; exact (smul_eq_zero.mp h5).resolve_right (D.kap_ne h1 h3 (h2 s hs) hs)
  · intro h
    refine (D.ker_B x _).mp ?_
    rw [← eta_U, ← mulVec_mulVec, mulVec_sum]
    rw [Finset.sum_eq_zero, mulVec_zero]
    intro s hs
    by_cases hK : D.K (D.P x) s = ⊥
    · have := h1 s hs; rw [hK, Submodule.mem_bot] at this; rw [this, smul_zero, mulVec_zero]
    · rw [mulVec_smul, (D.mem_K).mp (h1 s hs), smul_smul, mul_comm, h s hK, zero_smul]

/-- Lemma 6, zeros -/
theorem Th_zero (M : ℕ) (x : σ → ℂ) (h : D.Th M x = 0) : x = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  rw [Th_eq] at h
  have h4 := D.Bx x _ h
  rw [← h3, mulVec_sum, mulVec_sum] at h4
  have h5 := D.K_sum_zero (v := fun s => D.U (D.P x) *ᵥ (D.U (D.P x) ^ M *ᵥ κ s)) (fun s hs => by
      rw [D.K_pow (h1 s hs), mulVec_smul, (D.mem_K).mp (h1 s hs)]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 s hs))) h4
  have h6 : ∀ s, D.K (D.P x) s ≠ ⊥ → s = 0 := by
    intro s hs
    have h7 := h5 s (h2 s hs)
    rw [D.K_pow (h1 s (h2 s hs)), mulVec_smul, (D.mem_K).mp (h1 s (h2 s hs)), smul_smul] at h7
    have h8 := (smul_eq_zero.mp h7).resolve_right (D.kap_ne h1 h3 (h2 s hs) hs)
    rw [← pow_succ] at h8; exact pow_eq_zero_iff (Nat.succ_ne_zero M) |>.mp h8
  have h7 : D.K (D.P x) 0 = ⊤ := by
    rw [eq_top_iff, ← D.diagonalizable (D.P x)]
    refine iSup_le fun s => ?_
    by_cases hs : D.K (D.P x) s = ⊥
    · rw [hs]; exact bot_le
    · rw [h6 s hs]
  have h8 : D.e1 ∈ D.K (D.P x) 0 := by rw [h7]; trivial
  rw [← D.Jt_e1 x]; exact (D.K_ker (by rw [zero_smul, sub_zero]) _).mp h8

theorem de_cp (x x' : σ → ℂ) (f : MvPolynomial σ ℂ) : de x x' (aeval D.p f) = Dat.grad f (D.P x) ⬝ᵥ (D.J x *ᵥ x') := by
  have h1 : de x x' (aeval D.p f) = Dat.grad (aeval D.p f) x ⬝ᵥ x' := rfl
  rw [h1, D.grad_comp, mulVec_transpose, ← dotProduct_mulVec]

theorem Bp_symm (i j : σ) : D.Bp i j = D.Bp j i := pext fun z => congrFun (congrFun (D.B_symm z) j) i

theorem swap3 (a b q : σ → ℂ) (g : σ → σ → σ → ℂ) (hg : ∀ i j, g i j = g j i) :
    ∑ k, (∑ i, ∑ j, a i * b j * g i j k) * q k = b ⬝ᵥ ((Matrix.of fun i j => ∑ k, g i j k * q k) *ᵥ a) := by
  simp only [dotProduct, mulVec, of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hg i j]; ring

theorem dpow_zero (U : Matrix σ σ ℂ) (k : ℕ) : dpow U 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dpow, ih, zero_mul, mul_zero, add_zero]

/-- Lemma 7: the fixed points of Theta are simple -/
theorem Th_simple (M : ℕ) (hM : 1 ≤ M) (x : σ → ℂ) (hx : D.Th M x = x) (x' : σ → ℂ)
    (hd : ∀ t, ∑ j, eval x (pderiv j (D.Tp M t)) * x' j = x' t) : x' = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  have hroot := (D.Th_fix M x).mp hx
  set z := D.P x with hz
  set Ux := D.cp D.Up with hUx
  have evU : ev x Ux = D.U z := by rw [hUx, ev_cp, ev_Up]
  set A := dv x x' Ux with hA
  let η' := D.cp D.etap
  have evη : ev x η' = D.eta z := by rw [ev_cp, ev_etap]
  let R : Matrix σ σ (MvPolynomial σ ℂ) := D.Jpᵀ * (Ux ^ M - 1)
  have hR0 : ev x R *ᵥ D.e1 = 0 := by
    have : ev x R = (D.J x)ᵀ * (D.U z ^ M - 1) := by
      rw [ev_mul, show ev x (Ux ^ M - 1) = ev x (Ux ^ M) - ev x 1 from map_sub _ _ _, ev_pow, evU, show ev x (1 : Matrix σ σ (MvPolynomial σ ℂ)) = 1 from map_one _]; rfl
    rw [this, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, Jt_e1, ← Th_eq, hx, sub_self]
  have hRd : dv x x' R *ᵥ D.e1 = 0 := by
    funext t
    rw [e1, mulVec_single_one]
    have e2 : R t D.one = D.Tp M t - X t := by
      have h5 : (D.Jpᵀ) t D.one = X t := pext fun u => by
        rw [eval_X]; exact congrFun (D.grad_one u) t
      simp only [R]; rw [Matrix.mul_sub, mul_one, Matrix.sub_apply, h5]; rfl
    change de x x' (R t D.one) = 0
    rw [e2]
    have := de_add x x' (D.Tp M t - X t) (X t)
    rw [sub_add_cancel, de_X, show de x x' (D.Tp M t) = x' t from hd t] at this
    linear_combination -this
  have hJR : D.Jp * R = η' * (Ux * (Ux ^ M - 1)) := by
    have h5 : D.Jp * D.Jpᵀ = η' * Ux := by
      refine Matrix.ext fun i j => ?_
      refine pext fun u => ?_
      have e3 : ev u (D.Jp * D.Jpᵀ) = ev u (η' * Ux) := by
        rw [ev_mul, ev_mul, ev_cp, ev_etap, hUx, ev_cp, ev_Up, eta_U, B_P]; rfl
      exact congrFun (congrFun e3 i) j
    simp only [R]; rw [← mul_assoc, h5, mul_assoc]
  have hG : dv x x' (Ux * (Ux ^ M - 1)) *ᵥ D.e1 = 0 := by
    have e3 : ev x (Ux * (Ux ^ M - 1)) *ᵥ D.e1 = 0 := by
      refine D.eta_inj z ?_
      rw [mulVec_mulVec, ← evη, ← ev_mul, ← hJR, ev_mul, ← mulVec_mulVec, hR0, mulVec_zero]
    have e4 := congrArg (fun A => dv x x' A *ᵥ D.e1) hJR
    simp only [dv_mul x x' D.Jp R, dv_mul x x' η' (Ux * (Ux ^ M - 1)), add_mulVec, ← mulVec_mulVec, hR0, hRd, e3, mulVec_zero, add_zero, zero_add] at e4
    rw [evη] at e4
    exact D.eta_inj z e4.symm
  have hG' : (dpow (D.U z) A (M + 1) - A) *ᵥ D.e1 = 0 := by
    have : Ux * (Ux ^ M - 1) = Ux ^ (M + 1) - Ux := by rw [mul_sub, mul_one, pow_succ']
    rw [this, dv_sub, dv_pow, evU] at hG; exact hG
  have hblock : ∀ s ∈ T, D.K z s ≠ ⊥ → ∀ b ∈ D.K z s, b ⬝ᵥ (D.eta z *ᵥ (A *ᵥ κ s)) = 0 := by
    intro s hs hK b hb
    have hl : (D.eta z *ᵥ b) ᵥ* D.U z = s • (D.eta z *ᵥ b) := by rw [U_self, (D.mem_K).mp hb, mulVec_smul]
    have h5 : (D.eta z *ᵥ b) ⬝ᵥ ((dpow (D.U z) A (M + 1) - A) *ᵥ D.e1) = 0 := by rw [hG', dotProduct_zero]
    rw [← h3, mulVec_sum, dotProduct_sum] at h5
    have h6 : ∀ t ∈ T, (D.eta z *ᵥ b) ⬝ᵥ ((dpow (D.U z) A (M + 1) - A) *ᵥ κ t) = (geo s t (M + 1) - 1) * ((D.eta z *ᵥ b) ⬝ᵥ (A *ᵥ κ t)) := by
      intro t ht
      rw [sub_mulVec, dotProduct_sub, dpow_pair hl ((D.mem_K).mp (h1 t ht))]; ring
    have hs0 := hroot s hK
    rw [Finset.sum_eq_single s] at h5
    · rw [h6 s hs, geo_eq] at h5
      have h7 : ((M : ℂ) + 1) * s ^ M - 1 ≠ 0 := by
        have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        rcases mul_eq_zero.mp hs0 with h | h
        · rw [h, zero_pow (by omega)]; simp
        · rw [sub_eq_zero.mp h]; simpa using hMc
      have h8 := (mul_eq_zero.mp h5).resolve_left h7
      rw [D.eta_sym z b, dotProduct_comm]; rw [dotProduct_comm] at h8; rwa [dotProduct_comm]
    · intro t ht hts
      rw [h6 t ht]
      by_cases hKt : D.K z t = ⊥
      · have := h1 t ht; rw [hKt, Submodule.mem_bot] at this; rw [this, mulVec_zero, dotProduct_zero, mul_zero]
      · have ht0 := hroot t hKt
        have h7 := geo_ne s t (M + 1)
        have h8 : (s - t) * (geo s t (M + 1) - 1) = 0 := by rw [mul_sub, h7]; rw [pow_succ, pow_succ]; linear_combination hs0 - ht0
        rw [(mul_eq_zero.mp h8).resolve_left (sub_ne_zero.mpr (Ne.symm hts)), zero_mul]
    · exact fun h => absurd hs h
  have hJx' : D.J x *ᵥ x' = 0 := by
    have hall : ∀ b : σ → ℂ, b ⬝ᵥ (D.J x *ᵥ x') = 0 := by
      intro b
      have hb : b ∈ ⨆ s, D.K z s := by rw [D.diagonalizable z]; trivial
      refine Submodule.iSup_induction _ (motive := fun b => b ⬝ᵥ (D.J x *ᵥ x') = 0) hb (fun s b hb => ?_) (zero_dotProduct _) fun x y hx hy => by rw [add_dotProduct, hx, hy, add_zero]
      by_cases hK : D.K z s = ⊥
      · rw [hK, Submodule.mem_bot] at hb; rw [hb, zero_dotProduct]
      have hs := h2 s hK
      obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
      obtain ⟨F, f1, f2, f3, -, f5⟩ := D.root_pack hy h1 h3 hs
      refine C2 f1 f2 f5 _ (fun b' hb' => ?_) b ((D.K_ker hy b).mp hb)
      have hb'K := (D.K_ker hy b').mpr hb'
      rw [f3]
      let Bs : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun i j => tr (-(s • D.e)) (D.Bp i j)
      have e5 : D.cp Bs = η' * (Ux - Matrix.diagonal fun _ => C s) := by
        refine Matrix.ext fun i j => ?_
        refine pext fun u => ?_
        have e3 : ev u (D.cp Bs) = ev u (η' * (Ux - Matrix.diagonal fun _ => C s)) := by
          rw [ev_mul, ev_cp, show ev u η' = D.eta (D.P u) from by rw [ev_cp, ev_etap], show ev u (Ux - Matrix.diagonal fun _ => C s) = ev u Ux - ev u (Matrix.diagonal fun _ => C s) from map_sub _ _ _, show ev u Ux = D.U (D.P u) from by rw [hUx, ev_cp, ev_Up]]
          have e6 : ev u (Matrix.diagonal fun _ : σ => (C s : MvPolynomial σ ℂ)) = s • (1 : Matrix σ σ ℂ) := by
            ext i j; change eval u (Matrix.diagonal (fun _ : σ => (C s : MvPolynomial σ ℂ)) i j) = _
            rw [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
          rw [e6, eta_U_sub]
          ext i j; change eval (D.P u) (tr (-(s • D.e)) (D.Bp i j)) = eval _ (D.Bp i j)
          rw [eval_tr, ← sub_eq_add_neg]
        exact congrFun (congrFun e3 i) j
      have e7 : dv x x' (Matrix.diagonal fun _ : σ => (C s : MvPolynomial σ ℂ)) = 0 := by
        ext i j; simp only [dv, map_apply, Matrix.diagonal_apply]; split_ifs
        · exact de_C _ _ _
        · simpa using de_C x x' 0
      have e8 : dv x x' (D.cp Bs) *ᵥ κ s = D.eta z *ᵥ (A *ᵥ κ s) := by
        rw [e5, dv_mul, dv_sub, e7, sub_zero, evη, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        have : ev x (Ux - Matrix.diagonal fun _ => C s) *ᵥ κ s = 0 := by
          have e6 : ev x (Matrix.diagonal fun _ : σ => (C s : MvPolynomial σ ℂ)) = s • (1 : Matrix σ σ ℂ) := by
            ext i j; change eval x (Matrix.diagonal (fun _ : σ => (C s : MvPolynomial σ ℂ)) i j) = _
            rw [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
          rw [show ev x (Ux - Matrix.diagonal fun _ => C s) = ev x Ux - ev x (Matrix.diagonal fun _ => C s) from map_sub _ _ _, evU, e6, sub_mulVec, (D.mem_K).mp (h1 s hs), smul_mulVec, one_mulVec, sub_self]
        rw [this, mulVec_zero, zero_add]
      have e9 := hblock s hs hK b' hb'K
      rw [← e8] at e9
      rw [← e9]
      have e10 : ∀ i j, dv x x' (D.cp Bs) i j = ∑ k, Dat.grad (D.Bp i j) (D.P y) k * (D.J x *ᵥ x') k := by
        intro i j
        change de x x' (aeval D.p (tr (-(s • D.e)) (D.Bp i j))) = _
        rw [de_cp, Dat.grad_tr, ← sub_eq_add_neg, ← hz, hy]; rfl
      have e11 : dv x x' (D.cp Bs) = Matrix.of fun i j => ∑ k, Dat.grad (D.Bp i j) (D.P y) k * (D.J x *ᵥ x') k := by
        ext i j; exact e10 i j
      rw [e11]
      exact swap3 _ _ _ _ fun i j => by rw [D.Bp_symm i j]
    funext i
    simpa using hall (Pi.single i 1)
  have hA0 : A = 0 := by
    ext i j
    change de x x' (aeval D.p (D.Up i j)) = 0
    rw [de_cp, hJx', dotProduct_zero]
  have hb0 : dv x x' D.Jpᵀ *ᵥ (∑ s ∈ T, (s ^ M - 1) • κ s) = 0 := by
    have e2 : ∑ s ∈ T, (s ^ M - 1) • κ s = ev x (Ux ^ M - 1) *ᵥ D.e1 := by
      rw [show ev x (Ux ^ M - 1) = ev x (Ux ^ M) - ev x 1 from map_sub _ _ _, ev_pow, evU, show ev x (1 : Matrix σ σ (MvPolynomial σ ℂ)) = 1 from map_one _,
        sub_mulVec, one_mulVec, ← h3, mulVec_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [D.K_pow (h1 s hs), sub_smul, one_smul]
    have e3 : dv x x' (Ux ^ M - 1) = 0 := by rw [dv_sub, dv_pow, dv_one, ← hA, hA0, dpow_zero, sub_zero]
    simp only [R] at hRd
    rw [dv_mul, e3, mul_zero, add_zero, ← mulVec_mulVec, ← e2] at hRd
    exact hRd
  by_cases hK : D.K z 0 = ⊥
  · have h5 : ∀ a, (D.J x)ᵀ *ᵥ a = 0 → a = 0 := fun a ha => by
      have := (D.K_ker (z := z) (y := x) (s := 0) (by rw [zero_smul, sub_zero]) a).mpr ha
      rwa [hK, Submodule.mem_bot] at this
    by_contra hne
    have h6 : (D.J x).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨x', hne, hJx'⟩
    rw [← det_transpose] at h6
    obtain ⟨a, ha, ha'⟩ := exists_mulVec_eq_zero_iff.mpr h6
    exact ha (h5 a ha')
  · have h0T := h2 0 hK
    have e2 : ∑ s ∈ T, (s ^ M - 1) • κ s = -κ 0 := by
      rw [Finset.sum_eq_single 0]
      · rw [zero_pow (by omega)]; simp
      · intro s hs hs0
        by_cases hKs : D.K z s = ⊥
        · have := h1 s hs; rw [hKs, Submodule.mem_bot] at this; rw [this, smul_zero]
        · rw [(mul_eq_zero.mp (hroot s hKs)).resolve_left hs0, zero_smul]
      · exact fun h => absurd h0T h
    obtain ⟨F, f1, f2, f3, f4, f5⟩ := D.root_pack (z := z) (y := x) (s := 0) (by rw [zero_smul, sub_zero]) h1 h3 h0T
    refine C3 f1 f5 hJx' ?_
    rw [e2, mulVec_neg, neg_eq_zero] at hb0
    rw [← hb0, f4]
    funext t
    simp only [mulVec, dotProduct, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = de x x' (pderiv t (D.p i)) * κ 0 i
    rw [de, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Corollary 8: the number of fixed points of Theta in each stable subspace -/
theorem Th_count (M : ℕ) (hM : 1 ≤ M) (E : Submodule ℂ (σ → ℂ)) (hE : ∀ x ∈ E, D.Th M x ∈ E) :
    Set.ncard {x : σ → ℂ | x ∈ E ∧ D.Th M x = x} = (M * D.h + 1) ^ finrank ℂ E := by
  have h1 := NCBez.bez_sub (D.Tp M) (M * D.h + 1) (by have := Nat.mul_le_mul hM D.h_ge; omega) (D.Tp_hom M)
    (fun x hx => D.Th_zero M x (funext hx)) (fun x hx x' hx' => D.Th_simple M hM x (funext hx) x' hx') E hE
  rw [← h1]; congr 1; ext x
  exact and_congr_right fun _ => ⟨fun h t => congrFun h t, fun h => funext h⟩

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

noncomputable def v1 : σ → ℂ := D.exists_v1.choose

theorem P_v1 : D.P D.v1 = -D.e := D.exists_v1.choose_spec.1

theorem c_v1 : D.act D.c D.v1 = D.ze • D.v1 := D.exists_v1.choose_spec.2.1

theorem v1_reg : ∀ w, D.act w D.v1 = D.v1 → w = 1 := D.exists_v1.choose_spec.2.2.1

theorem v1_ne : D.v1 ≠ 0 := D.exists_v1.choose_spec.2.2.2.1

theorem v1_mult : ∀ x, D.act D.c x = D.ze • x → ∃ a : ℂ, x = a • D.v1 := D.exists_v1.choose_spec.2.2.2.2

/-- the chart at infinity with the sharp asymptotic form -/
theorem infty' (z : σ → ℂ) : ∃ (R : ℝ) (F : ℂ → σ → ℂ), 0 < R ∧
    ContinuousOn F {t | R < ‖t‖} ∧
    (∀ t, R < ‖t‖ → D.P (F t) = z + (-t ^ D.h) • D.e ∧ F (D.ze * t) = D.act D.c (F t)) ∧
    Tendsto (fun t => F t - t • D.v1) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hP := D.P_v1
  have hc := D.c_v1
  have hreg := D.v1_reg
  set v1 := D.v1
  have hQ : D.P v1 ∈ D.Q := (D.mem_Q v1).mpr hreg
  have hs := D.hasStrict' v1 hQ
  let ψ := hs.toOpenPartialHomeomorph D.P
  have hψs : v1 ∈ ψ.source := hs.mem_toOpenPartialHomeomorph_source
  have hψ : ∀ x, ψ x = D.P x := fun _ => rfl
  let N : Set (σ → ℂ) := {x | x ∈ ψ.source ∧ D.ze • D.act D.c⁻¹ x ∈ ψ.source}
  have hcont : Continuous (fun x => D.ze • D.act D.c⁻¹ x) := ((D.act D.c⁻¹).continuous_of_finiteDimensional).const_smul D.ze
  have hNo : IsOpen N := ψ.open_source.inter (ψ.open_source.preimage hcont)
  have hvN : v1 ∈ N := by
    refine ⟨hψs, ?_⟩
    have : D.ze • D.act D.c⁻¹ v1 = v1 := by
      rw [← map_smul, show D.ze • v1 = D.act D.c v1 from hc.symm, act_inv_act]
    simpa only [this] using hψs
  let T : Set (σ → ℂ) := ψ.target ∩ ψ.symm ⁻¹' N
  have hTo : IsOpen T := ψ.isOpen_inter_preimage_symm hNo
  have hψe : ψ.symm (-D.e) = v1 := by rw [← hP, ← hψ, ψ.left_inv hψs]
  have hvT : -D.e ∈ T := by
    rw [← hP]
    refine ⟨ψ.map_source hψs, ?_⟩
    rw [Set.mem_preimage, ← hψ, ψ.left_inv hψs]; exact hvN
  let k : ℂ → σ → ℂ := fun t => -D.e + D.sc t⁻¹ z
  let k0 : ℂ → σ → ℂ := fun s => -D.e + D.sc s z
  have hk0 : k0 0 = -D.e := by
    simp only [k0]
    rw [show D.sc 0 z = 0 from funext fun k => by have := D.d_ge k; simp [sc]; omega, add_zero]
  have hk0c : Continuous k0 := by simp only [k0]; unfold sc; fun_prop
  have hk : Tendsto k (Bornology.cobounded ℂ) (𝓝 (-D.e)) := by
    have h2 := hk0c.tendsto 0
    rw [hk0] at h2
    exact h2.comp tendsto_inv₀_cobounded
  have hev : ∀ᶠ t in Bornology.cobounded ℂ, k t ∈ T := hk (hTo.mem_nhds hvT)
  rw [← comap_norm_atTop, eventually_comap] at hev
  obtain ⟨R0, hR0⟩ := (hev.and (eventually_ge_atTop 0)).exists_forall_of_atTop
  have hkT : ∀ t : ℂ, R0 + 1 < ‖t‖ → k t ∈ T := fun t ht => (hR0 ‖t‖ (by linarith)).1 t rfl
  have hR00 := (hR0 R0 le_rfl).2
  have hnz : ∀ t : ℂ, R0 + 1 < ‖t‖ → t ≠ 0 := fun t ht h => by rw [h, norm_zero] at ht; linarith
  have hF : ∀ t : ℂ, R0 + 1 < ‖t‖ → D.P (t • ψ.symm (k t)) = z + (-t ^ D.h) • D.e ∧
      (D.ze * t) • ψ.symm (k (D.ze * t)) = D.act D.c (t • ψ.symm (k t)) := by
    intro t ht
    have ht0 := hnz t ht
    have h1 : D.P (ψ.symm (k t)) = k t := ψ.right_inv (hkT t ht).1
    constructor
    · rw [P_smul, h1, sc_add, ← sc_mul, mul_inv_cancel₀ ht0, sc_e, add_comm]
      congr 1; funext j; simp [sc]
    · have hzt : R0 + 1 < ‖D.ze * t‖ := by rw [norm_mul, D.ze_norm, one_mul]; exact ht
      have h2 : D.P (ψ.symm (k (D.ze * t))) = k (D.ze * t) := ψ.right_inv (hkT _ hzt).1
      have h3 : D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) ∈ ψ.source := (hkT _ hzt).2.2
      have h4 : D.P (D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t)))) = k t := by
        rw [P_smul, P_act, h2, sc_add, ← sc_mul, sc_e, D.ze_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ D.ze_ne, one_mul, neg_one_smul]
      have h5 : ψ.symm (k t) = D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) := by rw [← h4, ← hψ, ψ.left_inv h3]
      rw [h5, map_smul, map_smul, D.act_act_inv, smul_smul, mul_comm t]
  refine ⟨R0 + 1, fun t => t • ψ.symm (k t), by linarith, ?_, hF, ?_⟩
  · refine continuousOn_id.smul (ψ.continuousOn_symm.comp ?_ fun t ht => (hkT t ht).1)
    have : ContinuousOn (fun t : ℂ => t⁻¹) {t | R0 + 1 < ‖t‖} := continuousOn_inv₀.mono fun t ht => hnz t ht
    exact hk0c.comp_continuousOn this
  ·
    have hd : ∃ δ : σ → ℂ, Tendsto (fun t => t • ψ.symm (k t) - t • v1) (Bornology.cobounded ℂ) (𝓝 δ) := by
      have h1 : DifferentiableAt ℂ ψ.symm (k0 0) := by
        rw [hk0, ← hP]; exact hs.to_localInverse.hasFDerivAt.differentiableAt
      have h2 : DifferentiableAt ℂ k0 0 := by
        rw [differentiableAt_pi]; intro i; simp only [k0, sc]
        change DifferentiableAt ℂ (fun s : ℂ => (-D.e) i + s ^ D.d i * z i) 0
        fun_prop
      have h3 := (h1.comp (0 : ℂ) h2).hasDerivAt
      have h4 := h3.tendsto_slope
      refine ⟨_, (h4.comp (tendsto_inv₀_cobounded'  (α := ℂ))).congr' ?_⟩
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with t ht
      have ht : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
      simp only [Function.comp, slope, sub_zero, inv_inv, vsub_eq_sub, hk0, hψe]
      rw [smul_sub]
    obtain ⟨δ, hδ⟩ := hd
    have h1 : Tendsto (fun t : ℂ => D.ze * t) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa [norm_mul, D.ze_norm] using tendsto_norm_cobounded_atTop (E := ℂ)
    have h2 := hδ.comp h1
    have h3 : Tendsto (fun t => D.act D.c (t • ψ.symm (k t) - t • v1)) (Bornology.cobounded ℂ) (𝓝 (D.act D.c δ)) :=
      ((D.act D.c).continuous_of_finiteDimensional.tendsto δ).comp hδ
    have h4 : D.act D.c δ = δ := by
      refine tendsto_nhds_unique (h3.congr' ?_) h2
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (R0 + 1)] with t ht
      simp only [Function.comp]
      rw [(hF t ht).2, map_sub, map_smul _ t v1, hc, smul_smul, mul_comm t]
    rw [D.c_fix δ h4] at hδ; exact hδ

variable {D}

theorem lift_eq {Ω : Set ℂ} (hc : IsPreconnected Ω) {q f g : ℂ → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) (hg : D.IsLift Ω q g) {u0 : ℂ} (h0 : u0 ∈ Ω) (h : f u0 = g u0) : ∀ u ∈ Ω, f u = g u := by
  obtain ⟨w, hw⟩ := D.lift_unique hc ⟨u0, h0⟩ hQ hf hg
  have : w = 1 := D.act_unique (hQ u0 h0) (hf.2 u0 h0) (by rw [← hw u0 h0, act_one, h])
  intro u hu; rw [hw u hu, this, act_one]

theorem lift_extend {Ω Ω0 : Set ℂ} (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hc0 : Convex ℝ Ω0) {q f0 : ℂ → σ → ℂ} (hq : Continuous q)
    (hQ : ∀ u ∈ Ω, q u ∈ D.Q) (hf0 : D.IsLift Ω0 q f0) (hne : (Ω ∩ Ω0).Nonempty) :
    ∃ f, D.IsLift Ω q f ∧ ∀ u ∈ Ω ∩ Ω0, f u = f0 u := by
  obtain ⟨u0, h1, h2⟩ := hne
  obtain ⟨f, hf, hf1⟩ := D.exists_lift hc ho hq.continuousOn hQ h1 (hf0.2 u0 h2)
  exact ⟨f, hf, lift_eq (hc.inter hc0).isPreconnected (fun u hu => hQ u hu.1) (hf.mono Set.inter_subset_left) (hf0.mono Set.inter_subset_right) ⟨h1, h2⟩ hf1⟩

theorem lift_analytic {Ω : Set ℂ} (ho : IsOpen Ω) {q f : ℂ → σ → ℂ} (hq : Differentiable ℂ q) (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) {u : ℂ} (hu : u ∈ Ω) : AnalyticAt ℂ f u :=
  (D.lift_differentiable ho hQ hq.differentiableOn hf).analyticAt (ho.mem_nhds hu)

noncomputable def st (M : ℕ) (j : ℤ) : ℝ := 2 * Real.pi * j / M

theorem st_lt {M : ℕ} (hM : 1 ≤ M) {i j : ℤ} (h : i < j) : st M i < st M j := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : (i : ℝ) < j := by exact_mod_cast h
  unfold st; have := Real.pi_pos; gcongr

theorem st_add {M : ℕ} (hM : 1 ≤ M) (j : ℤ) : st M (j + M) = st M j + 2 * Real.pi := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  unfold st; push_cast; field_simp

noncomputable def fl (M : ℕ) (x : ℝ) : ℤ := ⌊M * x / (2 * Real.pi)⌋

theorem fl_iff {M : ℕ} (hM : 1 ≤ M) (x : ℝ) (j : ℤ) : fl M x = j ↔ st M j ≤ x ∧ x < st M (j + 1) := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 := Real.pi_pos
  rw [fl, Int.floor_eq_iff, st, st, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), div_le_iff₀ h1, lt_div_iff₀ h1]
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

variable (D)

/-- flat sections on the plane of `log z` with jumps `a j` -/
structure Web (M : ℕ) (a : ℤ → W) (f : ℂ → σ → ℂ) : Prop where
  an1 : ∀ w : ℂ, (∀ j, w.im ≠ st M j) → AnalyticAt ℂ f w
  an2 : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ f w
  an3 : ∀ j, ∀ w : ℂ, w.im = st M j → w.re < 0 → AnalyticAt ℂ (fun u => if u.im < st M j then f u else D.act (a j) (f u)) w
  per : ∀ w, f (w + 2 * Real.pi * Complex.I) = D.act D.c (f w)

noncomputable def qe (p : σ → ℂ) (w : ℂ) : σ → ℂ := p - Complex.exp w • D.e

structure WL (M : ℕ) (a : ℤ → W) (p : σ → ℂ) (f : ℂ → σ → ℂ) : Prop extends D.Web M a f where
  lift : ∀ w : ℂ, (w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) → D.P (f w) = D.qe p w
  asym : Tendsto (fun w => f w - Complex.exp (w / D.h) • D.v1) (comap Complex.re atTop) (𝓝 0)

/-- all roots of the pencil are 0 or `M`-th roots of unity -/
def Rts (M : ℕ) (p : σ → ℂ) : Prop := ∀ u : ℂ, p - u • D.e ∉ D.Q → u * (u ^ M - 1) = 0

variable {D}

theorem qe_Q {M : ℕ} (hM : 1 ≤ M) {p : σ → ℂ} (hp : D.Rts M p) {w : ℂ} (hw : w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) : D.qe p w ∈ D.Q := by
  by_contra h
  have h1 := (mul_eq_zero.mp (hp _ h)).resolve_left (Complex.exp_ne_zero _)
  rw [sub_eq_zero, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have e1 := congrArg Complex.re hn
  have e2 := congrArg Complex.im hn
  simp at e1 e2
  rcases hw with h | h
  · exact h (e1.resolve_left (by omega))
  · refine h n ?_
    unfold st; rw [eq_div_iff hM0]; linear_combination e2

theorem qe_diff (p : σ → ℂ) : Differentiable ℂ (D.qe p) := by
  unfold qe; fun_prop

theorem qe_per (p : σ → ℂ) (w : ℂ) : D.qe p (w + 2 * Real.pi * Complex.I) = D.qe p w := by
  unfold qe; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem IsLift.shift {Ω Ω' : Set ℂ} {p : σ → ℂ} {f : ℂ → σ → ℂ} (hf : D.IsLift Ω' (D.qe p) f)
    (h : ∀ w ∈ Ω, w + 2 * Real.pi * Complex.I ∈ Ω') : D.IsLift Ω (D.qe p) (fun w => f (w + 2 * Real.pi * Complex.I)) :=
  ⟨hf.1.comp (by fun_prop) h, fun w hw => by rw [hf.2 _ (h w hw), qe_per]⟩

theorem im_shift (w : ℂ) : (w + 2 * Real.pi * Complex.I).im = w.im + 2 * Real.pi ∧ (w + 2 * Real.pi * Complex.I).re = w.re := by
  constructor <;> simp

theorem sh_pos {w : ℂ} (h : 0 < w.re) : w + 2 * Real.pi * Complex.I ∈ {u : ℂ | 0 < u.re} := by
  have := (im_shift w).2; rw [Set.mem_ofPred_eq, this]; exact h

theorem sh_neg {w : ℂ} (h : w.re < 0) : w + 2 * Real.pi * Complex.I ∈ {u : ℂ | u.re < 0} := by
  have := (im_shift w).2; rw [Set.mem_ofPred_eq, this]; exact h

/-- every point with admissible roots has a labelled flat section -/
theorem exists_WL {M : ℕ} (hM : 1 ≤ M) {p : σ → ℂ} (hp : D.Rts M p) :
    ∃ (a : ℤ → W) (f : ℂ → σ → ℂ), D.WL M a p f ∧ ∀ j, a (j + M) = D.c * a j * D.c⁻¹ := by
  classical
  have hq := (qe_diff (D := D) p).continuous
  have hh := D.h_pos
  have hhC : (D.h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let H : Set ℂ := {u : ℂ | 0 < u.re}
  have hHQ : ∀ u ∈ H, D.qe p u ∈ D.Q := fun u hu => qe_Q hM hp (Or.inl (ne_of_gt hu))
  obtain ⟨R0, F, hR0, hFc, hF, hFa⟩ := D.infty' p
  let R1 : ℝ := max 1 (D.h * Real.log R0 + 1)
  have hbig : ∀ w : ℂ, R1 < w.re → R0 < ‖Complex.exp (w / D.h)‖ := by
    intro w hw
    rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hR0]
    have : (w / D.h).re = w.re / D.h := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    have h2 : (0 : ℝ) < D.h := by exact_mod_cast hh
    rw [this, lt_div_iff₀ h2]
    have := (le_max_right 1 (D.h * Real.log R0 + 1)).trans_lt hw
    linarith
  have hexp : ∀ w : ℂ, Complex.exp (w / D.h) ^ D.h = Complex.exp w := fun w => by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hhC]
  have hFl : D.IsLift {u : ℂ | R1 < u.re} (D.qe p) (fun w => F (Complex.exp (w / D.h))) := by
    refine ⟨hFc.comp (by fun_prop) fun w hw => hbig w hw, fun w hw => ?_⟩
    change D.P (F _) = _
    rw [(hF _ (hbig w hw)).1, hexp, neg_smul, ← sub_eq_add_neg]; rfl
  have hR1 : 0 < R1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨FH, hFH, hFHF⟩ := lift_extend (right_convex 0) (right_open 0) (right_convex R1) hq hHQ hFl
    ⟨((R1 + 1 : ℝ) : ℂ), by change 0 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith, by change R1 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith⟩
  have hFHF' : ∀ w : ℂ, R1 < w.re → FH w = F (Complex.exp (w / D.h)) := fun w hw => hFHF w ⟨hR1.trans hw, hw⟩
  have hFHp : ∀ w ∈ H, FH (w + 2 * Real.pi * Complex.I) = D.act D.c (FH w) := by
    refine lift_eq (right_convex 0).isPreconnected hHQ (hFH.shift fun w hw => sh_pos hw) (hFH.act D.c)
      (u0 := ((R1 + 1 : ℝ) : ℂ)) (by change 0 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith) ?_
    have h1 : R1 < (((R1 + 1 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
    rw [hFHF' _ (by rw [(im_shift _).2]; exact h1), hFHF' _ h1, ← (hF _ (hbig _ h1)).2, ze, ← Complex.exp_add]
    congr 2; field_simp; ring
  let A : ℤ → Set ℂ := fun j => strip (st M j) (st M (j + 1))
  have hAQ : ∀ j, ∀ u ∈ A j, D.qe p u ∈ D.Q := fun j u hu => qe_Q hM hp (Or.inr fun i hi => by
    have h1 := hu.1; have h2 := hu.2; rw [hi] at h1 h2
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (st_lt hM h) (not_lt.mpr h1.le)
    · subst h; exact lt_irrefl _ h1
    · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h) with h' | h'
      · rw [h'] at h2; exact lt_irrefl _ h2
      · exact absurd (st_lt hM h') (not_lt.mpr h2.le))
  have hmid : ∀ j, st M j < (st M j + st M (j + 1)) / 2 ∧ (st M j + st M (j + 1)) / 2 < st M (j + 1) := fun j => by
    have := st_lt hM (lt_add_one j); constructor <;> linarith
  have hf : ∀ j, ∃ f, D.IsLift (A j) (D.qe p) f ∧ ∀ u ∈ A j ∩ H, f u = FH u := fun j =>
    lift_extend (strip_convex _ _) (strip_open _ _) (right_convex 0) hq (hAQ j) hFH ⟨⟨1, (st M j + st M (j + 1)) / 2⟩, hmid j, by change (0 : ℝ) < 1; norm_num⟩
  choose fs hfs hfsH using hf
  let B : ℤ → Set ℂ := fun j => strip (st M (j - 1)) (st M (j + 1)) ∩ {u | u.re < 0}
  have hBc : ∀ j, Convex ℝ (B j) := fun j => (strip_convex _ _).inter (left_convex 0)
  have hBo : ∀ j, IsOpen (B j) := fun j => (strip_open _ _).inter (left_open 0)
  have hBQ : ∀ j, ∀ u ∈ B j, D.qe p u ∈ D.Q := fun j u hu => qe_Q hM hp (Or.inl (ne_of_lt hu.2))
  let lo : ℤ → ℂ := fun j => ⟨-1, (st M (j - 1) + st M (j - 1 + 1)) / 2⟩
  let up : ℤ → ℂ := fun j => ⟨-1, (st M j + st M (j + 1)) / 2⟩
  have hloA : ∀ j, lo j ∈ A (j - 1) := fun j => hmid (j - 1)
  have hupA : ∀ j, up j ∈ A j := fun j => hmid j
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hlB : ∀ j, ∀ u ∈ A (j - 1), u.re < 0 → u ∈ B j := fun j u hu h => ⟨⟨hu.1, by
    have := hu.2; rw [sub_add_cancel] at this; exact this.trans (st_lt hM (lt_add_one j))⟩, h⟩
  have huB : ∀ j, ∀ u ∈ A j, u.re < 0 → u ∈ B j := fun j u hu h => ⟨⟨(st_lt hM (sub_one_lt j)).trans hu.1, hu.2⟩, h⟩
  have hg : ∀ j, ∃ g, D.IsLift (B j) (D.qe p) g ∧ ∀ u ∈ B j ∩ A (j - 1), g u = fs (j - 1) u := fun j =>
    lift_extend (hBc j) (hBo j) (strip_convex _ _) hq (hBQ j) (hfs (j - 1)) ⟨lo j, hlB j _ (hloA j) hneg, hloA j⟩
  choose gs hgs hgsl using hg
  have ha : ∀ j, ∃ w, ∀ u ∈ B j ∩ A j, gs j u = D.act w (fs j u) := fun j =>
    D.lift_unique ((hBc j).inter (strip_convex _ _)).isPreconnected ⟨up j, huB j _ (hupA j) hneg, hupA j⟩ (fun u hu => hBQ j u hu.1)
      ((hfs j).mono Set.inter_subset_right) ((hgs j).mono Set.inter_subset_left)
  choose a hau using ha
  have shA : ∀ j, ∀ w ∈ A j, w + 2 * Real.pi * Complex.I ∈ A (j + M) := fun j w hw => by
    constructor
    · rw [(im_shift w).1, st_add hM]; linarith [hw.1]
    · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.2]
  have shB : ∀ j, ∀ w ∈ B j, w + 2 * Real.pi * Complex.I ∈ B (j + M) := fun j w hw => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [(im_shift w).1, show j + (M : ℤ) - 1 = j - 1 + M by ring, st_add hM]; linarith [hw.1.1]
    · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.1.2]
    · exact sh_neg hw.2
  have pf : ∀ j, ∀ w ∈ A j, fs (j + M) (w + 2 * Real.pi * Complex.I) = D.act D.c (fs j w) := fun j => by
    have hu0 : (⟨1, (st M j + st M (j + 1)) / 2⟩ : ℂ) ∈ A j := hmid j
    have hu1 : (⟨1, (st M j + st M (j + 1)) / 2⟩ : ℂ) ∈ H := by change (0 : ℝ) < 1; norm_num
    refine lift_eq (strip_convex _ _).isPreconnected (hAQ j) ((hfs (j + M)).shift (shA j)) ((hfs j).act D.c) hu0 ?_
    rw [hfsH _ _ ⟨shA j _ hu0, sh_pos hu1⟩, hfsH _ _ ⟨hu0, hu1⟩, hFHp _ hu1]
  have pg : ∀ j, ∀ w ∈ B j, gs (j + M) (w + 2 * Real.pi * Complex.I) = D.act D.c (gs j w) := fun j => by
    have h1 := hlB j _ (hloA j) hneg
    refine lift_eq (hBc j).isPreconnected (hBQ j) ((hgs (j + M)).shift (shB j)) ((hgs j).act D.c) h1 ?_
    have h2 := shA (j - 1) _ (hloA j)
    rw [show j - 1 + (M : ℤ) = j + M - 1 by ring] at h2
    rw [hgsl _ _ ⟨shB j _ h1, h2⟩, hgsl _ _ ⟨h1, hloA j⟩, ← pf (j - 1) _ (hloA j)]
    rw [show j - 1 + (M : ℤ) = j + M - 1 by ring]
  have pa : ∀ j, a (j + M) = D.c * a j * D.c⁻¹ := fun j => by
    have h1 := huB j _ (hupA j) hneg
    have h2 := hau (j + M) _ ⟨shB j _ h1, shA j _ (hupA j)⟩
    rw [pg j _ h1, pf j _ (hupA j), hau j _ ⟨h1, hupA j⟩, ← act_mul, ← act_mul] at h2
    have := D.act_unique (hAQ j _ (hupA j)) ((hfs j).2 _ (hupA j)) h2
    rw [this]; group
  let f : ℂ → σ → ℂ := fun w => if 0 < w.re then FH w else
    if w.im = st M (fl M w.im) then (if w.re = 0 then 0 else D.act (a (fl M w.im))⁻¹ (gs (fl M w.im) w)) else fs (fl M w.im) w
  have flA : ∀ j, ∀ w ∈ A j, fl M w.im = j := fun j w hw => (fl_iff hM _ _).mpr ⟨hw.1.le, hw.2⟩
  have fA : ∀ j, ∀ w ∈ A j, f w = fs j w := fun j w hw => by
    simp only [f]
    split_ifs with h1 h2 h3
    · exact (hfsH j w ⟨hw, h1⟩).symm
    · rw [flA j w hw] at h2; exact absurd hw.1 (by rw [h2]; exact lt_irrefl _)
    · rw [flA j w hw] at h2; exact absurd hw.1 (by rw [h2]; exact lt_irrefl _)
    · rw [flA j w hw]
  have fH : ∀ w ∈ H, f w = FH w := fun w hw => if_pos hw
  have fB : ∀ j, ∀ u ∈ B j, (if u.im < st M j then f u else D.act (a j) (f u)) = gs j u := fun j u hu => by
    have hnp : ¬ 0 < u.re := not_lt.mpr (le_of_lt hu.2)
    split_ifs with h
    · have h1 : u ∈ A (j - 1) := ⟨hu.1.1, by rw [sub_add_cancel]; exact h⟩
      rw [fA _ u h1, hgsl j u ⟨hu, h1⟩]
    · rcases eq_or_lt_of_le (not_lt.mp h) with h' | h'
      · have h2 : fl M u.im = j := (fl_iff hM _ _).mpr ⟨h'.le, hu.1.2⟩
        simp only [f]
        rw [if_neg hnp, h2, if_pos h'.symm, if_neg (ne_of_lt hu.2), act_act_inv]
      · have h1 : u ∈ A j := ⟨h', hu.1.2⟩
        rw [fA j u h1, hau j u ⟨hu, h1⟩]
  have hflst : ∀ w : ℂ, w.im ≠ st M (fl M w.im) → w ∈ A (fl M w.im) := fun w hw => by
    have := (fl_iff hM w.im _).mp rfl
    exact ⟨lt_of_le_of_ne this.1 (Ne.symm hw), this.2⟩
  have hline : ∀ j, ∀ w : ℂ, w.im = st M j → w.re < 0 → w ∈ B j := fun j w h h' =>
    ⟨⟨by rw [h]; exact st_lt hM (sub_one_lt j), by rw [h]; exact st_lt hM (lt_add_one j)⟩, h'⟩
  refine ⟨a, f, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, pa⟩
  · intro w hw
    have h1 := hflst w (hw _)
    refine (lift_analytic (strip_open _ _) (qe_diff p) (hAQ _) (hfs _) h1).congr ?_
    filter_upwards [(strip_open _ _).mem_nhds h1] with u hu using (fA _ u hu).symm
  · intro w hw
    refine (lift_analytic (right_open 0) (qe_diff p) hHQ hFH hw).congr ?_
    filter_upwards [(right_open 0).mem_nhds hw] with u hu using (fH u hu).symm
  · intro j w h1 h2
    have h3 := hline j w h1 h2
    refine (lift_analytic (hBo j) (qe_diff p) (hBQ j) (hgs j) h3).congr ?_
    filter_upwards [(hBo j).mem_nhds h3] with u hu using (fB j u hu).symm
  · intro w
    have hflp : fl M (w + 2 * Real.pi * Complex.I).im = fl M w.im + M := by
      have h1 := (fl_iff hM w.im _).mp rfl
      rw [fl_iff hM, (im_shift w).1, show fl M w.im + (M : ℤ) + 1 = fl M w.im + 1 + M by ring, st_add hM, st_add hM]
      constructor <;> linarith [h1.1, h1.2]
    by_cases h1 : 0 < w.re
    · rw [fH w h1, fH _ (sh_pos h1), hFHp w h1]
    · by_cases h2 : w.im = st M (fl M w.im)
      · have h2' : (w + 2 * Real.pi * Complex.I).im = st M (fl M (w + 2 * Real.pi * Complex.I).im) := by rw [hflp, st_add hM, (im_shift w).1, ← h2]
        simp only [f]
        rw [if_neg (by rw [(im_shift w).2]; exact h1), if_pos h2', if_neg h1, if_pos h2, (im_shift w).2]
        by_cases h3 : w.re = 0
        · rw [if_pos h3, if_pos h3, map_zero]
        · rw [if_neg h3, if_neg h3, hflp, pg _ w (hline _ w h2 (lt_of_le_of_ne (not_lt.mp h1) h3)), pa, ← act_mul, ← act_mul]
          congr 2; group
      · have h3 := hflst w h2
        rw [fA _ w h3, fA _ _ (shA _ w h3), pf _ w h3]
  · intro w hw
    by_cases h1 : 0 < w.re
    · rw [fH w h1]; exact hFH.2 w h1
    · by_cases h2 : w.im = st M (fl M w.im)
      · have h3 : w.re ≠ 0 := hw.resolve_right fun h => h _ h2
        have h4 := lt_of_le_of_ne (not_lt.mp h1) h3
        simp only [f]
        rw [if_neg h1, if_pos h2, if_neg h3, P_act]
        exact (hgs _).2 w (hline _ w h2 h4)
      · have h3 := hflst w h2
        rw [fA _ w h3]; exact (hfs _).2 w h3
  · have h1 : Tendsto (fun w : ℂ => Complex.exp (w / D.h)) (comap Complex.re atTop) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have h2 : (0 : ℝ) < D.h := by exact_mod_cast hh
      have : (fun w : ℂ => ‖Complex.exp (w / D.h)‖) = fun w => Real.exp (w.re / D.h) := by
        funext w; rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
      rw [this]
      exact Real.tendsto_exp_atTop.comp ((tendsto_comap (f := Complex.re) (x := atTop)).atTop_div_const h2)
    refine (hFa.comp h1).congr' ?_
    filter_upwards [(tendsto_comap (f := Complex.re) (x := atTop)).eventually_gt_atTop R1] with w hw
    simp only [Function.comp]
    rw [fH w (hR1.trans hw), hFHF' w hw]

end Dat

end NCL

end

