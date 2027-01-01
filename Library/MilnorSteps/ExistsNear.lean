/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PowEqZeroIffOfPos
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Motion of a path with the branch points, and the derivative of its integral

HAND PROOF. A path `δ` with a branch `g` of the root of `∏ (p - y₀_ν)^(e_ν)` is given, with a motion: the path at `y` is `δ + τ(y - y₀)`. The condition on `κ_ν` says that `p - y_ν` changes by the factor `1 + κ_ν(y - y₀)` (`T_sub`). (1) `exists_near`: the `κ_ν` are bounded on `[0, 1]`, so for `y` near `y₀` these factors differ
from `1` by at most `1/2`. Then they are in the plane without the negative axis (`ro_slit`), and the product of their powers `e_ν/2`, by the main logarithm, is continuous in `(s, y)` and complex differentiable in `y` (`Pi_joint`, `Pi_dy`). (2) `gy_sq`: `g` times this product is a branch of the root on the moved path. (3) `int_deriv`: the integral of the
velocity of the path times `h(s) k(s, y)`, with `h` integrable and `k` differentiable in `y`, is differentiable in `y`, with the derivative under the integral. The bounds are uniform in `y`, and the finitely many times at which `δ` has no derivative do not count (dominated convergence).

FIDELITY. This is a support file; it states no printed result.
-/

namespace PLZ1I

open Complex Set MeasureTheory Filter Topology

open scoped Interval

variable {ι : Type*} [Fintype ι]

/-- continuous and bounded on the open interval -/
def Good {G : Type*} [NormedAddCommGroup G] (f : ℝ → G) : Prop := ContinuousOn f (Ioo 0 1) ∧ ∃ C : ℝ, ∀ s ∈ Ioo (0:ℝ) 1, ‖f s‖ ≤ C

section good

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem Good.of_cont {f : ℝ → G} (h : ContinuousOn f (Icc 0 1)) : Good f := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨h.mono Ioo_subset_Icc_self, C, fun s hs => hC s (Ioo_subset_Icc_self hs)⟩

theorem Good.smul {f : ℝ → ℂ} {g : ℝ → G} (hf : Good f) (hg : Good g) : Good fun s => f s • g s := by
  obtain ⟨h1, C, hC⟩ := hf; obtain ⟨h2, D, hD⟩ := hg
  exact ⟨h1.smul h2, C * D, fun s hs => by
    rw [norm_smul]; exact mul_le_mul (hC s hs) (hD s hs) (norm_nonneg _) ((norm_nonneg _).trans (hC s hs))⟩

theorem Good.mul {f g : ℝ → ℂ} (hf : Good f) (hg : Good g) : Good fun s => f s * g s := hf.smul hg

theorem Good.meas {f : ℝ → G} [SecondCountableTopologyEither ℝ G] (h : Good f) : AEStronglyMeasurable f (volume.restrict (Ι (0:ℝ) 1)) := by
  rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h.1.aestronglyMeasurable measurableSet_Ioo

theorem intg {f : ℝ → G} {C : ℝ} (hm : AEStronglyMeasurable f (volume.restrict (Ι (0:ℝ) 1))) (F : Finset ℝ) (h : ∀ s ∈ Ioo (0:ℝ) 1, s ∉ F → ‖f s‖ ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff]
  have hfin : IsFiniteMeasure (volume.restrict (Ι (0:ℝ) 1)) := ⟨by simp⟩
  refine Integrable.of_bound (C := C) hm ?_
  rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h0 : ∀ᵐ τ ∂(volume.restrict (Ioo (0:ℝ) 1)), τ ∉ (F : Set ℝ) :=
    ae_restrict_of_ae ((F.countable_toSet).ae_notMem _)
  filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with τ h1 h2
  exact h τ h2 (by simpa using h1)

/-- continuous and integrable on the open interval -/
def WG (f : ℝ → G) : Prop := ContinuousOn f (Ioo 0 1) ∧ IntervalIntegrable f volume 0 1

theorem WG.add {f g : ℝ → G} (hf : WG f) (hg : WG g) : WG fun s => f s + g s := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem WG.of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℝ → F} {g : ℝ → G} {C : ℝ} [SecondCountableTopologyEither ℝ G] (hf : IntervalIntegrable f volume 0 1) (hg : ContinuousOn g (Ioo 0 1)) (h : ∀ s ∈ Ioo (0:ℝ) 1, ‖g s‖ ≤ C * ‖f s‖) : WG g := by
  refine ⟨hg, ?_⟩
  have h1 := hf.norm.const_mul C
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one, integrableOn_Ioc_iff_integrableOn_Ioo] at h1 ⊢
  refine Integrable.mono' h1 (hg.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using h s hs

theorem Good.w [SecondCountableTopologyEither ℝ G] {f : ℝ → G} (h : Good f) : WG f := by
  obtain ⟨C, hC⟩ := h.2
  exact ⟨h.1, intg h.meas ∅ fun s hs _ => hC s hs⟩

theorem WG.smul [SecondCountableTopologyEither ℝ G] {f : ℝ → ℂ} {g : ℝ → G} (hf : WG f) (hg : Good g) : WG fun s => f s • g s := by
  obtain ⟨C, hC⟩ := hg.2
  refine WG.of_le (C := C) hf.2 (hf.1.smul hg.1) fun s hs => ?_
  rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _)

theorem WG.mul {f g : ℝ → ℂ} (hf : WG f) (hg : Good g) : WG fun s => f s * g s := hf.smul hg

theorem Good.mulw {f g : ℝ → ℂ} (hf : Good f) (hg : WG g) : WG fun s => f s * g s := by
  simpa only [mul_comm] using hg.mul hf

theorem WG.sum {α : Type*} [SecondCountableTopologyEither ℝ G] (t : Finset α) {f : α → ℝ → G} (hf : ∀ i ∈ t, WG (f i)) : WG fun s => ∑ i ∈ t, f i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (Good.of_cont (G := G) (f := fun _ => 0) continuousOn_const).w
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end good

/-- A path `δ` with a branch `g` of `∏ (p - y_ν)^(e_ν/2)` at the point `y₀`, and a motion of the path with `y`:
the path at `y` is `δ + τ (y - y₀)`. `κ_ν (δ - y₀_ν) = τ - (the coordinate ν)`: the difference `p - y_ν` changes by a bounded factor. -/
structure Mv (e : ι → ℤ) (y₀ : ι → ℂ) (δ g : ℝ → ℂ) (τ τ' : ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)) : Prop where
  cont : ContinuousOn δ (Icc 0 1)
  pw : ∃ (F : Finset ℝ) (C : ℝ), ∀ s ∈ Ioo (0:ℝ) 1, s ∉ F → DifferentiableAt ℝ δ s ∧ ‖deriv δ s‖ ≤ C
  gcont : ContinuousOn g (Icc 0 1)
  root : ∀ s ∈ Icc (0:ℝ) 1, g s ^ 2 = ∏ ν, (δ s - y₀ ν) ^ (e ν)
  free : ∀ s ∈ Ioo (0:ℝ) 1, ∀ ν, δ s ≠ y₀ ν
  τd : ∀ s, HasDerivAt τ (τ' s) s
  τ'c : Continuous τ'
  κc : ∀ ν, ContinuousOn (κ ν) (Icc 0 1)
  κe : ∀ ν, ∀ s ∈ Icc (0:ℝ) 1, ∀ ξ : ι → ℂ, κ ν s ξ * (δ s - y₀ ν) = τ s ξ - ξ ν
  bdd : ∀ ν, WG fun s => g s / (δ s - y₀ ν)
  bd : (g 0 = 0 ∧ g 1 = 0) ∨ (g 0 = g 1 ∧ δ 0 = δ 1 ∧ τ 0 = τ 1 ∧ ∀ ν, κ ν 0 = κ ν 1)

variable {e : ι → ℤ} {y₀ : ι → ℂ} {δ g : ℝ → ℂ} {τ τ' : ℝ → ((ι → ℂ) →L[ℂ] ℂ)} {κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)}

/-- the moved path -/
noncomputable def T (y₀ : ι → ℂ) (δ : ℝ → ℂ) (τ : ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (y : ι → ℂ) (s : ℝ) : ℂ := δ s + τ s (y - y₀)

/-- the factor of `p - y_ν` -/
noncomputable def ro (y₀ : ι → ℂ) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (ν : ι) (s : ℝ) (y : ι → ℂ) : ℂ := 1 + κ ν s (y - y₀)

/-- the factor of the branch -/
noncomputable def Pi (e : ι → ℤ) (y₀ : ι → ℂ) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (s : ℝ) (y : ι → ℂ) : ℂ :=
  Complex.exp (∑ ν, (e ν / 2 : ℂ) * Complex.log (ro y₀ κ ν s y))

/-- the branch on the moved path -/
noncomputable def gy (e : ι → ℤ) (y₀ : ι → ℂ) (g : ℝ → ℂ) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (y : ι → ℂ) (s : ℝ) : ℂ := g s * Pi e y₀ κ s y

/-- the points at which the factors stay near `1` -/
def Near (y₀ : ι → ℂ) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (r : ℝ) : Prop :=
  0 < r ∧ ∀ y ∈ Metric.closedBall y₀ r, ∀ ν, ∀ s ∈ Icc (0:ℝ) 1, ‖κ ν s (y - y₀)‖ ≤ 1 / 2

theorem exists_near (H : Mv e y₀ δ g τ τ' κ) : ∃ r, Near y₀ κ r := by
  have h1 : ∀ ν, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, ‖κ ν s‖ ≤ C := fun ν => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (H.κc ν)
    exact ⟨|C|, abs_nonneg _, fun s hs => (hC s hs).trans (le_abs_self _)⟩
  choose C hC0 hC using h1
  have hS : 0 ≤ ∑ ν, C ν := Finset.sum_nonneg fun ν _ => hC0 ν
  refine ⟨1 / (2 * (∑ ν, C ν + 1)), by positivity, fun y hy ν s hs => ?_⟩
  have h2 : ‖y - y₀‖ ≤ 1 / (2 * (∑ ν, C ν + 1)) := by rw [← dist_eq_norm]; exact hy
  have h3 : C ν ≤ ∑ ν, C ν := Finset.single_le_sum (f := C) (fun ν _ => hC0 ν) (Finset.mem_univ ν)
  calc ‖κ ν s (y - y₀)‖ ≤ ‖κ ν s‖ * ‖y - y₀‖ := (κ ν s).le_opNorm _
    _ ≤ (∑ ν, C ν + 1) * (1 / (2 * (∑ ν, C ν + 1))) := by gcongr; exact (hC ν s hs).trans (by linarith)
    _ = 1 / 2 := by field_simp

theorem ro_slit {r : ℝ} (hN : Near y₀ κ r) {y : ι → ℂ} (hy : y ∈ Metric.closedBall y₀ r) (ν : ι) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ro y₀ κ ν s y ∈ slitPlane ∧ ro y₀ κ ν s y ≠ 0 := by
  have h := hN.2 y hy ν s hs
  have h1 : 0 < (ro y₀ κ ν s y).re := by
    have := (Complex.abs_re_le_norm (κ ν s (y - y₀))).trans h
    unfold ro; rw [add_re, one_re]; have := neg_abs_le (κ ν s (y - y₀)).re; linarith
  exact ⟨Or.inl h1, fun h0 => by rw [h0] at h1; simp at h1⟩

theorem T_sub (H : Mv e y₀ δ g τ τ' κ) (y : ι → ℂ) (ν : ι) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    T y₀ δ τ y s - y ν = (δ s - y₀ ν) * ro y₀ κ ν s y := by
  have := H.κe ν s hs (y - y₀)
  unfold T ro; rw [Pi.sub_apply] at this
  linear_combination -this

theorem gy_sq (H : Mv e y₀ δ g τ τ' κ) {r : ℝ} (hN : Near y₀ κ r) {y : ι → ℂ} (hy : y ∈ Metric.closedBall y₀ r) {s : ℝ} (hs' : s ∈ Icc (0:ℝ) 1) :
    gy e y₀ g κ y s ^ 2 = ∏ ν, (T y₀ δ τ y s - y ν) ^ (e ν) := by
  unfold gy Pi
  rw [mul_pow, H.root s hs', ← Complex.exp_nat_mul, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [T_sub H y ν hs', mul_zpow, show ((2:ℕ):ℂ) * ((e ν / 2 : ℂ) * Complex.log (ro y₀ κ ν s y)) = e ν * Complex.log (ro y₀ κ ν s y) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_log (ro_slit hN hy ν hs').2]

noncomputable abbrev Bx (y₀ : ι → ℂ) (r : ℝ) : Set (ℝ × (ι → ℂ)) := Icc (0:ℝ) 1 ×ˢ Metric.closedBall y₀ r

theorem κ_joint (H : Mv e y₀ δ g τ τ' κ) (ν : ι) (r : ℝ) : ContinuousOn (fun q : ℝ × (ι → ℂ) => κ ν q.1) (Bx y₀ r) :=
  (H.κc ν).comp continuousOn_fst fun q hq => hq.1

theorem ro_joint (H : Mv e y₀ δ g τ τ' κ) (ν : ι) (r : ℝ) : ContinuousOn (fun q : ℝ × (ι → ℂ) => ro y₀ κ ν q.1 q.2) (Bx y₀ r) :=
  continuousOn_const.add ((κ_joint H ν r).clm_apply (continuousOn_snd.sub continuousOn_const))

theorem Pi_joint (H : Mv e y₀ δ g τ τ' κ) {r : ℝ} (hN : Near y₀ κ r) : ContinuousOn (fun q : ℝ × (ι → ℂ) => Pi e y₀ κ q.1 q.2) (Bx y₀ r) := by
  unfold Pi
  refine Complex.continuous_exp.comp_continuousOn (continuousOn_finsetSum _ fun ν _ => continuousOn_const.mul ?_)
  exact (ro_joint H ν r).clog fun q hq => (ro_slit hN hq.2 ν hq.1).1

theorem ro_dy (ν : ι) (s : ℝ) (y : ι → ℂ) : HasFDerivAt (fun y => ro y₀ κ ν s y) (κ ν s) y := by
  unfold ro
  have h1 : HasFDerivAt (fun y : ι → ℂ => y - y₀) (ContinuousLinearMap.id ℂ (ι → ℂ)) y := (hasFDerivAt_id y).sub_const y₀
  have h2 := ((κ ν s).hasFDerivAt (x := y - y₀)).comp y h1
  exact h2.const_add 1

theorem Pi_dy {r : ℝ} (hN : Near y₀ κ r) {y : ι → ℂ} (hy : y ∈ Metric.closedBall y₀ r) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    HasFDerivAt (fun y => Pi e y₀ κ s y) (Pi e y₀ κ s y • ∑ ν, ((e ν / 2 : ℂ) / ro y₀ κ ν s y) • κ ν s) y := by
  unfold Pi
  have h1 : HasFDerivAt (fun y => ∑ ν, (e ν / 2 : ℂ) * Complex.log (ro y₀ κ ν s y)) (∑ ν, ((e ν / 2 : ℂ) / ro y₀ κ ν s y) • κ ν s) y := by
    refine HasFDerivAt.fun_sum fun ν _ => ?_
    have h2 := ((ro_dy (y₀ := y₀) (κ := κ) ν s y).clog (ro_slit hN hy ν hs).1).const_mul (e ν / 2 : ℂ)
    convert h2 using 1
    rw [smul_smul]; congr 1
  exact h1.cexp

/-- the velocity of the moved path -/
noncomputable def T' (y₀ : ι → ℂ) (δ : ℝ → ℂ) (τ' : ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (y : ι → ℂ) (s : ℝ) : ℂ := deriv δ s + τ' s (y - y₀)

theorem slice {G : Type*} [NormedAddCommGroup G] {k : ℝ → (ι → ℂ) → G} {r : ℝ} (h : ContinuousOn (fun q : ℝ × (ι → ℂ) => k q.1 q.2) (Bx y₀ r)) {y : ι → ℂ}
    (hy : y ∈ Metric.closedBall y₀ r) : ContinuousOn (fun s => k s y) (Icc 0 1) :=
  h.comp (f := fun s : ℝ => (s, y)) (by fun_prop) fun s hs => ⟨hs, hy⟩

theorem T'_int (H : Mv e y₀ δ g τ τ' κ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SecondCountableTopologyEither ℝ G] {X Y : ℝ → G} (hX : WG X) (hY : WG Y) (y : ι → ℂ) :
    IntervalIntegrable (fun s => T' y₀ δ τ' y s • X s + Y s) volume 0 1 := by
  obtain ⟨F, C, hF⟩ := H.pw
  have hτ : Good fun s => τ' s (y - y₀) := Good.of_cont (H.τ'c.clm_apply continuous_const).continuousOn
  obtain ⟨-, C1, hC1⟩ := hτ
  have hm : AEStronglyMeasurable (T' y₀ δ τ' y) (volume.restrict (Ι (0:ℝ) 1)) :=
    (measurable_deriv δ).aestronglyMeasurable.add (H.τ'c.clm_apply continuous_const).aestronglyMeasurable
  refine IntervalIntegrable.add ?_ hY.2
  have h1 := hX.2.norm.const_mul (C + C1)
  have hXm := (intervalIntegrable_iff.1 hX.2).aestronglyMeasurable
  rw [intervalIntegrable_iff] at h1 ⊢
  refine Integrable.mono' h1 (hm.smul hXm) ?_
  rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h0 : ∀ᵐ τ ∂(volume.restrict (Ioo (0:ℝ) 1)), τ ∉ (F : Set ℝ) :=
    ae_restrict_of_ae ((F.countable_toSet).ae_notMem _)
  filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with s hsF hs
  refine (norm_smul _ _).le.trans ?_
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hF s hs (by simpa using hsF)).2 (hC1 s hs))) (norm_nonneg _)

theorem int_deriv (H : Mv e y₀ δ g τ τ' κ) {r : ℝ} (hr : 0 < r) {h : ℝ → ℂ} (hh : WG h) {k : ℝ → (ι → ℂ) → ℂ} {k' : ℝ → (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ)}
    (hk : ContinuousOn (fun q : ℝ × (ι → ℂ) => k q.1 q.2) (Bx y₀ r)) (hk' : ContinuousOn (fun q : ℝ × (ι → ℂ) => k' q.1 q.2) (Bx y₀ r))
    (hd : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ Metric.ball y₀ r, HasFDerivAt (k s) (k' s y) y) {y : ι → ℂ} (hy : y ∈ Metric.ball y₀ r) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * (h s * k s y))
      (∫ s in (0:ℝ)..1, (T' y₀ δ τ' y s • (h s • k' s y) + (h s * k s y) • τ' s)) y := by
  have hcb := Metric.ball_subset_closedBall (x := y₀) (ε := r)
  have hKc : IsCompact (Bx y₀ r) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuousOn hk
  obtain ⟨A', hA'⟩ := hKc.exists_bound_of_continuousOn hk'
  obtain ⟨F, C, hF⟩ := H.pw
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (H.τ'c.continuousOn (s := Icc (0:ℝ) 1))
  have hgk : ∀ z ∈ Metric.closedBall y₀ r, WG fun s => h s * k s z := fun z hz => hh.mul (Good.of_cont (slice hk hz))
  have hgk' : ∀ z ∈ Metric.closedBall y₀ r, WG fun s => h s • k' s z := fun z hz => hh.smul (Good.of_cont (slice hk' hz))
  have hz0 : WG (G := ℂ) fun _ => 0 := (Good.of_cont continuousOn_const).w
  have hIz : ∀ z ∈ Metric.closedBall y₀ r, IntervalIntegrable (fun s => T' y₀ δ τ' z s * (h s * k s z)) volume 0 1 := fun z hz => by
    simpa using T'_int H (hgk z hz) hz0 z
  have hI' : IntervalIntegrable (fun s => T' y₀ δ τ' y s • (h s • k' s y) + (h s * k s y) • τ' s) volume 0 1 :=
    T'_int H (hgk' y (hcb hy)) ((hgk y (hcb hy)).smul (Good.of_cont H.τ'c.continuousOn)) y
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y s => T' y₀ δ τ' y s * (h s * k s y)) (F' := fun y s => T' y₀ δ τ' y s • (h s • k' s y) + (h s * k s y) • τ' s) (s := Metric.ball y₀ r) (bound := fun s => (|C| + |D| * r) * (‖h s‖ * |A'|) + ‖h s‖ * |A| * |D|)
    (Metric.isOpen_ball.mem_nhds hy) ?_ (hIz y (hcb hy)) (intervalIntegrable_iff.1 hI').aestronglyMeasurable ?_ (((hh.2.norm.mul_const _).const_mul _).add ((hh.2.norm.mul_const _).mul_const _)) ?_
  · filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using (intervalIntegrable_iff.1 (hIz z (hcb hz))).aestronglyMeasurable
  · have h0 : ∀ᵐ s : ℝ, s ∉ (F : Set ℝ) := (F.countable_toSet).ae_notMem _
    have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, h1] with s hs1 hs2 hs3 z hz
    rw [uIoc_of_le zero_le_one] at hs3
    have hs : s ∈ Ioo (0:ℝ) 1 := ⟨hs3.1, lt_of_le_of_ne hs3.2 hs2⟩
    have hsI := Ioo_subset_Icc_self hs
    have b1 : ‖T' y₀ δ τ' z s‖ ≤ |C| + |D| * r := by
      refine (norm_add_le _ _).trans (add_le_add ((hF s hs (by simpa using hs1)).2.trans (le_abs_self _)) ?_)
      refine ((τ' s).le_opNorm _).trans (mul_le_mul ((hD s hsI).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _))
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le
    have b3 : ‖k' s z‖ ≤ |A'| := (hA' (s, z) ⟨hsI, hcb hz⟩).trans (le_abs_self _)
    have b4 : ‖k s z‖ ≤ |A| := (hA (s, z) ⟨hsI, hcb hz⟩).trans (le_abs_self _)
    have b5 : ‖τ' s‖ ≤ |D| := (hD s hsI).trans (le_abs_self _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_mul]
    gcongr
  · refine Eventually.of_forall fun s hs z hz => ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have d1 : HasFDerivAt (fun z => T' y₀ δ τ' z s) (τ' s) z := by
      unfold T'
      have h1 : HasFDerivAt (fun y : ι → ℂ => y - y₀) (ContinuousLinearMap.id ℂ (ι → ℂ)) z := (hasFDerivAt_id z).sub_const y₀
      exact (((τ' s).hasFDerivAt (x := z - y₀)).comp z h1).const_add _
    have d2 := (hd s hsI z hz).const_mul (h s)
    exact d1.mul d2

end PLZ1I
