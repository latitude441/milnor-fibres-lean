/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RemovableFinite

@[expose] public section

/-!
# The invariant norm on `V_ℂ` and the terms of the connection

HAND PROOF. `hr` is the real inner product `(Re x, Re y) + (Im x, Im y)` on `V_ℂ`, `nrm` is its norm, and `bil` is the complex bilinear extension of the form.
(1) `hr` is bilinear and symmetric. It is `≥ 0` on the diagonal, because the form of a finite Coxeter group is positive definite. The inequality of Cauchy and Schwarz (`hr_cs`) follows from the discriminant of `t ↦ |x + t y|² ≥ 0`. `nrm_le`: `|x| ≤ c ‖x‖` for the maximum norm, by an estimate of each term. `nrm_smul`: `|c x| = |c| |x|`. As `Re (x, η) = ⟨x, conj η⟩`, the bilinear form satisfies `|(x, η)| ≤ 2 |x| |conj η|` (`bil_bound`), by an estimate
of the real part and of the imaginary part.
(2) `chamber`: for `x₀`, `y` choose `w` such that `(w x₀, y)` is as large as possible. For a root `b` with the reflection `t`, `(t w x₀, y) ≤ (w x₀, y)` gives `(b, y)(b, w x₀) ≥ 0`. So `w x₀` and `y` are in one closed chamber.
(3) `Om_nonneg`: if `Re ((b, v) conj (b, z)) ≥ 0` for all roots `b`, then `Re ⟨Ω_z(v) y, y⟩ ≥ 0`. The term of the root `u` is `|(u, y)|² / |(u, z)|²` times `Re ((u, v) conj (u, z))`.
(4) `hr_deriv`: the derivative of `|γ|²` is `2 ⟨γ', γ⟩`. `extends_cl`: a function that is Lipschitz on each bounded part of a set `s` extends continuously to the closure of `s`, because it maps the Cauchy filter at a point of the closure to a Cauchy filter.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

open Topology Filter

namespace LOC6Z

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP LINEZ

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The `W`-invariant Hermitian norm on `V_ℂ`: `|x|² = (Re x, Re x) + (Im x, Im x)`, in the coordinates of the simple roots. -/
noncomputable def nrm (M : CoxeterMatrix B) (x : B → ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) * ((x i).re * (x j).re + (x i).im * (x j).im))

/-- The complex bilinear extension of the reflection form: `bil M x η = (x, η)`. -/
noncomputable def bil (M : CoxeterMatrix B) (x : B → ℂ) : (B → ℂ) →L[ℂ] ℂ := ∑ i, x i • pr M (simpleRoot i)

end Defs

end LOC6Z

namespace LOC6Z

section Alg

set_option linter.unusedSectionVars false

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP LINEZ

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- the real inner product `(Re x, Re y) + (Im x, Im y)` -/
noncomputable def hr (M : CoxeterMatrix B) (x y : B → ℂ) : ℝ :=
  ∑ i, ∑ j, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) * ((x i).re * (y j).re + (x i).im * (y j).im)

theorem hr_vc (p q : (B →₀ ℝ) × (B →₀ ℝ)) : hr M (vc cs (toVC cs p)) (vc cs (toVC cs q)) = bf p.1 q.1 + bf p.2 q.2 := by
  have h1 : ∀ u v : B →₀ ℝ, bf u v = ∑ i, ∑ j, bf (simpleRoot i) (simpleRoot j) * (u i * v j) := fun u v => by
    rw [form_sum u v]
    have h2 : ∀ j, bf u (simpleRoot j) = ∑ i, bf (simpleRoot i) (simpleRoot j) * u i := fun j => by
      rw [F16.Glue.geometricForm_comm, form_sum (simpleRoot j) u]
      exact Finset.sum_congr rfl fun i _ => by rw [F16.Glue.geometricForm_comm]
    simp only [h2, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∀ (p : (B →₀ ℝ) × (B →₀ ℝ)) i, (vc cs (toVC cs p) i).re = p.1 i ∧ (vc cs (toVC cs p) i).im = p.2 i := fun p i => by
    have : vc cs (toVC cs p) i = (p.1 i : ℂ) + (p.2 i : ℂ) * Complex.I := rfl
    rw [this]; simp
  rw [hr, h1, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h3 p i).1, (h3 p i).2, (h3 q j).1, (h3 q j).2]; ring

theorem hr_add (x y z : B → ℂ) : hr M (x + y) z = hr M x z + hr M y z := by
  simp only [hr, Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hr_smul (c : ℝ) (x z : B → ℂ) : hr M ((c : ℂ) • x) z = c * hr M x z := by
  simp only [hr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp; ring

theorem hr_sum {ι : Type} (s : Finset ι) (f : ι → B → ℂ) (z : B → ℂ) : hr M (∑ i ∈ s, f i) z = ∑ i ∈ s, hr M (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hr_add, ih]

theorem hr_comm (x y : B → ℂ) : hr M x y = hr M y x := by
  rw [hr, Finset.sum_comm, hr]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [F16.Glue.geometricForm_comm]; ring

include cs in
theorem hr_nonneg (x : B → ℂ) : 0 ≤ hr M x x := by
  obtain ⟨p, rfl⟩ := vc_surj cs x
  rw [hr_vc]
  have h : ∀ v : B →₀ ℝ, 0 ≤ bf v v := fun v => by
    by_cases hv : v = 0
    · rw [hv]; simp
    · exact (F16.Glue.geometricForm_pos cs v hv).le
  exact add_nonneg (h _) (h _)

theorem nrm_eq (x : B → ℂ) : nrm M x = Real.sqrt (hr M x x) := rfl

include cs in
theorem nrm_sq (x : B → ℂ) : nrm M x ^ 2 = hr M x x := Real.sq_sqrt (hr_nonneg cs x)

theorem nrm_nonneg (x : B → ℂ) : 0 ≤ nrm M x := Real.sqrt_nonneg _

include cs in
theorem hr_cs (x y : B → ℂ) : |hr M x y| ≤ nrm M x * nrm M y := by
  have h1 : ∀ t : ℝ, 0 ≤ hr M y y * (t * t) + 2 * hr M x y * t + hr M x x := fun t => by
    have h2 := hr_nonneg cs (x + (t : ℂ) • y)
    have h3 : hr M (x + (t : ℂ) • y) (x + (t : ℂ) • y) = hr M y y * (t * t) + 2 * hr M x y * t + hr M x x := by
      rw [hr_add, hr_smul, hr_comm x, hr_comm y, hr_add, hr_add, hr_smul, hr_smul, hr_comm y x]; ring
    rwa [h3] at h2
  have h4 := discrim_le_zero h1
  rw [discrim, ← nrm_sq cs x, ← nrm_sq cs y] at h4
  refine abs_le_of_sq_le_sq (by nlinarith) (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))

include cs in
/-- the term of a root -/
theorem hr_cv (c : ℂ) (u : B →₀ ℝ) (y : B → ℂ) : hr M (c • cv u) y = (c * (starRingEnd ℂ) (pr M u y)).re := by
  obtain ⟨q, rfl⟩ := vc_surj cs y
  have h : c • (cv u : B → ℂ) = vc cs (toVC cs (c.re • u, c.im • u)) := by
    funext i
    show c * (u i : ℂ) = ((c.re * u i : ℝ) : ℂ) + ((c.im * u i : ℝ) : ℂ) * Complex.I
    conv_lhs => rw [← Complex.re_add_im c]
    push_cast; ring
  rw [h, hr_vc, pr_vc]
  simp [Complex.mul_re]

theorem bil_cv (x η : B → ℂ) : bil M x η = ∑ i, x i * pr M (simpleRoot i) η := by simp [bil]

/-- `Re (x, η) = ⟨x, conj η⟩` -/
theorem bil_re (x η : B → ℂ) : (bil M x η).re = hr M x (fun i => (starRingEnd ℂ) (η i)) := by
  rw [bil_cv, hr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pr_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]; ring

/-- `|x| ≤ c ‖x‖` -/
theorem nrm_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : B → ℂ, nrm M x ≤ c * ‖x‖ := by
  refine ⟨Real.sqrt (∑ i, ∑ j, |bf (simpleRoot i) (simpleRoot j)| * 2), Real.sqrt_nonneg _, fun x => ?_⟩
  have h0 : ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h0, ← Real.sqrt_mul (by positivity), nrm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [hr, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  have h1 : |(x i).re * (x j).re + (x i).im * (x j).im| ≤ 2 * ‖x‖ ^ 2 := by
    have a := (Complex.abs_re_le_norm (x i)).trans (norm_le_pi_norm x i)
    have b := (Complex.abs_re_le_norm (x j)).trans (norm_le_pi_norm x j)
    have c := (Complex.abs_im_le_norm (x i)).trans (norm_le_pi_norm x i)
    have d := (Complex.abs_im_le_norm (x j)).trans (norm_le_pi_norm x j)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul a b (abs_nonneg _) (norm_nonneg _), mul_le_mul c d (abs_nonneg _) (norm_nonneg _)]
  calc _ ≤ |bf (simpleRoot i) (simpleRoot j) * ((x i).re * (x j).re + (x i).im * (x j).im)| := le_abs_self _
    _ = |bf (simpleRoot i) (simpleRoot j)| * |(x i).re * (x j).re + (x i).im * (x j).im| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem nrm_smul (c : ℂ) (x : B → ℂ) : nrm M (c • x) = ‖c‖ * nrm M x := by
  have h : hr M (c • x) (c • x) = ‖c‖ ^ 2 * hr M x x := by
    simp only [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  rw [nrm_eq, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), nrm_eq]

include cs in
theorem bil_bound (x η : B → ℂ) : ‖bil M x η‖ ≤ 2 * nrm M x * nrm M (fun i => (starRingEnd ℂ) (η i)) := by
  have h1 : |(bil M x η).re| ≤ nrm M x * nrm M (fun i => (starRingEnd ℂ) (η i)) := by rw [bil_re]; exact hr_cs cs _ _
  have h2 : |(bil M x η).im| ≤ nrm M x * nrm M (fun i => (starRingEnd ℂ) (η i)) := by
    have h3 : (bil M x η).im = (bil M x ((-Complex.I) • η)).re := by rw [map_smul]; simp
    have h4 : (fun i => (starRingEnd ℂ) (((-Complex.I) • η) i)) = Complex.I • fun i => (starRingEnd ℂ) (η i) := by funext i; simp
    rw [h3, bil_re]
    refine (hr_cs cs _ _).trans ?_
    rw [h4, nrm_smul]; simp
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- for each real vector `y` some `w x₀` lies with `y` in one closed chamber -/
theorem chamber (x₀ y : B →₀ ℝ) : ∃ w : W, ∀ b ∈ roots cs, 0 ≤ bf b y * bf b (σ w x₀) := by
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : W => bf (σ w x₀) y
  refine ⟨w, fun b hb => ?_⟩
  obtain ⟨t, -, ht⟩ := refl_ex cs hb
  have h1 := hw (t * w)
  rw [F16.Glue.geometricRepresentation_mul_apply, ht] at h1
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  nlinarith

/-- the directions of the segments: a finite set -/
noncomputable def dir (x₀ : B →₀ ℝ) (e : ℂ) (q : W × W) : B → ℂ := e⁻¹ • vc cs (toVC cs (σ q.1 x₀, σ q.2 x₀))

theorem act_adj (w : W) (b y : B →₀ ℝ) : bf b (σ w y) = bf (σ w⁻¹ b) y := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs w (σ w⁻¹ b) y]
  have := sg_inv cs w⁻¹ b
  rw [inv_inv] at this
  rw [this]

/-- `Re ⟨Om_z(v) y, y⟩ ≥ 0` if `Re ((b, v) conj (b, z)) ≥ 0` for all roots -/
theorem Om_nonneg {z v : B → ℂ} (h : ∀ b ∈ roots cs, 0 ≤ (pr M b v * (starRingEnd ℂ) (pr M b z)).re) (y : B → ℂ) : 0 ≤ hr M (Om cs z v y) y := by
  classical
  rw [Om_apply, hr_sum]
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs with hu
  · rw [hr_cv cs]
    have h1 := h _ (pos_root cs hu)
    have h2 : (pr M u.1 z)⁻¹ * pr M u.1 v * pr M u.1 y * (starRingEnd ℂ) (pr M u.1 y)
        = ((Complex.normSq (pr M u.1 z))⁻¹ * Complex.normSq (pr M u.1 y) : ℝ) * (pr M u.1 v * (starRingEnd ℂ) (pr M u.1 z)) := by
      rw [mul_assoc, Complex.mul_conj, Complex.inv_def]; push_cast; ring
    rw [h2, Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) h1
  · simp [hr]

end Alg

end LOC6Z

namespace LOC6Z

section Ana

set_option linter.unusedSectionVars false

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP LINEZ

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem nrm_cont : Continuous (nrm M : (B → ℂ) → ℝ) := by
  unfold nrm
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
  exact ((Complex.continuous_re.comp (continuous_apply i)).mul (Complex.continuous_re.comp (continuous_apply j))).add
    ((Complex.continuous_im.comp (continuous_apply i)).mul (Complex.continuous_im.comp (continuous_apply j)))

theorem hr_deriv {γ : ℝ → B → ℂ} {γ' : B → ℂ} {t : ℝ} (h : HasDerivAt γ γ' t) : HasDerivAt (fun t => hr M (γ t) (γ t)) (2 * hr M γ' (γ t)) t := by
  have h1 : ∀ i, HasDerivAt (fun t => γ t i) (γ' i) t := hasDerivAt_pi.1 h
  have hre : ∀ i, HasDerivAt (fun t => (γ t i).re) (γ' i).re t := fun i => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1 i))
  have him : ∀ i, HasDerivAt (fun t => (γ t i).im) (γ' i).im t := fun i => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h1 i))
  have h2 : HasDerivAt (fun t => hr M (γ t) (γ t)) (hr M γ' (γ t) + hr M (γ t) γ') t := by
    unfold hr
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h3 := (((hre i).mul (hre j)).add ((him i).mul (him j))).const_mul (bf (simpleRoot i) (simpleRoot j))
    convert h3 using 1
    ring
  rw [hr_comm (γ t) γ'] at h2
  convert h2 using 1
  ring

theorem extends_cl {s : Set (B → ℂ)} {G : (B → ℂ) → ℂ} (h : ∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L G (s ∩ Metric.closedBall 0 r)) (hG : ContinuousOn G s) :
    ∃ G' : (B → ℂ) → ℂ, ContinuousOn G' (closure s) ∧ Set.EqOn G' G s := by
  refine ⟨extendFrom s G, continuousOn_extendFrom subset_rfl fun x hx => ?_, fun x hx => (extendFrom_eq (subset_closure hx) (hG x hx))⟩
  obtain ⟨L, hL⟩ := h (‖x‖ + 1)
  have h0 : Metric.closedBall (0 : B → ℂ) (‖x‖ + 1) ∈ 𝓝 x := Metric.closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; exact lt_add_one _)
  have h1 : 𝓝[s ∩ Metric.closedBall 0 (‖x‖ + 1)] x = 𝓝[s] x := by
    refine nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h0)
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h2 : Cauchy (map G (𝓝[s] x)) := by
    rw [← h1]
    have : (𝓝[s ∩ Metric.closedBall 0 (‖x‖ + 1)] x).NeBot := by rw [h1]; infer_instance
    exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hL.uniformContinuousOn (le_principal_iff.2 self_mem_nhdsWithin)
  exact CompleteSpace.complete h2

end Ana

end LOC6Z
