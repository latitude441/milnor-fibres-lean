/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations) from the Tau Ceti project, or follow its proofs:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
-/
module

public import Library.MilnorTools.NonnegOfRay
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step26.MainOpt
public import Library.ParkingComplex.Step73.Bridge

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

open Topology Filter

namespace CLSOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `U` has no mirror points: no form of a positive root vanishes at a point of `U`. -/
def NoMirror (cs : CoxeterSystem M W) (U : Set (B → ℂ)) : Prop := ∀ z ∈ U, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0

def SolSet (cs : CoxeterSystem M W) (χ : Bicolouring cs) (U : Set (B → ℂ)) : Set ((B → ℂ) → ℂ) :=
  {f | (∀ z ∈ U, IsSol cs χ f z) ∧ ∀ z ∉ U, f z = 0}

end Def

end CLSOL

section

open Complex Filter MeasureTheory Metric Real Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

namespace CLSOL.AN

section CauchyFormula

/-- For nonnegative radii, a point of the torus `T(c, R)` lies on the product of the circles
`sphere (c i) (R i)`. -/
theorem torusMap_mem_pi_sphere {c : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ i, 0 ≤ R i)
    (θ : Fin n → ℝ) : torusMap c R θ ∈ univ.pi fun i => sphere (c i) (R i) :=
  fun i _ => circleMap_mem_sphere (c i) (hR i) (θ i)

/-- The parametrization `torusMap c R` of the torus `T(c, R)` is continuous. -/
@[fun_prop]
theorem continuous_torusMap (c : Fin n → ℂ) (R : Fin n → ℝ) :
    Continuous (torusMap c R) :=
  continuous_pi fun i => (continuous_circleMap (c i) (R i)).comp (continuous_apply i)

/-- The Cauchy integrand on a polydisc is integrable over the distinguished boundary. -/
theorem torusIntegrable_prod_sub_inv_smul {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ}
    {R : Fin n → ℝ} (hf : ContinuousOn f (univ.pi fun i => closedBall (c i) (R i)))
    (hw : w ∈ univ.pi fun i => ball (c i) (R i)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i))⁻¹ • f z) c R := by
  have hR : ∀ i, 0 ≤ R i := fun i => (pos_of_mem_ball (hw i trivial)).le
  have hmem := torusMap_mem_pi_sphere (c := c) hR
  refine Continuous.integrableOn_Icc (Continuous.smul ?_ ?_)
  · refine (continuous_finsetProd _ fun i _ => ?_).inv₀ fun θ => ?_
    · exact ((continuous_apply i).comp (continuous_torusMap c R)).sub continuous_const
    · refine Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun h => ?_
      have h1 : dist (torusMap c R θ i) (c i) = R i := hmem θ i trivial
      have h2 : dist (w i) (c i) < R i := hw i trivial
      rw [h] at h1
      exact h2.ne h1
  · exact hf.comp_continuous (continuous_torusMap c R) fun θ i _ =>
      sphere_subset_closedBall (hmem θ i trivial)

/-- **The Cauchy integral formula on a polydisc.** If `f` is complex differentiable on the closed
polydisc with center `c` and polyradius `R`, then for every `w` in the open polydisc, the integral
of `(∏ i, (z i - w i))⁻¹ • f z` over the distinguished boundary `T(c, R)` is `(2πi)ⁿ • f w`. -/
theorem torusIntegral_cauchy [CompleteSpace E]
    {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ} {R : Fin n → ℝ}
    (hd : DifferentiableOn ℂ f (univ.pi fun i => closedBall (c i) (R i)))
    (hw : w ∈ univ.pi fun i => ball (c i) (R i)) :
    (∯ z in T(c, R), (∏ i, (z i - w i))⁻¹ • f z) = (2 * π * I) ^ n • f w := by
  induction n with
  | zero => simp [torusIntegral_dim0, Subsingleton.elim c w]
  | succ n ih =>
    have hR0 : 0 < R 0 := pos_of_mem_ball (hw 0 trivial)
    have hwt : Fin.tail w ∈ univ.pi fun i => ball (Fin.tail c i) (Fin.tail R i) :=
      fun i _ => hw i.succ trivial
    have hcons : ∀ x ∈ closedBall (c 0) (R 0),
        ∀ y ∈ univ.pi fun i => closedBall (Fin.tail c i) (Fin.tail R i),
        (Fin.cons x y : Fin (n + 1) → ℂ) ∈ univ.pi fun i => closedBall (c i) (R i) :=
      fun x hx y hy => by
        simp only [mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        exact ⟨hx, fun i => hy i trivial⟩
    have hinner : ∀ x ∈ sphere (c 0) (R 0),
        (∯ y in T(c ∘ Fin.succ, R ∘ Fin.succ),
          (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - w i))⁻¹ • f (Fin.cons x y)) =
          (2 * π * I) ^ n • ((x - w 0)⁻¹ • f (Fin.cons x (Fin.tail w))) := by
      intro x hx
      have hdx : DifferentiableOn ℂ (fun y => f (Fin.cons x y))
          (univ.pi fun i => closedBall (Fin.tail c i) (Fin.tail R i)) :=
        hd.comp (differentiableOn_const x |>.finCons differentiableOn_id) fun y hy =>
          hcons x (sphere_subset_closedBall hx) y hy
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_inv, mul_smul]
      rw [torusIntegral_smul, smul_comm ((2 * π * I) ^ n)]
      congr 1
      exact ih hdx hwt
    rw [torusIntegral_succ (torusIntegrable_prod_sub_inv_smul hd.continuousOn hw),
      circleIntegral.integral_congr hR0.le hinner, circleIntegral.integral_smul]
    have hcw : DifferentiableOn ℂ (fun x : ℂ => (Fin.cons x (Fin.tail w) : Fin (n + 1) → ℂ))
        (closedBall (c 0) (R 0)) := by
      fun_prop
    have hdw : DifferentiableOn ℂ (fun x => f (Fin.cons x (Fin.tail w)))
        (closedBall (c 0) (R 0)) :=
      hd.comp hcw fun x hx => hcons x hx _ fun i _ => ball_subset_closedBall (hwt i trivial)
    rw [hdw.circleIntegral_sub_inv_smul (hw 0 trivial), Fin.cons_self_tail, smul_smul, pow_succ]

end CauchyFormula

section Analytic

variable {z : Fin n → ℂ} {R : ℝ}

/-- The parametrization of the torus `∏ sphere (z i) R` by angles. -/
noncomputable def torusParam (z : Fin n → ℂ) (hR : 0 ≤ R) :
    C(Fin n → ℝ, (i : Fin n) → sphere (z i) R) :=
  ⟨fun θ i => ⟨torusMap z (fun _ => R) θ i, torusMap_mem_pi_sphere (fun _ => hR) θ i trivial⟩,
    continuous_pi fun i =>
      ((continuous_apply i).comp (continuous_torusMap z fun _ => R)).subtype_mk _⟩

/-- Integration over the torus `∏ sphere (z i) R` against a fixed continuous function `F`, as a
continuous linear functional on the continuous functions on the torus. -/
noncomputable def torusIntegralCLM (z : Fin n → ℂ) (hR : 0 ≤ R)
    (F : C((i : Fin n) → sphere (z i) R, E)) : C((i : Fin n) → sphere (z i) R, ℂ) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * π),
        (∏ i : Fin n, (R : ℂ) * exp (θ i * I) * I) •
          (g (torusParam z hR θ) • F (torusParam z hR θ))
      map_add' := fun g h => by
        simp only [ContinuousMap.add_apply, add_smul, smul_add]
        exact integral_add (Continuous.integrableOn_Icc (by fun_prop))
          (Continuous.integrableOn_Icc (by fun_prop))
      map_smul' := fun a g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          smul_comm _ a]
        exact integral_smul a _ }
    (R ^ n * ‖F‖ * volume.real (Icc (0 : Fin n → ℝ) fun _ => 2 * π)) fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc _ ≤ R ^ n * ‖F‖ * ‖g‖ * volume.real (Icc (0 : Fin n → ℝ) fun _ => 2 * π) :=
            norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun θ _ => by
              simp only [norm_smul, norm_prod, norm_mul, norm_real, norm_exp_ofReal_mul_I,
                norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg hR, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
              have h : ‖g (torusParam z hR θ)‖ * ‖F (torusParam z hR θ)‖ ≤ ‖F‖ * ‖g‖ := by
                rw [mul_comm ‖F‖]
                exact mul_le_mul (g.norm_coe_le_norm _) (F.norm_coe_le_norm _) (norm_nonneg _)
                  (norm_nonneg _)
              nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hR n)]
        _ = _ := by ring

/-- `torusIntegralCLM` computes the torus integral of any functions agreeing with its arguments on
the torus. -/
theorem torusIntegralCLM_apply (hR : 0 ≤ R) {F : C((i : Fin n) → sphere (z i) R, E)}
    {g : C((i : Fin n) → sphere (z i) R, ℂ)} {f : (Fin n → ℂ) → E} {G : (Fin n → ℂ) → ℂ}
    (hF : ∀ x, F x = f fun i => x i) (hG : ∀ x, g x = G fun i => x i) :
    torusIntegralCLM z hR F g = ∯ ζ in T(z, fun _ => R), G ζ • f ζ := by
  simp only [torusIntegralCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    torusIntegral, hF, hG]
  rfl

/-- A function of `n` complex variables which is complex differentiable on a neighbourhood of a
point is analytic there. -/
theorem analyticAt_of_differentiableOn_pi [CompleteSpace E] {f : (Fin n → ℂ) → E}
    {s : Set (Fin n → ℂ)} (hd : DifferentiableOn ℂ f s) (hs : s ∈ 𝓝 z) : AnalyticAt ℂ f z := by
  obtain ⟨R, hR, hRs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  have hd' : DifferentiableOn ℂ f (univ.pi fun i => closedBall (z i) R) := by
    rw [← closedBall_pi z hR.le]
    exact hd.mono hRs
  let F : C((i : Fin n) → sphere (z i) R, E) :=
    ⟨fun x => f fun i => x i, hd'.continuousOn.comp_continuous (by fun_prop) fun x i _ =>
      sphere_subset_closedBall (x i).2⟩
  let K : (Fin n → ℂ) → C((i : Fin n) → sphere (z i) R, ℂ) := fun w =>
    ∏ i, (⟨fun x => (x i : ℂ), by fun_prop⟩ - algebraMap ℂ _ (w i))
  have hKapply : ∀ w x, K w x = ∏ i, ((x i : ℂ) - w i) := fun w x => by
    simp [K, ContinuousMap.prod_apply]
  have hK : AnalyticAt ℂ K z := by
    refine Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.sub ?_
    exact ((algebraMapCLM ℂ C((i : Fin n) → sphere (z i) R, ℂ)).comp
      (ContinuousLinearMap.proj i)).analyticAt z
  have hunit : IsUnit (K z) := (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun x => by
    rw [hKapply]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (ne_of_mem_sphere (x i).2 hR.ne')
  have hinv : AnalyticAt ℂ (fun w => Ring.inverse (K w)) z := by
    have h := analyticAt_inverse (𝕜 := ℂ) hunit.unit
    rw [hunit.unit_spec] at h
    exact h.comp hK
  refine ((((torusIntegralCLM z hR.le F).analyticAt _).comp hinv).const_smul
    (c := ((2 * π * I) ^ n)⁻¹)).congr ?_
  filter_upwards [hK.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit),
    ball_mem_nhds z hR] with w hw hwb
  rw [ball_pi z hR] at hwb
  have hinvw : ∀ x, Ring.inverse (K w) x = (∏ i, ((x i : ℂ) - w i))⁻¹ := fun x => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hKapply, ← ContinuousMap.mul_apply, Ring.inverse_mul_cancel _ hw,
      ContinuousMap.one_apply]
  rw [Pi.smul_apply, Function.comp_apply,
    torusIntegralCLM_apply (G := fun ζ => (∏ i, (ζ i - w i))⁻¹) hR.le (fun _ => rfl) hinvw,
    torusIntegral_cauchy hd' hwb, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_pi_I_ne_zero), one_smul]

variable [CompleteSpace E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {f : V → E} {s : Set V} {z : V}

/-- A function on a finite-dimensional complex normed space which is complex differentiable on a
neighbourhood of a point is analytic at that point. This is the several-variable form of
`DifferentiableOn.analyticAt`. -/
theorem analyticAt_fd (hd : DifferentiableOn ℂ f s)
    (hs : s ∈ 𝓝 z) : AnalyticAt ℂ f z := by
  let e := (Module.finBasis ℂ V).equivFunL
  have h : AnalyticAt ℂ (f ∘ e.symm) (e z) :=
    analyticAt_of_differentiableOn_pi (hd.comp e.symm.differentiableOn (mapsTo_preimage _ _))
      (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs))
  have hfe : (f ∘ e.symm) ∘ e = f := by
    ext x
    simp
  exact hfe ▸ h.comp (e.analyticAt z)

/-- A function on a finite-dimensional complex normed space which is complex differentiable on an
open set is analytic on it. This is the several-variable form of `DifferentiableOn.analyticOnNhd`.
-/
theorem analyticOnNhd_fd (hd : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : AnalyticOnNhd ℂ f s :=
  fun _z hz => analyticAt_fd hd (hs.mem_nhds hz)

end Analytic

end CLSOL.AN

end

namespace CLSOL

section Int

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℂ E]

/-- the scalar sum with a kernel that is symmetric and has no residue is 0 (partial fractions on a line in general position) -/
theorem kernel_zero (a : ι → E →ₗ[ℂ] ℂ) (K : ι → ι → ℂ) (hK : ∀ i j, K j i = K i j)
    (hp : ∀ i j, (∃ c : ℂ, ∀ x, a j x = c * a i x) → K i j = 0)
    (hres : ∀ i (p : E), a i p = 0 → ∑ j, K i j / a j p = 0) {z : E} (hz : ∀ i, a i z ≠ 0) :
    ∑ i, ∑ j, K i j / (a i z * a j z) = 0 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : E, ∀ i j, K i j ≠ 0 → a j z * a i w - a i z * a j w ≠ 0 := by
    let P : Type _ := {p : ι × ι // K p.1 p.2 ≠ 0}
    obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℂ) (M := E) (ι := P)
      (fun p => a p.1.2 z • a p.1.1 - a p.1.1 z • a p.1.2) (fun p => by
        by_contra h
        push Not at h
        refine p.2 (hp _ _ ⟨a p.1.2 z / a p.1.1 z, fun x => ?_⟩)
        have h1 := h x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
        have := hz p.1.1
        field_simp
        linear_combination -h1)
    exact ⟨w, fun i j h => by simpa using hw ⟨(i, j), h⟩⟩
  let D : ι → ι → ℂ := fun i j => a j z * a i w - a i z * a j w
  have hD : ∀ i j, K i j ≠ 0 → D i j ≠ 0 := hw
  have key : ∀ i j, K i j / (a i z * a j z) = a i w / a i z * (K i j / D i j) + a j w / a j z * (K j i / D j i) := fun i j => by
    by_cases h : K i j = 0
    · rw [hK i j, h]; simp
    · have h1 := hD i j h
      have h2 : D j i = -D i j := by simp only [D]; ring
      have h3 := hz i
      have h4 := hz j
      rw [hK i j, h2]
      have h5 : a i w / a i z * (K i j / D i j) + a j w / a j z * (K i j / -D i j) = K i j * (a j z * a i w - a i z * a j w) / (a i z * a j z * D i j) := by
        field_simp
        ring
      rw [h5]
      show _ = K i j * D i j / _
      field_simp
  have h0 : ∀ i, ∑ j, a i w / a i z * (K i j / D i j) = 0 := fun i => by
    rw [← Finset.mul_sum]
    have h1 := hres i (a i w • z - a i z • w) (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
    have h2 : ∑ j, K i j / D i j = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [D, map_sub, map_smul, smul_eq_mul]; ring
    rw [h2, mul_zero]
  simp_rw [key, Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun i _ => h0 i, zero_add, Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => h0 i

/-- **integrability**: no list of the rank-two subsystems; the residue on each mirror is antisymmetric under the reflection in the mirror -/
theorem integr (a : ι → E →ₗ[ℂ] ℂ) (v : ι → E) (s : ι → ι → ι) (h1 : ∀ i, a i (v i) = 1) (hsym : ∀ i j, a i (v j) = a j (v i)) (hs : ∀ i j, s i (s i j) = j)
    (ha : ∀ i j x, a (s i j) x = a j x - 2 * a j (v i) * a i x) (hv : ∀ i j, v (s i j) = v j - (2 * a j (v i)) • v i)
    {z : E} (hz : ∀ i, a i z ≠ 0) (φ : E →ₗ[ℂ] ℂ) (ξ η ζ : E) :
    ∑ i, a i ξ / a i z * (∑ j, a j η / a j z * φ (v j) * a j (v i)) * a i ζ = ∑ i, a i η / a i z * (∑ j, a j ξ / a j z * φ (v j) * a j (v i)) * a i ζ := by
  classical
  let K : ι → ι → ℂ := fun i j => (a i ξ * a j η - a i η * a j ξ) * a j (v i) * (φ (v j) * a i ζ - φ (v i) * a j ζ)
  have h0 := kernel_zero a K (fun i j => by simp only [K]; rw [hsym i j]; ring)
    (fun i j ⟨c, hc⟩ => by simp only [K, hc]; ring)
    (fun i p hp => by
      let e : ι ≃ ι := ⟨s i, s i, hs i, hs i⟩
      have h2 : ∀ j, K i (s i j) / a (s i j) p = -(K i j / a j p) := fun j => by
        have h3 : a (s i j) p = a j p := by rw [ha, hp]; ring
        have h4 : K i (s i j) = -K i j := by
          simp only [K, ha, hv, map_sub, map_smul, smul_eq_mul, h1]; ring
        rw [h3, h4, neg_div]
      have h5 := Equiv.sum_comp e fun j => K i j / a j p
      have h6 : ∑ j, K i (e j) / a (e j) p = -∑ j, K i j / a j p := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => h2 j
      rw [h6] at h5
      exact self_eq_neg.1 h5.symm) hz
  let T : ι → ι → ℂ := fun i j => (a i ξ * a j η - a i η * a j ξ) * a j (v i) * φ (v j) * a i ζ / (a i z * a j z)
  have hT : ∀ i j, K i j / (a i z * a j z) = T i j + T j i := fun i j => by
    have h3 := hz i
    have h4 := hz j
    simp only [K, T]
    rw [hsym i j]
    field_simp
    ring
  simp_rw [hT, Finset.sum_add_distrib] at h0
  rw [Finset.sum_comm (f := fun i j => T j i)] at h0
  have h7 : ∑ i, ∑ j, T i j = 0 := self_eq_neg.1 (eq_neg_of_add_eq_zero_left h0)
  rw [← sub_eq_zero, ← h7, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 := hz i
  have h4 := hz j
  simp only [T]
  field_simp

end Int

end CLSOL

namespace CLSOL

open Metric Set Filter Topology

section Fr

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℂ E] in
/-- one step of the iteration -/
theorem step {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {A : E → E →L[ℂ] F →L[ℂ] F} (hA : DifferentiableOn ℂ A U)
    (hd : ∀ z ∈ U, ∀ x y, fderiv ℂ A z x y = fderiv ℂ A z y x) {z₀ : E} {P : E → F} {P' : E → E →L[ℂ] F}
    (hP : ∀ z ∈ U, HasFDerivAt P (P' z) z) (hAP : ∀ z ∈ U, ∀ x y, A z y (P' z x) = A z x (P' z y)) :
    ∃ Q : E → F, Q z₀ = 0 ∧ ∀ z ∈ U, HasFDerivAt Q ((A z).flip (P z)) z := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let ω : E → E →L[ℂ] F := fun z => (A z).flip (P z)
  have h1 : ∀ z ∈ U, ∃ L : E →L[ℂ] E →L[ℂ] F, HasFDerivAt ω L z ∧ ∀ x y, L x y = fderiv ℂ A z x y (P z) + A z y (P' z x) := fun z hz => by
    have h2 := ((hA.differentiableAt (hU.mem_nhds hz)).hasFDerivAt)
    have h3 : HasFDerivAt (fun z => (A z).flip) ((ContinuousLinearMap.flipₗᵢ ℂ E F F).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℂ A z)) z :=
      (ContinuousLinearMap.flipₗᵢ ℂ E F F).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z h2
    have h4 := h3.clm_apply (hP z hz)
    refine ⟨_, h4, fun x y => ?_⟩
    simp [add_comm]
  obtain ⟨Q, hQ⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric (𝕜 := ℂ) (ω := ω) hU
    (fun z hz => by
      obtain ⟨L, hL, -⟩ := h1 z hz
      exact (hL.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
    (fun z hz x y => by
      obtain ⟨L, hL, h2⟩ := h1 z hz
      rw [(hL.restrictScalars ℝ).fderiv]
      show L x y = L y x
      rw [h2, h2, hd z hz, hAP z hz])
  exact ⟨fun z => Q z - Q z₀, sub_self _, fun z hz => (hQ z hz).sub_const _⟩

omit [FiniteDimensional ℂ E] in
/-- all steps -/
theorem steps {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {A : E → E →L[ℂ] F →L[ℂ] F} (hA : DifferentiableOn ℂ A U)
    (hd : ∀ z ∈ U, ∀ x y, fderiv ℂ A z x y = fderiv ℂ A z y x) (hcomm : ∀ z ∈ U, ∀ x y φ, A z x (A z y φ) = A z y (A z x φ)) (z₀ : E) (φ₀ : F) :
    ∃ P : ℕ → E → F, (∀ z, P 0 z = φ₀) ∧ (∀ n, P (n + 1) z₀ = 0) ∧ ∀ n, ∀ z ∈ U, HasFDerivAt (P (n + 1)) ((A z).flip (P n z)) z := by
  let S : Type _ := {q : (E → F) × (E → E →L[ℂ] F) // (∀ z ∈ U, HasFDerivAt q.1 (q.2 z) z) ∧ ∀ z ∈ U, ∀ x y, A z y (q.2 z x) = A z x (q.2 z y)}
  have h1 : ∀ q : S, ∃ q' : S, q'.1.1 z₀ = 0 ∧ q'.1.2 = fun z => (A z).flip (q.1.1 z) := fun q => by
    obtain ⟨Q, h2, h3⟩ := step (z₀ := z₀) hU hc hA hd q.2.1 q.2.2
    exact ⟨⟨(Q, fun z => (A z).flip (q.1.1 z)), h3, fun z hz x y => hcomm z hz y x _⟩, h2, rfl⟩
  choose nx h2 h3 using h1
  let q0 : S := ⟨(fun _ => φ₀, fun _ => 0), fun z _ => hasFDerivAt_const _ _, fun z _ x y => by simp⟩
  let T : ℕ → S := fun n => Nat.rec q0 (fun _ q => nx q) n
  refine ⟨fun n => (T n).1.1, fun z => rfl, fun n => h2 _, fun n z hz => ?_⟩
  have h4 := (T (n + 1)).2.1 z hz
  have h5 : (T (n + 1)).1.2 z = (A z).flip ((T n).1.1 z) := congrFun (h3 (T n)) z
  rwa [h5] at h4

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
/-- the factorial bound -/
theorem bound {V : Set E} (hV : Convex ℝ V) {A : E → E →L[ℂ] F →L[ℂ] F} {z₀ : E} (h0 : z₀ ∈ V) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ z ∈ V, ‖A z‖ ≤ C) {φ₀ : F} {P : ℕ → E → F}
    (h1 : ∀ z, P 0 z = φ₀) (h2 : ∀ n, P (n + 1) z₀ = 0) (h3 : ∀ n, ∀ z ∈ V, HasFDerivAt (P (n + 1)) ((A z).flip (P n z)) z) (n : ℕ) :
    ∀ z ∈ V, ‖P n z‖ ≤ ‖φ₀‖ * ((C * ‖z - z₀‖) ^ n / n.factorial) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  induction n with
  | zero => intro z _; simp [h1]
  | succ n ih =>
    intro z hz
    let γ : ℝ → E := fun t => z₀ + t • (z - z₀)
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := fun t ht => hV.add_smul_sub_mem h0 hz ht
    have hγd : ∀ t, HasDerivAt γ (z - z₀) t := fun t => by
      have h4 := ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
      rwa [one_smul] at h4
    have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => P (n + 1) (γ t)) (A (γ t) (z - z₀) (P n (γ t))) t := fun t ht =>
      ((h3 n _ (hγ t ht)).restrictScalars ℝ).comp_hasDerivAt t (hγd t)
    have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ‖φ₀‖ * ((C * ‖z - z₀‖) ^ (n + 1) / (n + 1).factorial) * t ^ (n + 1))
        (‖φ₀‖ * ((C * ‖z - z₀‖) ^ (n + 1) / (n + 1).factorial) * ((n + 1 : ℕ) * t ^ n)) t := fun t => by
      have h5 := (hasDerivAt_pow (n + 1) t).const_mul (‖φ₀‖ * ((C * ‖z - z₀‖) ^ (n + 1) / (n + 1).factorial))
      simpa using h5
    have h6 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) (fun t ht => (hg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (by simp [γ, h2]) hB (fun t ht => ?_) (x := 1) ⟨zero_le_one, le_rfl⟩
    · have h7 : γ 1 = z := by simp [γ]
      simpa [h7] using h6
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have h8 : ‖γ t - z₀‖ = t * ‖z - z₀‖ := by
        simp only [γ, add_sub_cancel_left]
        rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc ‖A (γ t) (z - z₀) (P n (γ t))‖ ≤ ‖A (γ t)‖ * ‖z - z₀‖ * ‖P n (γ t)‖ := (A (γ t)).le_opNorm₂ _ _
        _ ≤ C * ‖z - z₀‖ * (‖φ₀‖ * ((C * (t * ‖z - z₀‖)) ^ n / n.factorial)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hA _ (hγ t ht')) (norm_nonneg _)) ?_ (norm_nonneg _) (by positivity)
            rw [← h8]; exact ih _ (hγ t ht')
        _ = _ := by
            rw [Nat.factorial_succ]
            push_cast
            have h9 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
            have h10 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
            ring

/-- **the linear system `dΦ = A Φ` has a solution with a given value at a point** -/
theorem frob {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {A : E → E →L[ℂ] F →L[ℂ] F} (hA : DifferentiableOn ℂ A U)
    (hd : ∀ z ∈ U, ∀ x y, fderiv ℂ A z x y = fderiv ℂ A z y x) (hcomm : ∀ z ∈ U, ∀ x y φ, A z x (A z y φ) = A z y (A z x φ)) {z₀ : E} (h0 : z₀ ∈ U) (φ₀ : F) :
    ∃ Φ : E → F, Φ z₀ = φ₀ ∧ ∀ z ∈ U, HasFDerivAt Φ ((A z).flip (Φ z)) z := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨P, h1, h2, h3⟩ := steps hU hc hA hd hcomm z₀ φ₀
  refine ⟨fun z => φ₀ + ∑' n, P (n + 1) z, by simp [h2], fun z hz => ?_⟩
  have hS : IsCompact (segment ℝ z₀ z) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU (hc.segment_subset h0 hz)
  have hK : IsCompact (cthickening δ (segment ℝ z₀ z)) := hS.cthickening
  have hAn : ContinuousOn (fun y => ‖A y‖) (cthickening δ (segment ℝ z₀ z)) := by
    have h9 : ContinuousOn A (cthickening δ (segment ℝ z₀ z)) := hA.continuousOn.mono hδU
    exact (continuous_norm (E := E →L[ℂ] F →L[ℂ] F)).comp_continuousOn h9
  obtain ⟨C, hC'⟩ := hK.exists_bound_of_continuousOn hAn
  have hC : ∀ y ∈ cthickening δ (segment ℝ z₀ z), ‖A y‖ ≤ C := fun y hy => by
    have h9 := hC' y hy
    rw [Real.norm_eq_abs] at h9
    exact (le_abs_self _).trans h9
  let V := thickening δ (segment ℝ z₀ z)
  have hVK : V ⊆ cthickening δ (segment ℝ z₀ z) := thickening_subset_cthickening _ _
  have hVo : IsOpen V := isOpen_thickening
  have hVc : Convex ℝ V := (convex_segment z₀ z).thickening δ
  have hz0 : z₀ ∈ V := self_subset_thickening hδ _ (left_mem_segment ℝ z₀ z)
  have hz1 : z ∈ V := self_subset_thickening hδ _ (right_mem_segment ℝ z₀ z)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg (A z)).trans (hC z (hVK hz1))
  have hb := bound hVc hz0 hC0 (fun y hy => hC y (hVK hy)) h1 h2 (fun n y hy => h3 n y (hδU (hVK hy)))
  have hR' : ∀ y ∈ V, ‖y - z₀‖ ≤ R + R := fun y hy => (norm_sub_le _ _).trans (add_le_add (hR y (hVK hy)) (hR z₀ (hVK hz0)))
  have hR0 : 0 ≤ R + R := (norm_nonneg _).trans (hR' z hz1)
  let u : ℕ → ℝ := fun n => C * (‖φ₀‖ * ((C * (R + R)) ^ n / n.factorial))
  have hu : Summable u := ((Real.summable_pow_div_factorial _).mul_left _).mul_left _
  have hf' : ∀ n, ∀ y ∈ V, ‖(A y).flip (P n y)‖ ≤ u n := fun n y hy => by
    refine ((A y).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    refine mul_le_mul (hC y (hVK hy)) ((hb n y hy).trans ?_) (norm_nonneg _) hC0
    have := hR' y hy
    gcongr
  have h4 := hasFDerivAt_tsum_of_isPreconnected hu hVo hVc.isPreconnected (fun n y hy => h3 n y (hδU (hVK hy))) hf' hz0 (by simp [h2, summable_zero]) hz1
  have hs : Summable fun n => P n z := Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C * ‖z - z₀‖)).mul_left ‖φ₀‖) fun n => hb n z hz1
  have h5 : ∑' n, (A z).flip (P n z) = (A z).flip (φ₀ + ∑' n, P (n + 1) z) := by
    rw [← ContinuousLinearMap.map_tsum _ hs, hs.tsum_eq_zero_add, h1]
  rw [h5] at h4
  exact h4.const_add φ₀

end Fr

end CLSOL

open Topology Filter

namespace CLSOL

section Lin

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (a : ι → E →L[ℂ] ℂ) (P : ι → F →L[ℂ] F)

/-- the operators `A z ξ = (1/2) ∑ (a_i ξ / a_i z) P_i` -/
noncomputable def Ac (z : E) : E →L[ℂ] F →L[ℂ] F := ∑ i, ((1 / 2 : ℂ) * (a i z)⁻¹) • (a i).smulRight (P i)

theorem Ac_ap (z ξ : E) (φ : F) : Ac a P z ξ φ = ∑ i, ((1 / 2 : ℂ) * (a i ξ / a i z)) • P i φ := by
  rw [Ac, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((1 / 2 : ℂ) * (a i z)⁻¹) • (a i ξ • P i φ) = _
  rw [smul_smul, mul_assoc, div_eq_inv_mul (a i ξ)]

theorem deriv_aux {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : ι → G) {z : E} (hz : ∀ i, a i z ≠ 0) :
    HasFDerivAt (fun z => ∑ i, ((1 / 2 : ℂ) * (a i z)⁻¹) • C i) (∑ i, ContinuousLinearMap.smulRight (((1 / 2 : ℂ) * -(a i z ^ 2)⁻¹) • a i : E →L[ℂ] ℂ) (C i)) z := by
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h2 : HasFDerivAt (fun z => (1 / 2 : ℂ) * (a i z)⁻¹) (((1 / 2 : ℂ) * -(a i z ^ 2)⁻¹) • a i : E →L[ℂ] ℂ) z :=
    ((hasDerivAt_inv (hz i)).const_mul (1 / 2 : ℂ)).comp_hasFDerivAt z (a i).hasFDerivAt
  exact h2.smul_const _

theorem Ac_deriv {z : E} (hz : ∀ i, a i z ≠ 0) :
    HasFDerivAt (Ac a P) (∑ i, ContinuousLinearMap.smulRight ((((1 / 2 : ℂ) * -(a i z ^ 2)⁻¹) • a i : E →L[ℂ] ℂ)) ((a i).smulRight (P i) : E →L[ℂ] F →L[ℂ] F)) z :=
  deriv_aux (G := E →L[ℂ] F →L[ℂ] F) a (fun i => (a i).smulRight (P i)) hz

theorem Ac_symm {z : E} (hz : ∀ i, a i z ≠ 0) (x y : E) : fderiv ℂ (Ac a P) z x y = fderiv ℂ (Ac a P) z y x := by
  rw [(Ac_deriv a P hz).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul]
  exact Finset.sum_congr rfl fun b _ => by congr 1; simp only [smul_eq_mul]; ring

/-- a solution of the linear system on `U` with a given value at `z₀` -/
theorem grad_ex [CompleteSpace F] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) (hz : ∀ z ∈ U, ∀ i, a i z ≠ 0)
    (hcomm : ∀ z ∈ U, ∀ x y φ, Ac a P z x (Ac a P z y φ) = Ac a P z y (Ac a P z x φ)) {z₀ : E} (h0 : z₀ ∈ U) (φ₀ : F) :
    ∃ Φ : E → F, Φ z₀ = φ₀ ∧ ∀ z ∈ U, HasFDerivAt Φ ((Ac a P z).flip (Φ z)) z :=
  frob hU hc (fun z hzU => (Ac_deriv a P (hz z hzU)).differentiableAt.differentiableWithinAt) (fun z hzU => Ac_symm a P (hz z hzU)) hcomm h0 φ₀

end Lin

section Abs

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ι → E →L[ℂ] ℂ) (v : ι → E)

/-- the operator `φ ↦ φ(v_i) a_i` on the dual -/
noncomputable def Po (i : ι) : (E →L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ) := (ContinuousLinearMap.apply ℂ ℂ (v i)).smulRight (a i)

theorem Ac_apply (z ξ η : E) (φ : E →L[ℂ] ℂ) : Ac a (Po a v) z ξ φ η = (1 / 2 : ℂ) * ∑ i, a i ξ * a i η / a i z * φ (v i) := by
  rw [Ac_ap, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Po, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

variable (s : ι → ι → ι) (h1 : ∀ i, a i (v i) = 1) (hsym : ∀ i j, a i (v j) = a j (v i)) (hs : ∀ i j, s i (s i j) = j)
  (ha : ∀ i j x, a (s i j) x = a j x - 2 * a j (v i) * a i x) (hv : ∀ i j, v (s i j) = v j - (2 * a j (v i)) • v i)

include h1 hsym hs ha hv in
/-- the operators `A z ξ`, `A z η` commute -/
theorem Ac_comm {z : E} (hz : ∀ i, a i z ≠ 0) (ξ η : E) (φ : E →L[ℂ] ℂ) : Ac a (Po a v) z ξ (Ac a (Po a v) z η φ) = Ac a (Po a v) z η (Ac a (Po a v) z ξ φ) := by
  have h2 : ∀ (ξ η ζ : E), Ac a (Po a v) z ξ (Ac a (Po a v) z η φ) ζ = (1 / 4 : ℂ) * ∑ i, a i ξ / a i z * (∑ j, a j η / a j z * φ (v j) * a j (v i)) * a i ζ := fun ξ η ζ => by
    rw [Ac_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ∑ j, a j η * a j (v i) / a j z * φ (v j) = ∑ j, a j η / a j z * φ (v j) * a j (v i) := Finset.sum_congr rfl fun j _ => by ring
    rw [Ac_apply, h3]; ring
  ext ζ
  rw [h2, h2]
  exact congrArg _ (integr (fun i => (a i).toLinearMap) v s h1 hsym hs ha hv hz φ.toLinearMap ξ η ζ)

variable [FiniteDimensional ℂ E]

include h1 hsym hs ha hv in
/-- **existence of a solution on `U` with a given gradient at `z₀`** -/
theorem exist_abs {h : ℂ} (hh : h / 2 + 1 ≠ 0) (hcas : ∀ z, ∑ i, a i z • v i = h • z) {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) (hz : ∀ z ∈ U, ∀ i, a i z ≠ 0) {z₀ : E} (h0 : z₀ ∈ U) (φ₀ : E →L[ℂ] ℂ) :
    ∃ f : E → ℂ, AnalyticOnNhd ℂ f U ∧ fderiv ℂ f z₀ = φ₀ ∧ ∀ z ∈ U,
      (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = (1 / 2 : ℂ) * ∑ i, a i ξ * a i η / a i z * fderiv ℂ f z (v i)) ∧ fderiv ℂ f z z = (h / 2 + 1) * f z := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := grad_ex a (Po a v) hU hc hz (fun z hzU => Ac_comm a v s h1 hsym hs ha hv (hz z hzU)) h0 φ₀
  let f : E → ℂ := fun z => (h / 2 + 1)⁻¹ * Φ z z
  have hf : ∀ z ∈ U, HasFDerivAt f (Φ z) z := fun z hzU => by
    have h2 := ((hΦ z hzU).clm_apply (hasFDerivAt_id z)).const_mul (h / 2 + 1)⁻¹
    have h3 : (h / 2 + 1)⁻¹ • ((Φ z).comp (ContinuousLinearMap.id ℂ E) + ((Ac a (Po a v) z).flip (Φ z)).flip (id z)) = Φ z := by
      ext ξ
      have h4 : Ac a (Po a v) z ξ (Φ z) z = h / 2 * Φ z ξ := by
        rw [Ac_apply]
        have h5 : ∑ i, a i ξ * a i z / a i z * Φ z (v i) = Φ z (∑ i, a i ξ • v i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel_right₀ _ (hz z hzU i), map_smul, smul_eq_mul]
        rw [h5, hcas, map_smul, smul_eq_mul]; ring
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, id, smul_eq_mul]
      rw [h4, show Φ z ξ + h / 2 * Φ z ξ = (h / 2 + 1) * Φ z ξ by ring, inv_mul_cancel_left₀ hh]
    rwa [h3] at h2
  have hfd : ∀ z ∈ U, fderiv ℂ f z = Φ z := fun z hzU => (hf z hzU).fderiv
  refine ⟨f, AN.analyticOnNhd_fd (fun z hzU => (hf z hzU).differentiableAt.differentiableWithinAt) hU, by rw [hfd z₀ h0, hΦ0], fun z hzU => ⟨fun ξ η => ?_, ?_⟩⟩
  · have h2 : (fun w => fderiv ℂ f w η) =ᶠ[𝓝 z] fun w => Φ w η := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      rw [hfd w hw]
    have h3 : HasFDerivAt (fun w => Φ w η) ((ContinuousLinearMap.apply ℂ ℂ η).comp ((Ac a (Po a v) z).flip (Φ z))) z :=
      (ContinuousLinearMap.apply ℂ ℂ η).hasFDerivAt.comp z (hΦ z hzU)
    rw [h2.fderiv_eq, h3.fderiv, hfd z hzU, ← Ac_apply]
    rfl
  · rw [hfd z hzU]
    show _ = (h / 2 + 1) * ((h / 2 + 1)⁻¹ * Φ z z)
    rw [mul_inv_cancel_left₀ hh]

end Abs

end CLSOL

open Topology Filter

namespace CLSOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Cas

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "gf" => F16.CoxeterMatrix.geometricForm

/-- the finite set of the roots -/
noncomputable def RR : Finset (B →₀ ℝ) := (F73.RootApi.roots_finite cs).toFinset

theorem mem_RR {b : B →₀ ℝ} : b ∈ RR cs ↔ b ∈ roots cs := Set.Finite.mem_toFinset _

theorem one_RR {b : B →₀ ℝ} (hb : b ∈ RR cs) : gf M b b = 1 := F73.RootApi.form_root_self cs ((mem_RR cs).1 hb)

theorem refl_RR {b c : B →₀ ℝ} (hb : b ∈ RR cs) (hc : c ∈ RR cs) : c - (2 * gf M b c) • b ∈ RR cs := by
  rw [mem_RR] at hb hc ⊢
  rw [← F73.RootApi.rootRefl_apply cs hb]
  exact F16.Glue.geometricRepresentation_mem_roots cs _ hc

theorem neg_RR {b : B →₀ ℝ} (hb : b ∈ RR cs) : -b ∈ RR cs := by
  have h := refl_RR cs hb hb
  rw [one_RR cs hb] at h
  have h2 : b - (2 * 1 : ℝ) • b = -b := by module
  rwa [h2] at h

theorem simple_RR (i : B) : simpleRoot i ∈ RR cs := (mem_RR cs).2 (F16.Glue.simpleRoot_mem_roots cs i)

/-- each root is an eigenvector of `y ↦ ∑ (y, b) b` -/
theorem eig {a : B →₀ ℝ} (ha : a ∈ RR cs) : ∑ b ∈ RR cs, gf M a b • b = (∑ b ∈ RR cs, gf M a b ^ 2) • a := by
  have hs : ∀ b, gf M a (b - (2 * gf M a b) • a) = -gf M a b := fun b => by
    rw [map_sub, map_smul, one_RR cs ha, smul_eq_mul]; ring
  have hinv : ∀ b, (b - (2 * gf M a b) • a) - (2 * gf M a (b - (2 * gf M a b) • a)) • a = b := fun b => by rw [hs]; module
  have h2 : ∑ b ∈ RR cs, gf M a b • b = ∑ b ∈ RR cs, -(gf M a b) • (b - (2 * gf M a b) • a) := by
    refine Finset.sum_nbij' (fun b => b - (2 * gf M a b) • a) (fun b => b - (2 * gf M a b) • a) (fun b hb => refl_RR cs ha hb) (fun b hb => refl_RR cs ha hb)
      (fun b _ => hinv b) (fun b _ => hinv b) fun b _ => ?_
    rw [hinv, hs, neg_neg]
  have h3 : ∑ b ∈ RR cs, -(gf M a b) • (b - (2 * gf M a b) • a) = -(∑ b ∈ RR cs, gf M a b • b) + (2 : ℝ) • (∑ b ∈ RR cs, gf M a b ^ 2) • a := by
    rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by module
  rw [h3] at h2
  have h4 : (2 : ℝ) • ∑ b ∈ RR cs, gf M a b • b = (2 : ℝ) • (∑ b ∈ RR cs, gf M a b ^ 2) • a := by
    rw [two_smul]; nth_rewrite 1 [h2]; abel
  exact smul_right_injective _ (two_ne_zero' ℝ) h4

theorem eig_symm {a d : B →₀ ℝ} (ha : a ∈ RR cs) (hd : d ∈ RR cs) (hn : gf M a d ≠ 0) : ∑ b ∈ RR cs, gf M a b ^ 2 = ∑ b ∈ RR cs, gf M d b ^ 2 := by
  have e1 := congrArg (fun v => gf M v d) (eig cs ha)
  have e2 := congrArg (fun v => gf M a v) (eig cs hd)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e1 e2
  have e3 : ∑ b ∈ RR cs, gf M a b * gf M b d = ∑ b ∈ RR cs, gf M d b * gf M a b := Finset.sum_congr rfl fun b _ => by rw [F16.Glue.geometricForm_comm b d]; ring
  exact mul_right_cancel₀ hn (by rw [← e1, e3, e2])

theorem card_RR (hM : IsIrreducible M) (χ : Bicolouring cs) : (RR cs).card = Fintype.card B * χ.order := by
  let χ₁ : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have h : (roots cs).ncard = Fintype.card B * χ.order := F26.coxnum cs hM χ₁
  rw [← h, Set.ncard_eq_toFinset_card _ (F73.RootApi.roots_finite cs)]; rfl

/-- the sum of `(y, b) b` over the roots is `h y` -/
theorem casimir (hM : IsIrreducible M) (χ : Bicolouring cs) (y : B →₀ ℝ) : ∑ b ∈ RR cs, gf M y b • b = (χ.order : ℝ) • y := by
  have hM' := hM
  obtain ⟨⟨i0⟩, hconn⟩ := hM
  set c := ∑ b ∈ RR cs, gf M (simpleRoot i0) b ^ 2 with hc
  have h1 : ∀ j, ∑ b ∈ RR cs, gf M (simpleRoot j) b ^ 2 = c := by
    intro j
    obtain ⟨w⟩ := hconn.preconnected i0 j
    rw [hc]
    clear hc
    clear_value c
    induction w with
    | nil => rfl
    | @cons u v _ hadj _ ih =>
      rw [ih]
      refine (eig_symm cs (simple_RR cs u) (simple_RR cs v) fun h3 => ?_).symm
      obtain ⟨hne, h4⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      have h5 := (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) u v hne).1 h3
      rcases h4 with h4 | h4
      · exact h4 h5
      · exact h4 (by rw [M.symmetric]; exact h5)
  let T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := ∑ b ∈ RR cs, (LinearMap.flip (gf M) b).smulRight b
  have hT : ∀ y, T y = ∑ b ∈ RR cs, gf M y b • b := fun y => by simp [T, LinearMap.sum_apply]
  have h2 : T = c • LinearMap.id := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    show T (Finsupp.single i 1) = c • Finsupp.single i 1
    have h3 := eig cs (simple_RR cs i)
    rw [h1 i] at h3
    rw [hT]; exact h3
  have h3 := congrArg (LinearMap.trace ℝ (B →₀ ℝ)) h2
  rw [map_smul, LinearMap.trace_id, Module.finrank_finsupp_self, smul_eq_mul] at h3
  have h4 : LinearMap.trace ℝ (B →₀ ℝ) T = (RR cs).card := by
    rw [map_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [LinearMap.trace_smulRight, LinearMap.flip_apply, one_RR cs hb, Nat.cast_one]
  rw [h4, card_RR cs hM' χ, Nat.cast_mul, mul_comm] at h3
  have h5 : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i0⟩).ne'
  have h6 : (χ.order : ℝ) = c := mul_right_cancel₀ h5 h3
  rw [← hT, h2, h6]; rfl

end Cas

end CLSOL

open Topology Filter

namespace CLSOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Con

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "gf" => F16.CoxeterMatrix.geometricForm

local notation "V" => (B → ℂ)

local notation "V'" => ((B → ℂ) →L[ℂ] ℂ)

theorem pr_cv (u v : B →₀ ℝ) : pr M u (cv v) = ((gf M u v : ℝ) : ℂ) := by
  rw [pr_apply, form_sum u v]
  push_cast
  rfl

theorem pr_sub (u v : B →₀ ℝ) (r : ℝ) (z : V) : pr M (u - r • v) z = pr M u z - r * pr M v z := by
  rw [pr_apply, pr_apply, pr_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  push_cast; ring

theorem pr_neg (u : B →₀ ℝ) (z : V) : pr M (-u) z = -pr M u z := by
  rw [pr_apply, pr_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_neg, LinearMap.neg_apply]
  push_cast; ring

theorem cv_sub (u v : B →₀ ℝ) (r : ℝ) : cv (u - r • v) = cv u - (r : ℂ) • cv v := by
  funext i; simp [cv]

theorem cv_neg (u : B →₀ ℝ) : cv (-u) = -cv u := by
  funext i; simp [cv]

/-- a sum over the positive roots is half of the sum over all roots -/
theorem pos_sum {X : Type*} [AddCommGroup X] [Module ℂ X] (F : (B →₀ ℝ) → X) (hF : ∀ u, F (-u) = F u) :
    (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then F u.1 else 0) = (1 / 2 : ℂ) • ∑ b ∈ RR cs, F b := by
  classical
  have h1 : (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then F u.1 else 0) = ∑ b ∈ (RR cs).filter IsNonneg, F b := by
    rw [Finset.sum_coe_sort (aPos cs) (fun b => open Classical in if IsNonneg b then F b else 0), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [Finset.mem_filter, F16.CpfApi.mem_aPos, mem_RR]
    constructor
    · rintro ⟨h | ⟨i, rfl⟩, h2⟩
      · exact ⟨h.1, h2⟩
      · have := h2 i
        simp [simpleRoot] at this
        linarith
    · rintro ⟨h, h2⟩
      exact ⟨Or.inl ⟨h, h2⟩, h2⟩
  have h2 : ∑ b ∈ (RR cs).filter (fun b => ¬ IsNonneg b), F b = ∑ b ∈ (RR cs).filter IsNonneg, F b := by
    refine Finset.sum_nbij' (fun b => -b) (fun b => -b) (fun b hb => ?_) (fun b hb => ?_) (fun b _ => neg_neg b) (fun b _ => neg_neg b) fun b _ => (hF b).symm
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨neg_RR cs h3, fun i => ?_⟩
      have := ((F73.Bridge.root_nonneg_or_nonpos cs ((mem_RR cs).1 h3)).1.resolve_left h4) i
      simpa using this
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨neg_RR cs h3, fun h5 => ?_⟩
      exact (F73.Bridge.root_nonneg_or_nonpos cs ((mem_RR cs).1 h3)).2 ⟨h4, fun i => by simpa using h5 i⟩
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (RR cs) IsNonneg F, h2, ← two_smul ℂ, smul_smul]
  norm_num

/-- the form of a root does not vanish on `U` -/
theorem pr_ne_RR {z : V} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0) {b : B →₀ ℝ} (hb : b ∈ RR cs) : pr M b z ≠ 0 := by
  have key : ∀ b ∈ RR cs, IsNonneg b → pr M b z ≠ 0 := fun b hb h => hz ⟨b, (F16.CpfApi.mem_aPos cs b).2 (Or.inl ⟨(mem_RR cs).1 hb, h⟩)⟩ h
  by_cases h : IsNonneg b
  · exact key b hb h
  · have h1 := key (-b) (neg_RR cs hb) fun i => by simpa using ((F73.Bridge.root_nonneg_or_nonpos cs ((mem_RR cs).1 hb)).1.resolve_left h) i
    rw [pr_neg] at h1
    exact neg_ne_zero.1 h1

/-- the sum of `(b, z) b` over the roots is `h z`, for complex `z` -/
theorem casimirC (hM : IsIrreducible M) (z : V) : ∑ b ∈ RR cs, pr M b z • cv b = (χ.order : ℂ) • z := by
  let T : V →ₗ[ℂ] V := ∑ b ∈ RR cs, ((pr M b).toLinearMap).smulRight (cv b)
  have hT : ∀ z, T z = ∑ b ∈ RR cs, pr M b z • cv b := fun z => by simp [T, LinearMap.sum_apply]
  have h1 : T = (χ.order : ℂ) • LinearMap.id := by
    refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
    show T (Pi.single k 1) = (χ.order : ℂ) • (Pi.single k 1 : V)
    have h2 : (Pi.single k 1 : V) = cv (simpleRoot k) := by
      funext j
      by_cases h : k = j
      · subst h; simp [cv, simpleRoot]
      · simp [cv, simpleRoot, h, Pi.single_apply, Ne.symm h]
    have h3 := congrArg cv (casimir cs hM χ (simpleRoot k))
    rw [hT, h2]
    funext j
    have h4 := congrFun h3 j
    simp only [cv, Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply', Finsupp.finsetSum_apply] at h4
    push_cast at h4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pr_cv]
    show _ = (χ.order : ℂ) * ((simpleRoot k j : ℝ) : ℂ)
    rw [← h4]
    exact Finset.sum_congr rfl fun b _ => by rw [F16.Glue.geometricForm_comm b]; rfl
  rw [← hT, h1]; rfl

/-- **a solution on `U` with a given gradient at `z₀`** -/
theorem exist_sol (hM : IsIrreducible M) {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U) {z₀ : V} (h0 : z₀ ∈ U) (φ₀ : V') :
    ∃ f : V → ℂ, (∀ z ∈ U, IsSol cs χ f z) ∧ fderiv ℂ f z₀ = φ₀ := by
  let ι : Type := {b : B →₀ ℝ // b ∈ RR cs}
  have hh : ((χ.order : ℂ) / 2 + 1) ≠ 0 := by
    have h1 : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (χ.order + 1))
    intro h2
    apply h1
    linear_combination 2 * h2
  obtain ⟨f, h1, h2, h3⟩ := exist_abs (ι := ι) (E := V) (fun i => pr M i.1) (fun i => cv i.1) (fun i j => ⟨j.1 - (2 * gf M i.1 j.1) • i.1, refl_RR cs i.2 j.2⟩)
    (fun i => by show pr M i.1 (cv i.1) = 1; rw [pr_cv, one_RR cs i.2, Complex.ofReal_one])
    (fun i j => by show pr M i.1 (cv j.1) = pr M j.1 (cv i.1); rw [pr_cv, pr_cv, F16.Glue.geometricForm_comm])
    (fun i j => Subtype.ext (by
      show (j.1 - (2 * gf M i.1 j.1) • i.1) - (2 * gf M i.1 (j.1 - (2 * gf M i.1 j.1) • i.1)) • i.1 = j.1
      rw [map_sub, map_smul, one_RR cs i.2, smul_eq_mul]; module))
    (fun i j x => by
      show pr M (j.1 - (2 * gf M i.1 j.1) • i.1) x = pr M j.1 x - 2 * pr M j.1 (cv i.1) * pr M i.1 x
      rw [pr_sub, pr_cv, F16.Glue.geometricForm_comm j.1]; push_cast; ring)
    (fun i j => by
      show cv (j.1 - (2 * gf M i.1 j.1) • i.1) = cv j.1 - (2 * pr M j.1 (cv i.1)) • cv i.1
      rw [cv_sub, pr_cv, F16.Glue.geometricForm_comm j.1]; push_cast; rfl)
    hh (fun z => by rw [← casimirC cs χ hM z, ← Finset.sum_coe_sort (RR cs)]) hU hc (fun z hz i => pr_ne_RR cs (hm z hz) i.2) h0 φ₀
  refine ⟨f, fun z hz => ⟨h1 z hz, ?_⟩, h2⟩
  filter_upwards [hU.mem_nhds hz] with y hy
  refine ⟨fun ξ η => ?_, ?_⟩
  · rw [(h3 y hy).1 ξ η, pos_sum cs (fun b => pr M b ξ * pr M b η / pr M b y * fderiv ℂ f y (cv b)) (fun u => by
      simp only [pr_neg, cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]), smul_eq_mul, ← Finset.sum_coe_sort (RR cs)]
  · rw [(h3 y hy).2]; ring

end Con

end CLSOL

open Topology Filter

namespace CLSOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Sp

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B → ℂ)

local notation "V'" => ((B → ℂ) →L[ℂ] ℂ)

/-- `IsSol` depends only on the germ -/
theorem isSol_congr {f g : V → ℂ} {z₀ : V} (h : f =ᶠ[𝓝 z₀] g) (hf : IsSol cs χ f z₀) : IsSol cs χ g z₀ := by
  refine ⟨hf.1.congr h, ?_⟩
  filter_upwards [hf.2, h.eventuallyEq_nhds] with y h1 h2
  have h3 : fderiv ℂ f y = fderiv ℂ g y := h2.fderiv_eq
  refine ⟨fun ξ η => ?_, ?_⟩
  · have h4 : (fun w => fderiv ℂ f w η) =ᶠ[𝓝 y] fun w => fderiv ℂ g w η := by
      filter_upwards [h2.eventuallyEq_nhds] with w hw
      rw [hw.fderiv_eq]
    rw [← h4.fderiv_eq, h1.1 ξ η]
    simp only [h3]
  · rw [← h3, h1.2, h2.self_of_nhds]

/-- a linear combination of two solutions is a solution, with the gradient -/
theorem isSol_lin {f g : V → ℂ} {z₀ : V} (hf : IsSol cs χ f z₀) (hg : IsSol cs χ g z₀) (a b : ℂ) :
    IsSol cs χ (fun z => a * f z + b * g z) z₀ ∧ fderiv ℂ (fun z => a * f z + b * g z) z₀ = a • fderiv ℂ f z₀ + b • fderiv ℂ g z₀ := by
  have hd : ∀ z, AnalyticAt ℂ f z → AnalyticAt ℂ g z → fderiv ℂ (fun z => a * f z + b * g z) z = a • fderiv ℂ f z + b • fderiv ℂ g z := fun z h1 h2 =>
    ((h1.differentiableAt.hasFDerivAt.const_mul a).add (h2.differentiableAt.hasFDerivAt.const_mul b)).fderiv
  refine ⟨⟨(analyticAt_const.mul hf.1).add (analyticAt_const.mul hg.1), ?_⟩, hd _ hf.1 hg.1⟩
  filter_upwards [hf.2, hg.2, hf.1.eventually_analyticAt, hg.1.eventually_analyticAt] with y h1 h2 h3 h4
  refine ⟨fun ξ η => ?_, ?_⟩
  · have h5 : (fun w => fderiv ℂ (fun z => a * f z + b * g z) w η) =ᶠ[𝓝 y] fun w => a * fderiv ℂ f w η + b * fderiv ℂ g w η := by
      filter_upwards [h3.eventually_analyticAt, h4.eventually_analyticAt] with w h5 h6
      rw [hd w h5 h6]; rfl
    have h6 : HasFDerivAt (fun w => a * fderiv ℂ f w η + b * fderiv ℂ g w η) (a • fderiv ℂ (fun w => fderiv ℂ f w η) y + b • fderiv ℂ (fun w => fderiv ℂ g w η) y) y :=
      (((h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt.const_mul a).add
        (((h4.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt.const_mul b)
    rw [h5.fderiv_eq, h6.fderiv, hd y h3 h4]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h1.1 ξ η, h2.1 ξ η, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · ring
    · ring
  · rw [hd y h3 h4]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h1.2, h2.2]; ring

theorem isSol_zero (z₀ : V) : IsSol cs χ (fun _ => 0) z₀ := by
  refine ⟨analyticAt_const, Eventually.of_forall fun y => ⟨fun ξ η => ?_, ?_⟩⟩ <;> simp

variable {U : Set (B → ℂ)}

/-- the space of the solutions on `U` -/
def Sol (U : Set V) : Submodule ℂ (V → ℂ) where
  carrier := SolSet cs χ U
  zero_mem' := ⟨fun z _ => isSol_zero cs χ z, fun _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨fun z hz => isSol_congr cs χ (Eventually.of_forall fun y => by simp) (isSol_lin cs χ (hf.1 z hz) (hg.1 z hz) 1 1).1,
    fun z hz => by show f z + g z = 0; rw [hf.2 z hz, hg.2 z hz, add_zero]⟩
  smul_mem' := fun c {f} hf => ⟨fun z hz => isSol_congr cs χ (Eventually.of_forall fun y => by simp) (isSol_lin cs χ (hf.1 z hz) (hf.1 z hz) c 0).1,
    fun z hz => by show c * f z = 0; rw [hf.2 z hz, mul_zero]⟩

theorem coe_Sol : (Sol cs χ U : Set (V → ℂ)) = SolSet cs χ U := rfl

theorem mem_Sol {f : V → ℂ} : f ∈ Sol cs χ U ↔ (∀ z ∈ U, IsSol cs χ f z) ∧ ∀ z ∉ U, f z = 0 := Iff.rfl

theorem ind_mem (hU : IsOpen U) {f : V → ℂ} (hf : ∀ z ∈ U, IsSol cs χ f z) : U.indicator f ∈ Sol cs χ U ∧ ∀ z ∈ U, U.indicator f =ᶠ[𝓝 z] f := by
  have h1 : ∀ z ∈ U, U.indicator f =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy f
  exact ⟨⟨fun z hz => isSol_congr cs χ (h1 z hz).symm (hf z hz), fun z hz => Set.indicator_of_notMem hz f⟩, h1⟩

/-- **(iv)**: two solutions on `U` with the same gradient at one point of `U` agree on `U` -/
theorem sol_uniq (hc : Convex ℝ U) (hm : NoMirror cs U) {z₀ : V} (h0 : z₀ ∈ U) {f g : V → ℂ} (hf : ∀ z ∈ U, IsSol cs χ f z) (hg : ∀ z ∈ U, IsSol cs χ g z)
    (h : fderiv ℂ f z₀ = fderiv ℂ g z₀) : Set.EqOn f g U := by
  obtain ⟨h1, h2⟩ := isSol_lin cs χ (hf z₀ h0) (hg z₀ h0) 1 (-1)
  have h3 := sol_zero cs χ h1 (hm z₀ h0) (by rw [h2, h]; ext w; simp)
  have h4 : f =ᶠ[𝓝 z₀] g := h3.mono fun z hz => by linear_combination hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hf z hz).1) (fun z hz => (hg z hz).1) hc.isPreconnected h0 h4

theorem Sol_zero (hc : Convex ℝ U) (hm : NoMirror cs U) {z₀ : V} (h0 : z₀ ∈ U) {f : V → ℂ} (hf : f ∈ Sol cs χ U) (h : fderiv ℂ f z₀ = 0) : f = 0 := by
  funext z
  by_cases hz : z ∈ U
  · exact sol_uniq cs χ hc hm h0 hf.1 (fun z _ => isSol_zero cs χ z) (by rw [h]; simp) hz
  · exact hf.2 z hz

/-- the gradient at `z₀` as a linear map -/
noncomputable def gradL {z₀ : V} (h0 : z₀ ∈ U) : Sol cs χ U →ₗ[ℂ] V' where
  toFun := fun f => fderiv ℂ f.1 z₀
  map_add' := fun f g => fderiv_add (f.2.1 z₀ h0).1.differentiableAt (g.2.1 z₀ h0).1.differentiableAt
  map_smul' := fun c f => fderiv_const_smul (f.2.1 z₀ h0).1.differentiableAt c

variable (hM : IsIrreducible M) (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U)

include hM hU hc hm in
theorem gradL_bij {z₀ : V} (h0 : z₀ ∈ U) : Function.Bijective (gradL cs χ h0) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext ?_
    exact Sol_zero cs χ hc hm h0 f.2 hf
  · intro φ
    obtain ⟨f, h1, h2⟩ := exist_sol cs χ hM hU hc hm h0 φ
    obtain ⟨h3, h4⟩ := ind_mem cs χ hU h1
    exact ⟨⟨_, h3⟩, by show fderiv ℂ (U.indicator f) z₀ = φ; rw [(h4 z₀ h0).fderiv_eq, h2]⟩

/-- **(iii)**: the gradient at `z₀` is a linear bijection from the solutions on `U` onto the dual of `V_ℂ` -/
noncomputable def gradE {z₀ : V} (h0 : z₀ ∈ U) : Sol cs χ U ≃ₗ[ℂ] V' := LinearEquiv.ofBijective (gradL cs χ h0) (gradL_bij cs χ hM hU hc hm h0)

theorem gradE_apply {z₀ : V} (h0 : z₀ ∈ U) (f : Sol cs χ U) : gradE cs χ hM hU hc hm h0 f = fderiv ℂ f.1 z₀ := rfl

include hM hU hc hm in
/-- **(ii)**: each solution near `z₀` is the germ of exactly one solution on `U` -/
theorem germ_ex {z₀ : V} (h0 : z₀ ∈ U) {f : V → ℂ} (hf : IsSol cs χ f z₀) : ∃! F, F ∈ Sol cs χ U ∧ F =ᶠ[𝓝 z₀] f := by
  obtain ⟨F, hF⟩ := (gradL_bij cs χ hM hU hc hm h0).2 (fderiv ℂ f z₀)
  have hF' : fderiv ℂ F.1 z₀ = fderiv ℂ f z₀ := hF
  refine ⟨F.1, ⟨F.2, ?_⟩, fun G hG => ?_⟩
  · obtain ⟨h1, h2⟩ := isSol_lin cs χ (F.2.1 z₀ h0) hf 1 (-1)
    have h3 := sol_zero cs χ h1 (hm z₀ h0) (by rw [h2, hF']; ext w; simp)
    exact h3.mono fun z hz => by linear_combination hz
  · have h1 : gradL cs χ h0 ⟨G, hG.1⟩ = gradL cs χ h0 F := by
      show fderiv ℂ G z₀ = fderiv ℂ F.1 z₀
      rw [hG.2.fderiv_eq, hF']
    exact congrArg Subtype.val ((gradL_bij cs χ hM hU hc hm h0).1 h1)

include hM hU hc hm in
/-- **(i)**: the dimension is the rank of `W` -/
theorem finrank_Sol (hne : U.Nonempty) : Module.finrank ℂ (Sol cs χ U) = Fintype.card B := by
  obtain ⟨z₀, h0⟩ := hne
  rw [(gradE cs χ hM hU hc hm h0).finrank_eq, ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ)).finrank_eq]
  show Module.finrank ℂ (Module.Dual ℂ V) = _
  rw [Subspace.dual_finrank_eq, Module.finrank_pi]

end Sp

end CLSOL

open Topology Filter

namespace CLSOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section DetGen

variable {n E : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- the determinant of a matrix function `J` with `dJ(ξ) = J N(ξ)` has the derivative `tr N(ξ) det J` -/
theorem det_deriv {J : E → Matrix n n ℂ} {z : E} (N : E → Matrix n n ℂ) (J' : n → n → E →L[ℂ] ℂ) (hJ : ∀ i k, HasFDerivAt (fun y => J y i k) (J' i k) z)
    (hN : ∀ ξ i k, J' i k ξ = ∑ l, J z i l * N ξ l k) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => (J y).det) L z ∧ ∀ ξ, L ξ = (∑ k, N ξ k k) * (J z).det := by
  let D : ContinuousMultilinearMap ℂ (fun _ : n => n → ℂ) ℂ :=
    { toMultilinearMap := (Matrix.detRowAlternating (n := n) (R := ℂ)).toMultilinearMap
      cont := by
        show Continuous fun m : n → n → ℂ => Matrix.det (Matrix.of m)
        exact Continuous.matrix_det continuous_id }
  have hD : ∀ m : n → n → ℂ, D m = Matrix.det (Matrix.of m) := fun m => rfl
  have h1 : ∀ k, HasFDerivAt (fun y => fun i => J y i k) (ContinuousLinearMap.pi fun i => J' i k) z := fun k => hasFDerivAt_pi.2 fun i => hJ i k
  have h2 := HasFDerivAt.multilinear_comp (f := D) h1
  have h3 : (fun y => D fun k i => J y i k) = fun y => (J y).det := funext fun y => by
    rw [hD, ← Matrix.det_transpose]; rfl
  rw [h3] at h2
  refine ⟨_, h2, fun ξ => ?_⟩
  rw [sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  show D (Function.update (fun k i => J z i k) k fun i => J' i k ξ) = _
  have h4 : (fun i => J' i k ξ) = ∑ l, N ξ l k • (J z).transpose l := by
    funext i
    rw [hN, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by simp [mul_comm]
  rw [h4, hD]
  have h5 := Matrix.det_updateRow_sum (J z).transpose k (fun l => N ξ l k)
  rw [Matrix.det_transpose, smul_eq_mul] at h5
  rw [← h5]; rfl

end DetGen

section Dt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B → ℂ)

local notation "V'" => ((B → ℂ) →L[ℂ] ℂ)

/-- the product of the forms of the positive roots -/
noncomputable def prodF (z : V) : ℂ := ∏ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 z else 1

theorem prodF_ne {z : V} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0) : prodF cs z ≠ 0 := by
  unfold prodF
  refine Finset.prod_ne_zero_iff.2 fun u _ => ?_
  split_ifs with h
  · exact hz u h
  · exact one_ne_zero

theorem prodF_deriv {z : V} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0) :
    ∃ L : V', HasFDerivAt (prodF cs) L z ∧ ∀ ξ, L ξ = (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ / pr M u.1 z else 0) * prodF cs z := by
  classical
  have h1 : ∀ u ∈ (Finset.univ : Finset (Lbl cs)), HasFDerivAt (fun z : V => if IsNonneg u.1 then pr M u.1 z else 1) (if IsNonneg u.1 then pr M u.1 else 0) z := fun u _ => by
    by_cases h : IsNonneg u.1
    · simp only [ite_eq_left h]; exact (pr M u.1).hasFDerivAt
    · simp only [ite_eq_right h]; exact hasFDerivAt_const _ _
  have h2 := HasFDerivAt.finsetProd h1
  have h3 : (fun z : V => ∏ u : Lbl cs, if IsNonneg u.1 then pr M u.1 z else 1) = prodF cs := funext fun z => by
    unfold prodF; exact Finset.prod_congr rfl fun u _ => by congr
  rw [h3] at h2
  refine ⟨_, h2, fun ξ => ?_⟩
  rw [sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h4 : prodF cs z = (if IsNonneg u.1 then pr M u.1 z else 1) * ∏ j ∈ Finset.univ.erase u, (if IsNonneg j.1 then pr M j.1 z else 1) := by
    rw [Finset.mul_prod_erase _ (fun u : Lbl cs => if IsNonneg u.1 then pr M u.1 z else 1) hu, ← congrFun h3 z]
  rw [smul_apply, smul_eq_mul, h4]
  by_cases h : IsNonneg u.1
  · simp only [ite_eq_left h]
    have := hz u h
    field_simp
  · simp only [ite_eq_right h]; simp

variable {U : Set (B → ℂ)} (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U)

/-- the matrix of the partial derivatives -/
noncomputable def Jm (p : B → V → ℂ) (z : V) : Matrix B B ℂ := Matrix.of fun i k => fderiv ℂ (p i) z (Pi.single k 1)

theorem Jm_deriv {p : B → V → ℂ} {z : V} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0) (hp : ∀ i, IsSol cs χ (p i) z) :
    ∃ L : V', HasFDerivAt (fun y => (Jm p y).det) L z ∧ ∀ ξ, L ξ = (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ / pr M u.1 z else 0) * (Jm p z).det := by
  classical
  obtain ⟨L, h1, h2⟩ := det_deriv (J := Jm p) (z := z)
    (fun ξ => Matrix.of fun l k => ∑ u : Lbl cs, if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 (Pi.single k 1) / pr M u.1 z * (u.1 l : ℂ) else 0)
    (fun i k => fderiv ℂ (fun w => fderiv ℂ (p i) w (Pi.single k 1)) z)
    (fun i k => (((hp i).1.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt)
    (fun ξ i k => by
      rw [((hp i).2.self_of_nhds).1 ξ]
      simp only [Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : IsNonneg u.1
      · simp only [ite_eq_left h]
        rw [fd_expand, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        show _ * ((u.1 l : ℂ) * _) = Jm p z i l * _
        simp only [Jm, Matrix.of_apply]; ring
      · simp only [ite_eq_right h]; simp)
  refine ⟨L, h1, fun ξ => ?_⟩
  rw [h2]
  congr 1
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : IsNonneg u.1
  · simp only [ite_eq_left h]
    have hu : (u.1 : B →₀ ℝ) ∈ RR cs := (mem_RR cs).2 (by
      rcases (F16.CpfApi.mem_aPos cs u.1).1 u.2 with h1 | ⟨i, h1⟩
      · exact h1.1
      · have := h i
        rw [h1] at this
        simp [simpleRoot] at this
        linarith)
    have h4 : ∑ k, pr M u.1 (Pi.single k 1) * (u.1 k : ℂ) = 1 := by
      have h6 : cv u.1 = ∑ k, (u.1 k : ℂ) • (Pi.single k 1 : V) := by
        funext j; simp [cv, Finset.sum_apply, Pi.single_apply]
      have h5 := congrArg (pr M u.1) h6
      rw [pr_cv, one_RR cs hu, Complex.ofReal_one, map_sum] at h5
      refine Eq.trans ?_ h5.symm
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
    calc ∑ k, pr M u.1 ξ * pr M u.1 (Pi.single k 1) / pr M u.1 z * (u.1 k : ℂ) = pr M u.1 ξ / pr M u.1 z * ∑ k, pr M u.1 (Pi.single k 1) * (u.1 k : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [h4, mul_one]
  · simp only [ite_eq_right h]; simp

include hU hc hm in
/-- the determinant is a constant times the product of the root forms -/
theorem det_const {p : B → V → ℂ} (hp : ∀ i, ∀ z ∈ U, IsSol cs χ (p i) z) : ∃ c : ℂ, ∀ z ∈ U, (Jm p z).det = c * prodF cs z := by
  have h1 : ∀ z ∈ U, HasFDerivAt (fun y => (Jm p y).det * (prodF cs y)⁻¹) (0 : V') z := fun z hz => by
    obtain ⟨L, h2, h3⟩ := Jm_deriv cs χ (hm z hz) fun i => hp i z hz
    obtain ⟨L', h4, h5⟩ := prodF_deriv cs (hm z hz)
    have h6 := h2.mul ((hasDerivAt_inv (prodF_ne cs (hm z hz))).comp_hasFDerivAt z h4)
    refine h6.congr_fderiv ?_
    ext ξ
    have h7 := prodF_ne cs (hm z hz)
    simp only [add_apply, smul_apply, smul_eq_mul, h3, h5, Function.comp_apply, zero_apply]
    field_simp
    ring
  obtain ⟨c, h2⟩ := hU.exists_is_const_of_fderiv_eq_zero (𝕜 := ℂ) hc.isPreconnected (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h1 z hz).fderiv)
  refine ⟨c, fun z hz => ?_⟩
  rw [← h2 z hz, mul_assoc, inv_mul_cancel₀ (prodF_ne cs (hm z hz)), mul_one]

theorem det_ne (hc : Convex ℝ U) (hm : NoMirror cs U) {z : V} (hz : z ∈ U) {p : B → Sol cs χ U} (hp : LinearIndependent ℂ p) : (Jm (fun i => (p i).1) z).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have h2 : gradL cs χ hz (∑ i, v i • p i) = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h3 : w = ∑ k, w k • (Pi.single k 1 : V) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h3, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, map_sum, sum_apply]
    have h4 := congrFun h1 k
    rw [Matrix.vecMul, dotProduct] at h4
    have h5 : ∑ i, (gradL cs χ hz (v i • p i)) (Pi.single k 1) = 0 := by
      rw [← Pi.zero_apply (M := fun _ => ℂ) k, ← h4]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    rw [h5, smul_zero]
  have h3 : ∑ i, v i • p i = 0 := Subtype.ext (Sol_zero cs χ hc hm hz (∑ i, v i • p i).2 h2)
  exact hv (funext fun i => Fintype.linearIndependent_iff.1 hp v h3 i)

end Dt

end CLSOL

open Topology Filter

namespace CLSOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Dt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {U : Set (B → ℂ)}

theorem det_basis (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty) (hm : NoMirror cs U) {p : B → Sol cs χ U} (hp : LinearIndependent ℂ p) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ U, (Jm (fun i => (p i).1) z).det = c * prodF cs z := by
  obtain ⟨c, h1⟩ := det_const cs χ hU hc hm fun i z hz => (p i).2.1 z hz
  obtain ⟨z₀, h0⟩ := hne
  refine ⟨c, fun h2 => det_ne cs χ hc hm h0 hp ?_, h1⟩
  rw [h1 z₀ h0, h2, zero_mul]

end Dt

end CLSOL

open Topology Filter

namespace CLSOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Ex

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {U : Set (B → ℂ)}

/-- on an open set, `IsSol` at each point is: holomorphic on `U`, and the two equations hold at each point of `U` -/
theorem sol_iff (hU : IsOpen U) {f : (B → ℂ) → ℂ} : (∀ z ∈ U, IsSol cs χ f z) ↔ AnalyticOnNhd ℂ f U ∧ ∀ z ∈ U,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1) else 0) ∧
    fderiv ℂ f z z = (((χ.order : ℂ) + 2) / 2) * f z :=
  ⟨fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2.self_of_nhds⟩, fun h z hz => ⟨h.1 z hz, by filter_upwards [hU.mem_nhds hz] with y hy using h.2 y hy⟩⟩

theorem frame_inv (hM : IsIrreducible M) (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U) (p : Module.Basis B ℂ (Sol cs χ U)) {z : B → ℂ} (hz : z ∈ U) :
    (fderiv ℂ (fun y i => (p i).1 y) z).IsInvertible := by
  have h1 : Function.Injective (fderiv ℂ (fun y i => (p i).1 y) z) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 : ∀ i, fderiv ℂ (p i).1 z w = 0 := fun i => by
      rw [← fd_coord (G := fun y i => (p i).1 y) (fun i => ((p i).2.1 z hz).1.differentiableAt) w i, hw]; rfl
    have h3 : ∀ f : Sol cs χ U, fderiv ℂ f.1 z w = 0 := fun f => by
      have h4 := congrArg (gradL cs χ hz) (p.sum_repr f)
      rw [map_sum] at h4
      have h5 : fderiv ℂ f.1 z = ∑ i, gradL cs χ hz (p.repr f i • p i) := h4.symm
      rw [h5, sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      show p.repr f i * fderiv ℂ (p i).1 z w = 0
      rw [h2, mul_zero]
    funext i
    obtain ⟨f, hf⟩ := (gradL_bij cs χ hM hU hc hm hz).2 (ContinuousLinearMap.proj i)
    have h6 : fderiv ℂ f.1 z = ContinuousLinearMap.proj i := hf
    have h7 := h3 f
    rw [h6] at h7
    exact h7
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℂ (fun y i => (p i).1 y) z).toLinearMap h1).toContinuousLinearEquiv
  exact ⟨e, ContinuousLinearMap.ext fun w => rfl⟩

end Ex

end CLSOL
