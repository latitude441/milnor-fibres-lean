/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TorusMapMemPiSphere

@[expose] public section

/-!
# The solution space of the flat equation of level m on a convex set without mirrors

HAND PROOF. `Sol_m` is the system `d_ξ d_η f = ∑_u m (u,ξ)(u,η)/(u,z) d_u f` over the positive roots `u`, with `d_z f = ((mh + 2)/2) f` (`IsSolm`). `U` is open and convex and meets no mirror; the Coxeter system is irreducible for the existence.
(1) `sol_zero`: a solution near `z₀` with gradient `0` at `z₀` is `0` near `z₀`. On the segment from `z₀` to a near `z` the gradient `y(t)` satisfies a linear differential equation with bounded coefficients, because the forms `(u, z)` stay away from `0`. So `|y'| ≤ K |y|`, `y(0) = 0`, and Gronwall's inequality gives `y = 0`.
Then `d_z f = 0`, and `f(z) = 0` because `(mh + 2)/2 ≠ 0`.
(2) `sol_comb`, `isSol_lin`, `isSol_congr`, `isSol_zero`: the equations are linear and depend on the germ only, so the solutions on `U` are a vector space (`Sol`; a function in it is put equal to `0` outside `U`).
(3) `sol_span`: if `|B|` solutions have independent gradients at `z₀`, choose the combination with the gradient of `f` at `z₀`; by (1) it is `f` near `z₀`.
(4) `exist_sol`: for each `z₀ ∈ U` and each covector there is a solution on `U` with this gradient at `z₀`. This is the abstract existence theorem `exist_abs` for the roots, each taken `m` times; its hypotheses are the action of the reflections on the roots and the identity `∑_b (b, z) b = h z`.
(5) `sol_uniq`, `gradL_bij`, `gradE`, `finrank_Sol`, `germ_ex`: by (1) and by `sol_uniq` (two solutions on `U` with one common gradient are equal on `U`), and by (4), the gradient at `z₀` is a linear bijection from the solutions on `U` onto the dual space. So the dimension is `|B|`, and each germ of a solution at `z₀` is the germ of exactly one solution on `U`.
(6) `Jm_deriv`, `det_const`: the logarithmic derivative of the determinant of the gradients of `|B|` solutions is the trace of the coefficients, `m ∑_u (u,ξ)/(u,z)`, as the roots have norm one. This is the one of the `m`-th power of the product of the forms `(u, z)`. So the quotient has derivative `0` and is constant on `U`.
`det_ne`, `det_basis`: for independent solutions the constant is not `0`, because a relation between the gradients at one point is a relation between the solutions by (5). `frame_inv`: the map `z ↦ (p_i(z))` of a basis has an invertible derivative at each point of `U`.
(7) `one_iff`: for `m = 1` the system is the one of the predicate `CLFOLDOPP.IsSol`. `unitProof_SOLM` collects the statements.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace SOLM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (NoMirror)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `f ∈ Sol_m(W)` near `z₀`, the flat functions of the connection `d - m ∑_b dlog(b) π_b`: `f` is holomorphic near `z₀`, and near `z₀` `d_ξ d_η f = ∑_u m ((u, ξ) (u, η) / (u, z)) d_u f` (sum over the positive roots `u`, of length 1) and
`d_z f = ((m h + 2) / 2) f`. For `m = 1` it is `CLFOLDOPP.IsSol`. -/
def IsSolm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1)) else 0) ∧
    fderiv ℂ f z z = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z

/-- The solutions of level `m` on `U`. Only the values on `U` matter, so the value outside `U` is set to 0. -/
def SolSet (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (U : Set (B → ℂ)) : Set ((B → ℂ) → ℂ) :=
  {f | (∀ z ∈ U, IsSolm cs χ m f z) ∧ ∀ z ∉ U, f z = 0}

end Def

def UNIT_SOLM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs),
    (∀ f z₀, IsSolm cs χ 1 f z₀ ↔ IsSol cs χ f z₀) ∧
    ∀ (m : ℕ) (U : Set (B → ℂ)), IsOpen U → Convex ℝ U → U.Nonempty → NoMirror cs U →
    ∃ S : Submodule ℂ ((B → ℂ) → ℂ), (S : Set ((B → ℂ) → ℂ)) = SolSet cs χ m U ∧
      Module.finrank ℂ S = Fintype.card B ∧
      (∀ z₀ ∈ U,
        Set.BijOn (fun f : (B → ℂ) → ℂ => (↑f : Germ (𝓝 z₀) ℂ)) (SolSet cs χ m U) {g | ∃ f, IsSolm cs χ m f z₀ ∧ g = (f : Germ (𝓝 z₀) ℂ)} ∧
        Set.BijOn (fun f => fderiv ℂ f z₀) (SolSet cs χ m U) Set.univ ∧
        ∀ f ∈ SolSet cs χ m U, fderiv ℂ f z₀ = 0 → f = 0) ∧
      ∀ p : Module.Basis B ℂ S, ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ U,
        Matrix.det (Matrix.of fun i k => fderiv ℂ (p i).1 z (Pi.single k 1)) = c * (∏ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 z else 1) ^ m

end SOLM

open Topology Filter

namespace SOLM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL hiding SolSet sol_iff exist_sol isSol_congr isSol_lin isSol_zero Sol coe_Sol mem_Sol ind_mem sol_uniq Sol_zero gradL gradL_bij gradE gradE_apply germ_ex finrank_Sol Jm_deriv det_const det_ne det_basis frame_inv

attribute [local instance high] Finset.decidableDforallFinset

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "V" => (B → ℂ)

local notation "V'" => ((B → ℂ) →L[ℂ] ℂ)

local notation "gf" => F16.CoxeterMatrix.geometricForm

theorem deg_ne {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 ≠ 0 := by
  have : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m * χ.order + 1))
  exact div_ne_zero this two_ne_zero

theorem one_iff (f : V → ℂ) (z₀ : V) : IsSolm cs χ 1 f z₀ ↔ CLFOLDOPP.IsSol cs χ f z₀ := by
  unfold IsSolm CLFOLDOPP.IsSol
  simp only [Nat.cast_one, one_mul]

theorem sol_zero {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSolm cs χ m f z₀) (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z₀ ≠ 0) (h0 : fderiv ℂ f z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  classical
  have ha : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f z := hf.1.eventually_analyticAt
  have hb : ∀ᶠ z in 𝓝 z₀, ∀ u : Lbl cs, IsNonneg u.1 → ‖pr M u.1 z₀‖ / 2 ≤ ‖pr M u.1 z‖ := by
    rw [eventually_all]
    intro u
    by_cases hu : IsNonneg u.1
    · have h1 : Tendsto (fun z => ‖pr M u.1 z‖) (𝓝 z₀) (𝓝 ‖pr M u.1 z₀‖) := ((pr M u.1).continuous.norm).tendsto _
      have h2 : ‖pr M u.1 z₀‖ / 2 < ‖pr M u.1 z₀‖ := half_lt_self (norm_pos_iff.2 (hz u hu))
      exact (h1.eventually (lt_mem_nhds h2)).mono fun z h _ => h.le
    · exact Eventually.of_forall fun z h => absurd h hu
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ha.and (hb.and hf.2))
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun z hzb => ?_⟩
  set v := z - z₀ with hv
  let γ : ℝ → B → ℂ := fun t => z₀ + (t : ℂ) • v
  have hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball z₀ ε := fun t ht => by
    rw [mem_ball_iff_norm] at hzb ⊢
    show ‖z₀ + (t : ℂ) • v - z₀‖ < ε
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hzb
  let y : ℝ → B → ℂ := fun t i => fderiv ℂ f (γ t) (Pi.single i 1)
  let y' : ℝ → B → ℂ := fun t i => fderiv ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) (γ t) v
  have hγd : ∀ t, HasDerivAt γ v t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.smul_const v).const_add z₀
    rw [one_smul] at h2
    exact h2
  have hyd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (y' t) t := fun t ht => hasDerivAt_pi.2 fun i => by
    have h1 : AnalyticAt ℂ f (γ t) := (hball _ (hγ t ht)).1
    have h2 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) (γ t) := (h1.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    exact (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγd t)
  let K : ℝ := ∑ i : B, ∑ u : Lbl cs, (m : ℝ) * (‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖)
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖y' t‖ ≤ K * ‖y t‖ + 0 := fun t ht => by
    have hsum0 : ∀ i : B, 0 ≤ ∑ u : Lbl cs, (m : ℝ) * (‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖) := fun i =>
      Finset.sum_nonneg fun u _ => by positivity
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hsum0 i
    rw [add_zero, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := ((hball _ (hγ t ht)).2.2).1 v (Pi.single i 1)
    show ‖fderiv ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) (γ t) v‖ ≤ _
    rw [h1]
    have h2 : ∀ u : Lbl cs, ‖(if IsNonneg u.1 then (m : ℂ) * (pr M u.1 v * pr M u.1 (Pi.single i 1) / pr M u.1 (γ t) * fderiv ℂ f (γ t) (cv u.1)) else 0)‖ ≤
        (m : ℝ) * (‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖) * ‖y t‖ := fun u => by
      by_cases hu : IsNonneg u.1
      · rw [if_pos hu, norm_mul (m : ℂ), Complex.norm_natCast, mul_assoc (m : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
        rw [norm_mul, norm_div, norm_mul, div_eq_mul_inv, mul_assoc (_ * _ * _) _ ‖y t‖]
        have h3 : ‖fderiv ℂ f (γ t) (cv u.1)‖ ≤ (∑ k, ‖cv u.1 k‖) * ‖y t‖ := by
          rw [fd_expand, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y t) k) (norm_nonneg _)
        have h4 : ‖pr M u.1 (γ t)‖⁻¹ ≤ (‖pr M u.1 z₀‖ / 2)⁻¹ := inv_anti₀ (half_pos (norm_pos_iff.2 (hz u hu))) ((hball _ (hγ t ht)).2.1 u hu)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h3 (norm_nonneg _) (by positivity)
      · rw [if_neg hu, norm_zero]; positivity
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => h2 u).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i : B => ∑ u : Lbl cs, (m : ℝ) * (‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖)) (fun i _ => hsum0 i) (Finset.mem_univ i)) (norm_nonneg _)
  have hy0 : y 0 = 0 := funext fun i => by
    show fderiv ℂ f (γ 0) (Pi.single i 1) = 0
    have : γ 0 = z₀ := by simp [γ]
    rw [this, h0]; rfl
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (f' := y') (δ := 0) (K := K) (ε := 0) (a := 0) (b := 1)
    (fun t ht => (hyd t ht).continuousAt.continuousWithinAt) (fun t ht => (hyd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by rw [hy0, norm_zero])
    (fun t ht => hK t ⟨ht.1, ht.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hg
  have hy1 : y 1 = 0 := norm_le_zero_iff.1 hg
  have hγ1 : γ 1 = z := by simp [γ, hv]
  have hfz : fderiv ℂ f z = 0 := by
    ext w
    rw [fd_expand]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hy1 k
    simp only [y, hγ1] at this
    rw [this]; simp
  have h5 := (hball z hzb).2.2.2
  rw [hfz] at h5
  have h6 : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 ≠ 0 := deg_ne χ m
  exact (mul_eq_zero.1 h5.symm).resolve_left h6

/-- a linear combination of solutions is a solution -/
theorem sol_comb {f : (B → ℂ) → ℂ} {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hf : IsSolm cs χ m f z₀) (hG : ∀ i, IsSolm cs χ m (fun z => G z i) z₀) (c : B → ℂ) :
    IsSolm cs χ m (fun z => f z - ∑ i, c i * G z i) z₀ ∧ ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f z - ∑ i, c i * G z i) z = fderiv ℂ f z - ∑ i, c i • fderiv ℂ (fun z => G z i) z := by
  have hd : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f z - ∑ i, c i * G z i) z = fderiv ℂ f z - ∑ i, c i • fderiv ℂ (fun z => G z i) z := by
    filter_upwards [hf.1.eventually_analyticAt, eventually_all.2 fun i => (hG i).1.eventually_analyticAt] with z h1 h2
    have h3 : HasFDerivAt (fun z => ∑ i, c i * G z i) (∑ i, c i • fderiv ℂ (fun z => G z i) z) z :=
      HasFDerivAt.fun_sum fun i _ => (h2 i).differentiableAt.hasFDerivAt.const_mul (c i)
    exact (h1.differentiableAt.hasFDerivAt.sub h3).fderiv
  refine ⟨⟨hf.1.sub (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hG i).1), ?_⟩, hd⟩
  filter_upwards [hd.eventually_nhds, hf.1.eventually_analyticAt, eventually_all.2 fun i => (hG i).1.eventually_analyticAt, hf.2, eventually_all.2 fun i => (hG i).2] with z h1 h2 h3 h4 h5
  have h1z := h1.self_of_nhds
  constructor
  · intro ξ η
    have h6 : (fun w => fderiv ℂ (fun z => f z - ∑ i, c i * G z i) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f w η - ∑ i, c i * fderiv ℂ (fun z => G z i) w η := by
      filter_upwards [h1] with w hw
      rw [hw]; simp
    have h7 : HasFDerivAt (fun w => fderiv ℂ f w η - ∑ i, c i * fderiv ℂ (fun z => G z i) w η)
        (fderiv ℂ (fun w => fderiv ℂ f w η) z - ∑ i, c i • fderiv ℂ (fun w => fderiv ℂ (fun z => G z i) w η) z) z := by
      refine HasFDerivAt.sub ?_ (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.const_mul ?_ (c i))
      · exact ((h2.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt
      · exact (((h3 i).fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt
    rw [h6.fderiv_eq, h7.fderiv, h1z]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [h4.1 ξ η]
    simp only [(h5 _).1 ξ η, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsNonneg u.1
    · simp only [if_pos hu]; rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [if_neg hu]; simp
  · rw [h1z]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [h4.2]
    simp only [(h5 _).2]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **the solutions near a regular point are the combinations of `|B|` solutions with independent gradients** -/
theorem sol_span {f : (B → ℂ) → ℂ} {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z₀ ≠ 0) (hf : IsSolm cs χ m f z₀) (hG : ∀ i, IsSolm cs χ m (fun z => G z i) z₀)
    (hinv : (fderiv ℂ G z₀).IsInvertible) : ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * G z i := by
  obtain ⟨E, hE⟩ := hinv
  let c : B → ℂ := fun i => fderiv ℂ f z₀ (E.symm (Pi.single i 1))
  obtain ⟨h1, h2⟩ := sol_comb cs χ m hf hG c
  refine ⟨c, (sol_zero cs χ m h1 hz ?_).mono fun z h => sub_eq_zero.1 h⟩
  rw [h2.self_of_nhds]
  ext w
  have h3 : w = ∑ i, (E w i) • E.symm (Pi.single i 1) := by
    apply E.injective
    rw [map_sum]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have h4 : ∀ i, fderiv ℂ (fun z => G z i) z₀ w = E w i := fun i => by
    rw [← fd_coord (fun i => (hG i).1.differentiableAt) w i, ← hE]; rfl
  have h5 : fderiv ℂ f z₀ w = ∑ i, c i * E w i := by
    have h6 := congrArg (fderiv ℂ f z₀) h3
    rw [map_sum] at h6
    refine h6.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
  rw [h5, sub_self]; rfl

/-- **a solution on `U` with a given gradient at `z₀`** -/
theorem exist_sol (hM : IsIrreducible M) {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U) {z₀ : V} (h0 : z₀ ∈ U) (φ₀ : V') :
    ∃ f : V → ℂ, (∀ z ∈ U, IsSolm cs χ m f z) ∧ fderiv ℂ f z₀ = φ₀ := by
  let ι : Type := {b : B →₀ ℝ // b ∈ RR cs} × Fin m
  have hh : ((m : ℂ) * (χ.order : ℂ)) / 2 + 1 ≠ 0 := by
    have h1 := deg_ne χ m
    intro h2
    apply h1
    linear_combination h2
  have hs : ∀ (X : Type) [AddCommMonoid X] (F : (B →₀ ℝ) → X), ∑ i : ι, F i.1.1 = m • ∑ b ∈ RR cs, F b := fun X _ F => by
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (RR cs), Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    show ∑ _y : Fin m, F b.1 = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨f, h1, h2, h3⟩ := exist_abs (ι := ι) (E := V) (fun i => pr M i.1.1) (fun i => cv i.1.1) (fun i j => (⟨j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1, refl_RR cs i.1.2 j.1.2⟩, j.2))
    (fun i => by show pr M i.1.1 (cv i.1.1) = 1; rw [pr_cv, one_RR cs i.1.2, Complex.ofReal_one])
    (fun i j => by show pr M i.1.1 (cv j.1.1) = pr M j.1.1 (cv i.1.1); rw [pr_cv, pr_cv, F16.Glue.geometricForm_comm])
    (fun i j => Prod.ext (Subtype.ext (by
      show (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1) - (2 * gf M i.1.1 (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1)) • i.1.1 = j.1.1
      rw [map_sub, map_smul, one_RR cs i.1.2, smul_eq_mul]; module)) rfl)
    (fun i j x => by
      show pr M (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1) x = pr M j.1.1 x - 2 * pr M j.1.1 (cv i.1.1) * pr M i.1.1 x
      rw [pr_sub, pr_cv, F16.Glue.geometricForm_comm j.1.1]; push_cast; ring)
    (fun i j => by
      show cv (j.1.1 - (2 * gf M i.1.1 j.1.1) • i.1.1) = cv j.1.1 - (2 * pr M j.1.1 (cv i.1.1)) • cv i.1.1
      rw [cv_sub, pr_cv, F16.Glue.geometricForm_comm j.1.1]; push_cast; rfl)
    hh (fun z => by rw [hs V (fun b => pr M b z • cv b), casimirC cs χ hM z, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]) hU hc (fun z hz i => pr_ne_RR cs (hm z hz) i.1.2) h0 φ₀
  refine ⟨f, fun z hz => ⟨h1 z hz, ?_⟩, h2⟩
  filter_upwards [hU.mem_nhds hz] with y hy
  refine ⟨fun ξ η => ?_, ?_⟩
  · rw [(h3 y hy).1 ξ η, hs ℂ (fun b => pr M b ξ * pr M b η / pr M b y * fderiv ℂ f y (cv b))]
    have h4 := pos_sum cs (fun b => pr M b ξ * pr M b η / pr M b y * fderiv ℂ f y (cv b)) (fun u => by
      simp only [pr_neg, cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg])
    rw [smul_eq_mul] at h4
    rw [nsmul_eq_mul, mul_left_comm, ← h4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  · rw [(h3 y hy).2]; ring

/-- `IsSol` depends only on the germ -/
theorem isSol_congr {f g : V → ℂ} {z₀ : V} (h : f =ᶠ[𝓝 z₀] g) (hf : IsSolm cs χ m f z₀) : IsSolm cs χ m g z₀ := by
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
theorem isSol_lin {f g : V → ℂ} {z₀ : V} (hf : IsSolm cs χ m f z₀) (hg : IsSolm cs χ m g z₀) (a b : ℂ) :
    IsSolm cs χ m (fun z => a * f z + b * g z) z₀ ∧ fderiv ℂ (fun z => a * f z + b * g z) z₀ = a • fderiv ℂ f z₀ + b • fderiv ℂ g z₀ := by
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

theorem isSol_zero (z₀ : V) : IsSolm cs χ m (fun _ => 0) z₀ := by
  refine ⟨analyticAt_const, Eventually.of_forall fun y => ⟨fun ξ η => ?_, ?_⟩⟩ <;> simp

variable {U : Set (B → ℂ)}

/-- the space of the solutions on `U` -/
def Sol (U : Set V) : Submodule ℂ (V → ℂ) where
  carrier := SolSet cs χ m U
  zero_mem' := ⟨fun z _ => isSol_zero cs χ m z, fun _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨fun z hz => isSol_congr cs χ m (Eventually.of_forall fun y => by simp) (isSol_lin cs χ m (hf.1 z hz) (hg.1 z hz) 1 1).1,
    fun z hz => by show f z + g z = 0; rw [hf.2 z hz, hg.2 z hz, add_zero]⟩
  smul_mem' := fun c {f} hf => ⟨fun z hz => isSol_congr cs χ m (Eventually.of_forall fun y => by simp) (isSol_lin cs χ m (hf.1 z hz) (hf.1 z hz) c 0).1,
    fun z hz => by show c * f z = 0; rw [hf.2 z hz, mul_zero]⟩

theorem coe_Sol : (Sol cs χ m U : Set (V → ℂ)) = SolSet cs χ m U := rfl

theorem mem_Sol {f : V → ℂ} : f ∈ Sol cs χ m U ↔ (∀ z ∈ U, IsSolm cs χ m f z) ∧ ∀ z ∉ U, f z = 0 := Iff.rfl

theorem ind_mem (hU : IsOpen U) {f : V → ℂ} (hf : ∀ z ∈ U, IsSolm cs χ m f z) : U.indicator f ∈ Sol cs χ m U ∧ ∀ z ∈ U, U.indicator f =ᶠ[𝓝 z] f := by
  have h1 : ∀ z ∈ U, U.indicator f =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy f
  exact ⟨⟨fun z hz => isSol_congr cs χ m (h1 z hz).symm (hf z hz), fun z hz => Set.indicator_of_notMem hz f⟩, h1⟩

/-- **(iv)**: two solutions on `U` with the same gradient at one point of `U` agree on `U` -/
theorem sol_uniq (hc : Convex ℝ U) (hm : NoMirror cs U) {z₀ : V} (h0 : z₀ ∈ U) {f g : V → ℂ} (hf : ∀ z ∈ U, IsSolm cs χ m f z) (hg : ∀ z ∈ U, IsSolm cs χ m g z)
    (h : fderiv ℂ f z₀ = fderiv ℂ g z₀) : Set.EqOn f g U := by
  obtain ⟨h1, h2⟩ := isSol_lin cs χ m (hf z₀ h0) (hg z₀ h0) 1 (-1)
  have h3 := sol_zero cs χ m h1 (hm z₀ h0) (by rw [h2, h]; ext w; simp)
  have h4 : f =ᶠ[𝓝 z₀] g := h3.mono fun z hz => by linear_combination hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hf z hz).1) (fun z hz => (hg z hz).1) hc.isPreconnected h0 h4

theorem Sol_zero (hc : Convex ℝ U) (hm : NoMirror cs U) {z₀ : V} (h0 : z₀ ∈ U) {f : V → ℂ} (hf : f ∈ Sol cs χ m U) (h : fderiv ℂ f z₀ = 0) : f = 0 := by
  funext z
  by_cases hz : z ∈ U
  · exact sol_uniq cs χ m hc hm h0 hf.1 (fun z _ => isSol_zero cs χ m z) (by rw [h]; simp) hz
  · exact hf.2 z hz

/-- the gradient at `z₀` as a linear map -/
noncomputable def gradL {z₀ : V} (h0 : z₀ ∈ U) : Sol cs χ m U →ₗ[ℂ] V' where
  toFun := fun f => fderiv ℂ f.1 z₀
  map_add' := fun f g => fderiv_add (f.2.1 z₀ h0).1.differentiableAt (g.2.1 z₀ h0).1.differentiableAt
  map_smul' := fun c f => fderiv_const_smul (f.2.1 z₀ h0).1.differentiableAt c

variable (hM : IsIrreducible M) (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U)

include hM hU hc hm in
theorem gradL_bij {z₀ : V} (h0 : z₀ ∈ U) : Function.Bijective (gradL cs χ m h0) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext ?_
    exact Sol_zero cs χ m hc hm h0 f.2 hf
  · intro φ
    obtain ⟨f, h1, h2⟩ := exist_sol cs χ m hM hU hc hm h0 φ
    obtain ⟨h3, h4⟩ := ind_mem cs χ m hU h1
    exact ⟨⟨_, h3⟩, by show fderiv ℂ (U.indicator f) z₀ = φ; rw [(h4 z₀ h0).fderiv_eq, h2]⟩

/-- **(iii)**: the gradient at `z₀` is a linear bijection from the solutions on `U` onto the dual of `V_ℂ` -/
noncomputable def gradE {z₀ : V} (h0 : z₀ ∈ U) : Sol cs χ m U ≃ₗ[ℂ] V' := LinearEquiv.ofBijective (gradL cs χ m h0) (gradL_bij cs χ m hM hU hc hm h0)

theorem gradE_apply {z₀ : V} (h0 : z₀ ∈ U) (f : Sol cs χ m U) : gradE cs χ m hM hU hc hm h0 f = fderiv ℂ f.1 z₀ := rfl

include hM hU hc hm in
/-- **(ii)**: each solution near `z₀` is the germ of exactly one solution on `U` -/
theorem germ_ex {z₀ : V} (h0 : z₀ ∈ U) {f : V → ℂ} (hf : IsSolm cs χ m f z₀) : ∃! F, F ∈ Sol cs χ m U ∧ F =ᶠ[𝓝 z₀] f := by
  obtain ⟨F, hF⟩ := (gradL_bij cs χ m hM hU hc hm h0).2 (fderiv ℂ f z₀)
  have hF' : fderiv ℂ F.1 z₀ = fderiv ℂ f z₀ := hF
  refine ⟨F.1, ⟨F.2, ?_⟩, fun G hG => ?_⟩
  · obtain ⟨h1, h2⟩ := isSol_lin cs χ m (F.2.1 z₀ h0) hf 1 (-1)
    have h3 := sol_zero cs χ m h1 (hm z₀ h0) (by rw [h2, hF']; ext w; simp)
    exact h3.mono fun z hz => by linear_combination hz
  · have h1 : gradL cs χ m h0 ⟨G, hG.1⟩ = gradL cs χ m h0 F := by
      show fderiv ℂ G z₀ = fderiv ℂ F.1 z₀
      rw [hG.2.fderiv_eq, hF']
    exact congrArg Subtype.val ((gradL_bij cs χ m hM hU hc hm h0).1 h1)

include hM hU hc hm in
/-- **(i)**: the dimension is the rank of `W` -/
theorem finrank_Sol (hne : U.Nonempty) : Module.finrank ℂ (Sol cs χ m U) = Fintype.card B := by
  obtain ⟨z₀, h0⟩ := hne
  rw [(gradE cs χ m hM hU hc hm h0).finrank_eq, ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ)).finrank_eq]
  show Module.finrank ℂ (Module.Dual ℂ V) = _
  rw [Subspace.dual_finrank_eq, Module.finrank_pi]

end Gen

section Dt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "V" => (B → ℂ)

local notation "V'" => ((B → ℂ) →L[ℂ] ℂ)

variable {U : Set (B → ℂ)} (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U)

theorem Jm_deriv {p : B → V → ℂ} {z : V} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0) (hp : ∀ i, IsSolm cs χ m (p i) z) :
    ∃ L : V', HasFDerivAt (fun y => (Jm p y).det) L z ∧ ∀ ξ, L ξ = (m : ℂ) * (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ / pr M u.1 z else 0) * (Jm p z).det := by
  classical
  obtain ⟨L, h1, h2⟩ := det_deriv (J := Jm p) (z := z)
    (fun ξ => Matrix.of fun l k => ∑ u : Lbl cs, if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 (Pi.single k 1) / pr M u.1 z * (u.1 l : ℂ)) else 0)
    (fun i k => fderiv ℂ (fun w => fderiv ℂ (p i) w (Pi.single k 1)) z)
    (fun i k => (((hp i).1.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt)
    (fun ξ i k => by
      rw [((hp i).2.self_of_nhds).1 ξ]
      simp only [Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : IsNonneg u.1
      · simp only [ite_eq_left h]
        rw [fd_expand, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        show _ * (_ * ((u.1 l : ℂ) * _)) = Jm p z i l * _
        simp only [Jm, Matrix.of_apply]; ring
      · simp only [ite_eq_right h]; simp)
  refine ⟨L, h1, fun ξ => ?_⟩
  rw [h2]
  congr 1
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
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
    calc ∑ k, (m : ℂ) * (pr M u.1 ξ * pr M u.1 (Pi.single k 1) / pr M u.1 z * (u.1 k : ℂ)) = (m : ℂ) * (pr M u.1 ξ / pr M u.1 z) * ∑ k, pr M u.1 (Pi.single k 1) * (u.1 k : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [h4, mul_one]
  · simp only [ite_eq_right h]; simp

include hU hc hm in
/-- the determinant is a constant times the `m`-th power of the product of the root forms -/
theorem det_const {p : B → V → ℂ} (hp : ∀ i, ∀ z ∈ U, IsSolm cs χ m (p i) z) : ∃ c : ℂ, ∀ z ∈ U, (Jm p z).det = c * prodF cs z ^ m := by
  have h1 : ∀ z ∈ U, HasFDerivAt (fun y => (Jm p y).det * (prodF cs y ^ m)⁻¹) (0 : V') z := fun z hz => by
    obtain ⟨L, h2, h3⟩ := Jm_deriv cs χ m (hm z hz) fun i => hp i z hz
    obtain ⟨L', h4, h5⟩ := prodF_deriv cs (hm z hz)
    have h7 := prodF_ne cs (hm z hz)
    have h8 := (hasDerivAt_pow m (prodF cs z)).comp_hasFDerivAt z h4
    have h6 := h2.mul ((hasDerivAt_inv (pow_ne_zero m h7)).comp_hasFDerivAt z h8)
    refine h6.congr_fderiv ?_
    ext ξ
    simp only [add_apply, smul_apply, smul_eq_mul, h3, h5, Function.comp_apply, zero_apply]
    rcases Nat.eq_zero_or_pos m with h9 | h9
    · subst h9; simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
  obtain ⟨c, h2⟩ := hU.exists_is_const_of_fderiv_eq_zero (𝕜 := ℂ) hc.isPreconnected (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h1 z hz).fderiv)
  refine ⟨c, fun z hz => ?_⟩
  rw [← h2 z hz, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (prodF_ne cs (hm z hz))), mul_one]

theorem det_ne (hc : Convex ℝ U) (hm : NoMirror cs U) {z : V} (hz : z ∈ U) {p : B → Sol cs χ m U} (hp : LinearIndependent ℂ p) : (Jm (fun i => (p i).1) z).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have h2 : gradL cs χ m hz (∑ i, v i • p i) = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h3 : w = ∑ k, w k • (Pi.single k 1 : V) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h3, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, map_sum, sum_apply]
    have h4 := congrFun h1 k
    rw [Matrix.vecMul, dotProduct] at h4
    have h5 : ∑ i, (gradL cs χ m hz (v i • p i)) (Pi.single k 1) = 0 := by
      rw [← Pi.zero_apply (M := fun _ => ℂ) k, ← h4]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    rw [h5, smul_zero]
  have h3 : ∑ i, v i • p i = 0 := Subtype.ext (Sol_zero cs χ m hc hm hz (∑ i, v i • p i).2 h2)
  exact hv (funext fun i => Fintype.linearIndependent_iff.1 hp v h3 i)

theorem det_basis (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty) (hm : NoMirror cs U) {p : B → Sol cs χ m U} (hp : LinearIndependent ℂ p) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ U, (Jm (fun i => (p i).1) z).det = c * prodF cs z ^ m := by
  obtain ⟨c, h1⟩ := det_const cs χ m hU hc hm fun i z hz => (p i).2.1 z hz
  obtain ⟨z₀, h0⟩ := hne
  refine ⟨c, fun h2 => det_ne cs χ m hc hm h0 hp ?_, h1⟩
  rw [h1 z₀ h0, h2, zero_mul]

/-- on an open set, `IsSol` at each point is: holomorphic on `U`, and the two equations hold at each point of `U` -/
theorem sol_iff (hU : IsOpen U) {f : (B → ℂ) → ℂ} : (∀ z ∈ U, IsSolm cs χ m f z) ↔ AnalyticOnNhd ℂ f U ∧ ∀ z ∈ U,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1)) else 0) ∧
    fderiv ℂ f z z = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z :=
  ⟨fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2.self_of_nhds⟩, fun h z hz => ⟨h.1 z hz, by filter_upwards [hU.mem_nhds hz] with y hy using h.2 y hy⟩⟩

theorem frame_inv (hM : IsIrreducible M) (hU : IsOpen U) (hc : Convex ℝ U) (hm : NoMirror cs U) (p : Module.Basis B ℂ (Sol cs χ m U)) {z : B → ℂ} (hz : z ∈ U) :
    (fderiv ℂ (fun y i => (p i).1 y) z).IsInvertible := by
  have h1 : Function.Injective (fderiv ℂ (fun y i => (p i).1 y) z) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 : ∀ i, fderiv ℂ (p i).1 z w = 0 := fun i => by
      rw [← fd_coord (G := fun y i => (p i).1 y) (fun i => ((p i).2.1 z hz).1.differentiableAt) w i, hw]; rfl
    have h3 : ∀ f : Sol cs χ m U, fderiv ℂ f.1 z w = 0 := fun f => by
      have h4 := congrArg (gradL cs χ m hz) (p.sum_repr f)
      rw [map_sum] at h4
      have h5 : fderiv ℂ f.1 z = ∑ i, gradL cs χ m hz (p.repr f i • p i) := h4.symm
      rw [h5, sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      show p.repr f i * fderiv ℂ (p i).1 z w = 0
      rw [h2, mul_zero]
    funext i
    obtain ⟨f, hf⟩ := (gradL_bij cs χ m hM hU hc hm hz).2 (ContinuousLinearMap.proj i)
    have h6 : fderiv ℂ f.1 z = ContinuousLinearMap.proj i := hf
    have h7 := h3 f
    rw [h6] at h7
    exact h7
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℂ (fun y i => (p i).1 y) z).toLinearMap h1).toContinuousLinearEquiv
  exact ⟨e, ContinuousLinearMap.ext fun w => rfl⟩

end Dt

theorem unitProof_SOLM : UNIT_SOLM := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨one_iff cs χ, fun m U hU hc hne hm => ?_⟩
  refine ⟨Sol cs χ m U, rfl, finrank_Sol cs χ m hM hU hc hm hne, fun z₀ h0 => ⟨⟨?_, ?_, ?_⟩, ⟨fun f _ => Set.mem_univ _, ?_, ?_⟩, fun f hf h => Sol_zero cs χ m hc hm h0 hf h⟩,
    fun p => det_basis cs χ m hU hc hne hm p.linearIndependent⟩
  · exact fun f hf => ⟨f, hf.1 z₀ h0, rfl⟩
  · intro f hf g hg h
    obtain ⟨F, h1, h2⟩ := germ_ex cs χ m hM hU hc hm h0 (hg.1 z₀ h0)
    exact (h2 f ⟨hf, Germ.coe_eq.1 h⟩).trans (h2 g ⟨hg, EventuallyEq.rfl⟩).symm
  · rintro g ⟨f, hf, rfl⟩
    obtain ⟨F, h1, h2⟩ := germ_ex cs χ m hM hU hc hm h0 hf
    exact ⟨F, h1.1, Germ.coe_eq.2 h1.2⟩
  · intro f hf g hg h
    exact congrArg Subtype.val ((gradL_bij cs χ m hM hU hc hm h0).1 (a₁ := ⟨f, hf⟩) (a₂ := ⟨g, hg⟩) h)
  · intro φ _
    obtain ⟨F, h1⟩ := (gradL_bij cs χ m hM hU hc hm h0).2 φ
    exact ⟨F.1, F.2, h1⟩

end SOLM
