/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LocOfDeriv
public import Library.MilnorTools.GrpCancelInv
public import Library.MilnorTools.SignFan
public import Library.MilnorTools.ForkAltProdZero
public import Library.ParkingComplex.Step74.Main
public import Library.ParkingComplex.Step74.Act
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step1.Glue
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step11.Iso
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step78.Main
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.PureMinusOne
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step53.PresApi
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step32.Main
public import Library.ParkingComplex.Step78.PointedGlue

@[expose] public section

/-!
# Solutions near a regular point, scalings of the orbit space, and the projection as a homeomorphism

HAND PROOF. (1) Definitions: the linear forms `pr M u`, the local solutions `IsSol` of the system `d_ξ d_η f = ∑ ((u, ξ)(u, η)/(u, z)) d_u f`, `d_z f = ((h+2)/2) f`, and the orbit space of the regular points. A root form does not vanish at a regular point (`pr_ne`), and the regular set is open.
(2) `sol_zero`: a solution whose gradient at a regular point `z₀` is `0` is `0` near `z₀`. Along the segment from `z₀` to `z`, the gradient satisfies a linear differential inequality `‖y'‖ ≤ K ‖y‖`, because the denominators are bounded away from `0` near `z₀`. So `y = 0` by the lemma of Gronwall, and `f` is `0` by the second equation, as `h + 2 ≠ 0`.
(3) `sol_span`: let `G_1, …, G_n` be solutions with an invertible derivative at `z₀`. For a solution `f`, choose `c` such that `f - ∑ c_i G_i` has the gradient `0` at `z₀`. This is a solution (`sol_comb`), so by (2) it is `0`.
(4) Multiplication by `e^s` commutes with `W` and keeps the regular points, so it acts continuously on the orbit space (`mo`, `mo_cont`); the projection onto the orbit space is an open quotient map.
(5) `PP_homeo`: the projection `PP` is a quotient map (it is closed, continuous and onto, by `main_top`, followed by homeomorphisms). The regular points are the preimage of the open set `S`, and two regular points have the same image exactly when they are in one orbit (`PP_fibre`). So the induced map from the orbit space to `S` is a bijective quotient map, which is a homeomorphism.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLFOLDOPP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The linear form `z ↦ (u, z)` on `V_ℂ` for a real vector `u`; `z` has its coordinates in the basis of the simple roots, and `( , )` is the complex bilinear extension of the reflection form (the roots have length 1). -/
noncomputable def pr (M : CoxeterMatrix B) (u : B →₀ ℝ) : (B → ℂ) →L[ℂ] ℂ :=
  ∑ i, ((F16.CoxeterMatrix.geometricForm M u (simpleRoot i) : ℝ) : ℂ) • ContinuousLinearMap.proj i

/-- A real vector as a point of `V_ℂ`. -/
noncomputable def cv (u : B →₀ ℝ) : B → ℂ := fun i => (u i : ℂ)

/-- A point of `V_ℂ`, given as a pair (real part, imaginary part), as a complex coordinate vector. -/
noncomputable def vc (cs : CoxeterSystem M W) (e : VC cs) : B → ℂ := cx e.1 e.2

def IsSol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1) else 0) ∧
    fderiv ℂ f z z = (((χ.order : ℂ) + 2) / 2) * f z

/-- The orbit space `V_ℂ^reg / W`. -/
abbrev Orb (cs : CoxeterSystem M W) : Type := MulAction.orbitRel.Quotient W (Reg cs)

/-- The orbit of a regular point. -/
noncomputable def oc (cs : CoxeterSystem M W) (e : Reg cs) : Orb cs := Quotient.mk'' e

def IsPer (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Φ : Orb cs ≃ₜ CS χ) : Prop :=
  ∀ (e : Reg cs) (α : CLHALF.Idx χ), (Φ (oc cs e)).1 ∈ Ut χ α → ∃ G : (B → ℂ) → B → ℂ,
    (∀ᶠ e' in 𝓝 e, wm χ α (Φ (oc cs e')).1 = G (vc cs e'.1)) ∧ (∀ i, IsSol cs χ (fun z => G z i) (vc cs e.1)) ∧ (fderiv ℂ G (vc cs e.1)).IsInvertible ∧
    ∀ f, IsSol cs χ f (vc cs e.1) → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, c i * G z i

def HolForm (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop := ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ

end Def

end CLFOLDOPP

open Topology Filter

namespace CLFOLDOPP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem pr_apply (u : B →₀ ℝ) (z : B → ℂ) : pr M u z = ∑ i, ((F16.CoxeterMatrix.geometricForm M u (simpleRoot i) : ℝ) : ℂ) * z i := by
  simp [pr]

theorem form_sum (u v : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M u v = ∑ i, F16.CoxeterMatrix.geometricForm M u (simpleRoot i) * v i := by
  have h : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
    ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem pr_vc (u : B →₀ ℝ) (v : (B →₀ ℝ) × (B →₀ ℝ)) :
    pr M u (vc cs (toVC cs v)) = ((F16.CoxeterMatrix.geometricForm M u v.1 : ℝ) : ℂ) + ((F16.CoxeterMatrix.geometricForm M u v.2 : ℝ) : ℂ) * Complex.I := by
  rw [pr_apply, form_sum u v.1, form_sum u v.2]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ * ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I) = _
  ring

/-- the coordinates as a homeomorphism -/
noncomputable def vcH : VC cs ≃ₜ (B → ℂ) := (cxH : (B → ℝ) × (B → ℝ) ≃ₜ (B → ℂ))

theorem vcH_apply (e : VC cs) : vcH cs e = vc cs e := rfl

/-- a root form does not vanish at a regular point -/
theorem pr_ne {u : B →₀ ℝ} (hu : u ∈ roots cs) {e : VC cs} (he : e ∈ Reg cs) : pr M u (vc cs e) ≠ 0 := by
  obtain ⟨g, i, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [pr_vc]
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have key : ∀ y : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (σ g (simpleRoot i)) y = 0 → σ (g * cs.simple i * g⁻¹) y = y := fun y hy => by
    have h3 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (σ g⁻¹ y) = 0 := by
      rw [← hy, ← F16.Glue.geometricForm_geometricRepresentation cs g (simpleRoot i) (σ g⁻¹ y), ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
    have h4 : σ (cs.simple i) (σ g⁻¹ y) = σ g⁻¹ y := by
      rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, h3]; simp
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h4, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
  refine he (g * cs.simple i * g⁻¹) ((cs.isReflection_simple i).conj g) ?_
  rw [smul_toVC]
  congr 1
  exact Prod.ext (key _ h1) (key _ h2)

theorem isOpen_reg : IsOpen (Reg cs) := by
  have h : Reg cs = ⋂ t : W, {e | cs.IsReflection t → t • e ≠ e} := by ext e; simp [Reg]
  rw [h]
  refine isOpen_iInter_of_finite fun t => ?_
  by_cases ht : cs.IsReflection t
  · have : {e : VC cs | cs.IsReflection t → t • e ≠ e} = {e | t • e ≠ e} := by ext e; simp [ht]
    rw [this]
    exact isOpen_ne_fun (cont_smul cs t) continuous_id
  · have : {e : VC cs | cs.IsReflection t → t • e ≠ e} = Set.univ := by ext e; simp [ht]
    rw [this]; exact isOpen_univ

theorem fd_expand (f : (B → ℂ) → ℂ) (z w : B → ℂ) : fderiv ℂ f z w = ∑ k, w k * fderiv ℂ f z (Pi.single k 1) := by
  have h : w = ∑ k, w k • (Pi.single k 1 : B → ℂ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem sol_zero {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f z₀) (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z₀ ≠ 0) (h0 : fderiv ℂ f z₀ = 0) :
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
  let K : ℝ := ∑ i : B, ∑ u : Lbl cs, ‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖y' t‖ ≤ K * ‖y t‖ + 0 := fun t ht => by
    have hsum0 : ∀ i : B, 0 ≤ ∑ u : Lbl cs, ‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖ := fun i =>
      Finset.sum_nonneg fun u _ => by positivity
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hsum0 i
    rw [add_zero, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := ((hball _ (hγ t ht)).2.2).1 v (Pi.single i 1)
    show ‖fderiv ℂ (fun w => fderiv ℂ f w (Pi.single i 1)) (γ t) v‖ ≤ _
    rw [h1]
    have h2 : ∀ u : Lbl cs, ‖(if IsNonneg u.1 then pr M u.1 v * pr M u.1 (Pi.single i 1) / pr M u.1 (γ t) * fderiv ℂ f (γ t) (cv u.1) else 0)‖ ≤
        (‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖) * ‖y t‖ := fun u => by
      by_cases hu : IsNonneg u.1
      · rw [if_pos hu, norm_mul, norm_div, norm_mul, div_eq_mul_inv, mul_assoc (_ * _ * _) _ ‖y t‖]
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
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i : B => ∑ u : Lbl cs, ‖pr M u.1 v‖ * ‖pr M u.1 (Pi.single i 1)‖ * (‖pr M u.1 z₀‖ / 2)⁻¹ * ∑ k, ‖cv u.1 k‖) (fun i _ => hsum0 i) (Finset.mem_univ i)) (norm_nonneg _)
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
  have h6 : ((χ.order : ℂ) + 2) / 2 ≠ 0 := by
    have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (χ.order + 1))
    exact div_ne_zero this two_ne_zero
  exact (mul_eq_zero.1 h5.symm).resolve_left h6

/-- a linear combination of solutions is a solution -/
theorem sol_comb {f : (B → ℂ) → ℂ} {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f z₀) (hG : ∀ i, IsSol cs χ (fun z => G z i) z₀) (c : B → ℂ) :
    IsSol cs χ (fun z => f z - ∑ i, c i * G z i) z₀ ∧ ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f z - ∑ i, c i * G z i) z = fderiv ℂ f z - ∑ i, c i • fderiv ℂ (fun z => G z i) z := by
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
    · simp only [if_pos hu]; rw [mul_sub, Finset.mul_sum]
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

/-- the derivative of a map to `B → ℂ`, by coordinates -/
theorem fd_coord {A : Type} [Fintype A] {G : (A → ℂ) → B → ℂ} {z : A → ℂ} (hG : ∀ i, DifferentiableAt ℂ (fun z => G z i) z) (w : A → ℂ) (i : B) :
    fderiv ℂ G z w i = fderiv ℂ (fun z => G z i) z w := by
  have h1 : HasFDerivAt G (ContinuousLinearMap.pi fun i => fderiv ℂ (fun z => G z i) z) z := hasFDerivAt_pi.2 fun i => (hG i).hasFDerivAt
  rw [h1.fderiv]; rfl

/-- **the solutions near a regular point are the combinations of `|B|` solutions with independent gradients** -/
theorem sol_span {f : (B → ℂ) → ℂ} {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z₀ ≠ 0) (hf : IsSol cs χ f z₀) (hG : ∀ i, IsSol cs χ (fun z => G z i) z₀)
    (hinv : (fderiv ℂ G z₀).IsInvertible) : ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * G z i := by
  obtain ⟨E, hE⟩ := hinv
  let c : B → ℂ := fun i => fderiv ℂ f z₀ (E.symm (Pi.single i 1))
  obtain ⟨h1, h2⟩ := sol_comb cs χ hf hG c
  refine ⟨c, (sol_zero cs χ h1 hz ?_).mono fun z h => sub_eq_zero.1 h⟩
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

end Gen

end CLFOLDOPP

open Topology Filter

namespace CLFOLDOPP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset

section Flow

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- multiplication by `e^s` on `V_ℂ` -/
noncomputable def mv (s : ℂ) (e : VC cs) : VC cs := Real.exp s.re • zc cs s.im e

theorem vc_mv (s : ℂ) (e : VC cs) : vc cs (mv cs s e) = Complex.exp s • vc cs e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  funext i
  have h1 : mv cs s (toVC cs v) = toVC cs (Real.exp s.re • ROTCM.rotL B s.im v) := by
    unfold mv zc; rw [LinearEquiv.symm_apply_apply, map_smul]
  rw [h1, ROTCM.rotL_apply, Complex.exp_eq_exp_re_mul_sin_add_cos]
  show ((Real.exp s.re * (_ : ℝ) : ℝ) : ℂ) + ((Real.exp s.re * (_ : ℝ) : ℝ) : ℂ) * Complex.I = _ * ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I)
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(Complex.exp (s.re : ℂ)) * Complex.sin (s.im : ℂ) * (v.2 i : ℂ)) * Complex.I_mul_I

theorem mv_smul (g : W) (s : ℂ) (e : VC cs) : g • mv cs s e = mv cs s (g • e) := by
  unfold mv
  rw [CLCHART.smul_eq, map_smul, ← CLCHART.smul_eq, smul_zc]

theorem vc_inj {e e' : VC cs} (h : vc cs e = vc cs e') : e = e' := (vcH cs).injective h

theorem mv_inj {s : ℂ} {e e' : VC cs} (h : mv cs s e = mv cs s e') : e = e' := vc_inj cs (by
  have h1 := congrArg (vc cs) h
  rw [vc_mv, vc_mv] at h1
  exact smul_right_injective _ (Complex.exp_ne_zero s) h1)

theorem reg_mv {s : ℂ} {e : VC cs} (h : e ∈ Reg cs) : mv cs s e ∈ Reg cs := fun t ht he =>
  h t ht (mv_inj cs (by rw [← mv_smul, he]))

theorem mv_zero (e : VC cs) : mv cs 0 e = e := vc_inj cs (by rw [vc_mv]; simp)

theorem mv_add (s t : ℂ) (e : VC cs) : mv cs (s + t) e = mv cs s (mv cs t e) := vc_inj cs (by
  rw [vc_mv, vc_mv, vc_mv, Complex.exp_add, mul_smul])

theorem mv_cont : Continuous fun z : ℂ × VC cs => mv cs z.1 z.2 := by
  have h : (fun z : ℂ × VC cs => mv cs z.1 z.2) = fun z => (vcH cs).symm (Complex.exp z.1 • vcH cs z.2) := by
    funext z
    rw [Homeomorph.eq_symm_apply]
    exact vc_mv cs z.1 z.2
  rw [h]
  exact (vcH cs).symm.continuous.comp ((Complex.continuous_exp.comp continuous_fst).smul ((vcH cs).continuous.comp continuous_snd))

/-- multiplication by `e^s` on the orbit space -/
noncomputable def mo (s : ℂ) : Orb cs → Orb cs := Quotient.map' (fun e : Reg cs => ⟨mv cs s e.1, reg_mv cs e.2⟩) fun a b h => by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, Subtype.ext ((mv_smul cs g s b.1).trans (congrArg (mv cs s) (congrArg Subtype.val hg)))⟩

theorem mo_oc (s : ℂ) (e : Reg cs) : mo cs s (oc cs e) = oc cs ⟨mv cs s e.1, reg_mv cs e.2⟩ := rfl

theorem oc_surj (x : Orb cs) : ∃ e, oc cs e = x := Quotient.exists_rep x

theorem oc_eq {e e' : Reg cs} : oc cs e = oc cs e' ↔ ∃ g : W, g • e'.1 = e.1 := by
  unfold oc
  rw [Quotient.eq'']
  constructor
  · rintro ⟨g, hg⟩; exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩

instance : ContinuousConstSMul W (Reg cs) := ⟨fun g => ((cont_smul cs g).comp continuous_subtype_val).subtype_mk _⟩

theorem oc_quot : IsOpenQuotientMap (oc cs) := MulAction.isOpenQuotientMap_quotientMk

theorem oc_cont : Continuous (oc cs) := (oc_quot cs).continuous

theorem mo_cont : Continuous fun z : ℂ × Orb cs => mo cs z.1 z.2 := by
  have h := (IsOpenQuotientMap.id (X := ℂ)).prodMap (oc_quot cs)
  rw [h.isQuotientMap.continuous_iff]
  refine (oc_cont cs).comp ?_
  exact ((mv_cont cs).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable (Φ : Orb cs ≃ₜ CS χ)

theorem hh : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (χ.order + 1))

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p)

include hω hk hp in
/-- the projection as a homeomorphism of the orbit space of the regular points to `S` -/
theorem PP_homeo : ∃ Ψ : Orb cs ≃ₜ CS χ, ∀ e : Reg cs, (Ψ (oc cs e)).1 = PP cs χ hM p e.1 := by
  have hq0 : Topology.IsQuotientMap (PP cs χ hM p) := by
    obtain ⟨h1, h2, h3⟩ := main_top cs χ hM hω hk hp
    have h4 : Topology.IsQuotientMap p := h2.isClosedMap.isQuotientMap h1 h3
    exact ((hq cs χ hM (lists_O cs χ)).symm.prodCongr (hq cs χ hM (lists_O cs χ)).symm).isQuotientMap.comp h4
  have hopen : IsOpen (CS χ) := by
    have h : CS χ = ⋃ α, Ut χ α := by ext z; rw [CS_iff cs χ hM, Set.mem_iUnion]
    rw [h]; exact isOpen_iUnion fun α => Ut_open cs χ α
  have hpre : PP cs χ hM p ⁻¹' CS χ = Reg cs := by ext e; exact PP_reg cs χ hM hω hk hp e
  have h5 : Topology.IsQuotientMap ((CS χ).restrictPreimage (PP cs χ hM p)) := hq0.restrictPreimage_isOpen hopen
  let f0 : Reg cs → CS χ := fun e => ⟨PP cs χ hM p e.1, (PP_reg cs χ hM hω hk hp e.1).2 e.2⟩
  have hf0 : Topology.IsQuotientMap f0 := by
    have h6 : f0 = (CS χ).restrictPreimage (PP cs χ hM p) ∘ Homeomorph.setCongr hpre.symm := rfl
    rw [h6]
    exact h5.comp (Homeomorph.setCongr hpre.symm).isQuotientMap
  have hrel : ∀ a b : Reg cs, f0 a = f0 b ↔ oc cs a = oc cs b := fun a b => by
    rw [oc_eq, ← PP_fibre cs χ hM hω hk hp]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let F0 : Orb cs → CS χ := Quotient.lift f0 fun a b h => (hrel a b).2 (Quotient.sound h)
  have hF0 : ∀ e, F0 (oc cs e) = f0 e := fun e => rfl
  have hinj : Function.Injective F0 := fun x y h => by
    obtain ⟨a, rfl⟩ := oc_surj cs x
    obtain ⟨b, rfl⟩ := oc_surj cs y
    exact (hrel a b).1 h
  have hquot : Topology.IsQuotientMap F0 := Topology.IsQuotientMap.of_comp (oc_cont cs) ((oc_quot cs).isQuotientMap.continuous_iff.2 hf0.continuous) hf0
  exact ⟨(Equiv.ofBijective F0 ⟨hinj, hquot.surjective⟩).toHomeomorphOfIsInducing ⟨by
    refine le_antisymm hquot.continuous.le_induced fun U hU => ?_
    exact ⟨F0 '' U, hquot.isOpen_preimage.1 (by rwa [Set.preimage_image_eq _ hinj]), Set.preimage_image_eq _ hinj⟩⟩, fun e => rfl⟩

end Flow

end CLFOLDOPP

open Topology Filter

open Topology Filter

open Topology Filter
