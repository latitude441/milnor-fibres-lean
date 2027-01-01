/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.BetaNorm
public import Library.MilnorTools.HasHeightOfA

@[expose] public section

/-!
# Moving paths: derivative and integral of the moved branch

HAND PROOF. The path moves by `T_y(s) = δ(s) + τ(s)(y - y₀)` with a `C¹` family `τ` of linear forms, and the branch by a factor that is continuous in both variables. (1) `T_pw`, `val_T`: `T_y` is piecewise `C¹` with bounded derivative `T'_y`, so the integral of the branch along `T_y` is the integral with `T'_y` over `[0, 1]`; the finitely many exceptional parameters do not count. (2) `lin_int`: a linear form of finitely many integrable functions can be taken out of the integral. (3) At `y₀` the path and the branch are the given ones, and both are continuous in `(s, y)`. (4) `regA_open`, `regS_open`: the regular points are a finite intersection of sets
`{z_k ≠ z_j}`, or `{z_k ≠ ± z_j}`, so they are open. The file also fixes the notions `Moves` (a path that moves continuously), `IsFlatFn` (a flat function with its gradient) and `EndSpeed`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1I

open Complex Set MeasureTheory Filter Topology

open scoped Interval

open PLZ1 (IsPath val phi pole)

section gen

variable {ι : Type*} [Fintype ι] {e : ι → ℤ} {y₀ : ι → ℂ} {δ g : ℝ → ℂ} {τ τ' : ℝ → ((ι → ℂ) →L[ℂ] ℂ)} {κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)} {r : ℝ}

/-- the integral of `1/(p - y_ν)` times the branch -/
noncomputable def VV (e : ι → ℤ) (y₀ : ι → ℂ) (δ g : ℝ → ℂ) (τ' : ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (ν : ι) (y : ι → ℂ) : ℂ :=
  ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s

theorem lin_int (H : Mv e y₀ δ g τ τ' κ) (hN : Near y₀ κ r) {y : ι → ℂ} (hy : y ∈ Metric.closedBall y₀ r) (E : (ι → ℂ) →ₗ[ℂ] ℂ) :
    ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * E (fun μ => vv e y₀ δ g κ μ y s) = E fun μ => VV e y₀ δ g τ' κ μ y := by
  classical
  have hz : WG (G := ℂ) fun _ => 0 := (Good.of_cont continuousOn_const).w
  have i2 : ∀ ν, IntervalIntegrable (fun s => T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s) volume 0 1 := fun ν => by simpa using T'_int H (vv_good H hN hy ν) hz y
  rw [LinearMap.pi_apply_eq_sum_univ E]
  simp only [LinearMap.pi_apply_eq_sum_univ E (fun μ => vv e y₀ δ g κ μ y _), smul_eq_mul, VV]
  have : ∀ s, T' y₀ δ τ' y s * ∑ i, vv e y₀ δ g κ i y s * E (fun j => if i = j then 1 else 0) = ∑ i, E (fun j => if i = j then 1 else 0) * (T' y₀ δ τ' y s * vv e y₀ δ g κ i y s) := fun s => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [intervalIntegral.integral_congr fun s _ => this s, intervalIntegral.integral_finsetSum fun i _ => (i2 i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_comm]

theorem T_pw (P : PD e y₀ δ g) (hτ : ContDiff ℝ 1 τ) (hd : ∀ s, HasDerivAt τ (τ' s) s) (hc : Continuous τ') (y : ι → ℂ) :
    ∃ (F : Finset ℝ) (C : ℝ), ∀ s ∈ Ioo (0:ℝ) 1, s ∉ F → ContDiffAt ℝ 1 (T y₀ δ τ y) s ∧ ‖deriv (T y₀ δ τ y) s‖ ≤ C ∧ deriv (T y₀ δ τ y) s = T' y₀ δ τ' y s := by
  obtain ⟨F, C, hF⟩ := P.pw
  obtain ⟨-, D, hD⟩ := Good.of_cont (f := fun s => τ' s (y - y₀)) (hc.clm_apply continuous_const).continuousOn
  refine ⟨F, C + D, fun s hs hsF => ?_⟩
  obtain ⟨h1, h2⟩ := hF s hs hsF
  have h3 : HasDerivAt (T y₀ δ τ y) (T' y₀ δ τ' y s) s := (h1.differentiableAt one_ne_zero).hasDerivAt.add (app_der (hd s) _)
  refine ⟨h1.add ?_, ?_, h3.deriv⟩
  · exact ((((ContinuousLinearMap.apply ℂ ℂ (y - y₀)).restrictScalars ℝ).contDiff.comp hτ)).contDiffAt
  · rw [h3.deriv]; exact (norm_add_le _ _).trans (add_le_add h2 (hD s hs))

theorem val_T (P : PD e y₀ δ g) (hτ : ContDiff ℝ 1 τ) (hd : ∀ s, HasDerivAt τ (τ' s) s) (hc : Continuous τ') (y : ι → ℂ) :
    val (T y₀ δ τ y) (gy e y₀ g κ y) 0 1 = ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * gy e y₀ g κ y s := by
  obtain ⟨F, C, hF⟩ := T_pw P hτ hd hc y
  refine intervalIntegral.integral_congr_ae ?_
  have h0 : ∀ᵐ s : ℝ, s ∉ (F : Set ℝ) := (F.countable_toSet).ae_notMem _
  have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0, h1] with s h0 h1 h2
  rw [uIoc_of_le zero_le_one] at h2
  rw [(hF s ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩ (by simpa using h0)).2.2, mul_comm]

theorem at_y₀ (s : ℝ) : T y₀ δ τ y₀ s = δ s ∧ gy e y₀ g κ y₀ s = g s := by
  constructor
  · simp [T]
  · simp [gy, Pi, ro]

theorem T_joint (H : Mv e y₀ δ g τ τ' κ) (U : Set (ι → ℂ)) : ContinuousOn (fun q : ℝ × (ι → ℂ) => T y₀ δ τ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U) := by
  have h1 : Continuous τ := continuous_iff_continuousAt.2 fun s => (H.τd s).continuousAt
  exact (H.cont.comp (t := Icc (0:ℝ) 1) continuousOn_fst fun q (hq : q ∈ Icc (0:ℝ) 1 ×ˢ U) => hq.1).add ((h1.comp continuous_fst).clm_apply (continuous_snd.sub continuous_const)).continuousOn

theorem gy_joint (H : Mv e y₀ δ g τ τ' κ) (hN : Near y₀ κ r) : ContinuousOn (fun q : ℝ × (ι → ℂ) => gy e y₀ g κ q.2 q.1) (Bx y₀ r) :=
  (H.gcont.comp (t := Icc (0:ℝ) 1) continuousOn_fst fun q (hq : q ∈ Bx y₀ r) => hq.1).mul (Pi_joint H hN)

end gen

/-- `(Δ x, G x)`, `x ∈ U`, is a path that moves continuously with `x`, with a branch of the square root of `φ_x` along it that moves
continuously, and it is `(δ, g)` at `x₀`. -/
structure Moves {n : ℕ} (φ : (Fin n → ℂ) → ℂ → ℂ) (Pole : Set ℂ) (U : Set (Fin n → ℂ)) (x₀ : Fin n → ℂ) (δ g : ℝ → ℂ) (Δ G : (Fin n → ℂ) → ℝ → ℂ) : Prop where
  start : Δ x₀ = δ ∧ G x₀ = g
  Δc : ContinuousOn (fun q : ℝ × (Fin n → ℂ) => Δ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)
  Gc : ContinuousOn (fun q : ℝ × (Fin n → ℂ) => G q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)
  path : ∀ x ∈ U, IsPath (φ x) Pole (Δ x) (G x) 0 1

/-- `F` is a flat function on `U` of the system `dw = Ω w` with the degree `k`: `dF = ⟨w, dx⟩` and `F = ⟨x, w⟩ / k` for a solution `w`. -/
def IsFlatFn {n : ℕ} (Sys : ((Fin n → ℂ) → (Fin n → ℂ)) → Set (Fin n → ℂ) → Prop) (k : ℂ) (F : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) : Prop :=
  ∃ w : (Fin n → ℂ) → (Fin n → ℂ), Sys w U ∧ (∀ x ∈ U, ∃ L : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt F L x ∧ ∀ ξ, L ξ = ∑ k, w x k * ξ k) ∧
    ∀ x ∈ U, F x = (∑ k, x k * w x k) / k

/-- the speed condition at the ends, for the level `1` only -/
def EndSpeed (m : ℕ) (δ : ℝ → ℂ) (p q : ℂ) : Prop :=
  m = 1 → ∃ c > 0, ∀ s ∈ Ioo (0:ℝ) 1, c * (s * (1 - s)) ≤ ‖δ s - p‖ ∧ c * (s * (1 - s)) ≤ ‖δ s - q‖

/-- `P_x(t)^m` -/
noncomputable def PA (N m : ℕ) (x : Fin N → ℂ) (t : ℂ) : ℂ := (∏ k, (t - x k)) ^ m

theorem regA_open (n : ℕ) : IsOpen (ANPOS.RegA n) := by
  have : ANPOS.RegA n = ⋂ j, ⋂ k, {z : Fin n → ℂ | j ≠ k → z k - z j ≠ 0} := by ext z; simp [ANPOS.RegA]
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ?_
  by_cases h : j = k
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_imp_iff]
    exact isOpen_ne_fun (by fun_prop) continuous_const

theorem regS_open (n : ℕ) : IsOpen (DNPOS.RegS n) := by
  have : DNPOS.RegS n = ⋂ j, ⋂ k, {z : Fin n → ℂ | j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0} := by ext z; simp [DNPOS.RegS]
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ?_
  by_cases h : j = k
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_imp_iff]
    exact (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)

end PLZ1I
