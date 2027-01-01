/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RegAOpen

@[expose] public section

/-!
# The integrals of `√(P_x^m)` between zeros are flat functions, type `A`

HAND PROOF. Let `x₀` have different coordinates, and let `δ` be a path from `x₀_i` to `x₀_j` with a branch `g` of the root of `P_x(t)^m = ∏ (t - x_k)^m`. Move the path with `x`: `Δ_x = δ + τ(s)(x - x₀)`, where `τ` is a `C¹` family of linear forms that is the coordinate `i` at the start and the coordinate `j` at the end (`mk_path`); then the ends stay zeros, and near `x₀` the path meets no other zero. The branch moves continuously with `x`. The integral `F(x) = ∫ g_x dΔ_x` has the derivative that one gets by
differentiation under the integral sign: `∂_k F = -(m/2) ∫ g/(p - x_k) dp` (`F_deriv`). The end terms are 0, for `m = 1` by the condition on the speed at the ends. The functions `w_k = ∂_k F` solve the system of type `A`: this is the identity of partial fractions for `1/((p - x_k)(p - x_l))`, applied under the integral. The sum of the `w_k` is 0, because it is the integral of the derivative of `g`. Homogeneity of degree `1 + mN/2` gives `F = ∑ x_k w_k / (1 + mN/2)`.

FIDELITY. The file is a support file for the lemma on the integrals in Section 8 (Lemma 8.3), type `A`. The printed statement is in the folder `MilnorFibres/`. `Moves` and `EndSpeed` make explicit how the path moves with `x`, and that for `m = 1` the path leaves the ends with speed at least linear.
-/

namespace PLZ1I

open Complex Set MeasureTheory Filter Topology

open scoped Interval

open PLZ1 (IsPath val phi pole)

/-- the linear form in the entries of the system of type `A` -/
noncomputable def EA {N : ℕ} (m : ℕ) (z ξ : Fin N → ℂ) (k : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ where
  toFun W := ANPOS.OmA m z ξ W k
  map_add' W W' := by
    unfold ANPOS.OmA; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · simp only [_root_.Pi.add_apply]; ring
  map_smul' c W := by
    unfold ANPOS.OmA; rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · simp only [_root_.Pi.smul_apply, smul_eq_mul]; ring

set_option maxHeartbeats 2000000 in
theorem PL_integrals_A {N m : ℕ} (hm : 1 ≤ m) (x₀ : Fin N → ℂ) (hx : x₀ ∈ ANPOS.RegA N) (δ g : ℝ → ℂ) (hδ : IsPath (PA N m x₀) ∅ δ g 0 1)
    (i j : Fin N) (h0 : δ 0 = x₀ i) (h1 : δ 1 = x₀ j) (sp : EndSpeed m δ (x₀ i) (x₀ j)) :
    ∃ (U : Set (Fin N → ℂ)) (Δ G : (Fin N → ℂ) → ℝ → ℂ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ ANPOS.RegA N ∧ Moves (PA N m) ∅ U x₀ δ g Δ G ∧
      (∀ x ∈ U, Δ x 0 = x i ∧ Δ x 1 = x j) ∧
      IsFlatFn (ANPOS.IsFlA 1 m) (1 + m * N / 2) (fun x => val (Δ x) (G x) 0 1) U ∧
      ∀ x ∈ U, ∀ L : (Fin N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun x => val (Δ x) (G x) 0 1) L x → L (fun _ => 1) = 0 := by
  classical
  have hm0 : m ≠ 0 := by omega
  have inj : ∀ {x : Fin N → ℂ}, x ∈ ANPOS.RegA N → ∀ a ν, ν ≠ a → x ν ≠ x a := fun hx a ν h => sub_ne_zero.1 (hx a ν (Ne.symm h))
  have P : PD (fun _ : Fin N => (m : ℤ)) x₀ δ g := ⟨hδ.cont, hδ.pw, hδ.gcont, fun s hs => by rw [hδ.root s hs, PA, ← Finset.prod_pow]; simp, fun s hs ν h =>
    hδ.free s hs (by rw [PA, Finset.prod_eq_zero (Finset.mem_univ ν) (by rw [h, sub_self]), zero_pow hm0])⟩
  obtain ⟨τ, τ', κ, H, hτ, τ0, τ1⟩ := mk_path P (fun ν => Or.inl (by positivity)) h0 h1 (by exact_mod_cast hm) (by exact_mod_cast hm) (inj hx i) (inj hx j)
    (fun h => sp (by rcases h with h | h <;> exact_mod_cast h))
  obtain ⟨r, hN⟩ := exists_near H
  set e : Fin N → ℤ := fun _ => (m : ℤ) with he
  have hval : (fun x => val (T x₀ δ τ x) (gy e x₀ g κ x) 0 1) = fun x => ∫ s in (0:ℝ)..1, T' x₀ δ τ' x s * gy e x₀ g κ x s := funext fun x => val_T P hτ H.τd H.τ'c x
  have ec : ∀ ν, ((e ν : ℤ) : ℂ) = m := fun ν => by simp [he]
  refine ⟨Metric.ball x₀ r ∩ ANPOS.RegA N, T x₀ δ τ, gy e x₀ g κ, Metric.isOpen_ball.inter (regA_open N), ⟨Metric.mem_ball_self hN.1, hx⟩, inter_subset_right,
    ⟨⟨funext fun s => (at_y₀ (e := e) (g := g) (κ := κ) s).1, funext fun s => (at_y₀ (δ := δ) (τ := τ) s).2⟩, T_joint H _, (gy_joint H hN).mono (prod_mono_right fun x hx => Metric.ball_subset_closedBall hx.1), fun x hx' => ?_⟩, fun x _ => ?_, ?_, ?_⟩
  · have hxc := Metric.ball_subset_closedBall hx'.1
    obtain ⟨F, C, hF⟩ := T_pw P hτ H.τd H.τ'c x
    refine ⟨zero_le_one, T_cont H hN hxc, ⟨F, C, fun s hs hsF => ⟨(hF s hs hsF).1, (hF s hs hsF).2.1⟩⟩, gy_cont H hN hxc, fun s hs => ?_, fun s _ => by simp, fun s hs => ?_⟩
    · rw [gy_sq H hN hxc hs, PA, ← Finset.prod_pow]; simp [he]
    · rw [PA]; exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun ν _ => T_ne H hN hxc hs ν)
  · constructor
    · simp [T, τ0, h0]
    · simp [T, τ1, h1]
  · rw [hval]
    refine ⟨fun x k => -(m / 2 : ℂ) * VV e x₀ δ g τ' κ k x, fun x hx' k => ?_, fun x hx' => ?_, fun x hx' => ?_⟩
    · have hxc := Metric.ball_subset_closedBall hx'.1
      obtain ⟨L, hL, hL'⟩ := V_deriv H hN hx'.1 k
      refine ⟨(-(m / 2 : ℂ)) • L, hL.const_mul _, fun ξ => ?_⟩
      have h2 : ∀ᵐ s : ℝ, s ∈ Ι (0:ℝ) 1 → T' x₀ δ τ' x s * (vv e x₀ δ g κ k x s * ∑ l, (e l / 2 : ℂ) * ((ξ k - ξ l) / (T x₀ δ τ x s - x l))) = T' x₀ δ τ' x s * EA m x ξ k (fun μ => vv e x₀ δ g κ μ x s) := by
        have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
        filter_upwards [h1] with s h1 h2
        rw [uIoc_of_le zero_le_one] at h2
        have hs : s ∈ Ioo (0:ℝ) 1 := ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩
        congr 1
        change _ = ANPOS.OmA m x ξ (fun μ => vv e x₀ δ g κ μ x s) k
        unfold ANPOS.OmA
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ec l]
        by_cases hl : l = k
        · simp [hl]
        · beta_reduce
          rw [if_neg hl, vv_eq H x k (Ioo_subset_Icc_self hs), vv_eq H x l (Ioo_subset_Icc_self hs)]
          have a1 := T_ne H hN hxc hs k
          have a2 := T_ne H hN hxc hs l
          have a3 := hx'.2 l k hl
          field_simp; ring
      rw [ContinuousLinearMap.smul_apply, (hL' ξ).2, intervalIntegral.integral_congr_ae h2, lin_int H hN hxc, smul_eq_mul, one_mul, ← smul_eq_mul, ← map_smul]
      rfl
    · obtain ⟨L, hL, hL'⟩ := F_deriv H hN hx'.1
      refine ⟨L, hL, fun ξ => ?_⟩
      rw [hL', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ec k]; unfold VV; ring
    · have h := euler H hN (Metric.ball_subset_closedBall hx'.1)
      have hk : (1 + (m:ℂ) * N / 2) ≠ 0 := by
        have : (1 + (m:ℂ) * N / 2) = ((1 + (m:ℝ) * N / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact Complex.ofReal_ne_zero.2 (by positivity)
      rw [eq_div_iff hk]
      have e1 : (1 + ∑ ν, (e ν / 2 : ℂ)) = 1 + (m:ℂ) * N / 2 := by simp [ec]; ring
      rw [e1] at h
      rw [mul_comm, h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ec k]; unfold VV; ring
  · intro x hx' L hL
    rw [hval] at hL
    obtain ⟨L', hL', h2⟩ := F_deriv H hN hx'.1
    rw [hL.unique hL', h2]
    have := sum_V H hN (Metric.ball_subset_closedBall hx'.1)
    simp only [mul_one]; rw [this, neg_zero]

end PLZ1I
