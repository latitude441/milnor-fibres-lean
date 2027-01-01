/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RegAOpen

@[expose] public section

/-!
# The integrals of the square root are flat functions: type `D`, between zeros and along loops

HAND PROOF. (1) `phi_prod`: `φ_x(p) = p^(-2m) ∏ (p² - x_k²)^m` is a product of powers of `p - y_ν`, where the `y_ν` are `0`, `x_k`, `-x_k`. So the general theory of moved paths for such products applies, with the linear map `x ↦ y`. (2) `algD`: a computation with partial fractions shows that the integrands of the derivatives give the entries of the system of type `D`. (3) `core_D`: for a moved path with a moved branch, the integral is differentiable near `x₀`, its gradient `w` solves the system by (2), and `F = ⟨x, w⟩ / (1 + m(n-1))` by homogeneity. (4) `PL_integrals_D`: for a path
between two zeros `± x_i`, `± x_j`, `mk_path` gives the moved path with the ends at the moved zeros. (5) `PL_integrals_loop`: for a closed path with a closed branch that avoids `0` and all `± x_k`, the path itself does not need to move; the branch moves and stays closed, and the path still avoids the zeros near `x₀`.

FIDELITY. The file is a support file for the lemma on the integrals in Section 8 (Lemma 8.3), type `D`. The printed statement is in the folder `MilnorFibres/`.
-/

namespace PLZ1I

open Complex Set MeasureTheory Filter Topology

open scoped Interval

open PLZ1 (IsPath val phi pole)

/-- the sign -/
def sg (b : Bool) : ℂ := if b then 1 else -1

/-- the points `0`, `x_k`, `-x_k` -/
noncomputable def YD (n : ℕ) : (Fin n → ℂ) →L[ℂ] (Option (Fin n × Bool) → ℂ) :=
  ContinuousLinearMap.pi fun ν => match ν with
    | none => 0
    | some q => sg q.2 • (ContinuousLinearMap.proj q.1 : (Fin n → ℂ) →L[ℂ] ℂ)

/-- the exponents -/
def eD (n m : ℕ) : Option (Fin n × Bool) → ℤ | none => -(2 * m : ℤ) | some _ => m

theorem YD_none {n : ℕ} (x : Fin n → ℂ) : YD n x none = 0 := rfl

theorem YD_some {n : ℕ} (x : Fin n → ℂ) (q : Fin n × Bool) : YD n x (some q) = sg q.2 * x q.1 := rfl

theorem phi_prod {n : ℕ} (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) : phi m x p = ∏ ν, (p - YD n x ν) ^ (eD n m ν) := by
  rw [PLZ1.phi_eq m x hp, Fintype.prod_option, Fintype.prod_prod_type, YD_none, sub_zero]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_bool, YD_some, YD_some]
  simp only [sg, eD, if_true, zpow_natCast]
  rw [← mul_pow]; congr 1; simp; ring

/-- the linear form in the entries of the system of type `D` -/
noncomputable def ED {n : ℕ} (m : ℕ) (z ξ : Fin n → ℂ) (k : Fin n) : (Option (Fin n × Bool) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := DNPOS.OmD m z ξ (fun l => -(m / 2 : ℂ) * (v (some (l, true)) - v (some (l, false)))) k
  map_add' W W' := by
    unfold DNPOS.OmD; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · simp only [_root_.Pi.add_apply]; ring
  map_smul' c W := by
    unfold DNPOS.OmD; rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · simp only [_root_.Pi.smul_apply, smul_eq_mul]; ring

theorem ED_apply {n : ℕ} (m : ℕ) (z ξ : Fin n → ℂ) (k : Fin n) (v : Option (Fin n × Bool) → ℂ) :
    ED m z ξ k v = DNPOS.OmD m z ξ (fun l => -(m / 2 : ℂ) * (v (some (l, true)) - v (some (l, false)))) k := rfl

set_option maxHeartbeats 2000000 in
theorem algD {n : ℕ} (m : ℕ) (x ξ : Fin n → ℂ) (hx : x ∈ DNPOS.RegS n) (p G : ℂ) (h : ∀ ν, p - YD n x ν ≠ 0) (k : Fin n) :
    -(m / 2 : ℂ) * (G / (p - YD n x (some (k, true))) * ∑ ν, (eD n m ν / 2 : ℂ) * ((YD n ξ (some (k, true)) - YD n ξ ν) / (p - YD n x ν)) -
      G / (p - YD n x (some (k, false))) * ∑ ν, (eD n m ν / 2 : ℂ) * ((YD n ξ (some (k, false)) - YD n ξ ν) / (p - YD n x ν))) =
    ED m x ξ k fun ν => G / (p - YD n x ν) := by
  have h0 : p ≠ 0 := by simpa [YD_none] using h none
  have hp : ∀ l, p - x l ≠ 0 := fun l => by simpa [YD_some, sg] using h (some (l, true))
  have hq : ∀ l, p + x l ≠ 0 := fun l => by simpa [YD_some, sg] using h (some (l, false))
  rw [ED_apply]
  unfold DNPOS.OmD
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, YD_some, YD_none, sg, eD, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, sub_neg_eq_add, sub_zero, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  set t : Fin n → ℂ := fun l => -(m / 2 : ℂ) * (G / (p - x k) * ((m / 2 : ℂ) * ((ξ k - ξ l) / (p - x l)) + (m / 2 : ℂ) * ((ξ k + ξ l) / (p + x l))) -
    G / (p + x k) * ((m / 2 : ℂ) * ((-ξ k - ξ l) / (p - x l)) + (m / 2 : ℂ) * ((-ξ k + ξ l) / (p + x l)))) with ht
  have key : ∀ l, (if l = k then (0:ℂ) else (m / 2 : ℂ) * ((ξ k - ξ l) / (x k - x l) * (-(m / 2 : ℂ) * (G / (p - x k) - G / (p + x k)) - -(m / 2 : ℂ) * (G / (p - x l) - G / (p + x l))) +
      (ξ k + ξ l) / (x k + x l) * (-(m / 2 : ℂ) * (G / (p - x k) - G / (p + x k)) + -(m / 2 : ℂ) * (G / (p - x l) - G / (p + x l))))) = t l - if l = k then t k else 0 := fun l => by
    by_cases hl : l = k
    · subst hl; simp
    · rw [if_neg hl, if_neg hl, sub_zero, ht]
      obtain ⟨a1, a2⟩ := hx l k hl
      have := hp k; have := hq k; have := hp l; have := hq l
      field_simp; ring
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
  have e1 : ∑ l, t l = -(m / 2 : ℂ) * (G / (p - x k) * ∑ l, ((m / 2 : ℂ) * ((ξ k - ξ l) / (p - x l)) + (m / 2 : ℂ) * ((ξ k + ξ l) / (p + x l))) -
    G / (p + x k) * ∑ l, ((m / 2 : ℂ) * ((-ξ k - ξ l) / (p - x l)) + (m / 2 : ℂ) * ((-ξ k + ξ l) / (p + x l)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e1]
  have e2 : t k = -(m / 2 : ℂ) * (G / (p - x k) * (m * ξ k / (p + x k)) + G / (p + x k) * (m * ξ k / (p - x k))) := by
    rw [ht]; have := hp k; have := hq k; field_simp; ring
  rw [e2]
  have := hp k; have := hq k
  generalize (∑ l, ((m / 2 : ℂ) * ((ξ k - ξ l) / (p - x l)) + (m / 2 : ℂ) * ((ξ k + ξ l) / (p + x l)))) = S1
  generalize (∑ l, ((m / 2 : ℂ) * ((-ξ k - ξ l) / (p - x l)) + (m / 2 : ℂ) * ((-ξ k + ξ l) / (p + x l)))) = S2
  field_simp; ring

set_option maxHeartbeats 2000000 in
theorem core_D {n m : ℕ} (hn : 1 ≤ n) (x₀ : Fin n → ℂ) (hx : x₀ ∈ DNPOS.RegS n) {δ g : ℝ → ℂ} (hδ : IsPath (phi m x₀) {0} δ g 0 1)
    {τ τ' : ℝ → ((Option (Fin n × Bool) → ℂ) →L[ℂ] ℂ)} {κ : Option (Fin n × Bool) → ℝ → ((Option (Fin n × Bool) → ℂ) →L[ℂ] ℂ)}
    (P : PD (eD n m) (YD n x₀) δ g) (H : Mv (eD n m) (YD n x₀) δ g τ τ' κ) (hτ : ContDiff ℝ 1 τ) :
    ∃ (U : Set (Fin n → ℂ)) (G : (Fin n → ℂ) → ℝ → ℂ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ DNPOS.RegS n ∧ Moves (phi m) {0} U x₀ δ g (fun x => T (YD n x₀) δ τ (YD n x)) G ∧
      (g 0 = g 1 → τ 0 = τ 1 → (∀ ν, κ ν 0 = κ ν 1) → ∀ x, G x 0 = G x 1) ∧
      (∀ x ∈ U, ∀ s ∈ Icc (0:ℝ) 1, (∀ ν, δ s ≠ YD n x₀ ν) → ∀ ν, T (YD n x₀) δ τ (YD n x) s ≠ YD n x ν) ∧
      IsFlatFn (DNPOS.IsFl 1 m) (1 + m * (n - 1)) (fun x => val (T (YD n x₀) δ τ (YD n x)) (G x) 0 1) U := by
  classical
  obtain ⟨r, hN⟩ := exists_near H
  set e := eD n m with he
  set y₀ := YD n x₀ with hy₀
  have hval : (fun x : Fin n → ℂ => val (T y₀ δ τ (YD n x)) (gy e y₀ g κ (YD n x)) 0 1) = (fun y => ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * gy e y₀ g κ y s) ∘ YD n := funext fun x => val_T P hτ H.τd H.τ'c _
  have hUo : IsOpen (YD n ⁻¹' Metric.ball y₀ r) := Metric.isOpen_ball.preimage (YD n).continuous
  have nz : ∀ x ∈ YD n ⁻¹' Metric.ball y₀ r, ∀ s ∈ Icc (0:ℝ) 1, T y₀ δ τ (YD n x) s ≠ 0 := fun x hx' s hs h => by
    have h1 := T_sub H (YD n x) none hs
    rw [YD_none, sub_zero, h, hy₀, YD_none, sub_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact hδ.pole s hs h2
    · exact (ro_slit hN (Metric.ball_subset_closedBall hx') none hs).2 h2
  have es : ∀ q, ((e (some q) : ℤ) : ℂ) = m := fun q => by simp [he, eD]
  refine ⟨YD n ⁻¹' Metric.ball y₀ r ∩ DNPOS.RegS n, fun x => gy e y₀ g κ (YD n x), hUo.inter (regS_open n), ⟨Metric.mem_ball_self hN.1, hx⟩, inter_subset_right,
    ⟨⟨funext fun s => (at_y₀ (e := e) (g := g) (κ := κ) s).1, funext fun s => (at_y₀ (δ := δ) (τ := τ) s).2⟩, ?_, ?_, fun x hx' => ?_⟩, fun h1 h2 h3 x => ?_, fun x hx' s hs h ν => ?_, ?_⟩
  · exact (T_joint H univ).comp (f := fun q : ℝ × (Fin n → ℂ) => (q.1, YD n q.2)) (by fun_prop) fun q hq => ⟨hq.1, mem_univ _⟩
  · exact (gy_joint H hN).comp (f := fun q : ℝ × (Fin n → ℂ) => (q.1, YD n q.2)) (by fun_prop) fun q hq => ⟨hq.1, Metric.ball_subset_closedBall hq.2.1⟩
  · have hxc := Metric.ball_subset_closedBall hx'.1
    obtain ⟨F, C, hF⟩ := T_pw P hτ H.τd H.τ'c (YD n x)
    refine ⟨zero_le_one, T_cont H hN hxc, ⟨F, C, fun s hs hsF => ⟨(hF s hs hsF).1, (hF s hs hsF).2.1⟩⟩, gy_cont H hN hxc, fun s hs => ?_, fun s hs => nz x hx'.1 s hs, fun s hs => ?_⟩
    · rw [gy_sq H hN hxc hs, phi_prod m x (nz x hx'.1 s hs)]
    · rw [phi_prod m x (nz x hx'.1 s (Ioo_subset_Icc_self hs))]
      exact Finset.prod_ne_zero_iff.2 fun ν _ => zpow_ne_zero _ (T_ne H hN hxc hs ν)
  · simp only [gy, Pi, ro]; rw [h1]; simp only [h3]
  · rw [← sub_ne_zero, T_sub H _ ν hs]
    exact mul_ne_zero (sub_ne_zero.2 (h ν)) (ro_slit hN (Metric.ball_subset_closedBall hx'.1) ν hs).2
  · change IsFlatFn _ _ (fun x : Fin n → ℂ => val (T y₀ δ τ (YD n x)) (gy e y₀ g κ (YD n x)) 0 1) _
    rw [hval]
    refine ⟨fun x k => -(m / 2 : ℂ) * (VV e y₀ δ g τ' κ (some (k, true)) (YD n x) - VV e y₀ δ g τ' κ (some (k, false)) (YD n x)), fun x hx' k => ?_, fun x hx' => ?_, fun x hx' => ?_⟩
    · have hxc := Metric.ball_subset_closedBall hx'.1
      obtain ⟨L, hL, hL'⟩ := V_deriv H hN hx'.1 (some (k, true))
      obtain ⟨M, hM, hM'⟩ := V_deriv H hN hx'.1 (some (k, false))
      refine ⟨((-(m / 2 : ℂ)) • (L - M)).comp (YD n), ((hL.sub hM).const_mul _).comp x (YD n).hasFDerivAt, fun ξ => ?_⟩
      have h2 : ∀ᵐ s : ℝ, s ∈ Ι (0:ℝ) 1 → -(m / 2 : ℂ) * (T' y₀ δ τ' (YD n x) s * (vv e y₀ δ g κ (some (k, true)) (YD n x) s * ∑ l, (e l / 2 : ℂ) * ((YD n ξ (some (k, true)) - YD n ξ l) / (T y₀ δ τ (YD n x) s - YD n x l))) -
          T' y₀ δ τ' (YD n x) s * (vv e y₀ δ g κ (some (k, false)) (YD n x) s * ∑ l, (e l / 2 : ℂ) * ((YD n ξ (some (k, false)) - YD n ξ l) / (T y₀ δ τ (YD n x) s - YD n x l)))) =
          T' y₀ δ τ' (YD n x) s * ED m x ξ k (fun μ => vv e y₀ δ g κ μ (YD n x) s) := by
        have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
        filter_upwards [h1] with s h1 h2
        rw [uIoc_of_le zero_le_one] at h2
        have hs : s ∈ Ioo (0:ℝ) 1 := ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩
        have h3 := algD m x ξ hx'.2 (T y₀ δ τ (YD n x) s) (gy e y₀ g κ (YD n x) s) (fun ν => T_ne H hN hxc hs ν) k
        simp only [vv_eq H (YD n x) _ (Ioo_subset_Icc_self hs)]
        rw [← h3]; ring
      have h3 := lin_int H hN hxc (ED m x ξ k)
      rw [← intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hL' (YD n ξ)).1 (hM' (YD n ξ)).1, ← (hL' (YD n ξ)).2, ← (hM' (YD n ξ)).2] at h3
      rw [one_mul]
      exact h3
    · obtain ⟨L, hL, hL'⟩ := F_deriv H hN hx'.1
      refine ⟨L.comp (YD n), hL.comp x (YD n).hasFDerivAt, fun ξ => ?_⟩
      rw [ContinuousLinearMap.comp_apply, hL', Fintype.sum_option, Fintype.sum_prod_type, YD_none, mul_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool, es, es, YD_some, YD_some]; unfold VV; simp only [sg, if_true, Bool.false_eq_true, if_false]; ring
    · have h := euler H hN (Metric.ball_subset_closedBall hx'.1)
      have e1 : (1 + ∑ ν, (e ν / 2 : ℂ)) = 1 + (m:ℂ) * (n - 1) := by
        rw [Fintype.sum_option]; simp only [es]; simp [he, eD]; ring
      rw [e1, Fintype.sum_option, Fintype.sum_prod_type, YD_none, mul_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib] at h
      have h' : (1 + (m:ℂ) * (n - 1)) * (∫ s in (0:ℝ)..1, T' y₀ δ τ' (YD n x) s * gy e y₀ g κ (YD n x) s) = ∑ k, x k * (-(m / 2 : ℂ) * (VV e y₀ δ g τ' κ (some (k, true)) (YD n x) - VV e y₀ δ g τ' κ (some (k, false)) (YD n x))) := by
        rw [h]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_bool, es, es, YD_some, YD_some]; unfold VV; simp only [sg, if_true, Bool.false_eq_true, if_false]; ring
      have hk : (1 + (m:ℂ) * (n - 1)) ≠ 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        have : (1 + (m:ℂ) * (((j + 1 : ℕ) : ℂ) - 1)) = ((1 + (m:ℝ) * j : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact Complex.ofReal_ne_zero.2 (by positivity)
      rw [eq_div_iff hk, mul_comm]
      exact h'

open Classical in
theorem PL_integrals_D {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (x₀ : Fin n → ℂ) (hx : x₀ ∈ DNPOS.RegS n) (δ g : ℝ → ℂ) (hδ : IsPath (phi m x₀) {0} δ g 0 1)
    (i j : Fin n) (σ ρ : Bool) (h0 : δ 0 = sg σ * x₀ i) (h1 : δ 1 = sg ρ * x₀ j) (sp : EndSpeed m δ (sg σ * x₀ i) (sg ρ * x₀ j)) :
    ∃ (U : Set (Fin n → ℂ)) (Δ G : (Fin n → ℂ) → ℝ → ℂ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ DNPOS.RegS n ∧ Moves (phi m) {0} U x₀ δ g Δ G ∧
      (∀ x ∈ U, Δ x 0 = sg σ * x i ∧ Δ x 1 = sg ρ * x j) ∧
      IsFlatFn (DNPOS.IsFl 1 m) (1 + m * (n - 1)) (fun x => val (Δ x) (G x) 0 1) U := by
  have nz : ∀ s ∈ Icc (0:ℝ) 1, δ s ≠ 0 := fun s hs => hδ.pole s hs
  have hm0 : m ≠ 0 := by omega
  have P : PD (eD n m) (YD n x₀) δ g := ⟨hδ.cont, hδ.pw, hδ.gcont, fun s hs => by rw [hδ.root s hs, phi_prod m x₀ (nz s hs)], fun s hs ν h => by
    rcases ν with _ | q
    · exact nz s (Ioo_subset_Icc_self hs) (by rw [h, YD_none])
    · refine hδ.free s hs ?_
      rw [phi_prod m x₀ (nz s (Ioo_subset_Icc_self hs)), Finset.prod_eq_zero (Finset.mem_univ (some q))]
      rw [h, sub_self]; exact zero_zpow _ (by simpa [eD] using hm0)⟩
  have sq : ∀ b, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp [sg]
  have inj : ∀ (a : Fin n) (b : Bool), sg b * x₀ a ≠ 0 → ∀ ν, ν ≠ some (a, b) → YD n x₀ ν ≠ YD n x₀ (some (a, b)) := fun a b hab ν hν h => by
    rcases ν with _ | ⟨k, c⟩
    · rw [YD_none, YD_some] at h; exact hab h.symm
    · rw [YD_some, YD_some] at h
      by_cases hk : k = a
      · subst hk
        have hbc : c ≠ b := fun h => hν (by rw [h])
        have hx0 : x₀ k ≠ 0 := right_ne_zero_of_mul hab
        have h2 : sg c = sg b := mul_right_cancel₀ hx0 h
        cases b <;> cases c <;> simp [sg] at h2 hbc <;> norm_num [Complex.ext_iff] at h2
      · obtain ⟨a1, a2⟩ := hx a k (Ne.symm hk)
        simp only at h
        rcases sq c with h3 | h3 <;> rcases sq b with h4 | h4 <;> rw [h3, h4] at h
        · exact a1 (by linear_combination h)
        · exact a2 (by linear_combination h)
        · exact a2 (by linear_combination -h)
        · exact a1 (by linear_combination -h)
  obtain ⟨τ, τ', κ, H, hτ, τ0, τ1⟩ := mk_path P (a := some (i, σ)) (b := some (j, ρ)) (fun ν => by
      rcases ν with _ | q
      · right; intro s hs; rw [YD_none]; exact nz s hs
      · left; simp [eD]) h0 h1 (by simp only [eD]; exact_mod_cast hm) (by simp only [eD]; exact_mod_cast hm) (inj i σ (h0 ▸ nz 0 (by simp))) (inj j ρ (h1 ▸ nz 1 (by simp)))
    (fun h => sp (by simp only [eD] at h; rcases h with h | h <;> exact_mod_cast h))
  obtain ⟨U, G, hU, hxU, hUR, hM, -, -, hF⟩ := core_D (by omega) x₀ hx hδ P H hτ
  refine ⟨U, _, G, hU, hxU, hUR, hM, fun x _ => ⟨?_, ?_⟩, hF⟩
  · simp only [T, τ0, h0, ContinuousLinearMap.proj_apply, _root_.Pi.sub_apply, YD_some]; ring
  · simp only [T, τ1, h1, ContinuousLinearMap.proj_apply, _root_.Pi.sub_apply, YD_some]; ring

theorem PL_integrals_loop {n m : ℕ} (hn : 2 ≤ n) (x₀ : Fin n → ℂ) (hx : x₀ ∈ DNPOS.RegS n) (δ g : ℝ → ℂ) (hδ : IsPath (phi m x₀) {0} δ g 0 1)
    (h0 : δ 0 = δ 1) (hg : g 0 = g 1) (hav : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, δ s ≠ x₀ k ∧ δ s ≠ -x₀ k) :
    ∃ (U : Set (Fin n → ℂ)) (Δ G : (Fin n → ℂ) → ℝ → ℂ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ DNPOS.RegS n ∧ Moves (phi m) {0} U x₀ δ g Δ G ∧
      (∀ x ∈ U, Δ x 0 = Δ x 1 ∧ G x 0 = G x 1 ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k, Δ x s ≠ x k ∧ Δ x s ≠ -x k) ∧
      IsFlatFn (DNPOS.IsFl 1 m) (1 + m * (n - 1)) (fun x => val (Δ x) (G x) 0 1) U := by
  have nz : ∀ s ∈ Icc (0:ℝ) 1, δ s ≠ 0 := fun s hs => hδ.pole s hs
  have hfr : ∀ s ∈ Icc (0:ℝ) 1, ∀ ν, δ s ≠ YD n x₀ ν := fun s hs ν => by
    rcases ν with _ | ⟨k, b⟩
    · rw [YD_none]; exact nz s hs
    · rw [YD_some]; cases b
      · simpa [sg] using (hav s hs k).2
      · simpa [sg] using (hav s hs k).1
  have P : PD (eD n m) (YD n x₀) δ g := ⟨hδ.cont, hδ.pw, hδ.gcont, fun s hs => by rw [hδ.root s hs, phi_prod m x₀ (nz s hs)], fun s hs => hfr s (Ioo_subset_Icc_self hs)⟩
  have H := mk_loop P h0 hg hfr
  obtain ⟨U, G, hU, hxU, hUR, hM, h2, h3, hF⟩ := core_D (by omega) x₀ hx hδ P H contDiff_const
  refine ⟨U, _, G, hU, hxU, hUR, hM, fun x hxu => ⟨?_, h2 hg rfl (fun ν => by rw [h0]) x, fun s hs k => ?_⟩, hF⟩
  · simp only [T, h0]
  · have h4 := h3 x hxu s hs (hfr s hs)
    exact ⟨by simpa [YD_some, sg] using h4 (some (k, true)), by simpa [YD_some, sg] using h4 (some (k, false))⟩

end PLZ1I
