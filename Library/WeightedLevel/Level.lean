/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Descent
public import Library.ThirdParty.Topology.Homotopy.DeformationRetract

@[expose] public section

/-!
# The level `{g = 1}` as a compact sublevel

`g` is weighted homogeneous of degree `N` for the positive weights `a i < N`. With `K = N ∏ a i`, `k i = K / a i`, `R z = ∑ |z i|^(2 k i)`, the
function is `F z = Re g(z) + max(R z - 1, 0)^2`. It is of class C^1 and has compact sublevels, and `F (δ_t z) ≤ t^N F z` for `0 ≤ t ≤ 1`.

HAND PROOF. Write `δ_t z` for the vector with the coordinates `t^(a i) z i`. Then `g(δ_t z) = t^N g(z)` and `R(δ_t z) = t^(2K) R z`, because `a i k i = K`.
1. `F(δ_t z) ≤ t^N F z` for `0 ≤ t ≤ 1`, because `2K ≥ N` (`F_dl`).
2. Compact sublevels (`F_compact`). The sets `{R ≤ r}` are compact. Let `C` be a bound of `|g|` on `{R ≤ 1}` and let `R z = t^(2K) > 1`. Then `z = δ_t v` with `R v = 1`, and `Re g(z) ≥ -C t^N`, while
`(R z - 1)^2 ≥ t^(2N)` for `t ≥ 2`. So `F z ≤ b` gives a bound for `t`.
3. A critical point `z ≠ 0` of `F` has `R z > 1` and `F z < 0` (`crit_neg`). If `R z ≤ 1`, then `dF_z` is the real part of `dg_z`, and this is not 0. If `R z > 1`, the derivative of `F(δ_t z)` at `t = 1` is
`N Re g(z) + 4 K R z (R z - 1) = 0`, so `Re g(z) < -(R z - 1)^2`. By compactness there is `ε > 0` such that 0 is the only critical point with `|F| ≤ ε` (`eps_ex`).
4. `{F ≤ ε}` is contracted to 0 by `δ_t`, by 1 (`top_contr`). The same scaling shows that `{F < 0}` and `{Re g < 0}` are homotopy equivalent (`neg_half`). On the left half plane there is a continuous `N`-th root, so
`{Re g < 0}` is homeomorphic to the product of `{g = 1}` and a half plane (`half_level`). By the module Descent `{F ≤ -ε}` and `{F < 0}` are homotopy equivalent, so `{F ≤ -ε}` has the homotopy type of `{g = 1}` (`level_eq`).
-/

noncomputable section
namespace WLevel
open Set Filter Topology MvPolynomial

variable {n : ℕ}

/-- weighted scaling by a complex number -/
def dl (a : Fin n → ℕ) (t : ℂ) (z : Fin n → ℂ) : Fin n → ℂ := fun i => t ^ a i * z i

theorem dl_one (a : Fin n → ℕ) (z : Fin n → ℂ) : dl a 1 z = z := by funext i; simp [dl]
theorem dl_mul (a : Fin n → ℕ) (s t : ℂ) (z : Fin n → ℂ) : dl a s (dl a t z) = dl a (s * t) z := by
  funext i; simp only [dl, mul_pow]; ring
theorem dl_zero {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (z : Fin n → ℂ) : dl a 0 z = 0 := by
  funext i; simp [dl, (ha i).ne']
theorem dl_cont (a : Fin n → ℕ) : Continuous fun p : ℂ × (Fin n → ℂ) => dl a p.1 p.2 :=
  continuous_pi fun i => (continuous_fst.pow _).mul ((continuous_apply i).comp continuous_snd)

theorem eval_dl {a : Fin n → ℕ} {N : ℕ} {g : MvPolynomial (Fin n) ℂ} (hg : IsWeightedHomogeneous a g N) (t : ℂ) (z : Fin n → ℂ) :
    eval (dl a t z) g = t ^ N * eval z g := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : Finsupp.weight a m = N := hg (mem_support_iff.1 hm)
  have h2 : ∏ i ∈ m.support, dl a t z i ^ m i = t ^ N * ∏ i ∈ m.support, z i ^ m i := by
    simp only [dl, mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [← h1, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [h2]; ring

/-- the derivative of a polynomial function -/
def dP (g : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ i, eval z (pderiv i g) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i

theorem dP_apply (g : MvPolynomial (Fin n) ℂ) (z v : Fin n → ℂ) : dP g z v = ∑ i, eval z (pderiv i g) * v i := by
  simp [dP]

theorem hasD (g : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : HasFDerivAt (fun z => eval z g) (dP g z) z := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have : dP (C c : MvPolynomial (Fin n) ℂ) z = 0 := by ext v; simp [dP_apply]
    rw [this]; simpa using hasFDerivAt_const c z
  | add p q hp hq =>
    have : dP (p + q) z = dP p z + dP q z := by ext v; simp [dP_apply, add_mul, Finset.sum_add_distrib]
    rw [this]; exact (hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
  | mul_X p i hp =>
    have h1 := hp.mul (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt (x := z)
    have : dP (p * X i) z = eval z p • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i + z i • dP p z := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [dP_apply, add_apply, smul_apply, smul_apply, dP_apply]
      simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, eval_X, ContinuousLinearMap.proj_apply]
      rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add (a := i) (s := Finset.univ) _ (Finset.mem_univ i)]
      have h2 : ∀ x ∈ Finset.univ.erase i, (eval z p * eval z ((Pi.single x 1 : Fin n → MvPolynomial (Fin n) ℂ) i) + z i * eval z (pderiv x p)) * v x = z i * (eval z (pderiv x p) * v x) := fun x hx => by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm]; simp; ring
      rw [Finset.sum_congr rfl h2, Pi.single_eq_same, map_one]
      ring
    rw [this]
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)

theorem eval_cd (g : MvPolynomial (Fin n) ℂ) : ContDiff ℝ 1 fun z : Fin n → ℂ => eval z g := by
  induction g using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff)

/-- the real part of `dg`, as a real linear form -/
def dRe (g : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp ((dP g z).restrictScalars ℝ)

theorem hasDRe (g : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : HasFDerivAt (fun z => (eval z g).re) (dRe g z) z :=
  Complex.reCLM.hasFDerivAt.comp z ((hasD g z).restrictScalars ℝ)

theorem dRe_zero {g : MvPolynomial (Fin n) ℂ} {z : Fin n → ℂ} (h : dRe g z = 0) (i : Fin n) : eval z (pderiv i g) = 0 := by
  have h1 : ∀ c : ℂ, (eval z (pderiv i g) * c).re = 0 := fun c => by
    have h2 : dRe g z (Pi.single i c) = 0 := by rw [h]; rfl
    have h3 : dP g z (Pi.single i c) = eval z (pderiv i g) * c := by
      rw [dP_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    rw [← h3]; exact h2
  have h4 := h1 1
  have h5 := h1 Complex.I
  simp at h4 h5
  exact Complex.ext h4 h5

/-- the function `max(s - 1, 0)^2` -/
def ph (s : ℝ) : ℝ := max (s - 1) 0 ^ 2
theorem ph_nn (s : ℝ) : 0 ≤ ph s := sq_nonneg _
theorem ph_low {s : ℝ} (h : s ≤ 1) : ph s = 0 := by unfold ph; rw [max_eq_right (by linarith)]; simp
theorem ph_high {s : ℝ} (h : 1 ≤ s) : ph s = (s - 1) ^ 2 := by unfold ph; rw [max_eq_left (by linarith)]
theorem ph_deriv (s : ℝ) : HasDerivAt ph (2 * max (s - 1) 0) s := by
  rw [hasDerivAt_iff_isLittleO]
  have h : ∀ x, ‖ph x - ph s - (x - s) • (2 * max (s - 1) 0)‖ ≤ ‖(x - s) ^ 2‖ := fun x => by
    unfold ph
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sq_nonneg (x - s)), abs_le]
    rcases le_total (x - 1) 0 with h1 | h1 <;> rcases le_total (s - 1) 0 with h2 | h2 <;>
      simp only [max_eq_left h1, max_eq_right h1, max_eq_left h2, max_eq_right h2] <;> constructor <;> nlinarith
  refine (Asymptotics.IsBigO.of_bound (g := fun x => (x - s) ^ 2) 1 (Eventually.of_forall fun x => by rw [one_mul]; exact h x)).trans_isLittleO ?_
  have h3 : Tendsto (fun x : ℝ => x - s) (𝓝 s) (𝓝 0) := by
    have : Continuous fun x : ℝ => x - s := by fun_prop
    have := this.tendsto s
    rwa [sub_self] at this
  exact (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto h3
theorem ph_cd : ContDiff ℝ 1 ph := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (ph_deriv s).differentiableAt, ?_⟩
  rw [show deriv ph = fun s => 2 * max (s - 1) 0 from funext fun s => (ph_deriv s).deriv]
  fun_prop

/-- the data of one weighted homogeneous polynomial -/
structure Dt (n : ℕ) where
  a : Fin n → ℕ
  N : ℕ
  g : MvPolynomial (Fin n) ℂ
  ha : ∀ i, 0 < a i
  haN : ∀ i, a i < N
  hN : 2 ≤ N
  hg : IsWeightedHomogeneous a g N
  hc : ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i g) = 0) ↔ x = 0

namespace Dt
variable (D : Dt n)

/-- half the exponent of the scaling of `R` -/
def K : ℕ := D.N * ∏ i, D.a i
/-- half the exponent of the coordinate `i` in `R` -/
def k (i : Fin n) : ℕ := D.N * ∏ j ∈ Finset.univ.erase i, D.a j
theorem ak (i : Fin n) : D.a i * D.k i = D.K := by
  unfold k K; rw [← Finset.mul_prod_erase Finset.univ D.a (Finset.mem_univ i)]; ring
theorem NK : D.N ≤ D.K := Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => D.ha i)
theorem k_pos (i : Fin n) : 0 < D.k i := Nat.mul_pos (by have := D.hN; omega) (Finset.prod_pos fun j _ => D.ha j)
theorem K_pos : 0 < D.K := by have := D.NK; have := D.hN; omega

/-- the weighted size -/
def R (z : Fin n → ℂ) : ℝ := ∑ i, (Complex.normSq (z i)) ^ D.k i
theorem R_nn (z : Fin n → ℂ) : 0 ≤ D.R z := Finset.sum_nonneg fun i _ => pow_nonneg (Complex.normSq_nonneg _) _
theorem R_cd : ContDiff ℝ 1 D.R := by
  unfold R
  refine ContDiff.sum fun i _ => ContDiff.pow ?_ _
  have h : (fun z : Fin n → ℂ => Complex.normSq (z i)) = fun z => (z i).re * (z i).re + (z i).im * (z i).im := by
    funext z; exact Complex.normSq_apply _
  rw [h]
  have h1 : ContDiff ℝ 1 fun z : Fin n → ℂ => (z i).re := Complex.reCLM.contDiff.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff)
  have h2 : ContDiff ℝ 1 fun z : Fin n → ℂ => (z i).im := Complex.imCLM.contDiff.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff)
  exact (h1.mul h1).add (h2.mul h2)
theorem R_dl (t : ℝ) (z : Fin n → ℂ) : D.R (dl D.a t z) = t ^ (2 * D.K) * D.R z := by
  unfold R
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dl, Complex.normSq_mul, mul_pow, map_pow, Complex.normSq_ofReal, ← D.ak i, ← pow_mul, ← sq, ← pow_mul]

/-- the function of the compact pair -/
def F (z : Fin n → ℂ) : ℝ := (eval z D.g).re + ph (D.R z)
theorem F_cd : ContDiff ℝ 1 D.F := (Complex.reCLM.contDiff.comp (eval_cd D.g)).add (ph_cd.comp D.R_cd)
theorem F_low {z : Fin n → ℂ} (h : D.R z ≤ 1) : D.F z = (eval z D.g).re := by unfold F; rw [ph_low h, add_zero]
theorem re_le (z : Fin n → ℂ) : (eval z D.g).re ≤ D.F z := by unfold F; linarith [ph_nn (D.R z)]

theorem re_dl (t : ℝ) (z : Fin n → ℂ) : (eval (dl D.a t z) D.g).re = t ^ D.N * (eval z D.g).re := by
  rw [eval_dl D.hg, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem F_dl {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (z : Fin n → ℂ) : D.F (dl D.a t z) ≤ t ^ D.N * D.F z := by
  unfold F
  rw [D.re_dl, D.R_dl, mul_add]
  have h2 : ph (t ^ (2 * D.K) * D.R z) ≤ t ^ D.N * ph (D.R z) := by
    set u := t ^ (2 * D.K) with hu
    have u0 : 0 ≤ u := pow_nonneg h0 _
    have u1 : u ≤ 1 := pow_le_one₀ h0 h1
    have uN : u ≤ t ^ D.N := pow_le_pow_of_le_one h0 h1 (by have := D.NK; omega)
    have h3 : max (u * D.R z - 1) 0 ≤ u * max (D.R z - 1) 0 := by
      refine max_le ?_ (mul_nonneg u0 (le_max_right _ _))
      have := mul_le_mul_of_nonneg_left (le_max_left (D.R z - 1) 0) u0
      nlinarith
    have h4 : 0 ≤ max (u * D.R z - 1) 0 := le_max_right _ _
    unfold ph
    calc max (u * D.R z - 1) 0 ^ 2 ≤ (u * max (D.R z - 1) 0) ^ 2 := pow_le_pow_left₀ h4 h3 2
      _ = u * u * max (D.R z - 1) 0 ^ 2 := by ring
      _ ≤ t ^ D.N * max (D.R z - 1) 0 ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith
  linarith

theorem R_bdd {r : ℝ} {z : Fin n → ℂ} (h : D.R z ≤ r) (i : Fin n) : ‖z i‖ ≤ max 1 r := by
  rcases le_total ‖z i‖ 1 with h1 | h1
  · exact le_max_of_le_left h1
  refine le_max_of_le_right ?_
  have h2 : (Complex.normSq (z i)) ^ D.k i ≤ D.R z :=
    Finset.single_le_sum (f := fun i => (Complex.normSq (z i)) ^ D.k i) (fun j _ => pow_nonneg (Complex.normSq_nonneg _) _) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq, ← pow_mul] at h2
  have h3 : ‖z i‖ ^ 1 ≤ ‖z i‖ ^ (2 * D.k i) := pow_le_pow_right₀ h1 (by have := D.k_pos i; omega)
  rw [pow_one] at h3
  linarith

theorem R_compact (r : ℝ) : IsCompact {z | D.R z ≤ r} := by
  refine (isCompact_closedBall (0 : Fin n → ℂ) (max 1 r)).of_isClosed_subset (isClosed_le D.R_cd.continuous continuous_const) fun z hz => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  exact D.R_bdd hz

theorem F_compact (b : ℝ) : IsCompact {z | D.F z ≤ b} := by
  obtain ⟨C, hC⟩ := (D.R_compact 1).exists_bound_of_continuousOn (f := fun z => eval z D.g) (MvPolynomial.continuous_eval _).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by
    show D.R 0 ≤ 1
    unfold R; simp [fun i => (D.k_pos i).ne']))
  set U := max 2 (C + |b| + 1) with hU
  refine (D.R_compact (U ^ (2 * D.K))).of_isClosed_subset (isClosed_le D.F_cd.continuous continuous_const) fun z hz => ?_
  have hz' : D.F z ≤ b := hz
  have hU1 : 1 ≤ U := le_trans one_le_two (le_max_left _ _)
  show D.R z ≤ _
  by_contra hR
  push Not at hR
  have hR1 : 1 ≤ D.R z := (one_le_pow₀ hU1).trans hR.le
  -- `t^(2K) = R z`
  have hK2 : 2 * D.K ≠ 0 := by have := D.K_pos; omega
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ (2 * D.K) = D.R z := ⟨D.R z ^ ((2 * D.K : ℕ) : ℝ)⁻¹, Real.rpow_nonneg (D.R_nn z) _, Real.rpow_inv_natCast_pow (D.R_nn z) hK2⟩
  have htU : U < t := lt_of_pow_lt_pow_left₀ _ ht0 (by rw [ht]; exact hR)
  have ht1 : 1 < t := hU1.trans_lt htU
  have tne : t ≠ 0 := by positivity
  set v := dl D.a ((t⁻¹ : ℝ) : ℂ) z with hv
  have hv1 : D.R v = 1 := by rw [hv, D.R_dl, ← ht, ← mul_pow, inv_mul_cancel₀ tne, one_pow]
  have hzv : z = dl D.a (t : ℂ) v := by rw [hv, dl_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ tne, Complex.ofReal_one, dl_one]
  have h1 : (eval z D.g).re = t ^ D.N * (eval v D.g).re := by conv_lhs => rw [hzv]; rw [D.re_dl]
  have h2 : -C ≤ (eval v D.g).re := by
    have := (Complex.abs_re_le_norm _).trans (hC v hv1.le)
    exact (abs_le.1 this).1
  set u := t ^ D.N with hu
  have hut : t ≤ u := by
    have := pow_le_pow_right₀ ht1.le (show 1 ≤ D.N by have := D.hN; omega)
    rwa [pow_one] at this
  have h3 : u ^ 2 ≤ D.R z := by
    rw [← ht, hu, ← pow_mul]; exact pow_le_pow_right₀ ht1.le (by have := D.NK; omega)
  have h4 : D.F z = u * (eval v D.g).re + (D.R z - 1) ^ 2 := by unfold F; rw [h1, ph_high hR1]
  have u2 : 2 ≤ u := ((le_max_left _ _).trans htU.le).trans hut
  have uC : C + |b| + 1 ≤ u := ((le_max_right _ _).trans htU.le).trans hut
  have h5 : u ≤ D.R z - 1 := by nlinarith
  have h6 : u ^ 2 ≤ (D.R z - 1) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
  have h7 : -(C * u) ≤ u * (eval v D.g).re := by nlinarith
  have h8 := le_abs_self b
  have h9 := abs_nonneg b
  nlinarith

/-- a critical point that is not 0 has a negative value -/
theorem crit_neg {z : Fin n → ℂ} (hz : z ≠ 0) (h : fderiv ℝ D.F z = 0) : 1 < D.R z ∧ D.F z < 0 := by
  have hF := (D.F_cd.differentiable one_ne_zero z).hasFDerivAt
  have hR := (D.R_cd.differentiable one_ne_zero z).hasFDerivAt
  have h1 : HasFDerivAt D.F (dRe D.g z + (2 * max (D.R z - 1) 0) • fderiv ℝ D.R z) z :=
    (hasDRe D.g z).add ((ph_deriv (D.R z)).comp_hasFDerivAt z hR)
  have hR1 : 1 < D.R z := by
    by_contra h2
    push Not at h2
    have h3 := h1.unique hF
    rw [max_eq_right (by linarith), mul_zero, zero_smul, add_zero, h] at h3
    exact hz ((D.hc z).1 fun i => dRe_zero h3 i)
  refine ⟨hR1, ?_⟩
  by_contra h2
  push Not at h2
  -- the derivative along the scaling
  have cu : HasDerivAt (fun t : ℝ => dl D.a (t : ℂ) z) (fun i => (D.a i : ℂ) * z i) 1 := by
    rw [hasDerivAt_pi]
    intro i
    have h3 : HasDerivAt (fun t : ℂ => t ^ D.a i) ((D.a i : ℂ) * 1 ^ (D.a i - 1)) ((1 : ℝ) : ℂ) := by simpa using hasDerivAt_pow (D.a i) (1 : ℂ)
    have h4 := h3.comp_ofReal.mul_const (z i)
    simpa [dl] using h4
  have e1 : dl D.a ((1 : ℝ) : ℂ) z = z := by rw [Complex.ofReal_one, dl_one]
  have h3 : HasDerivAt (fun t : ℝ => D.F (dl D.a (t : ℂ) z)) 0 1 := by
    have h4 : HasFDerivAt D.F (0 : (Fin n → ℂ) →L[ℝ] ℝ) (dl D.a ((1 : ℝ) : ℂ) z) := by rw [e1, ← h]; exact hF
    have h5 := h4.comp_hasDerivAt (1 : ℝ) cu
    rw [zero_apply] at h5
    exact h5
  have h5 : HasDerivAt (fun t : ℝ => t ^ D.N * (eval z D.g).re + ph (t ^ (2 * D.K) * D.R z))
      ((D.N : ℝ) * (eval z D.g).re + 2 * max (D.R z - 1) 0 * ((2 * D.K : ℕ) * D.R z)) 1 := by
    have h6 : HasDerivAt (fun t : ℝ => t ^ D.N * (eval z D.g).re) ((D.N : ℝ) * (eval z D.g).re) 1 := by
      simpa using (hasDerivAt_pow D.N (1 : ℝ)).mul_const (eval z D.g).re
    have h7 : HasDerivAt (fun t : ℝ => t ^ (2 * D.K) * D.R z) ((2 * D.K : ℕ) * D.R z) 1 := by
      simpa using (hasDerivAt_pow (2 * D.K) (1 : ℝ)).mul_const (D.R z)
    have h8 := ph_deriv ((1 : ℝ) ^ (2 * D.K) * D.R z)
    have h9 := h8.comp (1 : ℝ) h7
    rw [one_pow, one_mul] at h9
    exact h6.add h9
  have h10 : (fun t : ℝ => D.F (dl D.a (t : ℂ) z)) = fun t : ℝ => t ^ D.N * (eval z D.g).re + ph (t ^ (2 * D.K) * D.R z) := by
    funext t; unfold F; rw [D.re_dl, D.R_dl]
  rw [h10] at h3
  have h11 := h3.unique h5
  rw [max_eq_left (by linarith)] at h11
  have h12 : D.F z = (eval z D.g).re + (D.R z - 1) ^ 2 := by unfold F; rw [ph_high hR1.le]
  have h13 : (D.N : ℝ) ≤ D.K := by exact_mod_cast D.NK
  have h14 : (2 : ℝ) ≤ D.N := by exact_mod_cast D.hN
  push_cast at h11
  have h15 : (D.N : ℝ) * (eval z D.g).re ≥ -(D.N * (D.R z - 1) ^ 2) := by nlinarith
  have h16 : (D.N : ℝ) * (D.R z - 1) ^ 2 ≤ D.K * (D.R z * (D.R z - 1)) := by
    have h17 : (D.R z - 1) ^ 2 ≤ D.R z * (D.R z - 1) := by nlinarith
    exact mul_le_mul h13 h17 (sq_nonneg _) (by linarith)
  have h18 : 0 < (D.K : ℝ) * (D.R z * (D.R z - 1)) := mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  nlinarith

/-- a small band has no critical point other than 0 -/
theorem eps_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ z, -ε ≤ D.F z → D.F z ≤ ε → fderiv ℝ D.F z = 0 → z = 0 := by
  have cD := D.F_cd.continuous_fderiv one_ne_zero
  have hS : IsCompact ({z | D.F z ≤ 1} ∩ {z | fderiv ℝ D.F z = 0 ∧ 1 ≤ D.R z}) :=
    (D.F_compact 1).inter_right ((isClosed_eq cD continuous_const).inter (isClosed_le continuous_const D.R_cd.continuous))
  rcases Set.eq_empty_or_nonempty ({z | D.F z ≤ 1} ∩ {z | fderiv ℝ D.F z = 0 ∧ 1 ≤ D.R z}) with h | h
  · refine ⟨1, one_pos, le_rfl, fun z _ h2 h3 => ?_⟩
    by_contra h4
    have : z ∈ ({z | D.F z ≤ 1} ∩ {z | fderiv ℝ D.F z = 0 ∧ 1 ≤ D.R z}) := ⟨h2, h3, (D.crit_neg h4 h3).1.le⟩
    rw [h] at this; exact this
  · obtain ⟨y, hy, hm⟩ := hS.exists_isMaxOn h D.F_cd.continuous.continuousOn
    have y0 : y ≠ 0 := by
      rintro rfl
      have h1 : (1 : ℝ) ≤ D.R 0 := hy.2.2
      have h2 : D.R 0 = 0 := by unfold R; simp [fun i => (D.k_pos i).ne']
      linarith
    have h1 := (D.crit_neg y0 hy.2.1).2
    refine ⟨min 1 (-(D.F y) / 2), lt_min one_pos (by linarith), min_le_left _ _, fun z h2 h3 h4 => ?_⟩
    by_contra h5
    have h6 : D.F z ≤ D.F y := hm ⟨h3.trans (min_le_left _ _), h4, (D.crit_neg h5 h4).1.le⟩
    have h7 := min_le_right (1 : ℝ) (-(D.F y) / 2)
    linarith

/-! ### homotopy equivalences -/
open scoped unitInterval ContinuousMap

/-- the sublevel `{F ≤ ε}`, `ε ≥ 0`, is contractible -/
theorem top_contr {ε : ℝ} (hε : 0 ≤ ε) : ContractibleSpace {z | D.F z ≤ ε} := by
  have h0 : D.F 0 = 0 := by
    have h1 := D.F_dl le_rfl zero_le_one (0 : Fin n → ℂ)
    have hR : D.R 0 = 0 := by unfold R; simp [fun i => (D.k_pos i).ne']
    have h2 : eval (0 : Fin n → ℂ) D.g = 0 := by
      have := eval_dl D.hg 0 (0 : Fin n → ℂ)
      rw [dl_zero D.ha, zero_pow (by have := D.hN; omega), zero_mul] at this; exact this
    rw [D.F_low (by rw [hR]; exact zero_le_one), h2]; rfl
  have hm : ∀ (t : I) (z : {z | D.F z ≤ ε}), D.F (dl D.a (((1 - t : ℝ)) : ℂ) z) ≤ ε := fun t z => by
    have t0 : (0 : ℝ) ≤ 1 - t := by linarith [t.2.2]
    have t1 : (1 - t : ℝ) ≤ 1 := by linarith [t.2.1]
    have h1 := D.F_dl t0 t1 z.1
    have h2 : (1 - t : ℝ) ^ D.N * D.F z ≤ (1 - t : ℝ) ^ D.N * ε := mul_le_mul_of_nonneg_left z.2 (pow_nonneg t0 _)
    have h3 : (1 - t : ℝ) ^ D.N * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (pow_le_one₀ t0 t1) hε
    linarith
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨0, by show D.F 0 ≤ ε; rw [h0]; exact hε⟩, ⟨⟨⟨fun p => ⟨_, hm p.1 p.2⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · refine Continuous.subtype_mk ?_ _
    exact (dl_cont D.a).comp ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).prodMk (continuous_subtype_val.comp continuous_snd))
  · refine Subtype.ext ?_; simp [dl_one]
  · refine Subtype.ext ?_; simp [dl_zero D.ha]

/-- the scaling interpolates inside `{F < 0}` and inside `{Re g < 0}` -/
theorem neg_half : Nonempty ({z | D.F z < 0} ≃ₕ {z | (eval z D.g).re < 0}) := by
  have hK : 2 * D.K ≠ 0 := by have := D.K_pos; omega
  let s : (Fin n → ℂ) → ℝ := fun z => (1 + D.R z)⁻¹
  have s0 : ∀ z, 0 < s z := fun z => inv_pos.2 (by linarith [D.R_nn z])
  have s1 : ∀ z, s z ≤ 1 := fun z => inv_le_one_of_one_le₀ (by linarith [D.R_nn z])
  have sc : Continuous s := (continuous_const.add D.R_cd.continuous).inv₀ fun z => by have := D.R_nn z; exact ne_of_gt (by show 0 < 1 + D.R z; linarith)
  let u : ℝ → (Fin n → ℂ) → ℝ := fun t z => (1 - t) + t * s z
  have u0 : ∀ t z, 0 ≤ t → t ≤ 1 → 0 < u t z := fun t z h0 h1 => by
    rcases h0.eq_or_lt with h | h
    · simp only [u]; rw [← h]; norm_num
    · have := mul_pos h (s0 z); simp only [u]; linarith
  have u1 : ∀ t z, 0 ≤ t → t ≤ 1 → u t z ≤ 1 := fun t z h0 h1 => by
    have := mul_le_mul_of_nonneg_left (s1 z) h0; simp only [u]; linarith
  refine ⟨ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction (fun z hz => (D.re_le z).trans_lt hz)
    (fun p => dl D.a ((u p.1 p.2 : ℝ) : ℂ) p.2) ?_ ?_ ?_ ?_ ?_⟩
  · refine (dl_cont D.a).comp ((Complex.continuous_ofReal.comp ?_).prodMk (continuous_subtype_val.comp continuous_snd))
    have h1 : Continuous fun p : I × {z | (eval z D.g).re < 0} => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact (continuous_const.sub h1).add (h1.mul (sc.comp (continuous_subtype_val.comp continuous_snd)))
  · rintro ⟨t, z⟩
    show (eval _ D.g).re < 0
    rw [D.re_dl]
    exact mul_neg_of_pos_of_neg (pow_pos (u0 _ _ t.2.1 t.2.2) _) z.2
  · intro z; simp [u, dl_one]
  · intro z
    have h1 : u 1 z = s z := by simp [u]
    show D.F _ < 0
    simp only [Set.Icc.coe_one, h1]
    rw [D.F_low, D.re_dl]
    · exact mul_neg_of_pos_of_neg (pow_pos (s0 _) _) z.2
    · rw [D.R_dl]
      have h2 : s z ^ (2 * D.K) ≤ s z := pow_le_of_le_one (s0 _).le (s1 _) hK
      have h3 : s z * D.R z ≤ 1 := by
        simp only [s]; rw [inv_mul_le_iff₀ (by linarith [D.R_nn z.1])]; linarith
      exact (mul_le_mul_of_nonneg_right h2 (D.R_nn _)).trans h3
  · intro t z hz
    have h1 := D.F_dl (u0 _ z.1 t.2.1 t.2.2).le (u1 _ z.1 t.2.1 t.2.2) z.1
    exact h1.trans_lt (mul_neg_of_pos_of_neg (pow_pos (u0 _ _ t.2.1 t.2.2) _) hz)

/-- an `N`-th root on the left half plane -/
def rt (s : ℂ) : ℂ := Complex.exp (Complex.log (-s) / D.N) * Complex.exp (Real.pi * Complex.I / D.N)
theorem rt_ne (s : ℂ) : D.rt s ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
theorem rt_pow {s : ℂ} (hs : s.re < 0) : D.rt s ^ D.N = s := by
  have hN : (D.N : ℂ) ≠ 0 := by have := D.hN; exact_mod_cast (by omega : D.N ≠ 0)
  have h0 : -s ≠ 0 := fun h => by rw [neg_eq_zero.1 h] at hs; simp at hs
  rw [rt, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hN, mul_div_cancel₀ _ hN, Complex.exp_log h0, Complex.exp_pi_mul_I]
  ring
theorem rt_cont : ContinuousOn D.rt {s | s.re < 0} := fun s hs => by
  have h1 : -s ∈ Complex.slitPlane := Or.inl (by simpa using hs)
  have h2 : ContinuousAt (fun s : ℂ => Complex.log (-s)) s := ContinuousAt.comp (f := fun s : ℂ => -s) (continuousAt_clog h1) continuous_neg.continuousAt
  exact (((h2.div_const _).cexp).mul continuousAt_const).continuousWithinAt

/-- the half space `{Re g < 0}` is homotopy equivalent to the level -/
theorem half_level : Nonempty ({z | (eval z D.g).re < 0} ≃ₕ {z : Fin n → ℂ // eval z D.g = 1}) := by
  have hgc : Continuous fun z : Fin n → ℂ => eval z D.g := MvPolynomial.continuous_eval _
  have hv : ∀ (s : ℂ) (z : Fin n → ℂ), s.re < 0 → (eval z D.g).re < 0 → eval (dl D.a (D.rt s * (D.rt (eval z D.g))⁻¹) z) D.g = s := fun s z hs hz => by
    have h0 : eval z D.g ≠ 0 := fun h => by rw [h] at hz; simp at hz
    rw [eval_dl D.hg, mul_pow, inv_pow, D.rt_pow hs, D.rt_pow hz, mul_assoc, inv_mul_cancel₀ h0, mul_one]
  have hm1 : (-1 : ℂ).re < 0 := by simp
  let U := {z : Fin n → ℂ | (eval z D.g).re < 0}
  have rc : Continuous fun z : U => (D.rt (eval z.1 D.g))⁻¹ :=
    (D.rt_cont.comp_continuous (hgc.comp continuous_subtype_val) fun z => z.2).inv₀ fun z => D.rt_ne _
  have hf : ∀ z : U, eval (dl D.a (D.rt (eval z.1 D.g))⁻¹ z.1) D.g = 1 := fun z => by
    have h0 : eval z.1 D.g ≠ 0 := fun h => by have := z.2; simp only [U, mem_ofPred_eq, h, Complex.zero_re, lt_irrefl] at this
    rw [eval_dl D.hg, inv_pow, D.rt_pow z.2, inv_mul_cancel₀ h0]
  let f : C(U, {z : Fin n → ℂ // eval z D.g = 1}) := ⟨fun z => ⟨_, hf z⟩, Continuous.subtype_mk ((dl_cont D.a).comp (rc.prodMk continuous_subtype_val)) hf⟩
  have he : ∀ z : {z : Fin n → ℂ // eval z D.g = 1}, dl D.a (D.rt (-1)) z.1 ∈ U := fun z => by
    show (eval _ D.g).re < 0
    rw [eval_dl D.hg, D.rt_pow hm1, z.2]; simp
  let e : C({z : Fin n → ℂ // eval z D.g = 1}, U) := ⟨fun z => ⟨_, he z⟩, Continuous.subtype_mk ((dl_cont D.a).comp ((continuous_const (y := D.rt (-1))).prodMk continuous_subtype_val)) he⟩
  have hs : ∀ (t : I) (z : U), ((1 - t : ℝ) * eval z.1 D.g + (t : ℝ) * (-1) : ℂ).re < 0 := fun t z => by
    have h1 : ((1 - t : ℝ) * eval z.1 D.g + (t : ℝ) * (-1) : ℂ).re = (1 - t : ℝ) * (eval z.1 D.g).re - t := by
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; simp; ring
    rw [h1]
    have h2 : (eval z.1 D.g).re < 0 := z.2
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_nonneg_of_nonpos_of_nonpos (by linarith [t.2.2] : (t : ℝ) - 1 ≤ 0) h2.le
      nlinarith
  refine ⟨⟨f, e, ⟨ContinuousMap.Homotopy.symm ⟨⟨fun p => ⟨dl D.a (D.rt ((1 - p.1 : ℝ) * eval p.2.1 D.g + (p.1 : ℝ) * (-1)) * (D.rt (eval p.2.1 D.g))⁻¹) p.2.1, ?_⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩, ?_⟩⟩
  · show (eval _ D.g).re < 0
    rw [hv _ _ (hs p.1 p.2) p.2.2]; exact hs p.1 p.2
  · refine Continuous.subtype_mk ((dl_cont D.a).comp (Continuous.prodMk (Continuous.mul ?_ (rc.comp continuous_snd)) (continuous_subtype_val.comp continuous_snd))) _
    refine D.rt_cont.comp_continuous ?_ fun p => hs p.1 p.2
    have h1 : Continuous fun p : I × U => ((p.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun p : I × U => (((1 - p.1 : ℝ)) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    exact (h2.mul (hgc.comp (continuous_subtype_val.comp continuous_snd))).add (h1.mul continuous_const)
  · refine Subtype.ext ?_
    simp [mul_inv_cancel₀ (D.rt_ne _), dl_one]
  · refine Subtype.ext ?_
    show dl D.a _ z.1 = dl D.a (D.rt (-1)) (dl D.a (D.rt (eval z.1 D.g))⁻¹ z.1)
    rw [dl_mul]; simp
  · have h1 : f.comp e = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      show dl D.a (D.rt (eval (dl D.a (D.rt (-1)) z.1) D.g))⁻¹ (dl D.a (D.rt (-1)) z.1) = z.1
      rw [eval_dl D.hg, D.rt_pow hm1, z.2, mul_one, dl_mul, inv_mul_cancel₀ (D.rt_ne _), dl_one]
    rw [h1]

/-- **the level is the compact sublevel** -/
theorem level_eq {ε : ℝ} (hε : 0 < ε) (h : ∀ z, -(2 * ε) ≤ D.F z → D.F z < 0 → fderiv ℝ D.F z ≠ 0) :
    Nonempty ({z | D.F z ≤ -ε} ≃ₕ {z : Fin n → ℂ // eval z D.g = 1}) := by
  obtain ⟨H, hH, h0, hm, hl⟩ := below D.F_cd (a := -ε) (by linarith) (fun b _ => (D.F_compact b).of_isClosed_subset
    ((isClosed_le continuous_const D.F_cd.continuous).inter (isClosed_le D.F_cd.continuous continuous_const)) fun x hx => hx.2)
    (fun x h1 h2 => h x (by linarith) h2)
  have h1 : {z | D.F z ≤ -ε} ⊆ {z | D.F z < 0} := fun z hz => by
    have h3 : D.F z ≤ -ε := hz
    show D.F z < 0
    linarith
  have h2 : Nonempty ({z | D.F z ≤ -ε} ≃ₕ {z | D.F z < 0}) :=
    ⟨ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction h1 (fun p => H (p.1, p.2))
      (hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)) fun p => ⟨mem_univ _, p.2.2⟩)
      (fun p => (hm _ _ p.1.2.1 p.1.2.2 p.2.2).trans_lt p.2.2) (fun z => h0 _ z.2) (fun z => hl _ z.2)
      (fun t z hz => (hm _ _ t.2.1 t.2.2 z.2).trans hz)⟩
  obtain ⟨e1⟩ := h2
  obtain ⟨e2⟩ := D.neg_half
  obtain ⟨e3⟩ := D.half_level
  exact ⟨(e1.trans e2).trans e3⟩

end Dt
end WLevel
end
end
