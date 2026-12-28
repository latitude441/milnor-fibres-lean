/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.UpComplNull
import Library.MilnorSteps.StDerivBdd
import Library.MilnorSteps.ImEqOfReal
import Library.MilnorSteps.ResSingle
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Section 8.2, text: the coefficients of `g_∞` and `g_0`, and the function `u = |Im F|`

PRINTED TEXT (Section 8.2, before Lemma 8.7): "The `b_k` are symmetric polynomials in the `x_k²`, and `b_k = 0` unless `k ≡ N` modulo `2`. For `k = -m+2j` with `0 ≤ j ≤ m-1`, `a_k = i^{nm} Σ_{j_1+…+j_n = j} ∏_l binom(m/2, j_l) (-1)^{j_l} x_l^{m-2j_l}`, and `a_k = 0` for even `k`." After Lemma 8.7: "`r_2 = 0` if `n` is odd"; "If `0` is a pole, then `m ≥ 3`, since for `m = 1` the number `r_1` is `i^n ∏ x_k ≠ 0`"; "Two values of `F(p)`, for two paths or two choices of signs, differ by a sign and a real number. So `u(p) = |Im F(p)|` is a well-defined continuous function on `ℂ \ 𝒫`, and `u = 0` at all zeros. Outside the zeros `F` is a local coordinate."

HAND PROOF. (Series) The series `(1 - q²)^{m/2}` is the binomial series of `m/2` at `-q²`: both have the square `(1 - q²)^m` and the constant term `1`. So its coefficient at `q^{2j}` is `binom(m/2, j)(-1)^j`, and it is `0` at odd powers. The product formula for the coefficients gives `a_k`, where a term with an odd index is `0`; the parity of `b_k` and `a_k` follows because the products are series in `q²`. If some `x_l = 0` and `k ≤ -1`, then `2j < m`, all exponents `m - 2j_l` are positive, and both sides are `0`. For odd `n`, `N = m(n-1)` is even, so `b_{-1} = 0`. For `m = 1` the coefficient `a_{-1}` is the lowest one, `i^n ∏ x_k`.
(Height) Let `v`, `v'` be the integrals over two paths from zeros to `p`. For `x ∈ Π` the integral over the path `δ⁻¹ δ'` between zeros, with the signs that fit at `p`, is real, so `|Im v| = |Im v'|`; thus `v' = ± v + r`, `r` real. Near a point with `φ ≠ 0` a primitive `G` of a holomorphic root of `φ` has `u = |Im G|` and `G' ≠ 0`, so `G` is a local coordinate, and `{u = 0}` is there the inverse image of the real line. The zeros are among `0, ± x_k`.

FIDELITY. `bb m x k`, `aa m x k` are the coefficients `b_k`, `a_k` of (8.2) in the library (`PLZ1`); if some `x_k = 0` the paper uses `a_k = 0` for `k ≤ -1` only, and this is the range of the first theorem in that case. `binom(m/2, j)` is `Ring.choose (m/2 : ℚ) j`. `FromZero φ 𝒫 p v` says that `v` is the integral of a branch of `√φ` over a path from a zero of `φ` to `p` that has no zero in its interior and avoids `𝒫`; `upot` is `u`. A path that passes through zeros has, before its last zero, pieces with real integrals. The word "graph" is proved at the points of `{u = 0}` that are not zeros of `φ` (there the set is a line in the local coordinate `F`); the finite number of the vertices is proved; the local form of `{u = 0}` at a zero is NOT stated here; it is in the module HeightGraph, with the paths from a fixed zero. The module CoefficientForms has the other clauses on `b_k` and `a_k`. No cited theorem.

Reader verdicts:
- `coefficients`: WEAKER, Section 8.2, the text from (8.2) to (8.5): Given: b_k = 0 for the wrong parity, a_k = 0 for even k, formula (8.3), r_2 = 0 for odd n, r_1 = i^n prod x_k not 0 for m = 1. Missing: b_k is a symmetric polynomial in the x_k^2; for k <= -1 a_k is divisible by prod x_l and W(D_n)-invariant; (8.5).
- `height`: WEAKER, Section 8.2, the function u before Lemma 8.8: Given: values agree up to sign and a real number, u is continuous, u = 0 at the zeros, finitely many zeros, a local coordinate (without r_1 = r_2 = 0). Missing: a path from a zero to each p exists (u is set to 0 where there is none); paths from the fixed zero z_0 that pass through other zeros; {u = 0} is a locally finite graph with analytic edges and vertices at the zeros.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.AreaSteps
open DNPOS hiding phi
open PLZ1 Complex Set Filter Topology Metric
variable {n : ℕ}

theorem ser_exp (m : ℕ) : ser m = PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℂ ((m : ℚ) / 2))) := by
  have h1 : (PowerSeries.binomialSeries ℂ ((m : ℚ) / 2)) ^ 2 = (1 + PowerSeries.X) ^ m := by
    rw [sq, ← PowerSeries.binomialSeries_add, add_halves, PowerSeries.binomialSeries_nat]
  have h2 : (ser m) ^ 2 = (PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℂ ((m : ℚ) / 2)))) ^ 2 := by
    rw [ser_sq, ← map_pow, ← map_pow, h1, map_pow, map_pow, map_add, map_add, map_one, map_one, PowerSeries.rescale_X, map_mul, PowerSeries.expand_C, PowerSeries.expand_X, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · exfalso
    have := congrArg PowerSeries.constantCoeff h
    rw [ser_const, map_neg, PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff] at this
    norm_num at this

theorem ser_two (m j : ℕ) : PowerSeries.coeff (2 * j) (ser m) = ((Ring.choose ((m : ℚ) / 2) j : ℚ) : ℂ) * (-1) ^ j := by
  rw [ser_exp, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, Rat.smul_one_eq_cast, mul_comm]
theorem ser_odd (m : ℕ) {i : ℕ} (h : ¬ 2 ∣ i) : PowerSeries.coeff i (ser m) = 0 := by
  rw [ser_exp, PowerSeries.coeff_expand_of_not_dvd _ _ _ h]

/-- a product of series in `q²` is a series in `q²` -/
theorem prod_odd (f : Fin n → PowerSeries ℂ) (hf : ∀ k i, ¬ 2 ∣ i → PowerSeries.coeff i (f k) = 0) {i : ℕ} (h : ¬ 2 ∣ i) : PowerSeries.coeff i (∏ k, f k) = 0 := by
  classical
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_contra h0
  refine h ?_
  rw [← (Finset.mem_finsuppAntidiag.1 hl).1]
  exact Finset.dvd_sum fun k _ => by
    by_contra hk
    exact h0 (Finset.prod_eq_zero (Finset.mem_univ k) (hf k _ hk))

theorem b_parity (m : ℕ) (x : Fin n → ℂ) (k : ℤ) (h : ¬ (2 : ℤ) ∣ ((m * (n - 1) : ℕ) : ℤ) - k) : bb m x k = 0 := by
  unfold bb useries
  split_ifs with h1
  · refine prod_odd _ (fun k i hi => by rw [PowerSeries.coeff_rescale, ser_odd m hi, mul_zero]) ?_
    omega
  · rfl
theorem a_parity {m : ℕ} (hm : Odd m) (x : Fin n → ℂ) (k : ℤ) (h : Even k) : aa m x k = 0 := by
  unfold aa vseries
  split_ifs with h1
  · rw [prod_odd _ (fun k i hi => by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, ser_odd m hi, mul_zero, mul_zero]), mul_zero]
    obtain ⟨a, rfl⟩ := hm
    obtain ⟨b, rfl⟩ := h
    omega
  · rfl

theorem a_formula (m : ℕ) (x : Fin n → ℂ) (j : ℕ) (h : zc x = 0 ∨ 2 * j < m) :
    aa m x (-(m : ℤ) + 2 * j) = I ^ (n * m) * ∑ l ∈ (Finset.univ : Finset (Fin n)).piAntidiag j, ∏ i, ((Ring.choose ((m : ℚ) / 2) (l i) : ℚ) : ℂ) * (-1) ^ (l i) * x i ^ ((m : ℤ) - 2 * l i) := by
  classical
  by_cases hz : zc x = 0
  · have hx : ∀ i, x i ≠ 0 := fun i hi => (zc_pos_iff x).2 ⟨i, hi⟩ hz
    unfold aa vseries
    rw [if_pos ⟨by omega, hz⟩, show (-(m : ℤ) + 2 * j + m).toNat = 2 * j by omega, PowerSeries.coeff_prod]
    congr 1
    symm
    refine Finset.sum_of_injOn (fun l => Finsupp.equivFunOnFinite.symm fun i => 2 * l i) ?_ ?_ ?_ ?_
    · intro a _ b _ hab
      funext i
      have := DFunLike.congr_fun hab i
      simpa using this
    · intro l hl
      have := (Finset.mem_piAntidiag.1 hl).1
      refine Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩)
      rw [← this, Finset.mul_sum]; rfl
    · intro l hl hn
      by_contra h0
      have hd : ∀ i, 2 ∣ l i := fun i => by
        by_contra hi
        refine h0 (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, ser_odd m hi, mul_zero, mul_zero]
      refine hn ⟨fun i => l i / 2, Finset.mem_coe.2 (Finset.mem_piAntidiag.2 ⟨?_, fun i _ => Finset.mem_univ i⟩), Finsupp.ext fun i => Nat.mul_div_cancel' (hd i)⟩
      have h2 : Finset.univ.sum (fun i => 2 * (l i / 2)) = 2 * j := by
        rw [← (Finset.mem_finsuppAntidiag.1 hl).1]; exact Finset.sum_congr rfl fun i _ => Nat.mul_div_cancel' (hd i)
      rw [← Finset.mul_sum] at h2
      exact Nat.eq_of_mul_eq_mul_left two_pos h2
    · intro l _
      refine Finset.prod_congr rfl fun i _ => ?_
      show _ = PowerSeries.coeff (2 * l i) _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, ser_two, zpow_sub₀ (hx i), zpow_natCast, show (2 * (l i : ℤ)) = ((2 * l i : ℕ) : ℤ) by push_cast; ring, zpow_natCast, inv_pow]
      ring
  · have hj := h.resolve_left hz
    obtain ⟨i, hi⟩ := (zc_pos_iff x).1 hz
    rw [aa_zero m x _ ⟨i, hi⟩, Finset.sum_eq_zero, mul_zero]
    intro l hl
    have h1 : l i ≤ j := by
      rw [← (Finset.mem_piAntidiag.1 hl).1]; exact Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ (by omega), mul_zero])

/-- **Section 8.2, text before Lemma 8.7 and the residues.** -/
theorem coefficients (m : ℕ) (hm : Odd m) (x : Fin n → ℂ) :
    (∀ k : ℤ, ¬ k ≡ ((m * (n - 1) : ℕ) : ℤ) [ZMOD 2] → bb m x k = 0) ∧ (∀ k : ℤ, Even k → aa m x k = 0) ∧
    (∀ j : ℕ, zc x = 0 ∨ 2 * j < m →
      aa m x (-(m : ℤ) + 2 * j) = I ^ (n * m) * ∑ l ∈ (Finset.univ : Finset (Fin n)).piAntidiag j, ∏ i, ((Ring.choose ((m : ℚ) / 2) (l i) : ℚ) : ℂ) * (-1) ^ (l i) * x i ^ ((m : ℤ) - 2 * l i)) ∧
    (Odd n → bb m x (-1) = 0) ∧
    (zc x = 0 → aa 1 x (-1) = I ^ n * ∏ i, x i ∧ aa 1 x (-1) ≠ 0) := by
  refine ⟨fun k hk => b_parity m x k fun h => hk (Int.modEq_iff_dvd.2 h), fun k hk => a_parity hm x k hk, fun j h => a_formula m x j h, fun hn => b_parity m x (-1) ?_, fun hz => ?_⟩
  · obtain ⟨a, rfl⟩ := hn
    rw [show m * (2 * a + 1 - 1) = 2 * (m * a) by rw [Nat.add_sub_cancel]; ring]
    push_cast; omega
  · have h := aa_low_val (m := 1) x hz
    have h1 := aa_bot 1 x hz
    simp only [Nat.cast_one, mul_one, pow_one] at h h1
    exact ⟨h, h1⟩

/-- **Section 8.2, the function `u`.** -/
theorem height {m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) :
    -- two values of `F(p)` differ by a sign and a real number, and `u(p)` is `|Im F(p)|` for each of them
    (∀ p, phi m x p ≠ 0 → ∀ v, FromZero (phi m x) (pole x) p v → upot (phi m x) (pole x) p = |v.im| ∧
      ∀ v', FromZero (phi m x) (pole x) p v' → ∃ s r : ℝ, (s = 1 ∨ s = -1) ∧ v' = s * v + r) ∧
    -- `u` is continuous, and `0` at the zeros
    ContinuousOn (upot (phi m x) (pole x)) (pole x)ᶜ ∧ (∀ p ∉ pole x, phi m x p = 0 → upot (phi m x) (pole x) p = 0) ∧
    -- there are finitely many zeros
    {p | p ∉ pole x ∧ phi m x p = 0}.Finite ∧
    -- outside the zeros `F` is a local coordinate `e`, `u = |Im e|`, and `{u = 0}` is the inverse image of the real line
    ∀ p₀ ∉ pole x, phi m x p₀ ≠ 0 → ∃ (e : OpenPartialHomeomorph ℂ ℂ) (g : ℂ → ℂ), p₀ ∈ e.source ∧ ∀ p ∈ e.source, p ∉ pole x ∧ HasDerivAt e (g p) p ∧ g p ^ 2 = phi m x p ∧ g p ≠ 0 ∧
      upot (phi m x) (pole x) p = |(e p).im| ∧ (upot (phi m x) (pole x) p = 0 ↔ (e p).im = 0) := by
  have hP := pot_phi hm hx hx0
  refine ⟨fun p hp v hv => ⟨upot_eq hx hp hv, fun v' hv' => ?_⟩, fun p hp => (hP.contAt hp).continuousWithinAt, fun p hp h => (hP.zero p hp h).1, ?_, fun p₀ h0 h1 => ?_⟩
  · rcases abs_eq_abs.1 (im_eq_of_real hx hp hv' hv) with h | h
    · refine ⟨1, (v' - v).re, Or.inl rfl, Complex.ext ?_ ?_⟩
      · simp
      · simp [h]
    · refine ⟨-1, (v' + v).re, Or.inr rfl, Complex.ext ?_ ?_⟩
      · simp
      · simp [h]
  · refine ((Set.finite_singleton (0 : ℂ)).union ((Set.finite_range x).union (Set.finite_range fun k => - x k))).subset ?_
    rintro p ⟨-, hp⟩
    by_cases h : p = 0
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := (phi_eq_zero_iff hm x h).1 hp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with hk | hk
      · exact Or.inr (Or.inl ⟨k, hk.symm⟩)
      · exact Or.inr (Or.inr ⟨k, hk.symm⟩)
  · obtain ⟨r, hr, G, g, hG⟩ := hP.loc p₀ h0 h1
    have hb : ball p₀ r ∈ 𝓝 p₀ := ball_mem_nhds p₀ hr
    have hg : ∀ p ∈ ball p₀ r, g p ≠ 0 := fun p hp h => (hG p hp).2.1 (by rw [← (hG p hp).2.2.2.1, h]; ring)
    have hs : HasStrictDerivAt G (g p₀) p₀ := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Filter.eventually_of_mem hb fun p hp => (hG p hp).2.2.1) (hG p₀ (mem_ball_self hr)).2.2.2.2.1.continuousAt
    have hs' := hs.hasStrictFDerivAt_equiv (hg p₀ (mem_ball_self hr))
    let e := (hs'.toOpenPartialHomeomorph G).restrOpen (ball p₀ r) isOpen_ball
    refine ⟨e, g, ⟨hs'.mem_toOpenPartialHomeomorph_source, mem_ball_self hr⟩, fun p hp => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hG p hp.2
    refine ⟨a1, a3, a4, hg p hp.2, a6, ?_⟩
    rw [a6]; exact abs_eq_zero
end MilnorFibres.AreaSteps
end
#print axioms MilnorFibres.AreaSteps.coefficients
#print axioms MilnorFibres.AreaSteps.height
