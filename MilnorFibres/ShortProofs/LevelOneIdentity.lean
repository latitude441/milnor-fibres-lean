/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.MilnorLevels.LevelOneReduction
import Library.MilnorTools.ProdOtherColourFundW
import Library.MilnorTools.BasisOfTri
import Library.MilnorTools.GCSimple
import Library.MilnorTools.SegSwapE

/-!
# Level one: the identity is not a possible choice of the map `Ψ` for `B_n`, `n ≥ 79`, and `D_n`, `n ≥ 80`

PRINTED TEXT. Let `m = 1`, and let `W` be of type `B_n` with `n ≥ 79` or of type `D_n` with `n ≥ 80`. Then no `W`-invariant form of degree `h + 2` has positive real part on `C_1 ∖ {0}`. So for these groups the hypothesis of Remark 9.3 does not hold with `Ψ = id`.

HAND PROOF of `LVONEID.no_form`. Put `N = (h+2)/2`, `ω = π/N`, `r = N - 2`; then `N ≥ 80`.
1. Orthonormal vectors (`ARM`). The long arm of the diagram has nodes `a_0, …, a_(r-1)` with simple bonds, `a_0` an end node. Let `e_k` be the vector `l_x` of the `k`-th place of `a_0`. The mesh relations give `l_x = e_k + … + e_(k+i)` and `d_x = e_k - e_(k+i+1)` at the node `a_i`,
   and `e_(k+r+1) = -e_k`. From `⟨d_x, l_x⟩ = 1` the vectors `e_0, …, e_r` are orthonormal. The reflections in `e_j - e_k` and in `e_j + e_k` are in `W`.
2. Points of the cone. Let `f` be an invariant form of degree `2N` with positive real part on `C_1 ∖ {0}`, and `F(z) = f(e_0 + e_1 + z(e_2 + e_3))`. The reflections give `F(-z) = F(z)` and `z^(2N) F(1/z) = F(z)`. Pairs of places of `a_1`, and of `a_1` and `a_3`, with compatible labels give, with one sign,
   `Re F > 0` at `e^(iqω)`, `3 ≤ q ≤ N - 3`, at `1 + b` and at `1 + b e^(±iω)`, `b ≥ 0`. The mean of `F(z)` and the conjugate of `F(z̄)` is `g(z) = ∑ c_j z^(2j)` with real `c_j = c_(N-j)` and the same positivity.
3. The analytic theorem (`IdForm.core`): such a `g` does not exist for `N ≥ 80`. The interpolation at the `2N`-th roots of unity writes `g(z)` with `X = z + 1/z` as a product with `∑_q G_q/(X² - s_q)`, `s_q = 4 cos²(qω)`, `G_q = g(e^(iqω))`. After the factor `(X² - s_1)(X² - s_2)` is taken out, all
   weights `b_q` are `≥ 0`. The points `z > 1` give a lower bound that is linear in `X²` plus the sum. The two points `z_a = 1 + e^(iω)/(2k)` and `z_c = 1 + 2k e^(iω)`, `k = cos(ω/3)`, have `z^(2N)` with the arguments `2π/3` and `4π/3` and give two upper bounds. The sum of these two minus twice the lower bound at the
   middle point contradicts the convexity of `1/y` for `N ≥ 80`.
4. For `B_n` the arm has `r = n - 1` nodes and for `D_n` it has `r = n - 2` nodes; in both cases `h = 2(r+1)` (`ARM.typeB`, `ARM.typeD`).
The difference between this proof and the Lean proof: `e_(k+r+1) = -e_k` follows in print from `l_(x[1]) = -l_x`, and in Lean from the mesh relations at the last nodes.

FIDELITY. See the comment of `LVONEID.no_form`. No published theorem is a hypothesis, and there is no case check over a group.
Reader. A separate AI reader compared the Lean statement, without its proof, with the printed text: SAME. The second printed sentence is not in the Lean statement; it follows at once.
-/

section Core1
set_option autoImplicit false
set_option linter.unusedVariables false
open Finset
namespace IdForm
noncomputable section

/-- the restriction of a form to the points `(1, 1, z, z, 0, …, 0)` -/
def g (N : ℕ) (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑ j ∈ range (N + 1), (c j : ℂ) * z ^ (2 * j)

theorem root_sum {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (e : ℕ) :
    ∑ q ∈ range n, (ζ ^ q) ^ e = if n ∣ e then (n : ℂ) else 0 := by
  have h : ∀ q, (ζ ^ q) ^ e = (ζ ^ e) ^ q := fun q => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [h]
  split_ifs with hd
  · rw [(hζ.pow_eq_one_iff_dvd e).2 hd]; simp
  · have h1 : ζ ^ e ≠ 1 := fun h1 => hd ((hζ.pow_eq_one_iff_dvd e).1 h1)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

theorem pole_sum {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {z : ℂ} (hz : z ^ n ≠ 1) {k : ℕ} (hk : k < n) :
    ∑ q ∈ range n, (ζ ^ q) ^ (k + 1) / (z - ζ ^ q) = n * z ^ k / (z ^ n - 1) := by
  have hn : 0 < n := by omega
  have hz1 : z ^ n - 1 ≠ 0 := sub_ne_zero.2 hz
  have h1 : ∀ q, (ζ ^ q) ^ (k + 1) / (z - ζ ^ q) = (∑ m ∈ range n, z ^ m * (ζ ^ q) ^ (k + n - m)) / (z ^ n - 1) := fun q => by
    have e1 : (ζ ^ q) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have e2 : z - ζ ^ q ≠ 0 := fun h => hz (by rw [sub_eq_zero.1 h, e1])
    have e3 := geom_sum₂_mul z (ζ ^ q) n
    rw [e1] at e3
    rw [div_eq_div_iff e2 hz1, ← e3, ← mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := Finset.mem_range.1 hm
    rw [show k + n - m = (k + 1) + (n - 1 - m) by omega, pow_add]; ring
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  simp only [← Finset.mul_sum, root_sum hn hζ]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left (by rw [show k + n - k = n by omega])]; ring
  · intro m hm hmk
    have := Finset.mem_range.1 hm
    rw [ite_eq_right, mul_zero]
    rintro ⟨d, hd⟩
    have d1 : d < 2 := by
      by_contra h; push Not at h
      have h3 : n * 2 ≤ n * d := Nat.mul_le_mul_left n h
      omega
    have d2 : 0 < d := by rcases Nat.eq_zero_or_pos d with h | h; · subst h; omega
                          · exact h
    obtain rfl : d = 1 := by omega
    omega
  · intro h; exact absurd (Finset.mem_range.2 hk) h

variable {N : ℕ} {c : ℕ → ℝ}

theorem g_neg (z : ℂ) : g N c (-z) = g N c z := by
  unfold g; refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_mul, neg_sq, ← pow_mul]

theorem g_inv (hN : 0 < N) (hs : ∀ j ≤ N, c (N - j) = c j) {η : ℂ} (h : η ^ (2 * N) = 1) : g N c η⁻¹ = g N c η := by
  unfold g
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [show N + 1 - 1 - j = N - j by omega, hs j (by omega)]
  congr 1
  rw [inv_pow]
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← pow_add, show 2 * j + 2 * (N - j) = 2 * N by omega, h]

theorem root_pow {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (q : ℕ) : (ζ ^ q) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem pole_g (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * N)) {z : ℂ} (hz : z ^ (2 * N) ≠ 1) :
    ∑ q ∈ range (2 * N), g N c (ζ ^ q) * (ζ ^ q / (z - ζ ^ q)) = (2 * N : ℂ) * (g N c z - c N * z ^ (2 * N) + c N) / (z ^ (2 * N) - 1) := by
  have e : ∀ q, g N c (ζ ^ q) * (ζ ^ q / (z - ζ ^ q)) =
      ∑ j ∈ range N, (c j : ℂ) * ((ζ ^ q) ^ (2 * j + 1) / (z - ζ ^ q)) + c N * ((ζ ^ q) ^ (0 + 1) / (z - ζ ^ q)) := fun q => by
    unfold g
    rw [Finset.sum_range_succ, root_pow hζ, add_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    · ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [pole_sum hζ hz (by omega : 0 < 2 * N), Finset.sum_congr rfl fun j hj => by rw [pole_sum hζ hz (by have := Finset.mem_range.1 hj; omega : 2 * j < 2 * N)]]
  have h2 : ∑ j ∈ range N, (c j : ℂ) * (((2 * N : ℕ) : ℂ) * z ^ (2 * j) / (z ^ (2 * N) - 1)) = ((2 * N : ℕ) : ℂ) * (∑ j ∈ range N, (c j : ℂ) * z ^ (2 * j)) / (z ^ (2 * N) - 1) := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  unfold g
  rw [Finset.sum_range_succ, pow_zero]
  push_cast
  ring

theorem sum_g (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * N)) : ∑ q ∈ range (2 * N), g N c (ζ ^ q) = (2 * N : ℂ) * (c 0 + c N) := by
  unfold g
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, root_sum (by omega : 0 < 2 * N) hζ]
  rw [Finset.sum_range_succ, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hN)]
  · rw [ite_eq_left (by simp), ite_eq_left dvd_rfl]; push_cast; ring
  · intro j hj hj0
    have := Finset.mem_range.1 hj
    rw [ite_eq_right, mul_zero]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- the first interpolation formula -/
theorem ident1 (hN : 0 < N) (hs : ∀ j ≤ N, c (N - j) = c j) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * N)) {z : ℂ} (h0 : z ≠ 0) (hz : z ^ (2 * N) ≠ 1) :
    (4 * N : ℂ) * g N c z = (z - z⁻¹) * (z ^ (2 * N) - 1) * ∑ q ∈ range (2 * N), g N c (ζ ^ q) / (z + z⁻¹ - (ζ ^ q + (ζ ^ q)⁻¹)) := by
  have hz1 : z ^ (2 * N) - 1 ≠ 0 := sub_ne_zero.2 hz
  have hζ' : IsPrimitiveRoot ζ⁻¹ (2 * N) := hζ.inv
  have r0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 : ∀ q, (z - z⁻¹) * (g N c (ζ ^ q) / (z + z⁻¹ - (ζ ^ q + (ζ ^ q)⁻¹))) =
      g N c (ζ ^ q) + g N c (ζ ^ q) * (ζ ^ q / (z - ζ ^ q)) + g N c (ζ⁻¹ ^ q) * (ζ⁻¹ ^ q / (z - ζ⁻¹ ^ q)) := fun q => by
    rw [inv_pow, g_inv hN hs (root_pow hζ q)]
    have e0 : ζ ^ q ≠ 0 := pow_ne_zero _ r0
    have e1 : z - ζ ^ q ≠ 0 := fun h => hz (by rw [sub_eq_zero.1 h, root_pow hζ])
    have e2 : z * ζ ^ q - 1 ≠ 0 := fun h => hz (by
      rw [eq_div_of_mul_eq e0 (sub_eq_zero.1 h), div_pow, one_pow, root_pow hζ, div_one])
    have e3 : z + z⁻¹ - (ζ ^ q + (ζ ^ q)⁻¹) = (z - ζ ^ q) * (z * ζ ^ q - 1) / (z * ζ ^ q) := by field_simp; ring
    have e4 : z - (ζ ^ q)⁻¹ = (z * ζ ^ q - 1) / ζ ^ q := by field_simp
    rw [e3, e4]
    generalize ζ ^ q = η at *
    field_simp
    ring
  have h2 : (z - z⁻¹) * ∑ q ∈ range (2 * N), g N c (ζ ^ q) / (z + z⁻¹ - (ζ ^ q + (ζ ^ q)⁻¹)) =
      ∑ q ∈ range (2 * N), (g N c (ζ ^ q) + g N c (ζ ^ q) * (ζ ^ q / (z - ζ ^ q)) + g N c (ζ⁻¹ ^ q) * (ζ⁻¹ ^ q / (z - ζ⁻¹ ^ q))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => h1 q
  rw [mul_right_comm (z - z⁻¹), h2, Finset.sum_add_distrib, Finset.sum_add_distrib, pole_g hN hζ hz, pole_g hN hζ' hz, sum_g hN hζ]
  have := hs 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at this
  rw [this]
  field_simp
  ring

/-- the interpolation formula in the squares -/
theorem ident (hN : 0 < N) (hs : ∀ j ≤ N, c (N - j) = c j) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * N)) {z : ℂ} (h0 : z ≠ 0) (hz : z ^ (2 * N) ≠ 1)
    (hX : ∀ q, (z + z⁻¹) ^ 2 - (ζ ^ q + (ζ ^ q)⁻¹) ^ 2 ≠ 0) :
    (4 * N : ℂ) * g N c z = (z - z⁻¹) * (z ^ (2 * N) - 1) * (z + z⁻¹) * ∑ q ∈ range (2 * N), g N c (ζ ^ q) / ((z + z⁻¹) ^ 2 - (ζ ^ q + (ζ ^ q)⁻¹) ^ 2) := by
  have a1 := ident1 hN hs hζ h0 hz
  have a2 := ident1 (c := c) hN hs hζ (neg_ne_zero.2 h0) (by rwa [pow_mul, neg_sq, ← pow_mul])
  rw [g_neg, inv_neg, pow_mul, neg_sq, ← pow_mul] at a2
  have e : ∀ q, g N c (ζ ^ q) / ((z + z⁻¹) ^ 2 - (ζ ^ q + (ζ ^ q)⁻¹) ^ 2) * (2 * (z + z⁻¹)) =
      g N c (ζ ^ q) / (z + z⁻¹ - (ζ ^ q + (ζ ^ q)⁻¹)) - g N c (ζ ^ q) / (-z + -z⁻¹ - (ζ ^ q + (ζ ^ q)⁻¹)) := fun q => by
    have h1 := hX q
    rw [show -z + -z⁻¹ - (ζ ^ q + (ζ ^ q)⁻¹) = -((z + z⁻¹) + (ζ ^ q + (ζ ^ q)⁻¹)) by ring]
    generalize g N c (ζ ^ q) = G
    generalize ζ ^ q + (ζ ^ q)⁻¹ = x at *
    generalize z + z⁻¹ = X at *
    have h2 : X - x ≠ 0 := fun h => h1 (by linear_combination (X + x) * h)
    have h3 : X + x ≠ 0 := fun h => h1 (by linear_combination (X - x) * h)
    rw [show X ^ 2 - x ^ 2 = (X - x) * (X + x) by ring, div_neg]
    field_simp
    ring
  have e' := congrArg (fun f => ∑ q ∈ range (2 * N), f q) (funext e)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at e'
  linear_combination (1 / 2 : ℂ) * a1 + (1 / 2 : ℂ) * a2 - (1 / 2 : ℂ) * (z - z⁻¹) * (z ^ (2 * N) - 1) * e'

end
end IdForm
end Core1

section Core2
set_option autoImplicit false
set_option linter.unusedVariables false
open Finset
namespace IdForm
noncomputable section

/-- the value on one point of an edge, after the two free coefficients `α`, `β` are split off -/
theorem pt_ineq {ι : Type} (Q : Finset ι) (G s : ι → ℝ) (s1 s2 σ η τ : ℝ) (L : ℂ) (hs : ∀ q ∈ Q, s q ≤ 4) (h1 : s1 ≤ 4) (h2 : s2 ≤ 4) (hσ : 4 < σ)
    (hL : (L / (((σ : ℂ) + η * Complex.I - s1) * ((σ : ℂ) + η * Complex.I - s2))).re < 0)
    (hτ : (L / (((σ : ℂ) + η * Complex.I - s1) * ((σ : ℂ) + η * Complex.I - s2))).im = τ * (L / (((σ : ℂ) + η * Complex.I - s1) * ((σ : ℂ) + η * Complex.I - s2))).re)
    (hp : 0 < (L * ∑ q ∈ Q, (G q : ℂ) / ((σ : ℂ) + η * Complex.I - s q)).re) :
    (∑ q ∈ Q, G q) * (σ - τ * η) + ∑ q ∈ Q, G q * (s q - s1 - s2) + ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * ((σ - s q + τ * η) / ((σ - s q) ^ 2 + η ^ 2)) < 0 := by
  set S : ℂ := (σ : ℂ) + η * Complex.I with hS
  have ne : ∀ x : ℝ, x ≤ 4 → S - x ≠ 0 := fun x hx h => by
    have := congrArg Complex.re h
    simp [hS] at this; linarith
  have n1 := ne s1 h1
  have n2 := ne s2 h2
  set Λ := L / ((S - s1) * (S - s2)) with hΛ
  set Y : ℂ := (∑ q ∈ Q, (G q : ℂ)) * S + ∑ q ∈ Q, (G q : ℂ) * (s q - s1 - s2) + ∑ q ∈ Q, (G q : ℂ) * ((s q - s1) * (s q - s2)) / (S - s q) with hY
  have e1 : L * ∑ q ∈ Q, (G q : ℂ) / (S - s q) = Λ * Y := by
    have : ∑ q ∈ Q, (G q : ℂ) / (S - s q) = Y / ((S - s1) * (S - s2)) := by
      rw [hY, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun q hq => ?_
      have n3 := ne _ (hs q hq)
      field_simp
      ring
    rw [this, hΛ]; ring
  rw [e1, Complex.mul_re, hτ] at hp
  have h3 : Y.re - τ * Y.im < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg h (neg_nonneg.2 hL.le)]
  have t1 : ∀ q ∈ Q, ((G q : ℂ) * ((s q - s1) * (s q - s2)) / (S - s q)).re - τ * ((G q : ℂ) * ((s q - s1) * (s q - s2)) / (S - s q)).im =
      G q * ((s q - s1) * (s q - s2)) * ((σ - s q + τ * η) / ((σ - s q) ^ 2 + η ^ 2)) := fun q hq => by
    have e : (G q : ℂ) * ((s q - s1) * (s q - s2)) = ((G q * ((s q - s1) * (s q - s2)) : ℝ) : ℂ) := by push_cast; ring
    have d : 0 < (σ - s q) ^ 2 + η ^ 2 := by have := hs q hq; nlinarith [sq_nonneg η, mul_pos (by linarith : 0 < σ - s q) (by linarith : 0 < σ - s q)]
    rw [e, Complex.div_re, Complex.div_im]
    have r1 : (S - s q).re = σ - s q := by simp [hS]
    have r2 : (S - s q).im = η := by simp [hS]
    have r3 : Complex.normSq (S - s q) = (σ - s q) ^ 2 + η ^ 2 := by rw [Complex.normSq_apply, r1, r2]; ring
    rw [r1, r2, r3, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  have c1 : (∑ q ∈ Q, (G q : ℂ)) = ((∑ q ∈ Q, G q : ℝ) : ℂ) := by push_cast; rfl
  have c2 : (∑ q ∈ Q, (G q : ℂ) * (s q - s1 - s2)) = ((∑ q ∈ Q, G q * (s q - s1 - s2) : ℝ) : ℂ) := by push_cast; rfl
  have e3 : Y.re - τ * Y.im = (∑ q ∈ Q, G q) * (σ - τ * η) + ∑ q ∈ Q, G q * (s q - s1 - s2) + ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * ((σ - s q + τ * η) / ((σ - s q) ^ 2 + η ^ 2)) := by
    rw [← Finset.sum_congr rfl t1, Finset.sum_sub_distrib, ← Finset.mul_sum, hY, c1, c2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, Complex.im_sum, hS, Complex.I_re, Complex.I_im]
    ring
  rw [← e3]; exact h3

/-- the same for a real point -/
theorem rl_ineq {ι : Type} (Q : Finset ι) (G s : ι → ℝ) (s1 s2 t : ℝ) (hs : ∀ q ∈ Q, s q ≤ 4) (h1 : s1 ≤ 4) (h2 : s2 ≤ 4) (ht : 4 < t) (hp : 0 < ∑ q ∈ Q, G q / (t - s q)) :
    0 < (∑ q ∈ Q, G q) * t + ∑ q ∈ Q, G q * (s q - s1 - s2) + ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * (1 / (t - s q)) := by
  have e : (∑ q ∈ Q, G q) * t + ∑ q ∈ Q, G q * (s q - s1 - s2) + ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * (1 / (t - s q)) = ((t - s1) * (t - s2)) * ∑ q ∈ Q, G q / (t - s q) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have n3 : t - s q ≠ 0 := by have := hs q hq; linarith
    field_simp
    ring
  rw [e]
  exact mul_pos (mul_pos (by linarith) (by linarith)) hp

/-- one term: `φ(s) ≥ (1 - δ)/(σ' - s)` with `σ' = σ - τη` -/
theorem term_le {σ η τ s δ : ℝ} (hs : s ≤ 4) (hσ : 4 < σ) (h' : 4 < σ - τ * η) (hδ : (1 + τ ^ 2) * η ^ 2 ≤ δ * (σ - 4) ^ 2) (h0 : 0 ≤ δ) :
    (1 - δ) * (1 / (σ - τ * η - s)) ≤ (σ - s + τ * η) / ((σ - s) ^ 2 + η ^ 2) := by
  have p : 0 < σ - τ * η - s := by linarith
  have u : 0 < σ - s := by linarith
  have d : 0 < (σ - s) ^ 2 + η ^ 2 := by positivity
  rw [mul_one_div, div_le_div_iff₀ p d]
  have h1 : (σ - 4) ^ 2 ≤ (σ - s) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h0, mul_nonneg h0 (sq_nonneg η)]

/-- **the three-point inequality** -/
theorem three {ι : Type} (Q : Finset ι) (G s : ι → ℝ) (s1 s2 : ℝ) (hb : ∀ q ∈ Q, 0 ≤ G q * ((s q - s1) * (s q - s2))) (hs : ∀ q ∈ Q, 0 ≤ s q ∧ s q ≤ 4) (h1 : s1 ≤ 4) (h2 : s2 ≤ 4)
    (hR : ∀ t : ℝ, 4 < t → 0 < ∑ q ∈ Q, G q / (t - s q)) {σa ηa τa σc ηc τc : ℝ} (ha : 4 < σa) (hc : 4 < σc) (ha' : 4 < σa - τa * ηa) (hac : σa - τa * ηa < σc - τc * ηc)
    (da : (1 + τa ^ 2) * ηa ^ 2 * (σa - τa * ηa + (σc - τc * ηc)) ^ 2 ≤ (σa - 4) ^ 2 * (σc - τc * ηc - (σa - τa * ηa)) ^ 2)
    (dc : (1 + τc ^ 2) * ηc ^ 2 * (σa - τa * ηa + (σc - τc * ηc)) ^ 2 ≤ (σc - 4) ^ 2 * (σc - τc * ηc - (σa - τa * ηa)) ^ 2)
    (pa : (∑ q ∈ Q, G q) * (σa - τa * ηa) + ∑ q ∈ Q, G q * (s q - s1 - s2) + ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * ((σa - s q + τa * ηa) / ((σa - s q) ^ 2 + ηa ^ 2)) < 0)
    (pc : (∑ q ∈ Q, G q) * (σc - τc * ηc) + ∑ q ∈ Q, G q * (s q - s1 - s2) + ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * ((σc - s q + τc * ηc) / ((σc - s q) ^ 2 + ηc ^ 2)) < 0) : False := by
  set a := σa - τa * ηa with hadef
  set c := σc - τc * ηc with hcdef
  have hsum : 0 < a + c := by linarith
  set δ := ((c - a) / (a + c)) ^ 2 with hδ
  have δ0 : 0 ≤ δ := sq_nonneg _
  have eδ : δ * (a + c) ^ 2 = (c - a) ^ 2 := by rw [hδ]; field_simp
  have da' : (1 + τa ^ 2) * ηa ^ 2 ≤ δ * (σa - 4) ^ 2 := by
    have : 0 < (a + c) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ this
    calc _ ≤ _ := da
      _ = _ := by rw [← eδ]; ring
  have dc' : (1 + τc ^ 2) * ηc ^ 2 ≤ δ * (σc - 4) ^ 2 := by
    have : 0 < (a + c) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ this
    calc _ ≤ _ := dc
      _ = _ := by rw [← eδ]; ring
  have r := rl_ineq Q G s s1 s2 ((a + c) / 2) (fun q hq => (hs q hq).2) h1 h2 (by linarith) (hR _ (by linarith))
  have key : ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * (1 / ((a + c) / 2 - s q)) * 2 ≤
      ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * ((σa - s q + τa * ηa) / ((σa - s q) ^ 2 + ηa ^ 2)) +
      ∑ q ∈ Q, G q * ((s q - s1) * (s q - s2)) * ((σc - s q + τc * ηc) / ((σc - s q) ^ 2 + ηc ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hb q hq)
    obtain ⟨q0, q4⟩ := hs q hq
    refine le_trans ?_ (add_le_add (term_le q4 ha ha' da' δ0) (term_le q4 hc (by rw [← hcdef]; linarith) dc' δ0))
    rw [← hadef, ← hcdef]
    have p : 0 < a - s q := by linarith
    have p' : 0 < c - s q := by linarith
    have p2 : 0 < a - s q + (c - s q) := by linarith
    have e1 : 1 / ((a + c) / 2 - s q) * 2 = 4 / (a - s q + (c - s q)) := by
      rw [show (a + c) / 2 - s q = (a - s q + (c - s q)) / 2 by ring]; field_simp; norm_num
    rw [e1, ← mul_add, div_add_div _ _ p.ne' p'.ne', mul_div_assoc', div_le_div_iff₀ p2 (mul_pos p p')]
    have h3 : (a - s q + (c - s q)) ^ 2 ≤ (a + c) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 δ0
    rw [eδ, show c - a = (c - s q) - (a - s q) by ring] at h4
    generalize a - s q = u at *
    generalize c - s q = v at *
    clear_value δ
    linear_combination h4
  rw [← Finset.sum_mul] at key
  linarith

end
end IdForm
end Core2

section Core3
set_option autoImplicit false
set_option linter.unusedVariables false
open Finset
namespace IdForm
noncomputable section

/-- positive real part and `|Im w| ≤ ε Re w` -/
def Nr (ε : ℝ) (w : ℂ) : Prop := 0 < w.re ∧ |w.im| ≤ ε * w.re

theorem Nr.mul {a b ε : ℝ} {w v : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (h : a + b ≤ ε * (1 - a * b)) (h1 : Nr a w) (h2 : Nr b v) : Nr ε (w * v) := by
  obtain ⟨p, p'⟩ := h1
  obtain ⟨q, q'⟩ := h2
  have pq := mul_pos p q
  have e1 : |w.im * v.im| ≤ (a * b) * (w.re * v.re) := by
    rw [abs_mul]; calc _ ≤ (a * w.re) * (b * v.re) := mul_le_mul p' q' (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : (1 - a * b) * (w.re * v.re) ≤ (w * v).re := by rw [Complex.mul_re]; have := le_abs_self (w.im * v.im); linarith
  refine ⟨lt_of_lt_of_le (mul_pos (by linarith) pq) e2, ?_⟩
  have e3 : |(w * v).im| ≤ (a + b) * (w.re * v.re) := by
    rw [Complex.mul_im]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos p, abs_of_pos q]
    nlinarith [mul_le_mul_of_nonneg_left q' p.le, mul_le_mul_of_nonneg_right p' q.le]
  have ε0 : 0 ≤ ε := by
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_neg_of_pos hn (by linarith : 0 < 1 - a * b)]
  calc _ ≤ _ := e3
    _ ≤ ε * (1 - a * b) * (w.re * v.re) := mul_le_mul_of_nonneg_right h pq.le
    _ = ε * ((1 - a * b) * (w.re * v.re)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 ε0

theorem Nr.inv {ε : ℝ} {w : ℂ} (h : Nr ε w) : Nr ε w⁻¹ := by
  obtain ⟨p, p'⟩ := h
  have n : 0 < Complex.normSq w := Complex.normSq_pos.2 fun h => by rw [h] at p; simp at p
  refine ⟨by rw [Complex.inv_re]; positivity, ?_⟩
  rw [Complex.inv_re, Complex.inv_im, abs_div, abs_neg, abs_of_pos n, mul_div_assoc']
  exact div_le_div_of_nonneg_right p' n.le

theorem tau_ex {U F : ℂ} (h1 : U.re < 0) (h2 : |U.im| ≤ 1.7321 * -U.re) (hF : Nr (1 / 5) F) : (U * F).re < 0 ∧ ∃ τ : ℝ, |τ| ≤ 3 ∧ (U * F).im = τ * (U * F).re := by
  obtain ⟨p, p'⟩ := hF
  have pu : 0 < -U.re * F.re := mul_pos (by linarith) p
  have e1 : |U.im * F.im| ≤ (1.7321 / 5) * (-U.re * F.re) := by
    rw [abs_mul]; calc _ ≤ (1.7321 * -U.re) * (1 / 5 * F.re) := mul_le_mul h2 p' (abs_nonneg _) (by linarith)
      _ = _ := by ring
  have r : (U * F).re ≤ -(1 - 1.7321 / 5) * (-U.re * F.re) := by
    rw [Complex.mul_re]; have := neg_abs_le (U.im * F.im); linarith
  have r0 : (U * F).re < 0 := by nlinarith
  refine ⟨r0, (U * F).im / (U * F).re, ?_, (div_mul_cancel₀ _ r0.ne).symm⟩
  rw [abs_div, abs_of_neg r0, div_le_iff₀ (by linarith)]
  have i1 : |(U * F).im| ≤ (1.7321 + 1 / 5) * (-U.re * F.re) := by
    rw [Complex.mul_im]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_neg h1, abs_of_pos p]
    nlinarith [mul_le_mul_of_nonneg_left p' (by linarith : 0 ≤ -U.re), mul_le_mul_of_nonneg_right h2 p.le]
  nlinarith

/-- the estimates at one point of the edge -/
theorem pt_data {z U : ℂ} {P D C E P1 P2 D1 D2 C0 E0 : ℝ} (hX : z + z⁻¹ = ⟨P * C, D * E⟩) (hY : z - z⁻¹ = ⟨D * C, P * E⟩)
    (hP : P1 ≤ P ∧ P ≤ P2) (hD : D1 ≤ D ∧ D ≤ D2) (hC : C0 ≤ C ∧ C ≤ 1) (hE : 0 ≤ E ∧ E ≤ E0) (p1 : 0 < P1) (d1 : 0 < D1) (c0 : 0 < C0)
    (nX : D2 * E0 ≤ 0.0211 * (P1 * C0)) (nY : P2 * E0 ≤ 0.0342 * (D1 * C0)) (nS : 2 * (P2 * D2) * E0 ≤ 0.0685 * ((P1 * C0) ^ 2 - (D2 * E0) ^ 2 - 4)) (n4 : 4 < (P1 * C0) ^ 2 - (D2 * E0) ^ 2)
    (hU : U.re < 0) (hU' : |U.im| ≤ 1.7321 * -U.re) {s1 s2 : ℝ} (h1 : 0 ≤ s1 ∧ s1 ≤ 4) (h2 : 0 ≤ s2 ∧ s2 ≤ 4) :
    ∃ σ η τ : ℝ, (z + z⁻¹) ^ 2 = (σ : ℂ) + η * Complex.I ∧ |τ| ≤ 3 ∧ (P1 * C0) ^ 2 - (D2 * E0) ^ 2 ≤ σ ∧ σ ≤ P2 ^ 2 ∧ 0 ≤ η ∧ η ≤ 2 * (P2 * D2) * E0 ∧
      ((z - z⁻¹) * U * (z + z⁻¹) / (((σ : ℂ) + η * Complex.I - s1) * ((σ : ℂ) + η * Complex.I - s2))).re < 0 ∧
      ((z - z⁻¹) * U * (z + z⁻¹) / (((σ : ℂ) + η * Complex.I - s1) * ((σ : ℂ) + η * Complex.I - s2))).im =
        τ * ((z - z⁻¹) * U * (z + z⁻¹) / (((σ : ℂ) + η * Complex.I - s1) * ((σ : ℂ) + η * Complex.I - s2))).re := by
  obtain ⟨P1', P2'⟩ := hP
  obtain ⟨D1', D2'⟩ := hD
  obtain ⟨C0', C1'⟩ := hC
  obtain ⟨E0', E1'⟩ := hE
  have pP : 0 < P := by linarith
  have pD : 0 < D := by linarith
  have pC : 0 < C := by linarith
  have pE0 : 0 ≤ E0 := by linarith
  have b1 : P1 * C0 ≤ P * C := mul_le_mul P1' C0' c0.le pP.le
  have b2 : D * E ≤ D2 * E0 := mul_le_mul D2' E1' E0' (by linarith)
  have b3 : D1 * C0 ≤ D * C := mul_le_mul D1' C0' c0.le pD.le
  have b4 : P * E ≤ P2 * E0 := mul_le_mul P2' E1' E0' (by linarith)
  have b5 : P * C ≤ P2 := by nlinarith
  have b6 : 0 ≤ D * E := by positivity
  have b7 : 0 ≤ P * E := by positivity
  have b8 : (P1 * C0) ^ 2 ≤ (P * C) ^ 2 := pow_le_pow_left₀ (by positivity) b1 2
  have b9 : (D * E) ^ 2 ≤ (D2 * E0) ^ 2 := pow_le_pow_left₀ b6 b2 2
  have b10 : (P * C) ^ 2 ≤ P2 ^ 2 := pow_le_pow_left₀ (by positivity) b5 2
  set σ := (P * C) ^ 2 - (D * E) ^ 2 with hσ
  set η := 2 * (P * C) * (D * E) with hη
  have eS : (z + z⁻¹) ^ 2 = (σ : ℂ) + η * Complex.I := by
    rw [hX]; apply Complex.ext
    · simp [pow_two, hσ]
    · simp [pow_two, hη]; ring
  have σ1 : (P1 * C0) ^ 2 - (D2 * E0) ^ 2 ≤ σ := by linarith
  have η0 : 0 ≤ η := by positivity
  have η1 : η ≤ 2 * (P2 * D2) * E0 := by
    have : P * C * (D * E) ≤ P2 * (D2 * E0) := mul_le_mul b5 b2 b6 (by linarith)
    rw [hη]; linarith
  have NX : Nr 0.0211 (z + z⁻¹) := by
    rw [hX]; refine ⟨by positivity, ?_⟩
    show |D * E| ≤ 0.0211 * (P * C)
    rw [abs_of_nonneg b6]; linarith
  have NY : Nr 0.0342 (z - z⁻¹) := by
    rw [hY]; refine ⟨by positivity, ?_⟩
    show |P * E| ≤ 0.0342 * (D * C)
    rw [abs_of_nonneg b7]; linarith
  have NS : ∀ s : ℝ, 0 ≤ s ∧ s ≤ 4 → Nr 0.0685 ((σ : ℂ) + η * Complex.I - s) := fun s hs => by
    have r1 : ((σ : ℂ) + η * Complex.I - s).re = σ - s := by simp
    have r2 : ((σ : ℂ) + η * Complex.I - s).im = η := by simp
    refine ⟨by rw [r1]; linarith [hs.2], ?_⟩
    rw [r1, r2, abs_of_nonneg η0]; linarith [hs.2]
  have N1 : Nr 0.0554 ((z - z⁻¹) * (z + z⁻¹)) := Nr.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) NY NX
  have N2 : Nr 0.1377 (((σ : ℂ) + η * Complex.I - s1)⁻¹ * ((σ : ℂ) + η * Complex.I - s2)⁻¹) := Nr.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (NS s1 h1).inv (NS s2 h2).inv
  have N3 : Nr (1 / 5) (((z - z⁻¹) * (z + z⁻¹)) * (((σ : ℂ) + η * Complex.I - s1)⁻¹ * ((σ : ℂ) + η * Complex.I - s2)⁻¹)) := Nr.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) N1 N2
  obtain ⟨t1, τ, t2, t3⟩ := tau_ex hU hU' N3
  have e : (z - z⁻¹) * U * (z + z⁻¹) / (((σ : ℂ) + η * Complex.I - s1) * ((σ : ℂ) + η * Complex.I - s2)) =
      U * (((z - z⁻¹) * (z + z⁻¹)) * (((σ : ℂ) + η * Complex.I - s1)⁻¹ * ((σ : ℂ) + η * Complex.I - s2)⁻¹)) := by
    rw [div_eq_mul_inv, mul_inv]; ring
  exact ⟨σ, η, τ, eS, t2, σ1, by nlinarith [sq_nonneg (D * E)], η0, η1, by rw [e]; exact t1, by rw [e]; exact t3⟩

/-- `z` and `1/z` in polar form -/
theorem polar {ρ C E : ℝ} (hρ : 0 < ρ) (h : C ^ 2 + E ^ 2 = 1) {z : ℂ} (hz : z = ρ * (C + E * Complex.I)) :
    z + z⁻¹ = ⟨(ρ + ρ⁻¹) * C, (ρ - ρ⁻¹) * E⟩ ∧ z - z⁻¹ = ⟨(ρ - ρ⁻¹) * C, (ρ + ρ⁻¹) * E⟩ := by
  have hi : z⁻¹ = (ρ⁻¹ : ℝ) * (C - E * Complex.I) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [hz]; push_cast
    have h' : (C : ℂ) ^ 2 + (E : ℂ) ^ 2 = 1 := by exact_mod_cast h
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    field_simp
    linear_combination h' - (E : ℂ) ^ 2 * Complex.I_sq
  rw [hi, hz]
  constructor <;> apply Complex.ext <;> simp <;> ring

theorem inv_bd {ρ r1 r2 : ℝ} (h0 : 0 < r1) (h1 : r1 ≤ ρ) (h2 : ρ ≤ r2) : r2⁻¹ ≤ ρ⁻¹ ∧ ρ⁻¹ ≤ r1⁻¹ :=
  ⟨inv_anti₀ (by linarith) h2, inv_anti₀ h0 h1⟩

end
end IdForm
end Core3

section Core4
set_option autoImplicit false
set_option linter.unusedVariables false
open Finset
namespace IdForm
noncomputable section

variable {N : ℕ} {c : ℕ → ℝ}

/-- `exp(iθ)` -/
def ee (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem ee_pow (θ : ℝ) (q : ℕ) : ee θ ^ q = ee (q * θ) := by unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem ee_eq (θ : ℝ) : ee θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by unfold ee; rw [Complex.exp_mul_I]; push_cast; rfl
theorem ee_re (θ : ℝ) : (ee θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
theorem ee_im (θ : ℝ) : (ee θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
theorem ee_inv (θ : ℝ) : (ee θ)⁻¹ = ee (-θ) := by unfold ee; rw [← Complex.exp_neg]; congr 1; push_cast; ring
theorem ee_conj (θ : ℝ) : (starRingEnd ℂ) (ee θ) = (ee θ)⁻¹ := by rw [ee_inv]; apply Complex.ext <;> simp [ee_re, ee_im]
theorem ee_x (θ : ℝ) : ee θ + (ee θ)⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [ee_inv]; apply Complex.ext
  · rw [Complex.add_re, ee_re, ee_re, Real.cos_neg, Complex.ofReal_re]; ring
  · rw [Complex.add_im, ee_im, ee_im, Real.sin_neg, Complex.ofReal_im]; ring

theorem ee_prim (hN : 0 < N) : IsPrimitiveRoot (ee (Real.pi / N)) (2 * N) := by
  have h := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  have e : ee (Real.pi / N) = Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) := by
    unfold ee; congr 1; push_cast
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  rw [e]; exact h

/-- the values at the roots of unity are real -/
theorem g_real (hN : 0 < N) (hs : ∀ j ≤ N, c (N - j) = c j) (q : ℕ) : g N c (ee (Real.pi / N) ^ q) = ((g N c (ee (Real.pi / N) ^ q)).re : ℂ) := by
  have h : (starRingEnd ℂ) (g N c (ee (Real.pi / N) ^ q)) = g N c (ee (Real.pi / N) ^ q) := by
    have h1 : (starRingEnd ℂ) (g N c (ee (Real.pi / N) ^ q)) = g N c ((starRingEnd ℂ) (ee (Real.pi / N) ^ q)) := by
      unfold g
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, Complex.conj_ofReal]
    have h2 : (starRingEnd ℂ) (ee (Real.pi / N) ^ q) = (ee (Real.pi / N) ^ q)⁻¹ := by rw [ee_pow, ee_conj]
    rw [h1, h2, g_inv hN hs (root_pow (ee_prim hN) q)]
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- the squares of the nodes -/
def nd (N q : ℕ) : ℝ := (2 * Real.cos (q * (Real.pi / N))) ^ 2

theorem nd_bd (N q : ℕ) : 0 ≤ nd N q ∧ nd N q ≤ 4 := by
  unfold nd
  exact ⟨sq_nonneg _, by nlinarith [Real.cos_sq_le_one (q * (Real.pi / N))]⟩

theorem ident_re (hN : 0 < N) (hs : ∀ j ≤ N, c (N - j) = c j) {z : ℂ} (h0 : z ≠ 0) (hz : z ^ (2 * N) ≠ 1) (hX : ∀ q, (z + z⁻¹) ^ 2 - (nd N q : ℂ) ≠ 0) :
    (4 * N : ℂ) * g N c z = (z - z⁻¹) * (z ^ (2 * N) - 1) * (z + z⁻¹) * ∑ q ∈ range (2 * N), ((g N c (ee (Real.pi / N) ^ q)).re : ℂ) / ((z + z⁻¹) ^ 2 - (nd N q : ℂ)) := by
  have e : ∀ q : ℕ, (ee (Real.pi / N) ^ q + (ee (Real.pi / N) ^ q)⁻¹) ^ 2 = (nd N q : ℂ) := fun q => by
    rw [ee_pow, ee_x]; unfold nd; push_cast; ring
  rw [ident hN hs (ee_prim hN) h0 hz (fun q => by rw [e]; exact hX q)]
  congr 1
  exact Finset.sum_congr rfl fun q _ => by rw [e, ← g_real hN hs]

theorem nd_add (hN : 0 < N) (q : ℕ) : nd N (q + N) = nd N q := by
  unfold nd
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show ((q + N : ℕ) : ℝ) * (Real.pi / N) = q * (Real.pi / N) + Real.pi by push_cast; field_simp, Real.cos_add_pi]; ring

theorem nd_refl (hN : 0 < N) {q : ℕ} (hq : q ≤ N) : nd N (N - q) = nd N q := by
  unfold nd
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show ((N - q : ℕ) : ℝ) * (Real.pi / N) = Real.pi - q * (Real.pi / N) by push_cast [Nat.cast_sub hq]; field_simp, Real.cos_pi_sub]; ring

theorem nd_le (hN : 6 ≤ N) {p q : ℕ} (hp : p ≤ q) (hq : 2 * q ≤ N) : nd N q ≤ nd N p := by
  unfold nd
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hπ := Real.pi_pos
  have a : 0 ≤ Real.pi / N := by positivity
  have h1 : (p : ℝ) * (Real.pi / N) ≤ q * (Real.pi / N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) a
  have h2 : (q : ℝ) * (Real.pi / N) ≤ Real.pi / 2 := by
    have : (2 * q : ℝ) ≤ N := by exact_mod_cast hq
    rw [mul_div_assoc', div_le_div_iff₀ h0 two_pos]; nlinarith
  have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h1
  have h4 : 0 ≤ Real.cos (q * (Real.pi / N)) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (le_trans (by linarith) (by positivity : 0 ≤ (q : ℝ) * (Real.pi / N))) h2
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem nd_lt (hN : 6 ≤ N) {p q : ℕ} (hp : p < q) (hq : 2 * q ≤ N) : nd N q < nd N p := by
  unfold nd
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hπ := Real.pi_pos
  have a : 0 < Real.pi / N := by positivity
  have h1 : (p : ℝ) * (Real.pi / N) < q * (Real.pi / N) := mul_lt_mul_of_pos_right (by exact_mod_cast hp) a
  have h2 : (q : ℝ) * (Real.pi / N) ≤ Real.pi / 2 := by
    have : (2 * q : ℝ) ≤ N := by exact_mod_cast hq
    rw [mul_div_assoc', div_le_div_iff₀ h0 two_pos]; nlinarith
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h1
  have h4 : 0 ≤ Real.cos (q * (Real.pi / N)) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (le_trans (by linarith) (by positivity : 0 ≤ (q : ℝ) * (Real.pi / N))) h2
  exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

/-- the signs of the terms -/
theorem sg_all (hN : 6 ≤ N) (h1 : ∀ q : ℕ, 3 ≤ q → q + 3 ≤ N → 0 < (g N c (ee (Real.pi / N) ^ q)).re) (h2 : 0 < (g N c 1).re) (q : ℕ) (hq : q < 2 * N) :
    0 ≤ (g N c (ee (Real.pi / N) ^ q)).re * ((nd N q - nd N 1) * (nd N q - nd N 2)) := by
  have hN0 : 0 < N := by omega
  have base : ∀ q : ℕ, q ≤ N → 0 ≤ (g N c (ee (Real.pi / N) ^ q)).re * ((nd N q - nd N 1) * (nd N q - nd N 2)) := by
    have a1 := nd_le hN (by omega : 0 ≤ 1) (by omega)
    have a2 := nd_le hN (by omega : 1 ≤ 2) (by omega)
    have pN : ee (Real.pi / N) ^ N = -1 := by
      rw [ee_pow, mul_div_cancel₀ _ (by exact_mod_cast hN0.ne'), ee_eq]; simp
    intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ (3 ≤ q ∧ q + 3 ≤ N) ∨ q = N - 2 ∨ q = N - 1 ∨ q = N - 0) with rfl | rfl | rfl | ⟨h3, h4⟩ | rfl | rfl | h5
    · rw [pow_zero]; exact mul_nonneg h2.le (mul_nonneg (by linarith) (by linarith))
    · simp
    · simp
    · refine mul_nonneg (h1 q h3 h4).le (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
      all_goals
        have : nd N q ≤ nd N 2 := by
          by_cases h5 : 2 * q ≤ N
          · exact nd_le hN (by omega) h5
          · rw [← nd_refl hN0 (by omega : q ≤ N)]; exact nd_le hN (by omega) (by omega)
        linarith
    · rw [nd_refl hN0 (by omega)]; simp
    · rw [nd_refl hN0 (by omega)]; simp
    · rw [show q = N by omega]
      have e0 := nd_refl hN0 (Nat.zero_le N)
      rw [Nat.sub_zero] at e0
      rw [e0, pN, g_neg]; exact mul_nonneg h2.le (mul_nonneg (by linarith) (by linarith))
  by_cases h : q ≤ N
  · exact base q h
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + N := ⟨q - N, by omega⟩
    have pN : ee (Real.pi / N) ^ N = -1 := by
      rw [ee_pow, mul_div_cancel₀ _ (by exact_mod_cast hN0.ne'), ee_eq]; simp
    rw [nd_add hN0, pow_add, pN, mul_neg_one, g_neg]
    exact base p (by omega)

/-- the real points -/
theorem real_pt (hN : 0 < N) (hs : ∀ j ≤ N, c (N - j) = c j) (h2 : ∀ b : ℝ, 0 ≤ b → 0 < (g N c (1 + b)).re) (t : ℝ) (ht : 4 < t) :
    0 < ∑ q ∈ range (2 * N), (g N c (ee (Real.pi / N) ^ q)).re / (t - nd N q) := by
  set X := √t with hXd
  set Y := √(t - 4) with hYd
  have X2 : X ^ 2 = t := Real.sq_sqrt (by linarith)
  have Y2 : Y ^ 2 = t - 4 := Real.sq_sqrt (by linarith)
  have Y0 : 0 < Y := Real.sqrt_pos.2 (by linarith)
  have X0 : 2 < X := by have : 0 ≤ X := Real.sqrt_nonneg _
                        nlinarith
  set x := (X + Y) / 2 with hx
  have x1 : 1 < x := by rw [hx]; linarith
  have xi : x⁻¹ = (X - Y) / 2 := inv_eq_of_mul_eq_one_left (by rw [hx]; nlinarith)
  have p := h2 (x - 1) (by linarith)
  rw [show (1 : ℂ) + ((x - 1 : ℝ) : ℂ) = (x : ℂ) by push_cast; ring] at p
  have pw : 1 < x ^ (2 * N) := one_lt_pow₀ x1 (by omega)
  have eX : ((x : ℂ) + (x : ℂ)⁻¹) ^ 2 = (t : ℂ) := by
    rw [← Complex.ofReal_inv, xi, hx, ← X2]; push_cast; ring
  have hne : ∀ q, (t : ℂ) - (nd N q : ℂ) ≠ 0 := fun q => by
    have := (nd_bd N q).2
    have h : t - nd N q ≠ 0 := by intro h; linarith
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 h
  have id := ident_re hN hs (z := (x : ℂ)) (by exact_mod_cast (by linarith : x ≠ 0)) (by exact_mod_cast pw.ne') (fun q => by rw [eX]; exact hne q)
  rw [eX] at id
  have id' : (4 * N : ℂ) * g N c x = (((x - x⁻¹) * (x ^ (2 * N) - 1) * (x + x⁻¹) * ∑ q ∈ range (2 * N), (g N c (ee (Real.pi / N) ^ q)).re / (t - nd N q) : ℝ) : ℂ) := by
    rw [id]; push_cast; rfl
  have r := congrArg Complex.re id'
  rw [Complex.ofReal_re, show (4 * N : ℂ) = ((4 * N : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at r
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have r1 : 0 < (4 * N : ℝ) * (g N c x).re := by positivity
  rw [r] at r1
  have : 0 < (x - x⁻¹) * (x ^ (2 * N) - 1) * (x + x⁻¹) := by
    refine mul_pos (mul_pos ?_ (by linarith)) (by positivity)
    rw [xi, hx]; linarith
  exact (mul_pos_iff_of_pos_left this).1 r1

end
end IdForm
end Core4

section Core5
set_option autoImplicit false
set_option linter.unusedVariables false
open Finset
namespace IdForm
noncomputable section

variable {N : ℕ} {c : ℕ → ℝ}

theorem small {N : ℕ} (hN : 80 ≤ N) : ∃ k e : ℝ, k ^ 2 + e ^ 2 = 1 ∧ 0 < k ∧ k ≤ 1 ∧ 0 ≤ e ∧ e ≤ 0.0131 ∧ 0.9999 ≤ k ∧ ee (Real.pi / (3 * N)) = k + e * Complex.I := by
  have h0 : (80 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  have h1 : Real.pi / (3 * N) ≤ 0.0131 := by
    rw [div_le_iff₀ (by positivity)]; have := Real.pi_lt_d4; nlinarith
  have h2 : 0 < Real.pi / (3 * N) := by positivity
  have h3 : Real.sin (Real.pi / (3 * N)) ≤ 0.0131 := (Real.sin_le h2.le).trans h1
  have h4 : 0 ≤ Real.sin (Real.pi / (3 * N)) := Real.sin_nonneg_of_nonneg_of_le_pi h2.le (by have := Real.pi_gt_three; linarith)
  have h5 : 0 < Real.cos (Real.pi / (3 * N)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by have := Real.pi_gt_three; linarith⟩
  have h6 := Real.sin_sq_add_cos_sq (Real.pi / (3 * N))
  refine ⟨_, _, by linarith, h5, Real.cos_le_one _, h4, h3, ?_, ee_eq _⟩
  nlinarith

theorem third : ee (2 * Real.pi / 3) = ⟨-1 / 2, √3 / 2⟩ := by
  apply Complex.ext
  · rw [ee_re, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [ee_im, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem s3 : √3 ≤ 1.7321 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- the size and the direction of `z^(2N) - 1` -/
theorem pow_dir {R : ℝ} (hR : 0 < R) {u : ℂ} (hu : u.re = -1 / 2) (hu' : |u.im| = √3 / 2) : ((R : ℂ) * u - 1).re < 0 ∧ |((R : ℂ) * u - 1).im| ≤ 1.7321 * -((R : ℂ) * u - 1).re := by
  have r : ((R : ℂ) * u - 1).re = -(R / 2 + 1) := by simp [hu]; ring
  have i : ((R : ℂ) * u - 1).im = R * u.im := by simp
  rw [r, i, abs_mul, abs_of_pos hR, hu']
  have := s3
  exact ⟨by linarith, by nlinarith⟩

set_option maxHeartbeats 2000000 in
/-- **The analytic theorem.** Words: let `N ≥ 80`, `ω = π/N`, and let `g(z) = ∑_{j ≤ N} c_j z^(2j)` with real `c_j` and `c_(N-j) = c_j`. It is impossible that
`Re g > 0` at all points `e^(iqω)` with `3 ≤ q ≤ N - 3`, at all points `1 + b` and at all points `1 + b e^(iω)`, `b ≥ 0`.

Hand proof. Put `X = z + 1/z`, `ζ = e^(iω)`, `s_q = 4 cos²(qω)`, `G_q = g(ζ^q)`; these numbers are real. Interpolation at the `2N`-th roots of unity gives
`4N g(z) = (z - 1/z)(z^(2N) - 1) X ∑_{q < 2N} G_q/(X² - s_q)` (`ident`). We have `G_q > 0` for `q ≡ 0` and for `3 ≤ q ≤ N - 3` modulo `N`, so
`b_q = G_q (s_q - s_1)(s_q - s_2) ≥ 0` for all `q` (`sg_all`). With `α = ∑ G_q` and `β = ∑ G_q (s_q - s_1 - s_2)`,
`∑ G_q/(S - s_q) = [αS + β + ∑ b_q/(S - s_q)]/((S - s_1)(S - s_2))`. For real `t > 4` choose `z > 1` with `X² = t`: then `αt + β + ∑ b_q/(t - s_q) > 0`.
Let `φ = π/(3N)`, `k = cos φ`, `w = e^(iφ)`. The points `z_a = 1 + w³/(2k) = ρ_a w`, `ρ_a = (4k² - 1)/(2k)`, and `z_c = 1 + 2k w³ = ρ_c w²`, `ρ_c = 4k² - 1`, are of the third kind, and
`z^(2N)` is a positive number times `e^(2πi/3)`, `e^(4πi/3)`. So `Λ = (z - 1/z)(z^(2N) - 1) X/((S - s_1)(S - s_2))`, `S = X² = σ + iη`, has `Re Λ < 0` and `Im Λ = τ Re Λ` with `|τ| ≤ 3`,
and `Re g(z) > 0` gives `α σ' + β + ∑ b_q (σ - s_q + τη)/((σ - s_q)² + η²) < 0`, `σ' = σ - τη`. Each fraction is at least `(1 - δ)/(σ' - s_q)`, `δ = (1 + τ²)η²/(σ - 4)²`.
Let `t` be the mean of `σ'_a` and `σ'_c`. As `1/(x - s)` is convex and `0 ≤ s_q ≤ 4`, the three inequalities contradict each other if
`(1 + τ²) η² (σ'_a + σ'_c)² ≤ (σ - 4)² (σ'_c - σ'_a)²` at both points (`three`). For `N ≥ 80` this follows from `sin φ ≤ φ ≤ 0.0131`. -/
theorem core (hN : 80 ≤ N) (hs : ∀ j ≤ N, c (N - j) = c j)
    (h1 : ∀ q : ℕ, 3 ≤ q → q + 3 ≤ N → 0 < (g N c (ee (Real.pi / N) ^ q)).re)
    (h2 : ∀ b : ℝ, 0 ≤ b → 0 < (g N c (1 + b)).re)
    (h3 : ∀ b : ℝ, 0 ≤ b → 0 < (g N c (1 + b * ee (Real.pi / N))).re) : False := by
  have hN0 : 0 < N := by omega
  have n0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  obtain ⟨k, e, ke, k0, k1, e0, e1, k9, hw⟩ := small hN
  set w := ee (Real.pi / (3 * N)) with hwd
  have w3 : w ^ 3 = ee (Real.pi / N) := by rw [hwd, ee_pow]; congr 1; push_cast; field_simp
  have wN : w ^ (2 * N) = ee (2 * Real.pi / 3) := by rw [hwd, ee_pow]; congr 1; push_cast; field_simp
  have k2 : 0.99982839 ≤ k ^ 2 := by nlinarith
  have k3 : 0.99991 ≤ k := by nlinarith
  have kc : (k : ℂ) ^ 2 + (e : ℂ) ^ 2 = 1 := by exact_mod_cast ke
  have I2 := Complex.I_sq
  have wq : w ^ 2 + 1 = 2 * k * w := by rw [hw]; linear_combination (e : ℂ) ^ 2 * I2 - kc
  -- the two points
  set ra := (4 * k ^ 2 - 1) / (2 * k) with hra
  set rc := 4 * k ^ 2 - 1 with hrc
  have ra1 : 1.4997 ≤ ra := by rw [hra, le_div_iff₀ (by linarith)]; nlinarith
  have ra2 : ra ≤ 1.5 := by rw [hra, div_le_iff₀ (by linarith)]; nlinarith
  have rc1 : 2.9993 ≤ rc := by rw [hrc]; linarith
  have rc2 : rc ≤ 3 := by rw [hrc]; nlinarith
  set za : ℂ := ra * w with hza
  set zc : ℂ := rc * w ^ 2 with hzc
  have kn : (k : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
  have a1 : (1 : ℂ) + ((1 / (2 * k) : ℝ) : ℂ) * ee (Real.pi / N) = za := by
    rw [← w3, hza, hra, hrc]; push_cast; field_simp
    linear_combination (2 * k + w) * wq
  have c1 : (1 : ℂ) + ((2 * k : ℝ) : ℂ) * ee (Real.pi / N) = zc := by
    rw [← w3, hzc, hrc]; push_cast
    linear_combination (1 + 2 * k * w) * wq
  have pa := h3 (1 / (2 * k)) (by positivity)
  have pc := h3 (2 * k) (by positivity)
  rw [a1] at pa
  rw [c1] at pc
  have ra0 : 0 < ra := by linarith
  have rc0 : 0 < rc := by linarith
  -- directions
  have ua : za ^ (2 * N) - 1 = ((ra ^ (2 * N) : ℝ) : ℂ) * ee (2 * Real.pi / 3) - 1 := by rw [hza, mul_pow, wN]; push_cast; rfl
  have uc : zc ^ (2 * N) - 1 = ((rc ^ (2 * N) : ℝ) : ℂ) * ee (2 * Real.pi / 3) ^ 2 - 1 := by
    have h5 : (w ^ 2) ^ (2 * N) = ee (2 * Real.pi / 3) ^ 2 := by rw [← pow_mul, mul_comm 2 (2 * N), pow_mul, wN]
    rw [hzc, mul_pow, h5]; push_cast; rfl
  have sq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ √3 := Real.sqrt_nonneg _
  have da := pow_dir (R := ra ^ (2 * N)) (by positivity) (u := ee (2 * Real.pi / 3)) (by rw [third]) (by rw [third]; exact abs_of_nonneg (by positivity))
  have dc := pow_dir (R := rc ^ (2 * N)) (by positivity) (u := ee (2 * Real.pi / 3) ^ 2) (by rw [third, pow_two, Complex.mul_re]; dsimp only; linarith)
    (by rw [third, pow_two, Complex.mul_im]; dsimp only; rw [show -1 / 2 * (√3 / 2) + √3 / 2 * (-1 / 2) = -(√3 / 2) by ring, abs_neg]; exact abs_of_nonneg (by positivity))
  rw [← ua] at da
  rw [← uc] at dc
  -- polar forms
  obtain ⟨xa, ya⟩ := polar ra0 ke (z := za) (by rw [hza, hw])
  obtain ⟨xc, yc⟩ := polar rc0 (C := k ^ 2 - e ^ 2) (E := 2 * k * e) (by linear_combination (k ^ 2 + e ^ 2 + 1) * ke) (z := zc) (by
    rw [hzc, hw]; push_cast; linear_combination (rc : ℂ) * (e : ℂ) ^ 2 * I2)
  have ia := inv_bd (by norm_num) ra1 ra2
  have ic := inv_bd (by norm_num) rc1 rc2
  have n1 := nd_bd N 1
  have n2 := nd_bd N 2
  obtain ⟨σa, ηa, τa, Sa, ta, a2, a3, a4, a5, a6, a7⟩ := pt_data (U := za ^ (2 * N) - 1) (P1 := 2.1663) (P2 := 2.1669) (D1 := 0.8327) (D2 := 0.8334) (C0 := 0.9999) (E0 := 0.0131) xa ya
    ⟨by norm_num at ia ⊢; linarith [ia.1], by norm_num at ia ⊢; linarith [ia.2]⟩ ⟨by norm_num at ia ⊢; linarith [ia.2], by norm_num at ia ⊢; linarith [ia.1]⟩ ⟨k9, k1⟩ ⟨e0, e1⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) da.1 da.2 n1 n2
  obtain ⟨σc, ηc, τc, Sc, tc, c2, c3, c4, c5, c6, c7⟩ := pt_data (U := zc ^ (2 * N) - 1) (P1 := 3.3326) (P2 := 3.3335) (D1 := 2.6658) (D2 := 2.6667) (C0 := 0.9996) (E0 := 0.0262) xc yc
    ⟨by norm_num at ic ⊢; linarith [ic.1], by norm_num at ic ⊢; linarith [ic.2]⟩ ⟨by norm_num at ic ⊢; linarith [ic.2], by norm_num at ic ⊢; linarith [ic.1]⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) dc.1 dc.2 n1 n2
  norm_num at a2 a3 a5 c2 c3 c5
  -- positivity of the sums
  have pos : ∀ (z : ℂ) (σ η : ℝ), z ^ (2 * N) - 1 ≠ 0 → z ≠ 0 → 4 < σ → (z + z⁻¹) ^ 2 = (σ : ℂ) + η * Complex.I → 0 < (g N c z).re →
      0 < ((z - z⁻¹) * (z ^ (2 * N) - 1) * (z + z⁻¹) * ∑ q ∈ range (2 * N), ((g N c (ee (Real.pi / N) ^ q)).re : ℂ) / ((σ : ℂ) + η * Complex.I - (nd N q : ℂ))).re := by
    intro z σ η hz z0 hσ hS hp
    have id := ident_re hN0 hs z0 (sub_ne_zero.1 hz) (fun q h => by
      rw [hS] at h
      have := congrArg Complex.re h
      have b := (nd_bd N q).2
      simp at this; linarith)
    rw [hS] at id
    rw [← id, show (4 * N : ℂ) = ((4 * N : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    have : (0 : ℝ) < N := by exact_mod_cast hN0
    positivity
  have w0 : w ≠ 0 := by rw [hwd]; exact Complex.exp_ne_zero _
  have qa := pos za σa ηa (fun h => by rw [h] at da; simp at da) (mul_ne_zero (by exact_mod_cast ra0.ne') w0) (by linarith) Sa pa
  have qc := pos zc σc ηc (fun h => by rw [h] at dc; simp at dc) (mul_ne_zero (by exact_mod_cast rc0.ne') (pow_ne_zero 2 w0)) (by linarith) Sc pc
  have ha := pt_ineq (range (2 * N)) (fun q => (g N c (ee (Real.pi / N) ^ q)).re) (nd N) (nd N 1) (nd N 2) σa ηa τa _ (fun q _ => (nd_bd N q).2) n1.2 n2.2 (by linarith) a6 a7 qa
  have hc := pt_ineq (range (2 * N)) (fun q => (g N c (ee (Real.pi / N) ^ q)).re) (nd N) (nd N 1) (nd N 2) σc ηc τc _ (fun q _ => (nd_bd N q).2) n1.2 n2.2 (by linarith) c6 c7 qc
  obtain ⟨ta1, ta2⟩ := abs_le.1 ta
  obtain ⟨tc1, tc2⟩ := abs_le.1 tc
  have u1 : -0.142 ≤ τa * ηa ∧ τa * ηa ≤ 0.142 := ⟨by nlinarith, by nlinarith⟩
  have u2 : -1.398 ≤ τc * ηc ∧ τc * ηc ≤ 1.398 := ⟨by nlinarith, by nlinarith⟩
  have v1 : 1 + τa ^ 2 ≤ 10 := by nlinarith
  have v2 : 1 + τc ^ 2 ≤ 10 := by nlinarith
  have x1 : (σa - τa * ηa + (σc - τc * ηc)) ^ 2 ≤ 17.36 ^ 2 := pow_le_pow_left₀ (by linarith [u1.2, u2.2]) (by linarith [u1.1, u2.1]) 2
  have x2 : (4.85 : ℝ) ^ 2 ≤ (σc - τc * ηc - (σa - τa * ηa)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [u1.1, u2.2]) 2
  have y1 : ηa ^ 2 ≤ 0.04732 ^ 2 := pow_le_pow_left₀ a4 (by linarith) 2
  have y2 : ηc ^ 2 ≤ 0.4659 ^ 2 := pow_le_pow_left₀ c4 (by linarith) 2
  have z1 : (0.6917 : ℝ) ^ 2 ≤ (σa - 4) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have z2 : (7.09 : ℝ) ^ 2 ≤ (σc - 4) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  refine three (range (2 * N)) (fun q => (g N c (ee (Real.pi / N) ^ q)).re) (nd N) (nd N 1) (nd N 2) ?_ (fun q _ => nd_bd N q) n1.2 n2.2 (real_pt hN0 hs h2)
    (σa := σa) (ηa := ηa) (τa := τa) (σc := σc) (ηc := ηc) (τc := τc) (by linarith) (by linarith) (by linarith [u1.2]) (by linarith [u1.1, u2.2]) ?_ ?_ ha hc
  · intro q hq
    exact sg_all (by omega) h1 (by have := h2 0 le_rfl; simpa using this) q (Finset.mem_range.1 hq)
  · calc _ ≤ 10 * 0.04732 ^ 2 * 17.36 ^ 2 := mul_le_mul (mul_le_mul v1 y1 (sq_nonneg _) (by norm_num)) x1 (sq_nonneg _) (by norm_num)
      _ ≤ 0.6917 ^ 2 * 4.85 ^ 2 := by norm_num
      _ ≤ _ := mul_le_mul z1 x2 (by norm_num) (sq_nonneg _)
  · calc _ ≤ 10 * 0.4659 ^ 2 * 17.36 ^ 2 := mul_le_mul (mul_le_mul v2 y2 (sq_nonneg _) (by norm_num)) x1 (sq_nonneg _) (by norm_num)
      _ ≤ 7.09 ^ 2 * 4.85 ^ 2 := by norm_num
      _ ≤ _ := mul_le_mul z2 x2 (by norm_num) (sq_nonneg _)

end
end IdForm
end Core5

section Core6
set_option autoImplicit false
set_option linter.unusedVariables false
open Finset
namespace IdForm
noncomputable section
variable {N : ℕ}

theorem even_sum (C : ℕ → ℂ) (z : ℂ) (N : ℕ) : ∑ j ∈ range (2 * N + 1), C j * z ^ j + ∑ j ∈ range (2 * N + 1), C j * (-z) ^ j = 2 * ∑ j ∈ range (N + 1), C (2 * j) * z ^ (2 * j) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ (fun j => C j * (-z) ^ j), sum_range_succ (fun j => C j * (-z) ^ j), sum_range_succ _ (N + 1), mul_add, ← ih,
      show 2 * N + 1 + 1 = 2 * (N + 1) by ring, (even_two_mul (N + 1)).neg_pow, (odd_two_mul_add_one N).neg_pow]
    ring

/-- the analytic theorem for an even symmetric polynomial with complex coefficients -/
theorem core' (hN : 80 ≤ N) {P : ℂ → ℂ} {C : ℕ → ℂ} (hP : ∀ z, P z = ∑ j ∈ range (2 * N + 1), C j * z ^ j) (he : ∀ z, P (-z) = P z)
    (hr : ∀ z, z ≠ 0 → z ^ (2 * N) * P z⁻¹ = P z) {ε : ℝ}
    (p1 : ∀ q : ℕ, 3 ≤ q → q + 3 ≤ N → 0 < ε * (P (ee (Real.pi / N) ^ q)).re)
    (p2 : ∀ b : ℝ, 0 ≤ b → 0 < ε * (P (1 + b)).re)
    (p3 : ∀ b : ℝ, 0 ≤ b → 0 < ε * (P (1 + b * ee (Real.pi / N))).re)
    (p4 : ∀ b : ℝ, 0 ≤ b → 0 < ε * (P (1 + b * ee (-(Real.pi / N)))).re) : False := by
  have hN0 : 0 < N := by omega
  have ev : ∀ z, P z = ∑ j ∈ range (N + 1), C (2 * j) * z ^ (2 * j) := fun z => by
    have h := even_sum C z N
    rw [← hP, ← hP, he] at h
    linear_combination h / 2
  have sy : ∀ z, z ≠ 0 → P z = ∑ j ∈ range (N + 1), C (2 * (N - j)) * z ^ (2 * j) := fun z hz => by
    rw [← hr z hz, ev, mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [show N + 1 - 1 - j = N - j by omega, show 2 * N = 2 * (N - j) + 2 * j by omega, pow_add, inv_pow]
    have : z ^ (2 * (N - j)) ≠ 0 := pow_ne_zero _ hz
    field_simp
  set c : ℕ → ℝ := fun j => ε * ((C (2 * j) + C (2 * (N - j))).re / 2) with hc
  have hs : ∀ j ≤ N, c (N - j) = c j := fun j hj => by simp only [hc]; rw [show N - (N - j) = j by omega, add_comm]
  -- the real part
  have key : ∀ z, z ≠ 0 → (g N c z).re = (ε * (P z).re + ε * (P ((starRingEnd ℂ) z)).re) / 2 := fun z hz => by
    have hz' : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz
    have h1 : P z = ∑ j ∈ range (N + 1), (C (2 * j) + C (2 * (N - j))) / 2 * z ^ (2 * j) := by
      have := ev z; have h2 := sy z hz
      simp only [add_div, add_mul, div_mul_eq_mul_div, sum_add_distrib, ← sum_div]
      rw [← this, ← h2]; ring
    have h2 : P ((starRingEnd ℂ) z) = ∑ j ∈ range (N + 1), (C (2 * j) + C (2 * (N - j))) / 2 * ((starRingEnd ℂ) z) ^ (2 * j) := by
      have := ev ((starRingEnd ℂ) z); have h2 := sy _ hz'
      simp only [add_div, add_mul, div_mul_eq_mul_div, sum_add_distrib, ← sum_div]
      rw [← this, ← h2]; ring
    rw [h1, h2]
    unfold g
    simp only [Complex.re_sum, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← map_pow, Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [hc, Complex.ofReal_re, Complex.ofReal_im]
    rw [show ((C (2 * j) + C (2 * (N - j))) / 2).re = (C (2 * j) + C (2 * (N - j))).re / 2 by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]]
    ring
  have imω : 0 < (ee (Real.pi / N)).im := by
    have h0 : (80 : ℝ) ≤ N := by exact_mod_cast hN
    have hπ := Real.pi_pos
    rw [ee_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  have cj : (starRingEnd ℂ) (ee (Real.pi / N)) = ee (-(Real.pi / N)) := by rw [ee_conj, ee_inv]
  refine core hN hs (fun q h1 h2 => ?_) (fun b hb => ?_) (fun b hb => ?_)
  · have z0 : ee (Real.pi / N) ^ q ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have e : (starRingEnd ℂ) (ee (Real.pi / N) ^ q) = (ee (Real.pi / N) ^ q)⁻¹ := by rw [ee_pow, ee_conj]
    have h := hr _ z0
    rw [root_pow (ee_prim hN0) q, one_mul] at h
    rw [key _ z0, e, h]; linarith [p1 q h1 h2]
  · have z0 : (1 + b : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have e : (starRingEnd ℂ) (1 + b : ℂ) = 1 + b := by rw [map_add, map_one, Complex.conj_ofReal]
    rw [key _ z0, e]; linarith [p2 b hb]
  · have z0 : (1 + b * ee (Real.pi / N) : ℂ) ≠ 0 := by
      intro h
      have h1 := congrArg Complex.im h
      have h2 := congrArg Complex.re h
      simp at h1 h2
      rcases h1 with rfl | h1
      · simp at h2
      · exact imω.ne' h1
    have e : (starRingEnd ℂ) (1 + b * ee (Real.pi / N) : ℂ) = 1 + b * ee (-(Real.pi / N)) := by rw [map_add, map_one, map_mul, Complex.conj_ofReal, cj]
    rw [key _ z0, e]; linarith [p3 b hb, p4 b hb]

end
end IdForm
end Core6

section Arm1
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ARM
open F1 F16 FUSSPL Finset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "ω" => TWM.fundW M

/-- the inner product with `⟨α, α⟩ = 2` for the roots -/
def ip (M : CoxeterMatrix B) (u v : B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm M u v

theorem ip_comm (u v : B →₀ ℝ) : ip M u v = ip M v u := by unfold ip; rw [F16.Glue.geometricForm_comm]
theorem ip_add (u v w : B →₀ ℝ) : ip M u (v + w) = ip M u v + ip M u w := by unfold ip; rw [map_add]; ring
theorem ip_sub (u v w : B →₀ ℝ) : ip M u (v - w) = ip M u v - ip M u w := by unfold ip; rw [map_sub]; ring
theorem ip_neg (u v : B →₀ ℝ) : ip M u (-v) = -ip M u v := by unfold ip; rw [map_neg]; ring
theorem add_ip (u v w : B →₀ ℝ) : ip M (u + v) w = ip M u w + ip M v w := by rw [ip_comm, ip_add, ip_comm w, ip_comm w]
theorem sub_ip (u v w : B →₀ ℝ) : ip M (u - v) w = ip M u w - ip M v w := by rw [ip_comm, ip_sub, ip_comm w, ip_comm w]
theorem ip_sum {ι : Type} (s : Finset ι) (u : B →₀ ℝ) (f : ι → B →₀ ℝ) : ip M u (∑ i ∈ s, f i) = ∑ i ∈ s, ip M u (f i) := by
  unfold ip; rw [map_sum, Finset.mul_sum]
theorem ip_smul (c : ℝ) (u v : B →₀ ℝ) : ip M u (c • v) = c * ip M u v := by unfold ip; rw [map_smul, smul_eq_mul]; ring
theorem ip_W (w : W) (u v : B →₀ ℝ) : ip M (ρ cs w u) (ρ cs w v) = ip M u v := by unfold ip; rw [F16.Glue.geometricForm_geometricRepresentation]

theorem Fw_succ (t : ℤ) : Fw χ (t + 1) = Fw χ t * χ.prod (decide (t % 2 = 1)) := by
  unfold Fw
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [if_neg (show ¬ (t + 1) % 2 = 0 by omega), if_pos h, show (t + 1) / 2 = t / 2 by omega, h]; simp
  · rw [if_pos (show (t + 1) % 2 = 0 by omega), if_neg (show ¬ t % 2 = 0 by omega), show (t + 1) / 2 = t / 2 + 1 by omega, h, zpow_add_one]; simp [mul_assoc]

theorem Fw_two (t : ℤ) : Fw χ (t + 2) = (χ.prod false * χ.prod true) * Fw χ t := by
  unfold Fw
  rw [show (t + 2) / 2 = 1 + t / 2 by omega, show (t + 2) % 2 = t % 2 by omega, zpow_one_add, mul_assoc]

theorem lv_two' (t : ℤ) (i : B) : lv χ (t + 2, i) = ρ cs (χ.prod false * χ.prod true) (lv χ (t, i)) := by
  unfold lv; dsimp only; rw [Fw_two, F16.Glue.geometricRepresentation_mul_apply]

theorem lv_off {t : ℤ} {i : B} (h : χ.colour i ≠ decide (t % 2 = 1)) : lv χ (t + 1, i) = lv χ (t, i) := by
  unfold lv; dsimp only
  rw [Fw_succ, F16.Glue.geometricRepresentation_mul_apply]
  congr 1
  have := HXP6I3Aux.prod_other_colour_fundW χ i
  rwa [show (!χ.colour i) = decide (t % 2 = 1) by revert h; cases χ.colour i <;> cases decide (t % 2 = 1) <;> simp] at this

theorem lv_on {t : ℤ} {i : B} (h : IsPl χ (t, i)) : lv χ (t + 1, i) = lv χ (t, i) - dv χ (t, i) := by
  unfold lv dv; dsimp only
  rw [Fw_succ, F16.Glue.geometricRepresentation_mul_apply, ← map_sub]
  congr 1
  have := HXP6I3Aux.prod_colour_fundW χ i
  rwa [show χ.colour i = decide (t % 2 = 1) from h] at this

theorem dec_succ (t : ℤ) : decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [h, show (t + 1) % 2 = 1 by omega]; rfl
  · rw [h, show (t + 1) % 2 = 0 by omega]; rfl

theorem lv_two {t : ℤ} {i : B} (h : IsPl χ (t, i)) : lv χ (t + 2, i) = lv χ (t, i) - dv χ (t, i) := by
  rw [← lv_on χ h, show t + 2 = t + 1 + 1 by ring]
  refine lv_off χ ?_
  rw [dec_succ, show χ.colour i = decide (t % 2 = 1) from h]; simp

/-- the mesh relation, for a root that is known in the basis of the weights -/
theorem mesh {t : ℤ} {i : B} (h : IsPl χ (t, i)) {S : Finset B} {c : B → ℝ} (hS : simpleRoot i = (2 : ℝ) • ω i - ∑ j ∈ S, c j • ω j) (hc : ∀ j ∈ S, χ.colour j = !χ.colour i) :
    lv χ (t, i) + lv χ (t + 2, i) = ∑ j ∈ S, c j • lv χ (t + 1, j) := by
  rw [lv_two χ h]
  have e : ∀ j ∈ S, c j • lv χ (t + 1, j) = ρ cs (Fw χ t) (c j • ω j) := fun j hj => by
    rw [lv_off χ (by rw [hc j hj, show χ.colour i = decide (t % 2 = 1) from h]; simp), map_smul]; rfl
  rw [Finset.sum_congr rfl e, ← map_sum]
  have : dv χ (t, i) = ρ cs (Fw χ t) (simpleRoot i) := rfl
  rw [this, hS, map_sub, map_smul]
  have : lv χ (t, i) = ρ cs (Fw χ t) (ω i) := rfl
  rw [this]; module

theorem pl_two {t : ℤ} {i : B} (h : IsPl χ (t, i)) (k : ℤ) : IsPl χ (t + 2 * k, i) := by
  unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h, show (t + 2 * k) % 2 = t % 2 by omega]

/-- the parity of a node -/
def kp (i : B) : ℤ := if χ.colour i then 1 else 0

theorem pl_kp (i : B) : IsPl χ (kp χ i, i) := by unfold IsPl kp; cases χ.colour i <;> simp

/-- the vectors `e_k` of the end node of an arm -/
def E (i : B) (k : ℤ) : B →₀ ℝ := lv χ (2 * k + kp χ i, i)

theorem E_succ (i : B) (k : ℤ) : E χ i (k + 1) = ρ cs (χ.prod false * χ.prod true) (E χ i k) := by
  unfold E; rw [show 2 * (k + 1) + kp χ i = 2 * k + kp χ i + 2 by ring, lv_two']

theorem ip_shift (i : B) (j k : ℤ) : ip M (E χ i j) (E χ i k) = ip M (E χ i 0) (E χ i (k - j)) := by
  have up : ∀ (n : ℕ) (j k : ℤ), ip M (E χ i (j + n)) (E χ i (k + n)) = ip M (E χ i j) (E χ i k) := by
    intro n
    induction n with
    | zero => intro j k; simp
    | succ n ih => intro j k; push_cast; rw [← add_assoc, ← add_assoc, E_succ, E_succ, ip_W, ih]
  rcases le_total 0 j with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have := up n 0 (k - n)
    rwa [zero_add, sub_add_cancel] at this
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    have := up n j k
    rw [show j + (n : ℤ) = 0 by omega, show k + (n : ℤ) = k - j by omega] at this
    exact this.symm

/-- an arm of the diagram: `r` nodes with simple bonds, the first one an end node; there is no condition at the last node -/
structure Arm0 (r : ℕ) (a : ℕ → B) : Prop where
  hr : 4 ≤ r
  inj : ∀ i j, i < r → j < r → a i = a j → i = j
  col : ∀ i, i + 1 < r → χ.colour (a (i + 1)) = !χ.colour (a i)
  z : simpleRoot (a 0) = (2 : ℝ) • ω (a 0) - ω (a 1)
  s : ∀ i, i + 2 < r → simpleRoot (a (i + 1)) = (2 : ℝ) • ω (a (i + 1)) - ω (a i) - ω (a (i + 2))

/-- an arm with `h = 2 (r + 1)` and `e_(k+r+1) = - e_k` -/
structure Arm (r : ℕ) (a : ℕ → B) : Prop extends Arm0 χ r a where
  ord : χ.order = 2 * (r + 1)
  per : ∀ k : ℤ, E χ (a 0) (k + (r + 1)) = -E χ (a 0) k

/-- the sum of `l` consecutive vectors -/
def S (i : B) (k : ℤ) (l : ℕ) : B →₀ ℝ := ∑ j ∈ range l, E χ i (k + j)

theorem S_succ (i : B) (k : ℤ) (l : ℕ) : S χ i k (l + 1) = S χ i k l + E χ i (k + l) := Finset.sum_range_succ _ _
theorem S_succ' (i : B) (k : ℤ) (l : ℕ) : S χ i k (l + 1) = E χ i k + S χ i (k + 1) l := by
  unfold S; rw [Finset.sum_range_succ', add_comm]; congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_; congr 1; push_cast; ring

variable {χ} {r : ℕ} {a : ℕ → B} (A : Arm0 χ r a)
include A

theorem Arm0.pl : ∀ i, i < r → ∀ k : ℤ, IsPl χ (2 * k + kp χ (a 0) + i, a i) := by
  intro i
  induction i with
  | zero => intro _ k; simpa [add_comm] using pl_two χ (pl_kp χ (a 0)) k
  | succ i ih =>
    intro hi k
    have h := ih (by omega) k
    unfold IsPl at h ⊢
    dsimp only at h ⊢
    rw [A.col i hi, h]; push_cast; rw [← add_assoc, dec_succ]

/-- the weights along the arm are sums of consecutive vectors `e_k` -/
theorem Arm0.lv_sum : ∀ i, i < r → ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + i, a i) = S χ (a 0) k (i + 1) := by
  have h0 : ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + (0 : ℕ), a 0) = S χ (a 0) k (0 + 1) := fun k => by unfold S E; simp
  have h1 : ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + (1 : ℕ), a 1) = S χ (a 0) k (1 + 1) := fun k => by
    have hr := A.hr
    have m := mesh χ (S := {a 1}) (c := fun _ => 1) (A.pl 0 (by omega) k) (by rw [Finset.sum_singleton, one_smul]; exact A.z)
      (fun j hj => by rw [Finset.mem_singleton.1 hj]; exact A.col 0 (by omega))
    rw [Finset.sum_singleton, one_smul, h0, show 2 * k + kp χ (a 0) + ((0 : ℕ) : ℤ) + 2 = 2 * (k + 1) + kp χ (a 0) + (0 : ℕ) by ring, h0] at m
    rw [S_succ', ← show S χ (a 0) k (0 + 1) = E χ (a 0) k by unfold S; simp, m]; congr 2; push_cast; ring
  have two : ∀ i, (i < r → ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + i, a i) = S χ (a 0) k (i + 1)) ∧
      (i + 1 < r → ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + (i + 1 : ℕ), a (i + 1)) = S χ (a 0) k (i + 1 + 1)) := by
    intro i
    induction i with
    | zero => exact ⟨fun _ => h0, fun _ => h1⟩
    | succ i ih =>
      refine ⟨ih.2, fun hi k => ?_⟩
      have c1 := A.col i (by omega)
      have c2 := A.col (i + 1) (by omega)
      have ne : a i ≠ a (i + 2)  := fun h => by have := A.inj _ _ (by omega) hi h; omega
      have m := mesh χ (S := {a i, a (i + 2)}) (c := fun _ => 1) (A.pl (i + 1) (by omega) k)
        (by rw [Finset.sum_pair ne, one_smul, one_smul, ← sub_sub]; exact A.s i (by omega))
        (fun j hj => by
          rcases Finset.mem_insert.1 hj with rfl | hj
          · rw [c1, Bool.not_not]
          · rw [Finset.mem_singleton.1 hj]; exact c2)
      rw [Finset.sum_pair ne, one_smul, one_smul, ih.2 (by omega), show 2 * k + kp χ (a 0) + ((i + 1 : ℕ) : ℤ) + 2 = 2 * (k + 1) + kp χ (a 0) + (i + 1 : ℕ) by ring, ih.2 (by omega),
        show 2 * k + kp χ (a 0) + ((i + 1 : ℕ) : ℤ) + 1 = 2 * (k + 1) + kp χ (a 0) + (i : ℕ) by push_cast; ring, ih.1 (by omega),
        show 2 * (k + 1) + kp χ (a 0) + (i : ℕ) = 2 * k + kp χ (a 0) + ((i + 1 + 1 : ℕ) : ℤ) by push_cast; ring] at m
      rw [S_succ χ (a 0) k (i + 1 + 1), S_succ χ (a 0) (k + 1) (i + 1)] at *
      have : k + 1 + ((i + 1 : ℕ) : ℤ) = k + ((i + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this] at m
      have m' : lv χ (2 * k + kp χ (a 0) + ((i + 1 + 1 : ℕ) : ℤ), a (i + 2)) = S χ (a 0) k (i + 1 + 1) + (S χ (a 0) (k + 1) (i + 1) + E χ (a 0) (k + ((i + 1 + 1 : ℕ) : ℤ))) - S χ (a 0) (k + 1) (i + 1) := by
        rw [m]; abel
      rw [show a (i + 1 + 1) = a (i + 2) from rfl, m']; abel
  exact fun i => (two i).1

omit A in
theorem Arm.pl (A : Arm χ r a) : ∀ i, i < r → ∀ k : ℤ, IsPl χ (2 * k + kp χ (a 0) + i, a i) := A.toArm0.pl
omit A in
theorem Arm.lv_sum (A : Arm χ r a) : ∀ i, i < r → ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + i, a i) = S χ (a 0) k (i + 1) := A.toArm0.lv_sum

end ARM
end
end Arm1

section Arm2
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ARM
open F1 F16 FUSSPL Finset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "ω" => TWM.fundW M

theorem dl (t : ℤ) (i : B) : ip M (dv χ (t, i)) (lv χ (t, i)) = 1 := by
  unfold dv lv; dsimp only; rw [ip_W]; unfold ip
  have := FUSSORBAux.wt cs i i
  rwa [ite_eq_left rfl] at this

/-- the reflection in the root of a place -/
theorem refl (x : ℤ × B) : ∃ w : W, ∀ v, ρ cs w v = v - ip M (dv χ x) v • dv χ x := by
  refine ⟨Fw χ x.1 * cs.simple x.2 * (Fw χ x.1)⁻¹, fun v => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, v = ρ cs (Fw χ x.1) u := ⟨ρ cs (Fw χ x.1)⁻¹ v, by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl⟩
  rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]
  unfold dv; rw [ip_W]; rfl

variable {r : ℕ} {a : ℕ → B} (A : Arm χ r a)
include A

theorem Arm.dv_eq (i : ℕ) (hi : i < r) (k : ℤ) : dv χ (2 * k + kp χ (a 0) + i, a i) = E χ (a 0) k - E χ (a 0) (k + i + 1) := by
  have h := lv_two χ (A.pl i hi k)
  rw [show 2 * k + kp χ (a 0) + (i : ℤ) + 2 = 2 * (k + 1) + kp χ (a 0) + i by ring, A.lv_sum i hi, A.lv_sum i hi] at h
  have h1 := S_succ χ (a 0) k (i + 1)
  rw [S_succ' χ (a 0) k (i + 1)] at h1
  have : dv χ (2 * k + kp χ (a 0) + i, a i) = S χ (a 0) k (i + 1) - S χ (a 0) (k + 1) (i + 1) := by rw [h]; abel
  rw [this, show k + (i : ℤ) + 1 = k + ((i + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [sub_eq_sub_iff_add_eq_add, ← h1]

theorem Arm.gram0 : ip M (E χ (a 0) 0) (E χ (a 0) 0) = 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ r → ip M (E χ (a 0) 0) (E χ (a 0) j) = 0 := by
  set c : ℤ → ℝ := fun j => ip M (E χ (a 0) 0) (E χ (a 0) j) with hc
  have sym : ∀ j, c (-j) = c j := fun j => by
    have := ip_shift χ (a 0) j 0
    rw [zero_sub] at this
    exact this.symm.trans (ip_comm _ _)
  have per : ∀ j, c (j + (r + 1)) = -c j := fun j => by simp only [hc]; rw [A.per, ip_neg]
  have st : ∀ i : ℕ, i < r → c 0 - c (i + 1) = 1 := fun i hi => by
    have h := dl (χ := χ) (2 * 0 + kp χ (a 0) + i) (a i)
    rw [A.dv_eq i hi, A.lv_sum i hi, sub_ip] at h
    unfold S at h
    rw [ip_sum, ip_sum] at h
    have e1 : ∀ j ∈ range (i + 1), ip M (E χ (a 0) 0) (E χ (a 0) (0 + (j : ℤ))) = c j := fun j _ => by rw [zero_add]
    have e2 : ∀ j ∈ range (i + 1), ip M (E χ (a 0) (0 + i + 1)) (E χ (a 0) (0 + (j : ℤ))) = (fun j : ℕ => c (j + 1)) (i + 1 - 1 - j) := fun j hj => by
      have := Finset.mem_range.1 hj
      rw [ip_shift]; refine (sym (0 + (j : ℤ) - (0 + i + 1))).symm.trans ?_
      show c _ = c (((i + 1 - 1 - j : ℕ) : ℤ) + 1); congr 1; omega
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_range_reflect (fun j : ℕ => c (j + 1)) (i + 1), Finset.sum_range_succ', Finset.sum_range_succ (fun j : ℕ => c (j + 1))] at h
    push_cast at h
    linarith
  have hr := A.hr
  have s1 := st 0 (by omega)
  have s2 := st (r - 1) (by omega)
  have p := per (-1)
  rw [sym] at p
  rw [show (((r - 1 : ℕ) : ℤ) + 1) = -1 + (r + 1) by omega, p] at s2
  rw [Nat.cast_zero, zero_add] at s1
  have c0 : c 0 = 1 := by linarith
  refine ⟨c0, fun j h1 h2 => ?_⟩
  have := st (j - 1) (by omega)
  rw [show (((j - 1 : ℕ) : ℤ) + 1) = j by omega, c0] at this
  show c j = 0
  linarith

/-- the vectors `e_j`, `0 ≤ j ≤ r`, are orthonormal -/
theorem Arm.gram (j k : ℕ) (hj : j ≤ r) (hk : k ≤ r) : ip M (E χ (a 0) j) (E χ (a 0) k) = if j = k then 1 else 0 := by
  obtain ⟨g0, g1⟩ := A.gram0
  rcases lt_trichotomy j k with h | h | h
  · rw [ip_shift, show (k : ℤ) - j = ((k - j : ℕ) : ℤ) by omega, g1 _ (by omega) (by omega), ite_eq_right h.ne]
  · subst h; rw [ip_shift, sub_self, g0, ite_eq_left rfl]
  · rw [ip_comm, ip_shift, show (j : ℤ) - k = ((j - k : ℕ) : ℤ) by omega, g1 _ (by omega) (by omega), ite_eq_right h.ne']

theorem Arm.neg_refl (j k : ℕ) (h : j < k) (hk : k ≤ r) : ∃ w : W, ∀ v, ρ cs w v = v - ip M (E χ (a 0) j + E χ (a 0) k) v • (E χ (a 0) j + E χ (a 0) k) := by
  obtain ⟨w, hw⟩ := refl (χ := χ) (2 * (k : ℤ) + kp χ (a 0) + ((j + r - k : ℕ) : ℤ), a (j + r - k))
  refine ⟨w, fun v => ?_⟩
  rw [hw, A.dv_eq _ (by omega), show (k : ℤ) + ((j + r - k : ℕ) : ℤ) + 1 = j + (r + 1) by omega, A.per, sub_neg_eq_add, add_comm (E χ (a 0) (k : ℤ))]

theorem Arm.swap (j k : ℕ) (h : j < k) (hk : k ≤ r) : ∃ w : W, ∀ v, ρ cs w v = v - ip M (E χ (a 0) j - E χ (a 0) k) v • (E χ (a 0) j - E χ (a 0) k) := by
  obtain ⟨w, hw⟩ := refl (χ := χ) (2 * (j : ℤ) + kp χ (a 0) + ((k - j - 1 : ℕ) : ℤ), a (k - j - 1))
  refine ⟨w, fun v => ?_⟩
  rw [hw, A.dv_eq _ (by omega), show (j : ℤ) + ((k - j - 1 : ℕ) : ℤ) + 1 = k by omega]

/-- the swap on the vectors -/
theorem Arm.swap' (j k : ℕ) (h : j < k) (hk : k ≤ r) : ∃ w : W, ρ cs w (E χ (a 0) j) = E χ (a 0) k ∧ ρ cs w (E χ (a 0) k) = E χ (a 0) j ∧
    ∀ i : ℕ, i ≤ r → i ≠ j → i ≠ k → ρ cs w (E χ (a 0) i) = E χ (a 0) i := by
  obtain ⟨w, hw⟩ := A.swap j k h hk
  refine ⟨w, ?_, ?_, fun i hi h1 h2 => ?_⟩
  · rw [hw, sub_ip, A.gram j j (by omega) (by omega), A.gram k j hk (by omega), ite_eq_left rfl, ite_eq_right h.ne', sub_zero, one_smul]; abel
  · rw [hw, sub_ip, A.gram j k (by omega) hk, A.gram k k hk hk, ite_eq_left rfl, ite_eq_right h.ne]; module
  · rw [hw, sub_ip, A.gram j i (by omega) hi, A.gram k i hk hi, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), sub_zero, zero_smul, sub_zero]

theorem Arm.neg' (j k : ℕ) (h : j < k) (hk : k ≤ r) : ∃ w : W, ρ cs w (E χ (a 0) j + E χ (a 0) k) = -(E χ (a 0) j + E χ (a 0) k) ∧
    ∀ i : ℕ, i ≤ r → i ≠ j → i ≠ k → ρ cs w (E χ (a 0) i) = E χ (a 0) i := by
  obtain ⟨w, hw⟩ := A.neg_refl j k h hk
  refine ⟨w, ?_, fun i hi h1 h2 => ?_⟩
  · rw [hw, add_ip, ip_add, ip_add, A.gram j j (by omega) (by omega), A.gram k j hk (by omega), A.gram j k (by omega) hk, A.gram k k hk hk,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h.ne', ite_eq_right h.ne]; module
  · rw [hw, add_ip, A.gram j i (by omega) hi, A.gram k i hk hi, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), add_zero, zero_smul, sub_zero]

end ARM
end
end Arm2

section Arm3
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ARM
open F1 F16 F18 FUSSPL Finset MILROT LEVONE MvPolynomial
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- a real vector in complex coordinates -/
def K (cs : CoxeterSystem M W) (u : B →₀ ℝ) : B → ℂ := kap cs (u, 0)

theorem K_apply (u : B →₀ ℝ) (i : B) : K cs u i = (u i : ℂ) := by
  have : K cs u i = (u i : ℂ) + (((0 : B →₀ ℝ) i : ℝ) : ℂ) * Complex.I := rfl
  rw [this]; simp

theorem K_add (u v : B →₀ ℝ) : K cs (u + v) = K cs u + K cs v := by
  funext i; rw [Pi.add_apply, K_apply, K_apply, K_apply, Finsupp.add_apply]; push_cast; rfl

theorem K_neg (u : B →₀ ℝ) : K cs (-u) = -K cs u := by
  funext i; rw [Pi.neg_apply, K_apply, K_apply, Finsupp.neg_apply]; push_cast; rfl

theorem K_W (w : W) (u : B →₀ ℝ) : K cs (ρ cs w u) = LINEZ.gC cs w (K cs u) := by
  unfold K; rw [← kap_W]; congr 1
  exact Prod.ext rfl (map_zero (ρ cs w)).symm

theorem ne0 {u v : B →₀ ℝ} (h1 : ip M u u ≠ 0) (h2 : ip M u v = 0) (z : ℂ) : K cs u + z • K cs v ≠ 0 := by
  intro h
  have : u + z.re • v = 0 := by
    ext i
    have := congrArg Complex.re (congrFun h i)
    simp only [Pi.add_apply, Pi.smul_apply, K_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Pi.zero_apply, Complex.zero_re] at this
    simpa using this
  apply h1
  have h3 := congrArg (ip M u) this
  rw [ip_add, ip_smul, h2, mul_zero, add_zero] at h3
  rw [h3]; unfold ip; rw [map_zero, mul_zero]

theorem inv2 {D : ℕ} {f : MvPolynomial B ℂ} (hf : IsInv cs D f) (w : W) {u v u' v' : B →₀ ℝ} (h1 : ρ cs w u = u') (h2 : ρ cs w v = v') (x y : ℂ) :
    eval (x • K cs u + y • K cs v) f = eval (x • K cs u' + y • K cs v') f := by
  rw [← h1, ← h2, K_W, K_W, ← map_smul, ← map_smul, ← map_add, hf.inv]

/-- the phase of a time -/
def ph (χ : Bicolouring cs) (t : ℤ) : ℂ := IdForm.ee (t * (Real.pi / ((χ.order : ℝ) + 2)))

theorem sum_im {X Y Z : Type} [AddCommMonoid Z] (d : DecidableEq Y) (s : Finset X) (g : X → Y) (f : Y → Z) (h : Set.InjOn g (s : Set X)) :
    ∑ x ∈ @Finset.image X Y d g s, f x = ∑ x ∈ s, f (g x) := Finset.sum_image h

/-- the cone of two compatible places -/
theorem pair_mem (hM : F16.IsIrreducible M) {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (ne : x ≠ y) (h1 : x.1 ≤ y.1) (h2 : y.1 ≤ x.1 + χ.order + 1)
    (h3 : ip M (dv χ x) (lv χ y) = 0) (h4 : x.1 = y.1 → ip M (dv χ y) (lv χ x) = 0) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    (s : ℂ) • (ph χ x.1 • K cs (lv χ x)) + (s' : ℂ) • (ph χ y.1 • K cs (lv χ y)) ∈ Cone χ 1 := by
  classical
  obtain ⟨st, V, -, -, -, ⟨hray, -, -⟩, -, -, hface, hinj⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ 1 le_rfl
  have hC : Cmp χ 1 x.1 ({x, y} : Finset (ℤ × B)) := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' hne hle => ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hx, le_rfl, by push_cast; omega⟩
      · rw [Finset.mem_singleton.1 hz]; exact ⟨hy, h1, by push_cast; omega⟩
    · have g : ∀ u v : B →₀ ℝ, ip M u v = 0 → F16.CoxeterMatrix.geometricForm M u v = 0 := fun u v h => by unfold ip at h; linarith
      apply g
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
      · exact absurd rfl hne
      · exact h3
      · exact h4 (le_antisymm h1 hle)
      · exact absurd rfl hne
  have rr : ∀ z : ℤ × B, IsPl χ z → rcv χ 1 ⟨false, V z (ρ cs 1 (lv χ z))⟩ = ph χ z.1 • K cs (lv χ z) := fun z hz => by
    change kap cs (FUSSRAY.ray χ 1 false _) = _
    rw [(hray z hz 1).2 false]
    refine (kap_rot _ _).trans ?_
    rw [map_one]
    unfold ph IdForm.ee K
    congr 3
    simp; ring
  have ij := (hinj x.1 _ hC).1 1
  have nV : V x (ρ cs 1 (lv χ x)) ≠ V y (ρ cs 1 (lv χ y)) := fun h => ne (ij (by simp) (by simp) h)
  refine ⟨_, (hface x.1 _).2 ⟨{x, y}, 1, hC, rfl⟩, fun v => if v = V x (ρ cs 1 (lv χ x)) then s else s', fun v _ => ?_, ?_⟩
  · dsimp only; split_ifs <;> assumption
  · refine Eq.trans ?_ (sum_im _ _ _ _ ij).symm
    rw [Finset.sum_pair ne]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right nV.symm, rr x hx, rr y hy]
    have e : ∀ (c : ℝ) (u : B → ℂ), c • u = (c : ℂ) • u := fun c u => (algebraMap_smul ℂ c u).symm
    rw [e, e]

end ARM
end
end Arm3

section Arm4
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ARM
open F1 F16 F18 FUSSPL Finset MILROT LEVONE MvPolynomial
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

omit [DecidableEq B] in
/-- a form on an affine line is a polynomial in the parameter -/
theorem line {D : ℕ} {f : MvPolynomial B ℂ} (hf : f.IsHomogeneous D) (p q : B → ℂ) : ∃ C : ℕ → ℂ, ∀ z : ℂ, eval (p + z • q) f = ∑ j ∈ range (D + 1), C j * z ^ j := by
  let g : B → Polynomial ℂ := fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X
  have hd : (aeval g f).natDegree < D + 1 := by
    have := MvPolynomial.aeval_natDegree_le (m := D) (n := 1) f hf.totalDegree_le g (fun i => by
      show (Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X).natDegree ≤ 1
      rw [add_comm]; exact Polynomial.natDegree_linear_le)
    omega
  have hv : ∀ (z : ℂ) (f : MvPolynomial B ℂ), eval (p + z • q) f = (aeval g f).eval z := fun z f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, Polynomial.eval_mul, ha, eval_X, aeval_X]
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_comm z]
  exact ⟨(aeval g f).coeff, fun z => by rw [hv, Polynomial.eval_eq_sum_range' hd]⟩

/-- `e_j` -/
def e (χ : Bicolouring cs) (i : B) (j : ℕ) : B →₀ ℝ := E χ i j

theorem S2 (i : B) (k : ℕ) : S χ i k 2 = e χ i k + e χ i (k + 1) := by
  unfold S e; rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]; push_cast; rw [add_zero]

theorem S4 (i : B) (k : ℕ) : S χ i k 4 = e χ i k + e χ i (k + 1) + e χ i (k + 2) + e χ i (k + 3) := by
  unfold S e; rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]; push_cast; rw [add_zero]

theorem ph_add (s t : ℤ) : ph χ (s + t) = ph χ s * ph χ t := by
  unfold ph IdForm.ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

variable {r : ℕ} {a : ℕ → B} (A : Arm χ r a)
include A

theorem Arm.ph_two (q : ℕ) : ph χ (2 * q) = IdForm.ee (Real.pi / (r + 2 : ℕ)) ^ q := by
  unfold ph; rw [IdForm.ee_pow, A.ord]; congr 1; push_cast
  have : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

theorem Arm.ph_two' : ph χ (-2) = IdForm.ee (-(Real.pi / (r + 2 : ℕ))) := by
  unfold ph; rw [A.ord]; congr 1; push_cast
  have : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- the sign -/
def sg (χ : Bicolouring cs) (i : B) : ℝ := if χ.colour i then 1 else -1

theorem Arm.ph_pow (j : ℕ) : ph χ (kp χ (a 0) + 1 + 2 * j) ^ (2 * (r + 2)) = ((sg χ (a 0) : ℝ) : ℂ) := by
  have h : ph χ (kp χ (a 0) + 1 + 2 * j) ^ (2 * (r + 2)) = IdForm.ee ((kp χ (a 0) + 1 + 2 * j : ℤ) * Real.pi) := by
    unfold ph; rw [IdForm.ee_pow, A.ord]; congr 1; push_cast
    have : (r : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  rw [h]
  unfold sg kp IdForm.ee
  cases χ.colour (a 0)
  · simp only [Bool.false_eq_true, if_false]
    have : (((((0 : ℤ) + 1 + 2 * j : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + (j : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; simp
  · simp only [if_true]
    have : (((((1 : ℤ) + 1 + 2 * j : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = ((j + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]; simp

theorem Arm.G (j k : ℕ) (hj : j ≤ r) (hk : k ≤ r) : ip M (e χ (a 0) j) (e χ (a 0) k) = if j = k then 1 else 0 := A.gram j k hj hk

/-- **The statement for an arm.** Words: let `h = 2(r+1)`, `r ≥ 78`, and let the diagram have an arm of `r` nodes `a_0, …, a_(r-1)` with simple bonds, `a_0` an end node, such that the vectors
`e_k = l_(2k+κ, a_0)` satisfy `e_(k+r+1) = - e_k`. Then no invariant form of degree `h + 2` has positive real part on the cone without `0`.

Hand proof. The mesh relation gives `l_(2k+κ+i, a_i) = e_k + … + e_(k+i)` and `d = e_k - e_(k+i+1)` (`Arm0.lv_sum`, `Arm.dv_eq`). From `⟨d_x, l_x⟩ = 1` and the period one gets `⟨e_j, e_k⟩ = δ_jk` for
`|j - k| ≤ r` (`Arm.gram`). So the reflections in the roots `d` contain the swaps of `e_j` and `e_k`, with both signs. Let `F(z) = f(e_0 + e_1 + z(e_2 + e_3))`. It is even, and `z^(h+2) F(1/z) = F(z)`.
The places of the node `a_1` at the times `t` and `t + 2q`, `3 ≤ q ≤ r - 1`, are compatible, and a place of `a_1` at the time `t` is compatible with the places of `a_3` at the times `t - 2, t, t + 2`.
After swaps, and up to one sign for all points, `Re F > 0` at `e^(iπq/N)`, `1 + b`, `1 + b e^(±iπ/N)`, `N = r + 2`. The means of `F(z)` and of the conjugate of `F(z̄)` contradict `IdForm.core`. -/
theorem Arm.main (hM : F16.IsIrreducible M) (hr : 78 ≤ r) : ¬ ∃ f : MvPolynomial B ℂ, IsInv cs (1 * χ.order + 2) f ∧ ∀ z : B → ℂ, z ≠ 0 → z ∈ Cone χ 1 → 0 < (eval z f).re := by
  rintro ⟨f, hf, pos⟩
  have hD : 1 * χ.order + 2 = 2 * (r + 2) := by rw [A.ord]; ring
  rw [hD] at hf
  have G := A.G
  have dv1 : ∀ k : ℕ, dv χ (2 * (k : ℤ) + kp χ (a 0) + (1 : ℕ), a 1) = e χ (a 0) k - e χ (a 0) (k + 2) := fun k => by
    rw [A.dv_eq 1 (by omega)]; unfold e; congr 2
  have dv3 : ∀ k : ℕ, dv χ (2 * (k : ℤ) + kp χ (a 0) + (3 : ℕ), a 3) = e χ (a 0) k - e χ (a 0) (k + 4) := fun k => by
    rw [A.dv_eq 3 (by omega)]; unfold e; congr 2
  have lv1 : ∀ k : ℕ, lv χ (2 * (k : ℤ) + kp χ (a 0) + (1 : ℕ), a 1) = e χ (a 0) k + e χ (a 0) (k + 1) := fun k => by rw [A.lv_sum 1 (by omega), S2]
  have lv3 : ∀ k : ℕ, lv χ (2 * (k : ℤ) + kp χ (a 0) + (3 : ℕ), a 3) = e χ (a 0) k + e χ (a 0) (k + 1) + e χ (a 0) (k + 2) + e χ (a 0) (k + 3) := fun k => by rw [A.lv_sum 3 (by omega), S4]
  have a13 : a 1 ≠ a 3 := fun h => by have := A.inj 1 3 (by omega) (by omega) h; omega
  have K1 : ∀ u : B → ℂ, ((1 : ℝ) : ℂ) • u = u := fun u => by rw [Complex.ofReal_one, one_smul]
  -- positivity after the phase is removed
  have P0 : ∀ (j : ℕ) (u v : B →₀ ℝ) (z : ℂ), ip M u u = 2 → ip M u v = 0 → ph χ (kp χ (a 0) + 1 + 2 * j) • (K cs u + z • K cs v) ∈ Cone χ 1 →
      0 < sg χ (a 0) * (eval (K cs u + z • K cs v) f).re := fun j u v z h1 h2 h3 => by
    have h4 := pos _ (smul_ne_zero (show ph χ (kp χ (a 0) + 1 + 2 * j) ≠ 0 from Complex.exp_ne_zero _) (ne0 (cs := cs) (by rw [h1]; norm_num) h2 z)) h3
    rwa [ev_smul hf.hom, A.ph_pow, Complex.re_ofReal_mul] at h4
  -- the flat
  set u1 := e χ (a 0) 0 + e χ (a 0) 1 with hu1
  set u2 := e χ (a 0) 2 + e χ (a 0) 3 with hu2
  obtain ⟨w02, s1, s2, s3⟩ := A.swap' 0 2 (by omega) (by omega)
  obtain ⟨w13, s4, s5, s6⟩ := A.swap' 1 3 (by omega) (by omega)
  obtain ⟨wn, n1, n2⟩ := A.neg' 2 3 (by omega) (by omega)
  have sym : ∀ x y : ℂ, eval (x • K cs u1 + y • K cs u2) f = eval (x • K cs u2 + y • K cs u1) f := fun x y =>
    inv2 hf (w02 * w13) (by
      rw [F16.Glue.geometricRepresentation_mul_apply, hu1, map_add, map_add]; unfold e
      rw [s6 0 (by omega) (by omega) (by omega), s4, s1, s3 3 (by omega) (by omega) (by omega)]; rfl) (by
      rw [F16.Glue.geometricRepresentation_mul_apply, hu2, map_add, map_add]; unfold e
      rw [s6 2 (by omega) (by omega) (by omega), s5, s2, s3 1 (by omega) (by omega) (by omega)]; rfl) x y
  obtain ⟨C, hC⟩ := line hf.hom (K cs u1) (K cs u2)
  refine IdForm.core' (N := r + 2) (by omega) (P := fun z => eval (K cs u1 + z • K cs u2) f) (C := C) hC (fun z => ?_) (fun z hz => ?_) (ε := sg χ (a 0)) (fun q q1 q2 => ?_) (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)
  · have := inv2 hf wn (u := u1) (v := u2) (u' := u1) (v' := -u2) (by rw [hu1, map_add]; unfold e; rw [n2 0 (by omega) (by omega) (by omega), n2 1 (by omega) (by omega) (by omega)]) n1 1 z
    rw [K_neg, one_smul, smul_neg, ← neg_smul] at this
    exact this.symm
  · show z ^ (2 * (r + 2)) * eval (K cs u1 + z⁻¹ • K cs u2) f = eval (K cs u1 + z • K cs u2) f
    rw [← ev_smul hf.hom, smul_add, smul_smul, mul_inv_cancel₀ hz, sym, one_smul, add_comm]
  · -- two places of the node 1
    have m := pair_mem hM (x := (2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ), a 1)) (y := (2 * (q : ℤ) + kp χ (a 0) + (1 : ℕ), a 1)) (A.pl 1 (by omega) _) (A.pl 1 (by omega) _)
      (fun h => by have := congrArg Prod.fst h; dsimp only at this; omega) (by dsimp only; omega) (by dsimp only; rw [A.ord]; push_cast; omega)
      (by rw [dv1, lv1]; simp (disch := omega) only [sub_ip, add_ip, ip_add, G]; split_ifs <;> first | contradiction | omega | norm_num)
      (fun h => by dsimp only at h; omega) (s := 1) (s' := 1) zero_le_one zero_le_one
    rw [K1, K1, lv1, lv1] at m
    dsimp only at m
    rw [show 2 * (q : ℤ) + kp χ (a 0) + (1 : ℕ) = kp χ (a 0) + 1 + 2 * ((0 : ℕ) : ℤ) + 2 * q by push_cast; ring, show 2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ) = kp χ (a 0) + 1 + 2 * ((0 : ℕ) : ℤ) by push_cast; ring,
      ph_add _ (2 * (q : ℤ)), mul_smul, ← smul_add, A.ph_two q] at m
    have p := P0 0 _ _ _ (by simp (disch := omega) only [add_ip, ip_add, G]; norm_num) (by simp (disch := omega) only [add_ip, ip_add, G]; split_ifs <;> first | contradiction | omega | norm_num) m
    have mv : ∃ w : W, ρ cs w (e χ (a 0) 0 + e χ (a 0) (0 + 1)) = u1 ∧ ρ cs w (e χ (a 0) q + e χ (a 0) (q + 1)) = u2 := by
      by_cases h3 : q = 3
      · subst h3
        obtain ⟨w, t1, t2, t3⟩ := A.swap' 2 4 (by omega) (by omega)
        refine ⟨w, ?_, ?_⟩
        · rw [map_add]; unfold e; rw [t3 0 (by omega) (by omega) (by omega), t3 (0 + 1) (by omega) (by omega) (by omega)]; rfl
        · rw [map_add]; unfold e; rw [t3 3 (by omega) (by omega) (by omega), t2, add_comm]; rfl
      · obtain ⟨w, t1, t2, t3⟩ := A.swap' 2 q (by omega) (by omega)
        obtain ⟨w', t1', t2', t3'⟩ := A.swap' 3 (q + 1) (by omega) (by omega)
        refine ⟨w' * w, ?_, ?_⟩
        · rw [F16.Glue.geometricRepresentation_mul_apply, map_add, map_add]; unfold e
          rw [t3 0 (by omega) (by omega) (by omega), t3 (0 + 1) (by omega) (by omega) (by omega), t3' 0 (by omega) (by omega) (by omega), t3' (0 + 1) (by omega) (by omega) (by omega)]; rfl
        · rw [F16.Glue.geometricRepresentation_mul_apply, map_add, map_add]; unfold e
          rw [t2, t3 (q + 1) (by omega) (by omega) (by omega), t2', t3' 2 (by omega) (by omega) (by omega)]; rfl
    obtain ⟨w, hw1, hw2⟩ := mv
    have := inv2 hf w hw1 hw2 1 (IdForm.ee (Real.pi / (r + 2 : ℕ)) ^ q)
    simp only [one_smul] at this
    rwa [this] at p
  · -- the nodes 1 and 3 at one time
    have m := pair_mem hM (x := (2 * ((1 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ), a 1)) (y := (2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (3 : ℕ), a 3)) (A.pl 1 (by omega) _) (A.pl 3 (by omega) _)
      (fun h => a13 (congrArg Prod.snd h)) (by dsimp only; push_cast; omega) (by dsimp only; rw [A.ord]; push_cast; omega)
      (by rw [dv1, lv3]; simp (disch := omega) only [sub_ip, add_ip, ip_add, G]; norm_num)
      (fun _ => by rw [dv3, lv1]; simp (disch := omega) only [sub_ip, add_ip, ip_add, G]; norm_num) (s := b) (s' := 1) hb zero_le_one
    rw [K1, lv1, lv3] at m
    dsimp only at m
    rw [show 2 * ((1 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ) = kp χ (a 0) + 1 + 2 * ((1 : ℕ) : ℤ) by push_cast; ring, show 2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (3 : ℕ) = kp χ (a 0) + 1 + 2 * ((1 : ℕ) : ℤ) by push_cast; ring,
      smul_comm, ← smul_add] at m
    have e1 : (b : ℂ) • K cs (e χ (a 0) 1 + e χ (a 0) (1 + 1)) + K cs (e χ (a 0) 0 + e χ (a 0) (0 + 1) + e χ (a 0) (0 + 2) + e χ (a 0) (0 + 3)) =
        K cs (e χ (a 0) 0 + e χ (a 0) 3) + (1 + b : ℂ) • K cs (e χ (a 0) 1 + e χ (a 0) 2) := by simp only [K_add, zero_add, Nat.reduceAdd]; module
    rw [e1] at m
    have p := P0 1 _ _ _ (by simp (disch := omega) only [add_ip, ip_add, G]; norm_num) (by simp (disch := omega) only [add_ip, ip_add, G]; norm_num) m
    have := inv2 hf w13 (u := e χ (a 0) 0 + e χ (a 0) 3) (v := e χ (a 0) 1 + e χ (a 0) 2) (u' := u1) (v' := u2) (by rw [map_add]; unfold e; rw [s6 0 (by omega) (by omega) (by omega), s5]; rfl)
      (by rw [map_add]; unfold e; rw [s6 2 (by omega) (by omega) (by omega), s4, add_comm]; rfl) 1 (1 + b)
    simp only [one_smul] at this
    rwa [this] at p
  · -- the node 3, then the node 1 two steps later
    have m := pair_mem hM (x := (2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (3 : ℕ), a 3)) (y := (2 * ((2 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ), a 1)) (A.pl 3 (by omega) _) (A.pl 1 (by omega) _)
      (fun h => a13 (congrArg Prod.snd h).symm) (by dsimp only; push_cast; omega) (by dsimp only; rw [A.ord]; push_cast; omega)
      (by rw [dv3, lv1]; simp (disch := omega) only [sub_ip, add_ip, ip_add, G]; norm_num)
      (fun h => by dsimp only at h; omega) (s := 1) (s' := b) zero_le_one hb
    rw [K1, lv1, lv3] at m
    dsimp only at m
    rw [show 2 * ((2 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ) = kp χ (a 0) + 1 + 2 * ((1 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ) by push_cast; ring, show 2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (3 : ℕ) = kp χ (a 0) + 1 + 2 * ((1 : ℕ) : ℤ) by push_cast; ring,
      ph_add (kp χ (a 0) + 1 + 2 * ((1 : ℕ) : ℤ)) (2 * ((1 : ℕ) : ℤ)), A.ph_two 1, pow_one, mul_smul, smul_comm (b : ℂ), ← smul_add] at m
    have e1 : K cs (e χ (a 0) 0 + e χ (a 0) (0 + 1) + e χ (a 0) (0 + 2) + e χ (a 0) (0 + 3)) + (b : ℂ) • IdForm.ee (Real.pi / (r + 2 : ℕ)) • K cs (e χ (a 0) 2 + e χ (a 0) (2 + 1)) =
        K cs u1 + (1 + b * IdForm.ee (Real.pi / (r + 2 : ℕ))) • K cs u2 := by simp only [hu1, hu2, K_add, zero_add, Nat.reduceAdd]; module
    rw [e1] at m
    exact P0 1 _ _ _ (by simp (disch := omega) only [hu1, add_ip, ip_add, G]; norm_num) (by simp (disch := omega) only [hu1, hu2, add_ip, ip_add, G]; norm_num) m
  · -- the node 1, then the node 3 two steps later
    have m := pair_mem hM (x := (2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ), a 1)) (y := (2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (3 : ℕ), a 3)) (A.pl 1 (by omega) _) (A.pl 3 (by omega) _)
      (fun h => a13 (congrArg Prod.snd h)) (by dsimp only; push_cast; omega) (by dsimp only; rw [A.ord]; push_cast; omega)
      (by rw [dv1, lv3]; simp (disch := omega) only [sub_ip, add_ip, ip_add, G]; norm_num)
      (fun h => by dsimp only at h; omega) (s := b) (s' := 1) hb zero_le_one
    rw [K1, lv1, lv3] at m
    dsimp only at m
    rw [show 2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (1 : ℕ) = kp χ (a 0) + 1 + 2 * ((1 : ℕ) : ℤ) + (-2) by push_cast; ring, show 2 * ((0 : ℕ) : ℤ) + kp χ (a 0) + (3 : ℕ) = kp χ (a 0) + 1 + 2 * ((1 : ℕ) : ℤ) by push_cast; ring,
      ph_add _ (-2), A.ph_two', mul_smul, smul_comm (b : ℂ), ← smul_add] at m
    have e1 : (b : ℂ) • IdForm.ee (-(Real.pi / (r + 2 : ℕ))) • K cs (e χ (a 0) 0 + e χ (a 0) (0 + 1)) + K cs (e χ (a 0) 0 + e χ (a 0) (0 + 1) + e χ (a 0) (0 + 2) + e χ (a 0) (0 + 3)) =
        K cs u2 + (1 + b * IdForm.ee (-(Real.pi / (r + 2 : ℕ)))) • K cs u1 := by simp only [hu1, hu2, K_add, zero_add, Nat.reduceAdd]; module
    rw [e1] at m
    have p := P0 1 _ _ _ (by simp (disch := omega) only [hu2, add_ip, ip_add, G]; norm_num) (by simp (disch := omega) only [hu1, hu2, add_ip, ip_add, G]; norm_num) m
    have := sym 1 (1 + b * IdForm.ee (-(Real.pi / (r + 2 : ℕ))))
    simp only [one_smul] at this
    show 0 < sg χ (a 0) * (eval (K cs u1 + (1 + b * IdForm.ee (-(Real.pi / (r + 2 : ℕ)))) • K cs u2) f).re
    rw [this]; exact p

end ARM
end
end Arm4

section Arm5
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ARM
open F1 F16 F18 FUSSPL Finset MILROT LEVONE MvPolynomial
section gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "ω" => TWM.fundW M

theorem col_ne {i j : B} (h : i ≠ j) (h2 : M i j ≠ 2) : χ.colour j = !χ.colour i := by
  by_contra h3
  exact h2 (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h (by revert h3; cases χ.colour i <;> cases χ.colour j <;> simp))

theorem g2 {i j : B} (h : M i j = 2) : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h, show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.cos_pi_div_two]; ring
theorem g3 {i j : B} (h : M i j = 3) : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -1 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h, show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; ring
theorem g4 {i j : B} (h : M i j = 4) : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -√2 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h, show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four]; ring

include cs in
/-- a simple root in the basis of the weights -/
theorem root_exp {i : B} (S : Finset B) (c : B → ℝ) (hi : i ∉ S) (h1 : ∀ j ∈ S, 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) = -c j)
    (h2 : ∀ j, j ∉ S → j ≠ i → M j i = 2) : simpleRoot i = (2 : ℝ) • ω i - ∑ j ∈ S, c j • ω j := by
  have h := FUSSORBAux.expand cs (simpleRoot i)
  rw [← Finset.sum_subset (Finset.subset_univ (insert i S)) (fun j _ hj => by
    rw [Finset.mem_insert, not_or] at hj
    rw [g2 (h2 j hj.2 hj.1), zero_smul]), Finset.sum_insert hi, F16.Glue.geometricForm_simpleRoot_self, mul_one, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj, neg_smul]), Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  exact h

theorem pl_next {t : ℤ} {i j : B} (h : IsPl χ (t, i)) (hc : χ.colour j = !χ.colour i) : IsPl χ (t + 1, j) := by
  unfold IsPl at h ⊢; dsimp only at h ⊢; rw [hc, h, dec_succ]

theorem Arm0.per_of {p : ℕ} {a : ℕ → B} (A : Arm0 χ (p + 2) a) (L : ℤ → B →₀ ℝ)
    (h1 : ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + (p + 1 : ℕ), a (p + 1)) + lv χ (2 * k + kp χ (a 0) + (p + 1 : ℕ) + 2, a (p + 1)) = lv χ (2 * k + kp χ (a 0) + (p + 1 : ℕ) + 1, a p) + L k)
    (h2 : ∀ k : ℤ, L k + L (k + 1) = (2 : ℝ) • lv χ (2 * k + kp χ (a 0) + (p + 1 : ℕ) + 2, a (p + 1))) (k : ℤ) :
    E χ (a 0) (k + ((p + 2 : ℕ) + 1)) = -E χ (a 0) k := by
  have e1 : ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + (p + 1 : ℕ) + 2, a (p + 1)) = S χ (a 0) (k + 1) (p + 2) := fun k => by
    rw [show 2 * k + kp χ (a 0) + ((p + 1 : ℕ) : ℤ) + 2 = 2 * (k + 1) + kp χ (a 0) + (p + 1 : ℕ) by ring, A.lv_sum _ (by omega)]
  have e2 : ∀ k : ℤ, lv χ (2 * k + kp χ (a 0) + (p + 1 : ℕ) + 1, a p) = S χ (a 0) (k + 1) (p + 1) := fun k => by
    rw [show 2 * k + kp χ (a 0) + ((p + 1 : ℕ) : ℤ) + 1 = 2 * (k + 1) + kp χ (a 0) + (p : ℕ) by push_cast; ring, A.lv_sum _ (by omega)]
  have hL : ∀ k : ℤ, L k = E χ (a 0) k + S χ (a 0) (k + 1) (p + 2) := fun k => by
    have := h1 k
    rw [e1, e2, A.lv_sum _ (by omega)] at this
    have a1 := S_succ χ (a 0) (k + 1) (p + 1)
    have a2 := S_succ χ (a 0) k (p + 2)
    rw [S_succ' χ (a 0) k (p + 2)] at a2
    rw [show k + 1 + ((p + 1 : ℕ) : ℤ) = k + ((p + 2 : ℕ) : ℤ) by push_cast; ring] at a1
    rw [a2]
    rw [show p + 1 + 1 = p + 2 from rfl] at a1 this
    rw [a1] at this
    have h : L k = S χ (a 0) k (p + 2) + (S χ (a 0) (k + 1) (p + 1) + E χ (a 0) (k + ((p + 2 : ℕ) : ℤ))) - S χ (a 0) (k + 1) (p + 1) := by rw [this]; abel
    rw [h]; abel
  have h := h2 k
  rw [hL, hL, e1] at h
  have a1 := S_succ χ (a 0) (k + 1) (p + 2)
  rw [S_succ' χ (a 0) (k + 1) (p + 2)] at a1
  rw [a1, two_smul, show k + 1 + ((p + 2 : ℕ) : ℤ) = k + ((p + 2 : ℕ) + 1) by ring] at h
  have : E χ (a 0) (k + ((p + 2 : ℕ) + 1)) = (E χ (a 0) k + S χ (a 0) (k + 1) (p + 2) + (S χ (a 0) (k + 1) (p + 2) + E χ (a 0) (k + ((p + 2 : ℕ) + 1)))) - S χ (a 0) (k + 1) (p + 2) - S χ (a 0) (k + 1) (p + 2) - E χ (a 0) k := by abel
  rw [this, h]; abel

end gen

/-- the nodes `0, 1, 2, …` of a diagram on `Fin n` -/
def nd (n : ℕ) (i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem nd_val {n i : ℕ} (h : i < n + 1) : (nd n i : ℕ) = i := Nat.mod_eq_of_lt h

section typeB
variable {W : Type} [Group W] [Finite W] {p : ℕ} {cs : CoxeterSystem (CoxeterMatrix.B (p + 2 + 1)) W} (χ : Bicolouring cs)

theorem B3 {i j : ℕ} (hi : i < p + 2 + 1) (hj : j < p + 2 + 1) (h : j + 1 = i ∨ i + 1 = j) (h' : i < p + 2) (h'' : j < p + 2) : CoxeterMatrix.B (p + 2 + 1) (nd (p + 2) i) (nd (p + 2) j) = 3 := by
  rw [FOLDB.entryB]; simp only [Fin.ext_iff, nd_val hi, nd_val hj]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
theorem B4 {i j : ℕ} (h : i = p + 1 ∧ j = p + 2 ∨ i = p + 2 ∧ j = p + 1) : CoxeterMatrix.B (p + 2 + 1) (nd (p + 2) i) (nd (p + 2) j) = 4 := by
  rw [FOLDB.entryB]; simp only [Fin.ext_iff, nd_val (show i < p + 2 + 1 by omega), nd_val (show j < p + 2 + 1 by omega)]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
theorem B2 {i : ℕ} (hi : i < p + 2 + 1) (j : Fin (p + 2 + 1)) (h : (j : ℕ) ≠ i) (h1 : (j : ℕ) + 1 ≠ i) (h2 : i + 1 ≠ j) : CoxeterMatrix.B (p + 2 + 1) j (nd (p + 2) i) = 2 := by
  rw [FOLDB.entryB]; simp only [Fin.ext_iff, nd_val hi]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem nd_ne {n i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) (h : i ≠ j) : nd n i ≠ nd n j := fun e => h (by have := congrArg Fin.val e; rwa [nd_val hi, nd_val hj] at this)

theorem armB0 (hp : 2 ≤ p) : Arm0 χ (p + 2) (nd (p + 2)) where
  hr := by omega
  inj i j hi hj h := by by_contra h'; exact nd_ne (by omega) (by omega) h' h
  col i hi := col_ne (nd_ne (by omega) (by omega) (by omega)) (by rw [B3 (by omega) (by omega) (by omega) (by omega) (by omega)]; norm_num)
  z := by
    have := root_exp (cs := cs) (i := nd (p + 2) 0) {nd (p + 2) 1} (fun _ => 1) (by rw [mem_singleton]; exact nd_ne (by omega) (by omega) (by omega))
      (fun j hj => by rw [mem_singleton.1 hj]; exact g3 (B3 (by omega) (by omega) (by omega) (by omega) (by omega)))
      (fun j hj hj' => by
        rw [mem_singleton, Fin.ext_iff, nd_val (by omega)] at hj
        rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
        exact B2 (by omega) j (by omega) (by omega) (by omega))
    rwa [sum_singleton, one_smul] at this
  s i hi := by
    have := root_exp (cs := cs) (i := nd (p + 2) (i + 1)) {nd (p + 2) i, nd (p + 2) (i + 2)} (fun _ => 1)
      (by rw [mem_insert, mem_singleton, not_or]; exact ⟨nd_ne (by omega) (by omega) (by omega), nd_ne (by omega) (by omega) (by omega)⟩)
      (fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        · exact g3 (B3 (by omega) (by omega) (by omega) (by omega) (by omega))
        · rw [mem_singleton.1 hj]; exact g3 (B3 (by omega) (by omega) (by omega) (by omega) (by omega)))
      (fun j hj hj' => by
        rw [mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff, nd_val (by omega), nd_val (by omega)] at hj
        rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
        exact B2 (by omega) j (by omega) (by omega) (by omega))
    rwa [sum_pair (nd_ne (by omega) (by omega) (by omega)), one_smul, one_smul, ← sub_sub] at this

theorem armB (hp : 2 ≤ p) : Arm χ (p + 2) (nd (p + 2)) where
  toArm0 := armB0 χ hp
  ord := (MILJOIN.ord_B (by omega) χ).trans (by ring)
  per := by
    have A := armB0 χ hp
    have c1 : χ.colour (nd (p + 2) (p + 2)) = !χ.colour (nd (p + 2) (p + 1)) := col_ne (nd_ne (by omega) (by omega) (by omega)) (by rw [B4 (by omega)]; norm_num)
    have c0 : χ.colour (nd (p + 2) p) = !χ.colour (nd (p + 2) (p + 1)) := by rw [A.col p (by omega), Bool.not_not]
    have ne : nd (p + 2) p ≠ nd (p + 2) (p + 2) := nd_ne (by omega) (by omega) (by omega)
    have q2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    refine A.per_of (fun k => √2 • lv χ (2 * k + kp χ (nd (p + 2) 0) + (p + 1 : ℕ) + 1, nd (p + 2) (p + 2))) (fun k => ?_) (fun k => ?_)
    · have r1 := root_exp (cs := cs) (i := nd (p + 2) (p + 1)) {nd (p + 2) p, nd (p + 2) (p + 2)} (fun j => if j = nd (p + 2) p then 1 else √2)
        (by rw [mem_insert, mem_singleton, not_or]; exact ⟨nd_ne (by omega) (by omega) (by omega), nd_ne (by omega) (by omega) (by omega)⟩)
        (fun j hj => by
          rcases mem_insert.1 hj with rfl | hj
          · rw [ite_eq_left rfl]; exact g3 (B3 (by omega) (by omega) (by omega) (by omega) (by omega))
          · rw [mem_singleton.1 hj, ite_eq_right ne.symm]; exact g4 (B4 (by omega)))
        (fun j hj hj' => by
          rw [mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff, nd_val (by omega), nd_val (by omega)] at hj
          rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
          exact B2 (by omega) j (by omega) (by omega) (by omega))
      have m := mesh χ (A.pl (p + 1) (by omega) k) r1 (fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        · exact c0
        · rw [mem_singleton.1 hj]; exact c1)
      rw [sum_pair ne, ite_eq_left rfl, ite_eq_right ne.symm, one_smul] at m
      exact m
    · have r1 := root_exp (cs := cs) (i := nd (p + 2) (p + 2)) {nd (p + 2) (p + 1)} (fun _ => √2) (by rw [mem_singleton]; exact nd_ne (by omega) (by omega) (by omega))
        (fun j hj => by rw [mem_singleton.1 hj]; exact g4 (B4 (by omega)))
        (fun j hj hj' => by
          rw [mem_singleton, Fin.ext_iff, nd_val (by omega)] at hj
          rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
          have := j.isLt
          exact B2 (by omega) j (by omega) (by omega) (by omega))
      have m := mesh χ (pl_next (A.pl (p + 1) (by omega) k) c1) r1 (fun j hj => by rw [mem_singleton.1 hj, c1, Bool.not_not])
      rw [sum_singleton] at m
      rw [show 2 * (k + 1) + kp χ (nd (p + 2) 0) + ((p + 1 : ℕ) : ℤ) + 1 = 2 * k + kp χ (nd (p + 2) 0) + ((p + 1 : ℕ) : ℤ) + 1 + 2 by ring, ← smul_add, m, smul_smul, q2, add_assoc _ (1 : ℤ) 1]
      rfl

/-- type `B_n`, `n ≥ 79` -/
theorem typeB (hp : 76 ≤ p) : ¬ ∃ f : MvPolynomial (Fin (p + 2 + 1)) ℂ, IsInv cs (1 * χ.order + 2) f ∧ ∀ z : Fin (p + 2 + 1) → ℂ, z ≠ 0 → z ∈ Cone χ 1 → 0 < (eval z f).re :=
  (armB χ (by omega)).main (MILJOIN.irr_B (by omega)) (by omega)

end typeB

section typeD
variable {W : Type} [Group W] [Finite W] {p : ℕ} {cs : CoxeterSystem (TYPED.coxD (p + 3 + 1)) W} (χ : Bicolouring cs)

theorem D3 {i j : ℕ} (h : j + 1 = i ∧ i < p + 3 ∨ i + 1 = j ∧ j < p + 3 ∨ i = p + 1 ∧ j = p + 3 ∨ j = p + 1 ∧ i = p + 3) : TYPED.coxD (p + 3 + 1) (nd (p + 3) i) (nd (p + 3) j) = 3 := by
  rw [TYPED.coxD_apply]; unfold TYPED.adj; simp only [Fin.ext_iff, nd_val (show i < p + 3 + 1 by omega), nd_val (show j < p + 3 + 1 by omega)]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
theorem D2 {i : ℕ} (hi : i < p + 3 + 1) (j : Fin (p + 3 + 1)) (h : (j : ℕ) ≠ i) (h1 : ¬(((j : ℕ) + 1 = i ∧ i < p + 3) ∨ (i + 1 = j ∧ (j : ℕ) < p + 3) ∨ (i = p + 1 ∧ (j : ℕ) = p + 3) ∨ ((j : ℕ) = p + 1 ∧ i = p + 3))) :
    TYPED.coxD (p + 3 + 1) j (nd (p + 3) i) = 2 := by
  rw [TYPED.coxD_apply]; unfold TYPED.adj; simp only [Fin.ext_iff, nd_val hi]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem armD0 (hp : 2 ≤ p) : Arm0 χ (p + 2) (nd (p + 3)) where
  hr := by omega
  inj i j hi hj h := by by_contra h'; exact nd_ne (by omega) (by omega) h' h
  col i hi := col_ne (nd_ne (by omega) (by omega) (by omega)) (by rw [D3 (by omega)]; norm_num)
  z := by
    have := root_exp (cs := cs) (i := nd (p + 3) 0) {nd (p + 3) 1} (fun _ => 1) (by rw [mem_singleton]; exact nd_ne (by omega) (by omega) (by omega))
      (fun j hj => by rw [mem_singleton.1 hj]; exact g3 (D3 (by omega)))
      (fun j hj hj' => by
        rw [mem_singleton, Fin.ext_iff, nd_val (by omega)] at hj
        rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
        exact D2 (by omega) j (by omega) (by omega))
    rwa [sum_singleton, one_smul] at this
  s i hi := by
    have := root_exp (cs := cs) (i := nd (p + 3) (i + 1)) {nd (p + 3) i, nd (p + 3) (i + 2)} (fun _ => 1)
      (by rw [mem_insert, mem_singleton, not_or]; exact ⟨nd_ne (by omega) (by omega) (by omega), nd_ne (by omega) (by omega) (by omega)⟩)
      (fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        · exact g3 (D3 (by omega))
        · rw [mem_singleton.1 hj]; exact g3 (D3 (by omega)))
      (fun j hj hj' => by
        rw [mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff, nd_val (by omega), nd_val (by omega)] at hj
        rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
        exact D2 (by omega) j (by omega) (by omega))
    rwa [sum_pair (nd_ne (by omega) (by omega) (by omega)), one_smul, one_smul, ← sub_sub] at this

theorem armD (hp : 2 ≤ p) : Arm χ (p + 2) (nd (p + 3)) where
  toArm0 := armD0 χ hp
  ord := (TYPED.order_D (by omega) χ).trans (by omega)
  per := by
    have A := armD0 χ hp
    have c1 : ∀ i, i = p + 2 ∨ i = p + 3 → χ.colour (nd (p + 3) i) = !χ.colour (nd (p + 3) (p + 1)) := fun i hi => col_ne (nd_ne (by omega) (by omega) (by omega)) (by rw [D3 (by omega)]; norm_num)
    have c0 : χ.colour (nd (p + 3) p) = !χ.colour (nd (p + 3) (p + 1)) := by rw [A.col p (by omega), Bool.not_not]
    have ne : nd (p + 3) p ∉ ({nd (p + 3) (p + 2), nd (p + 3) (p + 3)} : Finset (Fin (p + 3 + 1))) := by
      rw [mem_insert, mem_singleton, not_or]; exact ⟨nd_ne (by omega) (by omega) (by omega), nd_ne (by omega) (by omega) (by omega)⟩
    have ne' : nd (p + 3) (p + 2) ≠ nd (p + 3) (p + 3) := nd_ne (by omega) (by omega) (by omega)
    refine A.per_of (fun k => lv χ (2 * k + kp χ (nd (p + 3) 0) + (p + 1 : ℕ) + 1, nd (p + 3) (p + 2)) + lv χ (2 * k + kp χ (nd (p + 3) 0) + (p + 1 : ℕ) + 1, nd (p + 3) (p + 3))) (fun k => ?_) (fun k => ?_)
    · have r1 := root_exp (cs := cs) (i := nd (p + 3) (p + 1)) {nd (p + 3) p, nd (p + 3) (p + 2), nd (p + 3) (p + 3)} (fun j => 1)
        (by rw [mem_insert, mem_insert, mem_singleton, not_or, not_or]; exact ⟨nd_ne (by omega) (by omega) (by omega), nd_ne (by omega) (by omega) (by omega), nd_ne (by omega) (by omega) (by omega)⟩)
        (fun j hj => by
          rw [mem_insert, mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> exact g3 (D3 (by omega)))
        (fun j hj hj' => by
          rw [mem_insert, mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, nd_val (by omega), nd_val (by omega), nd_val (by omega)] at hj
          rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
          exact D2 (by omega) j (by omega) (by omega))
      have m := mesh χ (A.pl (p + 1) (by omega) k) r1 (fun j hj => by
        rw [mem_insert, mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact c0
        · exact c1 _ (Or.inl rfl)
        · exact c1 _ (Or.inr rfl))
      rw [sum_insert ne, sum_pair ne', one_smul, one_smul, one_smul] at m
      exact m
    · have m : ∀ i, i = p + 2 ∨ i = p + 3 → lv χ (2 * k + kp χ (nd (p + 3) 0) + (p + 1 : ℕ) + 1, nd (p + 3) i) + lv χ (2 * k + kp χ (nd (p + 3) 0) + (p + 1 : ℕ) + 1 + 2, nd (p + 3) i) =
          lv χ (2 * k + kp χ (nd (p + 3) 0) + (p + 1 : ℕ) + 2, nd (p + 3) (p + 1)) := fun i hi => by
        have r1 := root_exp (cs := cs) (i := nd (p + 3) i) {nd (p + 3) (p + 1)} (fun _ => 1) (by rw [mem_singleton]; exact nd_ne (by omega) (by omega) (by omega))
          (fun j hj => by rw [mem_singleton.1 hj]; exact g3 (D3 (by omega)))
          (fun j hj hj' => by
            rw [mem_singleton, Fin.ext_iff, nd_val (by omega)] at hj
            rw [Ne, Fin.ext_iff, nd_val (by omega)] at hj'
            have := j.isLt
            exact D2 (by omega) j (by omega) (by omega))
        have m := mesh χ (pl_next (A.pl (p + 1) (by omega) k) (c1 i hi)) r1 (fun j hj => by rw [mem_singleton.1 hj, c1 i hi, Bool.not_not])
        rw [sum_singleton, one_smul, add_assoc _ (1 : ℤ) 1] at m
        exact m
      rw [show 2 * (k + 1) + kp χ (nd (p + 3) 0) + ((p + 1 : ℕ) : ℤ) + 1 = 2 * k + kp χ (nd (p + 3) 0) + ((p + 1 : ℕ) : ℤ) + 1 + 2 by ring, two_smul]
      nth_rewrite 1 [← m _ (Or.inl rfl)]
      rw [← m _ (Or.inr rfl)]; abel

/-- type `D_n`, `n ≥ 80` -/
theorem typeD (hp : 76 ≤ p) : ¬ ∃ f : MvPolynomial (Fin (p + 3 + 1)) ℂ, IsInv cs (1 * χ.order + 2) f ∧ ∀ z : Fin (p + 3 + 1) → ℂ, z ≠ 0 → z ∈ Cone χ 1 → 0 < (eval z f).re :=
  (armD χ (by omega)).main (TYPED.irrD (by omega)) (by omega)

end typeD
end ARM
end
end Arm5

namespace LVONEID
open MvPolynomial

/-- **No form for the identity.** Words: *Let `m = 1`, and let `W` be of type `B_n` with `n ≥ 79` or of type `D_n` with `n ≥ 80`. Then no `W`-invariant form
of degree `h + 2` has positive real part on `C_1 \ {0}`. So the hypothesis of Remark 9.3 does not hold with `Ψ = id`.*

Hand proof. For `B_n` the nodes `0, …, n-2` and for `D_n` the nodes `0, …, n-3` form an arm in the sense of `ARM.Arm`, with `r = n - 1` and `r = n - 2`; in both cases `h = 2(r+1)`. The period `e_(k+r+1) = - e_k` comes
from the mesh relations at the last node of the arm and at the remaining nodes. For `B_n` with the last node `b`: `√2 l_b = e_k + … + e_(k+n-1)`. For `D_n` with the two leaves `b, b'`: `l_b + l_b' = e_k + … + e_(k+n-2)`.
Call this sum `I(k)`, a sum of `r + 1` vectors. The mesh relation at the remaining nodes gives `I(k) + I(k+1) = 2(e_(k+1) + … + e_(k+r))`, that is `e_k + e_(k+r+1) = 0`. Now `ARM.Arm.main` applies, with `r ≥ 78`.

Fidelity. `LEVONE.Cone χ 1` is the union of the cones spanned by the vectors `ρ_1(v)`, `v` a vertex of a facet of the complex of level one, for the colouring `χ`; it contains `0`, and `z ≠ 0` is a separate condition. It is the
set in the theorem `LEVONE.form_two`, and the statement here is the negation of the conclusion of `form_two` for the types `B_n` and `D_n`. `χ.order` is the order of the product of the two colour products, the Coxeter number `h`.
`LEVONE.IsInv cs D f` says that `f` is homogeneous of degree `D` and invariant under `W` in the basis of the simple roots; the coefficients are complex. The group is any finite group `W` with a Coxeter system of the matrix
`CoxeterMatrix.B n` of Mathlib, or `TYPED.coxD n`, the Coxeter matrix of the diagram `D_n` (Mathlib's `CoxeterMatrix.D` at this version is a different matrix). The colouring is arbitrary, so both colourings are covered.
Differences from the printed words: none in strength; Remark 9.3 is not a part of the Lean statement, and the ranks below `79` and `80` are not treated. -/
theorem no_form :
    (∀ n : ℕ, 79 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : F16.Bicolouring cs),
      ¬ ∃ f : MvPolynomial (Fin n) ℂ, LEVONE.IsInv cs (χ.order + 2) f ∧ ∀ z : Fin n → ℂ, z ∈ LEVONE.Cone χ 1 → z ≠ 0 → 0 < (eval z f).re) ∧
    (∀ n : ℕ, 80 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : F16.Bicolouring cs),
      ¬ ∃ f : MvPolynomial (Fin n) ℂ, LEVONE.IsInv cs (χ.order + 2) f ∧ ∀ z : Fin n → ℂ, z ∈ LEVONE.Cone χ 1 → z ≠ 0 → 0 < (eval z f).re) := by
  constructor
  · intro n hn W _ _ cs χ
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 + 1 := ⟨n - 3, by omega⟩
    rintro ⟨f, h1, h2⟩
    exact ARM.typeB χ (by omega) ⟨f, by rwa [one_mul], fun z a b => h2 z b a⟩
  · intro n hn W _ _ cs χ
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 3 + 1 := ⟨n - 4, by omega⟩
    rintro ⟨f, h1, h2⟩
    exact ARM.typeD χ (by omega) ⟨f, by rwa [one_mul], fun z a b => h2 z b a⟩

end LVONEID
