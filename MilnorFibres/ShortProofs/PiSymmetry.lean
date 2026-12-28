/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.PositiveCore

/-!
# (8.5): scaling of the integrals, and the symmetries of the set `Π_{n,m}`; the two residues are real

PRINTED TEXT (Section 8.1, after Definition 8.4): "By the substitution $p\mapsto rp$, $\int g_{rx}(p)\,dp=r^{\kappa}\int g_x(p)\,dp$, $\kappa=m(n-1)+1$, over corresponding paths, for $r\in\C^*$. In particular $\Pi_{n,m}$ is stable under positive scaling, and it is stable under all signed permutations of the coordinates."

PRINTED TEXT (Section 8.2): "Let $x\in\Pi_{n,m}\setminus\{0\}$. A path from a zero to the neighbourhood of a pole at $0$, around it, and back has the integral $\pm2\pi\ii r_1$, because $g_x$ is one-valued there. In the same way a path around a large circle gives $\pm2\pi\ii r_2$ if $n$ is even, and $r_2=0$ if $n$ is odd. So $\pi\ii r_1(x)$ and $\pi\ii r_2(x)$ are real for $x\in\Pi_{n,m}$."

HAND PROOF. `φ_x(p) = p^(-2m) ∏ (p² - x_k²)^m`. So `φ_(rx)(rp) = r^(2m(n-1)) φ_x(p)`, also at `p = 0` if `0` is no pole. If `δ` is a path for `x` with the branch `g`, `g² = φ_x ∘ δ`, then `rδ` with the branch `r^(m(n-1)) g` is a path for `rx`, and its integral is `r^(m(n-1)) r` times that of `δ`. The zeros of `φ_(rx)` are the multiples by `r` of those of `φ_x`. If `r > 0` and `x` is in `Π`,
take a path between zeros for `rx`; its multiple by `r⁻¹` is a path between zeros for `x`, so its integral is real, and `r^κ` is real.
`φ_x` depends only on the numbers `x_k²` with their multiplicities. A signed permutation keeps them, so it keeps `φ_x`, the pole, the paths and the integrals.
The two residues: this is in the library (`PLZ1.hasHeight_of_mem`): the difference of two values of the primitive around a pole is a period, so its imaginary part is `0`.

FIDELITY. `IsPath φ Pole δ g s t`: `δ` is a continuous, piecewise `C¹` path on `[s, t]` that avoids the pole and has no zero of `φ` in its interior, and `g` is a continuous branch of `φ^(1/2)` along it. `val δ g s t` is `∫ g dp` along `δ`. `PiSet n m` is Definition 8.4.
`scale`: for each `r ≠ 0` in `ℂ` the path `rδ` with the branch `r^(m(n-1)) g` is a path for `rx`, it has the same zeros at its ends, and its integral is `r^(m(n-1)+1)` times that for `x`. `pi_scale`: for real `r > 0`, `x` is in `Π` if and only if `rx` is. `pi_signed`: for each permutation `τ` and signs `s_k = ±1`, `x` is in `Π` if and only if the vector with the coordinates `s_k x_(τ k)` is.
`residues_real`: `rho1 m 1 x` and `rho2 m 1 x` are the library numbers `i i^(nm) v_(m-1)(x)` and `i u_(m(n-1)+1)(x)`; here `v_j` and `u_j` are the coefficients of the expansions of `g_x` at `0` and at `∞`, `r_1 = i^(nm) v_(m-1)`, `r_2 = u_(m(n-1)+1)`. So `rho1`, `rho2` are `i r_1`, `i r_2`, and `π i r_1`, `π i r_2` are real because `π` is. This holds also if `0` is no pole (then the number `r_1` of the library is `0`). `n ≥ 1`, `m ≥ 1`. No cited theorem.

Reader verdicts:
- `MilnorFibres.PiSymmetry.residues_real`: SAME, (8.5): rho_1 = i a_{-1} and rho_2 = i b_{-1}; the text has m odd, n >= 2 and x not 0 in this paragraph, where the statement has content.
- `MilnorFibres.PiSymmetry.pi_signed`: SAME, Section 8.1, the signed permutations: Pi is stable under all signed permutations (as an equivalence).
- `MilnorFibres.PiSymmetry.scale`: SAME, (8.1): Factor r^{m(n-1)+1} over corresponding paths, for each complex r not 0.
- `MilnorFibres.PiSymmetry.pi_scale`: SAME, Section 8.1, the positive scaling: Pi is stable under positive scaling (as an equivalence).
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.PiSymmetry
open PLZ1 Set
variable {n m : ℕ}

theorem zc_smul {r : ℂ} (hr : r ≠ 0) (x : Fin n → ℂ) : zc (r • x) = zc x := by
  unfold zc; congr 1; ext k; simp [hr]

theorem pole_smul {r : ℂ} (hr : r ≠ 0) (x : Fin n → ℂ) (p : ℂ) : r * p ∈ pole (r • x) ↔ p ∈ pole x := by
  unfold pole; simp only [mem_setOf_eq, zc_smul hr, mul_eq_zero, hr, false_or]

/-- `φ_(rx)(rp) = r^(2m(n-1)) φ_x(p)` -/
theorem phi_smul (hn : 1 ≤ n) {r : ℂ} (hr : r ≠ 0) (x : Fin n → ℂ) (p : ℂ) : phi m (r • x) (r * p) = (r ^ (m * (n - 1))) ^ 2 * phi m x p := by
  classical
  unfold phi
  have h1 : (Finset.univ.filter fun k => (r • x) k ≠ 0) = Finset.univ.filter fun k => x k ≠ 0 := by ext k; simp [hr]
  have h2 : ∀ k, ((r * p) ^ 2 - (r • x) k ^ 2) ^ m = (r ^ 2) ^ m * (p ^ 2 - x k ^ 2) ^ m := fun k => by
    rw [← mul_pow]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h3 : (Finset.univ.filter fun k => x k = 0).card + (Finset.univ.filter fun k => x k ≠ 0).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun k => x k = 0)
    simpa using this
  rw [zc_smul hr, h1, Finset.prod_congr rfl fun k _ => h2 k, Finset.prod_mul_distrib, Finset.prod_const, mul_zpow]
  have h4 : r ^ (2 * (m : ℤ) * ((zc x : ℤ) - 1)) * ((r ^ 2) ^ m) ^ (Finset.univ.filter fun k => x k ≠ 0).card = (r ^ (m * (n - 1))) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hr]
    congr 1
    have h5 : (zc x : ℤ) + ((Finset.univ.filter fun k => x k ≠ 0).card : ℤ) = n := by exact_mod_cast h3
    have h6 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
    push_cast [h6]
    linear_combination (2 * (m : ℤ)) * h5
  rw [← h4]; ring

/-- **the integral of `g_(rx)` over the path `rδ`** -/
theorem scale (hn : 1 ≤ n) {r : ℂ} (hr : r ≠ 0) {x : Fin n → ℂ} {δ g : ℝ → ℂ} {s t : ℝ} (h : IsPath (phi m x) (pole x) δ g s t) :
    IsPath (phi m (r • x)) (pole (r • x)) (fun τ => r * δ τ) (fun τ => r ^ (m * (n - 1)) * g τ) s t ∧
    (∀ τ, phi m (r • x) (r * δ τ) = 0 ↔ phi m x (δ τ) = 0) ∧
    val (fun τ => r * δ τ) (fun τ => r ^ (m * (n - 1)) * g τ) s t = r ^ (m * (n - 1) + 1) * val δ g s t := by
  have hz : ∀ τ, phi m (r • x) (r * δ τ) = 0 ↔ phi m x (δ τ) = 0 := fun τ => by
    rw [phi_smul hn hr, mul_eq_zero, or_iff_right (pow_ne_zero _ (pow_ne_zero _ hr))]
  have hd : ∀ τ, deriv (fun τ => r * δ τ) τ = r * deriv δ τ := fun τ => deriv_const_mul_field r
  refine ⟨⟨h.le, continuousOn_const.mul h.cont, ?_, continuousOn_const.mul h.gcont, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩, hz, ?_⟩
  · obtain ⟨F, C, hF⟩ := h.pw
    refine ⟨F, ‖r‖ * C, fun τ h1 h2 => ⟨contDiffAt_const.mul (hF τ h1 h2).1, ?_⟩⟩
    rw [hd, norm_mul]; exact mul_le_mul_of_nonneg_left (hF τ h1 h2).2 (norm_nonneg _)
  · rw [mul_pow, h.root τ hτ, phi_smul hn hr]
  · rw [pole_smul hr]; exact h.pole τ hτ
  · rw [Ne, hz]; exact h.free τ hτ
  · unfold val
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [hd]; ring

/-- **`Π_{n,m}` is stable under positive scaling** -/
theorem pi_scale (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (x : Fin n → ℂ) : (r • x ∈ PiSet n m ↔ x ∈ PiSet n m) := by
  have key : ∀ {r : ℝ}, 0 < r → ∀ {x : Fin n → ℂ}, r • x ∈ PiSet n m → x ∈ PiSet n m := by
    intro r hr x hx δ g s t h h1 h2
    have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have e : r • x = (r : ℂ) • x := funext fun k => rfl
    rw [e] at hx
    obtain ⟨k1, k2, k3⟩ := scale hn hc h
    have k4 := hx _ _ s t k1 ((k2 s).2 h1) ((k2 t).2 h2)
    rw [k3, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at k4
    exact (mul_eq_zero.1 k4).resolve_left (pow_pos hr _).ne'
  refine ⟨key hr, fun hx => key (inv_pos.2 hr) ?_⟩
  rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- `φ_x` does not change under a signed permutation -/
theorem phi_signed (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    phi m (fun k => s k * x (τ k)) = phi m x ∧ pole (fun k => s k * x (τ k)) = pole x := by
  classical
  have h0 : ∀ k, s k * x (τ k) = 0 ↔ x (τ k) = 0 := fun k => by rcases hs k with h | h <;> simp [h]
  have h1 : zc (fun k => s k * x (τ k)) = zc x := by
    unfold zc
    simp only [h0]
    exact Finset.card_bij (fun k _ => τ k) (fun k hk => by simpa using hk) (fun a _ b _ h => τ.injective h) fun b hb => ⟨τ.symm b, by simpa using hb, by simp⟩
  refine ⟨funext fun p => ?_, by unfold pole; rw [h1]⟩
  unfold phi
  rw [h1]; congr 1
  refine Finset.prod_bij (fun k _ => τ k) (fun k hk => ?_) (fun a _ b _ h => τ.injective h) (fun b hb => ⟨τ.symm b, ?_, by simp⟩) fun k _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ne, h0] at hk ⊢; exact hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ne, h0, Equiv.apply_symm_apply] at hb ⊢; exact hb
  · have : (s k * x (τ k)) ^ 2 = x (τ k) ^ 2 := by rcases hs k with h | h <;> rw [h] <;> ring
    rw [this]

/-- **`Π_{n,m}` is stable under all signed permutations** -/
theorem pi_signed (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) : (fun k => s k * x (τ k)) ∈ PiSet n m ↔ x ∈ PiSet n m := by
  obtain ⟨h1, h2⟩ := phi_signed (m := m) τ s hs x
  unfold PiSet
  rw [mem_setOf_eq, mem_setOf_eq, h1, h2]

/-- **the two residues are real**: `π i r_1(x)` and `π i r_2(x)` for `x` in `Π_{n,m}`, `x ≠ 0` -/
theorem residues_real (hn : 1 ≤ n) (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) :
    ((Real.pi : ℂ) * DNPOS.rho1 m 1 x).im = 0 ∧ ((Real.pi : ℂ) * DNPOS.rho2 m 1 x).im = 0 := by
  have h := hasHeight_of_mem hn hm hx hx0
  exact ⟨by rw [Complex.im_ofReal_mul, h.r1, mul_zero], by rw [Complex.im_ofReal_mul, h.r2, mul_zero]⟩
end MilnorFibres.PiSymmetry
end
#print axioms MilnorFibres.PiSymmetry.scale
#print axioms MilnorFibres.PiSymmetry.pi_scale
#print axioms MilnorFibres.PiSymmetry.pi_signed
#print axioms MilnorFibres.PiSymmetry.residues_real
