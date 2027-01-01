/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Strong.Definitions
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

/-!
# A singular fixed point from an eigenvalue

HAND PROOF. Let `T` be a system of degree `D`: homogeneous, equivariant, with the only zero `0`.
(1) Let `T(x) = a x` with `x ≠ 0` and `dT(x) u = a u` with `u ≠ 0`. Then `a ≠ 0`, because `0` is the only zero. Take `s` with
`s^(D-1) = a⁻¹`. Then `s x` is a fixed point, and `dT(s x) = s^(D-1) dT(x)` has the eigenvector `u` with the eigenvalue `1`
(`fixed_singular`).
(2) `not_reduced_of_singular`: let `p` be a fixed point with `dT(p) u = u`, `u ≠ 0`. There are at most `D^n` fixed points, so
there is a polynomial `G` that is `1` at `p` and `0` at the other fixed points. The polynomials `(X_k - p_k) G` vanish at all
fixed points. If the quotient by the ideal of the `T_i - X_i` were reduced, they would be in this ideal. But each member of
the ideal has the derivative `0` at `p` in the direction `u`, and `(X_k - p_k) G` has the derivative `u_k`. Take `k` with
`u_k ≠ 0`; this is a contradiction.
(3) `Thm8` is the proposition that, for `k = 1` and each rank `n ≥ 3`, there is a system with a quotient that is not reduced and
with a singular fixed point. `EigenHsop` is the proposition that there is a system with `x`, `u` and `a` as in (1), and `ParHsop`
is the same with an `x` whose stabilizer fixes only the line of `x`. By (1) and (2) `EigenHsop` gives `Thm8`; `ParHsop` gives
`EigenHsop` by leaving out the condition on the stabilizer.

FIDELITY. This is a support file and it states no printed result of the papers. It proves the implications of (3); it does
not prove any of the three propositions.
-/

open MvPolynomial Matrix NCCount

open NCL (EV)

namespace NRK1

/-- **Theorem 8** of the parking proof (k = 1): for every finite irreducible real reflection group `W` of rank `n ≥ 3` and each Coxeter
element `c` (`h = orderOf c`) there is a choice `Θ` as in (2.4) (`PARKSTRONG.Choice W c 0`: homogeneous of degree `h + 1`, `0` the only common
zero, finite quotient, `W`-equivariant) whose fixed-point scheme `C[V]/(Θ - x)` is not reduced, with a point of `V^Θ` at which the Jacobian
matrix of `Θ - x` is singular. NOT proved in this file: see `thm8_of_eigen`. -/
def Thm8 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W), 3 ≤ n → IsFinIrrRefl W → IsCoxeterElt W c →
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c 0 θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) ∧
      ∃ p ∈ C86.VT θ, (Matrix.of fun i j => eval p (pderiv j (θ i - X i))).det = 0

/-- **the open step** (not proved in Lean): a choice `Θ` and a line `C x` with `Θ(x) = a x` on which `a` is also an eigenvalue of the
derivative `DΘ(x)`. In the hand proof: the hsop in the kernel of the linear form `ell` (N, Theorem 7 with Lemmas 1, 2, 3, 5, for `-1 ∉ W`;
S, Section 6.3, for `-1 ∈ W`; N and S as in the header). -/
def EigenHsop : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W), 3 ≤ n → IsFinIrrRefl W → IsCoxeterElt W c →
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c 0 θ ∧
      ∃ (x u : Fin n → ℂ) (a : ℂ), x ≠ 0 ∧ u ≠ 0 ∧ (fun i => eval x (θ i)) = a • x ∧
        (Matrix.of fun i j => eval x (pderiv j (θ i))) *ᵥ u = a • u

section endgame

variable {n : ℕ}

/-- the Jacobian matrix of `Θ - x` is `JΘ - 1` -/
theorem jac_sub (θ : Fin n → MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ) :
    (Matrix.of fun i j => eval p (pderiv j (θ i - X i))) = (Matrix.of fun i j => eval p (pderiv j (θ i))) - 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [pderiv_X]
  · simp [pderiv_X, Pi.single_apply, h, Matrix.one_apply]

theorem fixed_singular {D : ℕ} (hD : 2 ≤ D) {θ : Fin n → MvPolynomial (Fin n) ℂ}
    (hom : ∀ i, (θ i).IsHomogeneous D) (zero : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0)
    {x u : Fin n → ℂ} {a : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) (hfix : (fun i => eval x (θ i)) = a • x)
    (heig : (Matrix.of fun i j => eval x (pderiv j (θ i))) *ᵥ u = a • u) :
    ∃ s : ℂ, s ≠ 0 ∧ s • x ∈ C86.VT θ ∧ (Matrix.of fun i j => eval (s • x) (pderiv j (θ i - X i))).det = 0 := by
  have hval : ∀ i, eval x (θ i) = a * x i := fun i => by simpa using congrFun hfix i
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero x fun i => by rw [hval i, zero_mul])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (show 0 < D - 1 by omega)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hs
    exact inv_ne_zero ha hs.symm
  have hsD : s ^ D = s * a⁻¹ := by
    rw [← hs, ← pow_succ']; congr 1; omega
  refine ⟨s, hs0, fun i => ?_, ?_⟩
  · rw [map_sub, eval_X, NCL.Dat.hom_eval (hom i), hval i, hsD,
      show s * a⁻¹ * (a * x i) = s * x i by rw [mul_assoc, ← mul_assoc a⁻¹, inv_mul_cancel₀ ha, one_mul]]
    simp
  · rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨u, hu, ?_⟩
    have hM : (Matrix.of fun i j => eval (s • x) (pderiv j (θ i))) = s ^ (D - 1) • (Matrix.of fun i j => eval x (pderiv j (θ i))) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact NCL.Dat.hom_eval ((hom i).pderiv) s x
    rw [jac_sub, hM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig, smul_smul, hs, inv_mul_cancel₀ ha, one_smul,
      sub_self]

theorem fix_finite {σ : Type} [Fintype σ] [DecidableEq σ] {D : ℕ} (hD : 2 ≤ D) (T : σ → MvPolynomial σ ℂ)
    (hT : ∀ t, (T t).IsHomogeneous D) (h0 : ∀ x : σ → ℂ, (∀ t, eval x (T t) = 0) → x = 0) :
    {x : σ → ℂ | ∀ t, eval x (T t - X t) = 0}.Finite := by
  classical
  set F : σ → MvPolynomial σ ℂ := fun t => T t - X t with hF
  obtain ⟨κ, _, a, ha⟩ := NCBez.filt T (fun t => t) D hD hT h0
  have fin : ∀ f, ∃ c : κ → MvPolynomial σ ℂ, f = ∑ k, aeval F (c k) * a k := fun f => by
    obtain ⟨c, -, hc⟩ := ha _ f le_rfl; exact ⟨c, hc⟩
  have hFd : ∀ t, (F t).totalDegree ≤ D := fun t =>
    (totalDegree_sub _ _).trans (max_le (hT t).totalDegree_le (by rw [totalDegree_X]; omega))
  have hup : ∀ Z : Finset (σ → ℂ), (∀ z ∈ Z, ∀ t, eval z (F t) = 0) → Z.card ≤ D ^ Fintype.card σ := by
    intro Z hZ
    obtain ⟨m, e, h1, h2⟩ := NCBez.upper F D hFd rfl a fin Z hZ (fun k => ⟨NCBez.finrank_rtd k, NCBez.finrank_rtd k⟩)
    refine h1.trans ?_
    have := NCBez.growth (Fintype.card σ) m 1 D 1 e (fun k => by simpa using h2 k)
    simpa using NCBez.le_of_growth (Fintype.card σ) m 1 D (e + Fintype.card σ) (by simpa using this)
  by_contra hinf
  obtain ⟨Z, hZ, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (D ^ Fintype.card σ + 1)
  have := hup Z fun z hz t => hZ hz t
  omega

/-- **a singular Jacobian matrix at a point of a finite `V^Θ` makes `C[x]/(Θ - x)` non-reduced** -/
theorem not_reduced_of_singular {θ : Fin n → MvPolynomial (Fin n) ℂ} (hfin : (C86.VT θ).Finite)
    {p : Fin n → ℂ} (hp : p ∈ C86.VT θ) (hdet : (Matrix.of fun i j => eval p (pderiv j (θ i - X i))).det = 0) :
    ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  classical
  intro hr
  obtain ⟨u, hu, hJu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  obtain ⟨G, hG1, hG0⟩ := NCBez.interp hfin.toFinset p (hfin.mem_toFinset.mpr hp)
  have hrad : (X k + C (-(p k))) * G ∈ (PARKSTRONG.pideal θ).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hy' : y ∈ C86.VT θ := fun j => MvPolynomial.mem_zeroLocus_iff.mp hy (θ j - X j) (Ideal.subset_span ⟨j, rfl⟩)
    change eval y ((X k + C (-(p k))) * G) = 0
    by_cases hyp : y = p
    · subst hyp; simp
    · simp [hG0 y (hfin.mem_toFinset.mpr hy') hyp]
  have hrid : (PARKSTRONG.pideal θ).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hr
  have hmem : (X k + C (-(p k))) * G ∈ PARKSTRONG.pideal θ := hrid.radical ▸ hrad
  have hD : ∀ g ∈ PARKSTRONG.pideal θ, eval p g = 0 ∧ NCL.de p u g = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact ⟨hp i, congrFun hJu i⟩
    | zero => exact ⟨map_zero _, by simp [NCL.de]⟩
    | add a b _ _ ha hb => exact ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [NCL.de_add, ha.2, hb.2, add_zero]⟩
    | smul a b _ hb =>
      exact ⟨by rw [smul_eq_mul, map_mul, hb.1, mul_zero], by rw [smul_eq_mul, NCL.de_mul, hb.1, hb.2, mul_zero, mul_zero, add_zero]⟩
  have h1 := (hD _ hmem).2
  have h2 : eval p (X k + C (-(p k))) = 0 := by simp
  rw [NCL.de_mul, NCL.de_add, NCL.de_X, NCL.de_C, hG1, h2, zero_mul, add_zero, add_zero, mul_one] at h1
  exact hk h1

end endgame

/-- **Theorem 8, REDUCED to the open step `EigenHsop`** -/
theorem thm8_of_eigen (h : EigenHsop) : Thm8 := by
  intro n W c hn hW hc
  obtain ⟨θ, hθ, x, u, a, hx, hu, hfix, heig⟩ := h n W c hn hW hc
  haveI := hW.fin
  have hD : 2 ≤ (0 + 1) * orderOf c + 1 := by
    have := orderOf_pos c
    simp only [zero_add, one_mul]
    omega
  obtain ⟨s, -, hsx, hdet⟩ := fixed_singular hD hθ.hom hθ.zero hx hu hfix heig
  exact ⟨θ, hθ, not_reduced_of_singular (fix_finite hD θ hθ.hom hθ.zero) hsx hdet, s • x, hsx, hdet⟩

/-- **the open step in the form of the hand proof** (not proved in Lean): a choice `Θ`, a vector `x ≠ 0` whose stabilizer `P = W_x` fixes
only the line `C x` (in the hand proof: `x` on the line of a fundamental weight, `P` a maximal parabolic), a number `a` with `Θ(x) = a x`, and
`u ≠ 0` with `DΘ(x) u = a u` (in the hand proof: `u` in a block `U_j` of `P`, and `a = λ = σ_j`, that is `ell(Θ) = 0`). -/
def ParHsop : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W), 3 ≤ n → IsFinIrrRefl W → IsCoxeterElt W c →
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c 0 θ ∧
      ∃ (x u : Fin n → ℂ) (a : ℂ), x ≠ 0 ∧
        (∀ y : Fin n → ℂ, (∀ w : W, C86.cM W w *ᵥ x = x → C86.cM W w *ᵥ y = y) → ∃ b : ℂ, y = b • x) ∧
        u ≠ 0 ∧ (fun i => eval x (θ i)) = a • x ∧ (Matrix.of fun i j => eval x (pderiv j (θ i))) *ᵥ u = a • u

/-- the open step in the form of the hand proof gives `EigenHsop` -/
theorem eigen_of_par (h : ParHsop) : EigenHsop := by
  intro n W c hn hW hc
  obtain ⟨θ, hθ, x, u, a, hx, -, hu, hfix, heig⟩ := h n W c hn hW hc
  exact ⟨θ, hθ, x, u, a, hx, hu, hfix, heig⟩

/-- **Theorem 8, REDUCED to the open step in the form of the hand proof** -/
theorem thm8_of_par (h : ParHsop) : Thm8 := thm8_of_eigen (eigen_of_par h)

end NRK1
