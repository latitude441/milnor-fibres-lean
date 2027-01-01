/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.PairFFDvd

@[expose] public section

/-!
# Uniqueness for a polynomial differential equation

HAND PROOF. (1) Let f_i be polynomials in s with a s f_i' = a κ_i f_i − Σ_l A_il f_l, where A(0) = a(0) · diag(λ_i), a(0) ≠ 0, and no κ_i − λ_i is a natural number. Then all f_i are 0 (`ode_zero`). If s^N divides all f_i, write f_i = s^N φ_i. The value at 0 of the equation is (κ_i − λ_i − N) φ_i(0) = 0, so φ_i(0) = 0 and s^(N+1) divides all f_i. So each power of s divides f_i.
(2) Let w be a weighted homogeneous polynomial solution of the system det(B) ∂_n w = (Γᵀ + c Cᵀ) adj(B) w, with the weights (d_i − 1) + (ω − 1) − d_j and with h c = ω − 1. Then w = 0 (`uniq_ode`). Restrict w to the curve with the coordinates s^(d_l) y_l for l ≠ n and with y_n ≠ 0 fixed. The Euler identity gives the derivative along the curve (`th_eul`), and the values at s = 0 and s = 1 are known (`th_zero`, `th_one`). At s = 0 the matrix B is y_n times a constant matrix, and B adj(B) = det(B) gives λ_i = (d_i − 1) + (ω − 1). So κ_i − λ_i = −d_j, which is not a natural number, and (1) applies. At s = 1 this gives w(y) = 0 for each y with y_n ≠ 0. So y_n w = 0, and w = 0.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FLATMAP

namespace X2

variable {n : ℕ}

theorem ev_sum {ι : Type*} (x : ℂ) (s : Finset ι) (f : ι → Polynomial ℂ) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- **The one-variable argument.** A polynomial solution `f` of `a s f' = a κ f - A f` with `A(0) = a(0) diag(λ)`, `a(0) ≠ 0`,
is `0` if no `κ_i - λ_i` is a natural number. -/
theorem ode_zero (f : Fin n → Polynomial ℂ) (a : Polynomial ℂ) (A : Fin n → Fin n → Polynomial ℂ) (κ lam : Fin n → ℂ)
    (ha : a.eval 0 ≠ 0) (hA : ∀ i l, (A i l).eval 0 = if l = i then lam i * a.eval 0 else 0)
    (h : ∀ i, a * (Polynomial.X * Polynomial.derivative (f i)) = a * (Polynomial.C (κ i) * f i) - ∑ l, A i l * f l)
    (hk : ∀ i (k : ℕ), κ i - lam i ≠ k) : ∀ i, f i = 0 := by
  have key : ∀ N : ℕ, ∀ i, (Polynomial.X : Polynomial ℂ) ^ N ∣ f i := by
    intro N
    induction N with
    | zero => intro i; rw [pow_zero]; exact one_dvd _
    | succ N ih =>
      choose φ hφ using ih
      have h1 : ∀ i, a * (Polynomial.C (N : ℂ) * φ i + Polynomial.X * Polynomial.derivative (φ i)) =
          a * (Polynomial.C (κ i) * φ i) - ∑ l, A i l * φ l := fun i => by
        have h2 := h i
        have h3 : Polynomial.X * Polynomial.derivative (f i) =
            Polynomial.X ^ N * (Polynomial.C (N : ℂ) * φ i + Polynomial.X * Polynomial.derivative (φ i)) := by
          rw [hφ i, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
          rcases N with _ | N
          · simp
          · rw [Nat.add_sub_cancel, pow_succ]; ring
        have h4 : ∑ l, A i l * f l = Polynomial.X ^ N * ∑ l, A i l * φ l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [hφ l]; ring
        have h5 : f i = Polynomial.X ^ N * φ i := hφ i
        rw [h3, h4, h5] at h2
        refine mul_left_cancel₀ (pow_ne_zero N Polynomial.X_ne_zero) ?_
        linear_combination h2
      intro i
      have h5 := congrArg (Polynomial.eval 0) (h1 i)
      have h6 : (φ i).eval 0 = 0 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero,
          ev_sum, hA, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h5
        have h7 : a.eval 0 * ((κ i - lam i - N) * (φ i).eval 0) = 0 := by linear_combination -h5
        rcases mul_eq_zero.mp h7 with h8 | h8
        · exact absurd h8 ha
        · exact (mul_eq_zero.mp h8).resolve_left (sub_ne_zero.mpr (hk i N))
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h6
      obtain ⟨ψ, hψ⟩ := Polynomial.X_dvd_iff.mpr h6
      exact ⟨ψ, by rw [hφ i, hψ, pow_succ]; ring⟩
  intro i
  by_contra h0
  have h1 := Polynomial.natDegree_le_of_dvd (key ((f i).natDegree + 1) i) h0
  rw [Polynomial.natDegree_X_pow] at h1
  omega

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

theorem coeff_X_pderiv (i : Fin n) (q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (X i * pderiv i q).coeff m = (m i : ℂ) * q.coeff m := by
  classical
  refine MvPolynomial.induction_on' (P := fun q => (X i * pderiv i q).coeff m = (m i : ℂ) * q.coeff m) q
    (fun u a => ?_) (fun p q hp hq => ?_)
  · rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ), coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  · have e : ∀ r r' : MvPolynomial (Fin n) ℂ, (r + r').coeff m = r.coeff m + r'.coeff m := fun r r' => by simp
    rw [map_add, mul_add, e, e, hp, hq, mul_add]

/-- a polynomial free of `y_n` is constant on the lines parallel to the axis of `y_n` -/
theorem free_line {q : MvPolynomial (Fin n) ℂ} (h : pderiv D.last q = 0) (z : Fin n → ℂ) (s : ℂ) : eval (z + s • D.e) q = eval z q := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := coeff_X_pderiv D.last q m
  rw [h, mul_zero] at h1
  have h2 : m D.last = 0 := by
    have h3 : (m D.last : ℂ) * q.coeff m = 0 := by rw [← h1]; simp
    exact_mod_cast (mul_eq_zero.mp h3).resolve_right (mem_support_iff.mp hm)
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = D.last
  · rw [hi, h2, pow_zero, pow_zero]
  · rw [Pi.add_apply, Pi.smul_apply, NCL.Dat.e, Pi.single_eq_of_ne hi, smul_zero, add_zero]

/-- the restriction to the curve `(s^{d_1} y_1, .., s^{d_{n-1}} y_{n-1}, y_n)` -/
noncomputable def th (y : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun l => if l = D.last then Polynomial.C (y l) else Polynomial.C (y l) * Polynomial.X ^ D.d l

theorem th_X (y : Fin n → ℂ) (l : Fin n) :
    th D y (X l) = if l = D.last then Polynomial.C (y l) else Polynomial.C (y l) * Polynomial.X ^ D.d l := aeval_X _ _

theorem th_C (y : Fin n → ℂ) (c : ℂ) : th D y (C c) = Polynomial.C c := by rw [th, aeval_C]; rfl

theorem th_eul (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    Polynomial.X * Polynomial.derivative (th D y q) + Polynomial.C (D.h * y D.last) * th D y (pderiv D.last q) = th D y (eul D q) := by
  refine MvPolynomial.induction_on (motive := fun q => Polynomial.X * Polynomial.derivative (th D y q) +
    Polynomial.C (D.h * y D.last) * th D y (pderiv D.last q) = th D y (eul D q)) q (fun a => ?_) (fun p q hp hq => ?_) (fun p l hp => ?_)
  · rw [th_C, Polynomial.derivative_C, pderiv_C, derivation_C, map_zero, mul_zero, mul_zero, add_zero]
  · simp only [map_add]
    linear_combination hp + hq
  · have hX : Polynomial.X * Polynomial.derivative (th D y (X l)) + Polynomial.C (D.h * y D.last) * th D y (pderiv D.last (X l)) =
        th D y (eul D (X l)) := by
      have e1 : th D y (eul D (X l)) = Polynomial.C (D.d l : ℂ) * th D y (X l) := by rw [eul_X, map_mul, th_C]
      rw [e1, th_X]
      by_cases hl : l = D.last
      · rw [ite_eq_left hl, hl, pderiv_X_self, map_one, Polynomial.derivative_C, D.d_last, mul_zero, zero_add, mul_one, Polynomial.C_mul]
      · rw [ite_eq_right hl, pderiv_X_of_ne hl, map_zero, mul_zero, add_zero, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        obtain ⟨k, hk⟩ : ∃ k, D.d l = k + 1 := ⟨D.d l - 1, by have := D.d_ge l; omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]; ring
    have e1 : th D y (p * X l) = th D y p * th D y (X l) := map_mul _ _ _
    have e2 : th D y (pderiv D.last (p * X l)) = th D y p * th D y (pderiv D.last (X l)) + th D y (X l) * th D y (pderiv D.last p) := by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    have e3 : th D y (eul D (p * X l)) = th D y p * th D y (eul D (X l)) + th D y (X l) * th D y (eul D p) := by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    rw [e1, e2, e3, Polynomial.derivative_mul]
    linear_combination (th D y (X l)) * hp + (th D y p) * hX

theorem th_zero (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : (th D y q).eval 0 = eval (y D.last • D.e) q := by
  have h : (Polynomial.evalRingHom (0 : ℂ)).comp (th D y : MvPolynomial (Fin n) ℂ →+* Polynomial ℂ) = eval (y D.last • D.e) :=
    MvPolynomial.ringHom_ext (fun c => by
      show Polynomial.eval 0 (th D y (C c)) = _
      rw [th_C, Polynomial.eval_C, eval_C]) fun l => by
      show Polynomial.eval 0 (th D y (X l)) = _
      rw [th_X, eval_X, Pi.smul_apply, NCL.Dat.e]
      by_cases hl : l = D.last
      · rw [ite_eq_left hl, hl, Pi.single_eq_same, Polynomial.eval_C, smul_eq_mul, mul_one]
      · have := D.d_ge l
        rw [ite_eq_right hl, Pi.single_eq_of_ne hl, smul_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), mul_zero]
  exact RingHom.congr_fun h q

theorem th_one (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : (th D y q).eval 1 = eval y q := by
  have h : (Polynomial.evalRingHom (1 : ℂ)).comp (th D y : MvPolynomial (Fin n) ℂ →+* Polynomial ℂ) = eval y :=
    MvPolynomial.ringHom_ext (fun c => by
      show Polynomial.eval 1 (th D y (C c)) = _
      rw [th_C, Polynomial.eval_C, eval_C]) fun l => by
      show Polynomial.eval 1 (th D y (X l)) = _
      rw [th_X, eval_X]
      split_ifs
      · rw [Polynomial.eval_C]
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_C]
  exact RingHom.congr_fun h q

/-- the polynomial matrix `B` -/
noncomputable def Bm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of D.Bp

theorem Bm_ev (z : Fin n → ℂ) : (eval z).mapMatrix (Bm D) = D.B z := rfl

theorem Bm_det (z : Fin n → ℂ) : eval z (Bm D).det = (D.B z).det := by rw [RingHom.map_det, Bm_ev]

theorem Bm_adj (z : Fin n → ℂ) (i j : Fin n) : eval z ((Bm D).adjugate i j) = (D.B z).adjugate i j := by
  have h := congrFun (congrFun (RingHom.map_adjugate (eval z) (Bm D)) i) j
  rw [Bm_ev] at h; exact h

theorem B_e (r : ℂ) : D.B (r • D.e) = r • D.eta 0 := by
  have h := D.B_line 0 r
  rwa [zero_add, D.B_zero, zero_add] at h

/-- **Uniqueness.** A weighted polynomial solution `w` of `det B ∂_n w = (Γᵀ + c C) adj(B) w` with the weights
`(d_i - 1) + (ω - 1) - d_j`, `h c = ω - 1`, is `0`. -/
theorem uniq_ode {Γ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓW : WM D Γ (fun j => ((D.d j : ℂ) - 1) / D.h))
    (hC : WM D Cm (fun _ => 1)) (c ω : ℂ) (hc : (D.h : ℂ) * c = ω - 1) (j : Fin n) (w : Fin n → MvPolynomial (Fin n) ℂ)
    (hw : ∀ i, WH D (w i) ((D.d i : ℂ) - 1 + (ω - 1) - D.d j))
    (hode : ∀ i, (Bm D).det * pderiv D.last (w i) = ∑ l, (Γ l i + C c * Cm l i) * ((Bm D).adjugate *ᵥ w) l) : ∀ i, w i = 0 := by
  have hh := h_ne D
  have key : ∀ y : Fin n → ℂ, y D.last ≠ 0 → ∀ i, th D y (w i) = 0 := fun y hy => by
    refine ode_zero (fun i => th D y (w i)) (th D y (Bm D).det)
      (fun i m => Polynomial.C (D.h * y D.last) * ∑ l, th D y (Γ l i + C c * Cm l i) * th D y ((Bm D).adjugate l m))
      (fun i => (D.d i : ℂ) - 1 + (ω - 1) - D.d j) (fun i => (D.d i : ℂ) - 1 + (ω - 1)) ?_ (fun i m => ?_) (fun i => ?_) (fun i k hk => ?_)
    · rw [th_zero, Bm_det, B_e, det_smul]
      exact mul_ne_zero (pow_ne_zero _ hy) D.det_eta_ne.1
    · have e1 : ∀ l, (th D y (Γ l i + C c * Cm l i)).eval 0 = D.eta 0 l i * (((D.d i : ℂ) - 1) / D.h + c) := fun l => by
        have h1 := free_line D (hΓW.fr l i) 0
        have h2 := free_line D (hC.fr l i) 0
        have h3 := hΓW.ev l i
        have h4 := hC.ev l i
        have h5 := h1 (D.P D.v D.last)
        have h6 := h2 (D.P D.v D.last)
        rw [zero_add, ← D.P_v, h3] at h5
        rw [zero_add, ← D.P_v, h4] at h6
        have h7 := h1 (y D.last)
        have h8 := h2 (y D.last)
        rw [zero_add] at h7 h8
        rw [th_zero, map_add, map_mul, eval_C, h7, h8, ← h5, ← h6]; ring
      have e2 : ∀ l, (th D y ((Bm D).adjugate l m)).eval 0 = (D.B (y D.last • D.e)).adjugate l m := fun l => by rw [th_zero, Bm_adj]
      have e3 : ∑ l, D.B (y D.last • D.e) l i * (D.B (y D.last • D.e)).adjugate l m = if m = i then (D.B (y D.last • D.e)).det else 0 := by
        have h1 := congrFun (congrFun (mul_adjugate (D.B (y D.last • D.e))) i) m
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
        have h2 : ∀ l, D.B (y D.last • D.e) l i = D.B (y D.last • D.e) i l := fun l => congrFun (congrFun (D.B_symm (y D.last • D.e)) i) l
        simp only [h2, h1, eq_comm]
      show (Polynomial.C (D.h * y D.last) * ∑ l, th D y (Γ l i + C c * Cm l i) * th D y ((Bm D).adjugate l m)).eval 0 = _
      rw [th_zero, Bm_det, Polynomial.eval_mul, Polynomial.eval_C, ev_sum]
      simp only [Polynomial.eval_mul, e1, e2]
      have e4 : (D.h : ℂ) * y D.last * ∑ l, D.eta 0 l i * (((D.d i : ℂ) - 1) / D.h + c) * (D.B (y D.last • D.e)).adjugate l m =
          ((D.d i : ℂ) - 1 + D.h * c) * ∑ l, D.B (y D.last • D.e) l i * (D.B (y D.last • D.e)).adjugate l m := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : D.B (y D.last • D.e) l i = y D.last * D.eta 0 l i := by rw [B_e, Matrix.smul_apply, smul_eq_mul]
        rw [h1]
        field_simp
      rw [e4, e3, hc, mul_ite, mul_zero]
    · have h1 := th_eul D y (w i)
      have h2 : eul D (w i) = C ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) * w i := hw i
      have h3 := congrArg (th D y) (hode i)
      rw [map_mul, map_sum] at h3
      have h2' : th D y (eul D (w i)) = Polynomial.C ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) * th D y (w i) := by rw [h2, map_mul, th_C]
      rw [h2'] at h1
      have h4 : ∑ m, (Polynomial.C (D.h * y D.last) * ∑ l, th D y (Γ l i + C c * Cm l i) * th D y ((Bm D).adjugate l m)) * th D y (w m) =
          Polynomial.C (D.h * y D.last) * (th D y (Bm D).det * th D y (pderiv D.last (w i))) := by
        rw [h3, Finset.mul_sum]
        simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mulVec, dotProduct, map_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
      show _ = th D y (Bm D).det * (Polynomial.C ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) * th D y (w i)) - _
      rw [h4]
      linear_combination (th D y (Bm D).det) * h1
    · have h1 : (k : ℂ) + D.d j = 0 := by linear_combination -hk
      have h2 : k + D.d j = 0 := by exact_mod_cast h1
      have := D.d_ge j
      omega
  intro i
  have h1 : X D.last * w i = 0 := NCL.pext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y D.last = 0
    · rw [hy, zero_mul]
    · rw [← th_one D y (w i), key y hy i, Polynomial.eval_zero, mul_zero]
  exact (mul_eq_zero.mp h1).resolve_left (X_ne_zero _)

end

end X2

end FLATMAP

end
