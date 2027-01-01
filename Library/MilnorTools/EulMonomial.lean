/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.DvdDetOfComb

@[expose] public section

/-!
# Weighted homogeneous solutions of the flat system

HAND PROOF. The system is `B ∂_n a + Γ a = c C a`, in the flat coordinates `y_1, …, y_n` of degrees `d_l`. The Euler derivation takes `y_l` to `d_l y_l`; `WH q
κ` says that `q` is an eigenvector of it with weight `κ`. Weights add in products, so they add in determinants. A polynomial of weight 0 is constant, and one
whose weight is not a natural number is 0.

(1) `WM M λ` says: the entries of the matrix `M` have weight `d_i + d_j - (h+2)`, do not contain `y_n`, and have the value `η(0) diag(λ)` at the regular
eigenvector. If all `λ_j ≠ 0`, the determinant has weight `2 ∑ d_i - n (h+2) = 0`, so it is a constant, and its value at that point is not 0 (`WM.det_C`). So `M
a = b` has a solution by the adjugate matrix. It is free of `y_n` and has the right weights, because `M` is injective and the derivations can be applied to the
equation (`solve`, `wh`).

(2) `lift_sol`: from a solution `a` of the system with one parameter, take the primitive `b` of `a` in `y_n`. The operator of the next parameter applied to `b`
is free of `y_n`; correct `b` by a solution from (1). The result `a'` solves the next system, `∂_n a' = a`, and the weight is raised by `h`.

(3) `top_sol`: for the parameter `c = m + (d_k - 1)/h` the matrix has `λ_j = (d_j - d_k)/h`, which is 0 only on the block of the degree `d_k`. Add the metric on
that block and solve with (1); the solution is a unit vector on the block, so it solves the original system.

(4) `sols`: go down from `m` to 0 with (2). At step `t` the numbers are `(d_j - d_k)/h - (t+1)`, and they are not 0 because `d_j ≤ h < d_k + (t+1) h`.
`exists_alpha` is the result: a solution with weights `d_k + m h - d_j`. It is not 0, because its derivative in `y_n` is not 0.

FIDELITY. Support file: it states no printed result of a paper.
-/

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FLATMAP

namespace X2

variable {n : ℕ}

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

/-- the weighted Euler derivation of the ring of the basic invariants: `y_l ↦ d_l y_l` -/
noncomputable def eul : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
  ∑ l, (C (D.d l : ℂ) * X l : MvPolynomial (Fin n) ℂ) • pderiv l

theorem eul_apply (q : MvPolynomial (Fin n) ℂ) : eul D q = ∑ l, C (D.d l : ℂ) * X l * pderiv l q := by
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ => φ q)
    (Derivation.coe_sum_linearMap (Finset.univ : Finset (Fin n)) fun l => (C (D.d l : ℂ) * X l : MvPolynomial (Fin n) ℂ) •
      (pderiv l : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)))
  simp only [LinearMap.sum_apply] at h
  exact h

theorem eul_X (l : Fin n) : eul D (X l) = C (D.d l : ℂ) * X l := by
  rw [eul_apply, Finset.sum_eq_single l]
  · rw [pderiv_X_self, mul_one]
  · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem eul_monomial (m : Fin n →₀ ℕ) (a : ℂ) :
    eul D (monomial m a) = C (((∑ k, D.d k * m k : ℕ)) : ℂ) * monomial m a := by
  rw [eul_apply]
  have h : ∀ l, C (D.d l : ℂ) * X l * pderiv l (monomial m a) = C ((D.d l * m l : ℕ) : ℂ) * monomial m a := fun l => by
    rw [mul_assoc, X_mul_pderiv_monomial, nsmul_eq_mul, Nat.cast_mul, C_mul, map_natCast, map_natCast, mul_assoc]
  rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.sum_mul, ← map_sum, Nat.cast_sum]

theorem coeff_eul (q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (eul D q).coeff m = ((∑ k, D.d k * m k : ℕ) : ℂ) * q.coeff m := by
  classical
  refine MvPolynomial.induction_on' (P := fun q => (eul D q).coeff m = ((∑ k, D.d k * m k : ℕ) : ℂ) * q.coeff m) q
    (fun u a => ?_) (fun p q hp hq => ?_)
  · rw [eul_monomial, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  · have e : ∀ r r' : MvPolynomial (Fin n) ℂ, (r + r').coeff m = r.coeff m + r'.coeff m := fun r r' => by simp
    rw [map_add, e, e, hp, hq, mul_add]

/-- `q` is a weight vector of the Euler derivation, of weight `κ` -/
def WH (q : MvPolynomial (Fin n) ℂ) (κ : ℂ) : Prop := eul D q = C κ * q

variable {D}

theorem WH.congr {q : MvPolynomial (Fin n) ℂ} {κ κ' : ℂ} (h : WH D q κ) (e : κ = κ') : WH D q κ' := e ▸ h

theorem WH.supp {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) {m : Fin n →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ((∑ k, D.d k * m k : ℕ) : ℂ) = κ := by
  have h1 := congrArg (fun r : MvPolynomial (Fin n) ℂ => r.coeff m) h
  simp only [coeff_eul, coeff_C_mul] at h1
  exact mul_right_cancel₀ hm h1

theorem WH.of_two {q : MvPolynomial (Fin n) ℂ} {a b : ℕ} (h : ∀ z, (2 : ℂ) ^ a * eval (D.sc 2 z) q = 2 ^ b * eval z q) :
    WH D q ((b : ℂ) - a) := by
  show eul D q = _
  ext m
  rw [coeff_eul, coeff_C_mul]
  by_cases hm : q.coeff m = 0
  · rw [hm, mul_zero, mul_zero]
  · have h1 := wt_lemma D q a b h m (mem_support_iff.mpr hm)
    congr 1
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : (∑ k, D.d k * m k) + a = b)

theorem WH.mul {p q : MvPolynomial (Fin n) ℂ} {a b : ℂ} (hp : WH D p a) (hq : WH D q b) : WH D (p * q) (a + b) := by
  have hp' : eul D p = C a * p := hp
  have hq' : eul D q = C b * q := hq
  show eul D (p * q) = _
  rw [Derivation.leibniz, hp', hq', smul_eq_mul, smul_eq_mul, C_add]; ring

theorem WH.C (a : ℂ) : WH D (MvPolynomial.C a) 0 := by
  show eul D (MvPolynomial.C a) = _
  rw [derivation_C, C_0, zero_mul]

theorem WH.C_mul {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) (a : ℂ) : WH D (MvPolynomial.C a * q) κ :=
  ((WH.C a).mul h).congr (zero_add _)

theorem WH.add {p q : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : WH D p a) (hq : WH D q a) : WH D (p + q) a := by
  have hp' : eul D p = MvPolynomial.C a * p := hp
  have hq' : eul D q = MvPolynomial.C a * q := hq
  show eul D (p + q) = _
  rw [map_add, hp', hq', mul_add]

theorem WH.neg {p : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : WH D p a) : WH D (-p) a := by
  have hp' : eul D p = MvPolynomial.C a * p := hp
  show eul D (-p) = _
  rw [map_neg, hp', mul_neg]

theorem WH.sub {p q : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : WH D p a) (hq : WH D q a) : WH D (p - q) a := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem WH.sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) (κ : ℂ) (h : ∀ i ∈ s, WH D (f i) κ) : WH D (∑ i ∈ s, f i) κ := by
  show eul D (∑ i ∈ s, f i) = _
  rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl h

theorem WH.prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) (κ : ι → ℂ) (h : ∀ i ∈ s, WH D (f i) (κ i)) :
    WH D (∏ i ∈ s, f i) (∑ i ∈ s, κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact WH.C 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem WH.det {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {a b : Fin n → ℂ} (h : ∀ i j, WH D (M i j) (a i + b j)) :
    WH D M.det (∑ i, a i + ∑ i, b i) := by
  rw [Matrix.det_apply]
  refine WH.sum _ _ _ fun σ _ => ?_
  have h1 : WH D (∏ i, M (σ i) i) (∑ i, (a (σ i) + b i)) := WH.prod _ _ _ fun i _ => h (σ i) i
  have h2 : ∑ i, (a (σ i) + b i) = ∑ i, a i + ∑ i, b i := by rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]
  rw [h2] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact h1.neg

theorem WH.const {q : MvPolynomial (Fin n) ℂ} (h : WH D q 0) (z : Fin n → ℂ) : q = MvPolynomial.C (eval z q) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, q = MvPolynomial.C c := by
    refine ⟨q.coeff 0, ?_⟩
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [← hm]
    · by_contra h2
      have h3 := h.supp h2
      have h4 : ∑ k, D.d k * m k = 0 := by exact_mod_cast h3
      apply hm
      ext k
      have h5 := Finset.sum_eq_zero_iff.mp h4 k (Finset.mem_univ k)
      have := D.d_ge k
      exact ((mul_eq_zero.mp h5).resolve_left (by omega)).symm
  rw [hc, eval_C]

/-- no weight vector has a weight that is not a natural number -/
theorem WH.zero {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) (hk : ∀ k : ℕ, (k : ℂ) ≠ κ) : q = 0 := by
  ext m
  by_contra h2
  exact hk _ (h.supp (m := m) fun h3 => h2 (by rw [h3]; simp))

variable (D)

theorem eul_pd (q : MvPolynomial (Fin n) ℂ) :
    pderiv D.last (eul D q) = eul D (pderiv D.last q) + C (D.h : ℂ) * pderiv D.last q := by
  have h : ⁅(pderiv D.last : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)), eul D⁆ =
      (C (D.h : ℂ) : MvPolynomial (Fin n) ℂ) • pderiv D.last := derivation_ext fun i => by
    rw [Derivation.commutator_apply, eul_X, pderiv_C_mul, Derivation.smul_apply, smul_eq_mul]
    by_cases hi : i = D.last
    · rw [hi, pderiv_X_self, D.d_last, Derivation.map_one_eq_zero, sub_zero]
    · rw [pderiv_X_of_ne hi, mul_zero, map_zero, mul_zero, sub_zero]
  have h1 := DFunLike.congr_fun h q
  rw [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul] at h1
  rw [← h1]; ring

/-- the partial derivative has an antiderivative -/
theorem antider (i : Fin n) (q : MvPolynomial (Fin n) ℂ) : ∃ Q : MvPolynomial (Fin n) ℂ, pderiv i Q = q := by
  refine MvPolynomial.induction_on' (P := fun q => ∃ Q : MvPolynomial (Fin n) ℂ, pderiv i Q = q) q (fun m a => ?_) (fun p q hp hq => ?_)
  · refine ⟨monomial (m + Finsupp.single i 1) (a / ((m i : ℂ) + 1)), ?_⟩
    have h2 : ((m i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
    rw [pderiv_monomial, add_tsub_cancel_right]
    congr 1
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ h2]
  · obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [map_add, hP, hQ]⟩

/-- a matrix with the weights of `η`, free of `y_n`, with the value `η(0) diag(λ)` at the regular eigenvector -/
structure WM (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (lam : Fin n → ℂ) : Prop where
  wt : ∀ i j, WH D (M i j) ((D.d i : ℂ) + D.d j - (D.h + 2))
  fr : ∀ i j, pderiv D.last (M i j) = 0
  ev : ∀ i j, eval (D.P D.v) (M i j) = D.eta 0 i j * lam j

variable {D}

theorem WM.det_C {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ M.det = C c := by
  have h1 : WH D M.det 0 := by
    have h := WH.det (D := D) (M := M) (a := fun i => (D.d i : ℂ) - (D.h + 2)) (b := fun j => (D.d j : ℂ)) fun i j =>
      (hM.wt i j).congr (by ring)
    refine h.congr ?_
    have h9 := D.d_sum
    rw [Fintype.card_fin] at h9
    have h10 : 2 * ∑ k, (D.d k : ℂ) = n * (D.h + 2) := by exact_mod_cast h9
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination h10
  refine ⟨_, ?_, h1.const (D.P D.v)⟩
  have h2 : (eval (D.P D.v)).mapMatrix M = D.eta 0 * diagonal lam := by
    ext i j; rw [mul_diagonal]; exact hM.ev i j
  rw [RingHom.map_det, h2, det_mul, det_diagonal]
  exact mul_ne_zero D.det_eta_ne.1 (Finset.prod_ne_zero_iff.mpr fun j _ => hl j)

theorem WM.inj {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0)
    {a : Fin n → MvPolynomial (Fin n) ℂ} (h : M *ᵥ a = 0) : a = 0 := by
  obtain ⟨c, hc, hdet⟩ := hM.det_C hl
  exact Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; exact C_ne_zero.mpr hc) h

theorem WM.solve {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0)
    (b : Fin n → MvPolynomial (Fin n) ℂ) (hb : ∀ i, pderiv D.last (b i) = 0) :
    ∃ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (a i) = 0) ∧ M *ᵥ a = b := by
  obtain ⟨c, hc, hdet⟩ := hM.det_C hl
  have h0 : M *ᵥ ((C c⁻¹ : MvPolynomial (Fin n) ℂ) • (M.adjugate *ᵥ b)) = b := by
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, hdet, smul_mulVec, one_mulVec, smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
  refine ⟨_, ?_, h0⟩
  generalize (C c⁻¹ : MvPolynomial (Fin n) ℂ) • (M.adjugate *ᵥ b) = a at h0 ⊢
  have h1 : M *ᵥ (fun i => pderiv D.last (a i)) = 0 := by
    funext i
    have h2 := congrArg (pderiv D.last) (congrFun h0 i)
    rw [hb, mulVec, dotProduct, map_sum] at h2
    rw [mulVec, dotProduct, Pi.zero_apply, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hM.fr, smul_zero, add_zero, smul_eq_mul]
  exact fun i => congrFun (hM.inj hl h1) i

theorem WM.wh {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0)
    {a b : Fin n → MvPolynomial (Fin n) ℂ} {ω : ℂ} (h : M *ᵥ a = b) (hb : ∀ i, WH D (b i) ((D.d i : ℂ) + ω - (D.h + 2))) :
    ∀ j, WH D (a j) (ω - D.d j) := by
  have h1 : M *ᵥ (fun j => eul D (a j) - C (ω - D.d j) * a j) = 0 := by
    funext i
    have hb' : eul D (b i) = C ((D.d i : ℂ) + ω - (D.h + 2)) * b i := hb i
    have h2 := congrArg (eul D) (congrFun h i)
    rw [hb', ← congrFun h i, mulVec, dotProduct, map_sum] at h2
    rw [mulVec, dotProduct, Pi.zero_apply]
    have h3 : ∀ j, M i j * (eul D (a j) - C (ω - D.d j) * a j) =
        eul D (M i j * a j) - C ((D.d i : ℂ) + ω - (D.h + 2)) * (M i j * a j) := fun j => by
      have e : eul D (M i j) = C ((D.d i : ℂ) + D.d j - (D.h + 2)) * M i j := hM.wt i j
      rw [Derivation.leibniz, e, smul_eq_mul, smul_eq_mul]
      simp only [C_sub, C_add]
      ring
    rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, sub_self]
  intro j
  exact sub_eq_zero.mp (congrFun (hM.inj hl h1) j)

variable (D)

theorem Bp_wh (i j : Fin n) : WH D (D.Bp i j) ((D.d i : ℂ) + D.d j - 2) := by
  have h := WH.of_two (D := D) (q := D.Bp i j) (a := 0) (b := D.d i + D.d j - 2) fun z => by
    rw [pow_zero, one_mul]; exact D.B_sc 2 z i j
  refine h.congr ?_
  have h1 := D.d_ge i
  have h2 := D.d_ge j
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- `Λ_G a = B ∂_n a + G a` -/
theorem Lam_pd {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hG : ∀ i j, pderiv D.last (G i j) = 0)
    (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    pderiv D.last (Lam D G a i) = Lam D (G + D.etap) (fun j => pderiv D.last (a j)) i := by
  rw [Lam_apply, Lam_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, Derivation.leibniz, Derivation.leibniz, Bp_last, hG, Matrix.add_apply]
  simp only [smul_eq_mul]
  ring

theorem Lam_eul {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hG : ∀ i j, WH D (G i j) ((D.d i : ℂ) + D.d j - (D.h + 2)))
    (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    eul D (Lam D G a i) = Lam D G (fun j => eul D (a j) + C (D.d j : ℂ) * a j) i + C ((D.d i : ℂ) - (D.h + 2)) * Lam D G a i := by
  rw [Lam_apply, Lam_apply, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : eul D (D.Bp i j) = C ((D.d i : ℂ) + D.d j - 2) * D.Bp i j := Bp_wh D i j
  have e2 : eul D (G i j) = C ((D.d i : ℂ) + D.d j - (D.h + 2)) * G i j := hG i j
  have e3 := eul_pd D (a j)
  rw [map_add, Derivation.leibniz, Derivation.leibniz, e1, e2, map_add, pderiv_C_mul, e3]
  simp only [smul_eq_mul, C_sub, C_add]
  ring

theorem Lam_fr {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {a : Fin n → MvPolynomial (Fin n) ℂ}
    (ha : ∀ i, pderiv D.last (a i) = 0) (i : Fin n) : Lam D G a i = (G *ᵥ a) i := by
  rw [Lam_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [ha, mul_zero, zero_add]

/-- one step down: from a solution of `Λ_{G+η} a = 0` to a solution of `Λ_G a' = 0` with `∂_n a' = a` -/
theorem lift_sol {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hG : WM D G lam) (hl : ∀ j, lam j ≠ 0)
    {a : Fin n → MvPolynomial (Fin n) ℂ} {ω : ℂ} (h : ∀ i, Lam D (G + D.etap) a i = 0) (hw : ∀ j, WH D (a j) (ω - D.d j)) :
    ∃ a' : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, Lam D G a' i = 0) ∧ (∀ j, pderiv D.last (a' j) = a j) ∧
      ∀ j, WH D (a' j) (ω + D.h - D.d j) := by
  choose b hb using fun j => antider D.last (a j)
  have hbf : (fun j => pderiv D.last (b j)) = a := funext hb
  have hE : ∀ i, pderiv D.last (-(Lam D G b i)) = 0 := fun i => by
    rw [map_neg, Lam_pd D hG.fr, hbf, h i, neg_zero]
  obtain ⟨g, hg1, hg2⟩ := hG.solve hl (fun i => -(Lam D G b i)) hE
  have hd : ∀ j, pderiv D.last ((b + g) j) = a j := fun j => by rw [Pi.add_apply, map_add, hb, hg1, add_zero]
  have hL : ∀ i, Lam D G (b + g) i = 0 := fun i => by
    rw [map_add, Pi.add_apply, Lam_fr D hg1, hg2]; ring
  refine ⟨b + g, hL, hd, ?_⟩
  have h1 : ∀ j, pderiv D.last (eul D ((b + g) j) - C (ω + D.h - D.d j) * (b + g) j) = 0 := fun j => by
    have e : eul D (a j) = C (ω - D.d j) * a j := hw j
    rw [map_sub, eul_pd, pderiv_C_mul, hd, e]
    simp only [C_sub, C_add]
    ring
  have h2 : G *ᵥ (fun j => eul D ((b + g) j) - C (ω + D.h - D.d j) * (b + g) j) = 0 := by
    funext i
    rw [← Lam_fr D h1 i]
    have h3 := Lam_eul D hG.wt (b + g) i
    rw [hL i, map_zero, mul_zero, add_zero] at h3
    have h4 : (fun j => eul D ((b + g) j) - C (ω + D.h - D.d j) * (b + g) j) =
        (fun j => eul D ((b + g) j) + C (D.d j : ℂ) * (b + g) j) - (ω + D.h) • (b + g) := by
      funext j
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_C_mul]
      simp only [C_sub, C_add]
      ring
    rw [h4, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hL i, smul_zero, sub_zero, Pi.zero_apply]
    exact h3.symm
  intro j
  exact sub_eq_zero.mp (congrFun (hG.inj hl h2) j)

end

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

theorem eta_Pv : D.eta (D.P D.v) = D.eta 0 := by
  have := D.eta_line 0 (D.P D.v D.last)
  rwa [zero_add, ← D.P_v] at this

theorem etap_WM : WM D D.etap (fun _ => 1) where
  wt i j := (WH.of_two (D := D) (q := D.etap i j) (a := D.h + 2) (b := D.d i + D.d j) fun z => by
    rw [eval_etap, eval_etap]; exact eta_wt D i j z).congr (by push_cast; ring)
  fr := etap_free D
  ev i j := by rw [eval_etap, eta_Pv, mul_one]

variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))

include hΓ in
theorem Gm_WM : WM D Γ (fun j => ((D.d j : ℂ) - 1) / D.h) where
  wt i j := (WH.of_two (D := D) (q := Γ i j) (a := D.h + 2) (b := D.d i + D.d j) (Gm_wt D hΓ i j)).congr (by push_cast; ring)
  fr := Gm_free D hΓ
  ev i j := by
    have h := Gm_v D hΓ i j
    have h1 : ((D.d j - 1 : ℕ) : ℂ) = (D.d j : ℂ) - 1 := by
      have := D.d_ge j
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1] at h
    have h2 := h_ne D
    field_simp
    linear_combination h

/-- `G_r = Γ + r η - c C` -/
noncomputable def Gr (Γ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (r : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => Γ i j + C (r : ℂ) * D.etap i j - C c * Cm i j

omit [Fintype (Refl W)] in
theorem Gr_app (Γ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (r : ℕ) (i j : Fin n) :
    Gr D Γ Cm c r i j = Γ i j + C (r : ℂ) * D.etap i j - C c * Cm i j := by rw [Gr, Matrix.of_apply]

omit [Fintype (Refl W)] in
theorem Gr_succ (Γ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (r : ℕ) :
    Gr D Γ Cm c (r + 1) = Gr D Γ Cm c r + D.etap := by
  ext1 i j
  rw [Matrix.add_apply, Gr_app, Gr_app, Nat.cast_add, Nat.cast_one, C_add, C_1]
  ring

variable {Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hC : WM D Cm (fun _ => 1))

include hΓ hC in
theorem Gr_WM (c : ℂ) (r : ℕ) : WM D (Gr D Γ Cm c r) (fun j => ((D.d j : ℂ) - 1) / D.h + r - c) where
  wt i j := by
    rw [Gr_app]
    exact (((Gm_WM D hΓ).wt i j).add (((etap_WM D).wt i j).C_mul _)).sub ((hC.wt i j).C_mul _)
  fr i j := by
    rw [Gr_app, map_sub, map_add, pderiv_C_mul, pderiv_C_mul, (Gm_WM D hΓ).fr, (etap_WM D).fr, hC.fr]; ring
  ev i j := by
    rw [Gr_app, map_sub, map_add, map_mul, map_mul, eval_C, eval_C, (Gm_WM D hΓ).ev, (etap_WM D).ev, hC.ev]; ring

include hΓ hC in
/-- the top coefficient: a solution of `G_m a = 0` free of `y_n`, equal to `e_k` on the block of the degree `d_k` -/
theorem top_sol (k : Fin n) (m : ℕ) (c : ℂ) (hcm : c = m + ((D.d k : ℂ) - 1) / D.h) :
    ∃ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (a i) = 0) ∧ Gr D Γ Cm c m *ᵥ a = 0 ∧
      (∀ j, WH D (a j) ((D.d k : ℂ) - D.d j)) ∧ ∀ j, D.d j = D.d k → a j = C (if j = k then 1 else 0) := by
  classical
  have hh := h_ne D
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun i j =>
    Gr D Γ Cm c m i j + C (if D.d j = D.d k then 1 else 0) * D.etap i j
  have hMa : ∀ i j, M i j = Gr D Γ Cm c m i j + C (if D.d j = D.d k then 1 else 0) * D.etap i j := fun i j => rfl
  let lam : Fin n → ℂ := fun j => ((D.d j : ℂ) - D.d k) / D.h + if D.d j = D.d k then 1 else 0
  have hG := Gr_WM D hΓ hC c m
  have hM : WM D M lam :=
    { wt := fun i j => by rw [hMa]; exact (hG.wt i j).add (((etap_WM D).wt i j).C_mul _)
      fr := fun i j => by rw [hMa, map_add, pderiv_C_mul, hG.fr, (etap_WM D).fr, mul_zero, add_zero]
      ev := fun i j => by
        rw [hMa, map_add, map_mul, eval_C, hG.ev, (etap_WM D).ev, hcm]
        show _ = _ * (((D.d j : ℂ) - D.d k) / D.h + if D.d j = D.d k then 1 else 0)
        rw [sub_div, sub_div, sub_div]; ring }
  have hl : ∀ j, lam j ≠ 0 := fun j => by
    show ((D.d j : ℂ) - D.d k) / D.h + (if D.d j = D.d k then 1 else 0) ≠ 0
    split_ifs with h
    · rw [h, sub_self, zero_div, zero_add]; exact one_ne_zero
    · rw [add_zero]
      refine div_ne_zero (sub_ne_zero.mpr ?_) hh
      exact_mod_cast h
  obtain ⟨a, ha1, ha2⟩ := hM.solve hl (fun i => D.etap i k) fun i => (etap_WM D).fr i k
  have ha3 : ∀ j, WH D (a j) ((D.d k : ℂ) - D.d j) := hM.wh hl ha2 fun i => (etap_WM D).wt i k
  have ha4 : ∀ j, D.d j = D.d k → a j = C (if j = k then 1 else 0) := by
    have h1 : D.eta 0 *ᵥ ((fun j => lam j * eval (D.P D.v) (a j)) - Pi.single k 1) = 0 := by
      rw [mulVec_sub]
      funext i
      have h2 := congrArg (eval (D.P D.v)) (congrFun ha2 i)
      rw [mulVec, dotProduct, map_sum, (etap_WM D).ev, mul_one] at h2
      rw [Pi.sub_apply, Pi.zero_apply, mulVec_single_one, Matrix.col_apply, mulVec, dotProduct, ← h2, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hM.ev]; ring
    have h3 := Matrix.eq_zero_of_mulVec_eq_zero D.det_eta_ne.1 h1
    intro j hj
    have h4 := congrFun h3 j
    have h5 : lam j = 1 := by
      show ((D.d j : ℂ) - D.d k) / D.h + (if D.d j = D.d k then 1 else 0) = 1
      rw [ite_eq_left hj, hj, sub_self, zero_div, zero_add]
    rw [Pi.sub_apply, Pi.zero_apply, h5, one_mul, sub_eq_zero, Pi.single_apply] at h4
    have h6 : WH D (a j) 0 := (ha3 j).congr (by rw [hj, sub_self])
    rw [h6.const (D.P D.v), h4]
  refine ⟨a, ha1, ?_, ha3, ha4⟩
  funext i
  have h1 := congrFun ha2 i
  rw [mulVec, dotProduct] at h1
  rw [mulVec, dotProduct, Pi.zero_apply]
  have h2 : ∀ j, Gr D Γ Cm c m i j * a j = M i j * a j - D.etap i j * (if j = k then 1 else 0) := fun j => by
    rw [hMa]
    by_cases hj : D.d j = D.d k
    · have h3 := ha4 j hj
      rw [ite_eq_left hj, C_1, one_mul, add_mul]
      by_cases hjk : j = k
      · rw [ite_eq_left hjk] at h3 ⊢; rw [h3, C_1]; ring
      · rw [ite_eq_right hjk] at h3 ⊢; rw [h3, C_0]; ring
    · have hjk : j ≠ k := fun h => hj (by rw [h])
      rw [ite_eq_right hj, ite_eq_right hjk, C_0]; ring
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_sub_distrib, h1]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]

include hΓ hC in
theorem sols (k : Fin n) (m : ℕ) (c : ℂ) (hcm : c = m + ((D.d k : ℂ) - 1) / D.h) : ∀ t, t ≤ m →
    ∃ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, Lam D (Gr D Γ Cm c (m - t)) a i = 0) ∧
      (∀ j, WH D (a j) ((D.d k : ℂ) + t * D.h - D.d j)) ∧ a ≠ 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨a, h1, h2, h3, h4⟩ := top_sol D hΓ hC k m c hcm
    refine ⟨a, fun i => ?_, fun j => (h3 j).congr (by push_cast; ring), fun h0 => ?_⟩
    · rw [Nat.sub_zero, Lam_fr D h1, h2, Pi.zero_apply]
    · have h5 := h4 k rfl
      rw [h0, ite_eq_left rfl, C_1, Pi.zero_apply] at h5
      exact zero_ne_one h5
  | succ t ih =>
    intro ht
    obtain ⟨a, h1, h2, h3⟩ := ih (by omega)
    have e : m - t = m - (t + 1) + 1 := by omega
    rw [e, Gr_succ] at h1
    have hl : ∀ j, ((D.d j : ℂ) - 1) / D.h + ((m - (t + 1) : ℕ) : ℂ) - c ≠ 0 := fun j h0 => by
      have hh := h_ne D
      rw [hcm, Nat.cast_sub ht] at h0
      have h5 : (D.d j : ℂ) = D.d k + (t + 1) * D.h := by
        field_simp at h0
        push_cast at h0
        linear_combination h0
      have h6 : D.d j = D.d k + (t + 1) * D.h := by exact_mod_cast h5
      have h7 := d_le D j
      have h8 := D.d_ge k
      have h9 : D.h ≤ (t + 1) * D.h := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
      omega
    obtain ⟨a', g1, g2, g3⟩ := lift_sol D (Gr_WM D hΓ hC c (m - (t + 1))) hl h1 h2
    refine ⟨a', g1, fun j => (g3 j).congr (by push_cast; ring), fun h0 => h3 ?_⟩
    funext j
    rw [← g2 j, h0, Pi.zero_apply, map_zero]

omit [Fintype (Refl W)] in
theorem Lam_Gr0 (c : ℂ) (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) (h : Lam D (Gr D Γ Cm c 0) a i = 0) :
    Lam D Γ a i = C c * ∑ j, Cm i j * a j := by
  rw [Lam_apply] at h ⊢
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Gr_app, Nat.cast_zero, C_0]
  ring

include hΓ hC in
/-- **Steps 1 and 2 of route M1 for all `(m, e)`**, with a matrix `C` in the place of `η`: a nonzero solution of
`B ∂_n α + Γ α = c C α`, `c = m + (d_k - 1)/h`, with the weights `d_k + m h - d_j`. -/
theorem exists_alpha (k : Fin n) (m : ℕ) (c : ℂ) (hcm : c = m + ((D.d k : ℂ) - 1) / D.h) :
    ∃ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, Lam D Γ a i = C c * ∑ j, Cm i j * a j) ∧
      (∀ j, WH D (a j) ((D.d k : ℂ) + m * D.h - D.d j)) ∧ a ≠ 0 := by
  obtain ⟨a, h1, h2, h3⟩ := sols D hΓ hC k m c hcm m le_rfl
  rw [Nat.sub_self] at h1
  exact ⟨a, fun i => Lam_Gr0 D c a i (h1 i), h2, h3⟩

end

end X2

end FLATMAP

end
