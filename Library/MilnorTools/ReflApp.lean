/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RotToPMul
public import Library.MilnorTools.GoodFMono
public import Library.MilnorTools.LineOfRange

@[expose] public section

/-!
# Fixed spaces that are not real, for `E₆`, `E₇` and `E₈`

Setting. `E(D, H)` is the space of the vectors of `V_ℂ` that are fixed by the elements of `D` and that lie in the eigenspaces given by the pairs `(j, w) ∈ H`, for the numbers `exp(2πij/(mh + 2))`. It is real if it is stable under complex conjugation.

HAND PROOF.
1. (`not_real`) If `E(D, H)` is not real, one of the numbers `c` is not real, and `E(D, H)` is in the eigenspace of some `w ∈ W` for `c`. If all the numbers were real, conjugation would keep all the conditions.
2. (`int_mat`, `cyc_pow`, `tot_mul`, `bound`) In the basis of the simple roots `w` is an integral matrix `A` with `AᵀCA = C`, `C` the Cartan matrix. If `c` has order `e` and the eigenspace has dimension `k`, then `Φ_e^k` divides the characteristic polynomial of `A`. So `k φ(e) ≤ n`. Here `e ≥ 3` and `e ∣ mh + 2`.
3. `h` is 12, 18, 30 for `E₆`, `E₇`, `E₈`. So `3 ∤ e`. For `E₆` also `4 ∤ e`. If `e ≥ 3`, `3 ∤ e` and `e ≠ 4`, then `φ(e) ≥ 4` (`tot4`). So `k ≤ 1` for `E₆`; `k ≤ 1` for `E₇` if `e ≠ 4`; `k ≤ 2` for `E₈` if `e ≠ 4`, and `k ≤ 4` if `e = 4`. In the last case `c = ±i`.
4. (`e7_four`) For `E₇` and `e = 4` step 2 gives `k ≤ 3`, and `k = 3` is not possible. If `k = 3`, the characteristic polynomial is `(X² + 1)³ (X + r)` with an integer `r`, and the determinant gives `r = ±1`. The symmetric integral matrix `Q = CA + AᵀC` is `0` on the eigenspaces for `i` and `-i`, so it has rank at most 1. Its quadratic form has even values. Let `q` be a primitive integral row of `Q`, and let `N` be the value at `q` of the form of the matrix `G = 2C⁻¹`. The trace of `GQ` is `4 tr A = -4r`. A comparison gives `N ∣ 2`. The form of `G` is positive and its values are `0` or `3` modulo `4` (`G7_val`, by completing squares). No divisor of 2 has this property.

FIDELITY. This is a support file. It states no printed result. The numbers for `C` and `G` are checked by a finite computation (`GC`, `CG`, `C7T`), and so are the entries of the Coxeter matrices.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace L101EIG

open F16

open scoped TensorProduct

/-- complex conjugation on `V_ℂ = ℂ ⊗ V` -/
noncomputable def cj (B : Type) : ROTHOM.VC B →ₗ[ℝ] ROTHOM.VC B := TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

/-- a subspace of `V_ℂ` that is stable under conjugation, i.e. the complexification of a real space -/
def IsRealSp {B : Type} (E : Submodule ℂ (ROTHOM.VC B)) : Prop := ∀ x ∈ E, cj B x ∈ E

/-- **`E₆`**: a fixed space that is not real has dimension at most 1 -/
def E6PART : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W) (χ : Bicolouring cs) (m : ℕ) (D : Set W) (H : Set (ℕ × W)),
  ¬ IsRealSp (ROTLEV.EM cs χ m D H) → Module.finrank ℂ (ROTLEV.EM cs χ m D H) ≤ 1

/-- **`E₇`**: a fixed space that is not real has dimension at most 2 -/
def E7PART : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₇ W) (χ : Bicolouring cs) (m : ℕ) (D : Set W) (H : Set (ℕ × W)),
  ¬ IsRealSp (ROTLEV.EM cs χ m D H) → Module.finrank ℂ (ROTLEV.EM cs χ m D H) ≤ 2

/-- **`E₈`**: a fixed space that is not real has dimension at most 4; if its dimension is at least 3 it lies in the eigenspace of an element of `W` for `i` or for `-i`
(one of the pairs `p = (j, w)` of `H`, `exp(2πi j/(mh + 2)) = ± i`) -/
def E8PART : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ) (D : Set W) (H : Set (ℕ × W)),
  ¬ IsRealSp (ROTLEV.EM cs χ m D H) → Module.finrank ℂ (ROTLEV.EM cs χ m D H) ≤ 4 ∧ (3 ≤ Module.finrank ℂ (ROTLEV.EM cs χ m D H) →
    ∃ p ∈ H, (Complex.exp (2 * Real.pi * Complex.I * p.1 / ((m : ℂ) * χ.order + 2)) = Complex.I ∨ Complex.exp (2 * Real.pi * Complex.I * p.1 / ((m : ℂ) * χ.order + 2)) = -Complex.I) ∧
      ROTLEV.EM cs χ m D H ≤ ROTLEV.EigC cs χ m p)

def UNIT_L101EIG : Prop := E6PART ∧ E7PART ∧ E8PART

end L101EIG

section

namespace L101EIG

open Polynomial Matrix

/-- a root of unity of order `e` that is a root of multiplicity `k` of an integral polynomial: `Φ_e^k` divides it -/
theorem cyc_pow {c : ℂ} {e : ℕ} (he : 0 < e) (hc : IsPrimitiveRoot c e) : ∀ (k : ℕ) (P : ℤ[X]), P ≠ 0 → k ≤ (P.map (Int.castRingHom ℂ)).rootMultiplicity c → cyclotomic e ℤ ^ k ∣ P := by
  intro k
  induction k with
  | zero => intro P _ _; simp
  | succ k ih =>
    intro P hP hk
    have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
    have hP' : P.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hP
    have hroot : (P.map (Int.castRingHom ℂ)).IsRoot c := (rootMultiplicity_pos hP').1 (by omega)
    have h1 : cyclotomic e ℤ ∣ P := by
      rw [cyclotomic_eq_minpoly hc he]
      refine minpoly.isIntegrallyClosed_dvd (hc.isIntegral he) ?_
      rw [IsRoot.def, eval_map] at hroot
      rw [aeval_def]; exact hroot
    obtain ⟨Q, rfl⟩ := h1
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    rw [Polynomial.map_mul] at hk hP'
    rw [rootMultiplicity_mul hP', map_cyclotomic] at hk
    have h2 : (cyclotomic e ℂ).rootMultiplicity c ≤ 1 := by
      have : NeZero (e : ℂ) := ⟨by exact_mod_cast he.ne'⟩
      exact rootMultiplicity_le_one_of_separable (separable_cyclotomic e ℂ) c
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih Q hQ (by omega))

variable {n : Type} [Fintype n] [DecidableEq n]

theorem tot_mul {c : ℂ} {e : ℕ} (he : 0 < e) (hc : IsPrimitiveRoot c e) (A : Matrix n n ℤ) {k : ℕ} (hk : k ≤ ((A.map (Int.castRingHom ℂ)).charpoly).rootMultiplicity c) :
    cyclotomic e ℤ ^ k ∣ A.charpoly ∧ k * e.totient ≤ Fintype.card n := by
  rw [Matrix.charpoly_map] at hk
  have h1 := cyc_pow he hc k A.charpoly A.charpoly_monic.ne_zero hk
  refine ⟨h1, ?_⟩
  have h2 := natDegree_le_of_dvd h1 A.charpoly_monic.ne_zero
  rwa [natDegree_pow, natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim] at h2

theorem tot4 {e : ℕ} (he : 3 ≤ e) (h3 : ¬ 3 ∣ e) (h4 : e ≠ 4) : 4 ≤ e.totient := by
  have hpos : 0 < e.totient := Nat.totient_pos.2 (by omega)
  by_cases h : ∃ q, q.Prime ∧ q ∣ e ∧ 5 ≤ q
  · obtain ⟨q, hq, hqe, h5⟩ := h
    have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hqe)
    rw [Nat.totient_prime hq] at this; omega
  · push Not at h
    have h8 : 8 ∣ e := by
      have h2 : ∀ q, q.Prime → q ∣ e → q = 2 := by
        intro q hq hqe
        have h5 := h q hq hqe
        have := hq.two_le
        interval_cases q
        · rfl
        · exact absurd hqe h3
        · exact absurd hq (by norm_num)
      have h6 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : e ≠ 0) (fun {q} => h2 q)
      set a := e.primeFactorsList.length
      have h7 : 3 ≤ a := by
        by_contra hc
        have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases this with h | h | h <;> rw [h] at h6 <;> omega
      rw [h6]; exact pow_dvd_pow 2 h7
    have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h8)
    have h9 : Nat.totient 8 = 4 := by decide
    omega

/-- twice its inverse -/
def G7 : Matrix (Fin 7) (Fin 7) ℤ := !![4, 4, 6, 8, 6, 4, 2; 4, 7, 8, 12, 9, 6, 3; 6, 8, 12, 16, 12, 8, 4; 8, 12, 16, 24, 18, 12, 6; 6, 9, 12, 18, 15, 10, 5; 4, 6, 8, 12, 10, 8, 4; 2, 3, 4, 6, 5, 4, 3]

theorem GC : G7 * DimC.C7 = (2 : ℤ) • 1 := by decide

theorem CG : DimC.C7 * G7 = (2 : ℤ) • 1 := by decide

theorem C7T : DimC.C7ᵀ = DimC.C7 := by decide

/-- the quadratic form of `G7`: a value is 0 or 3 modulo 4, and it is not negative -/
theorem G7_val (q : Fin 7 → ℤ) : ∃ L M : ℤ, ∑ i, ∑ j, G7 i j * (q i * q j) = 3 * L ^ 2 + 4 * M ∧ 0 ≤ ∑ i, ∑ j, G7 i j * (q i * q j) := by
  have e : ∑ i, ∑ j, G7 i j * (q i * q j) = 4 * q 0 ^ 2 + 7 * q 1 ^ 2 + 12 * q 2 ^ 2 + 24 * q 3 ^ 2 + 15 * q 4 ^ 2 + 8 * q 5 ^ 2 + 3 * q 6 ^ 2
      + 2 * (4 * q 0 * q 1 + 6 * q 0 * q 2 + 8 * q 0 * q 3 + 6 * q 0 * q 4 + 4 * q 0 * q 5 + 2 * q 0 * q 6 + 8 * q 1 * q 2 + 12 * q 1 * q 3 + 9 * q 1 * q 4 + 6 * q 1 * q 5 + 3 * q 1 * q 6
      + 16 * q 2 * q 3 + 12 * q 2 * q 4 + 8 * q 2 * q 5 + 4 * q 2 * q 6 + 18 * q 3 * q 4 + 12 * q 3 * q 5 + 6 * q 3 * q 6 + 10 * q 4 * q 5 + 5 * q 4 * q 6 + 4 * q 5 * q 6) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, G7, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_fin_one]
    simp [Fin.succ, Matrix.cons_val]
    ring
  refine ⟨q 1 + q 4 + q 6, q 0 ^ 2 + q 1 ^ 2 + 3 * q 2 ^ 2 + 6 * q 3 ^ 2 + 3 * q 4 ^ 2 + 2 * q 5 ^ 2
      + (2 * q 0 * q 1 + 3 * q 0 * q 2 + 4 * q 0 * q 3 + 3 * q 0 * q 4 + 2 * q 0 * q 5 + q 0 * q 6 + 4 * q 1 * q 2 + 6 * q 1 * q 3 + 3 * q 1 * q 4 + 3 * q 1 * q 5
      + 8 * q 2 * q 3 + 6 * q 2 * q 4 + 4 * q 2 * q 5 + 2 * q 2 * q 6 + 9 * q 3 * q 4 + 6 * q 3 * q 5 + 3 * q 3 * q 6 + 5 * q 4 * q 5 + q 4 * q 6 + 2 * q 5 * q 6), ?_, ?_⟩
  · rw [e]; ring
  · rw [e]
    have key : ∀ a b c d x y z : ℤ, 0 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) - 2 * (a * c + c * d + b * d + d * x + x * y + y * z) := by
      intro a b c d x y z
      nlinarith [sq_nonneg (2 * b - d), sq_nonneg (2 * a - c), sq_nonneg (3 * c - 2 * d), sq_nonneg (2 * z - y), sq_nonneg (3 * y - 2 * x), sq_nonneg (4 * x - 3 * d), sq_nonneg d]
    have := key (4 * q 0 + 4 * q 1 + 6 * q 2 + 8 * q 3 + 6 * q 4 + 4 * q 5 + 2 * q 6) (4 * q 0 + 7 * q 1 + 8 * q 2 + 12 * q 3 + 9 * q 4 + 6 * q 5 + 3 * q 6)
      (6 * q 0 + 8 * q 1 + 12 * q 2 + 16 * q 3 + 12 * q 4 + 8 * q 5 + 4 * q 6) (8 * q 0 + 12 * q 1 + 16 * q 2 + 24 * q 3 + 18 * q 4 + 12 * q 5 + 6 * q 6)
      (6 * q 0 + 9 * q 1 + 12 * q 2 + 18 * q 3 + 15 * q 4 + 10 * q 5 + 5 * q 6) (4 * q 0 + 6 * q 1 + 8 * q 2 + 12 * q 3 + 10 * q 4 + 8 * q 5 + 4 * q 6)
      (2 * q 0 + 3 * q 1 + 4 * q 2 + 6 * q 3 + 5 * q 4 + 4 * q 5 + 3 * q 6)
    ring_nf at this ⊢
    linarith

end L101EIG

end

section

namespace L101EIG

open Polynomial Matrix

theorem e7_four (A : Matrix (Fin 7) (Fin 7) ℤ) (hA : Aᵀ * DimC.C7 * A = DimC.C7) (c : ℂ) (hc : c ^ 2 = -1)
    (h3 : 3 ≤ Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (Int.castRingHom ℂ))) c)) : False := by
  classical
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hprim : IsPrimitiveRoot c 4 := by
    refine IsPrimitiveRoot.mk_of_lt c (by norm_num) (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hc]; norm_num) fun l h0 h4 h => ?_
    interval_cases l
    · rw [pow_one] at h; rw [h] at hc; norm_num at hc
    · rw [hc] at h; norm_num at h
    · rw [pow_succ, hc, neg_one_mul, neg_eq_iff_eq_neg] at h; rw [h] at hc; norm_num at hc
  have h4 : 3 ≤ ((A.map (Int.castRingHom ℂ)).charpoly).rootMultiplicity c := by
    refine h3.trans ?_
    have := LinearMap.finrank_eigenspace_le (Matrix.toLin' (A.map (Int.castRingHom ℂ))) c
    rw [Matrix.charpoly_toLin'] at this
    exact this
  obtain ⟨⟨R, hR⟩, -⟩ := tot_mul (by norm_num) hprim A h4
  have hcyc : cyclotomic 4 ℤ = X ^ 2 + 1 := by
    have := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at this
    rw [this]; ring
  have hmonΦ : ((X ^ 2 + 1 : ℤ[X]) ^ 3).Monic := by rw [← hcyc]; exact (cyclotomic.monic 4 ℤ).pow 3
  rw [hcyc] at hR
  have hRm : R.Monic := hmonΦ.of_mul_monic_left (hR ▸ A.charpoly_monic)
  have hdeg : R.natDegree = 1 := by
    have h5 := A.charpoly_natDegree_eq_dim
    rw [hR, hmonΦ.natDegree_mul hRm, Fintype.card_fin, natDegree_pow] at h5
    have h6 : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by rw [← hcyc, natDegree_cyclotomic]; decide
    rw [h6] at h5; omega
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, R = X + C r := ⟨_, hRm.eq_X_add_C hdeg⟩
  have hP : A.charpoly = X ^ 7 + C r * X ^ 6 + C 3 * X ^ 5 + C (3 * r) * X ^ 4 + C 3 * X ^ 3 + C (3 * r) * X ^ 2 + X + C r := by
    rw [hR]; simp only [map_mul, map_ofNat]; ring
  have htr : A.trace = -r := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, hP]; simp only [Fintype.card_fin, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hdet : A.det = -r := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hP]; simp only [Fintype.card_fin, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hr : r = 1 ∨ r = -1 := by
    have h5 := congrArg Matrix.det hA
    rw [det_mul, det_mul, det_transpose, hdet] at h5
    have h6 : DimC.C7.det ≠ 0 := by
      intro h; have h7 := congrArg Matrix.det CG
      rw [det_mul, h, zero_mul, Matrix.det_smul, det_one, Fintype.card_fin] at h7; norm_num at h7
    have h7 : (r - 1) * (r + 1) = 0 := by
      have : DimC.C7.det * ((r - 1) * (r + 1)) = 0 := by linear_combination h5
      exact (mul_eq_zero.1 this).resolve_left h6
    rcases mul_eq_zero.1 h7 with h | h
    · left; omega
    · right; omega
  let Q : Matrix (Fin 7) (Fin 7) ℤ := DimC.C7 * A + Aᵀ * DimC.C7
  have hQT : ∀ i j, Q i j = Q j i := by
    have : Qᵀ = Q := by simp only [Q]; rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, C7T, add_comm]
    intro i j; exact (congrFun (congrFun this j) i)
  have hQeven : ∀ u : Fin 7 → ℤ, ∃ s, ∑ i, ∑ j, u i * Q i j * u j = 2 * s := by
    intro u
    refine ⟨u ⬝ᵥ (DimC.C7 * A) *ᵥ u, ?_⟩
    have h5 : ∀ M : Matrix (Fin 7) (Fin 7) ℤ, ∑ i, ∑ j, u i * M i j * u j = u ⬝ᵥ M *ᵥ u := by
      intro M; simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [h5]
    have h6 : Aᵀ * DimC.C7 = (DimC.C7 * A)ᵀ := by rw [transpose_mul, C7T]
    simp only [Q]; rw [h6, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm u (u ᵥ* _), ← dotProduct_mulVec, two_mul]
  have hQtr : ∑ i, ∑ j, G7 i j * Q i j = 4 * A.trace := by
    have h5 : ∑ i, ∑ j, G7 i j * Q i j = (G7 * Q).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hQT i j]
    rw [h5]; simp only [Q]
    have h6 : (G7 * (Aᵀ * DimC.C7)).trace = 2 * A.trace := by
      rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, CG, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, Matrix.trace_transpose, smul_eq_mul]
    rw [mul_add, trace_add, h6, ← mul_assoc, GC, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, smul_eq_mul]; ring
  have hminor : ∀ i j a b, Q i j * Q a b = Q i b * Q a j := by
    let ι := Int.castRingHom ℂ
    let Aι := A.map ι
    let K := Module.End.eigenspace (Matrix.toLin' Aι) c
    have memK : ∀ x, x ∈ K ↔ Aι *ᵥ x = c • x := fun x => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have hstar : star c = -c := by
      have h5 : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by norm_num)
      have h6 : c * star c = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h5]; norm_num
      exact mul_left_cancel₀ hc0 (by rw [h6]; linear_combination hc)
    let Qι : Matrix (Fin 7) (Fin 7) ℂ := Q.map ι
    have hQι : Qι = DimC.C7.map ι * Aι + Aιᵀ * DimC.C7.map ι := by
      simp only [Qι, Q, Aι]
      rw [Matrix.map_add _ (map_add ι), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    have hAι : Aιᵀ * DimC.C7.map ι * Aι = DimC.C7.map ι := by
      have := congrArg (fun M => M.map ι) hA
      simp only [Matrix.map_mul] at this; exact this
    have kill : ∀ d : ℂ, d ^ 2 = -1 → ∀ x, Aι *ᵥ x = d • x → Qι *ᵥ x = 0 := by
      intro d hd x hx
      have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
      have h5 : (Aιᵀ * DimC.C7.map ι) *ᵥ x = -d • (DimC.C7.map ι *ᵥ x) := by
        have h6 : d • ((Aιᵀ * DimC.C7.map ι) *ᵥ x) = DimC.C7.map ι *ᵥ x := by
          rw [← mulVec_smul, ← hx, mulVec_mulVec, hAι]
        rw [← h6, smul_smul]
        have : -d * d = 1 := by linear_combination -hd
        rw [this, one_smul]
      rw [hQι, add_mulVec, h5, ← mulVec_mulVec, hx, mulVec_smul, ← add_smul, add_neg_cancel, zero_smul]
    obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := K) h3
    let v : Fin 3 → Fin 7 → ℂ := fun i => (b i).1
    have hv : ∀ i, Aι *ᵥ v i = c • v i := fun i => (memK _).1 (b i).2
    have hvs : ∀ i, Aι *ᵥ star (v i) = (-c) • star (v i) := by
      intro i
      have h5 := congrArg star (hv i)
      rw [star_smul, hstar] at h5
      rw [← h5]; ext j
      simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Aι, Matrix.map_apply, ι, eq_intCast, star_intCast]
    have hli : LinearIndependent ℂ v := hb.map' K.subtype (Submodule.ker_subtype _)
    have hli2 : LinearIndependent ℂ (Sum.elim v fun i => star (v i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fintype.sum_sum_type] at hg
      simp only [Sum.elim_inl, Sum.elim_inr] at hg
      have h5 := congrArg (fun x => Aι *ᵥ x) hg
      simp only [mulVec_add, mulVec_sum, mulVec_smul, mulVec_zero, hv, hvs] at h5
      have h6 : ∑ i, g (Sum.inl i) • c • v i = c • ∑ i, g (Sum.inl i) • v i := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      have h7 : ∑ i, g (Sum.inr i) • (-c) • star (v i) = (-c) • ∑ i, g (Sum.inr i) • star (v i) := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      rw [h6, h7] at h5
      set p := ∑ i, g (Sum.inl i) • v i
      set q := ∑ i, g (Sum.inr i) • star (v i)
      have hpq : q = -p := eq_neg_of_add_eq_zero_right hg
      have hp : p = 0 := by
        rw [hpq, smul_neg, neg_smul, neg_neg, ← two_smul ℂ, smul_smul] at h5
        exact (smul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero hc0)
      have hq : q = 0 := by rw [hpq, hp, neg_zero]
      have g1 := Fintype.linearIndependent_iff.1 hli (fun i => g (Sum.inl i)) hp
      have g2 := Fintype.linearIndependent_iff.1 hli (fun i => star (g (Sum.inr i))) (by
        have := congrArg star hq
        simp only [q, star_sum, star_smul, star_star, star_zero] at this; exact this)
      rintro (i | i)
      · exact g1 i
      · exact star_eq_zero.1 (g2 i)
    let U := Submodule.span ℂ (Set.range (Sum.elim v fun i => star (v i)))
    have hU : Module.finrank ℂ U = 6 := by rw [finrank_span_eq_card hli2]; simp
    have hUk : ∀ x ∈ U, Qι *ᵥ x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i | i, rfl⟩ := hx
        · exact kill c hc _ (hv i)
        · exact kill (-c) (by rw [neg_sq, hc]) _ (hvs i)
      | zero => exact mulVec_zero _
      | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
      | smul a x _ hx => rw [mulVec_smul, hx, smul_zero]
    have hq1 : Module.finrank ℂ ((Fin 7 → ℂ) ⧸ U) ≤ 1 := by
      have := Submodule.finrank_quotient_add_finrank U
      rw [hU, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this; omega
    obtain ⟨w, hw⟩ := finrank_le_one_iff.1 hq1
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective U w
    choose l hl using fun j : Fin 7 => hw (Submodule.Quotient.mk (Pi.single j 1))
    have hcol : ∀ i j, (Q i j : ℂ) = l j * (Qι *ᵥ w) i := by
      intro i j
      have h5 : Pi.single j 1 - l j • w ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hl, sub_self]
      have h6 := congrFun (hUk _ h5) i
      rw [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h6
      exact h6
    intro i j a b'
    have : (Q i j : ℂ) * Q a b' = Q i b' * Q a j := by rw [hcol, hcol, hcol, hcol]; ring
    exact_mod_cast this
  have hne : ∃ i, Q i i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h5 : ∀ i j, Q i j = 0 := fun i j => by
      have := hminor i j j i
      rw [hcon i, hcon j, zero_mul, ← hQT i j] at this
      exact mul_self_eq_zero.1 this
    have h6 := hQtr
    simp only [h5, mul_zero, Finset.sum_const_zero] at h6
    rw [htr] at h6; omega
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨u, hu⟩ := Finset.gcd_eq_sum_mul Finset.univ fun j => Q i₀ j
  obtain ⟨q, hq, hq1⟩ := Finset.extract_gcd (fun j => Q i₀ j) (Finset.univ_nonempty (α := Fin 7))
  set g := Finset.univ.gcd fun j => Q i₀ j with hg
  have hq' : ∀ j, Q i₀ j = g * q j := fun j => hq j (Finset.mem_univ j)
  have hg0 : g ≠ 0 := by intro h; exact hi₀ (by rw [hq', h, zero_mul])
  have hQq : ∀ j k, Q i₀ i₀ * Q j k = g ^ 2 * (q j * q k) := by
    intro j k
    rw [hminor i₀ i₀ j k, hQT j i₀, hq', hq']; ring
  obtain ⟨s, hs⟩ := hQeven u
  have h1 : Q i₀ i₀ * (2 * s) = g ^ 2 := by
    rw [← hs, Finset.mul_sum]
    have h5 : ∀ i, Q i₀ i₀ * ∑ j, u i * Q i j * u j = (Q i₀ i * u i) * g := by
      intro i
      rw [Finset.mul_sum]
      calc ∑ j, Q i₀ i₀ * (u i * Q i j * u j) = ∑ j, (g * q i * u i) * (Q i₀ j * u j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hq' j]; linear_combination (u i * u j) * hQq i j
        _ = _ := by
            rw [← Finset.mul_sum, hq' i]
            have : ∑ j, Q i₀ j * u j = g := by rw [hu]
            rw [this]
    rw [Finset.sum_congr rfl fun i _ => h5 i, ← Finset.sum_mul]
    have : ∑ j, Q i₀ j * u j = g := by rw [hu]
    rw [this, sq]
  obtain ⟨L, M, hN, hN0⟩ := G7_val q
  set N := ∑ i, ∑ j, G7 i j * (q i * q j) with hNd
  have h2 : Q i₀ i₀ * (4 * A.trace) = g ^ 2 * N := by
    rw [← hQtr, Finset.mul_sum, hNd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by linear_combination G7 i j * hQq i j
  have h5 : s * N = 2 * A.trace := by
    have : Q i₀ i₀ * (2 * (s * N - 2 * A.trace)) = 0 := by rw [← h1] at h2; linear_combination -h2
    have h6 := (mul_eq_zero.1 this).resolve_left hi₀
    omega
  have h6 : N ∣ 2 := by
    rw [htr] at h5
    rcases hr with h | h <;> rw [h] at h5
    · exact ⟨-s, by linarith⟩
    · exact ⟨s, by linarith⟩
  have h7 : N ≤ 2 := Int.le_of_dvd (by norm_num) h6
  have h8 : L ^ 2 % 4 = 0 ∨ L ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd' L with ⟨k, rfl | rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  have h9 : N ≠ 0 := by rintro h; rw [h] at h6; norm_num at h6
  omega

end L101EIG

end

section

namespace L101EIG

open Polynomial Matrix F16

open scoped TensorProduct

section gen

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- an integral Cartan matrix of a Coxeter matrix: `C i j = 2 B(α_i, α_j)` -/
def IsCart (M : CoxeterMatrix B) (C : Matrix B B ℤ) : Prop := Cᵀ = C ∧ (∀ i, C i i = 2) ∧ ∀ i j, (C i j : ℝ) = 2 * -Real.cos (Real.pi / M i j)

theorem cart_of (h : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3) (C : Matrix B B ℤ) (hC : ∀ i j, C i j = if M i j = 1 then 2 else if M i j = 2 then 0 else -1) : IsCart M C := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext i j; rw [transpose_apply, hC, hC, M.symmetric i j]
  · rw [hC, M.diagonal]; rfl
  · rw [hC]
    rcases h i j with h | h | h <;> rw [h]
    · simp
    · norm_num [Real.cos_pi_div_two]
    · norm_num [Real.cos_pi_div_three]

theorem refl_app (i : B) (v : B →₀ ℝ) : CoxeterMatrix.geometricReflection M i v = v - (2 * CoxeterMatrix.geometricForm M (Finsupp.single i 1) v) • Finsupp.single i 1 :=
  F16.Glue.geometricReflection_apply (M := M) i v

theorem form_app (i j : B) : CoxeterMatrix.geometricForm M (Finsupp.single i 1) (Finsupp.single j 1) = -Real.cos (Real.pi / M i j) := by
  rw [F16.Glue.geometricForm_single_single]; ring

/-- each element of `W` acts by an integral matrix that preserves the Cartan matrix -/
theorem int_mat {W : Type} [Group W] (cs : CoxeterSystem M W) {C : Matrix B B ℤ} (hC : IsCart M C) (w : W) :
    ∃ A : Matrix B B ℤ, LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (F16.CoxeterSystem.geometricRepresentation cs w) = A.map (Int.castRingHom ℝ) ∧ Aᵀ * C * A = C := by
  induction w using cs.simple_induction_left with
  | one => exact ⟨1, by rw [map_one, Module.End.one_eq_id, LinearMap.toMatrix_id]; simp, by simp⟩
  | mul_simple_left w i ih =>
    obtain ⟨A, hA, hA2⟩ := ih
    let E : Matrix B B ℤ := Matrix.single i i 1
    have h1 : LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (CoxeterMatrix.geometricReflection M i) = (1 - E * C).map (Int.castRingHom ℝ) := by
      ext a b
      rw [LinearMap.toMatrix_apply]
      simp only [Finsupp.coe_basisSingleOne, refl_app, form_app, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul, one_mul, Matrix.map_apply, Matrix.sub_apply, map_sub]
      have h2 : ((E * C) a b : ℤ) = if i = a then C i b else 0 := by
        simp only [E, Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, one_mul, zero_mul]
        simp
      rw [h2, Finsupp.single_apply, Finsupp.single_apply, Matrix.one_apply]
      simp only [eq_comm (a := b), eq_intCast]
      split_ifs <;> push_cast <;> simp [hC.2.2]
    refine ⟨(1 - E * C) * A, ?_, ?_⟩
    · rw [map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix_comp _ Finsupp.basisSingleOne, hA, F16.Glue.geometricRepresentation_simple, h1, Matrix.map_mul]
    · have h3 : E * C * E = (2 : ℤ) • E := by
        ext a b; simp only [E, Matrix.single_mul_mul_single, one_mul, mul_one, hC.2.1, Matrix.smul_apply, Matrix.single_apply]; split_ifs <;> simp
      have h4 : (1 - E * C)ᵀ * C * (1 - E * C) = C := by
        have hE : Eᵀ = E := by simp [E, Matrix.transpose_single]
        rw [transpose_sub, transpose_one, transpose_mul, hE, hC.1]
        calc (1 - C * E) * C * (1 - E * C) = C - (2 : ℤ) • (C * E * C) + C * (E * C * E) * C := by noncomm_ring
          _ = C := by rw [h3, Matrix.mul_smul, Matrix.smul_mul, sub_add_cancel]
      rw [transpose_mul]
      calc Aᵀ * (1 - E * C)ᵀ * C * ((1 - E * C) * A) = Aᵀ * ((1 - E * C)ᵀ * C * (1 - E * C)) * A := by simp only [mul_assoc]
        _ = C := by rw [h4, hA2]

theorem cj_smul (c : ℂ) (x : ROTHOM.VC B) : cj B (c • x) = (starRingEnd ℂ) c • cj B x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp [cj, TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem cj_base (f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (x : ROTHOM.VC B) : cj B (LinearMap.baseChange ℂ f x) = LinearMap.baseChange ℂ f (cj B x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp [cj]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {W : Type} [Group W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

/-- the number `exp(2πi j/(mh + 2))` -/
noncomputable def val (j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / ((m : ℂ) * χ.order + 2))

theorem val_pow (j : ℕ) : val cs χ m j ^ (m * χ.order + 2) = 1 := by
  rw [val, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨j, ?_⟩
  have h : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
  push_cast; field_simp

/-- a space `E(D, H)` that is not real lies in an eigenspace for a number `c`, `c^(mh+2) = 1`, `c` not real -/
theorem not_real {D : Set W} {H : Set (ℕ × W)} (h : ¬ IsRealSp (ROTLEV.EM cs χ m D H)) : ∃ p ∈ H, (starRingEnd ℂ) (val cs χ m p.1) ≠ val cs χ m p.1 ∧ ROTLEV.EM cs χ m D H ≤ ROTLEV.EigC cs χ m p := by
  by_contra hc
  push Not at hc
  have hle : ∀ p ∈ H, ROTLEV.EM cs χ m D H ≤ ROTLEV.EigC cs χ m p := fun p hp => inf_le_right.trans (iInf₂_le p hp)
  apply h
  intro x hx
  refine ⟨?_, ?_⟩
  · have hx1 := hx.1
    simp only [SetLike.mem_coe, Submodule.mem_iInf] at hx1 ⊢
    intro g hg
    have h1 := hx1 g hg
    rw [Module.End.mem_eigenspace_iff] at h1 ⊢
    rw [← cj_base, h1, cj_smul, map_one]
  · have hx1 := hx.2
    simp only [SetLike.mem_coe, Submodule.mem_iInf] at hx1 ⊢
    intro p hp
    have h1 := hx1 p hp
    have h2 : (starRingEnd ℂ) (val cs χ m p.1) = val cs χ m p.1 := by
      by_contra h3; exact hc p hp h3 (hle p hp)
    unfold ROTLEV.EigC at h1 ⊢
    rw [Module.End.mem_eigenspace_iff] at h1 ⊢
    rw [← cj_base, h1, cj_smul]; exact congrArg (· • cj B x) h2

/-- the dimension of an eigenspace of an element of `W` for a root of unity of order `e` -/
theorem dim_eig {C : Matrix B B ℤ} (hC : IsCart M C) (p : ℕ × W) : ∃ A : Matrix B B ℤ, Aᵀ * C * A = C ∧
    Module.finrank ℂ (ROTLEV.EigC cs χ m p) = Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (Int.castRingHom ℂ))) (val cs χ m p.1)) := by
  obtain ⟨A, hA, hA2⟩ := int_mat cs hC p.2
  refine ⟨A, hA2, ?_⟩
  let b : Module.Basis B ℂ (ROTHOM.VC B) := Algebra.TensorProduct.basis ℂ (Finsupp.basisSingleOne (R := ℝ) (ι := B))
  let f := LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p.2)
  have h1 : LinearMap.toMatrix b b f = A.map (Int.castRingHom ℂ) := by
    simp only [b, f]
    rw [LinearMap.toMatrix_baseChange, hA]; ext i j; simp
  let e := b.equivFun
  have h2 : ∀ x, e (f x) = Matrix.toLin' (A.map (Int.castRingHom ℂ)) (e x) := by
    intro x; rw [← h1, Matrix.toLin'_apply]; exact (LinearMap.toMatrix_mulVec_repr b b f x).symm
  refine LinearEquiv.finrank_eq (e.submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ ?_))
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : f x = val cs χ m p.1 • x := Module.End.mem_eigenspace_iff.1 hx
    rw [Module.End.mem_eigenspace_iff]
    change Matrix.toLin' _ (e x) = _ • e x
    rw [← h2, hx, map_smul]
  · intro hy
    rw [Module.End.mem_eigenspace_iff] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    refine Module.End.mem_eigenspace_iff.2 (e.injective ?_)
    change e (f _) = e (val cs χ m p.1 • _)
    rw [h2, map_smul, e.apply_symm_apply, hy]

/-- the order `e` of the number of a space that is not real, and the bound `dim · φ(e) ≤ n` -/
theorem bound {C : Matrix B B ℤ} (hC : IsCart M C) (p : ℕ × W) (hp : (starRingEnd ℂ) (val cs χ m p.1) ≠ val cs χ m p.1) :
    ∃ e, IsPrimitiveRoot (val cs χ m p.1) e ∧ 3 ≤ e ∧ e ∣ m * χ.order + 2 ∧ Module.finrank ℂ (ROTLEV.EigC cs χ m p) * e.totient ≤ Fintype.card B := by
  obtain ⟨A, -, hA⟩ := dim_eig cs χ m hC p
  have h1 := val_pow cs χ m p.1
  have h2 := IsPrimitiveRoot.orderOf (val cs χ m p.1)
  have h3 : 0 < orderOf (val cs χ m p.1) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by omega, h1⟩)
  refine ⟨_, h2, ?_, orderOf_dvd_of_pow_eq_one h1, ?_⟩
  · by_contra hc
    have h4 : val cs χ m p.1 ^ 2 = 1 := by
      have : orderOf (val cs χ m p.1) = 1 ∨ orderOf (val cs χ m p.1) = 2 := by omega
      rcases this with h | h
      · rw [orderOf_eq_one_iff.1 h, one_pow]
      · rw [← h, pow_orderOf_eq_one]
    rcases sq_eq_one_iff.1 h4 with h | h <;> rw [h] at hp <;> simp at hp
  · rw [hA]
    refine (tot_mul h3 h2 A (k := _) ?_).2
    have := LinearMap.finrank_eigenspace_le (Matrix.toLin' (A.map (Int.castRingHom ℂ))) (val cs χ m p.1)
    rwa [Matrix.charpoly_toLin'] at this

end gen

section types

variable {W : Type} [Group W] [Finite W]

/-- the Cartan matrix read off a Coxeter matrix with entries 1, 2, 3 -/
def cart {n : ℕ} (M : CoxeterMatrix (Fin n)) : Matrix (Fin n) (Fin n) ℤ := fun i j => if M i j = 1 then 2 else if M i j = 2 then 0 else -1

/-- **`E₆`, `m` odd (in fact every `m`)**: a fixed space that is not real is a line or zero -/
theorem E6_dim (cs : CoxeterSystem CoxeterMatrix.E₆ W) (χ : Bicolouring cs) (m : ℕ) (D : Set W) (H : Set (ℕ × W)) (h : ¬ IsRealSp (ROTLEV.EM cs χ m D H)) :
    Module.finrank ℂ (ROTLEV.EM cs χ m D H) ≤ 1 := by
  obtain ⟨p, -, hp, hle⟩ := not_real cs χ m h
  obtain ⟨e, -, he, hed, hb⟩ := bound cs χ m (cart_of (by intro i; fin_cases i <;> decide) (cart _) fun _ _ => rfl) p hp
  rw [L85Row.TE6.order cs χ] at hed
  have h3 : ¬ 3 ∣ e := fun h => by have := h.trans hed; omega
  have h4 : e ≠ 4 := fun h => by rw [h] at hed; omega
  have h5 := tot4 he h3 h4
  have h6 := Submodule.finrank_mono hle
  have h7 : Module.finrank ℂ (ROTLEV.EigC cs χ m p) * 4 ≤ 6 := (Nat.mul_le_mul_left _ h5).trans hb
  omega

/-- **`E₇`, `m` odd**: a fixed space that is not real has dimension at most 2 -/
theorem E7_dim (cs : CoxeterSystem CoxeterMatrix.E₇ W) (χ : Bicolouring cs) (m : ℕ) (D : Set W) (H : Set (ℕ × W)) (h : ¬ IsRealSp (ROTLEV.EM cs χ m D H)) :
    Module.finrank ℂ (ROTLEV.EM cs χ m D H) ≤ 2 := by
  obtain ⟨p, -, hp, hle⟩ := not_real cs χ m h
  have hC : IsCart CoxeterMatrix.E₇ DimC.C7 := cart_of (by intro i; fin_cases i <;> decide) DimC.C7 (by intro i; fin_cases i <;> decide)
  obtain ⟨e, hpe, he, hed, hb⟩ := bound cs χ m hC p hp
  rw [L85Row.TE7.order cs χ] at hed
  have h3 : ¬ 3 ∣ e := fun h => by have := h.trans hed; omega
  have h6 := Submodule.finrank_mono hle
  by_cases h4 : e = 4
  · by_contra hc
    obtain ⟨A, hA, hA2⟩ := dim_eig cs χ m hC p
    rw [h4] at hpe
    have h7 : val cs χ m p.1 ^ 2 = -1 := by
      have h8 : (val cs χ m p.1 ^ 2 - 1) * (val cs χ m p.1 ^ 2 + 1) = 0 := by linear_combination hpe.pow_eq_one
      have h9 : val cs χ m p.1 ^ 2 - 1 ≠ 0 := fun h => hpe.pow_ne_one_of_pos_of_lt (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) (sub_eq_zero.1 h)
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h8).resolve_left h9)
    exact e7_four A hA _ h7 (by rw [← hA2]; omega)
  · have h5 := tot4 he h3 h4
    have h7 : Module.finrank ℂ (ROTLEV.EigC cs χ m p) * 4 ≤ 7 := (Nat.mul_le_mul_left _ h5).trans hb
    omega

/-- **`E₈`, `m` odd (in fact every `m`)**: a fixed space that is not real has dimension at most 4; if its dimension is at least 3, it lies in the eigenspace of an element of `W` for `i` or `-i` -/
theorem E8_dim (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ) (D : Set W) (H : Set (ℕ × W)) (h : ¬ IsRealSp (ROTLEV.EM cs χ m D H)) :
    Module.finrank ℂ (ROTLEV.EM cs χ m D H) ≤ 4 ∧ (3 ≤ Module.finrank ℂ (ROTLEV.EM cs χ m D H) →
      ∃ p ∈ H, (val cs χ m p.1 = Complex.I ∨ val cs χ m p.1 = -Complex.I) ∧ ROTLEV.EM cs χ m D H ≤ ROTLEV.EigC cs χ m p) := by
  obtain ⟨p, hpH, hp, hle⟩ := not_real cs χ m h
  obtain ⟨e, hpe, he, hed, hb⟩ := bound cs χ m (cart_of (by intro i; fin_cases i <;> decide) (cart _) fun _ _ => rfl) p hp
  rw [L85Row.TE8.order cs χ] at hed
  have h3 : ¬ 3 ∣ e := fun h => by have := h.trans hed; omega
  have h6 := Submodule.finrank_mono hle
  rw [Fintype.card_fin] at hb
  by_cases h4 : e = 4
  · rw [h4, show Nat.totient 4 = 2 by decide] at hb
    refine ⟨by omega, fun _ => ⟨p, hpH, ?_, hle⟩⟩
    rw [h4] at hpe
    have h8 : (val cs χ m p.1 ^ 2 - 1) * ((val cs χ m p.1 - Complex.I) * (val cs χ m p.1 + Complex.I)) = 0 := by
      linear_combination hpe.pow_eq_one - (val cs χ m p.1 ^ 2 - 1) * Complex.I_sq
    have h9 : val cs χ m p.1 ^ 2 - 1 ≠ 0 := fun h => hpe.pow_ne_one_of_pos_of_lt (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) (sub_eq_zero.1 h)
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left h9) with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · have h5 := tot4 he h3 h4
    have h7 : Module.finrank ℂ (ROTLEV.EigC cs χ m p) * 4 ≤ 8 := (Nat.mul_le_mul_left _ h5).trans hb
    exact ⟨by omega, fun h => by omega⟩

end types

end L101EIG

end

theorem L101EIG.unitProof_L101EIG : L101EIG.UNIT_L101EIG :=
  ⟨fun _ _ _ cs χ m D H h => L101EIG.E6_dim cs χ m D H h, fun _ _ _ cs χ m D H h => L101EIG.E7_dim cs χ m D H h, fun _ _ _ cs χ m D H h => L101EIG.E8_dim cs χ m D H h⟩
