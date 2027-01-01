/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.TypeAMap
public import Library.MilnorTools.BoxCompact

@[expose] public section

/-!
# Remark 6.9: the map of Crass is the map `q` for type `A` and `m = 2`

PRINTED TEXT (Remark 6.9): "For $\mathfrak S_N$ acting on the vectors with sum $0$, Crass [Crass 2005, Theorems 4.1 to 4.3] constructed a map of degree $N+1$ of $\PP^{N-2}$ that is doubly critical on each mirror, and he proved that it is the only one. So this is the map that $q$ induces for $m=2$."

THE MAP. S. Crass, A family of critically finite maps with symmetry, Publ. Mat. 49 (2005), 127-157, arXiv:math/0307057, Section 4: `g = [g_1, …, g_{n-1}]`, `g_l = u_l³ G_l`, `G_l = ∑_{k=0}^{n-2} (-1)^k (k+1)/(k+3) u_l^k S_{n,n-2-k}`, with the elementary symmetric functions `S_{n,j}` of `u_1, …, u_{n-1}`; his `n` is `N`. His Theorem 4.1: `g` commutes with the symmetric group; Theorem 4.2: it is the only rational map of the degree `n + 1` for which each mirror is doubly critical; Theorem 4.3: it is holomorphic. In his coordinates `u_l = x_l - x_N` the mirrors are `u_l = 0` and `u_k = u_l`.

HAND PROOF. This does not use the proofs of Crass. Let `P(T) = ∏ (T - u_j)`, `j = 1, …, N-1`, and `H(T) = ∑_k (-1)^k (k+1)/(k+3) S_{N-2-k} T^{k+3}`, so `g_l = H(u_l)`. The coefficients of `P` are `± S_j`, so `H' = (-1)^N T² P'`. Hence `D = T² P - (-1)^N H` has `D' = 2 T P`, and `D(u_l) = -(-1)^N g_l`. For `k ≠ l` the polynomial `P` has the factor `(T - u_k)(T - u_l)`. If the derivative of `D` is `(T - a)(T - c) Q(T)`, then `(a - c)³` divides `D(a) - D(c)`: put `T = c + S`, `d = a - c`; for `Q = S^j` the primitive `S^{j+3}/(j+3) - d S^{j+2}/(j+2)` has the values `0` at `0` and `d^{j+3} (1/(j+3) - 1/(j+2))` at `d`. So `(u_k - u_l)³` divides `g_k - g_l`, and `u_l³` divides `g_l`. By induction on the length, each root of type `A` is a difference `x_a - x_c`, so `b³` divides `b ∘ g` for each root `b`, where `g` is read as a map of `V_ℂ` in the coordinates `u`. The components have the degree `N + 1`, and `g ≠ 0` (its value at a unit vector is not `0`). By the theorem `line` of the module EvenMapRemarks (Remark 6.10, no cited theorem) `g = c q`, `c ≠ 0`. So `g(z) ≠ 0` for `z ≠ 0`, and `g` and `q` induce the same map of the projective space.

NO CITED THEOREM. The formula for the map is taken from the paper of Crass; all properties of it that the remark uses are proved here.

FIDELITY. `CoxeterMatrix.A n` is the matrix of `S_N`, `N = n + 1`, `n ≥ 1`. `crass n l` is the printed formula of Crass for `g_l`, with `N - 2 - k = n - 1 - k`. `uc n z l = ∑_{i ≥ l} α_i(z)` is `x_l - x_N`, as `α_i = x_i - x_{i+1}`; the roots have the length one in Lean, so all `u_l` have a common factor, which changes only `c`. `crass_map` says: each `g_l` is homogeneous of the degree `N + 1`; `u_l³ | g_l` and `(u_k - u_l)³ | g_k - g_l`, that is, `g` is doubly critical on these hyperplanes; `uc` is a linear isomorphism and each root is `± u_l` or `u_k - u_l`, so the hyperplanes contain all mirrors; for each map `q` with the properties `EVEN.IsQ` of Proposition 6.1 for `m = 2` there is `c ≠ 0` with `g(u(z)) = c u(q(z))` for all `z`, and for `z ≠ 0` the points `[g(u(z))]` and `[u(q(z))]` of the projective space are defined and equal. The uniqueness and the exact order `3` are in `MilnorFibres.TypeAMap.type_a`. Together with that theorem no mathematical claim of the second paragraph of the remark rests on a citation. That Crass constructed this map is history.

AI reader verdicts:
- `MilnorFibres.CrassMap.crass_map`: WEAKER than Remark 6.9. Missing: the uniqueness of the doubly critical map; the first paragraph of the remark. The identity with q is for each given q with the properties of Proposition 6.1, as in the text. The uniqueness is in `MilnorFibres.TypeAMap.type_a`. The first paragraph is in the modules EvenMapRemarks and QuotedCycles; the second one proves the sentence on the eigenvalues with no cited theorem.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open MvPolynomial (eval X C esymm)
attribute [local instance] FLATFORM.fin_refl
namespace MilnorFibres.CrassMap
open DICTA (path_irreducible typeA_order)

/-- the component `g_l = u_l³ ∑_k (-1)^k (k+1)/(k+3) u_l^k S_{N-2-k}` of the map of Crass, `N = n + 1`, in his coordinates `u_1, …, u_{N-1}` -/
def crass (n : ℕ) (l : Fin n) : MvPolynomial (Fin n) ℂ :=
  X l ^ 3 * ∑ k ∈ Finset.range n, C ((-1) ^ k * ((k : ℂ) + 1) / ((k : ℂ) + 3)) * X l ^ k * esymm (Fin n) ℂ (n - 1 - k)

theorem sgn {A : Type} [CommRing A] (k : ℕ) : ((-1 : A) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp

section Cubes
variable {n : ℕ}
local notation "R" => MvPolynomial (Fin n) ℂ

/-- a primitive of `T (T - d) Q(T)` takes values at `0` and `d` that differ by a multiple of `d³` -/
theorem prim_ex (d : R) (Q : Polynomial R) : ∃ J : Polynomial R, J.derivative = Polynomial.X * (Polynomial.X - Polynomial.C d) * Q ∧ d ^ 3 ∣ J.eval d - J.eval 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨J, a, b⟩ := hp
    obtain ⟨J', a', b'⟩ := hq
    refine ⟨J + J', by rw [Polynomial.derivative_add, a, a']; ring, ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add, show J.eval d + J'.eval d - (J.eval 0 + J'.eval 0) = (J.eval d - J.eval 0) + (J'.eval d - J'.eval 0) by ring]
    exact dvd_add b b'
  | monomial j r =>
    have i3 : (C (1 / ((j : ℂ) + 3)) : R) * ((j : R) + 3) = 1 := by
      rw [show ((j : R) + 3) = C ((j : ℂ) + 3) by rw [map_add, map_natCast, map_ofNat], ← map_mul, one_div_mul_cancel (by exact_mod_cast (by omega : j + 3 ≠ 0)), map_one]
    have i2 : (C (1 / ((j : ℂ) + 2)) : R) * ((j : R) + 2) = 1 := by
      rw [show ((j : R) + 2) = C ((j : ℂ) + 2) by rw [map_add, map_natCast, map_ofNat], ← map_mul, one_div_mul_cancel (by exact_mod_cast (by omega : j + 2 ≠ 0)), map_one]
    refine ⟨Polynomial.C (r * C (1 / ((j : ℂ) + 3))) * Polynomial.X ^ (j + 3) - Polynomial.C (r * d * C (1 / ((j : ℂ) + 2))) * Polynomial.X ^ (j + 2), ?_, ?_⟩
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
      push_cast
      rw [show r * C (1 / ((j : ℂ) + 3)) * ((j : R) + 3) = r by rw [mul_assoc, i3, mul_one], show r * d * C (1 / ((j : ℂ) + 2)) * ((j : R) + 2) = r * d by rw [mul_assoc, i2, mul_one], Polynomial.C_mul]
      ring
    · refine ⟨r * (C (1 / ((j : ℂ) + 3)) - C (1 / ((j : ℂ) + 2))) * d ^ j, ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [zero_pow (by omega), zero_pow (by omega)]
      ring

/-- if `D' = (T - a)(T - c) Q`, then `(a - c)³` divides `D(a) - D(c)` -/
theorem cube_dvd {D Q : Polynomial R} {a c : R} (h : D.derivative = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C c) * Q) : (a - c) ^ 3 ∣ D.eval a - D.eval c := by
  obtain ⟨J, h1, h2⟩ := prim_ex (a - c) (Q.comp (Polynomial.X + Polynomial.C c))
  have h3 : (D.comp (Polynomial.X + Polynomial.C c) - J).derivative = 0 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_comp, h, h1]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.C_sub]
    ring
  have h4 := Polynomial.eq_C_of_derivative_eq_zero h3
  have e1 := congrArg (Polynomial.eval (a - c)) h4
  have e2 := congrArg (Polynomial.eval 0) h4
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel, zero_add] at e1 e2
  rw [show D.eval a - D.eval c = J.eval (a - c) - J.eval 0 by linear_combination e1 - e2]
  exact h2

/-- `H(T) = ∑_k (-1)^k (k+1)/(k+3) S_{n-1-k} T^(k+3)`, so `g_l = H(u_l)` -/
def H (n : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) := ∑ k ∈ Finset.range n, Polynomial.C (C ((-1) ^ k * ((k : ℂ) + 1) / ((k : ℂ) + 3)) * esymm (Fin n) ℂ (n - 1 - k)) * Polynomial.X ^ (k + 3)

theorem H_eval (l : Fin n) : (H n).eval (X l) = crass n l := by
  rw [H, crass, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem H_zero : (H n).eval 0 = 0 := by
  rw [H, Polynomial.eval_finsetSum]
  exact Finset.sum_eq_zero fun k _ => by simp

/-- `P(T) = ∏ (T - u_j)` -/
def P (n : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) := ∏ j : Fin n, (Polynomial.X - Polynomial.C (X j))

theorem P_sum : P n = ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (Polynomial.C (esymm (Fin n) ℂ j) * Polynomial.X ^ (n - j)) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm ((Finset.univ : Finset (Fin n)).val.map (X : Fin n → MvPolynomial (Fin n) ℂ))
  rw [Multiset.map_map, Multiset.card_map] at h
  simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [P, Finset.prod]
  refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.esymm_eq_multiset_esymm]))
  rfl

theorem H_der : (H n).derivative = (-1) ^ (n + 1) * (Polynomial.X ^ 2 * (P n).derivative) := by
  rw [P_sum, Finset.sum_range_succ, ← Finset.sum_range_reflect, Polynomial.derivative_add, Polynomial.derivative_sum, H, Polynomial.derivative_sum]
  have h0 : Polynomial.derivative ((-1) ^ n * (Polynomial.C (esymm (Fin n) ℂ n) * Polynomial.X ^ (n - n)) : Polynomial R) = 0 := by
    rw [Nat.sub_self, pow_zero, mul_one, show ((-1) ^ n : Polynomial R) = Polynomial.C ((-1) ^ n) by simp, ← Polynomial.C_mul, Polynomial.derivative_C]
  rw [h0, add_zero, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - (k + 1), by omega⟩
  rw [show k + 1 + r - 1 - k = r by omega, show k + 1 + r - r = k + 1 by omega, show ((-1) ^ r : Polynomial (MvPolynomial (Fin (k + 1 + r)) ℂ)) = Polynomial.C ((-1) ^ r) by simp, ← mul_assoc (Polynomial.C _) (Polynomial.C _), ← Polynomial.C_mul,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow]
  have i3 : (C ((-1) ^ k * ((k : ℂ) + 1) / ((k : ℂ) + 3)) : MvPolynomial (Fin (k + 1 + r)) ℂ) * ((k + 3 : ℕ) : MvPolynomial (Fin (k + 1 + r)) ℂ) = (-1) ^ k * ((k : MvPolynomial (Fin (k + 1 + r)) ℂ) + 1) := by
    rw [show ((k + 3 : ℕ) : MvPolynomial (Fin (k + 1 + r)) ℂ) = C ((k : ℂ) + 3) by rw [map_add, map_natCast, map_ofNat]; push_cast; rfl, ← map_mul, div_mul_cancel₀ _ (by exact_mod_cast (by omega : k + 3 ≠ 0))]
    simp
  have sg : ((-1) ^ (k + 1 + r + 1) : MvPolynomial (Fin (k + 1 + r)) ℂ) * (-1) ^ r = (-1) ^ k := by
    rw [← pow_add, show k + 1 + r + 1 + r = k + 2 * (r + 1) by ring, pow_add, pow_mul]; simp
  rw [show C ((-1) ^ k * ((k : ℂ) + 1) / ((k : ℂ) + 3)) * esymm (Fin (k + 1 + r)) ℂ r * ((k + 3 : ℕ) : MvPolynomial (Fin (k + 1 + r)) ℂ) = (-1) ^ (k + 1 + r + 1) * ((-1) ^ r * esymm (Fin (k + 1 + r)) ℂ r * ((k + 1 : ℕ) : MvPolynomial (Fin (k + 1 + r)) ℂ)) by
    push_cast at i3 ⊢; linear_combination (esymm (Fin (k + 1 + r)) ℂ r) * i3 - (esymm (Fin (k + 1 + r)) ℂ r) * ((k : MvPolynomial (Fin (k + 1 + r)) ℂ) + 1) * sg]
  rw [Polynomial.C_mul, show (Polynomial.C ((-1) ^ (k + 1 + r + 1)) : Polynomial (MvPolynomial (Fin (k + 1 + r)) ℂ)) = (-1) ^ (k + 1 + r + 1) by simp, show k + 3 - 1 = k + 2 by omega, show k + 1 - 1 = k by omega]
  ring

/-- `(u_k - u_l)³` divides `g_k - g_l` -/
theorem crass_sub (k l : Fin n) : (X k - X l) ^ 3 ∣ crass n k - crass n l := by
  by_cases hkl : k = l
  · subst hkl; simp
  have hP : P n = (Polynomial.X - Polynomial.C (X k)) * (Polynomial.X - Polynomial.C (X l)) * ∏ j ∈ (Finset.univ.erase k).erase l, (Polynomial.X - Polynomial.C (X j)) := by
    rw [P, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hkl, Finset.mem_univ l⟩), mul_assoc]
  have h0 : ∀ j : Fin n, (P n).eval (X j) = 0 := fun j => by
    rw [P, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have sq1 : ((-1) ^ (n + 1) : Polynomial R) * (-1) ^ (n + 1) = 1 := sgn _
  have h1 := cube_dvd (D := Polynomial.X ^ 2 * P n - (-1) ^ (n + 1) * H n) (Q := 2 * Polynomial.X * ∏ j ∈ (Finset.univ.erase k).erase l, (Polynomial.X - Polynomial.C (X j))) (a := X k) (c := X l) (by
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, show ((-1) ^ (n + 1) : Polynomial R) = Polynomial.C ((-1) ^ (n + 1)) by simp, Polynomial.derivative_C_mul, H_der, Polynomial.derivative_X_pow]
    rw [show (Polynomial.C ((-1) ^ (n + 1)) : Polynomial R) = (-1) ^ (n + 1) by simp]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    linear_combination (2 * Polynomial.X) * hP - Polynomial.X ^ 2 * (P n).derivative * sq1)
  have e : ∀ j : Fin n, (Polynomial.X ^ 2 * P n - (-1) ^ (n + 1) * H n).eval (X j) = -((-1) ^ (n + 1) * crass n j) := fun j => by
    simp [h0, H_eval]
  rw [e, e, show -((-1) ^ (n + 1) * crass n k) - -((-1) ^ (n + 1) * crass n l) = (-1) ^ n * (crass n k - crass n l) by ring] at h1
  have := h1.mul_left ((-1) ^ n)
  rwa [← mul_assoc, sgn, one_mul] at this

theorem crass_hom (l : Fin n) : (crass n l).IsHomogeneous (n + 2) := by
  rw [crass, Finset.mul_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have he : (esymm (Fin n) ℂ (n - 1 - k)).IsHomogeneous (n - 1 - k) := by
    rw [esymm]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
    have := MvPolynomial.IsHomogeneous.prod t (fun i => (X i : R)) (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X _ _
    simpa [(Finset.mem_powersetCard.1 ht).2] using this
  have := (((MvPolynomial.isHomogeneous_X ℂ l).pow 3).mul (((MvPolynomial.isHomogeneous_C (Fin n) ((-1) ^ k * ((k : ℂ) + 1) / (k + 3))).mul ((MvPolynomial.isHomogeneous_X ℂ l).pow k)).mul he))
  convert this using 1
  omega

theorem crass_ne (l : Fin n) : crass n l ≠ 0 := by
  classical
  intro h
  have ev : ∀ j, 2 ≤ j → eval (Pi.single l (1 : ℂ)) (esymm (Fin n) ℂ j) = 0 := fun j hj => by
    rw [esymm, map_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨i, hi, hil⟩ := Finset.exists_mem_ne (by rw [(Finset.mem_powersetCard.1 ht).2]; omega) l
    rw [map_prod]
    exact Finset.prod_eq_zero hi (by simp [hil])
  have e1 : eval (Pi.single l (1 : ℂ)) (esymm (Fin n) ℂ 1) = 1 := by rw [MvPolynomial.esymm_one, map_sum]; simp
  have e0 : eval (Pi.single l (1 : ℂ)) (esymm (Fin n) ℂ 0) = 1 := by rw [MvPolynomial.esymm_zero, map_one]
  have h1 := congrArg (eval (Pi.single l (1 : ℂ))) h
  rw [crass, map_mul, map_pow, MvPolynomial.eval_X, Pi.single_eq_same, one_pow, one_mul, map_sum, map_zero] at h1
  simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, Pi.single_eq_same, one_pow, mul_one] at h1
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by have := l.2; omega⟩
  rw [Finset.sum_range_succ, show r + 1 - 1 - r = 0 by omega, e0, mul_one] at h1
  rcases r with _ | r
  · norm_num at h1
  · rw [Finset.sum_range_succ, show r + 1 + 1 - 1 - r = 1 by omega, e1, mul_one, Finset.sum_eq_zero fun k hk => by rw [ev _ (by have := Finset.mem_range.1 hk; omega), mul_zero], zero_add] at h1
    push_cast at h1
    have a1 : (r : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : r + 3 ≠ 0)
    have a2 : (r : ℂ) + 1 + 3 ≠ 0 := by exact_mod_cast (by omega : r + 1 + 3 ≠ 0)
    have a3 : ((-1) ^ r : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_succ] at h1
    field_simp at h1
    have h2 : ((-1) ^ r : ℂ) * (-2) = 0 := by linear_combination h1
    exact (mul_ne_zero a3 (by norm_num)) h2
end Cubes

section Coord
variable {n : ℕ}
local notation "M" => CoxeterMatrix.A n

/-- `x_a - x_N` as a sum of simple roots: `x_a = ∑_{i ≥ a} α_i`, and `x_n = 0` -/
def xx (n a : ℕ) (z : Fin n → ℂ) : ℂ := ∑ i : Fin n, if a ≤ i.val then pr (CoxeterMatrix.A n) (simpleRoot i) z else 0

/-- the coordinates `u_l = x_l - x_N` of Crass on the vectors with sum `0`, given by the simple roots -/
def uc (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun l => ∑ i ∈ Finset.univ.filter fun i : Fin n => l ≤ i, (pr (CoxeterMatrix.A n) (simpleRoot i)).toLinearMap

theorem uc_apply (z : Fin n → ℂ) (l : Fin n) : uc n z l = xx n l z := by
  simp only [uc, LinearMap.pi_apply, LinearMap.sum_apply, xx, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : l ≤ i <;> [rw [if_pos h, if_pos (Fin.le_def.1 h)]; rw [if_neg h, if_neg (fun h' => h (Fin.le_def.2 h'))]] <;> rfl

theorem xx_n (z : Fin n → ℂ) : xx n n z = 0 := Finset.sum_eq_zero fun i _ => if_neg (by have := i.2; omega)

theorem xx_sub (z : Fin n → ℂ) (i : Fin n) : xx n i z - xx n (i + 1) z = pr M (simpleRoot i) z := by
  rw [xx, xx, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : j.val ≠ i.val := fun h => hj (Fin.ext h)
    by_cases h : i.val ≤ j.val
    · rw [if_pos h, if_pos (by omega), sub_self]
    · rw [if_neg h, if_neg (by omega), sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem uc_bij {W : Type} [Group W] [Finite W] (hn : 1 ≤ n) (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) : Function.Bijective (uc n) := by
  have h : Function.Injective (uc n) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => CLFLOW.pr_inj cs (path_irreducible hn) χ fun i => ?_
    have h1 : ∀ a ≤ n, xx n a z = 0 := fun a ha => by
      rcases ha.lt_or_eq with h | rfl
      · rw [← uc_apply z ⟨a, h⟩, hz]; rfl
      · exact xx_n z
    rw [← xx_sub, h1 _ i.2.le, h1 _ i.2, sub_zero]
  exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩

/-- the pairing of a vector `v` with the differences of a sequence `f` -/
def Ph (v : Fin n →₀ ℝ) (f : ℕ → ℂ) : ℂ := ∑ j : Fin n, ((v j : ℝ) : ℂ) * (f j - f (j + 1))

theorem pr_Ph (b : Fin n →₀ ℝ) (z : Fin n → ℂ) : pr M b z = Ph b fun a => xx n a z := by
  rw [CLHREAL.pr_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [xx_sub]

theorem Ph_refl {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (k : Fin n) (v : Fin n →₀ ℝ) (f : ℕ → ℂ) :
    Ph (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) v) f = Ph v (f ∘ Equiv.swap k.val (k.val + 1)) := by
  have h1 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot k) v = ∑ j, v j * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot k) (simpleRoot j) := by
    rw [F16.Glue.geometricForm_comm, F73.RootApi.form_eq_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [F16.Glue.geometricForm_comm]
  have h2 : Ph (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) v) f = Ph v f - 2 * ((F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot k) v : ℝ) : ℂ) * (f k - f (k + 1)) := by
    rw [F16.Glue.geometricRepresentation_simple_apply, Ph, Ph]
    have : ∀ j : Fin n, (((v - (2 * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot k) v) • simpleRoot k) j : ℝ) : ℂ) * (f j - f (j + 1)) =
        ((v j : ℝ) : ℂ) * (f j - f (j + 1)) - if k = j then 2 * ((F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot k) v : ℝ) : ℂ) * (f k - f (k + 1)) else 0 := fun j => by
      by_cases h : k = j
      · subst h; simp [simpleRoot]; ring
      · simp [simpleRoot, h]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_ite_eq]; simp
  rw [h2, h1, Ph, Ph]; push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FOLDB.formA]
  simp only [Function.comp]
  by_cases a1 : k.val = j.val
  · rw [if_pos a1, ← a1, Equiv.swap_apply_left, Equiv.swap_apply_right]; push_cast; ring
  rw [if_neg a1]
  by_cases a2 : k.val + 1 = j.val
  · rw [if_pos (Or.inl a2), ← a2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; push_cast; ring
  by_cases a3 : j.val + 1 = k.val
  · rw [if_pos (Or.inr a3), a3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; push_cast; ring
  · rw [if_neg (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; push_cast; ring

/-- the roots of type `A` are the differences `x_a - x_c` -/
theorem root_form {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) {b : Fin n →₀ ℝ} (hb : b ∈ roots cs) :
    ∃ a c : ℕ, a ≤ n ∧ c ≤ n ∧ a ≠ c ∧ ∀ f : ℕ → ℂ, Ph b f = f a - f c := by
  obtain ⟨w, i, rfl⟩ := hb
  refine cs.simple_induction_left (p := fun w => ∃ a c : ℕ, a ≤ n ∧ c ≤ n ∧ a ≠ c ∧ ∀ f : ℕ → ℂ, Ph (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) f = f a - f c) w ?_ ?_
  · refine ⟨i, i + 1, i.2.le, i.2, by omega, fun f => ?_⟩
    rw [map_one, Ph, Finset.sum_eq_single i]
    · simp [simpleRoot]
    · intro j _ hj; simp [simpleRoot, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro w k ⟨a, c, ha, hc, hac, h⟩
    have hs : ∀ a ≤ n, Equiv.swap k.val (k.val + 1) a ≤ n := fun a ha => by
      rw [Equiv.swap_apply_def]; have := k.2; split_ifs <;> omega
    refine ⟨_, _, hs a ha, hs c hc, fun h => hac ((Equiv.swap k.val (k.val + 1)).injective h), fun f => ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, Ph_refl, h]; rfl
end Coord

/-- **Remark 6.9: the map of Crass has the degree `N + 1`, is doubly critical on each mirror, and is the map that `q` induces for `m = 2`.** Hand proof and fidelity: the head of the file. -/
theorem crass_map {n : ℕ} (hn : 1 ≤ n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) :
    -- the components have the degree `N + 1`
    (∀ l, (crass n l).IsHomogeneous (n + 1 + 1)) ∧
    -- the map is doubly critical on `{u_l = 0}` and on `{u_k = u_l}`
    (∀ l : Fin n, MvPolynomial.X l ^ 3 ∣ crass n l) ∧ (∀ k l : Fin n, (MvPolynomial.X k - MvPolynomial.X l) ^ 3 ∣ crass n k - crass n l) ∧
    -- `u` is a system of linear coordinates, and each mirror is one of these hyperplanes
    Function.Bijective (uc n) ∧
    (∀ b ∈ roots cs, (∃ l, (∀ z, pr (CoxeterMatrix.A n) b z = uc n z l) ∨ ∀ z, pr (CoxeterMatrix.A n) b z = -uc n z l) ∨ ∃ k l, k ≠ l ∧ ∀ z, pr (CoxeterMatrix.A n) b z = uc n z k - uc n z l) ∧
    -- in these coordinates the map is a multiple of `q`, and it gives the same map of the projective space
    ∀ q : (Fin n → ℂ) → Fin n → ℂ, EVEN.IsQ cs χ 2 q → ∃ c : ℂ, c ≠ 0 ∧ (∀ z l, eval (uc n z) (crass n l) = c * uc n (q z) l) ∧
      ∀ z, z ≠ 0 → ∃ (h1 : (fun l => eval (uc n z) (crass n l)) ≠ 0) (h2 : uc n (q z) ≠ 0),
        Projectivization.mk ℂ (fun l => eval (uc n z) (crass n l)) h1 = Projectivization.mk ℂ (uc n (q z)) h2 := by
  have hM : F16.IsIrreducible (CoxeterMatrix.A n) := path_irreducible hn
  have ho : χ.order = n + 1 := typeA_order χ hn
  have hb := uc_bij hn cs χ
  refine ⟨fun l => crass_hom l, fun l => ⟨_, rfl⟩, crass_sub, hb, fun b hb => ?_, fun Q hQ => ?_⟩
  · obtain ⟨a, c, ha, hc, hac, h⟩ := root_form cs hb
    have hz : ∀ z, pr (CoxeterMatrix.A n) b z = xx n a z - xx n c z := fun z => by rw [pr_Ph, h]
    rcases ha.lt_or_eq with a1 | rfl
    · rcases hc.lt_or_eq with c1 | rfl
      · exact Or.inr ⟨⟨a, a1⟩, ⟨c, c1⟩, fun h => hac (congrArg Fin.val h), fun z => by rw [hz, uc_apply, uc_apply]⟩
      · exact Or.inl ⟨⟨a, a1⟩, Or.inl fun z => by rw [hz, uc_apply, xx_n, sub_zero]⟩
    · exact Or.inl ⟨⟨c, by omega⟩, Or.inr fun z => by rw [hz, uc_apply, xx_n, zero_sub]⟩
  · obtain ⟨q, hq, rfl⟩ := EVMIL.q_ex hQ
    let E := LinearEquiv.ofBijective (uc n) hb
    let U : Fin n → MvPolynomial (Fin n) ℂ := fun l => ∑ i, C (uc n (Pi.single i 1) l) * X i
    have hU : ∀ z l, eval z (U l) = uc n z l := fun z l => by
      have : z = ∑ i, z i • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [this, map_sum, Finset.sum_apply]
      simp only [U, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hGr : ∀ z, ∀ p : MvPolynomial (Fin n) ℂ, eval z (MvPolynomial.aeval U p) = eval (uc n z) p := fun z p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, hU]
    let G : Fin n → MvPolynomial (Fin n) ℂ := fun l => MvPolynomial.aeval U (crass n l)
    have hG : ∀ z l, eval z (G l) = eval (uc n z) (crass n l) := fun z l => by
      exact hGr z _
    let θ : Fin n → MvPolynomial (Fin n) ℂ := fun i => ∑ l, C (E.symm (Pi.single l 1) i) * G l
    have hθ : ∀ z, uc n (fun i => eval z (θ i)) = fun l => eval (uc n z) (crass n l) := fun z => by
      have : (fun i => eval z (θ i)) = E.symm fun l => eval (uc n z) (crass n l) := by
        have h1 : (fun l => eval (uc n z) (crass n l)) = ∑ l, (eval (uc n z) (crass n l)) • (Pi.single l (1 : ℂ) : Fin n → ℂ) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [h1, map_sum]
        funext i
        simp only [θ, map_sum, map_mul, MvPolynomial.eval_C, hG, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [this]; exact E.apply_symm_apply _
    have hUh : ∀ l, (U l).IsHomogeneous 1 := fun l => MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (uc n (Pi.single i 1) l)).mul (MvPolynomial.isHomogeneous_X ℂ i)
    have hθh : ∀ i, (θ i).IsHomogeneous (2 / 2 * χ.order + 1) := fun i => MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => by
      have h1 := (crass_hom l).aeval U hUh
      have := (MvPolynomial.isHomogeneous_C (Fin n) (E.symm (Pi.single l 1) i)).mul h1
      rw [ho]; convert this using 1; omega
    -- the cube of each root divides
    have hd : ∀ b ∈ roots cs, NFEXP.lf (pr (CoxeterMatrix.A n) b) ^ (2 + 1) ∣ ∑ i, C (pr (CoxeterMatrix.A n) b (Pi.single i 1)) * θ i := fun b hb => by
      obtain ⟨a, c, ha, hc, hac, h⟩ := root_form cs hb
      have hz : ∀ z, pr (CoxeterMatrix.A n) b z = xx n a z - xx n c z := fun z => by rw [pr_Ph, h]
      let Y : ℕ → MvPolynomial (Fin n) ℂ := fun a => if h : a < n then X ⟨a, h⟩ else 0
      let g : ℕ → MvPolynomial (Fin n) ℂ := fun a => if h : a < n then crass n ⟨a, h⟩ else 0
      have hYg : (Y a - Y c) ^ 3 ∣ g a - g c := by
        by_cases a1 : a < n <;> by_cases c1 : c < n <;> simp only [Y, g, a1, c1, dif_pos, dif_neg, not_false_eq_true, sub_zero, zero_sub]
        · exact crass_sub _ _
        · exact ⟨_, rfl⟩
        · rw [dvd_neg, Odd.neg_pow (by decide), neg_dvd]; exact ⟨_, rfl⟩
        · simp
      have eY : ∀ a ≤ n, ∀ z, eval (uc n z) (Y a) = xx n a z := fun a ha z => by
        rcases ha.lt_or_eq with a1 | rfl
        · simp only [Y, a1, dif_pos, MvPolynomial.eval_X, uc_apply]
        · simp only [Y, lt_irrefl, dif_neg, not_false_eq_true, map_zero, xx_n]
      have eg : ∀ a ≤ n, ∀ z, eval (uc n z) (g a) = xx n a (fun i => eval z (θ i)) := fun a ha z => by
        rcases ha.lt_or_eq with a1 | rfl
        · rw [← uc_apply _ ⟨a, a1⟩, hθ]; simp only [g, a1, dif_pos]
        · simp only [g, lt_irrefl, dif_neg, not_false_eq_true, map_zero, xx_n]
      obtain ⟨r, hr⟩ := hYg
      refine ⟨MvPolynomial.aeval U r, MvPolynomial.funext fun z => ?_⟩
      have h1 := congrArg (eval (uc n z)) hr
      rw [map_sub, map_mul, map_pow, map_sub, eY a ha, eY c hc, eg a ha, eg c hc, ← hz, ← hz] at h1
      rw [map_mul, map_pow, NFEXP.eval_lf, hGr z, ← h1, map_sum, NFEXP.clm_sum (pr (CoxeterMatrix.A n) b)]
      exact Finset.sum_congr rfl fun i _ => by simp
    obtain ⟨c, hc⟩ := ((EvenMapRemarks.line hM (by norm_num) even_two hq hQ).2 θ).1 ⟨hθh, hd⟩
    have key : ∀ z l, eval (uc n z) (crass n l) = c * uc n (fun i => eval z (q i)) l := fun z l => by
      have h1 : (fun i => eval z (θ i)) = c • fun i => eval z (q i) := funext fun i => by rw [hc i]; simp
      rw [← congrFun (hθ z) l, h1, map_smul]; rfl
    have c0 : c ≠ 0 := by
      rintro rfl
      refine crass_ne (⟨0, hn⟩ : Fin n) (MvPolynomial.funext fun v => ?_)
      obtain ⟨z, rfl⟩ := hb.2 v
      rw [key, zero_mul, map_zero]
    refine ⟨c, c0, key, fun z hz => ?_⟩
    have h2 : uc n (fun i => eval z (q i)) ≠ 0 := fun h => hz (EvenMap.zero_only hM (by norm_num) even_two hq hQ fun i => congrFun ((injective_iff_map_eq_zero (uc n)).1 hb.1 _ h) i)
    have e : (fun l => eval (uc n z) (crass n l)) = c • uc n (fun i => eval z (q i)) := funext fun l => key z l
    exact ⟨by rw [e]; exact smul_ne_zero c0 h2, h2, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, e.symm⟩⟩
end MilnorFibres.CrassMap
end
