/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.OsignInsertDelete
public import Mathlib
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step60.StabFacAux
public import Library.ParkingComplex.Step47.HalfApi
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step59.Orb
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.ParkingComplex.Step52.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The trace of a rotation times a group element on the homology of the cluster parking complex

HAND PROOF. Let `h` be the Coxeter number and `n` the rank. The file proves (`rot_trace`, `conj86`): the trace of `R^k w` on the top reduced homology of the
cluster parking complex is `(-1)^n (-h-1)^d`, where `d` is the dimension of the eigenspace of `w` for `exp(2πik/(h+2))`. The hypothesis `NC` is the count of the
fixed parking functions.

(1) `transfer`, an algebra lemma. Let `R` be a `ℚ`-algebra with an augmentation whose kernel is nil, `α` an endomorphism and `F` a linear functional with `F(xy)
= F(y α(x))`. Let `Z` be fixed by `α`, of augmentation 1. Let `A_i` have augmentation 1 and `α(A_i) = A_(i+a)`, and let each product of `h` consecutive `A_i` be
the inverse of `Z`. `Z` has an `h`-th root `Y` that is a polynomial in `Z` (`exists_poly_root`). Put `E = Y^(-a)` and `D = A_0 ⋯ A_(a-1)`. The twisted power of
`D` of length `h` is `E^h`, and the element `C`, the sum over `i < h` of the twisted powers of `D` of length `i` times `E^(-i)`, has augmentation `h`, so it is
a unit. Then `D α(C) = C E`, which gives `F(D) = F(E)` (`twisted_trace_eq`). Now `F(E Y^k)` is a polynomial in `k`, by the binomial expansion in the nilpotent
element `Y - 1` (`exists_poly_choose`). For `k = a + h t` it is `(κ t + 1)^s`. So it is this for all `k`, and `k = 0` gives `F(D) = (1 - κ a / h)^s`.

(2) `abstract_sum` applies this to an algebra with a basis `[p]` indexed by an interval below the Coxeter element, with `[p][q] = [qp]` if the lengths add and 0
else. The kernel of the augmentation is nil because of the length. `Z` is the sum of all `[p]`, and `A_i` is the signed sum over the stable subsets of the slice
`T_i`. It is the inverse of the sum without signs, because the signed count of the stable subsets of a set that is not empty is 0. If each element has exactly
one rising factorization, the product of `h` consecutive `A_i` is `Z⁻¹` (`period_one`, `period_all`).

(3) In the Coxeter case the slice `T_i` is the set of the reflections in the roots of level `i`. The sign law for the form on the levels shows that a reflection
of lowest level below `v` occurs in each rising list for `v` (`Rising.mem`). So a rising factorization exists and is unique, by induction on the length
(`Rising.exists`, `Rising.unique`, `rising_family`).

(4) `park_sum` writes the parking count with `r t` factors as a sum over `t`-tuples of numbers of cosets. So the hypothesis of (1) on the values at `a + h t` is
the hypothesis `NC`, and `sector_sum` follows.

(5) A face that `R^k w` fixes is given by its part in the first sector of levels and one coset (`fixed_iff`, `orbit_count`, `sum_sectors`). The signs agree. The
trace formula for a finite complex turns the trace into the sum of (4). For general `k`, `exists_mult` replaces the element by a power prime to its order, for
which the rotation is by one sector; the fixed faces and the dimension of the eigenspace do not change.

`conj86_all` gives the same formula for each root of unity of the same order; for this it has the additional hypothesis `GAL`.

FIDELITY. `conj86` and `conj86_all` state the formula that their own comments quote as a conjecture of the source, for the complex with parameter 1.
DIFFERENCES: the Lean statements are conditional. The count of the fixed parking functions is the named hypothesis `NC`, and `conj86_all` has the hypothesis
`GAL` also; neither is proved here. The homology is the reduced rational homology in the top degree. The other declarations are support and state no printed
result.
-/

namespace Conj86

open Finset Polynomial

section Alg

variable {R : Type*} [Ring R]

/-- `x * α x * ... * α^(n-1) x`. -/
def cyc (α : R →+* R) (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => x * α (cyc α x n)

/-- `A i * A (i+1) * ... * A (i+n-1)`. -/
def seg (A : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | i, n + 1 => A i * seg A (i + 1) n

lemma seg_add (A : ℕ → R) (m n i : ℕ) : seg A i (m + n) = seg A i m * seg A (i + m) n := by
  induction m generalizing i with
  | zero => simp [seg]
  | succ m ih =>
    rw [Nat.succ_add, seg, seg, ih, mul_assoc]
    congr 3; omega

lemma map_seg (α : R →+* R) (A : ℕ → R) (a : ℕ) (hA : ∀ i, α (A i) = A (i + a)) (n i : ℕ) :
    α (seg A i n) = seg A (i + a) n := by
  induction n generalizing i with
  | zero => simp [seg]
  | succ n ih => rw [seg, seg, map_mul, hA, ih]; congr 2; omega

lemma cyc_seg (α : R →+* R) (A : ℕ → R) (a : ℕ) (hA : ∀ i, α (A i) = A (i + a)) (n : ℕ) :
    cyc α (seg A 0 a) n = seg A 0 (a * n) := by
  induction n with
  | zero => simp [seg, cyc]
  | succ n ih =>
    rw [cyc, ih, map_seg α A a hA, Nat.mul_succ, Nat.add_comm (a * n) a, seg_add]

lemma seg_periods (A : ℕ → R) (h : ℕ) (U : R) (hU : ∀ i, seg A i h = U) (n i : ℕ) :
    seg A i (h * n) = U ^ n := by
  induction n generalizing i with
  | zero => simp [seg]
  | succ n ih => rw [Nat.mul_succ, Nat.add_comm, seg_add, hU, ih, pow_succ']

theorem twisted_trace_eq {M : Type*} [AddCommMonoid M] (α : R →+* R) (F : R →+ M)
    (hF : ∀ x y, F (x * y) = F (y * α x)) (D : R) (E : Rˣ) (hE : α (E : R) = E) (h : ℕ)
    (hcyc : cyc α D h = (E : R) ^ h)
    (hC : IsUnit (∑ i ∈ range h, cyc α D i * ((E⁻¹ : Rˣ) : R) ^ i)) : F D = F E := by
  obtain ⟨C, hC⟩ := hC
  have hEi : α ((E⁻¹ : Rˣ) : R) = ((E⁻¹ : Rˣ) : R) := by
    have h2 : (E : R) * α ((E⁻¹ : Rˣ) : R) = 1 := by
      conv_lhs => rw [← hE]
      rw [← map_mul]; simp
    calc α ((E⁻¹ : Rˣ) : R) = ((E⁻¹ : Rˣ) : R) * ((E : R) * α ((E⁻¹ : Rˣ) : R)) := by simp
      _ = _ := by rw [h2, mul_one]
  have hDC : D * α C = C * E := by
    rw [hC, map_sum, Finset.mul_sum, Finset.sum_mul]
    have e1 : ∀ i, D * α (cyc α D i * ((E⁻¹ : Rˣ) : R) ^ i) = cyc α D (i + 1) * ((E⁻¹ : Rˣ) : R) ^ (i + 1) * E := by
      intro i
      rw [map_mul, map_pow, hEi, cyc, pow_succ]
      simp [mul_assoc]
    simp only [e1]
    have e2 := Finset.sum_range_succ (fun i => cyc α D i * ((E⁻¹ : Rˣ) : R) ^ i * (E : R)) h
    have e3 := Finset.sum_range_succ' (fun i => cyc α D i * ((E⁻¹ : Rˣ) : R) ^ i * (E : R)) h
    have e4 : cyc α D h * ((E⁻¹ : Rˣ) : R) ^ h * (E : R) = cyc α D 0 * ((E⁻¹ : Rˣ) : R) ^ 0 * (E : R) := by
      rw [hcyc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv]; simp [cyc]
    rw [e2, e4] at e3
    exact (add_right_cancel e3).symm
  have hα : α C * α ((C⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul]; simp
  have hα' : α ((C⁻¹ : Rˣ) : R) * α C = 1 := by rw [← map_mul]; simp
  have hD : D = C * (E * α ((C⁻¹ : Rˣ) : R)) := by
    rw [← mul_assoc, ← hDC, mul_assoc, hα, mul_one]
  rw [hD, hF, mul_assoc, hα', mul_one]

end Alg

/-- A polynomial `h`-th root of `X` modulo `(X-1)^K`. -/
lemma exists_poly_root (h : ℕ) (hh : 0 < h) (K : ℕ) :
    ∃ p : ℚ[X], p.eval 1 = 1 ∧ (X - C 1) ^ (K + 1) ∣ p ^ h - X := by
  induction K with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    rw [zero_add, pow_one, dvd_iff_isRoot]; simp
  | succ K ih =>
    obtain ⟨p, hp, q, hq⟩ := ih
    set Y : ℚ[X] := (X - C 1) ^ (K + 1) with hY
    have hh' : (h : ℚ) ≠ 0 := by positivity
    refine ⟨p + C (-(q.eval 1) / h) * Y, ?_, ?_⟩
    · simp [hY, hp]
    · obtain ⟨k, hk⟩ := Polynomial.powAddExpansion p (C (-(q.eval 1) / h) * Y) h
      have hdiv : (X - C 1) ∣ q + (h : ℚ[X]) * p ^ (h - 1) * C (-(q.eval 1) / h) := by
        rw [dvd_iff_isRoot]; simp [hp]; field_simp; simp
      obtain ⟨m, hm⟩ := hdiv
      have hYY : Y ^ 2 = (X - C 1) ^ (K + 2) * (X - C 1) ^ K := by rw [hY]; ring
      refine ⟨m + k * C (-(q.eval 1) / h) ^ 2 * (X - C 1) ^ K, ?_⟩
      rw [hk]
      have : p ^ h = X + Y * q := by rw [← hq]; ring
      rw [this, mul_pow, hYY]
      have e : (X - C 1) ^ (K + 1 + 1) = Y * (X - C 1) := by rw [hY]; ring
      rw [e]
      linear_combination Y * hm

/-- `k ↦ ∑_{i<K} (k choose i) c_i` is a polynomial function. -/
lemma exists_poly_choose (c : ℕ → ℚ) (K : ℕ) :
    ∃ p : ℚ[X], ∀ k : ℕ, p.eval (k : ℚ) = ∑ i ∈ range K, (k.choose i : ℚ) * c i := by
  refine ⟨∑ i ∈ range K, C (c i / (i.factorial : ℚ)) * descPochhammer ℚ i, fun k => ?_⟩
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (i.factorial : ℚ) ≠ 0 := by positivity
  push_cast; field_simp

section Main

variable {R : Type*} [Ring R] [Algebra ℚ R]

lemma isUnit_of_aug (ε : R →ₐ[ℚ] ℚ) (hnil : ∀ x, ε x = 0 → IsNilpotent x) (x : R) (hx : ε x ≠ 0) : IsUnit x := by
  have h1 : IsNilpotent (x - algebraMap ℚ R (ε x)) := hnil _ (by simp)
  have h2 : IsUnit (algebraMap ℚ R (ε x)) := (IsUnit.mk0 _ hx).map _
  have := h1.isUnit_add_left_of_commute h2 (Algebra.commutes _ _).symm
  simpa using this

/-- **The transfer theorem (algebra core).** `R` is a `ℚ`-algebra with an augmentation `ε` whose kernel is nil, `F` a linear
functional that is a trace twisted by the endomorphism `α`.  `Z` is fixed by `α` and `A 0, A 1, ...` are elements with
`α (A i) = A (i+a)` for which each product of `h` consecutive terms is inverse to `Z`.  If `F (Z^t) = (κ t + 1)^s` for each `t ≥ 1`,
then `F (A 0 * ... * A (a-1)) = (1 - κ a / h)^s`. -/
theorem transfer (ε : R →ₐ[ℚ] ℚ) (hnil : ∀ x, ε x = 0 → IsNilpotent x)
    (α : R →+* R) (F : R →ₗ[ℚ] ℚ) (hF : ∀ x y, F (x * y) = F (y * α x))
    (Z : R) (hZα : α Z = Z) (hZ1 : ε Z = 1) (h a : ℕ) (hh : 0 < h)
    (A : ℕ → R) (hA1 : ∀ i, ε (A i) = 1) (hAα : ∀ i, α (A i) = A (i + a))
    (hper : ∀ i, seg A i h * Z = 1)
    (κ : ℚ) (s : ℕ) (hNC : ∀ t : ℕ, 1 ≤ t → F (Z ^ t) = (κ * t + 1) ^ s) :
    F (seg A 0 a) = (1 - κ * a / h) ^ s := by
  obtain ⟨K, hK⟩ := hnil (Z - 1) (by simp [hZ1])
  obtain ⟨p, hp1, hpd⟩ := exists_poly_root h hh K
  have hK' : (Z - 1) ^ (K + 1) = 0 := by rw [pow_succ, hK, zero_mul]
  set Y : R := aeval Z p with hYdef
  have hYh : Y ^ h = Z := by
    obtain ⟨q, hq⟩ := hpd
    have := congrArg (aeval Z) hq
    simp only [map_sub, map_pow, map_mul, aeval_X, map_one, hK', zero_mul] at this
    exact sub_eq_zero.mp this
  have hYε : ε Y = 1 := by
    have : ε Y = (aeval (ε Z) p : ℚ) := by rw [hYdef, ← Polynomial.aeval_algHom_apply]
    rw [this, hZ1]; simpa [Polynomial.aeval_def] using hp1
  have hαY : α Y = Y := by
    have hq : ∀ q : ℚ, α (algebraMap ℚ R q) = algebraMap ℚ R q := fun q => by
      simpa using RingHom.congr_fun (Subsingleton.elim (α.comp (algebraMap ℚ R)) (algebraMap ℚ R)) q
    rw [hYdef, aeval_eq_sum_range, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hq, map_pow, hZα]
  obtain ⟨y, hy⟩ := isUnit_of_aug ε hnil Y (by rw [hYε]; exact one_ne_zero)
  set E : Rˣ := (y⁻¹) ^ a with hE
  have hyi : α ((y⁻¹ : Rˣ) : R) = ((y⁻¹ : Rˣ) : R) := by
    have h2 : (y : R) * α ((y⁻¹ : Rˣ) : R) = 1 := by
      have : (y : R) = α y := by rw [hy, hαY]
      conv_lhs => rw [this]
      rw [← map_mul]; simp
    calc α ((y⁻¹ : Rˣ) : R) = ((y⁻¹ : Rˣ) : R) * ((y : R) * α ((y⁻¹ : Rˣ) : R)) := by simp
      _ = _ := by rw [h2, mul_one]
  have hEα : α (E : R) = E := by rw [hE, Units.val_pow_eq_pow_val, map_pow, hyi]
  have hyh : ((y ^ h : Rˣ) : R) = Z := by rw [Units.val_pow_eq_pow_val, hy, hYh]
  have hU : ∀ i, seg A i h = (((y ^ h)⁻¹ : Rˣ) : R) := fun i => by
    have := hper i
    rw [← hyh] at this
    calc seg A i h = seg A i h * ((y ^ h : Rˣ) : R) * (((y ^ h)⁻¹ : Rˣ) : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [this, one_mul]
  have hcyc : cyc α (seg A 0 a) h = (E : R) ^ h := by
    rw [cyc_seg α A a hAα, Nat.mul_comm, seg_periods A h _ hU, hE, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
    congr 1; rw [← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hεseg : ∀ n i, ε (seg A i n) = 1 := by
    intro n; induction n with
    | zero => intro i; simp [seg]
    | succ n ih => intro i; rw [seg, map_mul, hA1, ih, mul_one]
  have hyε : ε ((y⁻¹ : Rˣ) : R) = 1 := by
    have : ε (y : R) * ε ((y⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul]; simp
    rwa [hy, hYε, one_mul] at this
  have hC : IsUnit (∑ i ∈ range h, cyc α (seg A 0 a) i * ((E⁻¹ : Rˣ) : R) ^ i) := by
    apply isUnit_of_aug ε hnil
    have hEi : ε ((E⁻¹ : Rˣ) : R) = 1 := by
      have h1 : ε (E : R) = 1 := by rw [hE, Units.val_pow_eq_pow_val, map_pow, hyε, one_pow]
      have : ε (E : R) * ε ((E⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul]; simp
      rwa [h1, one_mul] at this
    rw [map_sum, sum_congr rfl (g := fun _ => (1 : ℚ)) (fun i _ => by
      rw [map_mul, map_pow, hEi, cyc_seg α A a hAα, hεseg]; simp)]
    simp; omega
  have hFD : F (seg A 0 a) = F (E : R) :=
    twisted_trace_eq α F.toAddMonoidHom hF _ E hEα h hcyc hC
  rw [hFD]
  obtain ⟨N, hN⟩ := hnil (Y - 1) (by simp [hYε])
  obtain ⟨P, hP⟩ := exists_poly_choose (fun i => F ((E : R) * (Y - 1) ^ i)) N
  have hPk : ∀ k : ℕ, P.eval (k : ℚ) = F ((E : R) * Y ^ k) := by
    intro k
    rw [hP]
    have : Y ^ k = ∑ i ∈ range N, (k.choose i : ℚ) • (Y - 1) ^ i := by
      have e : Y ^ k = ∑ i ∈ range (k + 1), (k.choose i : ℚ) • (Y - 1) ^ i := by
        conv_lhs => rw [show Y = (Y - 1) + 1 by abel, (Commute.one_right (Y - 1)).add_pow]
        refine sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
      rw [e]
      rcases le_total N (k + 1) with hl | hl
      · symm; apply sum_subset (range_mono hl)
        intro i _ hi
        have : N ≤ i := by simpa using hi
        rw [pow_eq_zero_of_le this hN, smul_zero]
      · apply sum_subset (range_mono hl)
        intro i _ hi
        have : k < i := by simpa using hi
        rw [Nat.choose_eq_zero_of_lt this]; simp
    rw [this, Finset.mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  set Q : ℚ[X] := (C (κ / h) * (X - C (a : ℚ)) + 1) ^ s with hQ
  have hh' : (h : ℚ) ≠ 0 := by positivity
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun t : ℕ => ((a + h * (t + 1) : ℕ) : ℚ))
    · intro t u htu
      have : a + h * (t + 1) = a + h * (u + 1) := by
        have h0 : ((a + h * (t + 1) : ℕ) : ℚ) = ((a + h * (u + 1) : ℕ) : ℚ) := htu
        exact_mod_cast h0
      have h3 : h * (t + 1) = h * (u + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hh h3
      omega
    · intro t
      show P.eval _ = Q.eval _
      rw [hPk, pow_add, ← mul_assoc]
      have : (E : R) * Y ^ a = 1 := by
        rw [hE, ← hy, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow]; simp
      rw [this, one_mul, pow_mul, hYh, hNC _ (by omega), hQ]
      simp only [eval_pow, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one]
      congr 1; push_cast; field_simp; ring
  have := hPk 0
  rw [pow_zero, mul_one, hPQ, hQ] at this
  rw [← this]
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one]
  congr 1; push_cast; field_simp; ring

end Main

end Conj86

namespace Conj86

open Finset

variable {G : Type*} [Group G]

/-- `qprod g k p = α^(k-1) p * ... * α p * p` with `α y = g * y * g⁻¹`. -/
def qprod (g : G) : ℕ → G → G
  | 0, _ => 1
  | k + 1, p => (g ^ k * p * (g ^ k)⁻¹) * qprod g k p

/-- Moving the factor `Q` across the cut (Lemma 4, the product identity). -/
lemma qprod_shift (g P Q : G) (k : ℕ) :
    qprod g k (g * Q * g⁻¹ * P) = (g ^ k * Q * (g ^ k)⁻¹) * qprod g k (P * Q) * Q⁻¹ := by
  induction k with
  | zero => simp [qprod]
  | succ k ih =>
    rw [qprod, ih, qprod, pow_succ]
    group

lemma qprod_wrap (g c P Q : G) (r : ℕ) (hw : g ^ r * Q * (g ^ r)⁻¹ = c * Q * c⁻¹) :
    qprod g r (g * Q * g⁻¹ * P) = (c * Q * c⁻¹) * qprod g r (P * Q) * Q⁻¹ := by
  rw [qprod_shift, hw]

/-- The Kreweras part is conjugated by `Q`. -/
lemma kreweras_conj (g c P Q : G) (r : ℕ) (hw : g ^ r * Q * (g ^ r)⁻¹ = c * Q * c⁻¹) :
    (qprod g r (g * Q * g⁻¹ * P))⁻¹ * c = Q * ((qprod g r (P * Q))⁻¹ * c) * Q⁻¹ := by
  rw [qprod_wrap g c P Q r hw]; group

/-- The coset multiplier `B⁻¹ = g⁻¹ * p` is conjugated by `Q`. -/
lemma mult_conj (g P Q : G) : g⁻¹ * (g * Q * g⁻¹ * P) = Q * (g⁻¹ * (P * Q)) * Q⁻¹ := by group

section Count

variable [Fintype G]

open Classical in
/-- Number of `u` with `u⁻¹ w u ∈ W(x) * Bi` (this is `|W(x)|` times the number of fixed cosets). -/
noncomputable def fixCount (Par : G → Subgroup G) (w x Bi : G) : ℕ :=
  (univ.filter fun u : G => u⁻¹ * w * u * Bi⁻¹ ∈ Par x).card

lemma fixCount_conj (Par : G → Subgroup G)
    (hPar : ∀ Q x y, y ∈ Par x ↔ Q * y * Q⁻¹ ∈ Par (Q * x * Q⁻¹)) (w x Bi Q : G) :
    fixCount Par w (Q * x * Q⁻¹) (Q * Bi * Q⁻¹) = fixCount Par w x Bi := by
  classical
  unfold fixCount
  refine Finset.card_bij (fun u _ => u * Q) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [hPar Q]
    convert hu using 1; group
  · intro a _ b _ h; simpa using h
  · intro u hu
    refine ⟨u * Q⁻¹, ?_, by group⟩
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [hPar Q] at hu
    convert hu using 1; group

/-- **Lemma 4, count part.** -/
theorem twisted_count (Par : G → Subgroup G)
    (hPar : ∀ Q x y, y ∈ Par x ↔ Q * y * Q⁻¹ ∈ Par (Q * x * Q⁻¹)) (w g c P Q : G) (r : ℕ)
    (hw : g ^ r * Q * (g ^ r)⁻¹ = c * Q * c⁻¹) :
    fixCount Par w ((qprod g r (g * Q * g⁻¹ * P))⁻¹ * c) (g⁻¹ * (g * Q * g⁻¹ * P)) =
      fixCount Par w ((qprod g r (P * Q))⁻¹ * c) (g⁻¹ * (P * Q)) := by
  rw [kreweras_conj g c P Q r hw, mult_conj, fixCount_conj Par hPar]

end Count

section Length

variable (ℓ : G → ℕ) (hconj : ∀ g x, ℓ (g * x * g⁻¹) = ℓ x) (htri : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hone : ℓ 1 = 0)

include hconj htri hone

lemma qprod_len (g p : G) (k : ℕ) : ℓ (qprod g k p) ≤ k * ℓ p := by
  induction k with
  | zero =>
    simp [qprod, hone]
  | succ k ih =>
    rw [qprod]
    have := htri (g ^ k * p * (g ^ k)⁻¹) (qprod g k p)
    rw [hconj] at this
    nlinarith

/-- **Lemma 4, the length condition.** For `r ≥ 1` the two conditions "the product `P Q` is reduced and `p = P Q` passes the
face test" and "`l(x) + r (l P + l Q) = n`" are equivalent; the second is unchanged when `x` is conjugated. -/
lemma cond_iff (c : G) (n r : ℕ) (hr : 0 < r) (hc : ℓ c = n) (g P Q : G) :
    (ℓ (P * Q) = ℓ P + ℓ Q ∧ ℓ (qprod g r (P * Q)) = r * ℓ (P * Q) ∧
        ℓ (qprod g r (P * Q)) + ℓ ((qprod g r (P * Q))⁻¹ * c) = n) ↔
      ℓ ((qprod g r (P * Q))⁻¹ * c) + r * (ℓ P + ℓ Q) = n := by
  set q := qprod g r (P * Q)
  have h1 : ℓ q ≤ r * ℓ (P * Q) := qprod_len ℓ hconj htri hone g (P * Q) r
  have h2 : ℓ (P * Q) ≤ ℓ P + ℓ Q := htri P Q
  have h3 : n ≤ ℓ q + ℓ (q⁻¹ * c) := by
    rw [← hc]; simpa using htri q (q⁻¹ * c)
  constructor
  · rintro ⟨e1, e2, e3⟩; rw [← e1]; omega
  · intro h
    have h4 : r * ℓ (P * Q) ≤ r * (ℓ P + ℓ Q) := Nat.mul_le_mul_left r h2
    have h5 : r * (ℓ P + ℓ Q) ≤ r * ℓ (P * Q) := by omega
    have h6 : ℓ P + ℓ Q ≤ ℓ (P * Q) := Nat.le_of_mul_le_mul_left h5 hr
    refine ⟨by omega, by nlinarith, by nlinarith⟩

lemma cond_twist (c : G) (n r : ℕ) (hr : 0 < r) (hc : ℓ c = n) (g P Q : G)
    (hw : g ^ r * Q * (g ^ r)⁻¹ = c * Q * c⁻¹) :
    (ℓ (P * Q) = ℓ P + ℓ Q ∧ ℓ (qprod g r (P * Q)) = r * ℓ (P * Q) ∧
        ℓ (qprod g r (P * Q)) + ℓ ((qprod g r (P * Q))⁻¹ * c) = n) ↔
    (ℓ (g * Q * g⁻¹ * P) = ℓ (g * Q * g⁻¹) + ℓ P ∧
        ℓ (qprod g r (g * Q * g⁻¹ * P)) = r * ℓ (g * Q * g⁻¹ * P) ∧
        ℓ (qprod g r (g * Q * g⁻¹ * P)) + ℓ ((qprod g r (g * Q * g⁻¹ * P))⁻¹ * c) = n) := by
  rw [cond_iff ℓ hconj htri hone c n r hr hc g P Q, cond_iff ℓ hconj htri hone c n r hr hc g (g * Q * g⁻¹) P,
    kreweras_conj g c P Q r hw, hconj, hconj]
  constructor <;> intro h <;> linarith

end Length

end Conj86

namespace RT

open Finset Conj86

open scoped Classical

/-- A length on a group with a set `P` of elements closed under reduced left and right factors. -/
structure Dat (G : Type) [Group G] where
  l : G → ℕ
  P : G → Prop
  l_one : l 1 = 0
  l_zero : ∀ x, l x = 0 → x = 1
  tri : ∀ x y, l (x * y) ≤ l x + l y
  P_one : P 1
  clR : ∀ p v, P v → P p → l p + l (v * p⁻¹) = l v → P (v * p⁻¹)
  clL : ∀ p v, P v → P p → l p + l (p⁻¹ * v) = l v → P (p⁻¹ * v)

variable {G : Type} [Group G] [Fintype G]

/-- functions on `G` with support in `P` -/
def supp (D : Dat G) : Submodule ℚ (G → ℚ) where
  carrier := {f | ∀ v, ¬ D.P v → f v = 0}
  add_mem' := fun ha hb v hv => by simp [ha v hv, hb v hv]
  zero_mem' := fun v _ => rfl
  smul_mem' := fun c f hf v hv => by simp [hf v hv]

/-- The interval algebra: basis `[p]`, `p ∈ P`; the product of `[p]` and `[q]` is `[q p]` if the lengths add and `0` if not. -/
def Alg (D : Dat G) : Type := supp D

noncomputable instance (D : Dat G) : AddCommGroup (Alg D) := inferInstanceAs (AddCommGroup (supp D))

noncomputable instance (D : Dat G) : Module ℚ (Alg D) := inferInstanceAs (Module ℚ (supp D))

variable {D : Dat G}

/-- coefficient of `[v]` -/
def Alg.co (x : Alg D) (v : G) : ℚ := x.1 v

/-- constructor -/
def Alg.mk (f : G → ℚ) (h : ∀ v, ¬ D.P v → f v = 0) : Alg D := ⟨f, h⟩

@[simp] theorem co_mk (f : G → ℚ) (h : ∀ v, ¬ D.P v → f v = 0) (v : G) : (Alg.mk (D := D) f h).co v = f v := rfl

theorem co_supp (x : Alg D) {v : G} (hv : ¬ D.P v) : x.co v = 0 := x.2 v hv

theorem Alg.ext' {x y : Alg D} (h : ∀ v, x.co v = y.co v) : x = y := Subtype.ext (funext h)

@[simp] theorem co_add (x y : Alg D) (v : G) : (x + y).co v = x.co v + y.co v := rfl

@[simp] theorem co_zero (v : G) : (0 : Alg D).co v = 0 := rfl

@[simp] theorem co_smul (c : ℚ) (x : Alg D) (v : G) : (c • x).co v = c * x.co v := rfl

noncomputable instance : Mul (Alg D) :=
  ⟨fun x y => ⟨fun v => ∑ p, if D.P v ∧ D.l p + D.l (v * p⁻¹) = D.l v then x.co p * y.co (v * p⁻¹) else 0,
    fun v hv => Finset.sum_eq_zero fun p _ => if_neg fun h => hv h.1⟩⟩

theorem co_mul (x y : Alg D) (v : G) :
    (x * y).co v = ∑ p, if D.P v ∧ D.l p + D.l (v * p⁻¹) = D.l v then x.co p * y.co (v * p⁻¹) else 0 := rfl

noncomputable instance : One (Alg D) :=
  ⟨Alg.mk (fun v => if v = 1 then 1 else 0) fun v hv => if_neg fun h => hv (by rw [h]; exact D.P_one)⟩

theorem co_one (v : G) : (1 : Alg D).co v = if v = 1 then 1 else 0 := rfl

theorem alg_assoc (x y z : Alg D) : x * y * z = x * (y * z) := by
  apply Alg.ext'
  intro v
  rw [co_mul, co_mul]
  have e1 : ∀ p, (if D.P v ∧ D.l p + D.l (v * p⁻¹) = D.l v then (x * y).co p * z.co (v * p⁻¹) else 0) =
      ∑ q, if (D.P v ∧ D.l p + D.l (v * p⁻¹) = D.l v) ∧ (D.P p ∧ D.l q + D.l (p * q⁻¹) = D.l p) then
        x.co q * y.co (p * q⁻¹) * z.co (v * p⁻¹) else 0 := by
    intro p
    split_ifs with h
    · rw [co_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h' : D.P p ∧ D.l q + D.l (p * q⁻¹) = D.l p
      · rw [if_pos h', if_pos ⟨h, h'⟩]
      · rw [if_neg h', if_neg fun h2 => h' h2.2, zero_mul]
    · symm; exact Finset.sum_eq_zero fun q _ => if_neg fun h2 => h h2.1
  have e2 : ∀ q, (if D.P v ∧ D.l q + D.l (v * q⁻¹) = D.l v then x.co q * (y * z).co (v * q⁻¹) else 0) =
      ∑ s, if (D.P v ∧ D.l q + D.l (v * q⁻¹) = D.l v) ∧ (D.P (v * q⁻¹) ∧ D.l s + D.l (v * q⁻¹ * s⁻¹) = D.l (v * q⁻¹)) then
        x.co q * y.co s * z.co (v * q⁻¹ * s⁻¹) else 0 := by
    intro q
    split_ifs with h
    · rw [co_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h' : D.P (v * q⁻¹) ∧ D.l s + D.l (v * q⁻¹ * s⁻¹) = D.l (v * q⁻¹)
      · rw [if_pos h', if_pos ⟨h, h'⟩, ← mul_assoc]
      · rw [if_neg h', if_neg fun h2 => h' h2.2, mul_zero]
    · symm; exact Finset.sum_eq_zero fun q _ => if_neg fun h2 => h h2.1
  rw [Finset.sum_congr rfl fun p _ => e1 p, Finset.sum_congr rfl fun q _ => e2 q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight q)]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (if (D.P v ∧ D.l (s * q) + D.l (v * (s * q)⁻¹) = D.l v) ∧ D.P (s * q) ∧ D.l q + D.l (s * q * q⁻¹) = D.l (s * q) then
      x.co q * y.co (s * q * q⁻¹) * z.co (v * (s * q)⁻¹) else 0) = _
  have g1 : s * q * q⁻¹ = s := by group
  have g2 : v * (s * q)⁻¹ = v * q⁻¹ * s⁻¹ := by group
  simp only [g1, g2]
  by_cases hq : D.P q
  swap
  · rw [co_supp x hq]; simp
  by_cases hs : D.P s
  swap
  · rw [co_supp y hs]; simp
  by_cases hr : D.P (v * q⁻¹ * s⁻¹)
  swap
  · rw [co_supp z hr]; simp
  have t1 := D.tri s q
  have t2 := D.tri (v * q⁻¹ * s⁻¹) s
  have t3 := D.tri (v * q⁻¹) q
  have t4 := D.tri (v * q⁻¹ * s⁻¹) (s * q)
  rw [show v * q⁻¹ * s⁻¹ * s = v * q⁻¹ by group] at t2
  rw [show v * q⁻¹ * q = v by group] at t3
  rw [show v * q⁻¹ * s⁻¹ * (s * q) = v by group] at t4
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h5 : D.l q + D.l (v * q⁻¹) = D.l v := by omega
    exact ⟨⟨h1, h5⟩, D.clR _ _ h1 hq h5, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h5 : D.l (v * q⁻¹ * s⁻¹) + D.l (s * q) = D.l v := by omega
    have h6 := D.clL _ _ h1 hr (by rw [show (v * q⁻¹ * s⁻¹)⁻¹ * v = s * q by group]; exact h5)
    rw [show (v * q⁻¹ * s⁻¹)⁻¹ * v = s * q by group] at h6
    exact ⟨⟨h1, by omega⟩, h6, by omega⟩

theorem alg_one_mul (x : Alg D) : 1 * x = x := by
  apply Alg.ext'; intro v
  rw [co_mul, Finset.sum_eq_single 1]
  · by_cases h : D.P v
    · rw [if_pos ⟨h, by simp [D.l_one]⟩, co_one]; simp
    · rw [if_neg fun h' => h h'.1, co_supp x h]
  · intro p _ hp; rw [co_one, if_neg hp]; simp
  · intro h; exact absurd (mem_univ _) h

theorem alg_mul_one (x : Alg D) : x * 1 = x := by
  apply Alg.ext'; intro v
  rw [co_mul, Finset.sum_eq_single v]
  · by_cases h : D.P v
    · rw [if_pos ⟨h, by simp [D.l_one]⟩, co_one]; simp
    · rw [if_neg fun h' => h h'.1, co_supp x h]
  · intro p _ hp
    have h1 : ¬ v * p⁻¹ = 1 := fun h => hp (mul_inv_eq_one.mp h).symm
    rw [co_one, if_neg h1]; simp
  · intro h; exact absurd (mem_univ _) h

noncomputable instance : Ring (Alg D) :=
  { (inferInstance : AddCommGroup (Alg D)) with
    mul := (· * ·)
    one := 1
    mul_assoc := alg_assoc
    one_mul := alg_one_mul
    mul_one := alg_mul_one
    zero_mul := fun x => Alg.ext' fun v => by
      change ((0 : Alg D) * x).co v = 0
      rw [co_mul]; exact Finset.sum_eq_zero fun p _ => by simp
    mul_zero := fun x => Alg.ext' fun v => by
      change (x * (0 : Alg D)).co v = 0
      rw [co_mul]; exact Finset.sum_eq_zero fun p _ => by simp
    left_distrib := fun x y z => Alg.ext' fun v => by
      change (x * (y + z)).co v = (x * y + x * z).co v
      rw [co_add, co_mul, co_mul, co_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [mul_add]
    right_distrib := fun x y z => Alg.ext' fun v => by
      change ((x + y) * z).co v = (x * z + y * z).co v
      rw [co_add, co_mul, co_mul, co_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [add_mul] }

noncomputable instance : Algebra ℚ (Alg D) :=
  Algebra.ofModule
    (fun c x y => Alg.ext' fun v => by
      rw [co_smul, co_mul, co_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [mul_assoc])
    (fun c x y => Alg.ext' fun v => by
      rw [co_smul, co_mul, co_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [mul_left_comm])

/-- the basis element `[p]` (zero if `p` is not in `P`) -/
noncomputable def e (D : Dat G) (p : G) : Alg D :=
  Alg.mk (fun v => if v = p ∧ D.P p then 1 else 0) fun v hv => if_neg fun h => hv (by rw [h.1]; exact h.2)

theorem co_e (p v : G) : (e D p).co v = if v = p ∧ D.P p then 1 else 0 := rfl

theorem e_zero {p : G} (h : ¬ D.P p) : e D p = 0 := Alg.ext' fun v => by rw [co_e, if_neg fun h' => h h'.2]; rfl

theorem e_one : e D 1 = 1 := Alg.ext' fun v => by rw [co_e, co_one]; simp [D.P_one]

theorem e_mul (p q : G) :
    e D p * e D q = if D.P p ∧ D.P q ∧ D.l p + D.l q = D.l (q * p) then e D (q * p) else 0 := by
  apply Alg.ext'; intro v
  rw [co_mul, Finset.sum_eq_single p]
  · rw [co_e, co_e]
    by_cases hv : v = q * p
    · subst hv
      rw [show q * p * p⁻¹ = q by group]
      by_cases h1 : D.P p <;> by_cases h2 : D.P q <;> by_cases h3 : D.l p + D.l q = D.l (q * p) <;>
        by_cases h4 : D.P (q * p) <;> simp [h1, h2, h3, h4, co_e]
    · have h1 : ¬ v * p⁻¹ = q := fun h => hv (by rw [← h]; group)
      have : (if D.P p ∧ D.P q ∧ D.l p + D.l q = D.l (q * p) then e D (q * p) else 0 : Alg D).co v = 0 := by
        split_ifs
        · rw [co_e, if_neg fun h => hv h.1]
        · rfl
      rw [this]; simp [h1]
  · intro x _ hx
    have h1 : (e D p).co x = 0 := by rw [co_e, if_neg fun h => hx h.1]
    rw [h1]; simp
  · intro h; exact absurd (mem_univ _) h

theorem co_sum {ι : Type*} (s : Finset ι) (f : ι → Alg D) (v : G) : (∑ i ∈ s, f i).co v = ∑ i ∈ s, (f i).co v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, co_add, ih]

theorem eq_sum_e (x : Alg D) : x = ∑ p, x.co p • e D p := by
  apply Alg.ext'; intro v
  rw [co_sum, Finset.sum_eq_single v]
  · rw [co_smul, co_e]
    by_cases h : D.P v
    · simp [h]
    · simp [co_supp x h]
  · intro p _ hp; rw [co_smul, co_e, if_neg fun h => hp h.1.symm, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- the augmentation: the coefficient of `[1]` -/
noncomputable def aug (D : Dat G) : Alg D →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap
    { toFun := fun x => x.co 1, map_add' := fun x y => rfl, map_smul' := fun c x => rfl }
    (by change (1 : Alg D).co 1 = 1; rw [co_one, if_pos rfl])
    (by
      intro x y
      change (x * y).co 1 = x.co 1 * y.co 1
      rw [co_mul, Finset.sum_eq_single 1]
      · rw [if_pos ⟨D.P_one, by simp [D.l_one]⟩]; simp
      · intro p _ hp
        rw [if_neg]
        rintro ⟨_, h⟩
        rw [D.l_one] at h
        exact hp (D.l_zero p (by omega))
      · intro h; exact absurd (mem_univ _) h)

theorem aug_apply (x : Alg D) : aug D x = x.co 1 := rfl

theorem aug_nil (x : Alg D) (hx : aug D x = 0) : IsNilpotent x := by
  have key : ∀ m v, D.l v < m → (x ^ m).co v = 0 := by
    intro m
    induction m with
    | zero => intro v h; omega
    | succ m ih =>
      intro v h
      rw [pow_succ', co_mul]
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with h'
      · by_cases hp : D.l p = 0
        · rw [D.l_zero p hp]; rw [aug_apply] at hx; rw [hx, zero_mul]
        · rw [ih _ (by omega), mul_zero]
      · rfl
  refine ⟨(∑ v, D.l v) + 1, Alg.ext' fun v => key _ v ?_⟩
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f := D.l) (fun _ _ => Nat.zero_le _) (mem_univ v))

/-- conjugation by `a` -/
noncomputable def conjA (D : Dat G) (a : G) (hl : ∀ x, D.l (a⁻¹ * x * a) = D.l x) (hP : ∀ x, D.P (a⁻¹ * x * a) ↔ D.P x) :
    Alg D →+* Alg D where
  toFun x := Alg.mk (fun v => x.co (a⁻¹ * v * a)) fun v hv => co_supp x fun h => hv ((hP v).mp h)
  map_one' := Alg.ext' fun v => by
    change (1 : Alg D).co _ = (1 : Alg D).co v
    rw [co_one, co_one]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; group⟩ rfl rfl
    have : v = a * (a⁻¹ * v * a) * a⁻¹ := by group
    rw [this, h]; group
  map_mul' x y := Alg.ext' fun v => by
    change (x * y).co (a⁻¹ * v * a) = _
    rw [co_mul, co_mul, ← Equiv.sum_comp (MulAut.conj a⁻¹).toEquiv]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e1 : (MulAut.conj a⁻¹).toEquiv p = a⁻¹ * p * a := by simp
    have e2 : a⁻¹ * v * a * (a⁻¹ * p * a)⁻¹ = a⁻¹ * (v * p⁻¹) * a := by group
    simp only [e1, e2, hl, hP, co_mk]
  map_zero' := rfl
  map_add' x y := rfl

theorem conjA_e (a : G) (hl) (hP) (p : G) : conjA D a hl hP (e D p) = e D (a * p * a⁻¹) := by
  apply Alg.ext'; intro v
  change (e D p).co (a⁻¹ * v * a) = _
  rw [co_e, co_e]
  have h1 := hP (a * p * a⁻¹)
  rw [show a⁻¹ * (a * p * a⁻¹) * a = p by group] at h1
  refine if_congr (and_congr ⟨fun h => ?_, fun h => by rw [h]; group⟩ h1) rfl rfl
  rw [← h]; group

theorem seg_expand {R : Type*} [Ring R] {ι : Type*} (S : ℕ → Finset ι) (f : ℕ → ι → R) (m i : ℕ) :
    seg (fun i => ∑ x ∈ S i, f i x) i m =
      ∑ x ∈ Fintype.piFinset (fun j : Fin m => S (i + j)), (List.ofFn fun j : Fin m => f (i + j) (x j)).prod := by
  induction m generalizing i with
  | zero => simp [seg]
  | succ m ih =>
    rw [seg, ih, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun x => (x 0, fun j => x j.succ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, y⟩ h
      rw [mem_product, Fintype.mem_piFinset] at h
      rw [Fintype.mem_piFinset]
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using h.1
      · have := h.2 j; simp only [Fin.cons_succ, Fin.val_succ]; rwa [show i + (↑j + 1) = i + 1 + ↑j by ring]
    · intro x h
      rw [Fintype.mem_piFinset] at h
      rw [mem_product, Fintype.mem_piFinset]
      refine ⟨by simpa using h 0, fun j => ?_⟩
      have := h j.succ
      simp only [Fin.val_succ] at this; rwa [show i + 1 + ↑j = i + (↑j + 1) by ring]
    · rintro ⟨a, y⟩ _; simp
    · intro x _; exact Fin.cons_self_tail x
    · rintro ⟨a, y⟩ _
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero, add_zero]
      congr 4
      funext j; rw [show i + 1 + ↑j = i + (↑j + 1) by ring]

/-- `y_(m-1) ... y_1 y_0` -/
def rpr {m : ℕ} (y : Fin m → G) : G := ((List.ofFn y).reverse).prod

theorem list_e (l : List G) : (l.map (e D)).prod =
    if (∀ y ∈ l, D.P y) ∧ (l.map D.l).sum = D.l l.reverse.prod then e D l.reverse.prod else 0 := by
  induction l with
  | nil => simp [D.l_one, e_one]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.reverse_cons, List.prod_append, List.prod_singleton, List.map_cons,
      List.sum_cons]
    set q := l.reverse.prod with hq
    have hle : ∀ l : List G, D.l l.reverse.prod ≤ (l.map D.l).sum := by
      intro l; induction l with
      | nil => simp [D.l_one]
      | cons b l ih2 =>
        rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.map_cons, List.sum_cons]
        have := D.tri l.reverse.prod b; omega
    have h1 : D.l q ≤ (l.map D.l).sum := hle l
    have h2 := D.tri q a
    by_cases hc : (∀ y ∈ l, D.P y) ∧ (l.map D.l).sum = D.l q
    · rw [if_pos hc, e_mul]
      by_cases ha : D.P a
      · by_cases hadd : D.l a + D.l q = D.l (q * a)
        · by_cases hqP : D.P q
          · rw [if_pos ⟨ha, hqP, hadd⟩, if_pos ⟨by simpa using ⟨ha, hc.1⟩, by omega⟩]
          · rw [if_neg fun h => hqP h.2.1]
            split_ifs with h
            · rw [e_zero]
              intro h3
              apply hqP
              have := D.clR a (q * a) h3 ha (by rw [show q * a * a⁻¹ = q by group]; exact hadd)
              rwa [show q * a * a⁻¹ = q by group] at this
            · rfl
        · rw [if_neg fun h => hadd h.2.2, if_neg]
          rintro ⟨_, h⟩; exact hadd (by omega)
      · rw [if_neg fun h => ha h.1, if_neg]
        rintro ⟨h, _⟩; exact ha (h a (by simp))
    · rw [if_neg hc, mul_zero, if_neg]
      rintro ⟨h3, h4⟩
      exact hc ⟨fun y hy => h3 y (by simp [hy]), by omega⟩

/-- the linear functional with values `N p` on `[p]` -/
noncomputable def Fl (D : Dat G) (N : G → ℚ) : Alg D →ₗ[ℚ] ℚ where
  toFun x := ∑ p, x.co p * N p
  map_add' x y := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by rw [co_add, add_mul]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [co_smul, mul_assoc]

theorem Fl_e (N : G → ℚ) (p : G) : Fl D N (e D p) = if D.P p then N p else 0 := by
  change ∑ q, (e D p).co q * N q = _
  rw [Finset.sum_eq_single p]
  · rw [co_e]; by_cases h : D.P p <;> simp [h]
  · intro q _ hq; rw [co_e, if_neg fun h => hq h.1, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- the value of `F` on an ordered product of basis elements -/
theorem Fl_ofFn (N : G → ℚ) {m : ℕ} (y : Fin m → G) (hy : ∀ j, D.P (y j)) (hN : D.l (rpr y) = ∑ j, D.l (y j) → N (rpr y) ≠ 0 → D.P (rpr y)) :
    Fl D N (List.ofFn fun j => e D (y j)).prod = if ∑ j, D.l (y j) = D.l (rpr y) then N (rpr y) else 0 := by
  have h1 : (List.ofFn fun j => e D (y j)) = (List.ofFn y).map (e D) := by rw [List.map_ofFn]; rfl
  have h2 : ((List.ofFn y).map D.l).sum = ∑ j, D.l (y j) := by rw [List.map_ofFn, List.sum_ofFn]; rfl
  have h3 : ∀ z ∈ List.ofFn y, D.P z := by
    intro z hz; rw [List.mem_ofFn] at hz; obtain ⟨j, rfl⟩ := hz; exact hy j
  rw [h1, list_e, h2]
  change Fl D N (if (∀ z ∈ List.ofFn y, D.P z) ∧ ∑ j, D.l (y j) = D.l (rpr y) then e D (rpr y) else 0) = _
  split_ifs with h h' h'
  · rw [Fl_e]
    split_ifs with h4
    · rfl
    · by_contra h5; exact h4 (hN h'.symm (fun h6 => h5 h6.symm))
  · exact absurd h.2 h'
  · exact absurd ⟨h3, h'⟩ h
  · exact map_zero _

end RT

namespace RT

open Finset Conj86

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

/-- the product of the elements of `X` (in the order of `toList`; the elements commute in every use) -/
noncomputable def pi (X : Finset G) : G := X.toList.prod

theorem pi_of_list {X : Finset G} (hc : ∀ s ∈ X, ∀ t ∈ X, Commute s t) (l : List G) (hl : l.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ X) :
    l.prod = pi X := by
  have hp : l.Perm X.toList := by
    rw [List.perm_ext_iff_of_nodup hl X.nodup_toList]; intro x; rw [h, mem_toList]
  refine hp.prod_eq' ?_
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb _ => hc a ((h a).mp ha) b ((h b).mp hb)) hl

theorem pi_empty : pi (∅ : Finset G) = 1 := by simp [pi]

theorem pi_union {X Y : Finset G} (hc : ∀ s ∈ X ∪ Y, ∀ t ∈ X ∪ Y, Commute s t) (hd : Disjoint X Y) :
    pi X * pi Y = pi (X ∪ Y) := by
  rw [← pi_of_list hc (X.toList ++ Y.toList), List.prod_append]; · rfl
  · rw [List.nodup_append]
    refine ⟨X.nodup_toList, Y.nodup_toList, ?_⟩
    intro a ha b hb hab
    rw [mem_toList] at ha hb
    exact Finset.disjoint_left.mp hd ha (hab ▸ hb)
  · intro x; simp

theorem pi_single (t : G) : pi {t} = t := by simp [pi]

theorem pi_conj (X : Finset G) (hc : ∀ s ∈ X, ∀ t ∈ X, Commute s t) (a : G) :
    pi (X.image fun t => a * t * a⁻¹) = a * pi X * a⁻¹ := by
  have hinj : Function.Injective fun t : G => a * t * a⁻¹ := fun x y h => by simpa using h
  rw [← pi_of_list (X := X.image fun t => a * t * a⁻¹) ?_ (X.toList.map fun t => a * t * a⁻¹)]
  · unfold pi
    induction X.toList with
    | nil => simp
    | cons b l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih]; group
  · exact X.nodup_toList.map hinj
  · intro x; simp
  · intro s hs t ht
    rw [mem_image] at hs ht
    obtain ⟨s, hs, rfl⟩ := hs; obtain ⟨t, ht, rfl⟩ := ht
    have := hc s hs t ht
    unfold Commute SemiconjBy at *
    rw [show a * s * a⁻¹ * (a * t * a⁻¹) = a * (s * t) * a⁻¹ by group, this]; group

section Stable

variable (τ : G)

/-- `X` is stable under conjugation by `τ` -/
def Stab (X : Finset G) : Prop := ∀ t ∈ X, τ * t * τ⁻¹ ∈ X

/-- the orbit of `t` under conjugation by `τ` -/
noncomputable def orb (t : G) : Finset G := univ.filter fun s => ∃ m : ℕ, s = τ ^ m * t * (τ ^ m)⁻¹

/-- `(-1)^(number of orbits)` -/
noncomputable def sg (X : Finset G) : ℚ := (-1) ^ (X.image (orb τ)).card

variable {τ}

theorem mem_orb {s t : G} : s ∈ orb τ t ↔ ∃ m : ℕ, s = τ ^ m * t * (τ ^ m)⁻¹ := by simp [orb]

theorem self_mem_orb (t : G) : t ∈ orb τ t := mem_orb.mpr ⟨0, by simp⟩

theorem orb_sub {X : Finset G} (hX : Stab τ X) {t : G} (ht : t ∈ X) : orb τ t ⊆ X := by
  intro s hs
  obtain ⟨m, rfl⟩ := mem_orb.mp hs
  induction m with
  | zero => simpa using ht
  | succ m ih =>
    have := hX _ (ih (mem_orb.mpr ⟨m, rfl⟩))
    rwa [show τ * (τ ^ m * t * (τ ^ m)⁻¹) * τ⁻¹ = τ ^ (m + 1) * t * (τ ^ (m + 1))⁻¹ by rw [pow_succ']; group] at this

theorem orb_stab (t : G) : Stab τ (orb τ t) := by
  intro s hs
  obtain ⟨m, rfl⟩ := mem_orb.mp hs
  exact mem_orb.mpr ⟨m + 1, by rw [pow_succ']; group⟩

theorem orb_symm {s t : G} (h : s ∈ orb τ t) : t ∈ orb τ s := by
  obtain ⟨m, rfl⟩ := mem_orb.mp h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, τ ^ k * τ ^ m = 1 := by
    refine ⟨orderOf τ * m - m, ?_⟩
    have h1 : 0 < orderOf τ := orderOf_pos τ
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m h1), pow_mul, pow_orderOf_eq_one, one_pow]
  refine mem_orb.mpr ⟨k, ?_⟩
  rw [show τ ^ k * (τ ^ m * t * (τ ^ m)⁻¹) * (τ ^ k)⁻¹ = (τ ^ k * τ ^ m) * t * (τ ^ k * τ ^ m)⁻¹ by group, hk]; simp

theorem orb_eq {s t : G} (h : s ∈ orb τ t) : orb τ s = orb τ t :=
  subset_antisymm (orb_sub (orb_stab t) h) (orb_sub (orb_stab s) (orb_symm h))

/-- the signed count of the stable subsets of a non-empty stable set is zero -/
theorem sg_sum_zero {U : Finset G} (hU : Stab τ U) (hne : U.Nonempty) :
    ∑ X ∈ U.powerset.filter (Stab τ), sg τ X = 0 := by
  obtain ⟨t, ht⟩ := hne
  set O := orb τ t with hO
  have hOU : O ⊆ U := orb_sub hU ht
  have hin : ∀ X : Finset G, Stab τ X → t ∈ X → O ⊆ X := fun X hX h => orb_sub hX h
  have hout : ∀ X : Finset G, Stab τ X → t ∉ X → Disjoint X O := by
    intro X hX h
    rw [Finset.disjoint_left]
    intro s hs hs'
    exact h (orb_sub hX hs (orb_symm hs'))
  have stU : ∀ X : Finset G, Stab τ X → Stab τ (X ∪ O) := by
    intro X hX s hs
    rcases mem_union.mp hs with h | h
    · exact mem_union_left _ (hX s h)
    · exact mem_union_right _ (orb_stab t s h)
  have stD : ∀ X : Finset G, Stab τ X → Stab τ (X \ O) := by
    intro X hX s hs
    rw [mem_sdiff] at hs ⊢
    refine ⟨hX s hs.1, fun h => hs.2 ?_⟩
    have h2 : τ * s * τ⁻¹ ∈ orb τ s := mem_orb.mpr ⟨1, by simp⟩
    rw [hO, ← orb_eq h, orb_eq h2]; exact self_mem_orb s
  have sgU : ∀ X : Finset G, Stab τ X → t ∉ X → sg τ (X ∪ O) = - sg τ X := by
    intro X hX h
    have h1 : (X ∪ O).image (orb τ) = insert O (X.image (orb τ)) := by
      ext A
      simp only [mem_image, mem_union, mem_insert]
      constructor
      · rintro ⟨s, h2 | h2, rfl⟩
        · exact Or.inr ⟨s, h2, rfl⟩
        · exact Or.inl (orb_eq h2)
      · rintro (rfl | ⟨s, h2, rfl⟩)
        · exact ⟨t, Or.inr (self_mem_orb t), rfl⟩
        · exact ⟨s, Or.inl h2, rfl⟩
    have h2 : O ∉ X.image (orb τ) := by
      rw [mem_image]; rintro ⟨s, hs, h3⟩
      apply h; apply orb_sub hX hs; rw [h3]; exact self_mem_orb t
    unfold sg
    rw [h1, card_insert_of_notMem h2, pow_succ]; ring
  refine Finset.sum_involution (fun X _ => if t ∈ X then X \ O else X ∪ O) ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_filter, mem_powerset] at hX
    split_ifs with h
    · have h2 := sgU (X \ O) (stD X hX.2) (fun h3 => (mem_sdiff.mp h3).2 (self_mem_orb t))
      rw [sdiff_union_of_subset (hin X hX.2 h)] at h2
      rw [h2]; ring
    · rw [sgU X hX.2 h]; ring
  · intro X hX _ h2
    split_ifs at h2 with h
    · have : t ∈ X \ O := by rw [h2]; exact h
      exact (mem_sdiff.mp this).2 (self_mem_orb t)
    · apply h; rw [← h2]; exact mem_union_right _ (self_mem_orb t)
  · intro X hX
    rw [mem_filter, mem_powerset] at hX
    rw [mem_filter, mem_powerset]
    split_ifs with h
    · exact ⟨sdiff_subset.trans hX.1, stD X hX.2⟩
    · exact ⟨union_subset hX.1 hOU, stU X hX.2⟩
  · intro X hX
    rw [mem_filter, mem_powerset] at hX
    by_cases h : t ∈ X
    · rw [if_pos h, if_neg fun h3 => (mem_sdiff.mp h3).2 (self_mem_orb t), sdiff_union_of_subset (hin X hX.2 h)]
    · rw [if_neg h, if_pos (mem_union_right _ (self_mem_orb t)), union_sdiff_right,
        sdiff_eq_self_of_disjoint (hout X hX.2 h)]

theorem sg_conj (a : G) (haτ : Commute a τ) (X : Finset G) : sg τ (X.image fun t => a * t * a⁻¹) = sg τ X := by
  have hp : ∀ m : ℕ, τ ^ m * a = a * τ ^ m := fun m => ((haτ.pow_right m).eq).symm
  have h1 : ∀ t, orb τ (a * t * a⁻¹) = (orb τ t).image fun s => a * s * a⁻¹ := by
    intro t; ext s
    rw [mem_orb, mem_image]
    have e : ∀ m : ℕ, τ ^ m * (a * t * a⁻¹) * (τ ^ m)⁻¹ = a * (τ ^ m * t * (τ ^ m)⁻¹) * a⁻¹ := by
      intro m
      calc _ = (τ ^ m * a) * t * (τ ^ m * a)⁻¹ := by group
        _ = _ := by rw [hp]; group
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨_, mem_orb.mpr ⟨m, rfl⟩, (e m).symm⟩
    · rintro ⟨s, hs, rfl⟩; obtain ⟨m, rfl⟩ := mem_orb.mp hs; exact ⟨m, (e m).symm⟩
  have hinj : Function.Injective fun t : G => a * t * a⁻¹ := fun x y h => by simpa using h
  unfold sg
  congr 1
  rw [Finset.image_image, show (orb τ ∘ fun t => a * t * a⁻¹) = (fun A : Finset G => A.image fun s => a * s * a⁻¹) ∘ orb τ from
    funext h1, ← Finset.image_image, card_image_of_injective _ (Finset.image_injective hinj)]

end Stable

section Slice

variable (D : Dat G) (τ : G)

/-- the stable subsets of `T` -/
noncomputable def Ss (T : Finset G) : Finset (Finset G) := T.powerset.filter (Stab τ)

/-- `∑ (-1)^o [X]` over the stable subsets -/
noncomputable def As (T : Finset G) : Alg D := ∑ X ∈ Ss τ T, sg τ X • e D (pi X)

/-- `∑ [X]` over the stable subsets -/
noncomputable def Ds (T : Finset G) : Alg D := ∑ X ∈ Ss τ T, e D (pi X)

variable {D τ}

/-- `T` is a slice: commuting involutions, every sub-product in `P` if stable, of length the number of factors -/
structure IsSlice (D : Dat G) (τ : G) (T : Finset G) : Prop where
  comm : ∀ s ∈ T, ∀ t ∈ T, Commute s t
  sq : ∀ t ∈ T, t * t = 1
  len : ∀ X ⊆ T, D.l (pi X) = X.card
  mem : ∀ X ⊆ T, Stab τ X → D.P (pi X)

theorem slice_mul {T : Finset G} (hT : IsSlice D τ T) {X Y : Finset G} (hX : X ∈ Ss τ T) (hY : Y ∈ Ss τ T) :
    e D (pi X) * e D (pi Y) = if Disjoint X Y then e D (pi (X ∪ Y)) else 0 := by
  unfold Ss at hX hY
  rw [mem_filter, mem_powerset] at hX hY
  have hc : ∀ {A B : Finset G}, A ⊆ T → B ⊆ T → ∀ s ∈ A, ∀ t ∈ B, Commute s t :=
    fun hA hB s hs t ht => hT.comm s (hA hs) t (hB ht)
  rw [e_mul, hT.len X hX.1, hT.len Y hY.1]
  by_cases hd : Disjoint X Y
  · have hU : Y ∪ X ⊆ T := union_subset hY.1 hX.1
    rw [pi_union (hc hU hU) hd.symm, hT.len _ hU, card_union_of_disjoint hd.symm, union_comm Y X,
      if_pos ⟨hT.mem X hX.1 hX.2, hT.mem Y hY.1 hY.2, by ring⟩, if_pos hd]
  · rw [if_neg hd, if_neg]
    rintro ⟨_, _, h⟩
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨t, ht, ht'⟩ := hd
    have e1 : pi Y = pi (Y.erase t) * t := by
      have := pi_union (X := Y.erase t) (Y := {t}) (hc (union_subset ((erase_subset _ _).trans hY.1) (by simpa using hX.1 ht))
        (union_subset ((erase_subset _ _).trans hY.1) (by simpa using hX.1 ht))) (by simp)
      rw [pi_single] at this
      rw [this]; congr 1; ext x; simp only [mem_union, mem_erase, mem_singleton]; constructor
      · intro h; by_cases h1 : x = t
        · exact Or.inr h1
        · exact Or.inl ⟨h1, h⟩
      · rintro (h | rfl); exacts [h.2, ht']
    have e2 : pi X = t * pi (X.erase t) := by
      have := pi_union (X := {t}) (Y := X.erase t) (hc (union_subset (by simpa using hX.1 ht) ((erase_subset _ _).trans hX.1))
        (union_subset (by simpa using hX.1 ht) ((erase_subset _ _).trans hX.1))) (by simp)
      rw [pi_single] at this
      rw [this]; congr 1; ext x; simp only [mem_union, mem_erase, mem_singleton]; constructor
      · intro h; by_cases h1 : x = t
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h⟩
      · rintro (rfl | h); exacts [ht, h.2]
    have e3 : pi Y * pi X = pi (Y.erase t) * pi (X.erase t) := by
      rw [e1, e2, mul_assoc, ← mul_assoc t t, hT.sq t (hX.1 ht), one_mul]
    have h1 := D.tri (pi (Y.erase t)) (pi (X.erase t))
    rw [← e3, ← h, hT.len _ ((erase_subset _ _).trans hY.1), hT.len _ ((erase_subset _ _).trans hX.1),
      card_erase_of_mem ht, card_erase_of_mem ht'] at h1
    have h2 : 0 < X.card := card_pos.mpr ⟨t, ht⟩
    have h3 : 0 < Y.card := card_pos.mpr ⟨t, ht'⟩
    omega

theorem As_Ds {T : Finset G} (hT : IsSlice D τ T) : As D τ T * Ds D τ T = 1 := by
  unfold As Ds
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have e1 : ∀ p ∈ Ss τ T ×ˢ Ss τ T, sg τ p.1 • e D (pi p.1) * e D (pi p.2) =
      if Disjoint p.1 p.2 then sg τ p.1 • e D (pi (p.1 ∪ p.2)) else 0 := by
    intro p hp
    rw [mem_product] at hp
    rw [smul_mul_assoc, slice_mul hT hp.1 hp.2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  have e2 : ∑ p ∈ (Ss τ T ×ˢ Ss τ T).filter (fun p => Disjoint p.1 p.2), sg τ p.1 • e D (pi (p.1 ∪ p.2)) =
      ∑ q ∈ (Ss τ T).sigma (fun U => U.powerset.filter (Stab τ)), sg τ q.2 • e D (pi q.1) := by
    refine Finset.sum_nbij' (fun p => ⟨p.1 ∪ p.2, p.1⟩) (fun q => (q.2, q.1 \ q.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨X, Y⟩ h
      simp only [Ss, mem_filter, mem_product, mem_powerset, mem_sigma] at h ⊢
      refine ⟨⟨union_subset h.1.1.1 h.1.2.1, ?_⟩, subset_union_left, h.1.1.2⟩
      intro s hs
      rcases mem_union.mp hs with h1 | h1
      · exact mem_union_left _ (h.1.1.2 s h1)
      · exact mem_union_right _ (h.1.2.2 s h1)
    · rintro ⟨U, X⟩ h
      simp only [Ss, mem_filter, mem_product, mem_powerset, mem_sigma] at h ⊢
      refine ⟨⟨⟨h.2.1.trans h.1.1, h.2.2⟩, sdiff_subset.trans h.1.1, ?_⟩, disjoint_sdiff⟩
      intro s hs
      rw [mem_sdiff] at hs ⊢
      refine ⟨h.1.2 s hs.1, fun h3 => hs.2 ?_⟩
      have h4 : τ * s * τ⁻¹ ∈ orb τ s := mem_orb.mpr ⟨1, by simp⟩
      exact orb_sub h.2.2 h3 (orb_symm h4)
    · rintro ⟨X, Y⟩ h
      simp only [mem_filter] at h
      simp only [Prod.mk.injEq, true_and]
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint h.2.symm]
    · rintro ⟨U, X⟩ h
      simp only [Ss, mem_filter, mem_powerset, mem_sigma] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      exact union_sdiff_of_subset h.2.1
    · rintro ⟨X, Y⟩ _; rfl
  rw [e2, Finset.sum_sigma, Finset.sum_eq_single ∅]
  · have : (∅ : Finset G).powerset.filter (Stab τ) = {∅} := by
      ext X; simp only [powerset_empty, mem_filter, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; intro s hs; simp at hs⟩⟩
    rw [this, sum_singleton, pi_empty, e_one]; simp [sg]
  · intro U hU hne
    rw [Ss, mem_filter] at hU
    change ∑ s ∈ U.powerset.filter (Stab τ), sg τ s • e D (pi U) = 0
    rw [← Finset.sum_smul, sg_sum_zero hU.2 (nonempty_iff_ne_empty.mpr hne), zero_smul]
  · intro h; exact absurd (by simp [Ss, Stab]) h

theorem aug_As {T : Finset G} (hT : IsSlice D τ T) : aug D (As D τ T) = 1 := by
  rw [aug_apply, As, co_sum, Finset.sum_eq_single ∅]
  · rw [co_smul, pi_empty, co_e, if_pos ⟨rfl, D.P_one⟩]; simp [sg]
  · intro X hX hne
    rw [Ss, mem_filter, mem_powerset] at hX
    rw [co_smul, co_e, if_neg, mul_zero]
    rintro ⟨h, _⟩
    have := hT.len X hX.1
    rw [← h, D.l_one] at this
    exact hne (card_eq_zero.mp this.symm)
  · intro h; exact absurd (by simp [Ss, Stab]) h

theorem conjA_As {T T' : Finset G} (hT : IsSlice D τ T) (a : G) (haτ : Commute a τ) (hTT : T.image (fun t => a * t * a⁻¹) = T')
    (hl) (hP) : conjA D a hl hP (As D τ T) = As D τ T' := by
  have hinj : Function.Injective fun t : G => a * t * a⁻¹ := fun x y h => by simpa using h
  unfold As
  rw [map_sum]
  have hst : ∀ X : Finset G, Stab τ X ↔ Stab τ (X.image fun t => a * t * a⁻¹) := by
    intro X
    have e : ∀ t, τ * (a * t * a⁻¹) * τ⁻¹ = a * (τ * t * τ⁻¹) * a⁻¹ := by
      intro t
      calc _ = (τ * a) * t * (τ * a)⁻¹ := by group
        _ = (a * τ) * t * (a * τ)⁻¹ := by rw [haτ.eq]
        _ = _ := by group
    constructor
    · intro h s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      rw [e]; exact mem_image_of_mem _ (h t ht)
    · intro h t ht
      have := h _ (mem_image_of_mem _ ht)
      rw [e] at this
      obtain ⟨s, hs, h2⟩ := mem_image.mp this
      rwa [← hinj h2]
  refine Finset.sum_bij (fun X _ => X.image fun t => a * t * a⁻¹) ?_ ?_ ?_ ?_
  · intro X hX
    rw [Ss, mem_filter, mem_powerset] at hX ⊢
    exact ⟨by rw [← hTT]; exact image_subset_image hX.1, (hst X).mp hX.2⟩
  · intro X _ Y _ h; exact Finset.image_injective hinj h
  · intro Y hY
    rw [Ss, mem_filter, mem_powerset, ← hTT, subset_image_iff] at hY
    obtain ⟨⟨X, hX, rfl⟩, h2⟩ := hY
    exact ⟨X, by rw [Ss, mem_filter, mem_powerset]; exact ⟨hX, (hst X).mpr h2⟩, rfl⟩
  · intro X hX
    rw [Ss, mem_filter, mem_powerset] at hX
    have h1 : ∀ (q : ℚ) (x : Alg D), conjA D a hl hP (q • x) = q • conjA D a hl hP x := fun q x => rfl
    rw [h1, conjA_e, sg_conj a haτ, pi_conj X fun s hs t ht => hT.comm s (hX.1 hs) t (hX.1 ht)]

end Slice

/-- `Z = ∑ [p]` -/
noncomputable def Zz (D : Dat G) : Alg D := ∑ p, e D p

variable {D : Dat G}

theorem Zz_comm (hconj : ∀ g x, D.l (g * x * g⁻¹) = D.l x) (x : Alg D) : x * Zz D = Zz D * x := by
  rw [eq_sum_e x, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  unfold Zz
  rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (MulAut.conj p⁻¹).toEquiv (fun q => e D q * e D p)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : (MulAut.conj p⁻¹).toEquiv q = p⁻¹ * q * p := by simp
  have e2 : p * (p⁻¹ * q * p) = q * p := by group
  have e3 : D.l (p⁻¹ * q * p) = D.l q := by have := hconj p⁻¹ q; rwa [inv_inv] at this
  rw [e1, e_mul, e_mul, e2, e3]
  by_cases hp : D.P p
  swap
  · rw [if_neg fun h => hp h.1, if_neg fun h => hp h.2.1]
  by_cases hq : D.P (q * p)
  swap
  · rw [e_zero hq]; simp
  by_cases ha : D.l p + D.l q = D.l (q * p)
  · have h1 := D.clR p (q * p) hq hp (by rw [show q * p * p⁻¹ = q by group]; exact ha)
    have h2 := D.clL p (q * p) hq hp (by rw [show p⁻¹ * (q * p) = p⁻¹ * q * p by group, e3]; exact ha)
    rw [show q * p * p⁻¹ = q by group] at h1
    rw [show p⁻¹ * (q * p) = p⁻¹ * q * p by group] at h2
    rw [if_pos ⟨hp, h1, ha⟩, if_pos ⟨h2, hp, by omega⟩]
  · rw [if_neg fun h => ha h.2.2, if_neg fun h => ha (by omega)]

theorem seg_congr {R : Type*} [Ring R] {A B : ℕ → R} (n i j : ℕ) (h : ∀ k < n, A (i + k) = B (j + k)) : seg A i n = seg B j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [seg, seg, ih (i + 1) (j + 1) fun k hk => by have := h (k + 1) (by omega); rwa [show i + 1 + k = i + (k + 1) by ring, show j + 1 + k = j + (k + 1) by ring]]
    have := h 0 (by omega); rw [add_zero, add_zero] at this; rw [this]

theorem seg_telescope {R : Type*} [Ring R] (A B : ℕ → R) (hAB : ∀ i, A i * B i = 1) (n i : ℕ) :
    seg A i n * seg (fun j => B (i + n - 1 - j)) 0 n = 1 := by
  induction n generalizing i with
  | zero => simp [seg]
  | succ n ih =>
    rw [seg_add (fun j => B (i + (n + 1) - 1 - j)) n 1 0, seg]
    have h1 : seg (fun j => B (i + (n + 1) - 1 - j)) 0 n = seg (fun j => B (i + 1 + n - 1 - j)) 0 n :=
      seg_congr n 0 0 fun k _ => by congr 1; omega
    have h2 : seg (fun j => B (i + (n + 1) - 1 - j)) (0 + n) 1 = B i := by
      simp only [seg, mul_one]; congr 1; omega
    rw [h1, h2, ← mul_assoc, mul_assoc (A i), ih, mul_one, hAB]

theorem ofFn_smul {m : ℕ} (c : Fin m → ℚ) (x : Fin m → Alg D) :
    (List.ofFn fun j => c j • x j).prod = (∏ j, c j) • (List.ofFn x).prod := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, Fin.prod_univ_succ, smul_mul_smul_comm]

/-- one period starting at slice `1`, from the rising factorisation -/
theorem period_one (τ : G) (T : ℕ → Finset G) (hT : ∀ i, IsSlice D τ (T i)) (h : ℕ)
    (hRF : ∀ v, D.P v → ∃! Y : Fin h → Finset G, (∀ j : Fin h, Y j ∈ Ss τ (T (h - j))) ∧ rpr (fun j => pi (Y j)) = v ∧
      ∑ j, (Y j).card = D.l v) : seg (fun i => As D τ (T i)) 1 h * Zz D = 1 := by
  have hZ : Zz D = seg (fun j => Ds D τ (T (1 + h - 1 - j))) 0 h := by
    unfold Ds
    rw [seg_expand (fun j => Ss τ (T (1 + h - 1 - j))) (fun _ X => e D (pi X))]
    have e1 : ∀ Y ∈ Fintype.piFinset (fun j : Fin h => Ss τ (T (1 + h - 1 - (0 + j)))),
        (List.ofFn fun j => e D (pi (Y j))).prod =
          if ∑ j, (Y j).card = D.l (rpr fun j => pi (Y j)) then e D (rpr fun j => pi (Y j)) else 0 := by
      intro Y hY
      rw [Fintype.mem_piFinset] at hY
      have hY' : ∀ j, Y j ⊆ T (1 + h - 1 - (0 + j)) ∧ Stab τ (Y j) := fun j => by
        have := hY j; rwa [Ss, mem_filter, mem_powerset] at this
      have h1 : (List.ofFn fun j => e D (pi (Y j))) = (List.ofFn fun j => pi (Y j)).map (e D) := by rw [List.map_ofFn]; rfl
      have h2 : ((List.ofFn fun j => pi (Y j)).map D.l).sum = ∑ j, (Y j).card := by
        rw [List.map_ofFn, List.sum_ofFn]; exact Finset.sum_congr rfl fun j _ => (hT _).len _ (hY' j).1
      rw [h1, list_e, h2]
      refine if_congr ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ rfl rfl
      intro z hz; rw [List.mem_ofFn] at hz; obtain ⟨j, rfl⟩ := hz; exact (hT _).mem _ (hY' j).1 (hY' j).2
    rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
    unfold Zz
    rw [← Finset.sum_filter_add_sum_filter_not univ D.P, Finset.sum_eq_zero (s := univ.filter fun x => ¬ D.P x) (fun p hp => e_zero (mem_filter.mp hp).2),
      add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun Y : Fin h → Finset G => D.P (rpr fun j => pi (Y j))) (fun Y => e D (rpr fun j => pi (Y j))),
      Finset.sum_eq_zero (s := (Finset.filter _ _).filter fun Y : Fin h → Finset G => ¬ D.P (rpr fun j => pi (Y j))) (fun p hp => e_zero (mem_filter.mp hp).2), add_zero]
    symm
    have hidx : ∀ j : Fin h, 1 + h - 1 - (0 + (j : ℕ)) = h - j := fun j => by omega
    refine Finset.sum_bij (fun Y _ => rpr fun j => pi (Y j)) ?_ ?_ ?_ ?_
    · intro Y hY; rw [mem_filter] at hY; exact mem_filter.mpr ⟨mem_univ _, hY.2⟩
    · intro Y hY Y' hY' he
      rw [mem_filter, mem_filter, Fintype.mem_piFinset] at hY hY'
      refine (hRF _ hY.2).unique ⟨fun j => by rw [← hidx]; exact hY.1.1 j, rfl, hY.1.2⟩
        ⟨fun j => by rw [← hidx]; exact hY'.1.1 j, he.symm, ?_⟩
      rw [hY'.1.2, he]
    · intro v hv
      have hv := (mem_filter.mp hv).2
      obtain ⟨Y, ⟨h1, h2, h3⟩, _⟩ := hRF v hv
      refine ⟨Y, ?_, h2⟩
      rw [mem_filter, mem_filter, Fintype.mem_piFinset]
      exact ⟨⟨fun j => by rw [hidx]; exact h1 j, by rw [h2]; exact h3⟩, by rw [h2]; exact hv⟩
    · intro Y _; rfl
  rw [hZ]
  exact seg_telescope (fun i => As D τ (T i)) (fun i => Ds D τ (T i)) (fun i => As_Ds (hT i)) h 1

theorem period_all (hconj : ∀ g x, D.l (g * x * g⁻¹) = D.l x) (A : ℕ → Alg D) (h : ℕ) (hper : ∀ i, A (i + h) = A i)
    (hu : ∀ i, aug D (A i) = 1) (hh : 0 < h) (h1 : seg A 1 h * Zz D = 1) (i : ℕ) : seg A i h * Zz D = 1 := by
  have key : ∀ i, seg A (i + 1) h * Zz D = 1 := by
    intro i
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      have e1 : A (i + 1) * seg A (i + 1 + 1) h = seg A (i + 1) h * A (i + 1) := by
        have h2 := seg_add A h 1 (i + 1)
        have h3 : seg A (i + 1) (h + 1) = A (i + 1) * seg A (i + 1 + 1) h := rfl
        rw [← h3, h2]; congr 1
        simp only [seg, mul_one]; rw [show i + 1 + h = (i + 1) + h by ring, hper]
      obtain ⟨u, hu'⟩ := isUnit_of_aug (aug D) aug_nil (A (i + 1)) (by rw [hu]; exact one_ne_zero)
      have e2 : A (i + 1) * (seg A (i + 1 + 1) h * Zz D) = A (i + 1) * 1 := by
        rw [← mul_assoc, e1, mul_assoc, Zz_comm hconj, ← mul_assoc, ih, one_mul, mul_one]
      rw [← hu'] at e2
      exact (Units.mul_right_inj u).mp e2
  have h2 := key (i + h - 1)
  rw [show i + h - 1 + 1 = i + h by omega] at h2
  rw [← h2]; congr 1
  exact seg_congr h i (i + h) fun k _ => by rw [show i + h + k = (i + k) + h by ring, hper]

/-- **The abstract theorem.** `N` is a function on `G` with the twisted trace property for conjugation by `a`; the parking sums with
`t` factors have the values `(κ t + 1)^s`; then the signed sum over the families of stable subsets of the slices `0, ..., A - 1` is
`(1 - κ A / h)^s`. -/
theorem abstract_sum (hconj : ∀ g x, D.l (g * x * g⁻¹) = D.l x) (τ a : G) (haτ : Commute a τ)
    (hPa : ∀ x, D.P (a⁻¹ * x * a) ↔ D.P x)
    (T : ℕ → Finset G) (hT : ∀ i, IsSlice D τ (T i)) (h A : ℕ) (hh : 0 < h) (hTper : ∀ i, T (i + h) = T i)
    (hTa : ∀ i, (T i).image (fun t => a * t * a⁻¹) = T (i + A))
    (hRF : ∀ v, D.P v → ∃! Y : Fin h → Finset G, (∀ j : Fin h, Y j ∈ Ss τ (T (h - j))) ∧ rpr (fun j => pi (Y j)) = v ∧
      ∑ j, (Y j).card = D.l v)
    (N : G → ℚ) (hNP : ∀ p, (∃ q r, D.P q ∧ D.P r ∧ D.l q + D.l r = D.l p ∧ p = r * q) → N p ≠ 0 → D.P p)
    (hNP' : ∀ (m : ℕ) (y : Fin m → G), (∀ j, D.P (y j)) → D.l (rpr y) = ∑ j, D.l (y j) → N (rpr y) ≠ 0 → D.P (rpr y))
    (hN : ∀ p q, D.P p → D.P q → (if D.l p + D.l q = D.l (q * p) then N (q * p) else 0) =
      if D.l p + D.l q = D.l (a * p * a⁻¹ * q) then N (a * p * a⁻¹ * q) else 0)
    (κ : ℚ) (s : ℕ)
    (hNC : ∀ t : ℕ, 1 ≤ t → ∑ y ∈ Fintype.piFinset (fun _ : Fin t => univ.filter D.P),
      (if ∑ j, D.l (y j) = D.l (rpr y) then N (rpr y) else 0) = (κ * t + 1) ^ s) :
    ∑ X ∈ Fintype.piFinset (fun j : Fin A => Ss τ (T j)),
      (∏ j, sg τ (X j)) * (if ∑ j, (X j).card = D.l (rpr fun j => pi (X j)) then N (rpr fun j => pi (X j)) else 0) =
      (1 - κ * A / h) ^ s := by
  have hla : ∀ x, D.l (a⁻¹ * x * a) = D.l x := fun x => by have := hconj a⁻¹ x; rwa [inv_inv] at this
  have hla' : ∀ x, D.l (a * x * a⁻¹) = D.l x := hconj a
  set Al : ℕ → Alg D := fun i => As D τ (T i) with hAl
  have hZseg : ∀ t, Zz D ^ t = seg (fun _ => ∑ p ∈ univ.filter D.P, e D p) 0 t := by
    intro t
    have hz : Zz D = ∑ p ∈ univ.filter D.P, e D p := by
      unfold Zz
      rw [← Finset.sum_filter_add_sum_filter_not univ D.P, Finset.sum_eq_zero (s := univ.filter fun x => ¬ D.P x) (fun p hp => e_zero (mem_filter.mp hp).2),
        add_zero]
    rw [← hz]
    have : ∀ i, Zz D ^ t = seg (fun _ => Zz D) i t := by
      induction t with
      | zero => intro i; simp [seg]
      | succ t ih => intro i; rw [seg, ← ih, pow_succ']
    exact this 0
  have hmain := transfer (aug D) aug_nil (conjA D a hla hPa) (Fl D N) ?_ (Zz D) ?_ ?_ h A hh Al
    (fun i => aug_As (hT i)) (fun i => conjA_As (hT i) a haτ (hTa i) hla hPa)
    (period_all hconj Al h (fun i => by rw [hAl]; dsimp only; rw [hTper]) (fun i => aug_As (hT i)) hh (period_one τ T hT h hRF)) κ s ?_
  · rw [← hmain, hAl]
    unfold As
    rw [seg_expand (fun i => Ss τ (T i)) (fun _ X => sg τ X • e D (pi X)), map_sum]
    have hi : (fun j : Fin A => Ss τ (T (0 + j))) = fun j : Fin A => Ss τ (T j) := by funext j; rw [zero_add]
    rw [hi]
    refine Finset.sum_congr rfl fun X hX => ?_
    rw [Fintype.mem_piFinset] at hX
    have hX' : ∀ j, X j ⊆ T j ∧ Stab τ (X j) := fun j => by have := hX j; rwa [Ss, mem_filter, mem_powerset] at this
    have hp : ∀ j, D.P (pi (X j)) := fun j => (hT _).mem _ (hX' j).1 (hX' j).2
    rw [ofFn_smul, map_smul, smul_eq_mul, Fl_ofFn N _ hp (hNP' A _ hp)]
    congr 1
    rw [Finset.sum_congr rfl fun j _ => ((hT _).len _ (hX' j).1).symm]
  ·
    intro x y
    have hb : ∀ p q, Fl D N (e D p * e D q) = Fl D N (e D q * conjA D a hla hPa (e D p)) := by
      intro p q
      rw [conjA_e, e_mul, e_mul, hla']
      have hPp : D.P (a * p * a⁻¹) ↔ D.P p := by
        have := hPa (a * p * a⁻¹); rw [show a⁻¹ * (a * p * a⁻¹) * a = p by group] at this; exact this.symm
      by_cases h1 : D.P p
      swap
      · rw [if_neg fun h => h1 h.1, if_neg fun h => h1 (hPp.mp h.2.1)]
      by_cases h2 : D.P q
      swap
      · rw [if_neg fun h => h2 h.2.1, if_neg fun h => h2 h.1]
      have h3 := hN p q h1 h2
      have h4 : Fl D N (if D.P p ∧ D.P q ∧ D.l p + D.l q = D.l (q * p) then e D (q * p) else 0) =
          if D.l p + D.l q = D.l (q * p) then N (q * p) else 0 := by
        by_cases h5 : D.l p + D.l q = D.l (q * p)
        · rw [if_pos ⟨h1, h2, h5⟩, if_pos h5, Fl_e]
          split_ifs with h6
          · rfl
          · by_contra h7; exact h6 (hNP _ ⟨p, q, h1, h2, h5, rfl⟩ fun h8 => h7 h8.symm)
        · rw [if_neg fun h => h5 h.2.2, if_neg h5, map_zero]
      have h4' : Fl D N (if D.P q ∧ D.P (a * p * a⁻¹) ∧ D.l q + D.l p = D.l (a * p * a⁻¹ * q) then e D (a * p * a⁻¹ * q) else 0) =
          if D.l p + D.l q = D.l (a * p * a⁻¹ * q) then N (a * p * a⁻¹ * q) else 0 := by
        by_cases h5 : D.l p + D.l q = D.l (a * p * a⁻¹ * q)
        · rw [if_pos ⟨h2, hPp.mpr h1, by omega⟩, if_pos h5, Fl_e]
          split_ifs with h6
          · rfl
          · by_contra h7; exact h6 (hNP _ ⟨q, a * p * a⁻¹, h2, hPp.mpr h1, by rw [hla']; omega, rfl⟩ fun h8 => h7 h8.symm)
        · rw [if_neg fun h => h5 (by omega), if_neg h5, map_zero]
      rw [h4, h4', h3]
    have hs : ∀ (q : ℚ) (x : Alg D), conjA D a hla hPa (q • x) = q • conjA D a hla hPa x := fun q x => rfl
    rw [eq_sum_e x, eq_sum_e y]
    simp only [map_sum, hs, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_smul, hb]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [smul_eq_mul]; ring
  ·
    unfold Zz
    rw [map_sum, ← Equiv.sum_comp (MulAut.conj a).toEquiv (fun q => e D q)]
    exact Finset.sum_congr rfl fun p _ => by rw [conjA_e]; simp
  ·
    rw [aug_apply, Zz, co_sum, Finset.sum_eq_single 1]
    · rw [co_e, if_pos ⟨rfl, D.P_one⟩]
    · intro p _ hp; rw [co_e, if_neg fun h => hp h.1.symm]
    · intro h; exact absurd (mem_univ _) h
  · intro t ht
    rw [← hNC t ht, hZseg, seg_expand (fun _ => univ.filter D.P) (fun _ p => e D p), map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Fintype.mem_piFinset] at hy
    have hy' : ∀ j, D.P (y j) := fun j => (mem_filter.mp (hy j)).2
    exact Fl_ofFn N y hy' (hNP' t y hy')

end RT

namespace RT

open Finset F16 F48

open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

local notation "bf" => F16.CoxeterMatrix.geometricForm

/-- the bipartite Coxeter element -/
noncomputable abbrev cox {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W := χ.prod true * χ.prod false

/-- the level of an almost positive root -/
noncomputable def lvl {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ := sInf {i | a ∈ lev χ i}

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem lvl_eq (hL : LevelsL1 χ) {i : ℕ} (hi : i ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) : lvl χ a = i := by
  have h1 : lvl χ a ≤ i := Nat.sInf_le ha
  have h2 : a ∈ lev χ (lvl χ a) := Nat.sInf_mem (s := {i | a ∈ lev χ i}) ⟨i, ha⟩
  exact Levels.lev_unique cs χ hL (h1.trans hi) hi h2 ha

theorem lev_root (hL : LevelsL1 χ) {i : ℕ} (hi : i ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) : a ∈ roots cs :=
  RootApi.mem_roots_of_mem_aPos cs (Levels.mem_aPos_of_mem_lev cs χ hL hi ha)

/-- the roots of the levels `1, ..., h` are positive -/
theorem lev_nonneg (hL : LevelsL1 χ) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ χ.order) {a : B →₀ ℝ} (ha : a ∈ lev χ i) : IsNonneg a := by
  have h2 := (F16.mem_aPos cs a).mp (Levels.mem_aPos_of_mem_lev cs χ hL (by omega) ha)
  rcases h2 with h2 | ⟨j, hj⟩
  · have h' : a ∈ roots cs ∧ IsNonneg a := h2
    exact h'.2
  · exfalso
    cases hc : χ.colour j
    · have : a ∈ lev χ 0 := (Levels.mem_lev_zero_iff χ a).mpr ⟨j, hc, hj⟩
      have := Levels.lev_unique cs χ hL (by omega) (by omega) this ha; omega
    · have : a ∈ lev χ (χ.order + 1) := by rw [hj]; exact Levels.neg_simpleRoot_mem_lev_order_succ cs χ hL hc
      have := Levels.lev_unique cs χ hL le_rfl (by omega) this ha; omega

/-- the sign law: `B(x_τ, σ) ≤ 0` if the level of `σ` is at most the level of `τ`, `σ ≠ τ`; it is `0` for equal levels -/
theorem sign_law (hL : LevelsL1 χ) (m : ℕ) : ∀ (e q : ℕ), e ≤ 1 → e + 2 * m ≤ q → q ≤ χ.order + 1 → ∀ (s t : B →₀ ℝ),
    s ∈ lev χ (e + 2 * m) → t ∈ lev χ q → s ≠ t → bf M (xv χ t) s ≤ 0 ∧ (e + 2 * m = q → bf M (xv χ t) s = 0) := by
  induction m with
  | zero =>
    intro e q he hq hq' s t hs ht hne
    rw [mul_zero, add_zero] at hs hq ⊢
    have hcoord : ∀ (j j' : B), j ≠ j' → (simpleRoot j' : B →₀ ℝ) j = 0 := by
      intro j j' h; unfold simpleRoot; exact Finsupp.single_eq_of_ne h
    interval_cases e
    · obtain ⟨j, hj, rfl⟩ := (Levels.mem_lev_zero_iff χ s).mp hs
      have h1 := EdgeAux.apply_white_eq_form_xv cs χ hj t
      rw [F16.Glue.geometricForm_comm] at h1
      rw [map_neg]
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0
        obtain ⟨j', hj', rfl⟩ := (Levels.mem_lev_zero_iff χ t).mp ht
        have : (-simpleRoot j' : B →₀ ℝ) j = 0 := by
          rw [Finsupp.neg_apply, hcoord j j' (fun h => hne (by rw [h])), neg_zero]
        rw [this] at h1
        constructor
        · linarith
        · intro _; linarith
      · refine ⟨?_, fun h => absurd h (by omega)⟩
        rcases Nat.lt_or_ge χ.order q with h2 | h2
        · have : q = χ.order + 1 := by omega
          subst this
          obtain ⟨h3, h4⟩ := F47.Shared.top_levels cs χ hL
          rw [h4] at ht
          obtain ⟨j', hj', rfl⟩ := ht
          have : (-simpleRoot j' : B →₀ ℝ) j = 0 := by
            rw [Finsupp.neg_apply, hcoord j j' (fun h => by rw [h, hj'] at hj; cases hj), neg_zero]
          rw [this] at h1; linarith
        · have := lev_nonneg cs χ hL h0 h2 ht j; linarith
    · obtain ⟨j, hj, rfl⟩ := (Levels.mem_lev_one_iff χ s).mp hs
      have h1 := EdgeAux.cox_inv_apply_black_eq_form_xv cs χ hj t
      rw [F16.Glue.geometricForm_comm] at h1
      rcases Nat.lt_or_ge q 2 with h0 | h0
      · have : q = 1 := by omega
        subst this
        obtain ⟨j', hj', rfl⟩ := (Levels.mem_lev_one_iff χ t).mp ht
        have hjj : j ≠ j' := fun h => hne (by rw [h])
        have h2 := EdgeAux.cox_inv_apply_of_black cs χ hj (simpleRoot j')
        rw [hcoord j j' hjj, Levels.orth_of_mem_lev_small χ le_rfl hs ht hne] at h2
        rw [h2] at h1
        constructor
        · linarith
        · intro _; linarith
      · refine ⟨?_, fun h => absurd h (by omega)⟩
        obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
        obtain ⟨u, hu, rfl⟩ := (Levels.mem_lev_add_two_iff cs χ hL (by omega) t).mp ht
        rw [F16.Glue.geometricRepresentation_inv_apply_apply] at h1
        rcases Nat.eq_zero_or_pos p with h2 | h2
        · subst h2
          obtain ⟨j', hj', rfl⟩ := (Levels.mem_lev_zero_iff χ u).mp hu
          have : (-simpleRoot j' : B →₀ ℝ) j = 0 := by
            rw [Finsupp.neg_apply, hcoord j j' (fun h => by rw [h, hj'] at hj; cases hj), neg_zero]
          rw [this] at h1; linarith
        · have := lev_nonneg cs χ hL h2 (by omega) hu j; linarith
  | succ m ih =>
    intro e q he hq hq' s t hs ht hne
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    rw [show e + 2 * (m + 1) = e + 2 * m + 2 by ring] at hs hq ⊢
    obtain ⟨s', hs', rfl⟩ := (Levels.mem_lev_add_two_iff cs χ hL (by omega) s).mp hs
    obtain ⟨t', ht', rfl⟩ := (Levels.mem_lev_add_two_iff cs χ hL (by omega) t).mp ht
    have := ih e p he (by omega) (by omega) s' t' hs' ht' (fun h => hne (by rw [h]))
    rw [XApi.xv_cox, F16.Glue.geometricForm_geometricRepresentation]
    exact ⟨this.1, fun h => this.2 (by omega)⟩

theorem sign_law' (hL : LevelsL1 χ) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ χ.order + 1) {s t : B →₀ ℝ} (hs : s ∈ lev χ p)
    (ht : t ∈ lev χ q) (hne : s ≠ t) : bf M (xv χ t) s ≤ 0 ∧ (p = q → bf M (xv χ t) s = 0) := by
  have h1 : p % 2 + 2 * (p / 2) = p := Nat.mod_add_div p 2
  have := sign_law cs χ hL (p / 2) (p % 2) q (by omega) (by omega) hq s t (by rwa [h1]) ht hne
  rwa [h1] at this

/-- the condition on the members of a rising list: a root of a level `1, ..., h` -/
def Lv {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop := 1 ≤ lvl χ a ∧ lvl χ a ≤ χ.order ∧ a ∈ lev χ (lvl χ a)

/-- a vector in the span of a rising list with `B(x_b, β) ≤ 0` for each member `b` has only coordinates `≤ 0` -/
theorem cone (L : List (B →₀ ℝ)) (hpos : ∀ a ∈ L, IsNonneg a) (hself : ∀ a ∈ L, bf M (xv χ a) a = 1 / 2)
    (h0 : L.Pairwise fun a b => bf M (xv χ a) b = 0) (h1 : L.Pairwise fun a b => bf M (xv χ b) a ≤ 0) :
    ∀ β ∈ Submodule.span ℝ {a | a ∈ L}, (∀ b ∈ L, bf M (xv χ b) β ≤ 0) → ∀ i, β i ≤ 0 := by
  induction L with
  | nil =>
    intro β hβ _ i
    have : β = 0 := by simpa using hβ
    simp [this]
  | cons a L ih =>
    intro β hβ hb i
    rw [List.pairwise_cons] at h0 h1
    have hs : {x | x ∈ a :: L} = insert a {x | x ∈ L} := by ext x; simp
    rw [hs, Submodule.mem_span_insert] at hβ
    obtain ⟨c, z, hz, rfl⟩ := hβ
    have hza : bf M (xv χ a) z = 0 := by
      have : Submodule.span ℝ {x | x ∈ L} ≤ LinearMap.ker (bf M (xv χ a)) := Submodule.span_le.mpr fun x hx => h0.1 x hx
      exact this hz
    have hc : c ≤ 0 := by
      have := hb a (by simp)
      rw [map_add, map_smul, hza, hself a (by simp), smul_eq_mul] at this; linarith
    have hz' := ih (fun x hx => hpos x (by simp [hx])) (fun x hx => hself x (by simp [hx])) h0.2 h1.2 z hz (fun b hbL => by
      have := hb b (by simp [hbL])
      rw [map_add, map_smul, smul_eq_mul] at this
      have h3 := h1.1 b hbL
      nlinarith) i
    have h4 := hpos a (by simp) i
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    nlinarith

/-- `β_t ∈ im(v - 1)` if `t ≤ v` -/
theorem root_mem_range {a : B →₀ ℝ} (ha : a ∈ roots cs) {v : W} (h : absLe cs (rootRefl cs a) v) :
    a ∈ LinearMap.range (σr cs v - LinearMap.id) := by
  set t := rootRefl cs a with ht
  have htr := RootApi.isReflection_rootRefl cs ha
  have h1 := (RlApi.absLe_reflection_iff cs htr v).mp h
  rw [RlApi.reflLength_eq_finrank, RlApi.reflLength_eq_finrank] at h1
  have hle : LinearMap.range (σr cs v - LinearMap.id) ≤ Submodule.span ℝ {a} ⊔ LinearMap.range (σr cs (t * v) - LinearMap.id) := by
    rintro _ ⟨y, rfl⟩
    have e : (σr cs v - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) y =
        (σr cs v y - σr cs (t * v) y) + (σr cs (t * v) - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) y := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply]; abel
    rw [e]
    refine Submodule.add_mem_sup ?_ ⟨y, rfl⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, ht, RootApi.rootRefl_apply cs ha, sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  have hfin : Module.finrank ℝ ↥(Submodule.span ℝ {a} ⊔ LinearMap.range (σr cs (t * v) - LinearMap.id)) ≤
      Module.finrank ℝ (LinearMap.range (σr cs v - LinearMap.id)) := by
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {a}) (LinearMap.range (σr cs (t * v) - LinearMap.id))
    have h3 : Module.finrank ℝ (Submodule.span ℝ ({a} : Set (B →₀ ℝ))) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({a} : Set (B →₀ ℝ)); simpa using this
    rw [← ht] at h1
    omega
  rw [Submodule.eq_of_le_of_finrank_le hle hfin]
  exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)

theorem range_le_span (L : List (B →₀ ℝ)) (hr : ∀ a ∈ L, a ∈ roots cs) :
    LinearMap.range (σr cs (L.map (rootRefl cs)).prod - LinearMap.id) ≤ Submodule.span ℝ {a | a ∈ L} := by
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.sub_apply, LinearMap.id_apply]
  induction L with
  | nil => simp [F16.Glue.geometricRepresentation_one_apply]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply, RootApi.rootRefl_apply cs (hr a (by simp))]
    have h1 := ih fun b hb => hr b (by simp [hb])
    have h2 : Submodule.span ℝ {b | b ∈ L} ≤ Submodule.span ℝ {b | b ∈ a :: L} := Submodule.span_mono fun b hb => by
      simp only [Set.mem_setOf_eq] at hb ⊢; simp [hb]
    have h3 : a ∈ Submodule.span ℝ {b | b ∈ a :: L} := Submodule.subset_span (by simp)
    have e : ∀ z : B →₀ ℝ, ∀ r : ℝ, z - r • a - y = (z - y) - r • a := fun z r => by abel
    rw [e]
    exact Submodule.sub_mem _ (h2 h1) (Submodule.smul_mem _ _ h3)

/-- a rising reduced list for `v` -/
structure Rising (v : W) (L : List (B →₀ ℝ)) : Prop where
  lv : ∀ a ∈ L, Lv χ a
  mono : L.Pairwise fun a b => lvl χ a ≤ lvl χ b
  prod : (L.map (rootRefl cs)).prod = v
  len : L.length = reflLength cs v

variable {cs χ}

theorem Rising.root (hL : LevelsL1 χ) {v : W} {L : List (B →₀ ℝ)} (h : Rising cs χ v L) {a : B →₀ ℝ} (ha : a ∈ L) : a ∈ roots cs := by
  obtain ⟨h1, h2, h3⟩ := h.lv a ha; exact lev_root cs χ hL (by omega) h3

theorem Rising.nonneg (hL : LevelsL1 χ) {v : W} {L : List (B →₀ ℝ)} (h : Rising cs χ v L) {a : B →₀ ℝ} (ha : a ∈ L) : IsNonneg a := by
  obtain ⟨h1, h2, h3⟩ := h.lv a ha; exact lev_nonneg cs χ hL h1 h2 h3

/-- each member of a reduced list is below the product -/
theorem Rising.le (hL : LevelsL1 χ) {v : W} {L : List (B →₀ ℝ)} (h : Rising cs χ v L) {a : B →₀ ℝ} (ha : a ∈ L) :
    absLe cs (rootRefl cs a) v := by
  have hs : [rootRefl cs a].Sublist (L.map (rootRefl cs)) := List.singleton_sublist.mpr (List.mem_map_of_mem ha)
  have := (Subw.subword cs (L.map (rootRefl cs)) [rootRefl cs a] (fun t ht => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht; exact RootApi.isReflection_rootRefl cs (h.root hL hb))
    (by rw [h.prod, List.length_map, h.len]) hs).2
  rwa [List.prod_singleton, h.prod] at this

/-- two positive roots with one reflection are equal -/
theorem root_inj {a b : B →₀ ℝ} (ha : a ∈ roots cs) (hb : b ∈ roots cs) (pa : IsNonneg a) (pb : IsNonneg b)
    (h : rootRefl cs a = rootRefl cs b) : a = b := by
  rcases RootApi.rootRefl_inj cs ha hb h with h1 | h1
  · exact h1
  · exfalso
    apply F16.Glue.root_ne_zero cs hb
    ext i
    have h2 := pa i; have h3 := pb i
    rw [h1, Finsupp.neg_apply] at h2
    simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith

theorem Rising.pair (hL : LevelsL1 χ) {v : W} (hv : absLe cs v (cox χ)) {L : List (B →₀ ℝ)} (h : Rising cs χ v L) :
    L.Pairwise fun a b => a ≠ b ∧ bf M (xv χ a) b = 0 := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have ha := hab.subset (show a ∈ [a, b] by simp)
  have hb := hab.subset (show b ∈ [a, b] by simp)
  have hs : [rootRefl cs a, rootRefl cs b].Sublist (L.map (rootRefl cs)) := hab.map (rootRefl cs)
  have h1 := Subw.subword cs (L.map (rootRefl cs)) _ (fun t ht => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht; exact RootApi.isReflection_rootRefl cs (h.root hL hb))
    (by rw [h.prod, List.length_map, h.len]) hs
  rw [h.prod] at h1
  simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil] at h1
  have hne : a ≠ b := by
    rintro rfl
    rw [RootApi.rootRefl_mul_self cs (h.root hL ha), RlApi.reflLength_one] at h1; omega
  have hneg : b ≠ -a := by
    intro hh
    rw [hh, RootApi.rootRefl_neg cs (h.root hL ha), RootApi.rootRefl_mul_self cs (h.root hL ha), RlApi.reflLength_one] at h1; omega
  exact ⟨hne, (Ec.ec cs χ b a (h.root hL hb) (h.root hL ha) hne.symm hneg).mp (RlApi.absLe_trans cs h1.2 hv)⟩

/-- **the lowest reflections below `v` are in each rising list of `v`** -/
theorem Rising.mem (hL : LevelsL1 χ) {v : W} (hv : absLe cs v (cox χ)) {L : List (B →₀ ℝ)} (h : Rising cs χ v L) {t : B →₀ ℝ}
    (ht : Lv χ t) (htv : absLe cs (rootRefl cs t) v) (hlow : ∀ a ∈ L, lvl χ t ≤ lvl χ a) : t ∈ L := by
  by_contra hn
  have htr : t ∈ roots cs := lev_root cs χ hL (by have := ht.2.1; omega) ht.2.2
  have hp := h.pair hL hv
  have hspan : t ∈ Submodule.span ℝ {a | a ∈ L} := by
    have h1 := root_mem_range cs htr htv
    rw [← h.prod] at h1
    exact range_le_span cs L (fun a ha => h.root hL ha) h1
  have hle := cone (M := M) (cs := cs) χ L (fun a ha => h.nonneg hL ha) (fun a ha => XApi.geometricForm_xv_self cs χ (h.root hL ha))
    (hp.imp fun h => h.2)
    (List.Pairwise.imp₂ (R := fun a b => lvl χ a ≤ lvl χ b) (S := fun a b => a ≠ b ∧ a ∈ L ∧ b ∈ L)
      (fun a b h1 h2 => by
        have ha := h.lv a h2.2.1; have hb := h.lv b h2.2.2
        exact (sign_law' cs χ hL h1 (by have := hb.2.1; omega) ha.2.2 hb.2.2 h2.1).1) h.mono
      (List.Pairwise.imp_of_mem (fun ha hb h1 => ⟨h1.1, ha, hb⟩) hp)) t hspan
    (fun b hb => by
      have hb' := h.lv b hb
      exact (sign_law' cs χ hL (hlow b hb) (by have := hb'.2.1; omega) ht.2.2 hb'.2.2 (fun h1 => hn (h1 ▸ hb))).1)
  have hpos := lev_nonneg cs χ hL ht.1 ht.2.1 ht.2.2
  apply F16.Glue.root_ne_zero cs htr
  ext i
  exact le_antisymm (hle i) (hpos i)

/-- a member of the lowest level can be moved to the front -/
theorem prod_front (hL : LevelsL1 χ) {t : B →₀ ℝ} (ht : Lv χ t) (L : List (B →₀ ℝ)) (hlv : ∀ a ∈ L, Lv χ a)
    (hmono : L.Pairwise fun a b => lvl χ a ≤ lvl χ b) (hlow : ∀ a ∈ L, lvl χ t ≤ lvl χ a) (hmem : t ∈ L) :
    (L.map (rootRefl cs)).prod = rootRefl cs t * ((L.erase t).map (rootRefl cs)).prod := by
  induction L with
  | nil => simp at hmem
  | cons b L ih =>
    by_cases hb : b = t
    · subst hb; simp
    · have h1 : t ∈ L := by simpa [Ne.symm hb] using hmem
      rw [List.erase_cons_tail (by simpa using hb), List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      rw [List.pairwise_cons] at hmono
      rw [ih (fun a ha => hlv a (by simp [ha])) hmono.2 (fun a ha => hlow a (by simp [ha])) h1, ← mul_assoc, ← mul_assoc]
      congr 1
      have h2 : lvl χ b = lvl χ t := le_antisymm (hmono.1 t h1) (hlow b (by simp))
      have hb' := hlv b (by simp)
      exact (Levels.levc cs χ hL (lvl χ t) (by have := ht.2.1; omega) b t (h2 ▸ hb'.2.2) ht.2.2).2.eq

theorem right_le {t v : W} (ht : cs.IsReflection t) (h : absLe cs t v) : absLe cs (t * v) v ∧ reflLength cs (t * v) + 1 = reflLength cs v := by
  have h1 := (RlApi.absLe_reflection_iff cs ht v).mp h
  refine ⟨?_, h1⟩
  rw [RlApi.absLe_iff]
  have e : (t * v)⁻¹ * v = v⁻¹ * t⁻¹ * v⁻¹⁻¹ := by group
  rw [e, RlApi.reflLength_conj, RlApi.reflLength_inv, RlApi.reflLength_of_isReflection cs ht]; exact h1

theorem Rising.tail (hL : LevelsL1 χ) {v : W} {L : List (B →₀ ℝ)} (h : Rising cs χ v L) {t : B →₀ ℝ} (ht : t ∈ L)
    (hlow : ∀ a ∈ L, lvl χ t ≤ lvl χ a) : Rising cs χ (rootRefl cs t * v) (L.erase t) := by
  have hr := h.root hL ht
  refine ⟨fun a ha => h.lv a (List.mem_of_mem_erase ha), h.mono.sublist List.erase_sublist, ?_, ?_⟩
  · have := prod_front (cs := cs) hL (h.lv t ht) L h.lv h.mono hlow ht
    rw [h.prod] at this
    rw [this, ← mul_assoc, RootApi.rootRefl_mul_self cs hr, one_mul]
  · have h1 := (right_le (RootApi.isReflection_rootRefl cs hr) (h.le hL ht)).2
    rw [List.length_erase_of_mem ht, h.len]; omega

/-- **uniqueness of the rising factorisation** -/
theorem Rising.unique (hL : LevelsL1 χ) (n : ℕ) : ∀ (v : W), reflLength cs v = n → absLe cs v (cox χ) → ∀ L L' : List (B →₀ ℝ),
    Rising cs χ v L → Rising cs χ v L' → ∀ a, a ∈ L ↔ a ∈ L' := by
  induction n with
  | zero =>
    intro v hn _ L L' h h' a
    have h1 : L = [] := List.length_eq_zero_iff.mp (by rw [h.len, hn])
    have h2 : L' = [] := List.length_eq_zero_iff.mp (by rw [h'.len, hn])
    rw [h1, h2]
  | succ n ih =>
    have key : ∀ (v : W), reflLength cs v = n + 1 → absLe cs v (cox χ) → ∀ (t : B →₀ ℝ) (L L' : List (B →₀ ℝ)),
        Rising cs χ v L → Rising cs χ v L' → t ∈ L → (∀ a ∈ L, lvl χ t ≤ lvl χ a) → (∀ a ∈ L', lvl χ t ≤ lvl χ a) → ∀ a, a ∈ L ↔ a ∈ L' := by
      intro v hn hv t L L' h h' ht h1 h2 a
      have ht' : t ∈ L' := h'.mem hL hv (h.lv t ht) (h.le hL ht) h2
      have h3 := right_le (RootApi.isReflection_rootRefl cs (h.root hL ht)) (h.le hL ht)
      have h4 := ih (rootRefl cs t * v) (by omega) (RlApi.absLe_trans cs h3.1 hv) _ _ (h.tail hL ht h1) (h'.tail hL ht' h2) a
      by_cases hat : a = t
      · subst hat; exact ⟨fun _ => ht', fun _ => ht⟩
      · rwa [List.mem_erase_of_ne hat, List.mem_erase_of_ne hat] at h4
    intro v hn hv L L' h h' a
    have ne : ∀ {L : List (B →₀ ℝ)}, Rising cs χ v L → ∃ t L1, L = t :: L1 ∧ ∀ a ∈ L, lvl χ t ≤ lvl χ a := by
      intro L h
      cases L with
      | nil => have := h.len; simp at this; omega
      | cons t L1 =>
        refine ⟨t, L1, rfl, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_rfl
        · exact (List.pairwise_cons.mp h.mono).1 a ha
    obtain ⟨t, L1, e1, h1⟩ := ne h
    obtain ⟨t', L1', e1', h1'⟩ := ne h'
    rcases le_total (lvl χ t) (lvl χ t') with h2 | h2
    · exact key v hn hv t L L' h h' (by rw [e1]; simp) h1 (fun a ha => h2.trans (h1' a ha)) a
    · exact (key v hn hv t' L' L h' h (by rw [e1']; simp) h1' (fun a ha => h2.trans (h1 a ha)) a).symm

/-- each reflection belongs to a root of a level `1, ..., h` -/
theorem exists_lv (hL : LevelsL1 χ) {t : W} (ht : cs.IsReflection t) : ∃ a, Lv χ a ∧ rootRefl cs a = t := by
  have key : ∀ r ∈ roots cs, IsNonneg r → ∃ a, Lv χ a ∧ rootRefl cs a = rootRefl cs r := by
    intro r hr hp
    have h1 : r ∈ aPos cs := (F16.mem_aPos cs r).mpr (Or.inl ⟨hr, hp⟩)
    obtain ⟨i, hi, h2⟩ := Levels.exists_mem_lev cs χ hL h1
    have h3 : ∀ j, r ≠ -simpleRoot j := by
      intro j h; have := hp j
      rw [h, Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at this; linarith
    have h4 : i ≠ 0 := by
      rintro rfl; obtain ⟨j, _, h⟩ := (Levels.mem_lev_zero_iff χ r).mp h2; exact h3 j h
    have h5 : i ≠ χ.order + 1 := by
      rintro rfl
      obtain ⟨_, h6⟩ := F47.Shared.top_levels cs χ hL
      rw [h6] at h2; obtain ⟨j, _, h⟩ := h2; exact h3 j h
    refine ⟨r, ?_, rfl⟩
    unfold Lv; rw [lvl_eq cs χ hL hi h2]; exact ⟨by omega, by omega, h2⟩
  obtain ⟨r, hr, rfl⟩ := RootApi.exists_root_of_isReflection cs ht
  rcases (F9.Glue.root_nonneg_or_nonpos cs r hr).1 with h | h
  · exact key r hr h
  · have h1 : -r ∈ roots cs := (F16.Glue.neg_mem_roots_iff cs r).mpr hr
    obtain ⟨a, h2, h3⟩ := key (-r) h1 (fun i => by rw [Finsupp.neg_apply]; have := h i; linarith)
    exact ⟨a, h2, by rw [h3, RootApi.rootRefl_neg cs hr]⟩

/-- **existence of the rising factorisation** (take the lowest reflection first) -/
theorem Rising.exists (hL : LevelsL1 χ) (n : ℕ) : ∀ v : W, reflLength cs v = n → ∃ L, Rising cs χ v L := by
  induction n with
  | zero =>
    intro v hn
    refine ⟨[], by simp, by simp, ?_, by simp [hn]⟩
    simp [(RlApi.reflLength_eq_zero_iff cs v).mp hn]
  | succ n ih =>
    intro v hn
    have hne : ∃ k a, Lv χ a ∧ absLe cs (rootRefl cs a) v ∧ lvl χ a = k := by
      obtain ⟨ts, h1, h2, h3⟩ := RlApi.exists_list_reflLength cs v
      cases ts with
      | nil => simp at h1; omega
      | cons t ts =>
        obtain ⟨a, ha, h4⟩ := exists_lv hL (h2 t (by simp))
        refine ⟨_, a, ha, ?_, rfl⟩
        have := (Subw.subword cs (t :: ts) [t] h2 (by rw [h3, h1]) (by simp)).2
        rw [h3, List.prod_singleton] at this; rwa [h4]
    obtain ⟨a, ha, hav, hk⟩ := Nat.find_spec hne
    have hmin : ∀ b, Lv χ b → absLe cs (rootRefl cs b) v → lvl χ a ≤ lvl χ b := by
      intro b hb hbv; rw [hk]; exact Nat.find_min' hne ⟨b, hb, hbv, rfl⟩
    have har : a ∈ roots cs := lev_root cs χ hL (by have := ha.2.1; omega) ha.2.2
    have h1 := right_le (RootApi.isReflection_rootRefl cs har) hav
    obtain ⟨L, hR⟩ := ih (rootRefl cs a * v) (by omega)
    refine ⟨a :: L, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hR.lv b hb
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hmin b (hR.lv b hb) (RlApi.absLe_trans cs (hR.le hL hb) h1.1), hR.mono⟩
    · rw [List.map_cons, List.prod_cons, hR.prod, ← mul_assoc, RootApi.rootRefl_mul_self cs har, one_mul]
    · rw [List.length_cons, hR.len]; omega

end RT

namespace RT

open Finset F16 F48

open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

local notation "bf" => F16.CoxeterMatrix.geometricForm

/-- the slice `T_i`: the reflections of the roots of the level `i mod h` -/
noncomputable def Ts {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : ℕ) : Finset W :=
  univ.filter fun t => ∃ a ∈ lev χ (i % χ.order), rootRefl cs a = t

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem mem_Ts_lev (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {i : ℕ} (hi : i ≤ χ.order + 1) (t : W) :
    t ∈ Ts χ i ↔ ∃ a ∈ lev χ i, rootRefl cs a = t := by
  unfold Ts
  rw [mem_filter, and_iff_right (mem_univ _)]
  obtain ⟨h3, h4⟩ := F47.Shared.top_levels cs χ hL
  have hneg : ∀ j, rootRefl cs (-simpleRoot j) = rootRefl cs (simpleRoot j) := fun j =>
    RootApi.rootRefl_neg cs (F16.Glue.simpleRoot_mem_roots cs j)
  rcases Nat.lt_or_ge i χ.order with h | h
  · rw [Nat.mod_eq_of_lt h]
  · rcases Nat.lt_or_ge χ.order i with h5 | h5
    · have : i = χ.order + 1 := by omega
      subst this
      rw [show χ.order + 1 = 1 + χ.order by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), add_comm 1, h4]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨j, hj, rfl⟩ := (Levels.mem_lev_one_iff χ a).mp ha
        exact ⟨_, ⟨j, hj, rfl⟩, hneg j⟩
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨simpleRoot j, (Levels.mem_lev_one_iff χ _).mpr ⟨j, hj, rfl⟩, (hneg j).symm⟩
    · have : i = χ.order := by omega
      subst this
      rw [Nat.mod_self, h3]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨j, hj, rfl⟩ := (Levels.mem_lev_zero_iff χ a).mp ha
        exact ⟨_, ⟨j, hj, rfl⟩, (hneg j).symm⟩
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨-simpleRoot j, (Levels.mem_lev_zero_iff χ _).mpr ⟨j, hj, rfl⟩, hneg j⟩

theorem Ts_period (i : ℕ) : Ts χ (i + χ.order) = Ts χ i := by unfold Ts; rw [Nat.add_mod_right]

theorem Ts_mod {i j : ℕ} (h : i ≡ j [MOD χ.order]) : Ts χ i = Ts χ j := by unfold Ts; rw [show i % χ.order = j % χ.order from h]

theorem Ts_conj_c (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (i : ℕ) :
    (Ts χ i).image (fun t => cox χ * t * (cox χ)⁻¹) = Ts χ (i + 2) := by
  have hp : i % χ.order < χ.order := Nat.mod_lt _ (by omega)
  have e1 : Ts χ i = Ts χ (i % χ.order) := Ts_mod (Nat.mod_modEq _ _).symm
  have e2 : Ts χ (i + 2) = Ts χ (i % χ.order + 2) := Ts_mod ((Nat.mod_modEq _ _).symm.add_right 2)
  rw [e1, e2]
  ext t
  rw [mem_image, mem_Ts_lev hL h2 (by omega)]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_Ts_lev hL h2 (by omega) s).mp hs
    exact ⟨_, (Levels.mem_lev_add_two_iff cs χ hL (by omega) _).mpr ⟨a, ha, rfl⟩,
      RootApi.rootRefl_conj cs (lev_root cs χ hL (by omega) ha) _⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Levels.mem_lev_add_two_iff cs χ hL (by omega) _).mp hb
    exact ⟨rootRefl cs a, (mem_Ts_lev hL h2 (by omega) _).mpr ⟨a, ha, rfl⟩, (RootApi.rootRefl_conj cs (lev_root cs χ hL (by omega) ha) _).symm⟩

theorem Ts_conj_pow (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (m i : ℕ) :
    (Ts χ i).image (fun t => cox χ ^ m * t * (cox χ ^ m)⁻¹) = Ts χ (i + 2 * m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [show i + 2 * (m + 1) = i + 2 * m + 2 by ring, ← Ts_conj_c hL h2, ← ih, image_image]
    congr 1; funext t; simp only [Function.comp]; rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]

/-- the products of the subsets of one slice -/
theorem slice_basic (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (i : ℕ) {X : Finset W} (hX : X ⊆ Ts χ i) :
    absLe cs (pi X) (cox χ) ∧ reflLength cs (pi X) = X.card := by
  have h1 : ∀ t : W, ∃ a, t ∈ Ts χ i → a ∈ lev χ (i % χ.order) ∧ rootRefl cs a = t := by
    intro t
    by_cases h : t ∈ Ts χ i
    · obtain ⟨a, ha⟩ := (mem_filter.mp h).2; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using h1
  have hp : i % χ.order ≤ χ.order + 1 := by have := Nat.mod_lt i (show 0 < χ.order by omega); omega
  have hmem : ∀ t ∈ X.toList, t ∈ Ts χ i := fun t ht => hX (mem_toList.mp ht)
  have e1 : (X.toList.map ρ).map (rootRefl cs) = X.toList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id X.toList]
    exact List.map_congr_left fun t ht => (hρ t (hmem t ht)).2
  have := Bw39.bw39 cs χ (X.toList.map ρ) (by
    intro a ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact lev_root cs χ hL hp (hρ t (hmem t ht)).1) (by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ X.nodup_toList
    intro s t hs ht hne
    refine (sign_law' cs χ hL le_rfl hp (hρ t (hmem t ht)).1 (hρ s (hmem s hs)).1 ?_).2 rfl
    intro h; apply hne; rw [← (hρ s (hmem s hs)).2, ← (hρ t (hmem t ht)).2, h])
  rw [e1, List.length_map, length_toList] at this
  exact this

theorem slice_comm (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (i : ℕ) : ∀ s ∈ Ts χ i, ∀ t ∈ Ts χ i, Commute s t := by
  intro s hs t ht
  obtain ⟨a, ha, rfl⟩ := (mem_filter.mp hs).2
  obtain ⟨b, hb, rfl⟩ := (mem_filter.mp ht).2
  have hp : i % χ.order ≤ χ.order + 1 := by have := Nat.mod_lt i (show 0 < χ.order by omega); omega
  exact (Levels.levc cs χ hL _ hp a b ha hb).2

theorem slice_sq (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (i : ℕ) : ∀ s ∈ Ts χ i, s * s = 1 := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := (mem_filter.mp hs).2
  have hp : i % χ.order ≤ χ.order + 1 := by have := Nat.mod_lt i (show 0 < χ.order by omega); omega
  exact RootApi.rootRefl_mul_self cs (lev_root cs χ hL hp ha)

theorem prod_same (hL : LevelsL1 χ) (n : ℕ) : ∀ L L' : List (B →₀ ℝ), L.length = n → (∀ a ∈ L, Lv χ a) →
    L.Pairwise (fun a b => lvl χ a ≤ lvl χ b) → L'.Pairwise (fun a b => lvl χ a ≤ lvl χ b) → L.Nodup → L'.Nodup →
    (∀ a, a ∈ L ↔ a ∈ L') → (L.map (rootRefl cs)).prod = (L'.map (rootRefl cs)).prod := by
  induction n with
  | zero =>
    intro L L' hn _ _ _ _ _ hm
    have h1 : L = [] := List.length_eq_zero_iff.mp hn
    subst h1
    have : L' = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using (hm a).mpr ha
    rw [this]
  | succ n ih =>
    intro L L' hn hlv m m' nd nd' hm
    cases L with
    | nil => simp at hn
    | cons t L =>
      have ht' : t ∈ L' := (hm t).mp (by simp)
      have hlow : ∀ a ∈ L', lvl χ t ≤ lvl χ a := by
        intro a ha
        rcases List.mem_cons.mp ((hm a).mpr ha) with rfl | h
        · exact le_rfl
        · exact (List.pairwise_cons.mp m).1 a h
      rw [prod_front hL (hlv t (by simp)) L' (fun a ha => hlv a ((hm a).mpr ha)) m' hlow ht', List.map_cons, List.prod_cons]
      congr 1
      refine ih L (L'.erase t) (by simpa using hn) (fun a ha => hlv a (by simp [ha])) (List.pairwise_cons.mp m).2
        (m'.sublist List.erase_sublist) (List.nodup_cons.mp nd).2 (nd'.erase t) ?_
      intro a
      rw [nd'.mem_erase_iff, ← hm a, List.mem_cons]
      constructor
      · intro h; exact ⟨fun h1 => (List.nodup_cons.mp nd).1 (h1 ▸ h), Or.inr h⟩
      · rintro ⟨h1, h | h⟩; exacts [absurd h h1, h]

/-- the canonical list of a family of subsets of the slices `h, h - 1, ..., 1` -/
theorem family_list (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Y : Fin χ.order → Finset W) (hY : ∀ j : Fin χ.order, Y j ⊆ Ts χ (χ.order - j)) :
    ∃ L : List (B →₀ ℝ), (∀ a ∈ L, Lv χ a) ∧ L.Pairwise (fun a b => lvl χ a ≤ lvl χ b) ∧ L.Nodup ∧
      (L.map (rootRefl cs)).prod = rpr (fun j => pi (Y j)) ∧ L.length = ∑ j, (Y j).card ∧
      ∀ (j : Fin χ.order) t, t ∈ Y j ↔ ∃ a ∈ L, lvl χ a = χ.order - j ∧ rootRefl cs a = t := by
  have h1 : ∀ (j : Fin χ.order) (t : W), ∃ a, t ∈ Y j → a ∈ lev χ (χ.order - j) ∧ rootRefl cs a = t := by
    intro j t
    by_cases h : t ∈ Y j
    · obtain ⟨a, ha, h3⟩ := (mem_Ts_lev hL h2 (by omega) t).mp (hY j h); exact ⟨a, fun _ => ⟨ha, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using h1
  have hlv : ∀ (j : Fin χ.order) (t : W), t ∈ Y j → lvl χ (ρ j t) = χ.order - j ∧ Lv χ (ρ j t) := by
    intro j t ht
    have h3 := (hρ j t ht).1
    have h4 := lvl_eq cs χ hL (i := χ.order - j) (by omega) h3
    have := j.2
    exact ⟨h4, by unfold Lv; rw [h4]; exact ⟨by omega, by omega, h3⟩⟩
  set LL : List (List (B →₀ ℝ)) := (List.ofFn fun j : Fin χ.order => (Y j).toList.map (ρ j)).reverse with hLL
  have hmem : ∀ a, a ∈ LL.flatten ↔ ∃ j, ∃ t ∈ Y j, ρ j t = a := by
    intro a
    rw [List.mem_flatten]
    constructor
    · rintro ⟨l, hl, ha⟩
      rw [hLL, List.mem_reverse, List.mem_ofFn] at hl
      obtain ⟨j, rfl⟩ := hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact ⟨j, t, mem_toList.mp ht, rfl⟩
    · rintro ⟨j, t, ht, rfl⟩
      exact ⟨_, by rw [hLL, List.mem_reverse, List.mem_ofFn]; exact ⟨j, rfl⟩, List.mem_map_of_mem (mem_toList.mpr ht)⟩
  refine ⟨LL.flatten, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, t, ht, rfl⟩ := (hmem a).mp ha
    exact (hlv j t ht).2
  · rw [List.pairwise_flatten]
    constructor
    · intro l hl
      rw [hLL, List.mem_reverse, List.mem_ofFn] at hl
      obtain ⟨j, rfl⟩ := hl
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (Y j).nodup_toList
      intro s t hs ht _
      rw [(hlv j s (mem_toList.mp hs)).1, (hlv j t (mem_toList.mp ht)).1]
    · rw [hLL, List.pairwise_reverse, List.pairwise_ofFn]
      intro i j hij a ha b hb
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rw [(hlv j s (mem_toList.mp hs)).1, (hlv i t (mem_toList.mp ht)).1]
      have : (i : ℕ) < j := hij
      omega
  · rw [List.nodup_flatten]
    constructor
    · intro l hl
      rw [hLL, List.mem_reverse, List.mem_ofFn] at hl
      obtain ⟨j, rfl⟩ := hl
      refine List.Nodup.map_on ?_ (Y j).nodup_toList
      intro s hs t ht h
      rw [← (hρ j s (mem_toList.mp hs)).2, ← (hρ j t (mem_toList.mp ht)).2, h]
    · rw [hLL, List.pairwise_reverse, List.pairwise_ofFn]
      intro i j hij
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro a ha hb
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, ht, h⟩ := List.mem_map.mp hb
      have h3 := (hlv j s (mem_toList.mp hs)).1
      have h4 := (hlv i t (mem_toList.mp ht)).1
      rw [h] at h4
      have : (i : ℕ) < j := hij
      have := j.2
      omega
  · rw [List.map_flatten, List.prod_flatten, List.map_map, hLL, List.map_reverse, List.map_ofFn]
    unfold rpr
    congr 2
    apply List.ofFn_inj.mpr
    funext j
    simp only [Function.comp]
    unfold pi
    rw [List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id (Y j).toList]
    exact List.map_congr_left fun t ht => (hρ j t (mem_toList.mp ht)).2
  · rw [List.length_flatten, hLL, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => by simp
  · intro j t
    constructor
    · intro ht; exact ⟨ρ j t, (hmem _).mpr ⟨j, t, ht, rfl⟩, (hlv j t ht).1, (hρ j t ht).2⟩
    · rintro ⟨a, ha, h3, h4⟩
      obtain ⟨i, s, hs, rfl⟩ := (hmem a).mp ha
      have h5 := (hlv i s hs).1
      have : i = j := by ext; have := i.2; have := j.2; omega
      subst this
      rw [← h4, (hρ i s hs).2]; exact hs

/-- **the rising factorisation** -/
theorem rising_family (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {v : W} (hv : absLe cs v (cox χ)) :
    ∃! Y : Fin χ.order → Finset W, (∀ j : Fin χ.order, Y j ⊆ Ts χ (χ.order - j)) ∧ rpr (fun j => pi (Y j)) = v ∧
      ∑ j, (Y j).card = reflLength cs v := by
  obtain ⟨L, hR⟩ := Rising.exists hL _ v rfl
  have hnd : L.Nodup := (hR.pair hL hv).imp fun h => h.1
  let Y : Fin χ.order → Finset W := fun j => (L.toFinset.filter fun a => lvl χ a = χ.order - j).image (rootRefl cs)
  have hYm : ∀ (j : Fin χ.order) t, t ∈ Y j ↔ ∃ a ∈ L, lvl χ a = χ.order - j ∧ rootRefl cs a = t := by
    intro j t; simp only [Y, mem_image, mem_filter, List.mem_toFinset, and_assoc]
  have hYs : ∀ j : Fin χ.order, Y j ⊆ Ts χ (χ.order - j) := by
    intro j t ht
    obtain ⟨a, ha, h3, rfl⟩ := (hYm j t).mp ht
    exact (mem_Ts_lev hL h2 (by omega) _).mpr ⟨a, h3 ▸ (hR.lv a ha).2.2, rfl⟩
  have hinj : ∀ a b, Lv χ a → Lv χ b → rootRefl cs a = rootRefl cs b → a = b := by
    intro a b ha hb h
    have h3 := ha.2.1; have h4 := hb.2.1
    exact root_inj (lev_root cs χ hL (by omega) ha.2.2) (lev_root cs χ hL (by omega) hb.2.2)
      (lev_nonneg cs χ hL ha.1 h3 ha.2.2) (lev_nonneg cs χ hL hb.1 h4 hb.2.2) h
  obtain ⟨L1, a1, a2, a3, a4, a5, a6⟩ := family_list hL h2 Y hYs
  have hsame : ∀ a, a ∈ L ↔ a ∈ L1 := by
    intro a
    constructor
    · intro ha
      have h3 := hR.lv a ha
      have hj : χ.order - lvl χ a < χ.order := by have := h3.1; have := h3.2.1; omega
      have h4 : lvl χ a = χ.order - ((⟨χ.order - lvl χ a, hj⟩ : Fin χ.order) : ℕ) := by have := h3.2.1; simp only []; omega
      obtain ⟨b, hb, _, h6⟩ := (a6 ⟨_, hj⟩ (rootRefl cs a)).mp ((hYm _ _).mpr ⟨a, ha, h4, rfl⟩)
      rw [← hinj b a (a1 b hb) h3 h6]; exact hb
    · intro ha
      have h3 := a1 a ha
      have hj : χ.order - lvl χ a < χ.order := by have := h3.1; have := h3.2.1; omega
      have h4 : lvl χ a = χ.order - ((⟨χ.order - lvl χ a, hj⟩ : Fin χ.order) : ℕ) := by have := h3.2.1; simp only []; omega
      obtain ⟨b, hb, _, h6⟩ := (hYm ⟨_, hj⟩ (rootRefl cs a)).mp ((a6 _ _).mpr ⟨a, ha, h4, rfl⟩)
      rw [← hinj b a (hR.lv b hb) h3 h6]; exact hb
  refine ⟨Y, ⟨hYs, ?_, ?_⟩, ?_⟩
  · rw [← a4, ← prod_same hL _ L L1 rfl hR.lv hR.mono a2 hnd a3 hsame, hR.prod]
  · rw [← a5, ← hR.len]
    exact ((List.perm_ext_iff_of_nodup hnd a3).mpr hsame).length_eq.symm
  · rintro Y' ⟨b1, b2, b3⟩
    obtain ⟨L', c1, c2, c3, c4, c5, c6⟩ := family_list hL h2 Y' b1
    have hR' : Rising cs χ v L' := ⟨c1, c2, by rw [c4, b2], by rw [c5, b3]⟩
    have := Rising.unique hL _ v rfl hv L L' hR hR'
    funext j; ext t
    rw [c6, hYm]; simp only [this]

/-- the data of the interval algebra: reflection length and the elements of `[1, c]` that commute with `τ` -/
noncomputable def Dc (cs : CoxeterSystem M W) (χ : Bicolouring cs) (τ : W) : Dat W where
  l := reflLength cs
  P p := absLe cs p (cox χ) ∧ τ * p * τ⁻¹ = p
  l_one := RlApi.reflLength_one cs
  l_zero x h := (RlApi.reflLength_eq_zero_iff cs x).mp h
  tri := RlApi.reflLength_mul_le cs
  P_one := ⟨RlApi.absLe_one_left cs _, by group⟩
  clR p v hv hp h := by
    refine ⟨RlApi.absLe_trans cs ?_ hv.1, ?_⟩
    · rw [RlApi.absLe_iff, show (v * p⁻¹)⁻¹ * v = p by group]; omega
    · calc τ * (v * p⁻¹) * τ⁻¹ = (τ * v * τ⁻¹) * (τ * p * τ⁻¹)⁻¹ := by group
        _ = _ := by rw [hv.2, hp.2]
  clL p v hv hp h := by
    refine ⟨RlApi.absLe_trans cs ?_ hv.1, ?_⟩
    · rw [RlApi.absLe_iff, show (p⁻¹ * v)⁻¹ * v = v⁻¹ * p * v⁻¹⁻¹ by group, RlApi.reflLength_conj]; omega
    · calc τ * (p⁻¹ * v) * τ⁻¹ = (τ * p * τ⁻¹)⁻¹ * (τ * v * τ⁻¹) := by group
        _ = _ := by rw [hv.2, hp.2]

theorem conj_inj (τ : W) : Function.Injective fun t : W => τ * t * τ⁻¹ := fun x y h => by simpa using h

theorem stab_iff (τ : W) (X : Finset W) : Stab τ X ↔ X.image (fun t => τ * t * τ⁻¹) = X := by
  constructor
  · intro h
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ (conj_inj τ)])
    intro s hs; obtain ⟨t, ht, rfl⟩ := mem_image.mp hs; exact h t ht
  · intro h t ht; rw [← h]; exact mem_image_of_mem _ ht

theorem isSlice (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (τ : W) (i : ℕ) : IsSlice (Dc cs χ τ) τ (Ts χ i) where
  comm := slice_comm hL h2 i
  sq := slice_sq hL h2 i
  len X hX := (slice_basic hL h2 i hX).2
  mem X hX hst := ⟨(slice_basic hL h2 i hX).1, by
    rw [← pi_conj X (fun s hs t ht => slice_comm hL h2 i s (hX hs) t (hX ht)) τ, (stab_iff τ X).mp hst]⟩

theorem rpr_conj (τ : W) {m : ℕ} (y : Fin m → W) : rpr (fun j => τ * y j * τ⁻¹) = τ * rpr y * τ⁻¹ := by
  unfold rpr
  have : (List.ofFn fun j => τ * y j * τ⁻¹) = (List.ofFn y).map (fun t => τ * t * τ⁻¹) := by rw [List.map_ofFn]; rfl
  rw [this, ← List.map_reverse, RlApi.prod_map_conj_aux]

theorem rising_stab (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (τ : W) (hτ : ∀ i, (Ts χ i).image (fun t => τ * t * τ⁻¹) = Ts χ i)
    {v : W} (hv : (Dc cs χ τ).P v) :
    ∃! Y : Fin χ.order → Finset W, (∀ j : Fin χ.order, Y j ∈ Ss τ (Ts χ (χ.order - j))) ∧ rpr (fun j => pi (Y j)) = v ∧
      ∑ j, (Y j).card = (Dc cs χ τ).l v := by
  obtain ⟨Y, ⟨h1, h3, h4⟩, hu⟩ := rising_family hL h2 hv.1
  refine ⟨Y, ⟨?_, h3, h4⟩, ?_⟩
  · have h5 := hu (fun j => (Y j).image fun t => τ * t * τ⁻¹) ⟨?_, ?_, ?_⟩
    · intro j
      rw [Ss, mem_filter, mem_powerset, stab_iff]
      exact ⟨h1 j, congrFun h5 j⟩
    · intro j; dsimp only; rw [← hτ]; exact image_subset_image (h1 j)
    · have : (fun j => pi ((Y j).image fun t => τ * t * τ⁻¹)) = fun j => τ * pi (Y j) * τ⁻¹ := by
        funext j; exact pi_conj _ (fun s hs t ht => slice_comm hL h2 _ s (h1 j hs) t (h1 j ht)) τ
      rw [this, rpr_conj, h3]; exact hv.2
    · rw [← h4]; exact Finset.sum_congr rfl fun j _ => card_image_of_injective _ (conj_inj τ)
  · rintro Y' ⟨b1, b2, b3⟩
    refine hu Y' ⟨fun j => ?_, b2, b3⟩
    have := b1 j; rw [Ss, mem_filter, mem_powerset] at this; exact this.1

end RT

namespace RT

open Finset F16 F48 Conj86

open scoped Classical

theorem card_coset {G : Type} [Group G] [Fintype G] {γ : Type*} (H : Subgroup G) (S : Finset G) (f : G → γ)
    (hf : ∀ u ∈ S, ∀ v, f v = f u ↔ u⁻¹ * v ∈ H) (hS : ∀ u ∈ S, ∀ v, u⁻¹ * v ∈ H → v ∈ S) :
    S.card = (S.image f).card * Nat.card H := by
  rw [Finset.card_eq_sum_card_image f S, Finset.sum_const_nat]
  intro y hy
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun v _ => u⁻¹ * v) ?_ ?_ ?_
  · intro v hv; rw [mem_filter] at hv; exact mem_filter.mpr ⟨mem_univ _, (hf u hu v).mp hv.2⟩
  · intro a _ b _ h; simpa using h
  · intro v hv
    have hv := (mem_filter.mp hv).2
    refine ⟨u * v, ?_, by group⟩
    have h1 : u⁻¹ * (u * v) ∈ H := by simpa using hv
    exact mem_filter.mpr ⟨hS u hu _ h1, (hf u hu _).mpr h1⟩

section Seq

variable {G : Type} [Group G]

/-- `F (n-1) * ... * F 0` -/
def PP (F : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => F n * PP F n

theorem PP_add (F : ℕ → G) (m n : ℕ) : PP F (m + n) = PP (fun i => F (m + i)) n * PP F m := by
  induction n with
  | zero => simp [PP]
  | succ n ih => rw [← add_assoc, PP, ih, PP, mul_assoc]

theorem PP_congr {F F' : ℕ → G} {n : ℕ} (h : ∀ i < n, F i = F' i) : PP F n = PP F' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PP, PP, h n (by omega), ih fun i hi => h i (by omega)]

theorem PP_conj (F : ℕ → G) (g : G) (n : ℕ) : PP (fun i => g * F i * g⁻¹) n = g * PP F n * g⁻¹ := by
  induction n with
  | zero => simp [PP]
  | succ n ih => rw [PP, PP, ih]; group

theorem rpr_eq_PP {m : ℕ} (y : Fin m → G) (F : ℕ → G) (h : ∀ i : Fin m, F i = y i) : rpr y = PP F m := by
  unfold rpr
  induction m with
  | zero => simp [PP]
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.prod_append, PP, ih (fun i => y i.castSucc) (fun i => h i.castSucc)]
    have := h (Fin.last m)
    rw [Fin.val_last] at this
    rw [this]; simp

/-- the extension of a sequence of `t` elements with multiplier `g` -/
def ext (g : G) (t : ℕ) (z : ℕ → G) (i : ℕ) : G := g ^ (i / t) * z (i % t) * (g ^ (i / t))⁻¹

theorem ext_lt (g : G) {t : ℕ} (z : ℕ → G) {i : ℕ} (h : i < t) : ext g t z i = z i := by
  unfold ext; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp

theorem ext_add (g : G) {t : ℕ} (ht : 0 < t) (z : ℕ → G) (i : ℕ) : ext g t z (i + t) = g * ext g t z i * g⁻¹ := by
  unfold ext; rw [Nat.add_div_right _ ht, Nat.add_mod_right, pow_succ']; group

theorem per_mul {F : ℕ → G} {g : G} {t : ℕ} (h : ∀ i, F (i + t) = g * F i * g⁻¹) (k i : ℕ) :
    F (i + k * t) = g ^ k * F i * (g ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, h, ih, pow_succ']; group

theorem per_ext {F F' : ℕ → G} {g : G} {t : ℕ} (ht : 0 < t) (h : ∀ i, F (i + t) = g * F i * g⁻¹)
    (h' : ∀ i, F' (i + t) = g * F' i * g⁻¹) (h0 : ∀ i < t, F i = F' i) (i : ℕ) : F i = F' i := by
  have := per_mul h (i / t) (i % t)
  have h2 := per_mul h' (i / t) (i % t)
  rw [mul_comm (i / t) t, Nat.mod_add_div] at this h2
  rw [this, h2, h0 _ (Nat.mod_lt _ ht)]

theorem PP_per {F : ℕ → G} {g : G} {t : ℕ} (h : ∀ i, F (i + t) = g * F i * g⁻¹) (k : ℕ) : PP F (k * t) = qprod g k (PP F t) := by
  induction k with
  | zero => simp [PP, qprod]
  | succ k ih =>
    rw [Nat.succ_mul, PP_add, ih, qprod, ← PP_conj]
    congr 1
    exact PP_congr fun i _ => by rw [add_comm, per_mul h]

theorem qprod_pow (c q : G) (l : ℕ) : qprod c l q = c ^ l * (c⁻¹ * q) ^ l := by
  induction l with
  | zero => simp [qprod]
  | succ l ih =>
    rw [qprod, ih, pow_succ c l, pow_succ' (c⁻¹ * q) l]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

/-- `alpha(q) p = alpha^r(p) q` for `q = qprod a r p` -/
theorem qprod_succ' (a p : G) (r : ℕ) : a * qprod a r p * a⁻¹ * p = a ^ r * p * (a ^ r)⁻¹ * qprod a r p := by
  induction r with
  | zero => simp [qprod]
  | succ r ih =>
    calc a * qprod a (r + 1) p * a⁻¹ * p
        = a ^ (r + 1) * p * (a ^ (r + 1))⁻¹ * (a * qprod a r p * a⁻¹ * p) := by rw [qprod, pow_succ']; group
      _ = _ := by rw [ih, qprod]

end Seq

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

/-- the pointwise stabiliser of the fixed space of `x` -/
def Par (cs : CoxeterSystem M W) (x : W) : Subgroup W where
  carrier := {u | ∀ v : B →₀ ℝ, σr cs x v = v → σr cs u v = v}
  mul_mem' := fun {a b} ha hb v hv => by rw [F16.Glue.geometricRepresentation_mul_apply, hb v hv, ha v hv]
  one_mem' := fun v _ => F16.Glue.geometricRepresentation_one_apply cs v
  inv_mem' := fun {a} ha v hv => by
    have := ha v hv
    conv_lhs => rw [← this]
    rw [F16.Glue.geometricRepresentation_inv_apply_apply]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem self_mem_Par (x : W) : x ∈ Par cs x := fun _ h => h

theorem Par_conj (Q x y : W) : y ∈ Par cs x ↔ Q * y * Q⁻¹ ∈ Par cs (Q * x * Q⁻¹) := by
  have key : ∀ Q x y : W, y ∈ Par cs x → Q * y * Q⁻¹ ∈ Par cs (Q * x * Q⁻¹) := by
    intro Q x y h v hv
    simp only [F16.Glue.geometricRepresentation_mul_apply] at hv ⊢
    have h1 : σr cs x (σr cs Q⁻¹ v) = σr cs Q⁻¹ v := by
      have := congrArg (σr cs Q⁻¹) hv
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply] at this
    rw [h _ h1, F16.Glue.geometricRepresentation_apply_inv_apply]
  refine ⟨key Q x y, fun h => ?_⟩
  have := key Q⁻¹ _ _ h
  rwa [show Q⁻¹ * (Q * y * Q⁻¹) * Q⁻¹⁻¹ = y by group, show Q⁻¹ * (Q * x * Q⁻¹) * Q⁻¹⁻¹ = x by group] at this

/-- the Kreweras part of a sequence: `c = y_{M-1} ... y_0 x` -/
noncomputable def Kx {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ} (y : Fin m → W) : W := (rpr y)⁻¹ * cox χ

/-- **Noncrossing parking functions of Fuss parameter `m`**: a factorisation `c = y_{m-1} ... y_0 x` with additive reflection
lengths, and a left coset `C = u W_x` of the parabolic subgroup `W_x` that fixes `Fix(x)` pointwise. -/
def IsPark {m : ℕ} (p : (Fin m → W) × Set W) : Prop :=
  ∑ i, reflLength cs (p.1 i) + reflLength cs (Kx χ p.1) = reflLength cs (cox χ) ∧
    ∃ u : W, p.2 = {v | u⁻¹ * v ∈ Par cs (Kx χ p.1)}

/-- **the rotation** `(y_0, ..., y_{m-1}; C) ↦ (y_1, ..., y_{m-1}, c y_0 c⁻¹; C y_0⁻¹)` -/
noncomputable def prot {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ} [NeZero m] (p : (Fin m → W) × Set W) : (Fin m → W) × Set W :=
  (fun i => if h : (i : ℕ) + 1 < m then p.1 ⟨i + 1, h⟩ else cox χ * p.1 0 * (cox χ)⁻¹, {v | v * p.1 0 ∈ p.2})

/-- the action of `w` on the coset -/
def wact {m : ℕ} (w : W) (p : (Fin m → W) × Set W) : (Fin m → W) × Set W := (p.1, {v | w⁻¹ * v ∈ p.2})

/-- the number of parking functions fixed by `w ρ^v` -/
noncomputable def parkFix (m : ℕ) [NeZero m] (v : ℕ) (w : W) : ℕ :=
  Nat.card {p : (Fin m → W) × Set W // IsPark cs χ p ∧ wact w ((prot χ)^[v] p) = p}

/-- the number of cosets of `Par x`, `x = q(p)⁻¹ c`, fixed by `w` with multiplier `(a⁻¹ p)⁻¹`; it is `0` if the face condition fails -/
noncomputable def Nw (a : W) (r : ℕ) (w p : W) : ℚ :=
  if reflLength cs (qprod a r p) = r * reflLength cs p ∧
      reflLength cs (qprod a r p) + reflLength cs ((qprod a r p)⁻¹ * cox χ) = reflLength cs (cox χ) then
    (fixCount (Par cs) w ((qprod a r p)⁻¹ * cox χ) (a⁻¹ * p) : ℚ) / Nat.card (Par cs ((qprod a r p)⁻¹ * cox χ)) else 0

variable {cs χ}

theorem prot_iter {m : ℕ} [NeZero m] (y : Fin m → W) (C : Set W) (Y : ℕ → W) (hY : ∀ i, Y (i + m) = cox χ * Y i * (cox χ)⁻¹)
    (h0 : ∀ i : Fin m, Y i = y i) (v : ℕ) : (prot χ)^[v] (y, C) = (fun i : Fin m => Y (i + v), {g | g * PP Y v ∈ C}) := by
  induction v with
  | zero => simp [PP, h0]
  | succ v ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold prot
    ext1
    · funext i
      dsimp only
      split_ifs with h
      · congr 1; ring
      · have h3 : (i : ℕ) + (v + 1) = v + m := by have := i.2; omega
        rw [h3, hY]; congr 3; simp
    · dsimp only
      ext g
      simp only [Set.mem_setOf_eq, PP, mul_assoc]
      simp

/-- the multiplier commutes with the Kreweras part -/
theorem mult_comm {a τ p : W} {r l : ℕ} (hac : Commute a (cox χ)) (hr : a ^ r = cox χ * τ⁻¹) (hp : τ * p * τ⁻¹ = p) :
    Commute (a⁻¹ * p) ((qprod a r p)⁻¹ * cox χ) := by
  have h1 := qprod_succ' a p r
  have h2 : a ^ r * p * (a ^ r)⁻¹ = cox χ * p * (cox χ)⁻¹ := by
    have h3 : τ⁻¹ * p * τ = p := by
      calc τ⁻¹ * p * τ = τ⁻¹ * (τ * p * τ⁻¹) * τ := by rw [hp]
        _ = p := by group
    rw [hr]
    calc _ = cox χ * (τ⁻¹ * p * τ) * (cox χ)⁻¹ := by group
      _ = _ := by rw [h3]
  rw [h2] at h1
  set q := qprod a r p
  have h4 : p * q⁻¹ * cox χ * p⁻¹ = a * q⁻¹ * a⁻¹ * cox χ := by
    have h5 : a * q * a⁻¹ = cox χ * p * (cox χ)⁻¹ * q * p⁻¹ := by rw [← h1]; group
    calc p * q⁻¹ * cox χ * p⁻¹ = (cox χ * p * (cox χ)⁻¹ * q * p⁻¹)⁻¹ * cox χ := by group
      _ = (a * q * a⁻¹)⁻¹ * cox χ := by rw [h5]
      _ = _ := by group
  unfold Commute SemiconjBy
  calc a⁻¹ * p * (q⁻¹ * cox χ) = a⁻¹ * (p * q⁻¹ * cox χ * p⁻¹) * p := by group
    _ = q⁻¹ * (a⁻¹ * cox χ) * p := by rw [h4]; group
    _ = q⁻¹ * (cox χ * a⁻¹) * p := by rw [hac.inv_left.eq]
    _ = _ := by group

/-- the number of fixed cosets -/
theorem coset_count (w x Bi : W) (l : ℕ) (hc : Commute Bi x) (H : W) (hH : H = Bi * (x⁻¹) ^ l) :
    ((univ.filter fun C : Set W => (∃ u : W, C = {v | u⁻¹ * v ∈ Par cs x}) ∧ {v | w⁻¹ * v * H ∈ C} = C).card : ℚ) =
      (fixCount (Par cs) w x Bi : ℚ) / Nat.card (Par cs x) := by
  have hBx : ∀ y, y ∈ Par cs x ↔ Bi * y * Bi⁻¹ ∈ Par cs x := by
    intro y; have := Par_conj cs Bi x y; rwa [hc.eq, mul_inv_cancel_right] at this
  have hx : ∀ k : ℕ, (x⁻¹) ^ k ∈ Par cs x := fun k => Subgroup.pow_mem _ (Subgroup.inv_mem _ (self_mem_Par cs x)) k
  have hcond : ∀ u : W, {v | w⁻¹ * v * H ∈ {v | u⁻¹ * v ∈ Par cs x}} = {v | u⁻¹ * v ∈ Par cs x} ↔ u⁻¹ * w * u * Bi⁻¹ ∈ Par cs x := by
    intro u
    have e1 : ∀ v, u⁻¹ * (w⁻¹ * v * H) ∈ Par cs x ↔ u⁻¹ * w⁻¹ * v * Bi ∈ Par cs x := by
      intro v; rw [hH, show u⁻¹ * (w⁻¹ * v * (Bi * x⁻¹ ^ l)) = u⁻¹ * w⁻¹ * v * Bi * x⁻¹ ^ l by group]
      exact Subgroup.mul_mem_cancel_right _ (hx l)
    have e2 : u⁻¹ * w * u * Bi⁻¹ ∈ Par cs x ↔ u⁻¹ * w⁻¹ * u * Bi ∈ Par cs x := by
      rw [← Subgroup.inv_mem_iff, hBx (u⁻¹ * w⁻¹ * u * Bi) |>.symm.symm]
      rw [show Bi * (u⁻¹ * w⁻¹ * u * Bi) * Bi⁻¹ = (u⁻¹ * w * u * Bi⁻¹)⁻¹ by group]
    rw [e2]
    constructor
    · intro h
      have : u ∈ {v | u⁻¹ * v ∈ Par cs x} := by simp [Subgroup.one_mem]
      rw [← h] at this
      exact (e1 u).mp this
    · intro h
      ext v
      simp only [Set.mem_setOf_eq]
      rw [e1]
      have e3 : u⁻¹ * w⁻¹ * v * Bi = (u⁻¹ * w⁻¹ * u * Bi) * (Bi⁻¹ * (u⁻¹ * v) * Bi) := by group
      rw [e3, Subgroup.mul_mem_cancel_left _ h, hBx, show Bi * (Bi⁻¹ * (u⁻¹ * v) * Bi) * Bi⁻¹ = u⁻¹ * v by group]
  set S : Finset W := univ.filter fun u => u⁻¹ * w * u * Bi⁻¹ ∈ Par cs x with hS
  have hf : ∀ u v : W, ({z | v⁻¹ * z ∈ Par cs x} : Set W) = {z | u⁻¹ * z ∈ Par cs x} ↔ u⁻¹ * v ∈ Par cs x := by
    intro u v
    constructor
    · intro h
      have : v ∈ ({z | v⁻¹ * z ∈ Par cs x} : Set W) := by simp [Subgroup.one_mem]
      rwa [h] at this
    · intro h; ext z
      simp only [Set.mem_setOf_eq]
      rw [show u⁻¹ * z = (u⁻¹ * v) * (v⁻¹ * z) by group, Subgroup.mul_mem_cancel_left _ h]
  have h1 := card_coset (Par cs x) S (fun u => ({v | u⁻¹ * v ∈ Par cs x} : Set W)) (fun u _ v => hf u v) (by
    intro u hu v hv
    rw [hS, mem_filter] at hu ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [← hcond, (hf u v).mpr hv, hcond]; exact hu.2)
  have h2 : (univ.filter fun C : Set W => (∃ u : W, C = {v | u⁻¹ * v ∈ Par cs x}) ∧ {v | w⁻¹ * v * H ∈ C} = C) =
      S.image (fun u => ({v | u⁻¹ * v ∈ Par cs x} : Set W)) := by
    ext C
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, h⟩; exact ⟨u, by rw [hS, mem_filter]; exact ⟨mem_univ _, (hcond u).mp h⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩; rw [hS, mem_filter] at hu; exact ⟨mem_univ _, ⟨u, rfl⟩, (hcond u).mpr hu.2⟩
  have h3 : (Nat.card (Par cs x) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [h2, eq_div_iff h3]
  unfold fixCount
  rw [← hS]
  have : ∀ (i1 i2 : DecidablePred fun u => u⁻¹ * w * u * Bi⁻¹ ∈ Par cs x), True := fun _ _ => trivial
  exact_mod_cast h1.symm

/-- the length conditions for a sequence of `r t` elements with multiplier `a` -/
theorem len_iff {a : W} {r t : ℕ} (hr : 0 < r) (z : Fin t → W) :
    r * ∑ j, reflLength cs (z j) + reflLength cs ((qprod a r (rpr z))⁻¹ * cox χ) = reflLength cs (cox χ) ↔
      ∑ j, reflLength cs (z j) = reflLength cs (rpr z) ∧ reflLength cs (qprod a r (rpr z)) = r * reflLength cs (rpr z) ∧
        reflLength cs (qprod a r (rpr z)) + reflLength cs ((qprod a r (rpr z))⁻¹ * cox χ) = reflLength cs (cox χ) := by
  have h1 : reflLength cs (qprod a r (rpr z)) ≤ r * reflLength cs (rpr z) :=
    qprod_len (reflLength cs) (RlApi.reflLength_conj cs) (RlApi.reflLength_mul_le cs) (RlApi.reflLength_one cs) a _ r
  have h2 : reflLength cs (rpr z) ≤ ∑ j, reflLength cs (z j) := by
    unfold rpr
    have : ∀ l : List W, reflLength cs l.prod ≤ (l.map (reflLength cs)).sum := by
      intro l; induction l with
      | nil => simp [RlApi.reflLength_one]
      | cons b l ih => rw [List.prod_cons, List.map_cons, List.sum_cons]; have := RlApi.reflLength_mul_le cs b l.prod; omega
    refine (this _).trans (le_of_eq ?_)
    rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]; rfl
  have h3 : reflLength cs (cox χ) ≤ reflLength cs (qprod a r (rpr z)) + reflLength cs ((qprod a r (rpr z))⁻¹ * cox χ) := by
    have := RlApi.reflLength_mul_le cs (qprod a r (rpr z)) ((qprod a r (rpr z))⁻¹ * cox χ); rwa [mul_inv_cancel_left] at this
  have h4 : r * reflLength cs (rpr z) ≤ r * ∑ j, reflLength cs (z j) := Nat.mul_le_mul_left r h2
  constructor
  · intro h
    have h5 : r * ∑ j, reflLength cs (z j) = r * reflLength cs (rpr z) := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left hr h5, by omega, by omega⟩
  · rintro ⟨e1, e2, e3⟩; rw [e1, ← e2]; exact e3

/-- **the parking count at `M = r t`, `v = l M + t`** (Lemma 6 of the source) -/
theorem park_sum {a τ : W} {r l t : ℕ} [NeZero (r * t)] (hr : 0 < r) (ht : 0 < t) (ha : a = ((cox χ) ^ l)⁻¹) (hτ : a ^ r = cox χ * τ⁻¹)
    (haτ : Commute a τ) (w : W) :
    (parkFix cs χ (r * t) (l * (r * t) + t) w : ℚ) =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin t => univ.filter (Dc cs χ τ).P),
        (if ∑ j, reflLength cs (y j) = reflLength cs (rpr y) then Nw cs χ a r w (rpr y) else 0) := by
  have hac : Commute a (cox χ) := by rw [ha]; exact ((Commute.refl (cox χ)).pow_left l).inv_left
  have hainv : a⁻¹ = cox χ ^ l := by rw [ha, inv_inv]
  have hM : 0 < r * t := Nat.mul_pos hr ht
  let toN : ∀ {m : ℕ}, (Fin m → W) → ℕ → W := fun {m} y i => if h : i < m then y ⟨i, h⟩ else 1
  have toN_fin : ∀ {m : ℕ} (y : Fin m → W) (i : Fin m), toN y i = y i := fun {m} y i => by simp only [toN, i.2, dif_pos]
  let y2 : (Fin (r * t) → W) → ℕ → W := fun y => ext (cox χ) (r * t) (toN y)
  let z2 : (Fin t → W) → ℕ → W := fun z => ext a t (toN z)
  have y2per : ∀ y i, y2 y (i + r * t) = cox χ * y2 y i * (cox χ)⁻¹ := fun y i => ext_add _ hM _ i
  have z2per : ∀ z i, z2 z (i + t) = a * z2 z i * a⁻¹ := fun z i => ext_add _ ht _ i
  have y20 : ∀ y (i : Fin (r * t)), y2 y i = y i := fun y i => by simp only [y2]; rw [ext_lt _ _ i.2, toN_fin]
  have z20 : ∀ z (i : Fin t), z2 z i = z i := fun z i => by simp only [z2]; rw [ext_lt _ _ i.2, toN_fin]
  let F1 : (Fin (r * t) → W) → Prop := fun y => ∀ i, y2 y (i + (l * (r * t) + t)) = y2 y i
  have hF1 : ∀ y, (∀ i : Fin (r * t), y2 y (i + (l * (r * t) + t)) = y i) ↔ ∀ i, y2 y (i + t) = a * y2 y i * a⁻¹ := by
    intro y
    have e1 : ∀ i, y2 y (i + (l * (r * t) + t)) = cox χ ^ l * y2 y (i + t) * (cox χ ^ l)⁻¹ := by
      intro i; rw [show i + (l * (r * t) + t) = (i + t) + l * (r * t) by ring, per_mul (y2per y)]
    have e2 : ∀ i, y2 y (i + (l * (r * t) + t)) = y2 y i ↔ y2 y (i + t) = a * y2 y i * a⁻¹ := by
      intro i; rw [e1, ← hainv, inv_inv]
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [h]; group
    constructor
    · intro h i
      rw [← e2]
      refine per_ext (F := fun i => y2 y (i + (l * (r * t) + t))) hM (fun i => ?_) (y2per y) (fun i hi => ?_) i
      · rw [show i + r * t + (l * (r * t) + t) = i + (l * (r * t) + t) + r * t by ring, y2per]
      · have := h ⟨i, hi⟩; dsimp only at this ⊢; rw [this]; exact (y20 y ⟨i, hi⟩).symm
    · intro h i; rw [(e2 i).mpr (h i), y20]
  have key : ∀ z : Fin t → W, (∀ j, τ * z j * τ⁻¹ = z j) → ∀ i, z2 z (i + r * t) = cox χ * z2 z i * (cox χ)⁻¹ := by
    intro z hz i
    rw [per_mul (z2per z), hτ]
    have h1 : τ * z2 z i * τ⁻¹ = z2 z i := by
      refine per_ext (F := fun i => τ * z2 z i * τ⁻¹) ht (fun i => ?_) (z2per z) (fun i hi => ?_) i
      · rw [z2per]
        calc τ * (a * z2 z i * a⁻¹) * τ⁻¹ = (τ * a) * z2 z i * (τ * a)⁻¹ := by group
          _ = (a * τ) * z2 z i * (a * τ)⁻¹ := by rw [haτ.eq]
          _ = _ := by group
      · have := z20 z ⟨i, hi⟩; dsimp only at this ⊢; rw [this]; exact hz _
    calc cox χ * τ⁻¹ * z2 z i * (cox χ * τ⁻¹)⁻¹ = cox χ * (τ⁻¹ * z2 z i * τ) * (cox χ)⁻¹ := by group
      _ = cox χ * (τ⁻¹ * (τ * z2 z i * τ⁻¹) * τ) * (cox χ)⁻¹ := by rw [h1]
      _ = _ := by group
  let S1 : (Fin (r * t) → W) → ℚ := fun y => ((univ.filter fun C : Set W => IsPark cs χ (y, C) ∧ wact w ((prot χ)^[l * (r * t) + t] (y, C)) = (y, C)).card : ℚ)
  have hstart : (parkFix cs χ (r * t) (l * (r * t) + t) w : ℚ) = ∑ y, S1 y := by
    unfold parkFix
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    push_cast
    exact Finset.sum_congr rfl fun y _ => by simp only [S1]; rw [Finset.card_filter]; push_cast; rfl
  have hS1 : ∀ y C, wact w ((prot χ)^[l * (r * t) + t] (y, C)) = (y, C) ↔
      (∀ i, y2 y (i + t) = a * y2 y i * a⁻¹) ∧ {v | w⁻¹ * v * PP (y2 y) (l * (r * t) + t) ∈ C} = C := by
    intro y C
    rw [prot_iter y C (y2 y) (y2per y) (y20 y)]
    unfold wact
    rw [Prod.mk.injEq, ← hF1]
    refine and_congr ⟨fun h i => congrFun h i, fun h => funext h⟩ ?_
    simp only [Set.mem_setOf_eq, mul_assoc]
  let bk : (Fin t → W) → Fin (r * t) → W := fun z i => z2 z i
  let fw : (Fin (r * t) → W) → Fin t → W := fun y j => y2 y j
  have hval : ∀ z : Fin t → W, (∀ j, τ * z j * τ⁻¹ = z j) → S1 (bk z) =
      if ∑ j, reflLength cs (z j) = reflLength cs (rpr z) then Nw cs χ a r w (rpr z) else 0 := by
    intro z hz
    have e1 : ∀ i, y2 (bk z) i = z2 z i := per_ext hM (y2per _) (key z hz) (fun i hi => y20 (bk z) ⟨i, hi⟩)
    have e1' : y2 (bk z) = z2 z := funext e1
    have e2 : PP (z2 z) t = rpr z := (rpr_eq_PP z _ (z20 z)).symm
    have e3 : rpr (bk z) = qprod a r (rpr z) := by
      rw [rpr_eq_PP (bk z) (z2 z) (fun i => rfl), PP_per (z2per z), e2]
    have hpτ : τ * rpr z * τ⁻¹ = rpr z := by rw [← rpr_conj]; congr 1; exact funext hz
    have e4 : PP (z2 z) (l * (r * t) + t) = a⁻¹ * rpr z * (((qprod a r (rpr z))⁻¹ * cox χ)⁻¹) ^ l := by
      rw [PP_add, PP_per (key z hz), qprod_pow, PP_per (z2per z), e2]
      have : PP (fun i => z2 z (l * (r * t) + i)) t = cox χ ^ l * rpr z * (cox χ ^ l)⁻¹ := by
        rw [← e2, ← PP_conj]; exact PP_congr fun i _ => by rw [add_comm, per_mul (key z hz)]
      rw [this, hainv]
      simp only [mul_inv_rev, inv_inv]; group
    have e5 : ∑ i, reflLength cs (bk z i) = r * ∑ j, reflLength cs (z j) := by
      have h1 : ∀ k : ℕ, ∑ i ∈ range (k * t), reflLength cs (z2 z i) = k * ∑ j, reflLength cs (z j) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range (fun i => reflLength cs (z2 z (k * t + i)))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_comm (k * t), per_mul (z2per z), RlApi.reflLength_conj, z20]
      rw [← h1, ← Fin.sum_univ_eq_sum_range]
    have hx : Kx χ (bk z) = (qprod a r (rpr z))⁻¹ * cox χ := by unfold Kx; rw [e3]
    have hgood : IsPark cs χ (bk z, (∅ : Set W)) ∨ True := Or.inr trivial
    simp only [S1]
    have hiff := len_iff (cs := cs) (χ := χ) (a := a) hr z
    by_cases hc : ∑ j, reflLength cs (z j) = reflLength cs (rpr z) ∧ reflLength cs (qprod a r (rpr z)) = r * reflLength cs (rpr z) ∧
        reflLength cs (qprod a r (rpr z)) + reflLength cs ((qprod a r (rpr z))⁻¹ * cox χ) = reflLength cs (cox χ)
    · rw [if_pos hc.1]
      unfold Nw
      rw [if_pos hc.2, ← coset_count w _ (a⁻¹ * rpr z) l (mult_comm (l := l) hac hτ hpτ) _ rfl]
      congr 2
      ext C
      rw [mem_filter, mem_filter, hS1, e1', e4]
      unfold IsPark
      dsimp only
      rw [e5, hx]
      constructor
      · rintro ⟨_, ⟨_, h2⟩, _, h3⟩; exact ⟨mem_univ _, h2, h3⟩
      · rintro ⟨_, h2, h3⟩; exact ⟨mem_univ _, ⟨hiff.mpr hc, h2⟩, z2per z, h3⟩
    · have h0 : (univ.filter fun C : Set W => IsPark cs χ (bk z, C) ∧ wact w ((prot χ)^[l * (r * t) + t] (bk z, C)) = (bk z, C)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro C _ ⟨⟨h1, _⟩, _⟩
        dsimp only at h1
        rw [e5, hx] at h1
        exact hc (hiff.mp h1)
      rw [h0, card_empty, Nat.cast_zero]
      split_ifs with h1
      · unfold Nw; rw [if_neg fun h2 => hc ⟨h1, h2⟩]
      · rfl
  rw [hstart]
  symm
  refine Finset.sum_bij_ne_zero (fun z _ _ => bk z) (fun z _ _ => mem_univ _) ?_ ?_ ?_
  · intro z _ _ z' _ _ h
    funext j
    have hj : (j : ℕ) < r * t := lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left t hr)
    have := congrFun h ⟨j, hj⟩
    simp only [bk] at this
    rw [← z20 z j, ← z20 z' j]; exact this
  · intro y _ hy
    have hne : (univ.filter fun C : Set W => IsPark cs χ (y, C) ∧ wact w ((prot χ)^[l * (r * t) + t] (y, C)) = (y, C)).Nonempty := by
      rw [← card_pos]
      by_contra h
      apply hy; simp only [S1]; rw [show (Finset.card _) = 0 by omega]; simp
    obtain ⟨C, hC⟩ := hne
    rw [mem_filter, hS1] at hC
    obtain ⟨_, ⟨hlen, _⟩, hper, _⟩ := hC
    have hzy : ∀ i, z2 (fw y) i = y2 y i := per_ext ht (z2per _) hper (fun i hi => z20 (fw y) ⟨i, hi⟩)
    have hbk : bk (fw y) = y := by funext i; simp only [bk]; rw [hzy, y20]
    have hzτ : ∀ j, τ * fw y j * τ⁻¹ = fw y j := by
      intro j
      have h1 := per_mul hper r j
      rw [y2per, hτ] at h1
      simp only [fw]
      have h2 : y2 y j = τ⁻¹ * y2 y j * τ := by
        calc y2 y j = (cox χ)⁻¹ * (cox χ * y2 y j * (cox χ)⁻¹) * cox χ := by group
          _ = (cox χ)⁻¹ * (cox χ * τ⁻¹ * y2 y j * (cox χ * τ⁻¹)⁻¹) * cox χ := by rw [h1]
          _ = _ := by group
      conv_lhs => rw [h2]
      group
    have hv := hval (fw y) hzτ
    rw [hbk] at hv
    refine ⟨fw y, ?_, by rw [← hv]; exact hy, hbk⟩
    rw [Fintype.mem_piFinset]
    intro j
    refine mem_filter.mpr ⟨mem_univ _, ?_, hzτ j⟩
    have hne' : ∑ j, reflLength cs (fw y j) = reflLength cs (rpr (fw y)) ∧ Nw cs χ a r w (rpr (fw y)) ≠ 0 := by
      rw [hv] at hy
      by_cases h1 : ∑ j, reflLength cs (fw y j) = reflLength cs (rpr (fw y))
      · rw [if_pos h1] at hy; exact ⟨h1, hy⟩
      · rw [if_neg h1] at hy; exact absurd rfl hy
    have hj : (j : ℕ) < r * t := lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left t hr)
    dsimp only at hlen
    have hyj : fw y j = y ⟨j, hj⟩ := y20 y ⟨j, hj⟩
    rw [hyj]
    set jj : Fin (r * t) := ⟨j, hj⟩
    have hl2 : ((List.ofFn y).reverse.map (reflLength cs)).sum = ∑ i, reflLength cs (y i) := by
      rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]; rfl
    have hmem : y jj ∈ (List.ofFn y).reverse := by rw [List.mem_reverse, List.mem_ofFn]; exact ⟨jj, rfl⟩
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
    have hprod : cox χ = l1.prod * (y jj * l2.prod) * Kx χ y := by
      unfold Kx rpr; rw [hl, List.prod_append, List.prod_cons]; group
    have hle : ∀ l : List W, reflLength cs l.prod ≤ (l.map (reflLength cs)).sum := by
      intro l; induction l with
      | nil => simp [RlApi.reflLength_one]
      | cons b l ih => rw [List.prod_cons, List.map_cons, List.sum_cons]; have := RlApi.reflLength_mul_le cs b l.prod; omega
    rw [hl, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hl2
    rw [RlApi.absLe_iff]
    have h5 : (y jj)⁻¹ * cox χ = ((y jj)⁻¹ * l1.prod * (y jj)⁻¹⁻¹) * (l2.prod * Kx χ y) := by
      conv_lhs => rw [hprod]
      group
    have h6 := RlApi.reflLength_mul_le cs ((y jj)⁻¹ * l1.prod * (y jj)⁻¹⁻¹) (l2.prod * Kx χ y)
    have h7 := RlApi.reflLength_mul_le cs l2.prod (Kx χ y)
    have h8 := hle l1
    have h9 := hle l2
    have h10 := RlApi.reflLength_mul_le cs (y jj) ((y jj)⁻¹ * cox χ)
    rw [mul_inv_cancel_left] at h10
    rw [← h5, RlApi.reflLength_conj] at h6
    omega
  · intro z hz _
    rw [Fintype.mem_piFinset] at hz
    exact (hval z fun j => (mem_filter.mp (hz j)).2.2).symm

end RT

namespace RT

open Finset F16 F48 Conj86

open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem absLe_right {p q : W} (h : reflLength cs (q * p⁻¹) + reflLength cs p = reflLength cs q) : absLe cs p q := by
  rw [RlApi.absLe_iff]
  have : reflLength cs (p⁻¹ * q) = reflLength cs (q * p⁻¹) := by
    rw [show p⁻¹ * q = p⁻¹ * (q * p⁻¹) * p⁻¹⁻¹ by group, RlApi.reflLength_conj]
  omega

theorem Nw_P {a : W} {r : ℕ} (hr : 0 < r) {w p : W} (h : Nw cs χ a r w p ≠ 0) : absLe cs p (cox χ) := by
  unfold Nw at h
  by_cases hc : reflLength cs (qprod a r p) = r * reflLength cs p ∧
      reflLength cs (qprod a r p) + reflLength cs ((qprod a r p)⁻¹ * cox χ) = reflLength cs (cox χ)
  swap
  · rw [if_neg hc] at h; exact absurd rfl h
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  refine RlApi.absLe_trans cs (absLe_right ?_) ((RlApi.absLe_iff cs _ _).mpr hc.2)
  have e : ∀ k, qprod a (k + 1) p = qprod a k (a * p * a⁻¹) * p := by
    intro k
    induction k with
    | zero => simp [qprod]
    | succ k ih => rw [qprod, ih, qprod, pow_succ]; group
  have h1 : reflLength cs (qprod a k (a * p * a⁻¹)) ≤ k * reflLength cs (a * p * a⁻¹) :=
    qprod_len (reflLength cs) (RlApi.reflLength_conj cs) (RlApi.reflLength_mul_le cs) (RlApi.reflLength_one cs) a _ k
  rw [RlApi.reflLength_conj] at h1
  have h2 := RlApi.reflLength_mul_le cs (qprod a k (a * p * a⁻¹)) p
  have h3 := hc.1
  rw [e, mul_inv_cancel_right]
  rw [e] at h3
  have h4 : (k + 1) * reflLength cs p = k * reflLength cs p + reflLength cs p := by ring
  omega

theorem Nw_twist {a τ : W} {r : ℕ} (hr : 0 < r) (hτ : a ^ r = cox χ * τ⁻¹) (w p q : W) (hp : τ * p * τ⁻¹ = p) :
    (if reflLength cs p + reflLength cs q = reflLength cs (q * p) then Nw cs χ a r w (q * p) else 0) =
      if reflLength cs p + reflLength cs q = reflLength cs (a * p * a⁻¹ * q) then Nw cs χ a r w (a * p * a⁻¹ * q) else 0 := by
  have hw : a ^ r * p * (a ^ r)⁻¹ = cox χ * p * (cox χ)⁻¹ := by
    have h3 : τ⁻¹ * p * τ = p := by
      calc τ⁻¹ * p * τ = τ⁻¹ * (τ * p * τ⁻¹) * τ := by rw [hp]
        _ = p := by group
    rw [hτ]
    calc _ = cox χ * (τ⁻¹ * p * τ) * (cox χ)⁻¹ := by group
      _ = _ := by rw [h3]
  have h1 := cond_twist (reflLength cs) (RlApi.reflLength_conj cs) (RlApi.reflLength_mul_le cs) (RlApi.reflLength_one cs) (cox χ)
    (reflLength cs (cox χ)) r hr rfl a q p hw
  have h2 := twisted_count (Par cs) (Par_conj cs) w a (cox χ) q p r hw
  have h3 := kreweras_conj a (cox χ) q p r hw
  have h4 : ∀ x : W, Nat.card (Par cs (p * x * p⁻¹)) = Nat.card (Par cs x) := fun x =>
    Nat.card_congr ⟨fun y => ⟨p⁻¹ * y.1 * p, by
        rw [Par_conj cs p, show p * (p⁻¹ * y.1 * p) * p⁻¹ = y.1 by group]; exact y.2⟩,
      fun y => ⟨p * y.1 * p⁻¹, (Par_conj cs p x y.1).mp y.2⟩, fun y => Subtype.ext (by dsimp only; group),
      fun y => Subtype.ext (by dsimp only; group)⟩
  rw [RlApi.reflLength_conj] at h1
  by_cases hc : reflLength cs (q * p) = reflLength cs q + reflLength cs p ∧
      reflLength cs (qprod a r (q * p)) = r * reflLength cs (q * p) ∧
      reflLength cs (qprod a r (q * p)) + reflLength cs ((qprod a r (q * p))⁻¹ * cox χ) = reflLength cs (cox χ)
  · have hc' := h1.mp hc
    rw [if_pos (by omega), if_pos (by omega)]
    unfold Nw
    rw [if_pos hc.2, if_pos hc'.2, h2, h3, h4]
  · have hc' := fun h => hc (h1.mpr h)
    have e1 : (if reflLength cs p + reflLength cs q = reflLength cs (q * p) then Nw cs χ a r w (q * p) else 0) = 0 := by
      split_ifs with h
      · unfold Nw; rw [if_neg fun h' => hc ⟨by omega, h'⟩]
      · rfl
    have e2 : (if reflLength cs p + reflLength cs q = reflLength cs (a * p * a⁻¹ * q) then Nw cs χ a r w (a * p * a⁻¹ * q) else 0) = 0 := by
      split_ifs with h
      · unfold Nw; rw [if_neg fun h' => hc' ⟨by omega, h'⟩]
      · rfl
    rw [e1, e2]

/-- **NAMED HYPOTHESIS (NC), the Fuss parking count**, with an exponent function `d w μ` (in the uses: the dimension of the
eigenspace `ker(w - μ)`): for every `m ≥ 1`, `v` and `w`, the number of parking functions of parameter `m` fixed by `w ρ^v` is
`(m h + 1) ^ d w (exp(2 π i v / (m h)))`. -/
def NC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (d : W → ℂ → ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (v : ℕ) (w : W), parkFix cs χ m v w =
    (m * χ.order + 1) ^ d w (Complex.exp (2 * Real.pi * Complex.I * v / (m * χ.order)))

/-- **the rotation sum over the sectors**: the signed sum over the families of `τ`-stable subsets of the slices `0, ..., A - 1`,
weighted by the number of fixed cosets, is `(1 - r A)^s`, relative to (NC) only -/
theorem sector_sum (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {d : W → ℂ → ℕ} (hNC : NC cs χ d) (w : W) {r A l : ℕ} (hr : 0 < r)
    (hA : 2 * l + A ≡ 0 [MOD χ.order]) (hl : 2 * (l * r + 1) ≡ 0 [MOD χ.order]) :
    ∑ X ∈ Fintype.piFinset (fun j : Fin A => Ss (cox χ ^ (l * r + 1)) (Ts χ j)),
      (∏ j, sg (cox χ ^ (l * r + 1)) (X j)) * (if ∑ j, (X j).card = reflLength cs (rpr fun j => pi (X j)) then
        Nw cs χ (cox χ ^ l)⁻¹ r w (rpr fun j => pi (X j)) else 0) =
      (1 - (r : ℚ) * A) ^ d w (Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * χ.order))) := by
  set c := cox χ with hc
  set τ := c ^ (l * r + 1) with hτdef
  set a := (c ^ l)⁻¹ with ha
  set s := d w (Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * χ.order))) with hs
  have hh : 0 < χ.order := by omega
  have hac : Commute a c := ((Commute.refl c).pow_left l).inv_left
  have haτ : Commute a τ := hac.pow_right _
  have har : a ^ r = c * τ⁻¹ := by
    rw [ha, hτdef, inv_pow, ← pow_mul, pow_succ']; group
  have hca : a * c * a⁻¹ = c := by rw [hac.eq]; group
  have horder : c ^ χ.order = 1 := pow_orderOf_eq_one _
  have haeq : a = c ^ ((χ.order - 1) * l) := by
    rw [ha, inv_eq_iff_mul_eq_one, ← pow_add]
    have : l + (χ.order - 1) * l = χ.order * l := by
      obtain ⟨k, hk⟩ : ∃ k, χ.order = k + 1 := ⟨χ.order - 1, by omega⟩
      rw [hk]; simp only [Nat.add_sub_cancel]; ring
    rw [this, pow_mul, horder, one_pow]
  have hTa : ∀ i, (Ts χ i).image (fun t => a * t * a⁻¹) = Ts χ (i + A) := by
    intro i
    rw [haeq, Ts_conj_pow hL h2]
    apply Ts_mod
    have h3 : i + 2 * ((χ.order - 1) * l) + (2 * l + A) = (i + A) + χ.order * (2 * l) := by
      obtain ⟨k, hk⟩ : ∃ k, χ.order = k + 1 := ⟨χ.order - 1, by omega⟩
      rw [hk]; simp only [Nat.add_sub_cancel]; ring
    calc i + 2 * ((χ.order - 1) * l) ≡ i + 2 * ((χ.order - 1) * l) + (2 * l + A) [MOD χ.order] := by
          have := hA.symm.add_left (i + 2 * ((χ.order - 1) * l)); rwa [add_zero] at this
      _ = (i + A) + χ.order * (2 * l) := h3
      _ ≡ i + A [MOD χ.order] := by unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]
  have hτT : ∀ i, (Ts χ i).image (fun t => τ * t * τ⁻¹) = Ts χ i := by
    intro i
    rw [hτdef, Ts_conj_pow hL h2]
    apply Ts_mod
    have := hl.add_left i; rwa [add_zero] at this
  have hPa : ∀ x, (Dc cs χ τ).P (a⁻¹ * x * a) ↔ (Dc cs χ τ).P x := by
    have key : ∀ b : W, Commute b c → ∀ x, (Dc cs χ τ).P x → (Dc cs χ τ).P (b * x * b⁻¹) := by
      intro b hb x hx
      have hbτ : Commute b τ := hb.pow_right _
      refine ⟨?_, ?_⟩
      · have h3 := (RlApi.absLe_iff cs _ _).mp hx.1
        rw [RlApi.absLe_iff, RlApi.reflLength_conj]
        rw [show (b * x * b⁻¹)⁻¹ * cox χ = b * (x⁻¹ * cox χ) * b⁻¹ by
          have : b⁻¹ * c = c * b⁻¹ := hb.inv_left.eq
          calc (b * x * b⁻¹)⁻¹ * cox χ = b * x⁻¹ * (b⁻¹ * c) := by rw [← hc]; group
            _ = _ := by rw [this, hc]; group, RlApi.reflLength_conj]
        exact h3
      · calc τ * (b * x * b⁻¹) * τ⁻¹ = (τ * b) * x * (τ * b)⁻¹ := by group
          _ = (b * τ) * x * (b * τ)⁻¹ := by rw [hbτ.eq]
          _ = b * (τ * x * τ⁻¹) * b⁻¹ := by group
          _ = _ := by rw [hx.2]
    intro x
    constructor
    · intro h; have := key a hac _ h; rwa [show a * (a⁻¹ * x * a) * a⁻¹ = x by group] at this
    · intro h; have := key a⁻¹ hac.inv_left _ h; rwa [show a⁻¹ * x * a⁻¹⁻¹ = a⁻¹ * x * a by group] at this
  have hτrpr : ∀ (m : ℕ) (y : Fin m → W), (∀ j, (Dc cs χ τ).P (y j)) → τ * rpr y * τ⁻¹ = rpr y := by
    intro m y hy; rw [← rpr_conj]; congr 1; funext j; exact (hy j).2
  have main := abstract_sum (D := Dc cs χ τ) (RlApi.reflLength_conj cs) τ a haτ hPa (Ts χ) (isSlice hL h2 τ) χ.order A hh Ts_period hTa
    (fun v hv => rising_stab hL h2 τ hτT hv) (Nw cs χ a r w) ?_ ?_ ?_ (r * χ.order : ℚ) s ?_
  · have e : (1 - (r * χ.order : ℚ) * A / χ.order) = 1 - (r : ℚ) * A := by
      have : (χ.order : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp
    rw [e] at main
    exact main
  · rintro p ⟨q, q', hq, hq', _, rfl⟩ h
    refine ⟨Nw_P hr h, ?_⟩
    calc τ * (q' * q) * τ⁻¹ = (τ * q' * τ⁻¹) * (τ * q * τ⁻¹) := by group
      _ = _ := by rw [hq.2, hq'.2]
  · intro m y hy _ h; exact ⟨Nw_P hr h, hτrpr m y hy⟩
  · intro p q hp _; exact Nw_twist hr har w p q hp.2
  · intro t ht
    have : NeZero (r * t) := ⟨(Nat.mul_pos hr ht).ne'⟩
    have h3 := park_sum (cs := cs) (χ := χ) hr ht ha har haτ w
    refine h3.symm.trans ?_
    rw [hNC (r * t) (l * (r * t) + t) w]
    have e : (2 * Real.pi * Complex.I * ((l * (r * t) + t : ℕ) : ℂ) / (((r * t : ℕ) : ℂ) * χ.order)) =
        2 * Real.pi * Complex.I * ((l * r + 1 : ℕ) : ℂ) / (r * χ.order) := by
      have h4 : (t : ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have h6 : (χ.order : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      push_cast; field_simp
    rw [e, ← hs]; push_cast; congr 1; ring

end RT

namespace RT

open Finset F16 F48 Conj86

open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

local notation "bf" => F16.CoxeterMatrix.geometricForm

/-- the arithmetic of a rotation `R^k` whose level shift is one sector `A`, `r A = h + 2` -/
structure Sec (h k l r A : ℕ) : Prop where
  hA : 0 < A
  hr : 0 < r
  hrA : r * A = h + 2
  hk : h * k = l * (h + 2) + A

theorem Sec.modA {h k l r A : ℕ} (S : Sec h k l r A) : 2 * l + A ≡ 0 [MOD h] := by
  have h1 : h ∣ l * h + (2 * l + A) := ⟨k, by rw [S.hk]; ring⟩
  exact (Nat.modEq_zero_iff_dvd).mpr ((Nat.dvd_add_right (Dvd.intro_left l rfl)).mp h1)

theorem Sec.modl {h k l r A : ℕ} (S : Sec h k l r A) : 2 * (l * r + 1) ≡ 0 [MOD h] := by
  have h2 : r * (h * k) = (h + 2) * (l * r + 1) := by rw [S.hk, ← S.hrA]; ring
  have h1 : h ∣ h * (l * r + 1) + 2 * (l * r + 1) := ⟨r * k, by rw [← add_mul, ← h2]; ring⟩
  exact (Nat.modEq_zero_iff_dvd).mpr ((Nat.dvd_add_right (Dvd.intro _ rfl)).mp h1)

theorem Sec.shift {h k l r A : ℕ} (S : Sec h k l r A) : ∃ m, 0 < m ∧ k = l + m ∧ 2 * k + A = m * (h + 2) := by
  have h1 : 2 * k + A + l * (h + 2) = k * (h + 2) := by have := S.hk; nlinarith
  have h2 : l < k := by
    have := S.hA
    by_contra h0; rw [not_lt] at h0
    have := Nat.mul_le_mul_right (h + 2) h0; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h2
  exact ⟨m + 1, by omega, by omega, by nlinarith⟩

/-- the new level and the exponent -/
def nlv (h A i : ℕ) : ℕ := if A ≤ i then i - A else i + (h + 2) - A

def nex (l A i : ℕ) : ℕ := if A ≤ i then l else l + 1

theorem Sec.lv {h k l r A : ℕ} (S : Sec h k l r A) {i : ℕ} (hi : i < h + 2) :
    (i + 2 * k) % (h + 2) = nlv h A i ∧ k - (i + 2 * k) / (h + 2) = nex l A i := by
  obtain ⟨m, hm, hkm, h1⟩ := S.shift
  have hAL : A ≤ h + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  have := S.hA
  unfold nlv nex
  split_ifs with h2
  · have e : i + 2 * k = (i - A) + m * (h + 2) := by omega
    rw [e, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega), Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have e : i + 2 * k = (i + (h + 2) - A) + n * (h + 2) := by rw [add_mul, one_mul] at h1; omega
    rw [e, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega), Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩

variable {k l r A : ℕ}

theorem theta (hL : LevelsL1 χ) (S : Sec χ.order k l r A) {i : ℕ} (hi : i < χ.order + 2) {a : B →₀ ℝ} (ha : a ∈ lev χ i) :
    (Rphi χ)^[k] a ∈ lev χ (nlv χ.order A i) ∧
      (Rphi χ)^[k] a = ((-1 : ℝ) ^ ((i + 2 * k) / (χ.order + 2))) • σr cs (cox χ ^ nex l A i) a := by
  obtain ⟨e1, e2⟩ := S.lv hi
  refine ⟨?_, ?_⟩
  · rw [← e1]; exact F47.Shared.lev_iterate cs χ hL (by omega) ha k
  · rw [← e2]; exact (F47.HalfApi.iterate_eq cs χ hL (by omega) ha k).2

theorem sgn_cases (n : ℕ) : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := neg_one_pow_eq_or ℝ n

theorem xv_pow (n : ℕ) (a : B →₀ ℝ) : xv χ (σr cs (cox χ ^ n) a) = σr cs (cox χ ^ n) (xv χ a) := by
  induction n generalizing a with
  | zero => simp [F16.Glue.geometricRepresentation_one_apply]
  | succ n ih =>
    rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply cs (cox χ) (cox χ ^ n) a,
      F16.Glue.geometricRepresentation_mul_apply cs (cox χ) (cox χ ^ n), XApi.xv_cox, ih]

theorem theta_xv (hL : LevelsL1 χ) (S : Sec χ.order k l r A) {i : ℕ} (hi : i < χ.order + 2) {a : B →₀ ℝ} (ha : a ∈ lev χ i) :
    xv χ ((Rphi χ)^[k] a) = ((-1 : ℝ) ^ ((i + 2 * k) / (χ.order + 2))) • σr cs (cox χ ^ nex l A i) (xv χ a) := by
  rw [(theta hL S hi ha).2, XApi.xv_smul, xv_pow]

theorem theta_refl (hL : LevelsL1 χ) (S : Sec χ.order k l r A) {i : ℕ} (hi : i < χ.order + 2) {a : B →₀ ℝ} (ha : a ∈ lev χ i) :
    rootRefl cs ((Rphi χ)^[k] a) = cox χ ^ nex l A i * rootRefl cs a * (cox χ ^ nex l A i)⁻¹ := by
  have hr := lev_root cs χ hL (by omega) ha
  have hr2 := F16.Glue.geometricRepresentation_mem_roots cs (cox χ ^ nex l A i) hr
  rw [(theta hL S hi ha).2]
  rcases sgn_cases ((i + 2 * k) / (χ.order + 2)) with h | h <;> rw [h]
  · rw [one_smul, RootApi.rootRefl_conj cs hr]
  · rw [neg_one_smul, RootApi.rootRefl_neg cs hr2, RootApi.rootRefl_conj cs hr]

/-- a label is determined by its level and its reflection -/
theorem lab_inj (hL : LevelsL1 χ) {i : ℕ} (hi : i < χ.order + 2) {a b : B →₀ ℝ} (ha : a ∈ lev χ i) (hb : b ∈ lev χ i)
    (h : rootRefl cs a = rootRefl cs b) : a = b := by
  have hra := lev_root cs χ hL (by omega) ha
  have hrb := lev_root cs χ hL (by omega) hb
  by_contra hne
  rcases RootApi.rootRefl_inj cs hra hrb h with h1 | h1
  · exact hne h1
  · have h2 := (sign_law' cs χ hL le_rfl (by omega) ha hb hne).2 rfl
    rw [h1, map_neg, XApi.geometricForm_xv_self cs χ hrb] at h2
    norm_num at h2

theorem exists_lv' (hL : LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : lvl χ a < χ.order + 2 ∧ a ∈ lev χ (lvl χ a) := by
  obtain ⟨i, hi, h⟩ := Levels.exists_mem_lev cs χ hL ha
  rw [lvl_eq cs χ hL hi h]; exact ⟨by omega, h⟩

theorem theta_inj (hL : LevelsL1 χ) (n : ℕ) : Set.InjOn ((Rphi χ)^[n]) (aPos cs : Set (B →₀ ℝ)) :=
  ((F47.Shared.rphi_bijOn cs χ).iterate n).injOn

/-- after `q + 1` steps from the first sector -/
theorem theta_iter (hL : LevelsL1 χ) (S : Sec χ.order k l r A) {i : ℕ} (hi : i < A) {a : B →₀ ℝ} (ha : a ∈ lev χ i) (q : ℕ)
    (hq : q < r) : ((Rphi χ)^[k])^[q + 1] a ∈ lev χ (i + (χ.order + 2) - (q + 1) * A) ∧
      rootRefl cs (((Rphi χ)^[k])^[q + 1] a) = cox χ ^ (l * (q + 1) + 1) * rootRefl cs a * (cox χ ^ (l * (q + 1) + 1))⁻¹ := by
  have hrA := S.hrA
  have hA := S.hA
  have hAL : A ≤ χ.order + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  induction q with
  | zero =>
    have h1 := (theta hL S (by omega) ha).1
    have h2 := theta_refl hL S (by omega) ha
    unfold nlv at h1; unfold nex at h2
    rw [if_neg (by omega)] at h1 h2
    simpa using ⟨h1, h2⟩
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : (q + 1 + 1) * A ≤ r * A := Nat.mul_le_mul_right A (by omega)
    have h4 : (q + 1 + 1) * A = (q + 1) * A + A := by ring
    have h5 : A ≤ (q + 1) * A := Nat.le_mul_of_pos_left A (by omega)
    have hlt : i + (χ.order + 2) - (q + 1) * A < χ.order + 2 := by omega
    have h6 := (theta hL S hlt h1).1
    have h7 := theta_refl hL S hlt h1
    unfold nlv at h6; unfold nex at h7
    rw [if_pos (by omega)] at h6 h7
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · rw [show i + (χ.order + 2) - (q + 1 + 1) * A = i + (χ.order + 2) - (q + 1) * A - A by omega]; exact h6
    · rw [h7, h2, show l * (q + 1 + 1) + 1 = l + (l * (q + 1) + 1) by ring, pow_add (cox χ) l]; group

theorem theta_r (hL : LevelsL1 χ) (S : Sec χ.order k l r A) {i : ℕ} (hi : i < A) {a : B →₀ ℝ} (ha : a ∈ lev χ i) :
    ((Rphi χ)^[k])^[r] a ∈ lev χ i ∧
      rootRefl cs (((Rphi χ)^[k])^[r] a) = cox χ ^ (l * r + 1) * rootRefl cs a * (cox χ ^ (l * r + 1))⁻¹ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := S.hr; omega⟩
  have := theta_iter hL S hi ha q (by omega)
  rwa [S.hrA, Nat.add_sub_cancel] at this

theorem conj_a_Ts (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : Sec χ.order k l r A) (i : ℕ) :
    (Ts χ i).image (fun t => (cox χ ^ l)⁻¹ * t * (cox χ ^ l)⁻¹⁻¹) = Ts χ (i + A) := by
  have h3 : (Ts χ (i + A)).image (fun t => cox χ ^ l * t * (cox χ ^ l)⁻¹) = Ts χ i := by
    rw [Ts_conj_pow hL h2]; apply Ts_mod
    have := S.modA.add_left i; rw [add_zero] at this
    rwa [show i + A + 2 * l = i + (2 * l + A) by ring]
  rw [← h3, image_image]
  have : ((fun t => (cox χ ^ l)⁻¹ * t * (cox χ ^ l)⁻¹⁻¹) ∘ fun t => cox χ ^ l * t * (cox χ ^ l)⁻¹) = id := by
    funext t; simp only [Function.comp, id]; group
  rw [this, image_id]

/-- the reflections of the labels of `f` in the level `i` -/
noncomputable def FL (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (i : ℕ) : Finset W :=
  (f.filter fun a => a ∈ lev χ i).image (rootRefl cs)

theorem mem_Fl {f : Finset (B →₀ ℝ)} {i : ℕ} {t : W} : t ∈ FL χ f i ↔ ∃ a ∈ f, a ∈ lev χ i ∧ rootRefl cs a = t := by
  simp [FL, and_assoc]

/-- the extension of a first sector -/
noncomputable def Ex (χ : Bicolouring cs) (l A : ℕ) (X : ℕ → Finset W) (i : ℕ) : Finset W :=
  (X (i % A)).image fun t => ((cox χ ^ l)⁻¹) ^ (i / A) * t * (((cox χ ^ l)⁻¹) ^ (i / A))⁻¹

theorem Ex_lt {X : ℕ → Finset W} {i : ℕ} (hi : i < A) : Ex χ l A X i = X i := by
  unfold Ex; rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; simp

theorem Ex_add (hA : 0 < A) (X : ℕ → Finset W) (i : ℕ) :
    Ex χ l A X (i + A) = (Ex χ l A X i).image fun t => (cox χ ^ l)⁻¹ * t * (cox χ ^ l)⁻¹⁻¹ := by
  unfold Ex; rw [Nat.add_div_right _ hA, Nat.add_mod_right, image_image]
  congr 1; funext t; simp only [Function.comp, pow_succ']; group

theorem Ex_mul (hA : 0 < A) (X : ℕ → Finset W) {i : ℕ} (hi : i < A) (n : ℕ) :
    Ex χ l A X (i + n * A) = (X i).image fun t => ((cox χ ^ l)⁻¹) ^ n * t * (((cox χ ^ l)⁻¹) ^ n)⁻¹ := by
  unfold Ex; rw [Nat.add_mul_div_right _ _ hA, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, zero_add]

theorem Ex_sub (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : Sec χ.order k l r A) {X : ℕ → Finset W} (hX : ∀ i < A, X i ⊆ Ts χ i) (i : ℕ) :
    Ex χ l A X i ⊆ Ts χ i := by
  have key : ∀ n, ∀ i < A, Ex χ l A X (i + n * A) ⊆ Ts χ (i + n * A) := by
    intro n i hi
    induction n with
    | zero => rw [zero_mul, add_zero, Ex_lt hi]; exact hX i hi
    | succ n ih =>
      rw [Nat.succ_mul, ← add_assoc, Ex_add S.hA, ← conj_a_Ts hL h2 S]; exact image_subset_image ih
  have := key (i / A) (i % A) (Nat.mod_lt _ S.hA)
  rwa [mul_comm (i / A), Nat.mod_add_div] at this

/-- the extended family is stable under the rotation of the labels -/
theorem Ex_step (S : Sec χ.order k l r A) {X : ℕ → Finset W} (hX : ∀ i < A, Stab (cox χ ^ (l * r + 1)) (X i))
    {i : ℕ} (hi : i < χ.order + 2) (t : W) :
    cox χ ^ nex l A i * t * (cox χ ^ nex l A i)⁻¹ ∈ Ex χ l A X (nlv χ.order A i) ↔ t ∈ Ex χ l A X i := by
  have hinj : ∀ (b : W) (Y : Finset W) (t : W), b * t * b⁻¹ ∈ Y.image (fun t => b * t * b⁻¹) ↔ t ∈ Y := by
    intro b Y t
    rw [mem_image]
    constructor
    · rintro ⟨s, hs, h⟩; rwa [← (conj_inj b) h]
    · intro h; exact ⟨t, h, rfl⟩
  unfold nex nlv
  split_ifs with h1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + A := ⟨i - A, by omega⟩
    rw [Nat.add_sub_cancel, Ex_add S.hA, ← hinj ((cox χ ^ l)⁻¹) (Ex χ l A X j)]
    rw [show (cox χ ^ l)⁻¹ * (cox χ ^ l * t * (cox χ ^ l)⁻¹) * (cox χ ^ l)⁻¹⁻¹ = t by group]
  · rw [not_le] at h1
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := S.hr; omega⟩
    have e : i + (χ.order + 2) - A = i + q * A := by rw [← S.hrA, Nat.succ_mul]; omega
    rw [e, Ex_mul S.hA X h1, Ex_lt h1]
    have hst := (stab_iff _ _).mp (hX i h1)
    have e2 : cox χ ^ (l + 1) * t * (cox χ ^ (l + 1))⁻¹ = ((cox χ ^ l)⁻¹) ^ q * (cox χ ^ (l * (q + 1) + 1) * t * (cox χ ^ (l * (q + 1) + 1))⁻¹) * (((cox χ ^ l)⁻¹) ^ q)⁻¹ := by
      rw [show l * (q + 1) + 1 = l * q + (l + 1) by ring, pow_add (cox χ) (l * q), inv_pow, ← pow_mul]; group
    rw [e2, hinj]
    conv_lhs => rw [← hst]
    exact hinj _ _ _

/-- the label set of a first sector -/
noncomputable def fX (χ : Bicolouring cs) (l A : ℕ) (X : ℕ → Finset W) : Finset (B →₀ ℝ) :=
  (aPos cs).filter fun a => rootRefl cs a ∈ Ex χ l A X (lvl χ a)

theorem mem_fX (hL : LevelsL1 χ) {X : ℕ → Finset W} {i : ℕ} (hi : i < χ.order + 2) {a : B →₀ ℝ} (ha : a ∈ lev χ i) :
    a ∈ fX χ l A X ↔ rootRefl cs a ∈ Ex χ l A X i := by
  unfold fX
  rw [mem_filter, lvl_eq cs χ hL (by omega) ha]
  exact and_iff_right (Levels.mem_aPos_of_mem_lev cs χ hL (by omega) ha)

theorem fX_theta (hL : LevelsL1 χ) (S : Sec χ.order k l r A) {X : ℕ → Finset W} (hX : ∀ i < A, Stab (cox χ ^ (l * r + 1)) (X i))
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : (Rphi χ)^[k] a ∈ fX χ l A X ↔ a ∈ fX χ l A X := by
  obtain ⟨h1, h2⟩ := exists_lv' hL ha
  have h3 := (theta hL S h1 h2).1
  have h4 : nlv χ.order A (lvl χ a) < χ.order + 2 := by rw [← (S.lv h1).1]; exact Nat.mod_lt _ (by omega)
  rw [mem_fX hL h4 h3, mem_fX hL h1 h2, theta_refl hL S h1 h2, Ex_step S hX h1]

theorem Fl_fX (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : Sec χ.order k l r A) {X : ℕ → Finset W} (hX : ∀ i < A, X i ⊆ Ts χ i) {i : ℕ}
    (hi : i < χ.order + 2) : FL χ (fX χ l A X) i = Ex χ l A X i := by
  ext t
  rw [mem_Fl]
  constructor
  · rintro ⟨a, h1, h3, rfl⟩; exact (mem_fX hL hi h3).mp h1
  · intro ht
    obtain ⟨a, ha, rfl⟩ := (mem_Ts_lev hL h2 (by omega) t).mp (Ex_sub hL h2 S hX i ht)
    exact ⟨a, (mem_fX hL hi ha).mpr ht, ha, rfl⟩

/-- the first sector of a stable label set is a family of stable subsets of the slices -/
theorem Fl_Ss (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : Sec χ.order k l r A) {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs)
    (hst : ∀ a ∈ f, (Rphi χ)^[k] a ∈ f) {i : ℕ} (hi : i < A) : FL χ f i ∈ Ss (cox χ ^ (l * r + 1)) (Ts χ i) := by
  have hAL : A ≤ χ.order + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  rw [Ss, mem_filter, mem_powerset]
  constructor
  · intro t ht
    obtain ⟨a, _, h3, rfl⟩ := mem_Fl.mp ht
    exact (mem_Ts_lev hL h2 (by omega) _).mpr ⟨a, h3, rfl⟩
  · intro t ht
    obtain ⟨a, h1, h3, rfl⟩ := mem_Fl.mp ht
    obtain ⟨h4, h5⟩ := theta_r hL S hi h3
    have h6 : ∀ n, ((Rphi χ)^[k])^[n] a ∈ f := by
      intro n; induction n with
      | zero => exact h1
      | succ n ih => rw [Function.iterate_succ_apply']; exact hst _ ih
    exact mem_Fl.mpr ⟨_, h6 r, h4, h5⟩

/-- a stable label set is determined by its first sector -/
theorem fX_Fl (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : Sec χ.order k l r A) {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs)
    (hst : ∀ a ∈ f, (Rphi χ)^[k] a ∈ f) {X : ℕ → Finset W} (hX : ∀ i < A, X i = FL χ f i) : fX χ l A X = f := by
  have hAL : A ≤ χ.order + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  have hXst : ∀ i < A, Stab (cox χ ^ (l * r + 1)) (X i) := fun i hi => by
    have := Fl_Ss hL h2 S hf hst hi; rw [Ss, mem_filter] at this; rw [hX i hi]; exact this.2
  have himg : f.image ((Rphi χ)^[k]) = f := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact hst a ha
    · rw [card_image_of_injOn ((theta_inj hL k).mono (by exact_mod_cast hf))]
  have key : ∀ n, ∀ i, i / A = n → i < χ.order + 2 → ∀ a ∈ lev χ i, a ∈ fX χ l A X ↔ a ∈ f := by
    intro n
    induction n with
    | zero =>
      intro i hn hi a ha
      have hiA : i < A := by
        rcases Nat.div_eq_zero_iff.mp hn with h | h
        · have := S.hA; omega
        · exact h
      rw [mem_fX hL hi ha, Ex_lt hiA, hX i hiA, mem_Fl]
      constructor
      · rintro ⟨b, hb, h3, h4⟩; rwa [← lab_inj hL hi h3 ha h4]
      · intro h; exact ⟨a, h, ha, rfl⟩
    | succ n ih =>
      intro i hn hi a ha
      have hiA : A ≤ i := by
        by_contra h; rw [not_le] at h; rw [Nat.div_eq_of_lt h] at hn; omega
      have h3 := (theta hL S hi ha).1
      unfold nlv at h3; rw [if_pos hiA] at h3
      have h4 : (i - A) / A = n := by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + A := ⟨i - A, by omega⟩
        rw [Nat.add_div_right _ S.hA] at hn; rw [Nat.add_sub_cancel]; omega
      have h5 := ih (i - A) h4 (by omega) _ h3
      have haP := Levels.mem_aPos_of_mem_lev cs χ hL (by omega) ha
      rw [← fX_theta hL S hXst haP, h5]
      constructor
      · intro h
        rw [← himg, mem_image] at h
        obtain ⟨b, hb, h6⟩ := h
        rwa [← theta_inj hL k (by exact_mod_cast hf hb) (by exact_mod_cast haP) h6]
      · exact hst a
  ext a
  constructor
  · intro ha
    have haP := (mem_filter.mp ha).1
    obtain ⟨h1, h3⟩ := exists_lv' hL haP
    exact (key _ _ rfl h1 a h3).mp ha
  · intro ha
    obtain ⟨h1, h3⟩ := exists_lv' hL (hf ha)
    exact (key _ _ rfl h1 a h3).mpr ha

theorem card_lev (hL : LevelsL1 χ) {f : Finset (B →₀ ℝ)} {i : ℕ} (hi : i < χ.order + 2) :
    (FL χ f i).card = (f.filter fun a => a ∈ lev χ i).card := by
  unfold FL
  apply card_image_of_injOn
  intro a ha b hb h
  exact lab_inj hL hi (mem_filter.mp (mem_coe.mp ha)).2 (mem_filter.mp (mem_coe.mp hb)).2 h

theorem card_sum (hL : LevelsL1 χ) {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs) :
    f.card = ∑ i ∈ range (χ.order + 2), (FL χ f i).card := by
  rw [card_eq_sum_card_fiberwise (f := lvl χ) (t := range (χ.order + 2))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [card_lev hL hi]
    congr 1
    apply filter_congr
    intro a ha
    obtain ⟨h1, h3⟩ := exists_lv' hL (hf ha)
    constructor
    · intro h; rw [← h]; exact h3
    · intro h; exact lvl_eq cs χ hL (by omega) h
  · intro a ha; exact mem_coe.mpr (mem_range.mpr (exists_lv' hL (hf ha)).1)

/-- the partial products of the levels -/
noncomputable def LS (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (n : ℕ) : List (B →₀ ℝ) :=
  ((List.range n).reverse.map fun i => (f.filter fun a => a ∈ lev χ i).toList).flatten

theorem LS_succ (f : Finset (B →₀ ℝ)) (n : ℕ) : LS χ f (n + 1) = (f.filter fun a => a ∈ lev χ n).toList ++ LS χ f n := by
  unfold LS; rw [List.range_succ, List.reverse_append]; simp

theorem LS_prod (hL : LevelsL1 χ) (f : Finset (B →₀ ℝ)) {n : ℕ} (hn : n ≤ χ.order + 2) :
    ((LS χ f n).map (rootRefl cs)).prod = PP (fun i => pi (FL χ f i)) n := by
  induction n with
  | zero => simp [LS, PP]
  | succ n ih =>
    rw [LS_succ, List.map_append, List.prod_append, ih (by omega), PP]
    congr 1
    apply pi_of_list
    · intro s hs t ht
      obtain ⟨a, _, h1, rfl⟩ := mem_Fl.mp hs
      obtain ⟨b, _, h2, rfl⟩ := mem_Fl.mp ht
      exact (Levels.levc cs χ hL n (by omega) a b h1 h2).2
    · refine List.Nodup.map_on ?_ (nodup_toList _)
      intro a ha b hb h
      exact lab_inj hL (by omega) (mem_filter.mp (mem_toList.mp ha)).2 (mem_filter.mp (mem_toList.mp hb)).2 h
    · intro t; unfold FL; simp

theorem LS_split (f : Finset (B →₀ ℝ)) (m n : ℕ) : ∃ H, LS χ f (m + n) = H ++ LS χ f m := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih => obtain ⟨H, hH⟩ := ih; exact ⟨_ ++ H, by rw [← add_assoc, LS_succ, hH, List.append_assoc]⟩

theorem mem_LS {f : Finset (B →₀ ℝ)} {n : ℕ} {a : B →₀ ℝ} : a ∈ LS χ f n ↔ a ∈ f ∧ ∃ i < n, a ∈ lev χ i := by
  induction n with
  | zero => simp [LS]
  | succ n ih =>
    rw [LS_succ, List.mem_append, ih, mem_toList, mem_filter]
    constructor
    · rintro (h | ⟨h, i, hi, h'⟩); exacts [⟨h.1, n, by omega, h.2⟩, ⟨h, i, by omega, h'⟩]
    · rintro ⟨h, i, hi, h'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
      · exact Or.inr ⟨h, i, h1, h'⟩
      · exact Or.inl ⟨h, h'⟩

theorem jv_LS (f : Finset (B →₀ ℝ)) : JvList.jvList χ f = LS χ f (χ.order + 2) := rfl

/-- the orthogonality along a reduced list below `c` -/
theorem list_pair {L : List (B →₀ ℝ)} (hr : ∀ a ∈ L, a ∈ roots cs) (hv : absLe cs (L.map (rootRefl cs)).prod (cox χ))
    (hlen : reflLength cs (L.map (rootRefl cs)).prod = L.length) : L.Pairwise fun a b => bf M (xv χ a) b = 0 := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have ha := hab.subset (show a ∈ [a, b] by simp)
  have hb := hab.subset (show b ∈ [a, b] by simp)
  have hs : [rootRefl cs a, rootRefl cs b].Sublist (L.map (rootRefl cs)) := hab.map (rootRefl cs)
  have h1 := Subw.subword cs (L.map (rootRefl cs)) _ (fun t ht => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht; exact RootApi.isReflection_rootRefl cs (hr b hb))
    (by rw [List.length_map, hlen]) hs
  simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil] at h1
  have hne : a ≠ b := by
    rintro rfl
    rw [RootApi.rootRefl_mul_self cs (hr a ha), RlApi.reflLength_one] at h1; omega
  have hneg : b ≠ -a := by
    intro hh
    rw [hh, RootApi.rootRefl_neg cs (hr a ha), RootApi.rootRefl_mul_self cs (hr a ha), RlApi.reflLength_one] at h1; omega
  exact (Ec.ec cs χ b a (hr b hb) (hr a ha) hne.symm hneg).mp (RlApi.absLe_trans cs h1.2 hv)

/-- **the first sector acts on the points**: `p x_a = c x_a` in the first sector and `p x_a = x_a` outside -/
theorem p_act (hL : LevelsL1 χ) {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs)
    (hv : absLe cs (PP (fun i => pi (FL χ f i)) (χ.order + 2)) (cox χ))
    (hlen : reflLength cs (PP (fun i => pi (FL χ f i)) (χ.order + 2)) = f.card) (hAL : A ≤ χ.order + 2)
    {i : ℕ} (hi : i < χ.order + 2) {a : B →₀ ℝ} (haf : a ∈ f) (ha : a ∈ lev χ i) :
    σr cs (PP (fun i => pi (FL χ f i)) A) (xv χ a) = if A ≤ i then xv χ a else σr cs (cox χ) (xv χ a) := by
  have hr : ∀ n, ∀ b ∈ LS χ f n, b ∈ roots cs := fun n b hb => RootApi.mem_roots_of_mem_aPos cs (hf (mem_LS.mp hb).1)
  have hp : (LS χ f (χ.order + 2)).Pairwise fun a b => bf M (xv χ a) b = 0 := by
    apply list_pair (hr _)
    · rw [LS_prod hL f le_rfl]; exact hv
    · rw [LS_prod hL f le_rfl, hlen, ← jv_LS, JvList.length_jvList cs χ hL hf]
  obtain ⟨H, hH⟩ := LS_split (χ := χ) f A (χ.order + 2 - A)
  rw [show A + (χ.order + 2 - A) = χ.order + 2 by omega] at hH
  rw [hH, List.pairwise_append] at hp
  rw [← LS_prod hL f hAL]
  split_ifs with h1
  · apply Bw39.prod_fix_of_perp cs _ (hr _)
    intro b hb
    rw [F16.Glue.geometricForm_comm]
    refine hp.2.2 a ?_ b hb
    have : a ∈ LS χ f (χ.order + 2) := mem_LS.mpr ⟨haf, i, hi, ha⟩
    rw [hH, List.mem_append] at this
    rcases this with h | h
    · exact h
    · exfalso
      obtain ⟨_, j, hj, h3⟩ := mem_LS.mp h
      have := Levels.lev_unique cs χ hL (by omega) (by omega) ha h3; omega
  · exact Bw39.fix_xv cs χ _ (hr _) hp.2.1 a (mem_LS.mpr ⟨haf, i, by omega, ha⟩)

/-- the stabiliser of the points of a face is the parabolic subgroup of the Kreweras part -/
theorem stab_face (hL : LevelsL1 χ) {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs)
    (hv : absLe cs (PP (fun i => pi (FL χ f i)) (χ.order + 2)) (cox χ))
    (hlen : reflLength cs (PP (fun i => pi (FL χ f i)) (χ.order + 2)) = f.card) (u : W) :
    u ∈ Par cs ((PP (fun i => pi (FL χ f i)) (χ.order + 2))⁻¹ * cox χ) ↔ ∀ a ∈ f, σr cs u (xv χ a) = xv χ a := by
  set q := PP (fun i => pi (FL χ f i)) (χ.order + 2) with hq
  set x := q⁻¹ * cox χ with hx
  have hr : ∀ b ∈ LS χ f (χ.order + 2), b ∈ roots cs := fun b hb => RootApi.mem_roots_of_mem_aPos cs (hf (mem_LS.mp hb).1)
  have hP := LS_prod hL f (le_refl (χ.order + 2))
  have hlenL : (LS χ f (χ.order + 2)).length = f.card := by rw [← jv_LS, JvList.length_jvList cs χ hL hf]
  have hp : (LS χ f (χ.order + 2)).Pairwise fun a b => bf M (xv χ a) b = 0 := by
    apply list_pair hr
    · rw [hP]; exact hv
    · rw [hP, ← hq, hlen, hlenL]
  have hmem : ∀ a ∈ f, a ∈ LS χ f (χ.order + 2) := fun a ha => by
    obtain ⟨h1, h3⟩ := exists_lv' hL (hf ha); exact mem_LS.mpr ⟨ha, _, h1, h3⟩
  have hfix : ∀ a ∈ f, σr cs x (xv χ a) = xv χ a := by
    intro a ha
    have h1 := Bw39.fix_xv cs χ _ hr hp a (hmem a ha)
    rw [hP, ← hq] at h1
    rw [hx, F16.Glue.geometricRepresentation_mul_apply]
    change σr cs q⁻¹ (σr cs (χ.prod true * χ.prod false) (xv χ a)) = _
    rw [← h1, F16.Glue.geometricRepresentation_inv_apply_apply]
  constructor
  · intro h a ha; exact h _ (hfix a ha)
  · intro h
    have h1 := finrank_span_eq_card (Bw39.linearIndependent_xv cs χ _ hr hp)
    rw [Fintype.card_fin] at h1
    have h1 := h1.trans hlenL
    set V := Submodule.span ℝ (Set.range fun i : Fin (LS χ f (χ.order + 2)).length => xv χ (LS χ f (χ.order + 2))[i]) with hV
    have hle : V ≤ LinearMap.ker (σr cs x - LinearMap.id) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h3 := hfix _ (mem_LS.mp (List.getElem_mem (l := LS χ f (χ.order + 2)) i.2)).1
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      exact sub_eq_zero.mpr h3
    have hle2 : V ≤ LinearMap.ker (σr cs u - LinearMap.id) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h3 := h _ (mem_LS.mp (List.getElem_mem (l := LS χ f (χ.order + 2)) i.2)).1
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      exact sub_eq_zero.mpr h3
    have h4 := RlApi.reflLength_add_finrank_ker cs x
    have h5 : reflLength cs q + reflLength cs x = Fintype.card B := by
      rw [← Ncc.reflLength_cox cs χ]; exact (RlApi.absLe_iff cs _ _).mp hv
    have heq : V = LinearMap.ker (σr cs x - LinearMap.id) := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [h1]; omega
    intro v hv'
    have h7 : v ∈ V := by
      rw [heq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact hv'
    have h8 := hle2 h7
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h8

end RT

namespace RT

open Finset F16 F48 Conj86

open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

open private HXTROAux.union_in_fixed HXTROAux.pieces_in_K from Library.MilnorTools.OsignInsertDelete

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the data of a face of `Γ` in product form -/
theorem gamma_iff' (hirr : IsIrreducible M) (hL : LevelsL1 χ) {f : Finset (B →₀ ℝ)} : f ∈ gammaC χ ↔ f ⊆ aPos cs ∧
    absLe cs (PP (fun i => pi (FL χ f i)) (χ.order + 2)) (cox χ) ∧
      reflLength cs (PP (fun i => pi (FL χ f i)) (χ.order + 2)) = f.card := by
  rw [← F48.gammaJV_eq cs hirr χ hL (F49.compat_c1 cs χ)]
  unfold gammaJV
  rw [mem_filter, mem_powerset, JvList.jvProd_eq cs, jv_LS, LS_prod hL f le_rfl]

end Gen

/-- the number of `g`-orbits that meet `s` -/
noncomputable def oc {V : Type} [Fintype V] (g : Equiv.Perm V) (s : Finset V) : ℕ := (s.image (LCTRO.orbit g)).card

/-- the members of `X` fixed by `g` -/
noncomputable def fixedG {V : Type} (X : Finset (Finset V)) (g : Equiv.Perm V) : Finset (Finset V) :=
  X.filter fun s => s = s.map g.toEmbedding

theorem mem_fixedG {V : Type} {X : Finset (Finset V)} {g : Equiv.Perm V} {s : Finset V} :
    s ∈ fixedG X g ↔ s ∈ X ∧ s = s.map g.toEmbedding := by unfold fixedG; rw [mem_filter]

/-- the trace formula of the library with the fixed faces in place of the orbit complex -/
theorem rchi_fixed {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (g : Equiv.Perm V) (hcx : LCTRO.IsCx X) :
    LCTRO.rchiK X g = - ∑ s ∈ fixedG X g, (-1 : ℚ) ^ oc g s := by
  unfold LCTRO.rchiK oc
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun A => LCTRO.U A) (fun s => s.image (LCTRO.orbit g)) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2, _⟩ := HXTROAux.union_in_fixed g hA
    exact mem_fixedG.mpr ⟨h1, h2⟩
  · intro s hs
    rw [mem_fixedG] at hs
    convert (HXTROAux.pieces_in_K g hcx hs.1 hs.2).2
  · intro A hA
    convert (HXTROAux.union_in_fixed g hA).2.2
  · intro s hs
    rw [mem_fixedG] at hs
    convert (HXTROAux.pieces_in_K g hcx hs.1 hs.2).1
  · intro A hA
    have h := (HXTROAux.union_in_fixed g hA).2.2
    have h2 : (LCTRO.U A).image (LCTRO.orbit g) = A := by convert h
    congr 2
    convert congrArg Finset.card h2.symm

variable (Q : F18.CoxFactor)

noncomputable local instance instFQ : Fintype Q.G := Fintype.ofFinite _

set_option maxHeartbeats 2000000 in
theorem trace_fixed (g : Equiv.Perm (LTJ.Vt Q)) (hmap : ∀ s ∈ LTJ.Xc Q, s.map g.toEmbedding ∈ LTJ.Xc Q)
    (φ : (k : ℕ) → (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k)) (hφ : LTJ.Induced Q g φ) :
    LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
      (-1 : ℚ) ^ Fintype.card Q.B * ∑ s ∈ fixedG (LTJ.Xc Q) g, (-1 : ℚ) ^ oc g s := by
  have hcx := HXLTJAux.xc_isCx Q
  have hT := (LCTRO.unitProof_TRO (LTJ.Vt Q) (LTJ.Xc Q) g hcx hmap).2 φ hφ
  rw [Finset.sum_eq_single (Fintype.card Q.B)] at hT
  · have h1 := rchi_fixed (LTJ.Xc Q) g hcx
    rw [h1, pow_succ] at hT
    have hp : ((-1 : ℚ) ^ Fintype.card Q.B) * (-1) ^ Fintype.card Q.B = 1 := by rw [← mul_pow]; norm_num
    have halg : ∀ P t R : ℚ, P * P = 1 → P * -1 * t = -R → t = P * R := by
      intro P t R h h'
      calc t = (P * P) * t := by rw [h, one_mul]
        _ = -(P * (P * -1 * t)) := by ring
        _ = _ := by rw [h']; ring
    exact halg _ _ _ hp hT
  · intro k _ hk
    have := G1D.unitProof_G1D Q k hk
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  · intro hn
    have hlt : Fintype.card (LTJ.Vt Q) < Fintype.card Q.B := by
      simp only [Finset.mem_range] at hn; omega
    have := HXLTJAux.H_sub_of_gt Q _ hlt
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]

/-- the fixed faces and the numbers of orbits depend only on the cyclic group -/
theorem fixed_congr {g g' : Equiv.Perm (LTJ.Vt Q)} {m n : ℕ} (h1 : g' = g ^ m) (h2 : g = g' ^ n) :
    ∑ s ∈ fixedG (LTJ.Xc Q) g, (-1 : ℚ) ^ oc g s = ∑ s ∈ fixedG (LTJ.Xc Q) g', (-1 : ℚ) ^ oc g' s := by
  have key : ∀ (g : Equiv.Perm (LTJ.Vt Q)) (m : ℕ) (s : Finset (LTJ.Vt Q)), s = s.map g.toEmbedding → s = s.map (g ^ m).toEmbedding := by
    intro g m s h
    have hm : ∀ x, g x ∈ s ↔ x ∈ s := fun x => by
      constructor
      · intro hx; rw [h] at hx; simpa using hx
      · intro hx; rw [h]; exact Finset.mem_map_of_mem _ hx
    have hm' : ∀ x, (g ^ m) x ∈ s ↔ x ∈ s := by
      induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hm, ih]
    ext x
    rw [Finset.mem_map_equiv, ← hm' ((Equiv.symm (g ^ m)) x), Equiv.apply_symm_apply]
  have hsc : ∀ (g : Equiv.Perm (LTJ.Vt Q)) (m : ℕ) x y, (g ^ m).SameCycle x y → g.SameCycle x y := by
    rintro g m x y ⟨i, hi⟩; exact ⟨m * i, by rw [zpow_mul, zpow_natCast]; exact hi⟩
  have ho : LCTRO.orbit g = LCTRO.orbit g' := by
    funext x; ext y
    simp only [LCTRO.orbit, mem_filter, mem_univ, true_and]
    exact ⟨fun h => hsc g' n x y (h2 ▸ h), fun h => hsc g m x y (h1 ▸ h)⟩
  have hf : fixedG (LTJ.Xc Q) g = fixedG (LTJ.Xc Q) g' := by
    ext s
    rw [mem_fixedG, mem_fixedG]
    exact and_congr_right fun _ => ⟨fun h => by rw [h1]; exact key g m s h, fun h => by rw [h2]; exact key g' n s h⟩
  unfold oc
  rw [ho, hf]

theorem lvQ : LevelsL1 Q.chi := F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi

variable {Q}

/-- the vertex set of the face `(f, u W_f)` -/
noncomputable def Ph (f : Finset (Q.B →₀ ℝ)) (u : Q.G) : Finset (LTJ.Vt Q) :=
  univ.filter fun v => v.1.root ∈ f ∧ v.1.pt = σr Q.cs u (xv Q.chi v.1.root)

theorem mem_Ph {f : Finset (Q.B →₀ ℝ)} {u : Q.G} {v : LTJ.Vt Q} :
    v ∈ Ph f u ↔ v.1.root ∈ f ∧ v.1.pt = σr Q.cs u (xv Q.chi v.1.root) := by simp [Ph]

/-- the vertex `(a, u x_a)` -/
noncomputable def vt (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (u : Q.G) : LTJ.Vt Q :=
  ⟨⟨a, σr Q.cs u (xv Q.chi a)⟩, (F44.Vert.mem_verts_cpf Q.cs Q.chi _).mpr ⟨ha, u, rfl⟩⟩

theorem root_aPos (v : LTJ.Vt Q) : v.1.root ∈ aPos Q.cs := ((F44.Vert.mem_verts_cpf Q.cs Q.chi _).mp v.2).1

theorem vt_mem {f : Finset (Q.B →₀ ℝ)} {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (haf : a ∈ f) (u : Q.G) : vt a ha u ∈ Ph f u :=
  mem_Ph.mpr ⟨haf, rfl⟩

theorem vt_ext {v v' : LTJ.Vt Q} (h1 : v.1.root = v'.1.root) (h2 : v.1.pt = v'.1.pt) : v = v' := by
  apply Subtype.ext
  rcases v with ⟨⟨a, b⟩, _⟩; rcases v' with ⟨⟨a', b'⟩, _⟩
  simp only at h1 h2; subst h1; subst h2; rfl

theorem mem_Xc {s : Finset (LTJ.Vt Q)} : s ∈ LTJ.Xc Q ↔ ∃ f ∈ gammaC Q.chi, ∃ u, s = Ph f u := by
  rw [HXLTJAux.mem_xc, F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨f, hf, u, h⟩
    refine ⟨f, hf, u, ?_⟩
    ext v
    have h1 := (Finset.mem_map' (Function.Embedding.subtype (fun v => v ∈ verts (cpf Q.cs Q.chi))) (a := v) (s := s)).symm.trans (h v.1)
    rw [h1, mem_Ph]
    constructor
    · rintro ⟨a, ha, h2⟩; rw [← h2]; exact ⟨ha, rfl⟩
    · rintro ⟨h2, h3⟩; exact ⟨_, h2, by rw [← h3]⟩
  · rintro ⟨f, hf, u, rfl⟩
    refine ⟨f, hf, u, fun v => ?_⟩
    have hfa : f ⊆ aPos Q.cs := ((gamma_iff' Q.irr (lvQ Q)).mp hf).1
    rw [Finset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; obtain ⟨h2, h3⟩ := mem_Ph.mp hv; exact ⟨_, h2, by rw [← h3]; rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨vt a (hfa ha) u, vt_mem _ ha u, rfl⟩

theorem root_image {f : Finset (Q.B →₀ ℝ)} (hf : f ⊆ aPos Q.cs) (u : Q.G) : (Ph f u).image (fun v => v.1.root) = f := by
  ext a
  rw [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (mem_Ph.mp hv).1
  · intro ha; exact ⟨vt a (hf ha) u, vt_mem _ ha u, rfl⟩

/-- the points under the iterated rotation -/
theorem rx_iter (n : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i < Q.chi.order + 2) (ha : v.root ∈ lev Q.chi i) :
    (Rx Q.chi)^[n] v = ⟨(Rphi Q.chi)^[n] v.root, ((-1 : ℝ) ^ ((i + 2 * n) / (Q.chi.order + 2))) • v.pt⟩ := by
  induction n with
  | zero => simp [Nat.div_eq_of_lt hi]
  | succ n ih =>
    have hv' := F56.Base.iterate_rx_mem_verts Q n hv
    rw [Function.iterate_succ_apply', (F44.rx_eq Q.cs Q.chi (F56.Base.levelsL1_44 Q) _ hv').1, ih, Function.iterate_succ_apply']
    have hl := F47.Shared.lev_iterate Q.cs Q.chi (F56.Base.levelsL1_47 Q) (by omega) ha n
    set j := (i + 2 * n) % (Q.chi.order + 2) with hj
    have hjL : j < Q.chi.order + 2 := Nat.mod_lt _ (by omega)
    obtain ⟨t1, t2⟩ := F47.Shared.top_levels Q.cs Q.chi (F56.Base.levelsL1_47 Q)
    dsimp only
    rw [show i + 2 * (n + 1) = i + 2 * n + 2 by ring]
    by_cases hj2 : Q.chi.order ≤ j
    · rw [if_pos, F47.HalfApi.div_step_top (by omega) (by omega), pow_succ]
      · congr 1; simp
      · rcases Nat.lt_or_ge Q.chi.order j with h | h
        · have : j = Q.chi.order + 1 := by omega
          rw [this, t2] at hl; exact Or.inr hl
        · have : j = Q.chi.order := by omega
          rw [this, t1] at hl; exact Or.inl hl
    · rw [if_neg, F47.HalfApi.div_step_low (by omega) (by omega)]
      rintro (h | h)
      · have : (Rphi Q.chi)^[n] v.root ∈ lev Q.chi Q.chi.order := by rw [t1]; exact h
        have := Levels.lev_unique Q.cs Q.chi (lvQ Q) (by omega) (by omega) hl this; omega
      · have : (Rphi Q.chi)^[n] v.root ∈ lev Q.chi (Q.chi.order + 1) := by rw [t2]; exact h
        have := Levels.lev_unique Q.cs Q.chi (lvQ Q) (by omega) (by omega) hl this; omega

section Rot

variable {k l r A : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)}

theorem g_root (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) (v : LTJ.Vt Q) : (g v).1.root = (Rphi Q.chi)^[k] v.1.root := by
  obtain ⟨h1, h2⟩ := exists_lv' (lvQ Q) (root_aPos v)
  rw [hg, rx_iter k (F56.Base.act_mem_verts Q w v.2) h1 (show (act Q.cs w v.1).root ∈ _ from h2)]; rfl

theorem g_pow_root (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) (m : ℕ) (v : LTJ.Vt Q) :
    ((g ^ m) v).1.root = ((Rphi Q.chi)^[k])^[m] v.1.root := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, g_root hg, ih, Function.iterate_succ_apply']

/-- the data of a face of `Γ` in product form -/
theorem gamma_iff {f : Finset (Q.B →₀ ℝ)} : f ∈ gammaC Q.chi ↔ f ⊆ aPos Q.cs ∧
    absLe Q.cs (PP (fun i => pi (FL Q.chi f i)) (Q.chi.order + 2)) (cox Q.chi) ∧
      reflLength Q.cs (PP (fun i => pi (FL Q.chi f i)) (Q.chi.order + 2)) = f.card := gamma_iff' Q.irr (lvQ Q)

/-- the image of a vertex of `(f, u W_f)` -/
theorem g_pt (S : Sec Q.chi.order k l r A) (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) {u : Q.G} {v : LTJ.Vt Q} (hv : v ∈ Ph f u) :
    (g v).1.pt = σr Q.cs (w * u * (cox Q.chi ^ l * PP (fun i => pi (FL Q.chi f i)) A)⁻¹) (xv Q.chi (g v).1.root) := by
  obtain ⟨hfa, hv1, hv2⟩ := gamma_iff.mp hf
  obtain ⟨h1, h2⟩ := exists_lv' (lvQ Q) (root_aPos v)
  obtain ⟨h3, h4⟩ := mem_Ph.mp hv
  have hAL : A ≤ Q.chi.order + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  have hp := p_act (lvQ Q) hfa hv1 hv2 hAL h1 h3 h2
  set p := PP (fun i => pi (FL Q.chi f i)) A
  set i := lvl Q.chi v.1.root
  have hB : σr Q.cs (cox Q.chi ^ l * p) (xv Q.chi v.1.root) = σr Q.cs (cox Q.chi ^ nex l A i) (xv Q.chi v.1.root) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hp]
    unfold nex
    split_ifs
    · rfl
    · rw [pow_succ, F16.Glue.geometricRepresentation_mul_apply Q.cs (cox Q.chi ^ l) (cox Q.chi)]
  rw [g_root hg, theta_xv (lvQ Q) S h1 h2, ← hB, map_smul, F16.Glue.geometricRepresentation_mul_apply Q.cs (w * u),
    F16.Glue.geometricRepresentation_inv_apply_apply, hg, rx_iter k (F56.Base.act_mem_verts Q w v.2) h1 (show (act Q.cs w v.1).root ∈ _ from h2)]
  change _ • σr Q.cs w v.1.pt = _
  rw [h4, F16.Glue.geometricRepresentation_mul_apply]

/-- **the fixed faces**: `(f, u W_f)` is fixed iff `f` is stable under the rotation of the labels and `u⁻¹ w u B⁻¹ ∈ W_f` -/
theorem fixed_iff (S : Sec Q.chi.order k l r A) (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) (u : Q.G) : Ph f u = (Ph f u).map g.toEmbedding ↔ (∀ a ∈ f, (Rphi Q.chi)^[k] a ∈ f) ∧
      u⁻¹ * w * u * (cox Q.chi ^ l * PP (fun i => pi (FL Q.chi f i)) A)⁻¹ ∈
        Par Q.cs ((PP (fun i => pi (FL Q.chi f i)) (Q.chi.order + 2))⁻¹ * cox Q.chi) := by
  obtain ⟨hfa, hv1, hv2⟩ := gamma_iff.mp hf
  set Bi := cox Q.chi ^ l * PP (fun i => pi (FL Q.chi f i)) A
  have himg : (∀ a ∈ f, (Rphi Q.chi)^[k] a ∈ f) → f.image ((Rphi Q.chi)^[k]) = f := by
    intro hst
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact hst a ha
    · rw [card_image_of_injOn ((theta_inj (lvQ Q) k).mono (by exact_mod_cast hfa))]
  have hpt : ∀ y : Q.B →₀ ℝ, σr Q.cs (u⁻¹ * w * u * Bi⁻¹) y = y ↔ σr Q.cs (w * u * Bi⁻¹) y = σr Q.cs u y := by
    intro y
    rw [show u⁻¹ * w * u * Bi⁻¹ = u⁻¹ * (w * u * Bi⁻¹) by group, F16.Glue.geometricRepresentation_mul_apply Q.cs u⁻¹]
    constructor
    · intro h; conv_rhs => rw [← h]
      rw [F16.Glue.geometricRepresentation_apply_inv_apply]
    · intro h; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [stab_face (lvQ Q) hfa hv1 hv2]
  constructor
  · intro h
    have hm : ∀ v ∈ Ph f u, g v ∈ Ph f u := fun v hv => by rw [h]; exact Finset.mem_map_of_mem _ hv
    have hst : ∀ a ∈ f, (Rphi Q.chi)^[k] a ∈ f := by
      intro a ha
      have := (mem_Ph.mp (hm _ (vt_mem (hfa ha) ha u))).1
      rwa [g_root hg] at this
    refine ⟨hst, ?_⟩
    intro b hb
    rw [← himg hst, mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have h1 := vt_mem (hfa ha) ha u
    have h2 := (mem_Ph.mp (hm _ h1)).2
    rw [g_pt S hg hf h1, g_root hg] at h2
    exact (hpt _).mpr h2
  · rintro ⟨hst, h⟩
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [card_map])
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
    have h1 : (g v).1.root ∈ f := by rw [g_root hg]; exact hst _ (mem_Ph.mp hv).1
    refine mem_Ph.mpr ⟨h1, ?_⟩
    change (g v).1.pt = _
    rw [g_pt S hg hf hv]
    exact (hpt _).mp (h _ h1)

theorem Ph_eq_iff {f : Finset (Q.B →₀ ℝ)} (hfa : f ⊆ aPos Q.cs) (u v : Q.G) :
    Ph f v = Ph f u ↔ ∀ a ∈ f, σr Q.cs (u⁻¹ * v) (xv Q.chi a) = xv Q.chi a := by
  have hpt : ∀ y : Q.B →₀ ℝ, σr Q.cs (u⁻¹ * v) y = y ↔ σr Q.cs v y = σr Q.cs u y := by
    intro y
    rw [F16.Glue.geometricRepresentation_mul_apply]
    constructor
    · intro h; conv_rhs => rw [← h]
      rw [F16.Glue.geometricRepresentation_apply_inv_apply]
    · intro h; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
  constructor
  · intro h a ha
    rw [hpt]
    have h1 := vt_mem (hfa ha) ha v
    rw [h] at h1
    exact (mem_Ph.mp h1).2
  · intro h; ext x
    rw [mem_Ph, mem_Ph]
    refine and_congr_right fun hx => ?_
    rw [(hpt _).mp (h _ hx)]

theorem card_image_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (S : Finset α) (F : α → β) (H : α → γ) (h : ∀ a ∈ S, ∀ b ∈ S, F a = F b ↔ H a = H b) :
    (S.image F).card = (S.image H).card := by
  have e1 : (S.image F) = (S.image fun a => (F a, H a)).image Prod.fst := by rw [image_image]; rfl
  have e2 : (S.image H) = (S.image fun a => (F a, H a)).image Prod.snd := by rw [image_image]; rfl
  rw [e1, e2]
  refine (card_image_of_injOn ?_).trans (card_image_of_injOn ?_).symm
  · rintro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact Prod.ext hxy ((h a ha b hb).mp hxy)
  · rintro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact Prod.ext ((h a ha b hb).mpr hxy) hxy

theorem orbit_eq {V : Type} [Fintype V] (g : Equiv.Perm V) (x y : V) : LCTRO.orbit g x = LCTRO.orbit g y ↔ g.SameCycle x y := by
  constructor
  · intro h
    have : y ∈ LCTRO.orbit g x := by rw [h]; simp [LCTRO.orbit, Equiv.Perm.SameCycle.refl]
    simpa [LCTRO.orbit] using this
  · intro h; ext a; simp only [LCTRO.orbit, mem_filter, mem_univ, true_and]
    exact ⟨fun z => h.symm.trans z, h.trans⟩

/-- the number of orbits on a fixed face -/
theorem orbit_count (S : Sec Q.chi.order k l r A) (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) {f : Finset (Q.B →₀ ℝ)}
    (hfa : f ⊆ aPos Q.cs) (u : Q.G) (hfix : Ph f u = (Ph f u).map g.toEmbedding) :
    oc g (Ph f u) = ∑ j : Fin A, ((FL Q.chi f j).image (orb (cox Q.chi ^ (l * r + 1)))).card := by
  have e0 : oc g (Ph f u) = ((Ph f u).image (LCTRO.orbit g)).card := by unfold oc; congr!
  rw [e0]
  set τ := cox Q.chi ^ (l * r + 1) with hτ
  set s := Ph f u with hs
  have hL := lvQ Q
  have hAL : A ≤ Q.chi.order + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  have hm : ∀ (m : ℕ), ∀ v ∈ s, (g ^ m) v ∈ s := by
    intro m; induction m with
    | zero => intro v hv; simpa using hv
    | succ m ih => intro v hv; rw [pow_succ', Equiv.Perm.mul_apply]; rw [hfix]; exact Finset.mem_map_of_mem _ (ih v hv)
  have huniq : ∀ v ∈ s, ∀ v' ∈ s, v.1.root = v'.1.root → v = v' := by
    intro v hv v' hv' h
    exact vt_ext h (by rw [(mem_Ph.mp hv).2, (mem_Ph.mp hv').2, h])
  have hrm : ∀ (m : ℕ) {i : ℕ} (hi : i < A) {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi i), ((Rphi Q.chi)^[k])^[r * m] a ∈ lev Q.chi i ∧
      rootRefl Q.cs (((Rphi Q.chi)^[k])^[r * m] a) = τ ^ m * rootRefl Q.cs a * (τ ^ m)⁻¹ := by
    intro m i hi a ha
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      have h1 := theta_r hL S hi ih.1
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      refine ⟨h1.1, ?_⟩
      rw [h1.2, ih.2, ← hτ, pow_succ' τ]; group
  set s0 := s.filter fun v => lvl Q.chi v.1.root < A with hs0
  have e1 : s.image (LCTRO.orbit g) = s0.image (LCTRO.orbit g) := by
    apply subset_antisymm
    · intro O hO
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hO
      have key : ∀ n, ∀ v ∈ s, lvl Q.chi v.1.root ≤ n → LCTRO.orbit g v ∈ s0.image (LCTRO.orbit g) := by
        intro n
        induction n with
        | zero =>
          intro v hv h
          exact mem_image_of_mem _ (mem_filter.mpr ⟨hv, by have := S.hA; omega⟩)
        | succ n ih =>
          intro v hv h
          by_cases h1 : lvl Q.chi v.1.root < A
          · exact mem_image_of_mem _ (mem_filter.mpr ⟨hv, h1⟩)
          · obtain ⟨h2, h3⟩ := exists_lv' hL (root_aPos v)
            have h4 := (theta hL S h2 h3).1
            unfold nlv at h4; rw [if_pos (by omega)] at h4
            have h5 : g v ∈ s := by have := hm 1 v hv; rwa [pow_one] at this
            have h6 : lvl Q.chi (g v).1.root = lvl Q.chi v.1.root - A := by
              rw [g_root hg]; exact lvl_eq Q.cs Q.chi hL (by omega) h4
            have h7 := ih (g v) h5 (by have := S.hA; omega)
            rwa [(orbit_eq g v (g v)).mpr ⟨1, by simp⟩]
      exact key _ v hv le_rfl
    · exact image_subset_image (filter_subset _ _)
  have e2 : (s0.image (LCTRO.orbit g)).card = (s0.image fun v => (lvl Q.chi v.1.root, orb τ (rootRefl Q.cs v.1.root))).card := by
    apply card_image_congr
    intro v hv v' hv'
    rw [hs0, mem_filter] at hv hv'
    obtain ⟨h2, h3⟩ := exists_lv' hL (root_aPos v)
    obtain ⟨h2', h3'⟩ := exists_lv' hL (root_aPos v')
    rw [orbit_eq, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨m, hm'⟩ := h.exists_nat_pow_eq
      have h4 := g_pow_root hg m v
      rw [hm'] at h4
      have hrpos := S.hr
      obtain ⟨m1, ρ, hρ, rfl⟩ : ∃ m1 ρ, ρ < r ∧ m = ρ + r * m1 := ⟨m / r, m % r, Nat.mod_lt _ hrpos, (Nat.mod_add_div m r).symm⟩
      rw [Function.iterate_add_apply] at h4
      obtain ⟨h5, h6⟩ := hrm m1 hv.2 h3
      rcases Nat.eq_zero_or_pos ρ with h0 | h0
      · subst h0
        rw [Function.iterate_zero_apply] at h4
        rw [← h4] at h5 h6
        have h7 := lvl_eq Q.cs Q.chi hL (by omega) h5
        exact ⟨h7.symm, (orb_eq (mem_orb.mpr ⟨m1, h6⟩)).symm⟩
      · exfalso
        obtain ⟨q, rfl⟩ : ∃ q, ρ = q + 1 := ⟨ρ - 1, by omega⟩
        have h7 := (theta_iter hL S hv.2 h5 q (by omega)).1
        rw [← h4] at h7
        have h8 : (q + 1 + 1) * A ≤ r * A := Nat.mul_le_mul_right A (by omega)
        have h9 : (q + 1 + 1) * A = (q + 1) * A + A := by ring
        have h11 : A ≤ (q + 1) * A := Nat.le_mul_of_pos_left A (by omega)
        have h12 := S.hrA
        have h10 := lvl_eq Q.cs Q.chi hL (by omega) h7
        have := hv'.2; omega
    · rintro ⟨h4, h5⟩
      have h6 : rootRefl Q.cs v'.1.root ∈ orb τ (rootRefl Q.cs v.1.root) := by rw [h5]; exact self_mem_orb _
      obtain ⟨m, h6⟩ := mem_orb.mp h6
      obtain ⟨h7, h8⟩ := hrm m hv.2 h3
      rw [h4] at h7
      have h9 := lab_inj hL h2' h7 h3' (by rw [h8, h6])
      refine ⟨(r * m : ℕ), ?_⟩
      rw [zpow_natCast]
      exact huniq _ (hm _ v hv.1) _ hv'.1 (by rw [g_pow_root hg, h9])
  have e3 : (s0.image fun v => (lvl Q.chi v.1.root, orb τ (rootRefl Q.cs v.1.root))) =
      (univ : Finset (Fin A)).biUnion fun j => ((FL Q.chi f j).image (orb τ)).image fun O => ((j : ℕ), O) := by
    ext ⟨i, O⟩
    simp only [mem_image, mem_biUnion, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨v, hv, rfl, rfl⟩
      rw [hs0, mem_filter] at hv
      obtain ⟨h2, h3⟩ := exists_lv' hL (root_aPos v)
      exact ⟨⟨_, hv.2⟩, _, ⟨_, mem_Fl.mpr ⟨_, (mem_Ph.mp hv.1).1, h3, rfl⟩, rfl⟩, rfl, rfl⟩
    · rintro ⟨j, O', ⟨t, ht, rfl⟩, rfl, rfl⟩
      obtain ⟨a, ha, h3, rfl⟩ := mem_Fl.mp ht
      have h4 : lvl Q.chi a = j := lvl_eq Q.cs Q.chi hL (by have := j.2; omega) h3
      refine ⟨vt a (hfa ha) u, mem_filter.mpr ⟨vt_mem _ ha u, ?_⟩, h4, rfl⟩
      change lvl Q.chi a < A
      rw [h4]; exact j.2
  rw [e1, e2, e3, card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => card_image_of_injective _ fun O O' h => (Prod.mk.inj h).2
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨O, _, rfl⟩ := mem_image.mp hx
    obtain ⟨O', _, h⟩ := mem_image.mp hy
    exact hij (Fin.ext (Prod.mk.inj h).1.symm)

end Rot

end RT

namespace RT

open Finset F16 F48 Conj86

open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ3 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {k l r A : ℕ}

/-- the extension of a tuple by empty sets -/
noncomputable def XN {W : Type} {A : ℕ} (X : Fin A → Finset W) (i : ℕ) : Finset W := if h : i < A then X ⟨i, h⟩ else ∅

theorem XN_lt {X : Fin A → Finset W} {i : ℕ} (h : i < A) : XN X i = X ⟨i, h⟩ := by unfold XN; rw [dif_pos h]

/-- the products of the label set of a first sector -/
theorem fX_prod (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : Sec χ.order k l r A) {X : Fin A → Finset W} (hX : ∀ j : Fin A, X j ⊆ Ts χ j) :
    PP (fun i => pi (FL χ (fX χ l A (XN X)) i)) A = rpr (fun j => pi (X j)) ∧
      PP (fun i => pi (FL χ (fX χ l A (XN X)) i)) (χ.order + 2) = qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j)) ∧
        (fX χ l A (XN X)).card = r * ∑ j, (X j).card := by
  have hAL : A ≤ χ.order + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  have hXN : ∀ i < A, XN X i ⊆ Ts χ i := fun i hi => by rw [XN_lt hi]; exact hX ⟨i, hi⟩
  have hF : ∀ i < χ.order + 2, FL χ (fX χ l A (XN X)) i = Ex χ l A (XN X) i := fun i hi => Fl_fX hL h2 S hXN hi
  have hper : ∀ i, pi (Ex χ l A (XN X) (i + A)) = (cox χ ^ l)⁻¹ * pi (Ex χ l A (XN X) i) * (cox χ ^ l)⁻¹⁻¹ := by
    intro i
    rw [Ex_add S.hA]
    exact pi_conj _ (fun s hs t ht => slice_comm hL h2 i s (Ex_sub hL h2 S hXN i hs) t (Ex_sub hL h2 S hXN i ht)) _
  have e1 : PP (fun i => pi (Ex χ l A (XN X) i)) A = rpr (fun j => pi (X j)) :=
    (rpr_eq_PP _ _ fun i => by rw [Ex_lt i.2, XN_lt i.2]).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]; exact PP_congr fun i hi => by rw [hF i (by omega)]
  · rw [← e1, ← PP_per hper, S.hrA]; exact PP_congr fun i hi => by rw [hF i hi]
  · have hsub : fX χ l A (XN X) ⊆ aPos cs := by unfold fX; exact filter_subset _ _
    rw [card_sum hL hsub, Finset.sum_congr rfl fun i hi => by rw [hF i (mem_range.mp hi)], ← S.hrA]
    have h1 : ∀ n : ℕ, ∑ i ∈ range (n * A), (Ex χ l A (XN X) i).card = n * ∑ j, (X j).card := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i => (Ex χ l A (XN X) (n * A + i)).card)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm (n * A), Ex_mul S.hA _ j.2, card_image_of_injective _ (conj_inj _), XN_lt j.2]
    exact h1 r

/-- the face condition for the label set of a first sector -/
theorem fX_gamma (hirr : IsIrreducible M) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : Sec χ.order k l r A) {X : Fin A → Finset W}
    (hX : ∀ j : Fin A, X j ⊆ Ts χ j) : fX χ l A (XN X) ∈ gammaC χ ↔
      ∑ j, (X j).card = reflLength cs (rpr fun j => pi (X j)) ∧
        reflLength cs (qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j))) = r * reflLength cs (rpr fun j => pi (X j)) ∧
        reflLength cs (qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j))) +
          reflLength cs ((qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j)))⁻¹ * cox χ) = reflLength cs (cox χ) := by
  obtain ⟨_, e2, e3⟩ := fX_prod hL h2 S hX
  have hlen : ∑ j, reflLength cs (pi (X j)) = ∑ j, (X j).card := Finset.sum_congr rfl fun j _ => (slice_basic hL h2 j (hX j)).2
  have hiff := len_iff (cs := cs) (χ := χ) (a := (cox χ ^ l)⁻¹) S.hr (fun j => pi (X j))
  rw [hlen] at hiff
  rw [gamma_iff' hirr hL, e2, e3, ← hiff, RlApi.absLe_iff]
  constructor
  · rintro ⟨_, h3, h4⟩; rw [← h4]; exact h3
  · intro h
    obtain ⟨h3, h4, h5⟩ := hiff.mp h
    exact ⟨filter_subset _ _, h5, by rw [h3, h4]⟩

end Gen

variable {Q : F18.CoxFactor} {k l r A : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)}

/-- **the sum over the fixed faces is the sum over the first sectors** -/
theorem sum_sectors (S : Sec Q.chi.order k l r A) (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) :
    ∑ s ∈ fixedG (LTJ.Xc Q) g, (-1 : ℚ) ^ oc g s =
      ∑ X ∈ Fintype.piFinset (fun j : Fin A => Ss (cox Q.chi ^ (l * r + 1)) (Ts Q.chi j)),
        (∏ j, sg (cox Q.chi ^ (l * r + 1)) (X j)) * (if ∑ j, (X j).card = reflLength Q.cs (rpr fun j => pi (X j)) then
          Nw Q.cs Q.chi (cox Q.chi ^ l)⁻¹ r w (rpr fun j => pi (X j)) else 0) := by
  have hL := lvQ Q
  have h2 : 2 ≤ Q.chi.order := F59.Orb.order_ge_two Q
  set τ := cox Q.chi ^ (l * r + 1) with hτ
  let rs : Finset (LTJ.Vt Q) → Finset (Q.B →₀ ℝ) := fun s => s.image fun v => v.1.root
  let ph : Finset (LTJ.Vt Q) → Fin A → Finset Q.G := fun s j => FL Q.chi (rs s) j
  have hdata : ∀ s ∈ fixedG (LTJ.Xc Q) g, ∃ f ∈ gammaC Q.chi, ∃ u, s = Ph f u ∧ f ⊆ aPos Q.cs ∧ rs s = f ∧
      ∀ a ∈ f, (Rphi Q.chi)^[k] a ∈ f := by
    intro s hs
    obtain ⟨h1, h3⟩ := mem_fixedG.mp hs
    obtain ⟨f, hf, u, rfl⟩ := mem_Xc.mp h1
    have hfa := (gamma_iff.mp hf).1
    exact ⟨f, hf, u, rfl, hfa, root_image hfa u, ((fixed_iff S hg hf u).mp h3).1⟩
  have hmaps : ∀ s ∈ fixedG (LTJ.Xc Q) g, ph s ∈ Fintype.piFinset (fun j : Fin A => Ss τ (Ts Q.chi j)) := by
    intro s hs
    obtain ⟨f, _, u, _, hfa, h3, hst⟩ := hdata s hs
    rw [Fintype.mem_piFinset]
    intro j
    simp only [ph]
    rw [h3]
    exact Fl_Ss hL h2 S hfa hst j.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Fintype.mem_piFinset] at hX
  have hX' : ∀ j, X j ⊆ Ts Q.chi j ∧ Stab τ (X j) := fun j => by have := hX j; rwa [Ss, mem_filter, mem_powerset] at this
  obtain ⟨e1, e2, e3⟩ := fX_prod hL h2 S fun j => (hX' j).1
  have hΓ := fX_gamma Q.irr hL h2 S fun j => (hX' j).1
  set f := fX Q.chi l A (XN X) with hf
  set p := rpr (fun j => pi (X j)) with hp
  have hfa : f ⊆ aPos Q.cs := filter_subset _ _
  have hXst : ∀ i < A, Stab (cox Q.chi ^ (l * r + 1)) (XN X i) := fun i hi => by rw [XN_lt hi]; exact (hX' _).2
  have hst : ∀ a ∈ f, (Rphi Q.chi)^[k] a ∈ f := fun a ha => (fX_theta hL S hXst (hfa ha)).mpr ha
  have hAL : A ≤ Q.chi.order + 2 := by rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr
  have hFL : ∀ j : Fin A, FL Q.chi f j = X j := fun j => by
    rw [hf, Fl_fX hL h2 S (fun i hi => by rw [XN_lt hi]; exact (hX' _).1) (by have := j.2; omega), Ex_lt j.2, XN_lt j.2]
  have hback : ∀ s ∈ fixedG (LTJ.Xc Q) g, ph s = X → f ∈ gammaC Q.chi ∧ ∃ u, s = Ph f u := by
    intro s hs hsX
    obtain ⟨f', hf', u, h1, hfa', h3, hst'⟩ := hdata s hs
    have : f = f' := by
      refine fX_Fl hL h2 S hfa' hst' fun i hi => ?_
      rw [XN_lt hi, ← hsX]; simp only [ph]; rw [h3]
    rw [this]; exact ⟨hf', u, h1⟩
  by_cases hG : f ∈ gammaC Q.chi
  · have hG' := hΓ.mp hG
    rw [if_pos hG'.1]
    unfold Nw
    rw [if_pos hG'.2]
    set x := (qprod (cox Q.chi ^ l)⁻¹ r p)⁻¹ * cox Q.chi with hx
    set U : Finset Q.G := univ.filter fun u => u⁻¹ * w * u * ((cox Q.chi ^ l)⁻¹⁻¹ * p)⁻¹ ∈ Par Q.cs x with hU
    have hfixu : ∀ u, Ph f u = (Ph f u).map g.toEmbedding ↔ u ∈ U := by
      intro u
      rw [fixed_iff S hg hG u, e1, e2, hU, mem_filter, inv_inv]
      exact ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨hst, h.2⟩⟩
    have hPh : ∀ u v, Ph f v = Ph f u ↔ u⁻¹ * v ∈ Par Q.cs x := by
      intro u v
      have h5 := stab_face hL hfa (gamma_iff.mp hG).2.1 (gamma_iff.mp hG).2.2 (u⁻¹ * v)
      rw [e2] at h5
      rw [Ph_eq_iff hfa, h5]
    have hset : (fixedG (LTJ.Xc Q) g).filter (fun s => ph s = X) = U.image (Ph f) := by
      ext s
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨_, u, rfl⟩ := hback s h3 h4
        exact ⟨u, (hfixu u).mp (mem_fixedG.mp h3).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨mem_fixedG.mpr ⟨mem_Xc.mpr ⟨f, hG, u, rfl⟩, (hfixu u).mpr hu⟩, ?_⟩
        funext j
        simp only [ph, rs]
        rw [root_image hfa u, hFL]
    have hval : ∀ s ∈ U.image (Ph f), (-1 : ℚ) ^ oc g s = ∏ j, sg τ (X j) := by
      intro s hs
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
      rw [orbit_count S hg hfa u ((hfixu u).mpr hu), ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hFL]; rfl
    have hcount := card_coset (Par Q.cs x) U (Ph f) (fun u _ v => hPh u v) (by
      intro u hu v hv
      rw [← hfixu] at hu ⊢
      rw [(hPh u v).mpr hv]; exact hu)
    have hne : (Nat.card (Par Q.cs x) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hfc : fixCount (Par Q.cs) w x ((cox Q.chi ^ l)⁻¹⁻¹ * p) = U.card := by unfold fixCount; rw [hU]
    rw [hset, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm, hfc, hcount]
    congr 1
    push_cast
    rw [mul_div_assoc, div_self hne, mul_one]
    congr!
  · have hset : (fixedG (LTJ.Xc Q) g).filter (fun s => ph s = X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs h; exact hG (hback s hs h).1
    rw [hset, sum_empty]
    symm
    apply mul_eq_zero_of_right
    split_ifs with h
    · unfold Nw; rw [if_neg fun h' => hG (hΓ.mpr ⟨h, h'⟩)]
    · rfl

theorem rx_period {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[Q.chi.order + 2] v = v := by
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi _).mp hv).1
  obtain ⟨h1, h2⟩ := exists_lv' (lvQ Q) ha
  have e : (lvl Q.chi v.root + 2 * (Q.chi.order + 2)) / (Q.chi.order + 2) = 2 := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1]
  have h3 := (F47.HalfApi.iterate_eq Q.cs Q.chi (lvQ Q) (by omega) h2 (Q.chi.order + 2)).2
  rw [rx_iter _ hv h1 h2, e, h3, e, Nat.add_sub_cancel]
  have h4 : (Q.chi.prod true * Q.chi.prod false) ^ Q.chi.order = 1 := pow_orderOf_eq_one _
  rw [h4, F16.Glue.geometricRepresentation_one_apply]
  norm_num

theorem rx_period_mul (n m : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[n + m * (Q.chi.order + 2)] v = (Rx Q.chi)^[n] v := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← add_assoc, Function.iterate_add_apply, rx_period hv, ih]

theorem g_pow (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) (m : ℕ) (v : LTJ.Vt Q) :
    ((g ^ m) v).1 = (Rx Q.chi)^[m * k] (act Q.cs (w ^ m) v.1) := by
  have hact : ∀ (a b : Q.G) (v : CPFVtx Q.B), act Q.cs a (act Q.cs b v) = act Q.cs (a * b) v := by
    intro a b v; unfold act; dsimp only; rw [F16.Glue.geometricRepresentation_mul_apply]
  induction m with
  | zero => simp [act, F16.Glue.geometricRepresentation_one_apply]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hg, ih, ← F56.Rot.iterate_rx_act Q w _ (F56.Base.act_mem_verts Q _ v.2), hact,
      ← Function.iterate_add_apply, ← pow_succ']
    congr 2; ring

/-- the choice of the multiplier -/
theorem exists_mult (h k N : ℕ) (h2 : 2 ≤ h) (hN : 0 < N) (hLN : h + 2 ∣ N) :
    ∃ u l r A, u.Coprime N ∧ Sec h (u * k + 1 * (h + 2)) l r A := by
  set L := h + 2 with hL
  have hL0 : 0 < L := by omega
  set A := Nat.gcd (2 * k) L with hA
  have hA0 : 0 < A := Nat.gcd_pos_of_pos_right _ hL0
  obtain ⟨r, hr⟩ : A ∣ L := Nat.gcd_dvd_right _ _
  obtain ⟨m, hm⟩ : A ∣ 2 * k := Nat.gcd_dvd_left _ _
  have hr0 : 0 < r := by rcases Nat.eq_zero_or_pos r with h0 | h0; · rw [h0, mul_zero] at hr; omega
                         · exact h0
  have hcop : Nat.Coprime m r := by
    have h1 : Nat.gcd (A * m) (A * r) = A := by rw [← hm, ← hr]
    rw [Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hA0 (by rw [h1, mul_one])
  have hrN : r ∣ N := (Dvd.intro_left A hr.symm).trans hLN
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hrN (-(ZMod.unitOfCoprime m hcop)⁻¹)
  set u := (U : ZMod N).val with hu
  have hucop : u.Coprime N := ZMod.val_coe_unit_coprime U
  have hur : (u : ZMod r) = -((ZMod.unitOfCoprime m hcop)⁻¹ : (ZMod r)ˣ) := by
    have h1 := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) hU
    simp only [ZMod.unitsMap_val, Units.val_neg] at h1
    rw [← h1, hu, ZMod.natCast_val]
  have hdvd : r ∣ m * u + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hur, mul_neg, ← ZMod.coe_unitOfCoprime m hcop, Units.mul_inv]; ring
  obtain ⟨z, hz⟩ := hdvd
  set k' := u * k + 1 * L with hk'
  have h3 : 2 * k' + A = L * (z + 2) := by
    have : A * (m * u + 1) = A * (r * z) := by rw [hz]
    rw [hk']
    calc 2 * (u * k + 1 * L) + A = (2 * k) * u + A + 2 * L := by ring
      _ = A * (m * u + 1) + 2 * L := by rw [hm]; ring
      _ = (A * r) * z + 2 * L := by rw [this]; ring
      _ = _ := by rw [← hr]; ring
  have hAL : A ≤ L := Nat.le_of_dvd hL0 (Nat.gcd_dvd_right _ _)
  have hk'L : L ≤ k' := by rw [hk']; omega
  have h4 : z + 2 ≤ k' := by
    have h5 : L * (z + 2) ≤ L * k' := by
      rw [← h3]
      have : 4 * k' ≤ L * k' := Nat.mul_le_mul_right k' (by omega)
      omega
    exact Nat.le_of_mul_le_mul_left h5 hL0
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h4
  refine ⟨u, l, r, A, hucop, hA0, hr0, by rw [mul_comm]; exact hr.symm, ?_⟩
  change h * k' = l * L + A
  have h6 : h * k' + 2 * k' = L * k' := by rw [hL]; ring
  have h7 : L * k' = L * (z + 2) + l * L := by conv_lhs => rw [hl]
                                               ring
  omega

/-- **the property of an eigenspace dimension under a power prime to the orders** -/
def GalD {W : Type} [Group W] (d : W → ℂ → ℕ) : Prop :=
  ∀ (w : W) (μ : ℂ) (u N : ℕ), μ ^ N = 1 → w ^ N = 1 → u.Coprime N → d (w ^ u) (μ ^ u) = d w μ

/-- **Conjecture 8.6 (m = 1), relative to the Fuss parking count (NC) only.** For every finite irreducible Coxeter factor `Q`, every
`k`, `w`, every vertex permutation `g = R^k ∘ w` of `CPF(W)` and every induced family `φ` on the reduced rational homology, the trace in
the top degree is `(-1)^n (-h - 1)^(d w (exp(2 π i k / (h + 2))))`. -/
theorem rot_trace (Q : F18.CoxFactor) (d : Q.G → ℂ → ℕ) (hd : GalD d) (hNC : NC Q.cs Q.chi d) (k : ℕ) (w : Q.G)
    (g : Equiv.Perm (LTJ.Vt Q)) (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1))
    (φ : (k : ℕ) → (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k)) (hφ : LTJ.Induced Q g φ) :
    LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = (-1 : ℚ) ^ Fintype.card Q.B *
      (-(Q.chi.order : ℚ) - 1) ^ d w (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))) := by
  have h2 : 2 ≤ Q.chi.order := F59.Orb.order_ge_two Q
  have hmap : ∀ s ∈ LTJ.Xc Q, s.map g.toEmbedding ∈ LTJ.Xc Q := by
    intro s hs
    rw [HXLTJAux.mem_xc] at hs ⊢
    have h1 := F56.Rot.iterate_rx_isSimpAut Q k
    have h3 := F52.Shared.act_isSimpAut Q w
    have h4 := (h3.2 _ (HXLTJAux.sub_verts Q s)).mp hs
    have h5 := (h1.2 _ (HXLTJAux.face_sub_verts Q h4)).mp h4
    convert h5 using 1
    rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro v _
    exact hg v
  rw [trace_fixed Q g hmap φ hφ]
  congr 1
  set L := Q.chi.order + 2 with hL
  have hog : 0 < orderOf g := orderOf_pos g
  have how : 0 < orderOf w := orderOf_pos w
  obtain ⟨u, l, r, A, hu, S⟩ := exists_mult Q.chi.order k (L * orderOf w * orderOf g) h2
    (Nat.mul_pos (Nat.mul_pos (by omega) how) hog) (Dvd.intro (orderOf w * orderOf g) (by ring))
  have hug : u.Coprime (orderOf g) := Nat.Coprime.coprime_mul_left_right hu
  have huLw : u.Coprime (L * orderOf w) := Nat.Coprime.coprime_mul_right_right hu
  obtain ⟨n, hn⟩ : ∃ n, g = (g ^ u) ^ n := by
    obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime hug
    exact ⟨n, hn.symm⟩
  rw [fixed_congr Q (g' := g ^ u) rfl hn]
  have hg' : ∀ v, ((g ^ u) v).1 = (Rx Q.chi)^[u * k + 1 * (Q.chi.order + 2)] (act Q.cs (w ^ u) v.1) := by
    intro v; rw [rx_period_mul _ _ (F56.Base.act_mem_verts Q _ v.2)]; exact g_pow hg u v
  rw [sum_sectors S hg', sector_sum (lvQ Q) h2 hNC (w ^ u) S.hr S.modA S.modl]
  set μ := Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2)) with hμ
  have hLc : ((Q.chi.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (show Q.chi.order + 2 ≠ 0 by omega)
  have hμL : μ ^ L = 1 := by
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by rw [hL]; push_cast; field_simp⟩
  have he : Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * Q.chi.order)) = μ ^ u := by
    have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast S.hr.ne'
    have h6 : (Q.chi.order : ℂ) ≠ 0 := by exact_mod_cast (show Q.chi.order ≠ 0 by omega)
    have h7 : ((Q.chi.order : ℂ) + 2) * (l * r + 1) = r * Q.chi.order * (u * k + (Q.chi.order + 2)) := by
      have h8 : (Q.chi.order + 2) * (l * r + 1) = r * Q.chi.order * (u * k + (Q.chi.order + 2)) := by
        have h9 := S.hk
        calc (Q.chi.order + 2) * (l * r + 1) = r * (l * (Q.chi.order + 2)) + (Q.chi.order + 2) := by ring
          _ = r * (l * (Q.chi.order + 2) + A) := by rw [← S.hrA]; ring
          _ = _ := by rw [← h9]; ring
      exact_mod_cast h8
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have h10 : ((l * r + 1 : ℕ) : ℂ) / (r * Q.chi.order) = (u * k) / (Q.chi.order + 2) + 1 := by
      rw [div_add_one hLc, div_eq_div_iff (mul_ne_zero h5 h6) hLc]; push_cast; linear_combination h7
    calc _ = 2 * Real.pi * Complex.I * (((l * r + 1 : ℕ) : ℂ) / (r * Q.chi.order)) := by ring
      _ = _ := by rw [h10]; push_cast; ring
  rw [he, hd w μ u (L * orderOf w) (by rw [pow_mul, hμL, one_pow]) (by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]) huLw]
  congr 1
  have : (r : ℚ) * A = Q.chi.order + 2 := by exact_mod_cast S.hrA
  rw [this]; ring

end RT

namespace RT

open Finset F16 F18 F48 Conj86

open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {Q : F18.CoxFactor}

/-- a simplicial automorphism of `CPF(W)` is a permutation of its vertices -/
theorem perm_of {T : CPFVtx Q.B → CPFVtx Q.B} (h : IsSimpAut (cpf Q.cs Q.chi) T) :
    ∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = T v.1 := by
  let f : LTJ.Vt Q → LTJ.Vt Q := fun v => ⟨T v.1, Finset.mem_coe.mp (h.1.mapsTo (Finset.mem_coe.mpr v.2))⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext
    (h.1.injOn (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b.2) (congrArg Subtype.val hab))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun v => rfl⟩

theorem map_iff {T : CPFVtx Q.B → CPFVtx Q.B} (h : IsSimpAut (cpf Q.cs Q.chi) T) {g : Equiv.Perm (LTJ.Vt Q)}
    (hg : ∀ v, (g v).1 = T v.1) (s : Finset (LTJ.Vt Q)) : s.map g.toEmbedding ∈ LTJ.Xc Q ↔ s ∈ LTJ.Xc Q := by
  rw [HXLTJAux.mem_xc, HXLTJAux.mem_xc, h.2 _ (HXLTJAux.sub_verts Q s)]
  have e : (s.map g.toEmbedding).map (Function.Embedding.subtype _) = (s.map (Function.Embedding.subtype _)).image T := by
    rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro v _
    exact hg v
  rw [e]

/-- it induces maps on the reduced rational homology -/
theorem induced_of {T : CPFVtx Q.B → CPFVtx Q.B} (h : IsSimpAut (cpf Q.cs Q.chi) T) {g : Equiv.Perm (LTJ.Vt Q)}
    (hg : ∀ v, (g v).1 = T v.1) : ∃ φ, LTJ.Induced Q g φ :=
  (LCTRO.unitProof_TRO (LTJ.Vt Q) (LTJ.Xc Q) g (HXLTJAux.xc_isCx Q) fun s hs => (map_iff h hg s).mpr hs).1

end RT

namespace RT

open Finset F16 F18 F48 Conj86

open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ4 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

section Eig

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `dim_C ker(w - μ)` on the complexified geometric representation -/
noncomputable def eigD (cs : CoxeterSystem M W) (w : W) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) μ)

theorem eig_le {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (μ : ℂ) (n : ℕ) :
    Module.End.eigenspace T μ ≤ Module.End.eigenspace (T ^ n) (μ ^ n) := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, hv, map_smul, ih, smul_smul, pow_succ']

theorem exists_inv_pow {u N : ℕ} (hN : 0 < N) (h : u.Coprime N) : ∃ n, ∀ {G : Type} [Monoid G] (x : G), x ^ N = 1 → (x ^ u) ^ n = x := by
  obtain ⟨n, hn⟩ : ∃ n, u * n ≡ 1 [MOD N] := by
    have : NeZero N := ⟨hN.ne'⟩
    refine ⟨((u : ZMod N)⁻¹).val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id, ZMod.coe_mul_inv_eq_one u h]
  refine ⟨n, fun {G} _ x hx => ?_⟩
  rw [← pow_mul, pow_eq_pow_of_modEq hn hx, pow_one]

theorem eigD_gal [Finite W] (cs : CoxeterSystem M W) : GalD (eigD cs) := by
  intro w μ u N hμ hw hu
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · rw [h0] at hu; rw [(Nat.coprime_zero_right u).mp hu, pow_one, pow_one]
  obtain ⟨n, hn⟩ := exists_inv_pow hN hu
  set T := LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) with hT
  have hpow : ∀ (k : ℕ) (x : W), LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs (x ^ k)) =
      (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs x)) ^ k := fun k x => by
    rw [map_pow, LinearMap.baseChange_pow]
  have e : Module.End.eigenspace (T ^ u) (μ ^ u) = Module.End.eigenspace T μ := by
    refine le_antisymm ?_ (eig_le T μ u)
    have h1 := eig_le (T ^ u) (μ ^ u) n
    have h2 : (T ^ u) ^ n = T := by rw [hT, ← hpow, ← hpow, hn w hw]
    rwa [hn μ hμ, h2] at h1
  unfold eigD
  rw [hpow, e]

end Eig

/-- **THEOREM (Conjecture 8.6 of the source at `m = 1`, relative to (NC) only).** -/
theorem conj86 (Q : F18.CoxFactor) (hNC : NC Q.cs Q.chi (eigD Q.cs)) (k : ℕ) (w : Q.G) :
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) →
      (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = (-1 : ℚ) ^ Fintype.card Q.B *
          (-(Q.chi.order : ℚ) - 1) ^ eigD Q.cs w (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))) := by
  have haut := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q w)
  exact ⟨perm_of haut, fun g hg => ⟨induced_of haut hg, fun φ hφ => rot_trace Q _ (eigD_gal Q.cs) hNC k w g hg φ hφ⟩⟩

def GAL {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (h : ℕ) : Prop :=
  ∀ (w : W) (μ ν : ℂ), μ ^ (h + 2) = 1 → orderOf μ = orderOf ν → eigD cs w μ = eigD cs w ν

/-- **THEOREM (Conjecture 8.6 of the source, with every root of 1 of the order of `R^k`)**, relative to (NC) and (GAL). -/
theorem conj86_all (Q : F18.CoxFactor) (hNC : NC Q.cs Q.chi (eigD Q.cs)) (hG : GAL Q.cs Q.chi.order) (k : ℕ) (w : Q.G)
    (μ : ℂ) (hμ : orderOf μ = (Q.chi.order + 2) / Nat.gcd (Q.chi.order + 2) k) :
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) →
      (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = (-1 : ℚ) ^ Fintype.card Q.B *
          (-(Q.chi.order : ℚ) - 1) ^ eigD Q.cs w μ := by
  obtain ⟨h1, h2⟩ := conj86 Q hNC k w
  refine ⟨h1, fun g hg => ⟨(h2 g hg).1, fun φ hφ => ?_⟩⟩
  rw [(h2 g hg).2 φ hφ]
  have e : Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2)) =
      Complex.exp (2 * Real.pi * Complex.I / ((Q.chi.order + 2 : ℕ) : ℂ)) ^ k := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp := Complex.isPrimitiveRoot_exp (Q.chi.order + 2) (by omega)
  congr 2
  rw [e]
  refine hG w _ _ (by rw [← pow_mul, mul_comm k, pow_mul, hp.pow_eq_one, one_pow]) ?_
  rw [hμ]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  · rw [orderOf_pow' _ h0.ne', ← hp.eq_orderOf]

end RT
