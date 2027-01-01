/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# A form for the symmetric group with rational coefficients and no critical point but 0

HAND PROOF. Let `a`, `b` be coprime, let `F(T) = ∏_i (1 - x_i T)^(b/a)`, and let `f` be the coefficient of `T^(b+1)`. (1) `f` is homogeneous (`hom_G`) and
symmetric (`sym_G`). (2) For `B(T) = (1 - T)^(b/a)` the equation `B^a = (1 - T)^b` gives `a (1 - T) B' = -b B` (`Bs_deriv`). So the partial derivative `∂_i` of
the coefficient `k + 1` of `F` is the coefficient `k` of a series `U_i` with `a (1 - x_i T) U_i = -b F` (`pd_G`, `U_rel`). (3) `crit`: suppose that all partial
derivatives of `f` are equal at a point `x` with `∑ x_i = 0`. Sum the recursion of (2) and use Euler's identity: the common value is `0`. By induction all
coefficients of `F` at `x` of index larger than `b` are then `0`. (4) `only_zero`: so `F` at `x` is a polynomial `P` with `P^a = ∏ (1 - x_i T)^b`. If `x ≠ 0`,
take a root `1/x_j`; its multiplicity on the right is `b` times the number of the indices `i` with `x_i = x_j`, and `a` divides it. As `a` and `b` are coprime,
`a` divides this number. With `a` equal to the number of variables all `x_i` are equal, and the sum `0` gives `x = 0`.

FIDELITY. Support file. It states no printed result of the paper. It has the general coprime form of an example of the paper on Milnor fibres: with `N` variables,
`a = N` and `b = m N + 1`, `f` is the coefficient of `T^(m N + 2)` in `∏ (1 - x_i T)^((m N + 1)/N)`. The printed example has its own theorem in another file.
-/


set_option autoImplicit false

namespace N3Form

open MvPolynomial

/-- The coefficients of the power series `(1 - T)^(b/a)`. -/
noncomputable def binc (a b k : ℕ) : ℚ := (-1) ^ k * Ring.choose ((b : ℚ) / a) k

/-- The coefficient of `T^k` in the product of the series `(1 - x_i T)^(b/a)`, `i = 1, ..., a`. -/
noncomputable def resForm (a b k : ℕ) : MvPolynomial (Fin a) ℚ :=
  ∑ s ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin a)) k, monomial s (∏ i, binc a b (s i))

/-- `f` is an invariant form of degree `N` for the symmetric group `S_a`, and the origin is its only critical point on `V_ℂ = {x : ∑ x_i = 0}`.
The gradient of the restriction of `f` to `V_ℂ` at `x` is zero when all partial derivatives of `f` at `x` are equal. -/
def GoodForm (a N : ℕ) (f : MvPolynomial (Fin a) ℂ) : Prop :=
  f.IsHomogeneous N ∧ (∀ g : Equiv.Perm (Fin a), rename g f = f) ∧
    ∀ x : Fin a → ℂ, ∑ i, x i = 0 → (∀ i j, eval x (pderiv i f) = eval x (pderiv j f)) → x = 0

/-- **Theorem 28.1, "and such forms exist".** For all coprime `a, b ≥ 1`: the coefficient of `T^(b+1)` in the product of the `(1 - x_i T)^(b/a)`
is such a form of degree `b + 1`. Its coefficients are rational. -/
def UNIT_N3FORM : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → GoodForm a (b + 1) (map (algebraMap ℚ ℂ) (resForm a b (b + 1)))

end N3Form

namespace N3Form

open PowerSeries

local notation "δ" => (PowerSeries.derivative : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ))

noncomputable def Bs (a b : ℕ) : PowerSeries ℂ := PowerSeries.mk fun k => ((binc a b k : ℚ) : ℂ)

theorem bin_pow (r : ℚ) (n : ℕ) : (PowerSeries.binomialSeries ℂ r) ^ n = PowerSeries.binomialSeries ℂ ((n : ℚ) * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring

theorem Bs_eq (a b : ℕ) : Bs a b = rescale (-1 : ℂ) (PowerSeries.binomialSeries ℂ ((b : ℚ) / a)) := by
  ext n
  rw [coeff_rescale, PowerSeries.binomialSeries_coeff, Bs, coeff_mk, binc]
  push_cast
  rw [Rat.smul_def, mul_one]

theorem Bs_pow {a b : ℕ} (ha : 1 ≤ a) : Bs a b ^ a = (1 - PowerSeries.X) ^ b := by
  have h : (a : ℚ) * ((b : ℚ) / a) = (b : ℚ) := by field_simp
  rw [Bs_eq, ← map_pow, bin_pow, h, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, rescale_X]
  simp [sub_eq_add_neg]

theorem Bs_deriv {a b : ℕ} (ha : 1 ≤ a) : (a : PowerSeries ℂ) * ((1 - PowerSeries.X) * δ (Bs a b)) = -(b : PowerSeries ℂ) * Bs a b := by
  have h := Bs_pow (b := b) ha
  have h1 := congrArg (δ) h
  rw [Derivation.leibniz_pow, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero, derivative_X] at h1
  have h0 : (1 - PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
    intro e; have := congrArg (coeff 0) e; simp at this
  have hB : (Bs a b) ^ a ≠ 0 := by rw [h]; exact pow_ne_zero _ h0
  apply mul_left_cancel₀ hB
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, zero_sub] at h1
  have h2 : (b : PowerSeries ℂ) * ((1 - PowerSeries.X) ^ (b - 1) * -1) * (1 - PowerSeries.X) = -(b : PowerSeries ℂ) * (1 - PowerSeries.X) ^ b := by
    rcases b with _ | b
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  calc Bs (a' + 1) b ^ (a' + 1) * (((a' + 1 : ℕ) : PowerSeries ℂ) * ((1 - PowerSeries.X) * δ (Bs (a' + 1) b)))
      = (((a' + 1 : ℕ) : PowerSeries ℂ) * (Bs (a' + 1) b ^ a' * δ (Bs (a' + 1) b))) * (1 - PowerSeries.X) * Bs (a' + 1) b := by ring
    _ = -(b : PowerSeries ℂ) * (1 - PowerSeries.X) ^ b * Bs (a' + 1) b := by rw [h1, h2]
    _ = _ := by rw [h]; ring

section Prod

variable (a b : ℕ)

local notation "RR" => MvPolynomial (Fin a) ℂ

noncomputable def Lf (i : Fin a) : PowerSeries RR := rescale (MvPolynomial.X i) (PowerSeries.map MvPolynomial.C (Bs a b))

noncomputable def Ld (i : Fin a) : PowerSeries RR := rescale (MvPolynomial.X i) (PowerSeries.map MvPolynomial.C (δ (Bs a b)))

noncomputable def Gf : PowerSeries RR := ∏ i, Lf a b i

noncomputable def Uf (i : Fin a) : PowerSeries RR := Ld a b i * ∏ j ∈ Finset.univ.erase i, Lf a b j

theorem L_rel (ha : 1 ≤ a) (i : Fin a) : (a : PowerSeries RR) * ((1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) * Ld a b i) = -(b : PowerSeries RR) * Lf a b i := by
  have h := congrArg (fun F => rescale (MvPolynomial.X i : RR) (PowerSeries.map MvPolynomial.C F)) (Bs_deriv (b := b) ha)
  simp only [map_mul, map_sub, map_one, map_neg, map_natCast, PowerSeries.map_X, rescale_X] at h
  exact h

theorem U_rel (ha : 1 ≤ a) (i : Fin a) : (a : PowerSeries RR) * ((1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) * Uf a b i) = -(b : PowerSeries RR) * Gf a b := by
  unfold Uf Gf
  rw [← Finset.mul_prod_erase Finset.univ (Lf a b) (Finset.mem_univ i)]
  calc _ = ((a : PowerSeries RR) * ((1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) * Ld a b i)) * ∏ j ∈ Finset.univ.erase i, Lf a b j := by ring
    _ = _ := by rw [L_rel a b ha]; ring

/-- `∂/∂x_i` on the coefficients -/
noncomputable def Dm (i : Fin a) (F : PowerSeries RR) : PowerSeries RR := PowerSeries.mk fun n => MvPolynomial.pderiv i (coeff n F)

theorem Dm_mul (i : Fin a) (F G : PowerSeries RR) : Dm a i (F * G) = Dm a i F * G + F * Dm a i G := by
  ext1 n
  simp only [Dm, coeff_mk, map_add, coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem Dm_L_ne {i j : Fin a} (h : j ≠ i) : Dm a i (Lf a b j) = 0 := by
  ext1 n
  simp only [Dm, coeff_mk, Lf, coeff_rescale, coeff_map]
  rw [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne h]
  simp

theorem Dm_L (i : Fin a) : Dm a i (Lf a b i) = PowerSeries.X * Ld a b i := by
  ext1 n
  rcases n with _ | n
  · simp [Dm, Lf]
  · rw [coeff_succ_X_mul]
    simp only [Dm, coeff_mk, Lf, Ld, coeff_rescale, coeff_map, coeff_derivative]
    rw [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, zero_add, mul_one, map_mul, map_add, map_natCast, map_one]
    push_cast; ring

theorem Dm_prod (i : Fin a) (s : Finset (Fin a)) (h : i ∉ s) : Dm a i (∏ j ∈ s, Lf a b j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => ext1 n; simp only [Dm, coeff_mk, Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Dm_mul, ih (fun h' => h (Finset.mem_insert_of_mem h')), Dm_L_ne a b (fun e => h (by rw [← e]; exact Finset.mem_insert_self _ _))]
    simp

theorem pd_G (i : Fin a) (k : ℕ) : MvPolynomial.pderiv i (coeff (k + 1) (Gf a b)) = coeff k (Uf a b i) := by
  have h : Dm a i (Gf a b) = PowerSeries.X * Uf a b i := by
    unfold Gf Uf
    rw [← Finset.mul_prod_erase Finset.univ (Lf a b) (Finset.mem_univ i), Dm_mul, Dm_L, Dm_prod a b i _ (Finset.notMem_erase _ _), mul_zero, add_zero, mul_assoc]
  have h1 := congrArg (coeff (k + 1)) h
  rw [coeff_succ_X_mul] at h1
  rw [← h1, Dm, coeff_mk]

theorem hom_G (k : ℕ) : (coeff k (Gf a b)).IsHomogeneous k := by
  have key : ∀ k, (coeff k (Gf a b)).IsHomogeneous k := by
    unfold Gf
    refine Finset.prod_induction (Lf a b) (fun F => ∀ k, (coeff k F).IsHomogeneous k) ?_ ?_ ?_
    · intro F G hF hG k
      rw [coeff_mul]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => ?_
      have := (hF p.1).mul (hG p.2)
      rwa [Finset.HasAntidiagonal.mem_antidiagonal.1 hp] at this
    · intro k
      rw [coeff_one]
      split_ifs with h
      · rw [h]; exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    · intro i _ k
      simp only [Lf, coeff_rescale, coeff_map]
      have := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i k).mul (MvPolynomial.isHomogeneous_C (Fin a) (coeff k (Bs a b)))
      simpa using this
  exact key k

theorem sym_G (g : Equiv.Perm (Fin a)) (k : ℕ) : MvPolynomial.rename g (coeff k (Gf a b)) = coeff k (Gf a b) := by
  have h : PowerSeries.map (MvPolynomial.rename g : RR →ₐ[ℂ] RR).toRingHom (Gf a b) = Gf a b := by
    unfold Gf
    rw [map_prod]
    rw [← Equiv.prod_comp g (Lf a b)]
    refine Finset.prod_congr rfl fun i _ => ?_
    ext1 n
    simp only [Lf, coeff_map, coeff_rescale]
    simp
  have h1 := congrArg (coeff k) h
  rw [coeff_map] at h1
  exact h1

theorem G_eq (k : ℕ) : MvPolynomial.map (algebraMap ℚ ℂ) (resForm a b k) = coeff k (Gf a b) := by
  unfold resForm Gf
  rw [coeff_prod, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, map_prod, map_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Lf, coeff_rescale, coeff_map, Bs, coeff_mk]
  rw [mul_comm]; rfl

end Prod

theorem crit {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : Fin a → ℂ) (hs : ∑ i, x i = 0)
    (h : ∀ i j, MvPolynomial.eval x (MvPolynomial.pderiv i (coeff (b + 1) (Gf a b))) = MvPolynomial.eval x (MvPolynomial.pderiv j (coeff (b + 1) (Gf a b)))) :
    ∀ k, b < k → MvPolynomial.eval x (coeff k (Gf a b)) = 0 := by
  set g : ℕ → ℂ := fun k => MvPolynomial.eval x (coeff k (Gf a b)) with hg
  set u : Fin a → ℕ → ℂ := fun i k => MvPolynomial.eval x (coeff k (Uf a b i)) with hu
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have F2 : ∀ i k, (a : ℂ) * u i (k + 1) = -(b : ℂ) * g (k + 1) + a * (x i * u i k) := by
    intro i k
    have h1 := congrArg (fun F => MvPolynomial.eval x (coeff (k + 1) F)) (U_rel a b ha i)
    have e1 : (a : PowerSeries (MvPolynomial (Fin a) ℂ)) = PowerSeries.C (a : MvPolynomial (Fin a) ℂ) := (map_natCast PowerSeries.C a).symm
    have e2 : -(b : PowerSeries (MvPolynomial (Fin a) ℂ)) = PowerSeries.C (-(b : MvPolynomial (Fin a) ℂ)) := by rw [map_neg, map_natCast]
    rw [e1, e2, coeff_C_mul, coeff_C_mul, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul] at h1
    simp only [map_mul, map_sub, map_neg, map_natCast, MvPolynomial.eval_X] at h1
    change (a : ℂ) * (u i (k + 1) - x i * u i k) = -(b : ℂ) * g (k + 1) at h1
    linear_combination h1
  have F3 : ∀ k : ℕ, ((k : ℂ) + 1) * g (k + 1) = ∑ i, x i * u i k := by
    intro k
    have h1 := congrArg (MvPolynomial.eval x) (hom_G a b (k + 1)).sum_X_mul_pderiv
    rw [map_sum] at h1
    simp only [map_mul, MvPolynomial.eval_X, pd_G, nsmul_eq_mul, map_natCast] at h1
    rw [h1]; push_cast; rfl
  have hub : ∀ i, u i b = 0 := by
    intro i
    have hc : ∀ j, u j b = u i b := fun j => by
      have := h j i; rw [pd_G, pd_G] at this; exact this
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h1 : ∑ j, (a : ℂ) * u j (b' + 1) = ∑ j, (-((b' + 1 : ℕ) : ℂ) * g (b' + 1) + a * (x j * u j b')) := Finset.sum_congr rfl fun j _ => F2 j b'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← F3, Finset.sum_congr rfl fun j _ => hc j] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (a : ℂ) * (a * u i (b' + 1)) = 0 := by rw [h1]; push_cast; ring
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left ha0)).resolve_left ha0
  have key : ∀ n, g (b + n + 1) = 0 ∧ ∀ i, u i (b + n) = 0 := by
    intro n
    have step : ∀ k, (∀ i, u i k = 0) → g (k + 1) = 0 ∧ ∀ i, u i (k + 1) = 0 := by
      intro k hk
      have h1 := F3 k
      rw [Finset.sum_eq_zero fun i _ => by rw [hk i, mul_zero]] at h1
      have h2 : g (k + 1) = 0 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)
      refine ⟨h2, fun i => ?_⟩
      have h3 := F2 i k
      rw [h2, hk i, mul_zero, mul_zero, mul_zero, add_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left ha0
    induction n with
    | zero => exact ⟨(step b hub).1, hub⟩
    | succ n ih => exact ⟨(step _ (step _ ih.2).2).1, (step _ ih.2).2⟩
  intro k hk
  have := (key (k - b - 1)).1
  rwa [show b + (k - b - 1) + 1 = k by omega] at this

theorem fac_mult (x y : ℂ) (hy : y ≠ 0) : (1 - Polynomial.C x * Polynomial.X).rootMultiplicity y⁻¹ = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    have e : (1 - Polynomial.C x * Polynomial.X : Polynomial ℂ) = Polynomial.C (-x) * (Polynomial.X - Polynomial.C x⁻¹) := by
      rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hy]; simp; ring
    have h0 : Polynomial.C (-x) * (Polynomial.X - Polynomial.C x⁻¹) ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 (neg_ne_zero.2 hy)) (Polynomial.X_sub_C_ne_zero _)
    rw [e, Polynomial.rootMultiplicity_mul h0, Polynomial.rootMultiplicity_C, Polynomial.rootMultiplicity_X_sub_C_self]
  · apply Polynomial.rootMultiplicity_eq_zero
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero]
    intro e; apply h; field_simp at e; exact e.symm

theorem fac_ne (x : ℂ) : (1 - Polynomial.C x * Polynomial.X : Polynomial ℂ) ≠ 0 := by
  intro e; have := congrArg (Polynomial.eval 0) e; simp at this

theorem prod_mult {a : ℕ} (x : Fin a → ℂ) (y : ℂ) (hy : y ≠ 0) (s : Finset (Fin a)) :
    (∏ i ∈ s, (1 - Polynomial.C (x i) * Polynomial.X)).rootMultiplicity y⁻¹ = (s.filter fun i => x i = y).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Polynomial.rootMultiplicity_mul (mul_ne_zero (fac_ne _) (Finset.prod_ne_zero_iff.2 fun i _ => fac_ne _)), ih, fac_mult _ _ hy, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hj]), add_comm]
    · rw [zero_add]

theorem only_zero {a b : ℕ} (ha : 1 ≤ a) (hab : Nat.Coprime a b) (x : Fin a → ℂ) (hs : ∑ i, x i = 0)
    (h : ∀ k, b < k → MvPolynomial.eval x (coeff k (Gf a b)) = 0) : x = 0 := by
  classical
  by_contra hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by by_contra h'; exact hx (funext fun i => by by_contra hi; exact h' ⟨i, hi⟩)
  set P : PowerSeries ℂ := PowerSeries.map (MvPolynomial.eval x) (Gf a b) with hP
  have hP1 : P = ∏ i, rescale (x i) (Bs a b) := by
    rw [hP]; unfold Gf; rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    ext1 n
    simp [Lf, coeff_map, coeff_rescale]
  have hP2 : P ^ a = ((∏ i, (1 - Polynomial.C (x i) * Polynomial.X)) ^ b : Polynomial ℂ).toPowerSeries := by
    rw [hP1, ← Finset.prod_pow]
    have e : ∀ i, rescale (x i) (Bs a b) ^ a = ((1 - Polynomial.C (x i) * Polynomial.X : Polynomial ℂ).toPowerSeries) ^ b := by
      intro i
      rw [← map_pow, Bs_pow ha, map_pow, map_sub, map_one, rescale_X]
      simp
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_pow, Polynomial.coe_pow]
    congr 1
    have e2 := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) (fun i => 1 - Polynomial.C (x i) * Polynomial.X) Finset.univ
    simp only [Polynomial.coeToPowerSeries.ringHom_apply] at e2
    exact e2.symm
  have hP3 : P = (trunc (b + 1) P : Polynomial ℂ).toPowerSeries := by
    ext1 n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [hP, coeff_map]; exact h n (by omega)
  set p := trunc (b + 1) P with hp
  have hpp : p ^ a = (∏ i, (1 - Polynomial.C (x i) * Polynomial.X)) ^ b := by
    apply Polynomial.coe_injective ℂ
    rw [Polynomial.coe_pow, ← hP3, hP2]
  have hm := congrArg (Polynomial.rootMultiplicity (x j)⁻¹) hpp
  have hq0 : (∏ i, (1 - Polynomial.C (x i) * Polynomial.X)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => fac_ne _
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_pow (by omega)] at hpp; exact pow_ne_zero _ hq0 hpp.symm
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, Polynomial.roots_pow, Polynomial.roots_pow, Multiset.count_nsmul, Multiset.count_nsmul, Polynomial.count_roots, Polynomial.count_roots, prod_mult x (x j) hj] at hm
  set N := (Finset.univ.filter fun i => x i = x j).card with hN
  have h1 : a ∣ N := (hab.dvd_of_dvd_mul_left (Dvd.intro _ hm))
  have h2 : 0 < N := Finset.card_pos.2 ⟨j, by simp⟩
  have h3 : N ≤ a := (Finset.card_le_univ _).trans (by simp)
  have h4 : N = a := le_antisymm h3 (Nat.le_of_dvd h2 h1)
  have h5 : ∀ i, x i = x j := by
    have : (Finset.univ.filter fun i => x i = x j) = Finset.univ := Finset.eq_univ_of_card _ (by rw [← hN, h4]; simp)
    intro i
    have h6 : i ∈ Finset.univ.filter fun i => x i = x j := by rw [this]; exact Finset.mem_univ i
    exact (Finset.mem_filter.1 h6).2
  rw [Finset.sum_congr rfl fun i _ => h5 i] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hj) hs

theorem unitProof_N3FORM : UNIT_N3FORM := by
  intro a b ha hb hab
  rw [G_eq]
  exact ⟨hom_G a b _, fun g => sym_G a b g _, fun x hs h => only_zero ha hab x hs (crit ha hb x hs h)⟩

end N3Form
