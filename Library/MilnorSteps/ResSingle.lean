/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PositiveCore

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 8.7.

HAND PROOF

Lemma 8.7. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

The coefficients $a_k$ and $b_k$ have degree $N-k$, so each product has degree $2N+2$. The first and the last sum consist of polynomials. In the middle sum put $-l-1=-m+2j'$ and $l-1=-m+2j$. Then $j+j'=m-1$, and by (8.3) the product is a sum of monomials with the exponents $2m-2(j_k+j_k')\ge2$ of $x_k$. So it is a symmetric polynomial in the $x_k^2$ that is divisible by $\prod x_k^2$. The residue formulas follow from (8.2). For $m=1$ the last two sums are empty.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLZ1.lemA0` (Lemma 8.7). The theorem is for `n ≥ 2` and each `m ≥ 1`. The expansions `g_0` and `g_∞` are given by their coefficients. If some `x_k` is `0`, all coefficients of `g_0` are `0` in Lean; in the print only those that enter the residue are. This gives the same `A_0`.
  AI reader verdict: STRONGER than the printed statement 8.7: all clauses, with the coefficients of p^(-1) as printed; m can also be even. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1

open Complex Finset DNPOS

variable {n : ℕ}

/-- `b_k`: the coefficient of `p^k` in `g_∞ = p^N ∏ (1 - x_k²/p²)^(m/2)`, `N = m (n - 1)`; it is `0` for `k > N`. -/
noncomputable def bb (m : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℂ :=
  if k ≤ (m * (n - 1) : ℕ) then PowerSeries.coeff (((m * (n - 1) : ℕ) - k).toNat) (useries m x) else 0

/-- `a_k`: the coefficient of `p^k` in `g_0 = i^(nm) p^(-m) ∏ x_k^m (1 - p²/x_k²)^(m/2)` if no `x_k` is `0`; it is `0` for `k < -m`.
If some `x_k` is `0`, then `a_k = 0` for all `k` (the paper uses `a_k = 0` for `k ≤ -1` only). -/
noncomputable def aa (m : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℂ :=
  if -(m : ℤ) ≤ k ∧ zc x = 0 then I ^ (n * m) * PowerSeries.coeff ((k + m).toNat) (vseries m x) else 0

/-- `A_0`, the formula (eq:Psi) -/
noncomputable def A0 (m : ℕ) (x : Fin n → ℂ) : ℂ :=
  -∑ k ∈ range (m * (n - 1) + 1), bb m x k * bb m x (-k - 2) / (k + 1)
  - ∑ l ∈ Icc 1 (m - 1), aa m x (-l - 1) * aa m x (l - 1) / l
  + 2 * ∑ k ∈ range (m * (n - 1) + 1), bb m x k * aa m x (-k - 2) / (k + 1)

/-- the coefficients of `B = ∑_{k ≥ 0} b_k p^(k+1)/(k+1) + ∑_{k ≤ -2} a_k p^(k+1)/(k+1)` -/
noncomputable def BL (m : ℕ) (x : Fin n → ℂ) : ℤ →₀ ℂ :=
  ∑ k ∈ range (m * (n - 1) + 1), Finsupp.single ((k : ℤ) + 1) (bb m x k / (k + 1)) +
  ∑ l ∈ Icc 1 (m - 1), Finsupp.single (-(l : ℤ)) (aa m x (-l - 1) / (-l))

/-- the coefficient of `p^(-1)` in the product of a Laurent polynomial `B` and a series with the coefficients `c` -/
noncomputable def Res (B : ℤ →₀ ℂ) (c : ℤ → ℂ) : ℂ := B.sum fun j β => β * c (-1 - j)

theorem Res_add (B B' : ℤ →₀ ℂ) (c : ℤ → ℂ) : Res (B + B') c = Res B c + Res B' c :=
  Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem Res_sum {ι : Type*} (s : Finset ι) (B : ι → ℤ →₀ ℂ) (c : ℤ → ℂ) : Res (∑ i ∈ s, B i) c = ∑ i ∈ s, Res (B i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Res]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Res_add, ih]

theorem Res_single (j : ℤ) (β : ℂ) (c : ℤ → ℂ) : Res (Finsupp.single j β) c = β * c (-1 - j) := by
  unfold Res; rw [Finsupp.sum_single_index]; simp

theorem Res_BL (m : ℕ) (x : Fin n → ℂ) (c : ℤ → ℂ) : Res (BL m x) c =
    ∑ k ∈ range (m * (n - 1) + 1), bb m x k * c (-k - 2) / (k + 1) - ∑ l ∈ Icc 1 (m - 1), aa m x (-l - 1) * c (l - 1) / l := by
  unfold BL
  rw [Res_add, Res_sum, Res_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [Res_single, show (-1 - ((k:ℤ) + 1)) = -k - 2 by ring]; ring
  · refine sum_congr rfl fun l _ => ?_
    rw [Res_single, show (-1 - (-(l:ℤ))) = l - 1 by ring, div_neg]; ring

theorem aa_low (m : ℕ) (x : Fin n → ℂ) {k : ℤ} (h : k < -m) : aa m x k = 0 := by
  unfold aa; rw [if_neg (by omega)]

theorem aa_zero (m : ℕ) (x : Fin n → ℂ) (k : ℤ) (h : ∃ k, x k = 0) : aa m x k = 0 := by
  unfold aa; rw [if_neg (fun h' => (zc_pos_iff x).2 h h'.2)]

theorem bb_high (m : ℕ) (x : Fin n → ℂ) {k : ℤ} (h : (m * (n - 1) : ℕ) < k) : bb m x k = 0 := by
  unfold bb; rw [if_neg (by omega)]

/-- the two sums with `b` and `a`: Abel's exchange of the names `k` and `-k-2` -/
theorem cross (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) :
    ∑ l ∈ Icc 1 (m - 1), aa m x (-l - 1) * bb m x (l - 1) / l = ∑ k ∈ range (m * (n - 1) + 1), bb m x k * aa m x (-k - 2) / (k + 1) := by
  have hm : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h1 : ∑ k ∈ range (m * (n - 1) + 1), bb m x k * aa m x (-k - 2) / (k + 1) = ∑ k ∈ range (m - 1), bb m x k * aa m x (-k - 2) / (k + 1) := by
    symm
    refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [aa_low m x (by simp at hk; omega)]; simp
  rw [h1, range_eq_Ico, sum_Ico_eq_sum_range, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun k _ => ?_
  have e1 : (-((1 + k : ℕ) : ℤ) - 1) = -((0 + k : ℕ) : ℤ) - 2 := by push_cast; ring
  have e2 : (((1 + k : ℕ) : ℤ) - 1) = ((0 + k : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2]; push_cast; ring

/-- the residue formula, if `0` is a pole -/
theorem A0_res (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) : A0 m x = Res (BL m x) (aa m x) - Res (BL m x) (bb m x) := by
  rw [Res_BL, Res_BL, cross hn, A0]; ring

/-- the residue formula, if `0` is no pole -/
theorem A0_res0 (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) (h : ∃ k, x k = 0) : A0 m x = - Res (BL m x) (bb m x) := by
  rw [A0_res hn, Res_BL m x (aa m x)]
  simp [aa_zero m x _ h]

theorem bb_uc (m : ℕ) (x : Fin n → ℂ) (k : ℤ) (i : ℕ) (h : (k + i : ℤ) = (m * (n - 1) : ℕ)) : bb m x k = uc m i x := by
  unfold bb uc
  rw [if_pos (by omega)]; congr 2; omega

theorem aa_vc (m : ℕ) (x : Fin n → ℂ) (k : ℤ) (i : ℕ) (h : (i : ℤ) = k + m) (hi : i < m) : aa m x k = I ^ (n * m) * vc m i x := by
  by_cases hz : ∃ k, x k = 0
  · rw [aa_zero m x k hz, vc_zero m i hi x hz, mul_zero]
  · unfold aa
    have h0 : zc x = 0 := by by_contra h0; exact hz ((zc_pos_iff x).1 h0)
    push Not at hz
    rw [if_pos ⟨by omega, h0⟩, vc_eq m i hi.le x hz]; congr 3; omega

theorem A0_eq (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) : A0 m x = gE m 1 x +
    2 * ∑ k ∈ range (m - 1), uc m (m * (n - 1) - k) x * (I ^ (n * m) * vc m (m - k - 2) x) / (k + 1) := by
  have hm : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold A0 gE
  have h1 : ∑ k ∈ range (m * (n - 1) + 1), bb m x k * bb m x (-k - 2) / (k + 1) =
      ∑ i ∈ range (kap n m), (1 / (i + 1) : ℂ) * (uc m (kap n m - (i + 1)) x * uc m (kap n m + (i + 1)) x) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < m * (n - 1) + 1 := mem_range.1 hi
    rw [bb_uc m x i (kap n m - (i + 1)) (by unfold kap; omega), bb_uc m x (-i - 2) (kap n m + (i + 1)) (by unfold kap; push_cast; ring)]
    ring
  have h2 : ∑ l ∈ Icc 1 (m - 1), aa m x (-l - 1) * aa m x (l - 1) / l =
      (I ^ (n * m)) ^ 2 * ∑ i ∈ range (m - 1), (1 / (i + 1) : ℂ) * vv m (m - 1 - (i + 1)) (m - 1 + (i + 1)) x := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr (by simp) fun i hi => ?_
    have hi' : i < m - 1 := by simpa using hi
    by_cases hz : ∃ k, x k = 0
    · rw [aa_zero m x _ hz, vv_zero m _ _ (by omega) x hz]; simp
    · have h0 : zc x = 0 := by by_contra h0; exact hz ((zc_pos_iff x).1 h0)
      push Not at hz
      rw [vv_eq m _ _ (by omega) x hz]
      unfold aa
      rw [if_pos ⟨by push_cast; omega, h0⟩, if_pos ⟨by push_cast; omega, h0⟩]
      rw [show ((-((1 + i : ℕ) : ℤ) - 1 + m).toNat) = m - 1 - (i + 1) by omega, show (((1 + i : ℕ) : ℤ) - 1 + m).toNat = m - 1 + (i + 1) by omega]
      push_cast; ring
  have h3 : ∑ k ∈ range (m * (n - 1) + 1), bb m x k * aa m x (-k - 2) / (k + 1) =
      ∑ k ∈ range (m - 1), uc m (m * (n - 1) - k) x * (I ^ (n * m) * vc m (m - k - 2) x) / (k + 1) := by
    symm
    rw [← sum_subset (range_subset_range.2 (show m - 1 ≤ m * (n - 1) + 1 by omega))]
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k < m - 1 := by simpa using hk
      rw [bb_uc m x k (m * (n - 1) - k) (by omega), aa_vc m x (-k - 2) (m - k - 2) (by omega) (by omega)]
    · intro k _ hk
      rw [aa_low m x (by simp at hk; omega)]; simp
  rw [h1, h2, h3]; ring

theorem vc_sact (m i : ℕ) (hi : i ≤ m) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    vc m i (sact τ s x) = (∏ k, s k) ^ m * vc m i x := by
  have hc := (isF_vc (n := n) m i hi).continuous
  have key : (fun x : Fin n → ℂ => vc m i (sact τ s x)) = fun x => (∏ k, s k) ^ m * vc m i x := by
    refine Continuous.ext_on dense_ne (hc.comp (continuous_sact τ s)) (continuous_const.mul hc) fun x hx => ?_
    have hx' : ∀ k, x k ≠ 0 := hx
    have h1 := vc_eq m i hi _ (sact_ne (τ := τ) hs hx')
    have h2 := vc_eq m i hi _ hx'
    have h3 := congrArg (PowerSeries.coeff i) (vseries_sact m τ hs x)
    rw [PowerSeries.coeff_C_mul] at h3
    have h4 : ∏ k, s k ^ m = (∏ k, s k) ^ m := Finset.prod_pow _ _ _
    show vc m i (sact τ s x) = (∏ k, s k) ^ m * vc m i x
    rw [h1, h3, h2, h4]
  exact congrFun key x

theorem gE_inv (m : ℕ) (e : ℂ) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    gE m e (sact τ s x) = gE m e x := by
  have h1 : ∀ i ∈ range (m - 1), (1 / (i + 1) : ℂ) * vv m (m - 1 - (i + 1)) (m - 1 + (i + 1)) (sact τ s x) =
      (1 / (i + 1) : ℂ) * vv m (m - 1 - (i + 1)) (m - 1 + (i + 1)) x := fun i hi => by
    have : i < m - 1 := by simpa using hi
    rw [vv_sact m _ _ (by omega) τ hs]
  unfold gE
  rw [sum_congr rfl h1]
  simp only [uc_sact m _ τ hs]

def UNIT_A0 : Prop := ∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
  (∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (2 * (m * (n - 1)) + 2) ∧ ∀ x, A0 m x = MvPolynomial.eval x P) ∧
  (∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ k, s k = 1 ∨ s k = -1) → ∏ k, s k = 1 → ∀ x : Fin n → ℂ,
    A0 m (fun k => s k * x (τ k)) = A0 m x) ∧
  (∀ x : Fin n → ℂ, (∀ k, x k ≠ 0) → A0 m x = Res (BL m x) (aa m x) - Res (BL m x) (bb m x)) ∧
  (∀ x : Fin n → ℂ, (∃ k, x k = 0) → A0 m x = - Res (BL m x) (bb m x)) ∧
  (m = 1 → ∃ T : MvPolynomial (Fin n) ℂ, T.IsSymmetric ∧ ∀ x : Fin n → ℂ, A0 m x = MvPolynomial.eval (fun k => x k ^ 2) T)

theorem lemA0 : UNIT_A0 := by
  intro n m hn hm
  have hmN : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hF : IsF (2 * (m * (n - 1)) + 2) (A0 (n := n) m) := by
    have : A0 (n := n) m = fun x => gE m 1 x + 2 * ∑ k ∈ range (m - 1), uc m (m * (n - 1) - k) x * (I ^ (n * m) * vc m (m - k - 2) x) / (k + 1) :=
      funext fun x => A0_eq hn m x
    rw [this]
    refine ((isF_gE (by omega) hm 1).congr_deg (by unfold kap; ring)).add (IsF.smul _ (IsF.sum _ _ fun k hk => ?_))
    have hk' : k < m - 1 := by simpa using hk
    have h1 := ((isF_uc (n := n) m (m * (n - 1) - k)).mul (IsF.smul (I ^ (n * m)) (isF_vc (n := n) m (m - k - 2) (by omega)))).smul (1 / (k + 1 : ℂ))
    refine IsF.congr_deg (D := (m * (n - 1) - k) + (n * m - (m - k - 2))) ?_ ?_
    · convert h1 using 2 with x; ring
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at *
      have : (j + 1) * m = m * j + m := by ring
      omega
  refine ⟨hF, fun τ s hs h1 x => ?_, fun x _ => A0_res hn m x, fun x h => A0_res0 hn m x h, fun h => ?_⟩
  · have e : (fun k => s k * x (τ k)) = sact τ s x := rfl
    rw [e, A0_eq hn, A0_eq hn, gE_inv m 1 τ hs]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [uc_sact m _ τ hs, vc_sact m _ (by omega) τ hs, h1, one_pow, one_mul]
  · subst h
    obtain ⟨P, -, hP⟩ := hF
    obtain ⟨T, hT, h2⟩ := symm_sq P fun τ s hs x => by
      have e : (fun k => s k * x (τ k)) = sact τ s x := rfl
      rw [← hP, ← hP, e, A0_eq hn, A0_eq hn, gE_inv 1 1 τ hs]; simp
    exact ⟨T, hT, fun x => by rw [hP, h2]⟩

end PLZ1
