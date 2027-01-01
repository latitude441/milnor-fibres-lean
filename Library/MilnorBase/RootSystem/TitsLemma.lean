/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Interfaces
public import Library.MilnorBase.RootSystem.Bridge
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership

@[expose] public section

/-!
# The sign of a root

HAND PROOF. Let `c = cos(π / m)` with `m = M_ij`, and let `x_0 = 0`, `x_1 = 1`, `x_(k+2) = 2 c x_(k+1) - x_k`. (1) By induction `x_k sin θ = sin(k θ)` for `c = cos θ`, and `x_k = k` for `c = 1`, which is the case `m = ∞` (written as `0`). So `x_k ≥ 0` for all `k ≤ m`, and for all `k` if `m = ∞`. (2) By induction on the length `k` the
alternating product of `s_i` and `s_j` of length `k` that ends in `s_j` carries `α_i` to a combination of `α_i` and `α_j` with the coefficients `x_k` and `x_(k+1)`, in an order that depends on the parity of `k`.

(3) If `ℓ(w s_i) > ℓ(w)`, then `σ(w) α_i ≥ 0`, by strong induction on `ℓ(w)` (`key_lemma`). For `w ≠ 1` take a right descent `j` of `w`; then `j ≠ i`. Write `w = v u` with `u` in the group of `s_i` and `s_j`, and with `v` the shortest element of the coset, so `ℓ(w) = ℓ(v) + ℓ(u)`. Since `u ≠ 1`, `v` is shorter than `w`, and `v` has neither `i` nor `j` as a descent,
so `σ(v) α_i ≥ 0` and `σ(v) α_j ≥ 0`. A reduced word of `u` is an alternating word. It does not end in `s_i`, because `ℓ(u s_i) > ℓ(u)`. The longer word `u s_i` is reduced too, so its length is at most `m`. By (1) and (2) `σ(u) α_i` is a combination of `α_i` and `α_j` with coefficients `≥ 0`, and so `σ(w) α_i ≥ 0`. (4) If `ℓ(w s_i) < ℓ(w)`, apply (3) to `w s_i`, with
`σ(w s_i) α_i = -σ(w) α_i`. So each root is `≥ 0` or `≤ 0`, and not both, because it is not `0`. The negative of a root is a root by the same formula.

FIDELITY. This is a support file and it states no printed result. The key lemma is the standard one (Humphreys, Reflection Groups and Coxeter Groups, 5.4). The group is any Coxeter group, finite or not. The two facts on alternating words in (3) are a hypothesis of the file; `Main.lean` of this folder supplies them.
-/

namespace F8.Tits

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

/-- The dihedral coefficients: `x 0 = 0`, `x 1 = 1`, `x (n + 2) = 2 c x (n + 1) - x n`. For
`c = cos θ` this is `x n = sin (n θ) / sin θ` (`dihCoeff_mul_sin`); for `c = 1` it is `x n = n`. -/
noncomputable def dihCoeff (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * dihCoeff c (n + 1) - dihCoeff c n

theorem dihCoeff_zero (c : ℝ) : dihCoeff c 0 = 0 := rfl

theorem dihCoeff_one (c : ℝ) : dihCoeff c 1 = 1 := rfl

theorem dihCoeff_add_two (c : ℝ) (n : ℕ) :
    dihCoeff c (n + 1 + 1) = 2 * c * dihCoeff c (n + 1) - dihCoeff c n := rfl

/-- For `c = 1` (the case `M i j = 0`, read as `∞`), `x n = n`. -/
theorem dihCoeff_cos_zero (n : ℕ) :
    dihCoeff 1 n = n ∧ dihCoeff 1 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
    rw [dihCoeff_add_two, ih.1, ih.2, Nat.cast_succ]
    ring

/-- `x n · sin θ = sin (n θ)` for `c = cos θ`. -/
theorem dihCoeff_mul_sin (θ : ℝ) (n : ℕ) :
    dihCoeff (cos θ) n * sin θ = sin ((n : ℝ) * θ) ∧
      dihCoeff (cos θ) (n + 1) * sin θ = sin (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have key : sin (((n + 1 + 1 : ℕ) : ℝ) * θ) =
        2 * cos θ * sin (((n + 1 : ℕ) : ℝ) * θ) - sin ((n : ℝ) * θ) := by
      have e1 : (((n + 1 + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ + θ := by push_cast; ring
      have e2 : (((n + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ := by push_cast; ring
      have e3 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
      rw [e1, e2, e3, sin_add, sin_sub]
      ring
    rw [key, dihCoeff_add_two, ← ih.1, ← ih.2]
    ring

/-- `x n ≥ 0` when `m = 0` (read as `∞`), or `m ≥ 2` and `n ≤ m`, for `c = cos (π / m)`. -/
theorem dihCoeff_nonneg {m : ℕ} (hm : m ≠ 1) {n : ℕ} (h : m = 0 ∨ n ≤ m) :
    0 ≤ dihCoeff (cos (π / (m : ℝ))) n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [Nat.cast_zero, div_zero, cos_zero]
    rw [(dihCoeff_cos_zero n).1]
    positivity
  · have hn : n ≤ m := h.resolve_left (by omega)
    have hm2' : 2 ≤ m := by omega
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2'
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hθ0 : 0 < π / (m : ℝ) := div_pos pi_pos hmpos
    have hθπ : π / (m : ℝ) < π := by
      rw [div_lt_iff₀ hmpos]
      nlinarith [pi_pos]
    have hsin : 0 < sin (π / (m : ℝ)) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hnθ : (n : ℝ) * (π / (m : ℝ)) ≤ π := by
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
      calc (n : ℝ) * (π / (m : ℝ)) ≤ (m : ℝ) * (π / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hnm hθ0.le
        _ = π := by field_simp
    have hs : 0 ≤ sin ((n : ℝ) * (π / (m : ℝ))) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) hnθ
    have hx := (dihCoeff_mul_sin (π / (m : ℝ)) n).1
    by_contra hneg
    rw [not_le] at hneg
    have : dihCoeff (cos (π / (m : ℝ))) n * sin (π / (m : ℝ)) < 0 := mul_neg_of_neg_of_pos hneg hsin
    linarith

/-- `s_j (p α_i + q α_j) = p α_i + (2 c p - q) α_j`, `c = cos (π / M i j)`. -/
theorem simple_apply_pair_right (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (p • simpleRoot i + q • simpleRoot j) =
      p • simpleRoot i + (2 * cos (π / (M i j : ℝ)) * p - q) • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) j i,
    Bridge.geometricForm_simpleRoot_self (M := M) j, M.symmetric j i]
  simp only [smul_eq_mul]
  module

/-- `s_i (p α_i + q α_j) = (2 c q - p) α_i + q α_j`, `c = cos (π / M i j)`. -/
theorem simple_apply_pair_left (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (p • simpleRoot i + q • simpleRoot j) =
      (2 * cos (π / (M i j : ℝ)) * q - p) • simpleRoot i + q • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j,
    Bridge.geometricForm_simpleRoot_self (M := M) i]
  simp only [smul_eq_mul]
  module

/-- (R2a) `σ(π(alt i j k)) α_i` in the basis `α_i, α_j`, with the dihedral coefficients. -/
theorem alternatingWord_apply (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (CoxeterSystem.alternatingWord i j k))
        (simpleRoot i) =
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) (k + 1)
        else dihCoeff (cos (π / (M i j : ℝ))) k) • simpleRoot i +
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) k
        else dihCoeff (cos (π / (M i j : ℝ))) (k + 1)) • simpleRoot j := by
  induction k with
  | zero =>
    simp [CoxeterSystem.alternatingWord, dihCoeff_zero, dihCoeff_one]
  | succ k ih =>
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons,
      Bridge.geometricRepresentation_mul_apply, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hk)
      rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_right hk1, ite_eq_right hk1,
        simple_apply_pair_right, dihCoeff_add_two]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, ite_eq_left hk1, ite_eq_left hk1,
        simple_apply_pair_left, dihCoeff_add_two]

/-- Coordinates of a nonnegative combination of two nonnegative vectors. -/
theorem isNonneg_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : B →₀ ℝ} (hx : IsNonneg x)
    (hy : IsNonneg y) : IsNonneg (a • x + b • y) := by
  intro l
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

theorem key_lemma (cs : CoxeterSystem M W) (hD : DihFacts cs) :
    ∀ (n : ℕ) (w : W), cs.length w = n → ∀ i : B, cs.length w < cs.length (w * cs.simple i) →
      IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwn i hwi
  by_cases hw1 : w = 1
  · classical
    subst hw1
    rw [Bridge.geometricRepresentation_one_apply]
    intro l
    rw [simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
  have hj' : cs.length (w * cs.simple j) < cs.length w := hj
  have hij : i ≠ j := by
    rintro rfl
    omega
  obtain ⟨y, hyJ, hmin⟩ := F2.CoxParabolic.exists_isMinimalCosetRep cs ({i, j} : Set B) w
  obtain ⟨v, hv⟩ : ∃ v, v = w * y := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = y⁻¹ := ⟨_, rfl⟩
  rw [← hv] at hmin
  have huJ : u ∈ F2.CoxParabolic.parabolic cs ({i, j} : Set B) := by
    rw [hu]; exact inv_mem hyJ
  have hw : w = v * u := by rw [hv, hu, mul_inv_cancel_right]
  have hlen : cs.length w = cs.length v + cs.length u := by
    rw [hw]; exact F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin huJ
  have hvdesc := (F2.CoxParabolic.isMinimalCosetRep_iff cs).1 hmin
  have hnd : ∀ k ∈ ({i, j} : Set B), cs.length v < cs.length (v * cs.simple k) := by
    intro k hk
    have h1 := hvdesc k hk
    have h2 := cs.length_mul_simple_ne v k
    unfold CoxeterSystem.IsRightDescent at h1
    omega
  have hu1 : u ≠ 1 := by
    intro h
    have hwv : w = v := by rw [hw, h, mul_one]
    have := hnd j (by simp)
    rw [← hwv] at this
    omega
  have hulen : 0 < cs.length u := by
    rcases Nat.eq_zero_or_pos (cs.length u) with h | h
    · exact absurd ((cs.length_eq_zero_iff).1 h) hu1
    · exact h
  have hvlt : cs.length v < n := by omega
  have hvi := ih _ hvlt v rfl i (hnd i (by simp))
  have hvj := ih _ hvlt v rfl j (hnd j (by simp))
  have hsi : cs.simple i ∈ F2.CoxParabolic.parabolic cs ({i, j} : Set B) :=
    F2.CoxParabolic.simple_mem_parabolic cs (by simp)
  have hui : cs.length u < cs.length (u * cs.simple i) := by
    have h1 : cs.length (w * cs.simple i) = cs.length v + cs.length (u * cs.simple i) := by
      rw [hw, mul_assoc]
      exact F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin (mul_mem huJ hsi)
    omega
  obtain ⟨ω, hωred, hωu⟩ := cs.exists_isReduced u
  have hωlen : ω.length = cs.length u := by
    rw [hωu]; exact (hωred : cs.length (cs.wordProd ω) = ω.length).symm
  have hωJ : cs.wordProd ω ∈ parabolic cs ({i, j} : Set B) := by rw [← hωu]; exact huJ
  rcases hD.1 i j hij ω hωred hωJ with hω | hω
  ·
    have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (ω.length + 1)) := by
      unfold CoxeterSystem.IsReduced
      rw [CoxeterSystem.length_alternatingWord, CoxeterSystem.alternatingWord_succ, ← hω,
        cs.wordProd_concat, ← hωu]
      rcases cs.length_mul_simple u i with h | h <;> omega
    have hM := (hD.2 j i hij.symm (ω.length + 1)).1 hred
    rw [M.symmetric j i] at hM
    have hoff : M i j ≠ 1 := M.off_diagonal i j hij
    have hx0 : 0 ≤ dihCoeff (cos (π / (M i j : ℝ))) ω.length :=
      dihCoeff_nonneg hoff (hM.imp id (fun h => by omega))
    have hx1 : 0 ≤ dihCoeff (cos (π / (M i j : ℝ))) (ω.length + 1) :=
      dihCoeff_nonneg hoff hM
    have hσu := alternatingWord_apply cs i j ω.length
    rw [← hω, ← hωu] at hσu
    rw [hw, Bridge.geometricRepresentation_mul_apply, hσu, map_add, map_smul, map_smul]
    apply isNonneg_add_smul _ _ hvi hvj
    · split_ifs <;> assumption
    · split_ifs <;> assumption
  ·
    exfalso
    obtain ⟨k', hk'⟩ : ∃ k', ω.length = k' + 1 := ⟨ω.length - 1, by omega⟩
    rw [hk', CoxeterSystem.alternatingWord_succ] at hω
    have hus : u * cs.simple i = cs.wordProd (CoxeterSystem.alternatingWord i j k') := by
      rw [hωu, hω, cs.wordProd_concat, cs.simple_mul_simple_cancel_right]
    have h3 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k')
    rw [CoxeterSystem.length_alternatingWord, ← hus] at h3
    omega

theorem titsFacts' (cs : CoxeterSystem M W) (hD : DihFacts cs) : TitsFacts cs := by
  have h1 : ∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
      IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
    fun w i h => key_lemma cs hD _ w rfl i h
  have h2 : ∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
      IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
    intro w i h
    have h' : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [cs.simple_mul_simple_cancel_right]; exact h
    have hn := h1 _ _ h'
    rw [Bridge.geometricRepresentation_mul_simple_simpleRoot] at hn
    intro l
    have hl := hn l
    rw [Finsupp.neg_apply] at hl
    linarith
  refine ⟨h1, h2, ?_⟩
  rintro β ⟨w, i, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases cs.length_mul_simple w i with h | h
    · exact Or.inl (h1 w i (by omega))
    · exact Or.inr (h2 w i (by omega))
  · rintro ⟨hn, hp⟩
    apply Bridge.root_ne_zero cs ⟨w, i, rfl⟩
    ext l
    rw [Finsupp.zero_apply]
    exact le_antisymm (hp l) (hn l)

theorem neg_mem_roots_iff' (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs := by
  constructor
  · rintro ⟨w, i, h⟩
    exact ⟨w * cs.simple i, i, by rw [Bridge.geometricRepresentation_mul_simple_simpleRoot, h, neg_neg]⟩
  · rintro ⟨w, i, h⟩
    exact ⟨w * cs.simple i, i, by rw [Bridge.geometricRepresentation_mul_simple_simpleRoot, h]⟩

end F8.Tits
