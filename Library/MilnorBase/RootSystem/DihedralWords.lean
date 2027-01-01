/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Two proofs in this file follow proofs of the Tau Ceti project, with changes:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
-/
module

public import Library.MilnorBase.RootSystem.Interfaces
public import Library.MilnorBase.RootSystem.Bridge
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership
public import Library.MilnorBase.RootSystem.DihedralParabolic

@[expose] public section

namespace F8.Dih

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Every letter of an alternating word in `i`, `j` is `i` or `j`. -/
theorem mem_alternatingWord {i j a : B} :
    ∀ {k : ℕ}, a ∈ CoxeterSystem.alternatingWord i j k → a = i ∨ a = j := by
  intro k
  induction k generalizing i j with
  | zero => intro h; simp [CoxeterSystem.alternatingWord] at h
  | succ k ih =>
    intro h
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h
    rcases h with h | h
    · exact (ih h).symm
    · exact Or.inr h

/-- The length of `π ω` has the parity of `|ω|`. -/
theorem length_wordProd_mod_two (cs : CoxeterSystem M W) (ω : List B) :
    cs.length (cs.wordProd ω) % 2 = ω.length % 2 := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons, cs.length_mul_mod_two, cs.length_simple, List.length_cons]
    omega

/-- `(s i s j)⁻¹ = s j s i`. -/
theorem simple_mul_simple_inv (cs : CoxeterSystem M W) (i j : B) :
    (cs.simple i * cs.simple j)⁻¹ = cs.simple j * cs.simple i := by
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]

/-- Two alternating words `alt i j k`, `alt i j l` of the same parity with `l < k` and the same
product: the rotation `s i s j` is killed by `k / 2 - l / 2`. -/
theorem pow_eq_one_of_wordProd_alternatingWord_eq (cs : CoxeterSystem M W) (i j : B) {k l : ℕ}
    (hpar : k % 2 = l % 2) (hlt : l < k)
    (h : cs.wordProd (CoxeterSystem.alternatingWord i j k) =
      cs.wordProd (CoxeterSystem.alternatingWord i j l)) :
    (cs.simple i * cs.simple j) ^ (k / 2 - l / 2) = 1 := by
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow] at h
  have hev : Even k ↔ Even l := by
    simp only [Nat.even_iff]
    omega
  have hε : (if Even k then (1 : W) else cs.simple j) = (if Even l then 1 else cs.simple j) := by
    simp only [hev]
  rw [hε] at h
  have h' := mul_left_cancel h
  have hkl : k / 2 = l / 2 + (k / 2 - l / 2) := by omega
  rw [hkl, pow_add] at h'
  exact mul_eq_left.mp h'

/-- Two alternating words `alt i j k`, `alt j i l` of the same parity with the same product: the
rotation `s i s j` is killed by `(k + l) / 2`. -/
theorem pow_eq_one_of_wordProd_alternatingWord_eq_swap (cs : CoxeterSystem M W) (i j : B)
    {k l : ℕ} (hpar : k % 2 = l % 2)
    (h : cs.wordProd (CoxeterSystem.alternatingWord i j k) =
      cs.wordProd (CoxeterSystem.alternatingWord j i l)) :
    (cs.simple i * cs.simple j) ^ ((k + l) / 2) = 1 := by
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow,
    ← simple_mul_simple_inv cs i j, inv_pow] at h
  rcases Nat.even_or_odd k with hk | hk
  · have hl : Even l := by
      rw [Nat.even_iff] at hk ⊢
      omega
    simp only [hk, hl, ↓reduceIte, one_mul] at h
    have hkl : (k + l) / 2 = k / 2 + l / 2 := by
      rw [Nat.even_iff] at hk hl
      omega
    rw [hkl, pow_add, h, inv_mul_cancel]
  · have hl : ¬ Even l := by
      rw [Nat.not_even_iff_odd]
      rw [Nat.odd_iff] at hk ⊢
      omega
    have hk' : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    simp only [hk', hl, ↓reduceIte] at h
    have hkl : (k + l) / 2 = k / 2 + l / 2 + 1 := by
      rw [Nat.odd_iff] at hk
      rw [Nat.not_even_iff_odd, Nat.odd_iff] at hl
      omega
    calc (cs.simple i * cs.simple j) ^ ((k + l) / 2)
        = cs.simple i * (cs.simple j * (cs.simple i * cs.simple j) ^ (k / 2)) *
            (cs.simple i * cs.simple j) ^ (l / 2) := by
          rw [hkl, pow_succ', pow_add]
          simp only [mul_assoc]
      _ = cs.simple i * (cs.simple i * ((cs.simple i * cs.simple j) ^ (l / 2))⁻¹) *
            (cs.simple i * cs.simple j) ^ (l / 2) := by rw [h]
      _ = 1 := by rw [cs.simple_mul_simple_cancel_left, inv_mul_cancel]

/-- The rotation `s i s j` is not killed by `n` when `0 < n` and `n < M i j` or `M i j = 0`
(Bridge: `orderOf (s i s j) = M i j`). -/
theorem rotation_pow_ne_one (cs : CoxeterSystem M W) (i j : B) {n : ℕ} (hn : 0 < n)
    (hm : M i j = 0 ∨ n < M i j) : (cs.simple i * cs.simple j) ^ n ≠ 1 := by
  intro h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [Bridge.orderOf_simple_mul_simple] at hd
  rcases hm with h0 | hlt
  · rw [h0, zero_dvd_iff] at hd
    omega
  · have := Nat.le_of_dvd hn hd
    omega

theorem isReduced_alternatingWord_of (cs : CoxeterSystem M W) {i j : B} (_hij : i ≠ j) (k : ℕ)
    (hk : M i j = 0 ∨ k ≤ M i j) : cs.IsReduced (CoxeterSystem.alternatingWord i j k) := by
  by_contra hred
  obtain ⟨σ, hsub, hσred, hσprod⟩ :=
    F2.CoxParabolic.exists_isReduced_sublist cs (CoxeterSystem.alternatingWord i j k)
  have hmem : ∀ a ∈ σ, a = i ∨ a = j := fun a ha => mem_alternatingWord (hsub.subset ha)
  have hlt : σ.length < k := by
    have h1 := hσred.eq
    have h2 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k)
    rw [CoxeterSystem.length_alternatingWord] at h2
    have h3 : cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j k)) ≠ k := by
      intro h
      apply hred
      rw [CoxeterSystem.IsReduced, CoxeterSystem.length_alternatingWord]
      exact h
    rw [hσprod] at h1
    omega
  have hpar : k % 2 = σ.length % 2 := by
    have h := length_wordProd_mod_two cs (CoxeterSystem.alternatingWord i j k)
    rw [CoxeterSystem.length_alternatingWord, ← hσprod, hσred.eq] at h
    omega
  have hne : ∀ n : ℕ, 0 < n → n < k → (cs.simple i * cs.simple j) ^ n ≠ 1 := by
    intro n hn hnk
    refine rotation_pow_ne_one cs i j hn ?_
    rcases hk with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (by omega)
  rcases Port.eq_alternatingWord_or_of_isReduced cs hσred hmem with hσ | hσ
  · have h := pow_eq_one_of_wordProd_alternatingWord_eq cs i j hpar hlt
      (hσprod.symm.trans (congrArg cs.wordProd hσ))
    exact hne _ (by omega) (by omega) h
  · have h := pow_eq_one_of_wordProd_alternatingWord_eq_swap cs i j hpar
      (hσprod.symm.trans (congrArg cs.wordProd hσ))
    exact hne _ (by omega) (by omega) h

theorem reducedWord_eq_alternatingWord' (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    {ω : List B} (hω : cs.IsReduced ω) (hW : cs.wordProd ω ∈ parabolic cs {i, j}) :
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length := by
  have hmem : ∀ a ∈ ω, a = i ∨ a = j := by
    intro a ha
    have h1 := F2.CoxParabolic.simple_mem_parabolic_of_isReduced cs ω hω hW a ha
    have h2 : a ∈ ({i, j} : Set B) := (Bridge.simple_mem_parabolic_iff cs).mp h1
    simpa using h2
  exact Port.eq_alternatingWord_or_of_isReduced cs hω hmem

theorem isReduced_alternatingWord_iff' (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (k : ℕ) :
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j) := by
  refine ⟨fun hred => ?_, isReduced_alternatingWord_of cs hij k⟩
  by_cases hM : M i j = 0
  · exact Or.inl hM
  · refine Or.inr (Nat.le_of_not_lt fun hk => ?_)
    exact cs.not_isReduced_alternatingWord i j hM hk hred

end F8.Dih
