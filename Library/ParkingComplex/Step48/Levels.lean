/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.RootApi

@[expose] public section

/-!
# The levels of the almost positive roots

HAND PROOF. The hypothesis `LevelsL1` says that the levels `L_0, ..., L_(h+1)` divide the almost positive roots, and that the rotation `R` sends `L_i`
to `L_(i+2)`, with the index modulo `h + 2`; `L_0` is the set of the negative white simple roots and `L_1` the set of the black simple roots. (1) `R
α_j = -α_j ∈ L_0` for `j` white, so the level `i` of `α_j` has `i + 2 ≡ 0`, and `α_j ∈ L_h`. In the same way `-α_j ∈ L_(h+1)` for `j` black. (2) So
for `i + 2 ≤ h + 1` no element of `L_i` is one of the roots where `R` is defined by a special rule. There `R` is the Coxeter element `c`, and `L_(i+2)
= c L_i`; so `L_(e+2k) = c^k L_e`. (3) Simple roots of one colour are orthogonal, so different elements of `L_0`, and of `L_1`, are orthogonal. As `c`
keeps the form, the same holds in each level, and the reflections of the roots of one level commute (`levc`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Levels

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_lev_zero_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 0 ↔ ∃ j, χ.colour j = false ∧ a = -simpleRoot j := by
  simp [lev]

theorem mem_lev_one_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 1 ↔ ∃ j, χ.colour j = true ∧ a = simpleRoot j := by
  simp [lev]

theorem mem_aPos_of_mem_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {i : ℕ} (hi : i ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) : a ∈ aPos cs := by
  exact Finset.mem_coe.1 (hL.1 i hi ha)

theorem exists_mem_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i := by
  exact (hL.2.1 a ha).exists

theorem lev_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {i j : ℕ} (hi : i ≤ χ.order + 1) (hj : j ≤ χ.order + 1) {a : B →₀ ℝ} (hai : a ∈ lev χ i)
    (haj : a ∈ lev χ j) : i = j := by
  obtain ⟨k, hk, hk'⟩ := hL.2.1 a (mem_aPos_of_mem_lev cs χ hL hi hai)
  exact (hk' i ⟨hi, hai⟩).trans (hk' j ⟨hj, haj⟩).symm

/-- A white simple root lies in `L_h`. -/
theorem simpleRoot_mem_lev_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {j : B} (hj : χ.colour j = false) : simpleRoot j ∈ lev χ χ.order := by
  have ha : simpleRoot j ∈ aPos cs := by
    rw [F16.mem_aPos]
    left
    refine ⟨F16.Glue.simpleRoot_mem_roots cs j, fun k => ?_⟩
    show 0 ≤ simpleRoot j k
    classical
    unfold simpleRoot
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨i0, hi0, hmem⟩ := exists_mem_lev cs χ hL ha
  have hR : Rphi χ (simpleRoot j) = -simpleRoot j := by
    unfold Rphi
    rw [if_pos ⟨j, hj, rfl⟩]
  have h0 : -simpleRoot j ∈ lev χ 0 := (mem_lev_zero_iff χ _).2 ⟨j, hj, rfl⟩
  have h1 : -simpleRoot j ∈ lev χ ((i0 + 2) % (χ.order + 2)) := by
    rw [← hL.2.2 i0 hi0]
    exact ⟨simpleRoot j, hmem, hR⟩
  have h2 := lev_unique cs χ hL (Nat.zero_le _) (by have := Nat.mod_lt (i0 + 2) (show 0 < χ.order + 2 by omega); omega) h0 h1
  have h3 : (i0 + 2) % (χ.order + 2) = 0 := h2.symm
  rcases Nat.lt_or_ge (i0 + 2) (χ.order + 2) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h3; omega
  · have : i0 + 2 = χ.order + 2 := by
      have hm : (i0 + 2) % (χ.order + 2) = (i0 + 2 - (χ.order + 2)) % (χ.order + 2) := by
        rw [Nat.mod_eq_sub_mod hge]
      rw [Nat.mod_eq_of_lt (by omega : i0 + 2 - (χ.order + 2) < χ.order + 2)] at hm
      omega
    have : i0 = χ.order := by omega
    rw [this] at hmem; exact hmem

/-- A black `-α_j` lies in `L_{h+1}`. -/
theorem neg_simpleRoot_mem_lev_order_succ [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) {j : B} (hj : χ.colour j = true) :
    -simpleRoot j ∈ lev χ (χ.order + 1) := by
  have ha : -simpleRoot j ∈ aPos cs := by
    rw [F16.mem_aPos]
    right
    exact ⟨j, rfl⟩
  obtain ⟨i0, hi0, hmem⟩ := exists_mem_lev cs χ hL ha
  have hne : ¬ ∃ i, χ.colour i = false ∧ -simpleRoot j = simpleRoot i := by
    rintro ⟨i, hic, hi⟩
    have hij : i ≠ j := by
      rintro rfl
      rw [hic] at hj
      exact Bool.false_ne_true hj
    have := congrArg (fun v => v i) hi
    simp [simpleRoot, Finsupp.single_apply, hij] at this
  have hR : Rphi χ (-simpleRoot j) = simpleRoot j := by
    unfold Rphi
    rw [if_neg hne, if_pos ⟨j, hj, rfl⟩, neg_neg]
  have h0 : simpleRoot j ∈ lev χ 1 := (mem_lev_one_iff χ _).2 ⟨j, hj, rfl⟩
  have h1 : simpleRoot j ∈ lev χ ((i0 + 2) % (χ.order + 2)) := by
    rw [← hL.2.2 i0 hi0]
    exact ⟨-simpleRoot j, hmem, hR⟩
  have h3 : (i0 + 2) % (χ.order + 2) = 1 := by
    have := lev_unique cs χ hL (by omega : 1 ≤ χ.order + 1) (by have := Nat.mod_lt (i0 + 2) (show 0 < χ.order + 2 by omega); omega) h0 h1
    exact this.symm
  rcases Nat.lt_or_ge (i0 + 2) (χ.order + 2) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h3; omega
  · have : i0 + 2 = χ.order + 3 := by
      have hm : (i0 + 2) % (χ.order + 2) = (i0 + 2 - (χ.order + 2)) % (χ.order + 2) := by
        rw [Nat.mod_eq_sub_mod hge]
      rw [Nat.mod_eq_of_lt (by omega : i0 + 2 - (χ.order + 2) < χ.order + 2)] at hm
      omega
    have : i0 = χ.order + 1 := by omega
    rw [this] at hmem; exact hmem

/-- `R = σ(c)` on `L_i` for `i + 2 ≤ h + 1`. -/
theorem Rphi_eq_of_mem_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {i : ℕ} (hi : i + 2 ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) :
    Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  unfold Rphi
  have hi' : i ≤ χ.order + 1 := by omega
  rw [if_neg, if_neg]
  · rintro ⟨j, hj, rfl⟩
    have := lev_unique cs χ hL hi' (by omega) ha (neg_simpleRoot_mem_lev_order_succ cs χ hL hj)
    omega
  · rintro ⟨j, hj, rfl⟩
    have := lev_unique cs χ hL hi' (by omega) ha (simpleRoot_mem_lev_order cs χ hL hj)
    omega

/-- `L_{i+2} = σ(c) '' L_i` for `i + 2 ≤ h + 1`. -/
theorem mem_lev_add_two_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {i : ℕ} (hi : i + 2 ≤ χ.order + 1) (b : B →₀ ℝ) :
    b ∈ lev χ (i + 2) ↔
      ∃ a ∈ lev χ i, F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a = b := by
  have hi' : i ≤ χ.order + 1 := by omega
  have hmod : (i + 2) % (χ.order + 2) = i + 2 := Nat.mod_eq_of_lt (by omega)
  have h2 := hL.2.2 i hi'
  rw [hmod] at h2
  rw [← h2]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (Rphi_eq_of_mem_lev cs χ hL hi ha).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, Rphi_eq_of_mem_lev cs χ hL hi ha⟩

/-- Two distinct elements of `L_0` or of `L_1` are orthogonal. -/
theorem orth_of_mem_lev_small [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {e : ℕ}
    (he : e ≤ 1) {a b : B →₀ ℝ} (ha : a ∈ lev χ e) (hb : b ∈ lev χ e) (hab : a ≠ b) :
    F16.CoxeterMatrix.geometricForm M a b = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
  · obtain ⟨p, hp, rfl⟩ := (mem_lev_zero_iff χ a).1 ha
    obtain ⟨q, hq, rfl⟩ := (mem_lev_zero_iff χ b).1 hb
    have hpq : p ≠ q := by rintro rfl; exact hab rfl
    have := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hpq (hp.trans hq.symm)
    simp [this]
  · obtain ⟨p, hp, rfl⟩ := (mem_lev_one_iff χ a).1 ha
    obtain ⟨q, hq, rfl⟩ := (mem_lev_one_iff χ b).1 hb
    have hpq : p ≠ q := by rintro rfl; exact hab rfl
    exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hpq (hp.trans hq.symm)

/-- `L_{e+2k} = σ(c)^k '' L_e`. -/
theorem exists_pow_of_mem_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {e : ℕ} (k : ℕ) (hk : e + 2 * k ≤ χ.order + 1) {a : B →₀ ℝ}
    (ha : a ∈ lev χ (e + 2 * k)) :
    ∃ a0 ∈ lev χ e, F16.CoxeterSystem.geometricRepresentation cs
      ((χ.prod true * χ.prod false) ^ k) a0 = a := by
  induction k generalizing a with
  | zero =>
    refine ⟨a, by simpa using ha, ?_⟩
    simp [F16.Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    have e1 : e + 2 * (k + 1) = (e + 2 * k) + 2 := by ring
    rw [e1] at ha hk
    obtain ⟨a', ha', rfl⟩ := (mem_lev_add_two_iff cs χ hL (by omega) a).1 ha
    obtain ⟨a0, ha0, rfl⟩ := ih (by omega) ha'
    refine ⟨a0, ha0, ?_⟩
    rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply]

theorem levc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (i : ℕ) (hi : i ≤ χ.order + 1) (a b : B →₀ ℝ) (ha : a ∈ lev χ i) (hb : b ∈ lev χ i) :
    (a ≠ b → F16.CoxeterMatrix.geometricForm M a b = 0) ∧ Commute (rootRefl cs a) (rootRefl cs b) := by
  have hi2 : i = i % 2 + 2 * (i / 2) := (Nat.mod_add_div i 2).symm
  have he : i % 2 ≤ 1 := by omega
  have orth : a ≠ b → F16.CoxeterMatrix.geometricForm M a b = 0 := by
    intro hab
    rw [hi2] at ha hb
    obtain ⟨a0, ha0, rfl⟩ := exists_pow_of_mem_lev cs χ hL (i / 2) (by omega) ha
    obtain ⟨b0, hb0, rfl⟩ := exists_pow_of_mem_lev cs χ hL (i / 2) (by omega) hb
    rw [F16.Glue.geometricForm_geometricRepresentation]
    exact orth_of_mem_lev_small χ he ha0 hb0 (fun h => hab (by rw [h]))
  refine ⟨orth, ?_⟩
  by_cases hab : a = b
  · rw [hab]
  · exact RootApi.commute_rootRefl_of_orthogonal cs
      (RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_mem_lev cs χ hL hi ha))
      (RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_mem_lev cs χ hL hi hb)) (orth hab)

end F48.Levels
