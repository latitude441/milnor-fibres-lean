/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.ExApi
public import Library.ParkingComplex.Step48.Ec
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step9.Bic

@[expose] public section

/-!
# Compatibility of almost positive roots as an orthogonality

HAND PROOF. Let `R` be the bipartite rotation of the almost positive roots, let `L_0, ..., L_(h+1)` be the levels, and let `x_b - c x_b = b`. The
theorem `compat_iff_form` says: for `a ∈ L_p`, `b ∈ L_q` and `p ≤ q`, `a` and `b` are compatible exactly when `B(x_b, a) = 0`. (1) A colour product
changes only the coordinates of its colour, so `(c v)_j = v_j - 2 B(α_j, v)` for `j` white, and the same with `c⁻¹` for `j` black. With `x_b - c x_b =
b` this gives `b_j = 2 B(α_j, x_b)` for `j` white and `(c⁻¹ b)_j = -2 B(α_j, x_b)` for `j` black. (2) `R` is a surjection of a finite set, so it has a
period, and compatibility does not change under `R` (`compat_Rphi_iff`). (3) Strong induction on `p`. Level 0: `a = -α_j` with `j` white;
compatibility with `b` is `b_j = 0`, which is `B(x_b, a) = 0`. Level 1: `a = α_j = R(-α_j)` with `j` black; write `b = R b'`, move back by `R`, and
read the coordinate `b'_j`; the cases of a small level of `b` are done one by one. Level `p + 2`: `a = c a'` and `b = c b'` with `a'`, `b'` two levels
lower; both sides do not change under `c`, because `x_(cb') = c x_(b')` and `B` is invariant.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.EdgeAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prod_apply16 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) b v

/-- A colour product is an involution. -/
theorem prod_inv16 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    (χ.prod b)⁻¹ = χ.prod b :=
  inv_eq_of_mul_eq_one_right (F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b)

open Classical in
/-- The `j`-coordinate of `σ(c_b) v`. -/
theorem prod_apply_coord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (j : B) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v j =
      v j - if χ.colour j = b then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v else 0 := by
  rw [prod_apply16, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  congr 1
  have hs : ∀ i, (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := fun i => Finsupp.single_apply
  simp only [Finsupp.smul_apply, smul_eq_mul, hs, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- white identity: `(σ(c) v)_j = v_j - 2 B(α_j, v)` for `j` white. -/
theorem cox_apply_of_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = false) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v j =
      v j - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v := by
  rw [F16.Glue.geometricRepresentation_mul_apply, prod_apply_coord, prod_apply_coord]
  simp [hj]

/-- black identity: `(σ(c⁻¹) v)_j = v_j - 2 B(α_j, v)` for `j` black. -/
theorem cox_inv_apply_of_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ v j =
      v j - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v := by
  rw [mul_inv_rev, prod_inv16, prod_inv16, F16.Glue.geometricRepresentation_mul_apply, prod_apply_coord,
    prod_apply_coord]
  simp [hj]

theorem apply_white_eq_form_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = false) (b : B →₀ ℝ) :
    b j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ b) := by
  have h := DFunLike.congr_fun (F48.XApi.xv_spec cs χ b) j
  rw [Finsupp.sub_apply, cox_apply_of_white cs χ hj] at h
  linarith

theorem cox_inv_apply_black_eq_form_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {j : B} (hj : χ.colour j = true) (b : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ b j =
      -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ b)) := by
  have h := F48.XApi.xv_spec cs χ b
  have h2 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ b =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (xv χ b) - xv χ b := by
    conv_lhs => rw [← h]
    rw [map_sub, F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [h2, Finsupp.sub_apply, cox_inv_apply_of_black cs χ hj]
  ring

theorem Rphi_neg_simpleRoot_of_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) : Rphi χ (-simpleRoot j) = simpleRoot j := by
  have hn : ¬ ∃ i, χ.colour i = false ∧ -simpleRoot j = simpleRoot i := by
    rintro ⟨i, -, h⟩
    have h2 := DFunLike.congr_fun h j
    rw [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h2
    have h3 : (simpleRoot i : B →₀ ℝ) j = 0 ∨ (simpleRoot i : B →₀ ℝ) j = 1 := by
      classical
      have hs : (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := Finsupp.single_apply
      rw [hs]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases h3 with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  unfold Rphi
  rw [if_neg hn, if_pos ⟨j, hj, rfl⟩, neg_neg]

/-- For `i ≤ h + 1` some `i'' ≤ h + 1` has `(i'' + 2) % (h + 2) = i`. -/
theorem exists_pred_level (h i : ℕ) (hi : i ≤ h + 1) : ∃ i'', i'' ≤ h + 1 ∧ (i'' + 2) % (h + 2) = i := by
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨h, by omega, Nat.mod_self _⟩
    · refine ⟨h + 1, le_rfl, ?_⟩
      rw [show h + 1 + 2 = 1 + (h + 2) by ring, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  · refine ⟨i - 2, by omega, ?_⟩
    rw [Nat.sub_add_cancel h2]
    exact Nat.mod_eq_of_lt (by omega)

theorem Rphi_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs := by
  obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a ha
  have h1 : Rphi χ a ∈ lev χ ((i + 2) % (χ.order + 2)) := by
    rw [← hL.2.2 i hi]
    exact ⟨a, hai, rfl⟩
  have h2 : (i + 2) % (χ.order + 2) ≤ χ.order + 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  exact Finset.mem_coe.mp (hL.1 _ h2 h1)

theorem exists_Rphi_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {b : B →₀ ℝ} (hb : b ∈ aPos cs) : ∃ a ∈ aPos cs, Rphi χ a = b := by
  obtain ⟨i, ⟨hi, hbi⟩, -⟩ := hL.2.1 b hb
  obtain ⟨i'', hi'', he⟩ := exists_pred_level χ.order i hi
  have h1 : b ∈ Rphi χ '' lev χ i'' := by
    rw [hL.2.2 i'' hi'', he]
    exact hbi
  obtain ⟨a, ha, hab⟩ := h1
  exact ⟨a, Finset.mem_coe.mp (hL.1 i'' hi'' ha), hab⟩

theorem exists_period [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ aPos cs, (Rphi χ)^[N] a = a := by
  let f : {x // x ∈ aPos cs} → {x // x ∈ aPos cs} := fun x => ⟨Rphi χ x.1, Rphi_mem_aPos cs χ hL x.2⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, ha, hab⟩ := exists_Rphi_eq cs χ hL y.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : Equiv.Perm {x // x ∈ aPos cs} := Equiv.ofBijective f hbij
  have key : ∀ n : ℕ, ∀ x : {x // x ∈ aPos cs}, (Rphi χ)^[n] x.1 = ((e ^ n) x).1 := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]
      rfl
  refine ⟨orderOf e, orderOf_pos e, fun a ha => ?_⟩
  have := key (orderOf e) ⟨a, ha⟩
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at this
  exact this

theorem compat_Rphi_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b := by
  constructor
  · rintro ⟨k, i, h1, h2⟩
    refine ⟨k + 1, i, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]; exact h1
    · rw [Function.iterate_succ_apply]; exact h2
  · rintro ⟨k, i, h1, h2⟩
    rcases k with _ | k
    · obtain ⟨N, hN, hper⟩ := exists_period cs χ hL
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hpa := hper a ha
      have hpb := hper b hb
      rw [Function.iterate_succ_apply] at hpa hpb
      exact ⟨N', i, by rw [hpa]; exact h1, by rw [hpb]; exact h2⟩
    · rw [Function.iterate_succ_apply] at h1 h2
      exact ⟨k, i, h1, h2⟩

theorem compat_neg_simpleRoot_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hC1 : CompatC1 χ) (j : B) {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    Compat χ (-simpleRoot j) b ↔ b j = 0 := by
  have hneg : -simpleRoot j ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩)
  constructor
  · intro h
    exact (hC1.2 _ hneg b hb 0 j rfl).mp h
  · intro h
    exact ⟨0, j, rfl, h⟩

/-- The level-one step: `a = α_j` (`j` black) and any `b' ∈ Φ_{≥-1}` with `R b' = b` and
`b'_j = (σ(c⁻¹) b)_j`. -/
theorem compat_simpleRoot_black_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) (hC1 : CompatC1 χ) {j : B} (hj : χ.colour j = true) {b b' : B →₀ ℝ}
    (hb' : b' ∈ aPos cs) (hRb : Rphi χ b' = b)
    (hcoord : b' j = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ b j) :
    Compat χ (simpleRoot j) b ↔ F16.CoxeterMatrix.geometricForm M (xv χ b) (simpleRoot j) = 0 := by
  have hneg : -simpleRoot j ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩)
  rw [← Rphi_neg_simpleRoot_of_black cs χ hj, ← hRb, compat_Rphi_iff cs χ hL hneg hb',
    compat_neg_simpleRoot_iff cs χ hC1 j hb', hcoord, hRb, cox_inv_apply_black_eq_form_xv cs χ hj,
    Rphi_neg_simpleRoot_of_black cs χ hj, F16.Glue.geometricForm_comm (M := M) (xv χ b) (simpleRoot j)]
  constructor <;> intro h <;> linarith

/-- COMPAT-X: no `a ≠ ± b` needed. -/
theorem compat_iff_form [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (hC1 : CompatC1 χ) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ χ.order + 1) {a b : B →₀ ℝ} (hap : a ∈ lev χ p)
    (hbq : b ∈ lev χ q) :
    Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M (xv χ b) a = 0 := by
  induction p using Nat.strong_induction_on generalizing q a b with
  | _ p ih =>
    have hbA : b ∈ aPos cs := Finset.mem_coe.mp (hL.1 q hq hbq)
    rcases p with _ | _ | p
    ·
      obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_zero_iff χ a).mp hap
      rw [compat_neg_simpleRoot_iff cs χ hC1 j hbA, apply_white_eq_form_xv cs χ hj b, map_neg,
        F16.Glue.geometricForm_comm (M := M) (xv χ b) (simpleRoot j)]
      constructor <;> intro h <;> linarith
    ·
      obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_one_iff χ a).mp hap
      rcases Nat.lt_or_ge q 2 with hq2 | hq2
      ·
        obtain rfl : q = 1 := by omega
        obtain ⟨i, hi, rfl⟩ := (F48.Levels.mem_lev_one_iff χ b).mp hbq
        have hneg : -simpleRoot i ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
        refine compat_simpleRoot_black_iff cs χ hL hC1 hj hneg (Rphi_neg_simpleRoot_of_black cs χ hi) ?_
        rw [cox_inv_apply_of_black cs χ hj, Finsupp.neg_apply]
        by_cases hij : i = j
        · subst hij
          rw [F16.Glue.geometricForm_simpleRoot_self, F16.Glue.simpleRoot_apply_self]
          norm_num
        · rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hij) (hj.trans hi.symm)]
          have hs : (simpleRoot i : B →₀ ℝ) j = 0 := by
            classical
            have hs' : (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := Finsupp.single_apply
            rw [hs', if_neg hij]
          rw [hs]
          norm_num
      ·
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
        obtain ⟨b', hb'q, hσ⟩ := (F48.Levels.mem_lev_add_two_iff cs χ hL hq b).mp hbq
        have hb'A : b' ∈ aPos cs := Finset.mem_coe.mp (hL.1 q' (by omega) hb'q)
        refine compat_simpleRoot_black_iff cs χ hL hC1 hj hb'A
          ((F48.Levels.Rphi_eq_of_mem_lev cs χ hL hq hb'q).trans hσ) ?_
        rw [← hσ, F16.Glue.geometricRepresentation_inv_apply_apply]
    ·
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
      have hp2 : p + 2 ≤ χ.order + 1 := by omega
      obtain ⟨a', ha'p, hσa⟩ := (F48.Levels.mem_lev_add_two_iff cs χ hL hp2 a).mp hap
      obtain ⟨b', hb'q, hσb⟩ := (F48.Levels.mem_lev_add_two_iff cs χ hL hq b).mp hbq
      have ha'A : a' ∈ aPos cs := Finset.mem_coe.mp (hL.1 p (by omega) ha'p)
      have hb'A : b' ∈ aPos cs := Finset.mem_coe.mp (hL.1 q' (by omega) hb'q)
      have hRa : Rphi χ a' = a := (F48.Levels.Rphi_eq_of_mem_lev cs χ hL hp2 ha'p).trans hσa
      have hRb : Rphi χ b' = b := (F48.Levels.Rphi_eq_of_mem_lev cs χ hL hq hb'q).trans hσb
      have ih' := ih p (by omega) (q := q') (by omega) (by omega) ha'p hb'q
      rw [← hRa, ← hRb, compat_Rphi_iff cs χ hL ha'A hb'A, ih', hRa, hRb, ← hσa, ← hσb, F48.XApi.xv_cox,
        F16.Glue.geometricForm_geometricRepresentation]

end F48.EdgeAux
