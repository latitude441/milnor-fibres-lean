/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ScaledPositionIdentities
public import Library.ParkingComplex.Step76.OneSheet
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# The graded swap of two cluster expansions

HAND PROOF. (1) `sum_by_index`: a sum over lifts is grouped by the period index. (2) `graded_inverse`: put the expansions of the vectors `x_a` in the vectors `v_b(n)` into an expansion of one vector `v_(b₁)(0)`. Claim: the total coefficient of `v_b(n)` is 1 for `b = b₁`, `n = 0`, and 0 if not. Induct on the time of `v_b(n)`.
Pair the partial sum up to this time with `v_b(n)`. The terms with a later time do not occur, the terms with an earlier time are known, and the other labels at the window of this time are orthogonal. By hypothesis the pairing has the correct value, and the pairing of `v_b(n)` with itself is not 0. So the coefficient is as claimed.
(3) `index_unique`: two lifts of one label with times less than one period apart are equal. `rot_lift`: the lift of the rotated label `R b` at time `t` is the negative of the lift of `b` at time `t + h`. (4) `po_pair`: a partial sum up to a cut in time is orthogonal, for the Euler form, to the labels that are compatible at this cut. This is the cut orthogonality of the library.
(5) `graded_swap`: so (2) holds for two clusters `C` and `D`, and the two matrices of coefficients are inverse in the graded sense. `forward_of_rotated`: the matrix for `(R D, C)` is the negative of the expansion of `C` in the lifts of `D`. `pairMatrix_exists`: the matrix exists, from the expansion of each label in the lifts of a cluster.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace GradedSwap

open scoped BigOperators

variable {α β V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coefficient of the vector with label `b` and index `n` after the substitution of the forward
expansions `k` in the backward expansion `g`. -/
def coef [DecidableEq β] (C : Finset α) (g : α → ℝ) (k : α → β → ℝ) (idx : α → β → ℤ)
    (b : β) (n : ℤ) : ℝ :=
  ∑ a ∈ C, if idx a b = n then k a b * g a else 0

/-- Terms of one label grouped by their index. -/
theorem sum_by_index (C : Finset α) (w : α → ℝ) (i : α → ℤ) (f : ℤ → ℝ) (S : Finset ℤ)
    (hS : ∀ a ∈ C, i a ∈ S) :
    ∑ a ∈ C, w a * f (i a) = ∑ n ∈ S, f n * ∑ a ∈ C, if i a = n then w a else 0 := by
  have h1 : ∀ n ∈ S, f n * ∑ a ∈ C, (if i a = n then w a else 0) =
      ∑ a ∈ C, if i a = n then w a * f (i a) else 0 := by
    intro n _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_ite_eq, if_pos (hS a ha)]

/-- The graded inverse.  `x a` are vectors at times `tA a`; `v b n` are vectors at times `lb b + n L`.
Each `x a` has an expansion `k` in the vectors `v b _` with times from `tA a` to `tA a + L - 1`, and
`v b₁ 0` has the expansion `g` in the vectors `x a`.  If the form is triangular in time on the `v b n`
and each earlier `v b n` is orthogonal to the part of the expansion of `v b₁ 0` up to its own time,
then the substituted coefficients are those of `v b₁ 0` itself. -/
theorem graded_inverse [DecidableEq β] (E : LinearMap.BilinForm ℝ V) (C : Finset α) (D : Finset β)
    (L : ℤ) (hL : 0 < L) (tA : α → ℤ) (lb : β → ℤ) (x : α → V) (v : β → ℤ → V) (b₁ : β) (hb₁ : b₁ ∈ D)
    (g : α → ℝ) (k : α → β → ℝ) (idx : α → β → ℤ) (q : ℝ) (hq : q ≠ 0)
    (hx : ∀ a ∈ C, x a = ∑ b ∈ D, k a b • v b (idx a b))
    (hw : ∀ a ∈ C, ∀ b ∈ D, tA a ≤ lb b + idx a b * L ∧ lb b + idx a b * L < tA a + L)
    (hself : ∀ b ∈ D, ∀ n, E (v b n) (v b n) = q)
    (horth : ∀ b ∈ D, ∀ b' ∈ D, b ≠ b' → ∀ n n', lb b + n * L ≤ lb b' + n' * L →
      lb b' + n' * L < lb b + n * L + L → E (v b n) (v b' n') = 0)
    (m : ℤ) (hm : ∀ a ∈ C, m ≤ tA a) (hm₁ : m ≤ lb b₁)
    (hcut : ∀ b ∈ D, ∀ n, lb b + n * L < lb b₁ →
      E (v b n) (∑ a ∈ C.filter (fun a => tA a ≤ lb b + n * L), g a • x a) = 0)
    (hall : ∀ t, lb b₁ ≤ t → ∑ a ∈ C.filter (fun a => tA a ≤ t), g a • x a = v b₁ 0) :
    ∀ b ∈ D, ∀ n, coef C g k idx b n = if b = b₁ ∧ n = 0 then 1 else 0 := by
  have key : ∀ N : ℕ, ∀ b ∈ D, ∀ n, lb b + n * L < m + N →
      coef C g k idx b n = if b = b₁ ∧ n = 0 then 1 else 0 := by
    intro N
    induction N with
    | zero =>
      intro b hb n hn
      rw [Nat.cast_zero, add_zero] at hn
      rw [if_neg]
      · refine Finset.sum_eq_zero fun a ha => if_neg fun h => ?_
        have h1 := (hw a ha b hb).1
        rw [h] at h1
        have := hm a ha
        omega
      · rintro ⟨rfl, rfl⟩
        rw [zero_mul, add_zero] at hn
        omega
    | succ N ih =>
      intro b hb n hn
      rw [Nat.cast_succ] at hn
      set ρ : ℤ := lb b + n * L with hρ
      have ih' : ∀ b' ∈ D, ∀ n', lb b' + n' * L < ρ →
          coef C g k idx b' n' = if b' = b₁ ∧ n' = 0 then 1 else 0 :=
        fun b' hb' n' h => ih b' hb' n' (by omega)
      have hlabel : ∀ b' ∈ D,
          ∑ a ∈ C.filter (fun a => tA a ≤ ρ), (k a b' * g a) * E (v b n) (v b' (idx a b')) =
            (if b' = b then q * coef C g k idx b n else 0) +
              (if b' = b₁ then (if lb b₁ < ρ then E (v b n) (v b₁ 0) else 0) else 0) := by
        intro b' hb'
        have hsplit : ∑ a ∈ C.filter (fun a => tA a ≤ ρ),
              (k a b' * g a) * E (v b n) (v b' (idx a b')) =
            ∑ a ∈ C, (if idx a b' = n ∧ b' = b then (k a b' * g a) * q else 0) +
            ∑ a ∈ C, (k a b' * g a) *
              (fun n' => if lb b' + n' * L < ρ then E (v b n) (v b' n') else 0) (idx a b') := by
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          obtain ⟨h1, h2⟩ := hw a ha b' hb'
          dsimp only
          by_cases hlt : lb b' + idx a b' * L < ρ
          · have h3 : tA a ≤ ρ := by omega
            have h4 : ¬(idx a b' = n ∧ b' = b) := by
              rintro ⟨h, rfl⟩
              rw [h] at hlt
              exact lt_irrefl _ hlt
            rw [if_pos h3, if_pos hlt, if_neg h4, zero_add]
          · rw [if_neg hlt, mul_zero, add_zero]
            by_cases hbb : b' = b
            · subst hbb
              by_cases hi : idx a b' = n
              · have h3 : tA a ≤ ρ := by rw [hi] at h1; exact h1
                rw [if_pos h3, if_pos ⟨hi, rfl⟩, hi, hself b' hb' n]
              · have h9 : ¬(idx a b' = n ∧ b' = b') := fun h => hi h.1
                rw [if_neg h9, if_neg]
                intro h3
                apply hi
                have h4 : lb b' + idx a b' * L < ρ + L := by omega
                have h5 : (n : ℤ) * L ≤ idx a b' * L := by omega
                have h6 : idx a b' * L < (n + 1) * L := by rw [add_mul, one_mul]; omega
                have h7 := le_of_mul_le_mul_right h5 hL
                have h8 := lt_of_mul_lt_mul_right h6 hL.le
                omega
            · have h9 : ¬(idx a b' = n ∧ b' = b) := fun h => hbb h.2
              rw [if_neg h9]
              by_cases h3 : tA a ≤ ρ
              · rw [if_pos h3, horth b hb b' hb' (Ne.symm hbb) n _ (by omega) (by omega), mul_zero]
              · rw [if_neg h3]
        rw [hsplit]
        congr 1
        · by_cases hbb : b' = b
          · subst hbb
            simp only [and_true, if_true, coef, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
          · simp [hbb]
        · classical
          rw [sum_by_index C (fun a => k a b' * g a) (fun a => idx a b')
            (fun n' => if lb b' + n' * L < ρ then E (v b n) (v b' n') else 0) (insert 0 (C.image fun a => idx a b'))
            (fun a ha => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))]
          have hterm : ∀ n' ∈ insert (0 : ℤ) (C.image fun a => idx a b'),
              (if lb b' + n' * L < ρ then E (v b n) (v b' n') else 0) *
                (∑ a ∈ C, if idx a b' = n' then k a b' * g a else 0) =
              if n' = 0 then (if b' = b₁ then (if lb b₁ < ρ then E (v b n) (v b₁ 0) else 0) else 0)
                else 0 := by
            intro n' _
            by_cases hlt : lb b' + n' * L < ρ
            · have h := ih' b' hb' n' hlt
              unfold coef at h
              rw [if_pos hlt, h]
              by_cases h0 : n' = 0
              · subst h0
                by_cases h1 : b' = b₁
                · subst h1
                  rw [zero_mul, add_zero] at hlt
                  simp [hlt]
                · simp [h1]
              · simp [h0]
            · rw [if_neg hlt, zero_mul]
              by_cases h0 : n' = 0
              · subst h0
                by_cases h1 : b' = b₁
                · subst h1
                  rw [zero_mul, add_zero] at hlt
                  simp [hlt]
                · simp [h1]
              · simp [h0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' , if_pos (Finset.mem_insert_self _ _)]
      have hpair : E (v b n) (∑ a ∈ C.filter (fun a => tA a ≤ ρ), g a • x a) =
          q * coef C g k idx b n + if lb b₁ < ρ then E (v b n) (v b₁ 0) else 0 := by
        have h1 : ∀ a ∈ C.filter (fun a => tA a ≤ ρ), E (v b n) (g a • x a) =
            ∑ b' ∈ D, (k a b' * g a) * E (v b n) (v b' (idx a b')) := by
          intro a ha
          rw [hx a (Finset.mem_filter.1 ha).1, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [map_smul, smul_eq_mul]
          ring
        rw [map_sum, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl hlabel,
          Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hb, Finset.sum_ite_eq', if_pos hb₁]
      rcases lt_trichotomy ρ (lb b₁) with h | h | h
      · rw [hcut b hb n h, if_neg (by omega), add_zero] at hpair
        rw [if_neg]
        · exact (mul_eq_zero.1 hpair.symm).resolve_left hq
        · rintro ⟨rfl, rfl⟩
          rw [zero_mul, add_zero] at hρ
          omega
      · rw [hall ρ h.ge, if_neg (by omega), add_zero] at hpair
        by_cases hbb : b = b₁
        · subst hbb
          have hn0 : n = 0 := by
            have : n * L = 0 := by omega
            exact (mul_eq_zero.1 this).resolve_right hL.ne'
          subst hn0
          rw [hself b hb 0] at hpair
          rw [if_pos ⟨rfl, rfl⟩]
          have h3 : q * (coef C g k idx b 0 - 1) = 0 := by linear_combination -hpair
          exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hq)
        · rw [horth b hb b₁ hb₁ hbb n 0 (by omega) (by omega)] at hpair
          rw [if_neg (fun h => hbb h.1)]
          exact (mul_eq_zero.1 hpair.symm).resolve_left hq
      · rw [hall ρ h.le, if_pos h] at hpair
        rw [if_neg]
        · have h3 : q * coef C g k idx b n = 0 := by linear_combination -hpair
          exact (mul_eq_zero.1 h3).resolve_left hq
        · rintro ⟨rfl, rfl⟩
          rw [zero_mul, add_zero] at hρ
          omega
  intro b hb n
  exact key (lb b + n * L - m + 1).toNat b hb n (by omega)

end GradedSwap

noncomputable section

set_option linter.unusedSectionVars false

namespace L87Swap

open F16 LFNBT

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

local notation "V" => (B →₀ ℝ)

/-- `G` with the lift indices `z` is the PAIR MATRIX of the ordered pair `(C, D)`: rows `C`, columns
`D`; the lift of the row `a` for the column `b` has its time `t_ab` in the window
`lev b - h ≤ t_ab ≤ lev b + 1`, and `b = Σ_{a ∈ C} G a b • a(t_ab)`. -/
structure IsPairMatrix {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C D : Finset V)
    (z : V → V → ℤ) (G : V → V → ℝ) : Prop where
  window : ∀ b ∈ D, ∀ a ∈ C, InWindow χ a b (z a b)
  column : ∀ b ∈ D, b = ∑ a ∈ C, G a b • lift χ a (z a b)

/-- `K` with the lift indices `s` is the FORWARD EXPANSION of the rows `C` in the lifts of `D`:
`lev a ≤ s_ab ≤ lev a + h + 1` and `a = Σ_{b ∈ D} K a b • b(s_ab)`. -/
structure IsForward {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C D : Finset V)
    (s : V → V → ℤ) (K : V → V → ℝ) : Prop where
  window : ∀ a ∈ C, ∀ b ∈ D, (levl χ a : ℤ) ≤ time χ b (s a b) ∧
    time χ b (s a b) ≤ (levl χ a : ℤ) + (χ.order : ℤ) + 1
  row : ∀ a ∈ C, a = ∑ b ∈ D, K a b • lift χ b (s a b)

/-- The rotated cluster `RD = {R b : b ∈ D}`. -/
def rotate [DecidableEq V] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (D : Finset V) : Finset V :=
  D.image (Rphi χ)

variable [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem label_mem {C : Finset V} (hC : IsCluster χ C) {a : V} (ha : a ∈ C) : a ∈ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ C).1 hC.1).1 ha

theorem label_compat {C : Finset V} (hC : IsCluster χ C) {a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) : Compat χ a b :=
  ((F16.CpfApi.mem_gammaC_iff χ C).1 hC.1).2 a ha b hb hab

theorem cluster_iff [DecidableEq B] (C : Finset V) :
    IsCluster χ C ↔ CutOrthogonality.IsCluster χ C := F76.OneSheet.isCluster_iff cs χ C

theorem lift_add (x : V) (m n : ℤ) : lift χ (lift χ x m) n = lift χ x (n + m) := by
  classical
  exact CutOrthogonality.L87Inputs.lift_comp χ x m n

theorem lift_neg (x : V) (n : ℤ) : lift χ (-x) n = -lift χ x n := by
  unfold lift
  rw [map_neg, smul_neg]

theorem lift_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ) (x : ι → V) (n : ℤ) :
    lift χ (∑ i ∈ S, g i • x i) n = ∑ i ∈ S, g i • lift χ (x i) n := by
  unfold lift
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_comm]

theorem time_add (x : V) (m n : ℤ) :
    time χ x (m + n) = time χ x m + n * ((χ.order : ℤ) + 2) := by
  unfold time
  ring

/-- Two lifts of one label with times less than a period apart have the same index. -/
theorem index_unique (x : V) {m n : ℤ} (h1 : time χ x m < time χ x n + ((χ.order : ℤ) + 2))
    (h2 : time χ x n < time χ x m + ((χ.order : ℤ) + 2)) : m = n := by
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  unfold time at h1 h2
  have h3 : m * ((χ.order : ℤ) + 2) < (n + 1) * ((χ.order : ℤ) + 2) := by rw [add_mul]; omega
  have h4 : n * ((χ.order : ℤ) + 2) < (m + 1) * ((χ.order : ℤ) + 2) := by rw [add_mul]; omega
  have h5 := lt_of_mul_lt_mul_right h3 hL.le
  have h6 := lt_of_mul_lt_mul_right h4 hL.le
  omega

/-- ROT: the lift of `R b` at time `t` is minus the lift of `b` at time `t + h`. -/
theorem rot_lift (hirr : IsIrreducible M) {b : V} (hb : b ∈ aPos cs) (k : ℤ) :
    ∃ s : ℤ, time χ b s = time χ (Rphi χ b) k + (χ.order : ℤ) ∧
      lift χ (Rphi χ b) k = -lift χ b s := by
  classical
  obtain ⟨v, hl, ht, hv⟩ := CutOrthogonality.prev_rot_lift χ
    (CutOrthogonality.L87Inputs.liftEquivariance_holds χ hirr) ⟨b, hb, 0⟩
  rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr, CutOrthogonality.L87Inputs.lift_time_eq χ hirr] at ht
  rw [CutOrthogonality.L87Inputs.lift_vec_eq, CutOrthogonality.L87Inputs.lift_vec_eq] at hv
  dsimp only at ht hv
  rw [hl] at ht hv
  refine ⟨k - v.index, ?_, ?_⟩
  · have h1 := time_add χ (Rphi χ b) v.index (k - v.index)
    have h2 := time_add χ b 0 (k - v.index)
    rw [add_sub_cancel] at h1
    rw [zero_add] at h2
    rw [h1, h2, ht]
    ring
  · have h1 := lift_add χ (Rphi χ b) v.index (k - v.index)
    have h2 := lift_add χ b 0 (k - v.index)
    rw [sub_add_cancel] at h1
    rw [add_zero] at h2
    rw [← h1, hv, lift_neg, h2]

theorem rotate_cluster [DecidableEq V] (hirr : IsIrreducible M) {D : Finset V} (hD : IsCluster χ D) :
    IsCluster χ (rotate χ D) := by
  classical
  rw [cluster_iff] at hD ⊢
  have hD' := (F16.CpfApi.mem_gammaC_iff χ D).1 hD.1
  refine ⟨(F16.CpfApi.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    exact LFNBTAux.rphi_mem cs χ (hD'.1 hb)
  · intro x hx y hy hxy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
    exact ((F72.Rot.compat_rot cs hirr χ b (hD'.1 hb)).2 b' (hD'.1 hb')).1.1
      (hD'.2 b hb b' hb' (fun h => hxy (h ▸ rfl)))
  · unfold rotate
    rw [Finset.card_image_of_injOn, hD.2]
    intro b hb b' hb' h
    exact LFNBTAux.rphi_inj cs χ (hD'.1 hb) (hD'.1 hb') h

theorem po_pair [DecidableEq B] (hirr : IsIrreducible M) {C : Finset V} (hC : IsCluster χ C) {b₁ b : V}
    (hb₁ : b₁ ∈ aPos cs) (hb : b ∈ aPos cs) (hc : Compat χ b b₁) (z : V → ℤ) (g : V → ℝ)
    (hz : ∀ a ∈ C, InWindow χ a b₁ (z a)) (hg : b₁ = ∑ a ∈ C, g a • lift χ a (z a)) (n : ℤ)
    (h1 : 1 ≤ (levl χ b₁ : ℤ) - time χ b n) (h2 : (levl χ b₁ : ℤ) - time χ b n ≤ (χ.order : ℤ)) :
    CutOrthogonality.Euler χ (lift χ b n)
      (∑ a ∈ C.filter (fun a => time χ a (z a) ≤ time χ b n), g a • lift χ a (z a)) = 0 := by
  have hC' := (cluster_iff χ C).1 hC
  have ht0 : (⟨b₁, hb₁, 0⟩ : CutOrthogonality.Lift χ).time = (levl χ b₁ : ℤ) := by
    rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr]
    unfold time
    ring
  let K : CutOrthogonality.Cut χ := ⟨⟨b₁, hb₁, 0⟩, time χ b n, by rw [ht0]; exact h1, by rw [ht0]; exact h2⟩
  have hidx : ∀ a : C, (CutOrthogonality.rowLift χ C hC' K a).index = z a := by
    intro a
    have hw := CutOrthogonality.rowLift_in_window χ C hC' K a
    have hz' := hz a a.2
    unfold InWindow at hz'
    rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr (CutOrthogonality.rowLift χ C hC' K a)] at hw
    have hK : K.column.time = (levl χ b₁ : ℤ) := ht0
    unfold CutOrthogonality.Cut.start at hw
    rw [hK] at hw
    change (levl χ b₁ : ℤ) - _ ≤ time χ (a : V) _ ∧ time χ (a : V) _ ≤ (levl χ b₁ : ℤ) + 1 at hw
    apply index_unique χ (a : V) <;> omega
  have hvec : ∀ a : C, (CutOrthogonality.rowLift χ C hC' K a).vec = lift χ (a : V) (z a) := by
    intro a
    rw [CutOrthogonality.L87Inputs.lift_vec_eq, hidx a]
    rfl
  have htime : ∀ a : C, (CutOrthogonality.rowLift χ C hC' K a).time = time χ (a : V) (z a) := by
    intro a
    rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr, hidx a]
    rfl
  have hex : CutOrthogonality.LabelExpansion χ C hC' g K := by
    unfold CutOrthogonality.LabelExpansion
    simp only [hvec]
    rw [Finset.sum_attach C (fun a => g a • lift χ a (z a)), ← hg]
    exact LFNBTAux.lift_zero χ b₁
  have hzt : (⟨b, hb, n⟩ : CutOrthogonality.Lift χ).time = K.time :=
    CutOrthogonality.L87Inputs.lift_time_eq χ hirr _
  have h := ((CutOrthogonality.po_every_gap χ hirr K ⟨b, hb, n⟩ C hC' g hex hzt).2.2 hc).1
  have hcut : CutOrthogonality.labelCut χ C hC' g K =
      ∑ a ∈ C.filter (fun a => time χ a (z a) ≤ time χ b n), g a • lift χ a (z a) := by
    unfold CutOrthogonality.labelCut
    simp only [hvec, htime]
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_attach C
      (fun a => if time χ a (z a) ≤ time χ b n then g a • lift χ a (z a) else 0)
  rw [hcut] at h
  exact h

/-- GR, THE GRADED SWAP.  For lifts `b(n)` and `b₁(m)` of labels of `D` (indices `n`, `m`), the sum
over the lifts `x` of the labels of `C` of (coefficient of `b(n)` in the forward expansion of `x`) times
(coefficient of `x` in the backward expansion of `b₁(m)`) is 1 if the two lifts are the same, else 0. -/
theorem graded_swap [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ} (hG : IsPairMatrix χ C D z G)
    {s : V → V → ℤ} {K : V → V → ℝ} (hK : IsForward χ C D s K) :
    ∀ b ∈ D, ∀ b₁ ∈ D, ∀ n m : ℤ,
      ∑ a ∈ C, (if s a b + (z a b₁ + m) = n then K a b * G a b₁ else 0) =
        if b = b₁ ∧ n = m then 1 else 0 := by
  classical
  intro b hb b₁ hb₁ n m
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hb₁' := label_mem χ hD hb₁
  have hchron := CutOrthogonality.L87Inputs.chronologicalEuler_holds χ hirr
  have hlast : ∀ a ∈ C, time χ a (z a b₁) = (levl χ b₁ : ℤ) + 1 → G a b₁ = 0 := by
    intro a ha h
    refine (LFNBTAux.bt B W M cs χ hirr C D hC hD b₁ hb₁ (fun a => z a b₁)
      (fun a ha => hG.window b₁ hb₁ a ha) (fun a => G a b₁) (hG.column b₁ hb₁) a ha).1 ?_
    unfold elapsed
    omega
  have key := GradedSwap.graded_inverse (CutOrthogonality.Euler χ) C D ((χ.order : ℤ) + 2) hL
    (fun a => time χ a (z a b₁)) (fun b => (levl χ b : ℤ)) (fun a => lift χ a (z a b₁))
    (fun b n => lift χ b n) b₁ hb₁ (fun a => G a b₁) K (fun a b => s a b + z a b₁) (1 / 2)
    (by norm_num)
    (fun a ha => by
      refine (congrArg (fun u => lift χ u (z a b₁)) (hK.row a ha)).trans ?_
      rw [lift_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [lift_add, add_comm (z a b₁)])
    (fun a ha b' hb' => by
      have h1 := hK.window a ha b' hb'
      unfold time at h1 ⊢
      rw [add_mul]
      constructor <;> omega)
    (fun b' hb' n' => CutOrthogonality.lift_euler_self χ hirr ⟨b', label_mem χ hD hb', n'⟩)
    (fun b' hb' b'' hb'' hne n' n'' h1 h2 => by
      have h := hchron ⟨b', label_mem χ hD hb', n'⟩ ⟨b'', label_mem χ hD hb'', n''⟩ hne
      rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr,
        CutOrthogonality.L87Inputs.lift_time_eq χ hirr] at h
      unfold time CutOrthogonality.period at h
      exact (h (by dsimp only; omega) (by dsimp only; omega)).2.1 (label_compat χ hD hb' hb'' hne))
    ((levl χ b₁ : ℤ) - (χ.order : ℤ))
    (fun a ha => (hG.window b₁ hb₁ a ha).1) (by omega)
    (fun b' hb' n' h => by
      by_cases hlow : (levl χ b₁ : ℤ) - (χ.order : ℤ) ≤ time χ b' n'
      · have hne : b' ≠ b₁ := by
          rintro rfl
          have h0 : time χ b' 0 = (levl χ b' : ℤ) := by unfold time; ring
          have : n' = 0 := by
            apply index_unique χ b' <;> rw [h0] <;> unfold time at hlow ⊢ <;> omega
          subst this
          omega
        exact po_pair χ hirr hC hb₁' (label_mem χ hD hb') (label_compat χ hD hb' hb₁ hne)
          (fun a => z a b₁) (fun a => G a b₁) (fun a ha => hG.window b₁ hb₁ a ha)
          (hG.column b₁ hb₁) n' (by unfold time; omega) (by omega)
      · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty, map_zero]
        intro a ha h3
        have h4 := (hG.window b₁ hb₁ a ha).1
        unfold time at hlow h3 h4
        omega)
    (fun t ht => by
      rw [LFNBTAux.lift_zero, Finset.sum_filter]
      conv_rhs => rw [hG.column b₁ hb₁]
      refine Finset.sum_congr rfl fun a ha => ?_
      split_ifs with h
      · rfl
      · have h3 := (hG.window b₁ hb₁ a ha).2
        rw [hlast a ha (by omega), zero_smul])
  have h := key b hb (n - m)
  unfold GradedSwap.coef at h
  have e1 : ∀ a, (s a b + (z a b₁ + m) = n) = (s a b + z a b₁ = n - m) := by
    intro a
    apply propext
    constructor <;> intro h <;> omega
  simp only [e1]
  rw [h]
  simp only [sub_eq_zero]

/-- The pair matrix of `(RD, C)` is minus the forward expansion of `C` in the lifts of `D`. -/
theorem forward_of_rotated [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V}
    (hD : IsCluster χ D) {z' : V → V → ℤ} {G' : V → V → ℝ}
    (hG' : IsPairMatrix χ (rotate χ D) C z' G') :
    ∃ s : V → V → ℤ, (∀ a ∈ C, ∀ b ∈ D,
        time χ b (s a b) = time χ (Rphi χ b) (z' (Rphi χ b) a) + (χ.order : ℤ)) ∧
      IsForward χ C D s (fun a b => -G' (Rphi χ b) a) := by
  classical
  have hex : ∀ a b, ∃ s : ℤ, b ∈ D → time χ b s = time χ (Rphi χ b) (z' (Rphi χ b) a) + (χ.order : ℤ) ∧
      lift χ (Rphi χ b) (z' (Rphi χ b) a) = -lift χ b s := by
    intro a b
    by_cases hb : b ∈ D
    · obtain ⟨s, h⟩ := rot_lift χ hirr (label_mem χ hD hb) (z' (Rphi χ b) a)
      exact ⟨s, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose s hs using hex
  refine ⟨s, fun a _ b hb => (hs a b hb).1, ⟨fun a ha b hb => ?_, fun a ha => ?_⟩⟩
  · have h1 := hG'.window a ha (Rphi χ b) (Finset.mem_image_of_mem _ hb)
    have h2 := (hs a b hb).1
    unfold InWindow at h1
    omega
  · conv_lhs => rw [hG'.column a ha]
    unfold rotate
    rw [Finset.sum_image fun b hb b' hb' h =>
      LFNBTAux.rphi_inj cs χ (label_mem χ hD hb) (label_mem χ hD hb') h]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [(hs a b hb).2, smul_neg, neg_smul]

/-- Every ordered pair of clusters has a pair matrix. -/
theorem pairMatrix_exists (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) : ∃ z G, IsPairMatrix χ C D z G := by
  classical
  have hC' := (cluster_iff χ C).1 hC
  have hh : 1 ≤ (χ.order : ℤ) := by
    have : 0 < orderOf (χ.prod true * χ.prod false) := orderOf_pos _
    exact_mod_cast this
  have hcol : ∀ b, ∃ (z : V → ℤ) (g : V → ℝ), b ∈ D →
      (∀ a ∈ C, InWindow χ a b (z a)) ∧ b = ∑ a ∈ C, g a • lift χ a (z a) := by
    intro b
    by_cases hb : b ∈ D
    swap
    · exact ⟨0, 0, fun h => absurd h hb⟩
    have hb' := label_mem χ hD hb
    have ht0 : (⟨b, hb', 0⟩ : CutOrthogonality.Lift χ).time = (levl χ b : ℤ) := by
      rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr]
      unfold time
      ring
    let K : CutOrthogonality.Cut χ := ⟨⟨b, hb', 0⟩, (levl χ b : ℤ) - 1, by rw [ht0]; omega,
      by rw [ht0]; omega⟩
    obtain ⟨g, hg⟩ := CutOrthogonality.exists_label_expansion χ hirr C hC' K
    let z : V → ℤ := fun a => if h : a ∈ C then (CutOrthogonality.rowLift χ C hC' K ⟨a, h⟩).index else 0
    have hz : ∀ a : C, z a = (CutOrthogonality.rowLift χ C hC' K a).index := fun a => dif_pos a.2
    refine ⟨z, g, fun _ => ⟨fun a ha => ?_, ?_⟩⟩
    · have hw := CutOrthogonality.rowLift_in_window χ C hC' K ⟨a, ha⟩
      rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr
        (CutOrthogonality.rowLift χ C hC' K ⟨a, ha⟩), ← hz ⟨a, ha⟩] at hw
      have hK : K.column.time = (levl χ b : ℤ) := ht0
      unfold CutOrthogonality.Cut.start at hw
      rw [hK] at hw
      exact hw
    · unfold CutOrthogonality.LabelExpansion at hg
      rw [← Finset.sum_attach C (fun a => g a • lift χ a (z a))]
      have h0 : K.column.vec = b := LFNBTAux.lift_zero χ b
      rw [h0] at hg
      conv_lhs => rw [hg]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [CutOrthogonality.L87Inputs.lift_vec_eq, hz a]
      rfl
  choose z g h using hcol
  exact ⟨fun a b => z b a, fun a b => g b a, ⟨fun b hb => (h b hb).1, fun b hb => (h b hb).2⟩⟩

end L87Swap

noncomputable section

set_option linter.unusedSectionVars false
