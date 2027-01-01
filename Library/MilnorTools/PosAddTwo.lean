/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LevNegWhite

@[expose] public section

/-!
# Each lift of a label is a position

HAND PROOF of `unitProof_LFT`. The theorem says that each lift of a label, at an integer time `t`, is the root `β(i, t)` of one and only one node `i` of the colour of `t`.
1. `β(i, t)` is a power of the Coxeter element `c` applied to a simple root up to the sign, and `c β(i, t) = β(i, t + 2)` (`beta_succ`).
2. `s1`, `s1'`. Let `R` be the rotation of the labels. A lift of `R b` at the time `t + 2` is `c` applied to a lift of `b` at the time `t`, and the converse holds. There are two cases, for the level of `b` below `h` or not.
3. `base`. A lift at the time 0 or 1 has the level 0 or 1. These labels are `-α_j` for the white nodes and `α_j` for the black nodes, so the statement holds.
4. `R` is a bijection of the labels. So by step 2 the statement goes from `t` to `t + 2` and back, and thus holds for all integers `t`.
5. For the uniqueness, two nodes with the same `β` at one time have the same colour. The action is injective and different simple roots are different vectors, so the nodes are equal.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace LFT

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A position `(i, t)`: a node `i` and an integer time `t`, `t` even if `i` is white (colour `false`) and odd if `i`
is black (colour `true`; black = colour `true` as in `LFNBT.cox`). -/
def IsPosition [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) (t : ℤ) : Prop :=
  (χ.colour i = false ∧ Even t) ∨ (χ.colour i = true ∧ Odd t)

/-- `β(i, t) := c^k(-α_i)` for `i` white and `t = 2k`, `c^k(α_i)` for `i` black and `t = 2k + 1`; here `c = LFNBT.cox χ`
(`c = c_b c_w`) acting through the geometric representation.  At a position the divisions are exact:
`k = t / 2` (white, `t` even) and `k = (t - 1) / 2` (black, `t` odd). -/
noncomputable def beta [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) (t : ℤ) : B →₀ ℝ :=
  if χ.colour i = true then
    CoxeterSystem.geometricRepresentation cs (LFNBT.cox χ ^ ((t - 1) / 2)) (simpleRoot i)
  else
    CoxeterSystem.geometricRepresentation cs (LFNBT.cox χ ^ (t / 2)) (-simpleRoot i)

def UNIT_LFT : Prop :=
  ∀ (B W : Type) [Group W] (M : CoxeterMatrix B) [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), IsIrreducible M →
    ∀ a ∈ aPos cs, ∀ z : ℤ,
      ∃! i : B, IsPosition χ i (LFNBT.time χ a z) ∧
        LFNBT.lift χ a z = beta χ i (LFNBT.time χ a z)

end LFT

namespace HXLFTAux

open F16 LFNBT LFNBTAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(w)` is injective. -/
theorem sig_inj (cs : CoxeterSystem M W) (w : W) {u v : B →₀ ℝ}
    (h : CoxeterSystem.geometricRepresentation cs w u = CoxeterSystem.geometricRepresentation cs w v) :
    u = v := by
  have h2 := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
  rwa [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply,
    inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply,
    F16.Glue.geometricRepresentation_one_apply] at h2

/-- Positions are periodic of period 2 in time. -/
theorem pos_add_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) (t : ℤ) :
    LFT.IsPosition χ i (t + 2) ↔ LFT.IsPosition χ i t := by
  unfold LFT.IsPosition
  rw [Int.even_iff, Int.even_iff, Int.odd_iff, Int.odd_iff]
  have : (t + 2) % 2 = t % 2 := by omega
  rw [this]

/-- `c β(i, t) = β(i, t + 2)`. -/
theorem beta_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) (t : ℤ) :
    CoxeterSystem.geometricRepresentation cs (cox χ) (LFT.beta χ i t) = LFT.beta χ i (t + 2) := by
  unfold LFT.beta
  have h1 : (t + 2 - 1) / 2 = (t - 1) / 2 + 1 := by omega
  have h2 : (t + 2) / 2 = t / 2 + 1 := by omega
  split_ifs
  · rw [h1, zpow_add_one, cox_comm, F16.Glue.geometricRepresentation_mul_apply]
  · rw [h2, zpow_add_one, cox_comm, F16.Glue.geometricRepresentation_mul_apply]

/-- S1 (R is `c` along lifts), forward: for a label `b` and an index `z` there is an index `z'` of `R b` whose time is
the time of `b` plus 2 and whose lift is `c` applied to the lift of `b`. -/
theorem s1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hL : F44.LevelsL1 χ)
    {b : B →₀ ℝ} (hb : b ∈ aPos cs) (z : ℤ) :
    ∃ z' : ℤ, time χ (Rphi χ b) z' = time χ b z + 2 ∧
      lift χ (Rphi χ b) z' = CoxeterSystem.geometricRepresentation cs (cox χ) (lift χ b z) := by
  by_cases hlt : levl χ b < χ.order
  · obtain ⟨hR, hlev⟩ := low χ hL hb hlt
    refine ⟨z, ?_, ?_⟩
    · unfold time
      rw [hlev]
      push_cast
      ring
    · rw [hR, lift_cox]
  · obtain ⟨hR, hlev⟩ := high χ hL hb hlt
    refine ⟨z + 1, ?_, ?_⟩
    · unfold time
      have h3 : ((levl χ (Rphi χ b) : ℕ) : ℤ) + ((χ.order : ℤ) + 2) = (levl χ b : ℤ) + 2 := by
        exact_mod_cast hlev
      linear_combination h3
    · rw [hR, lift_neg_succ]

/-- S1, backward: for a label `b` and an index `z` of `R b` there is an index `z0` of `b` whose time is the time of
`R b` minus 2 and `c` applied to its lift is the lift of `R b`. -/
theorem s1' [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hL : F44.LevelsL1 χ)
    {b : B →₀ ℝ} (hb : b ∈ aPos cs) (z : ℤ) :
    ∃ z0 : ℤ, time χ b z0 + 2 = time χ (Rphi χ b) z ∧
      lift χ (Rphi χ b) z = CoxeterSystem.geometricRepresentation cs (cox χ) (lift χ b z0) := by
  by_cases hlt : levl χ b < χ.order
  · obtain ⟨hR, hlev⟩ := low χ hL hb hlt
    refine ⟨z, ?_, ?_⟩
    · unfold time
      rw [hlev]
      push_cast
      ring
    · rw [hR, lift_cox]
  · obtain ⟨hR, hlev⟩ := high χ hL hb hlt
    refine ⟨z - 1, ?_, ?_⟩
    · unfold time
      have h3 : ((levl χ (Rphi χ b) : ℕ) : ℤ) + ((χ.order : ℤ) + 2) = (levl χ b : ℤ) + 2 := by
        exact_mod_cast hlev
      linear_combination -h3
    · rw [hR]
      have h4 : z = (z - 1) + 1 := by ring
      conv_lhs => rw [h4]
      rw [lift_neg_succ]

/-- The base: lifts at the times 0 and 1 are the labels of levels 0 and 1, `-α_j` (j white) and `α_j` (j black). -/
theorem base [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hL : F44.LevelsL1 χ)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (z : ℤ) (ht : time χ a z = 0 ∨ time χ a z = 1) :
    ∃ i, LFT.IsPosition χ i (time χ a z) ∧ lift χ a z = LFT.beta χ i (time χ a z) := by
  have hk := (kspec χ hL a ha).1
  have hk' : (levl χ a : ℤ) ≤ (χ.order : ℤ) + 1 := by exact_mod_cast hk
  have hk0 : (0 : ℤ) ≤ (levl χ a : ℤ) := by positivity
  have hh0 : (0 : ℤ) ≤ (χ.order : ℤ) := by positivity
  have hz : z = 0 := by
    unfold time at ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h5 : z * ((χ.order : ℤ) + 2) ≤ -((χ.order : ℤ) + 2) := by nlinarith
      rcases ht with h | h <;> linarith
    · have h5 : z * ((χ.order : ℤ) + 2) ≥ ((χ.order : ℤ) + 2) := by nlinarith
      rcases ht with h | h <;> linarith
  subst hz
  have htl : time χ a 0 = (levl χ a : ℤ) := by unfold time; ring
  rw [htl, lift_zero]
  rw [htl] at ht
  rcases ht with h | h
  · have h0 : levl χ a = 0 := by exact_mod_cast h
    obtain ⟨j, hj, rfl⟩ := lev0 χ hL ha h0
    refine ⟨j, Or.inl ⟨hj, ?_⟩, ?_⟩
    · rw [h0]; exact ⟨0, rfl⟩
    · unfold LFT.beta
      rw [if_neg (by rw [hj]; decide), h0]
      norm_num [F16.Glue.geometricRepresentation_one_apply]
  · have h1 : levl χ a = 1 := by exact_mod_cast h
    obtain ⟨j, hj, rfl⟩ := lev1 χ hL ha h1
    refine ⟨j, Or.inr ⟨hj, ?_⟩, ?_⟩
    · rw [h1]; exact ⟨0, rfl⟩
    · unfold LFT.beta
      rw [if_pos hj, h1]
      norm_num [F16.Glue.geometricRepresentation_one_apply]

/-- The statement at one time `t`. -/
def P [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) : Prop :=
  ∀ a ∈ aPos cs, ∀ z : ℤ, time χ a z = t →
    ∃ i, LFT.IsPosition χ i t ∧ lift χ a z = LFT.beta χ i t

theorem up [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hL : F44.LevelsL1 χ)
    (t : ℤ) (h : P χ t) : P χ (t + 2) := by
  intro a ha z hz
  obtain ⟨b, hb, hRb⟩ := (F44.Bridge.rphi_bijOn cs χ).surjOn (Finset.mem_coe.2 ha)
  have hb' : b ∈ aPos cs := Finset.mem_coe.1 hb
  obtain ⟨z0, ht0, hl0⟩ := s1' χ hL hb' z
  rw [hRb] at ht0 hl0
  obtain ⟨i, hi, he⟩ := h b hb' z0 (by linarith)
  refine ⟨i, (pos_add_two χ i t).2 hi, ?_⟩
  rw [hl0, he, beta_succ]

theorem down [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hL : F44.LevelsL1 χ)
    (t : ℤ) (h : P χ (t + 2)) : P χ t := by
  intro a ha z hz
  obtain ⟨z', ht', hl'⟩ := s1 χ hL ha z
  obtain ⟨i, hi, he⟩ := h (Rphi χ a) (rphi_mem cs χ ha) z' (by rw [ht', hz])
  refine ⟨i, (pos_add_two χ i t).1 hi, ?_⟩
  apply sig_inj cs (cox χ)
  rw [← hl', he, beta_succ]

theorem all [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hL : F44.LevelsL1 χ)
    (t : ℤ) : P χ t := by
  have hQ : ∀ n : ℤ, P χ n ∧ P χ (n + 1) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      refine ⟨fun a ha z hz => ?_, fun a ha z hz => ?_⟩
      · obtain ⟨i, hi, he⟩ := base χ hL ha z (Or.inl hz)
        rw [hz] at hi he
        exact ⟨i, hi, he⟩
      · obtain ⟨i, hi, he⟩ := base χ hL ha z (Or.inr (by rw [hz]; ring))
        rw [hz] at hi he
        exact ⟨i, by simpa using hi, by simpa using he⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [e]
      exact up χ hL _ ih.1
    | pred k ih =>
      have e1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      have e2 : -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 := by ring
      refine ⟨down χ hL _ (by rw [e2]; exact ih.2), by rw [e1]; exact ih.1⟩
  exact (hQ t).1

/-- Uniqueness: two positions at one time with the same `β` are the same node. -/
theorem uniq [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B} {t : ℤ}
    (hi : LFT.IsPosition χ i t) (hj : LFT.IsPosition χ j t) (h : LFT.beta χ i t = LFT.beta χ j t) :
    i = j := by
  unfold LFT.IsPosition at hi hj
  unfold LFT.beta at h
  have hne : ∀ t : ℤ, Even t → Odd t → False := fun t he ho => (Int.not_even_iff_odd.2 ho) he
  rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
  · rw [if_neg (by rw [hi1]; decide), if_neg (by rw [hj1]; decide)] at h
    have h' := neg_inj.1 (sig_inj cs _ h)
    exact Finsupp.single_left_injective one_ne_zero h'
  · exact (hne t hi2 hj2).elim
  · exact (hne t hj2 hi2).elim
  · rw [if_pos hi1, if_pos hj1] at h
    have h' := sig_inj cs _ h
    exact Finsupp.single_left_injective one_ne_zero h'

end HXLFTAux

theorem LFT.unitProof_LFT : LFT.UNIT_LFT := by
  intro B W _ M _ _ cs χ hirr a ha z
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  obtain ⟨i, hi, he⟩ := HXLFTAux.all χ hL (LFNBT.time χ a z) a ha z rfl
  exact ⟨i, ⟨hi, he⟩, fun j hj => HXLFTAux.uniq χ hj.1 hi (hj.2.symm.trans he)⟩
