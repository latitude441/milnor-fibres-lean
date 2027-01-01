/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.LptLinearIndependentOfFace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The support formula for `β_a`

HAND PROOF. The labels are the almost positive roots, and they lie in the levels `0, …, h+1`. The claim (`UNIT_SUP1`): `β_a(l_b) = (l_a, l_b) + max(0, -(c a, l_b))` if `a` is not terminal, where `c` is the product of the reflections of the white nodes, and `β_a(l_b) = (l_a, l_b)` if `a` is terminal (`a` is in one of the last two levels).
(1) `pairing_sign`. Let `a` be in the level `q < h` and `b` in the level `p ≤ h+1`. Then `(x_b, a) ≥ 0` if `p ≤ q+1`, and `(x_b, a) ≤ 0` if `q+1 ≤ p`. The proof is by induction on `p + q`. For `p = 0` or `p = 1`, the number `2 (x_b, a)` is one coordinate of the rotated root of `a`, or of `a`, in the basis of the simple roots (`pairing_white`, `pairing_black`). This root is positive, or the
coordinate is `0` because the two nodes have different colours. For `p ≥ 2`, `b` is the rotated root of a label `b₀` in the level `p - 2`, and `(x_b, a) = -(x_a, b₀)`; the claim for the pair `(b₀, a)` has the smaller sum `p + q - 2`.
(2) By definition, `β_a(l_b)` is `(l_{Ra}, l_b)` if the level of `b` is at least the level of `a` plus 2, and `(l_a, l_b)` in the other cases. If `a` is terminal, the first case does not occur. If `a` is not terminal, then `l_{Ra} = l_a - c a` and `(c a, l_b) = (x_b, a)`, and the sign in (1) says which term of the maximum is the right one.

FIDELITY. This is a support file. It states no printed result of the paper.  The statement has the hypothesis that `W` is crystallographic; the proof does not use it.
-/

namespace SUP1

open F1 F16

/-- `a` is a terminal label: `α_i` for a white node `i`, or `-α_i` for a black node `i` (the two branches of `Rphi` that give `-a`). -/
def Terminal {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop :=
  (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ (∃ i, χ.colour i = true ∧ a = -simpleRoot i)

open Classical in
/-- The support formula: `β_a(l_b) = (l_a, l_b) + max(0, -(c_white a, l_b))` for `a` not terminal, `β_a(l_b) = (l_a, l_b)` for `a`
terminal, for every finite irreducible crystallographic Coxeter system, every colouring, all labels `a`, `b` of `Φ_{≥-1}`. -/
def UNIT_SUP1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs), ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
      P6V.beta χ a b =
        F16.CoxeterMatrix.geometricForm M (P6V.lpt χ a) (P6V.lpt χ b) +
          (if Terminal χ a then 0
           else max 0 (-(F16.CoxeterMatrix.geometricForm M
                (CoxeterSystem.geometricRepresentation cs (χ.prod false) a) (P6V.lpt χ b))))

end SUP1

namespace HXSUP1Aux

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "κ" => (χ.prod true * χ.prod false)

local notation "G" => F16.CoxeterMatrix.geometricForm M

private theorem pairing_white {i : B} (hi : χ.colour i = false) (a : B →₀ ℝ) :
    G (xv χ (-simpleRoot i)) a = (ρ κ a) i / 2 := by
  rw [F44.Orth.xv_neg cs χ, LinearMap.BilinForm.neg_left,
    ← F48.XApi.geometricForm_cox_xv cs χ (simpleRoot i) a,
    ← F44.Orth.xv_cox cs χ a, (F44.form_xv cs χ (ρ κ a)).1 i hi]

private theorem pairing_black {j : B} (hj : χ.colour j = true) (a : B →₀ ℝ) :
    G (xv χ (simpleRoot j)) a = a j / 2 := by
  have h := F48.EdgeAux.cox_inv_apply_black_eq_form_xv cs χ hj (ρ κ a)
  rw [Glue.geometricRepresentation_inv_apply_apply, F44.Orth.xv_cox,
    F48.XApi.geometricForm_cox_xv] at h
  linarith

omit [Fintype B] [Finite W] in
private theorem neg_simple_coord {i j : B} (h : χ.colour i ≠ χ.colour j) :
    (-simpleRoot i : B →₀ ℝ) j = 0 := by
  classical
  have hij : i ≠ j := fun he => h (congrArg χ.colour he)
  simp [simpleRoot, hij]

/-- Swapping the arguments and lowering the column by two negates the pairing. -/
theorem pairing_sign (hirr : IsIrreducible M) {p q : ℕ} {a b : B →₀ ℝ}
    (ha : a ∈ lev χ q) (hb : b ∈ lev χ p) (hq : q < χ.order) (hp : p ≤ χ.order + 1) :
    (p ≤ q + 1 → 0 ≤ G (xv χ b) a) ∧ (q + 1 ≤ p → G (xv χ b) a ≤ 0) := by
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  suffices aux : ∀ (n p q : ℕ) (a b : B →₀ ℝ), p + q = n →
      a ∈ lev χ q → b ∈ lev χ p → q < χ.order → p ≤ χ.order + 1 →
      (p ≤ q + 1 → 0 ≤ G (xv χ b) a) ∧ (q + 1 ≤ p → G (xv χ b) a ≤ 0) from
    aux (p + q) p q a b rfl ha hb hq hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q a b hsize ha hb hq hp
    rcases p with _ | _ | p
    · obtain ⟨i, hi, rfl⟩ := (F44.Bridge.mem_lev_zero χ b).mp hb
      rw [pairing_white hi]
      refine ⟨fun _ => div_nonneg ?_ (by norm_num), fun h => by omega⟩
      have hrot : ρ κ a ∈ lev χ (q + 2) :=
        (F48.Levels.mem_lev_add_two_iff cs χ hlevels (by omega) _).mpr ⟨a, ha, rfl⟩
      by_cases h : q + 2 ≤ χ.order
      · exact (F72.Lev.lev_pos cs hirr χ hrot (by omega) h).2 i
      · have he : q + 2 = χ.order + 1 := by omega
        rw [he, (F44.top_levels cs χ hlevels).2] at hrot
        obtain ⟨j, hj, heq⟩ := hrot
        rw [heq, neg_simple_coord (χ := χ) (show χ.colour j ≠ χ.colour i by simp [hj, hi])]
    · obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_one χ b).mp hb
      rw [pairing_black hj]
      by_cases h : q = 0
      · subst q
        obtain ⟨i, hi, rfl⟩ := (F44.Bridge.mem_lev_zero χ a).mp ha
        simp [neg_simple_coord (χ := χ) (show χ.colour i ≠ χ.colour j by simp [hi, hj])]
      · exact ⟨fun _ => div_nonneg ((F72.Lev.lev_pos cs hirr χ ha (by omega) (by omega)).2 j)
          (by norm_num), fun he => by omega⟩
    · obtain ⟨b₀, hb₀, rfl⟩ :=
        (F48.Levels.mem_lev_add_two_iff cs χ hlevels (i := p) (by omega) b).mp hb
      obtain ⟨hnonneg, hnonpos⟩ := ih (q + p) (by omega) q p b₀ a rfl hb₀ ha (by omega) (by omega)
      rw [F44.Orth.xv_cox cs χ, Glue.geometricForm_comm (ρ κ (xv χ b₀)) a,
        F48.XApi.geometricForm_cox_xv cs χ]
      exact ⟨fun h => neg_nonneg.mpr (hnonpos (by omega)),
        fun h => neg_nonpos.mpr (hnonneg (by omega))⟩

end HXSUP1Aux

theorem SUP1.unitProof_SUP1 : SUP1.UNIT_SUP1 := by
  classical
  intro B W _ _ M _ _ cs hirr _ χ a ha b hb
  let hlevels := F72.Rot.levelsL1_of cs hirr χ
  have column_data (d : B →₀ ℝ) (hd : d ∈ F16.aPos cs) :
      P6V.col χ d ≤ χ.order + 1 ∧ d ∈ F16.lev χ (P6V.col χ d) := by
    obtain ⟨k, ⟨hk, hdk⟩, _⟩ := hlevels.2.1 d hd
    exact ⟨(Nat.sInf_le (s := {j : ℕ | d ∈ F16.lev χ j}) hdk).trans hk,
      Nat.sInf_mem (s := {j : ℕ | d ∈ F16.lev χ j}) ⟨k, hdk⟩⟩
  obtain ⟨hA, hlevA⟩ := column_data a ha
  obtain ⟨hB, hlevB⟩ := column_data b hb
  have hterm : SUP1.Terminal χ a ↔ χ.order ≤ P6V.col χ a := by
    obtain ⟨hwhite, hblack⟩ := F44.top_levels cs χ hlevels
    constructor
    · rintro (hw | hk)
      · have hm : a ∈ F16.lev χ χ.order := by rwa [hwhite]
        exact (F72.Lev.lev_unique cs hirr χ hm hlevA (Nat.le_succ _) hA).le
      · have hm : a ∈ F16.lev χ (χ.order + 1) := by rwa [hblack]
        have he := F72.Lev.lev_unique cs hirr χ hm hlevA le_rfl hA
        omega
    · intro h
      rcases (show P6V.col χ a = χ.order ∨ P6V.col χ a = χ.order + 1 by omega) with he | he
      · exact Or.inl (by rwa [he, hwhite] at hlevA)
      · exact Or.inr (by rwa [he, hblack] at hlevA)
  by_cases ht : SUP1.Terminal χ a
  · have h := hterm.mp ht
    have hnear : ¬ P6V.col χ a + 2 ≤ P6V.col χ b := by omega
    simp only [P6V.beta, ite_eq_right hnear, ite_eq_left ht, add_zero]
  have hlt : P6V.col χ a < χ.order := Nat.lt_of_not_ge (fun h => ht (hterm.mpr h))
  have hpair : F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) (P6V.lpt χ b) =
      F16.CoxeterMatrix.geometricForm M (F16.xv χ b) a :=
    (F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) a (F16.xv χ b)).trans
      (F16.Glue.geometricForm_comm a (F16.xv χ b))
  have hsign := HXSUP1Aux.pairing_sign hirr hlevA hlevB hlt hB
  by_cases hfar : P6V.col χ a + 2 ≤ P6V.col χ b
  · have hs := hsign.2 (by omega)
    have hr : P6V.lpt χ (F16.Rphi χ a) = P6V.lpt χ a -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a := by
      have hdiff := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false))
        (F44.Bridge.xv_sub cs χ a)
      rw [map_sub] at hdiff
      simp only [P6V.lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ hlevels (by omega) hlevA, F44.Orth.xv_cox]
      rw [← hdiff]
      abel
    rw [P6V.beta, ite_eq_left hfar, ite_eq_right ht, hr, map_sub, LinearMap.sub_apply,
      hpair, max_eq_right (neg_nonneg.mpr hs), sub_eq_add_neg]
  · have hs := hsign.1 (by omega)
    simp only [P6V.beta, ite_eq_right hfar, ite_eq_right ht, hpair, max_eq_left (neg_nonpos.mpr hs), add_zero]
