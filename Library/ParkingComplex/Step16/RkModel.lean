/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorBase.RootSystem.FormB

@[expose] public section

/-!
# The case of one simple reflection

HAND PROOF. Let `W` have one simple reflection `s` with the simple root `α`. By induction on words
each element of `W` is `1` or `s`. The representation has dimension one, and `s` acts as `-1`,
because `B(α, α) = 1`. So each root is `α` or `-α`. The vector `α` has the coordinate `1` and `-α`
has the coordinate `-1`, so `α` is the only positive root and the almost positive roots are `α` and
`-α` (`mem_aPos_iff`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F16

namespace RkModel

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `|B| = 1`: every index is `i`. -/
theorem uniq_of_card [Fintype B] (hB : Fintype.card B = 1) (i : B) : ∀ j : B, j = i := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hB
  intro j
  rw [hx j, hx i]

/-- `W = {1, s}`. -/
theorem elems_of_uniq (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i) (u : W) :
    u = 1 ∨ u = cs.simple i := by
  induction u using cs.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w j ih =>
    rw [hu j]
    rcases ih with rfl | rfl
    · right
      exact mul_one _
    · left
      exact cs.simple_mul_simple_self i

/-- Every vector is a multiple of `α`. -/
theorem eq_smul_simpleRoot (i : B) (hu : ∀ j : B, j = i) (v : B →₀ ℝ) : v = (v i) • simpleRoot i := by
  ext j
  rw [hu j, Finsupp.smul_apply, Glue.simpleRoot_apply_self, smul_eq_mul, mul_one]

/-- `σ(s) = -id`. -/
theorem rep_simple_neg (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v = -v := by
  have hB : CoxeterMatrix.geometricForm M (simpleRoot i) v = v i := by
    conv_lhs => rw [eq_smul_simpleRoot i hu v]
    rw [map_smul, Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
  rw [Glue.geometricRepresentation_simple_apply, hB]
  ext j
  rw [hu j]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.neg_apply, Glue.simpleRoot_apply_self,
    smul_eq_mul]
  ring

/-- `α ≠ -α`. -/
theorem simpleRoot_ne_neg (i : B) : simpleRoot i ≠ -simpleRoot i := by
  intro h
  have h0 := congrArg (fun f : B →₀ ℝ => f i) h
  simp only [Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h0
  norm_num at h0

theorem bic_prod_eq' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (s : Finset B)
    (hs : Finset.univ.filter (fun i => χ.colour i = b) = s) (comm) :
    χ.prod b = s.noncommProd cs.simple comm := by
  unfold Bicolouring.prod
  exact Finset.noncommProd_congr hs (fun _ _ => rfl) _

/-- Every root `σ(w) α_j` is `α` or `-α`. -/
theorem root_eq (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i) (w : W) (j : B) :
    CoxeterSystem.geometricRepresentation cs w (simpleRoot j) = simpleRoot i ∨
      CoxeterSystem.geometricRepresentation cs w (simpleRoot j) = -simpleRoot i := by
  rw [hu j]
  rcases elems_of_uniq cs i hu w with rfl | rfl
  · left
    exact Glue.geometricRepresentation_one_apply cs _
  · right
    exact rep_simple_neg cs i hu _

/-- `α` is nonnegative. -/
theorem nonneg_simpleRoot (i : B) (hu : ∀ j : B, j = i) : IsNonneg (simpleRoot i : B →₀ ℝ) := by
  unfold IsNonneg
  intro j
  rw [hu j, Glue.simpleRoot_apply_self]
  norm_num

/-- `-α` is not nonnegative. -/
theorem not_nonneg_neg (i : B) : ¬ IsNonneg (-simpleRoot i : B →₀ ℝ) := by
  unfold IsNonneg
  intro h
  have h0 := h i
  rw [Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h0
  norm_num at h0

/-- (1) `Φ_{≥-1} = {α, -α}`. -/
theorem mem_aPos_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i)
    (a : B →₀ ℝ) : a ∈ aPos cs ↔ a = simpleRoot i ∨ a = -simpleRoot i := by
  unfold aPos
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨p, hp⟩, hnn⟩ | ⟨j, hj⟩)
    · rcases root_eq cs i hu p.1 p.2 with h | h
      · left
        rw [← hp, h]
      · exfalso
        rw [← hp, h] at hnn
        exact not_nonneg_neg i hnn
    · right
      rw [← hj, hu j]
  · rintro (rfl | rfl)
    · left
      exact ⟨⟨(1, i), Glue.geometricRepresentation_one_apply cs _⟩, nonneg_simpleRoot i hu⟩
    · right
      exact ⟨i, rfl⟩

end Internal

end RkModel

end F16
