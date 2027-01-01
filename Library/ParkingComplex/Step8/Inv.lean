/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Interfaces
public import Library.MilnorBase.RootSystem.Bridge

@[expose] public section

/-!
# The number of inversion roots is the length

HAND PROOF. An inversion root of `w` is a positive root `β` such that `w⁻¹ β` is negative. The theorem says that there are exactly `ℓ(w)` of them. (1)
The identity has none. (2) A simple reflection `s_i` sends each positive root different from `α_i` to such a root: the root has a positive coordinate
at some `l ≠ i`, this coordinate does not change, and a root has all coordinates of one sign. (3) If `ℓ(s_i w) > ℓ(w)`, then the inversion roots of
`s_i w` are `α_i` and the images under `s_i` of the inversion roots of `w`, and `α_i` is not one of these images. (4) Use induction on the length:
remove a left descent of `w`; the number grows by one in each step. The usual facts on roots and on the sign of `w⁻¹ α_i` are a hypothesis.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F8.Inv

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_inversionRoots_iff (cs : CoxeterSystem M W) (w : W) (β : B →₀ ℝ) :
    β ∈ inversionRoots cs w ↔
      (β ∈ roots cs ∧ IsNonneg β) ∧ IsNonpos (CoxeterSystem.geometricRepresentation cs w⁻¹ β) :=
  Iff.rfl

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  Finsupp.single_eq_of_ne h

theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := by
  intro l
  by_cases h : l = i
  · subst h
    rw [Bridge.simpleRoot_apply_self]
    exact zero_le_one
  · rw [simpleRoot_apply_of_ne h]

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  ⟨Bridge.simpleRoot_mem_roots cs i, isNonneg_simpleRoot i⟩

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have := h i
  rw [Finsupp.neg_apply, Bridge.simpleRoot_apply_self] at this
  linarith

/-- `-cos (π / M i i) = 1` (from `B(α_i, α_i) = 1`). -/
theorem neg_cos_diag (i : B) : -Real.cos (Real.pi / M i i) = 1 := by
  have h := Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i i
  rw [Bridge.geometricForm_simpleRoot_self] at h
  exact h.symm

/-- Step (0): a nonnegative root supported on `{i}` is `α_i`. -/
theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i := by
  have hβeq : β = Finsupp.single i (β i) := by
    ext l
    by_cases h : l = i
    · subst h
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h, hsupp l h]
  have hform : CoxeterMatrix.geometricForm M β β = 1 := by
    obtain ⟨w, j, hw⟩ := hβ
    rw [← hw]
    exact Bridge.geometricForm_root_self cs w j
  rw [hβeq, Bridge.geometricForm_single_single, neg_cos_diag, mul_one] at hform
  have h0 : 0 ≤ β i := hnn i
  have h1 : β i = 1 := by nlinarith
  rw [hβeq, h1]
  rfl

/-- `σ(s_i)` is an involution. -/
theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v := by
  rw [← Bridge.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    Bridge.geometricRepresentation_one_apply]

/-- The coordinates of `σ(s_i) v` away from `i` are those of `v`. -/
theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l := by
  rw [Bridge.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    simpleRoot_apply_of_ne h, smul_eq_mul, mul_zero, sub_zero]

/-- Step (2), third bullet: `σ(s_i)` maps `Φ⁺ \ {α_i}` into `Φ⁺ \ {α_i}`. -/
theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (hT : TitsFacts cs) (i : B)
    {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i := by
  obtain ⟨hroot, hnn⟩ := hβ
  have hex : ∃ l, l ≠ i ∧ β l ≠ 0 := by
    by_contra hcon
    refine hne (eq_simpleRoot_of_support cs hroot hnn i fun l hl => ?_)
    by_contra hl0
    exact hcon ⟨l, hl, hl0⟩
  obtain ⟨l, hli, hl0⟩ := hex
  have hlpos : 0 < β l := lt_of_le_of_ne (hnn l) (Ne.symm hl0)
  have hroot' := Bridge.geometricRepresentation_mem_roots cs (cs.simple i) hroot
  have hcoord : 0 < CoxeterSystem.geometricRepresentation cs (cs.simple i) β l := by
    rw [simple_apply_apply_of_ne cs i β hli]
    exact hlpos
  have hnn' : IsNonneg (CoxeterSystem.geometricRepresentation cs (cs.simple i) β) := by
    rcases (hT.2.2 _ hroot').1 with h | h
    · exact h
    · exact absurd (h l) (not_le.mpr hcoord)
  refine ⟨⟨hroot', hnn'⟩, ?_⟩
  intro heq
  have hβ' : β = -simpleRoot i := by
    have := congrArg (CoxeterSystem.geometricRepresentation cs (cs.simple i)) heq
    rw [simple_apply_simple_apply, Bridge.geometricRepresentation_simple_simpleRoot] at this
    exact this
  rw [hβ'] at hnn
  exact not_isNonneg_neg_simpleRoot i hnn

/-- `(s_i w)⁻¹ = w⁻¹ s_i`. -/
theorem inv_simple_mul (cs : CoxeterSystem M W) (i : B) (w : W) :
    (cs.simple i * w)⁻¹ = w⁻¹ * cs.simple i := by
  rw [mul_inv_rev, cs.inv_simple]

/-- `σ((s_i w)⁻¹) β = σ(w⁻¹)(σ(s_i) β)`. -/
theorem inv_simple_mul_apply (cs : CoxeterSystem M W) (i : B) (w : W) (β : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i * w)⁻¹ β =
      CoxeterSystem.geometricRepresentation cs w⁻¹
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) β) := by
  rw [inv_simple_mul, Bridge.geometricRepresentation_mul_apply]

/-- Step (1): `N(1) = ∅`. -/
theorem inversionRoots_one (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    inversionRoots cs 1 = ∅ := by
  ext β
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hβ
  rw [mem_inversionRoots_iff, inv_one, Bridge.geometricRepresentation_one_apply] at hβ
  obtain ⟨⟨hroot, hnn⟩, hnp⟩ := hβ
  exact (hT.2.2 β hroot).2 ⟨hnn, hnp⟩

/-- Step (2), KEY: if `ℓ w < ℓ (s_i w)` then `N(s_i w) = {α_i} ∪ σ(s_i) N(w)`, a disjoint union. -/
theorem inversionRoots_simple_mul (cs : CoxeterSystem M W) (hT : TitsFacts cs) (w : W) (i : B)
    (hlt : cs.length w < cs.length (cs.simple i * w)) :
    inversionRoots cs (cs.simple i * w) =
        insert (simpleRoot i)
          ((fun β => CoxeterSystem.geometricRepresentation cs (cs.simple i) β) ''
            inversionRoots cs w) ∧
      simpleRoot i ∉
        (fun β => CoxeterSystem.geometricRepresentation cs (cs.simple i) β) ''
          inversionRoots cs w := by
  have hlt' : cs.length w⁻¹ < cs.length (w⁻¹ * cs.simple i) := by
    rw [← inv_simple_mul, cs.length_inv, cs.length_inv]
    exact hlt
  have hpos : IsNonneg (CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i)) :=
    hT.1 w⁻¹ i hlt'
  have hroot : CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i) ∈ roots cs :=
    ⟨w⁻¹, i, rfl⟩
  have hnotnp : ¬ IsNonpos (CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i)) :=
    fun h => (hT.2.2 _ hroot).2 ⟨hpos, h⟩
  have hnotin : simpleRoot i ∉ inversionRoots cs w := fun h => hnotnp h.2
  have hin : simpleRoot i ∈ inversionRoots cs (cs.simple i * w) := by
    refine ⟨simpleRoot_mem_positiveRoots cs i, ?_⟩
    rw [inv_simple_mul_apply, Bridge.geometricRepresentation_simple_simpleRoot, map_neg]
    intro l
    rw [Finsupp.neg_apply]
    exact neg_nonpos.mpr (hpos l)
  have hnotimg : simpleRoot i ∉
      (fun β => CoxeterSystem.geometricRepresentation cs (cs.simple i) β) ''
        inversionRoots cs w := by
    rintro ⟨γ, hγ, hγeq⟩
    have hγne : γ ≠ simpleRoot i := by
      rintro rfl
      exact hnotin hγ
    exact (simple_apply_mem_positiveRoots cs hT i hγ.1 hγne).2 hγeq
  refine ⟨?_, hnotimg⟩
  ext β
  constructor
  · intro hβ
    by_cases hβi : β = simpleRoot i
    · exact Or.inl hβi
    · right
      have hγ := simple_apply_mem_positiveRoots cs hT i hβ.1 hβi
      refine ⟨CoxeterSystem.geometricRepresentation cs (cs.simple i) β, ⟨hγ.1, ?_⟩, ?_⟩
      · have h2 := hβ.2
        rw [inv_simple_mul_apply] at h2
        exact h2
      · exact simple_apply_simple_apply cs i β
  · rintro (hβ | ⟨γ, hγ, rfl⟩)
    · rw [hβ]
      exact hin
    · have hγne : γ ≠ simpleRoot i := by
        rintro rfl
        exact hnotin hγ
      refine ⟨(simple_apply_mem_positiveRoots cs hT i hγ.1 hγne).1, ?_⟩
      rw [inv_simple_mul_apply, simple_apply_simple_apply]
      exact hγ.2

/-- Step (3) in the form of an induction on `n = ℓ w`. -/
theorem inversionRoots_finite_ncard_of_length (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    ∀ n : ℕ, ∀ w : W, cs.length w = n →
      (inversionRoots cs w).Finite ∧ (inversionRoots cs w).ncard = cs.length w := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have hw1 : w = 1 := cs.length_eq_zero_iff.mp hw
    subst hw1
    rw [inversionRoots_one cs hT, cs.length_one]
    exact ⟨Set.finite_empty, Set.ncard_empty _⟩
  | succ n ih =>
    intro w hw
    have hw1 : w ≠ 1 := by
      rintro rfl
      rw [cs.length_one] at hw
      exact Nat.succ_ne_zero n hw.symm
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
    have hl : cs.length (cs.simple i * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp hi
    have hw' : cs.length (cs.simple i * w) = n := by omega
    obtain ⟨hfin, hcard⟩ := ih (cs.simple i * w) hw'
    have hlt : cs.length (cs.simple i * w) < cs.length (cs.simple i * (cs.simple i * w)) := by
      rw [cs.simple_mul_simple_cancel_left]
      omega
    obtain ⟨heq, hnot⟩ := inversionRoots_simple_mul cs hT (cs.simple i * w) i hlt
    rw [cs.simple_mul_simple_cancel_left] at heq
    have hfin' : ((fun β => CoxeterSystem.geometricRepresentation cs (cs.simple i) β) ''
        inversionRoots cs (cs.simple i * w)).Finite := hfin.image _
    rw [heq]
    refine ⟨hfin'.insert _, ?_⟩
    rw [Set.ncard_insert_of_notMem hnot hfin',
      Set.ncard_image_of_injective _ (Bridge.geometricRepresentation_apply_injective cs _), hcard]
    omega

theorem inversionRoots_finite_ncard' (cs : CoxeterSystem M W) (hT : TitsFacts cs) (w : W) :
    (inversionRoots cs w).Finite ∧ (inversionRoots cs w).ncard = cs.length w := by
  exact inversionRoots_finite_ncard_of_length cs hT (cs.length w) w rfl

end F8.Inv
