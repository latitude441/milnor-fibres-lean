/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step19.Glue

@[expose] public section

/-!
# A root whose support has no edge is simple up to the sign

HAND PROOF. Let `β` be a positive root such that no two elements of its support are joined in the
Coxeter graph, and let `β_j ≠ 0`. The simple roots in the support are orthogonal, so `B(α_j, β) =
β_j`. The root `s_j β` has the coordinate `β_j - 2β_j < 0` at `j` and the coordinates of `β`
elsewhere. A root with a negative coordinate has no positive coordinate, so `β` has the support
`{j}`. A root that is a positive multiple of `α_j` is `α_j`. For a root with all coordinates `≤ 0`
use `-β`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F19

namespace Supp

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem neg_mem_positiveRoots_of_nonpos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnp : ∀ i, β i ≤ 0) : -β ∈ positiveRoots cs := by
  refine ⟨(Glue.neg_mem_roots_iff cs β).mpr hβ, ?_⟩
  intro i
  rw [Finsupp.neg_apply]
  linarith [hnp i]

/-- If the support of `β` is pairwise non-adjacent in the Coxeter graph, then `B(α_j, β) = β_j` for every `j` in
the support (the other Gram entries `B(α_k, α_j)`, `k ≠ j` in the support, vanish). -/
theorem form_simpleRoot_eq_apply_of_indep {β : B →₀ ℝ} {j : B} (hj : β j ≠ 0)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot j) β = β j := by
  rw [Glue.geometricForm_comm, Glue.form_eq_sum, Finset.sum_eq_single j]
  · rw [Glue.geometricForm_simpleRoot_self, mul_one]
  · intro k hk hkj
    rw [Glue.geometricForm_simpleRoot_of_not_adj hkj
      (hind k j (Finsupp.mem_support_iff.mp hk) hj), mul_zero]
  · intro hj'
    exact absurd (Finsupp.mem_support_iff.mpr hj) hj'

/-- SUPP-C for positive roots, for EVERY Coxeter system: a positive root `β` whose support is pairwise
non-adjacent is simple. For `j` in the support, `σ(s_j) β` has `j`-coordinate `β_j - 2 B(α_j, β) = -β_j < 0`
and keeps the other coordinates of `β`; it is a root, so by the dichotomy all its coordinates are `≤ 0`, and the
coordinates of `β` off `j` vanish. -/
theorem supp_c_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    ∃ k, β = simpleRoot k := by
  obtain ⟨hroot, hnn⟩ := (Glue.mem_positiveRoots_iff cs β).mp hβ
  have hne0 : β ≠ 0 := Glue.root_ne_zero cs hroot
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (by ext a; simp [h a])
  have hjpos : 0 < β j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
  have hγroot : CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ roots cs :=
    Glue.geometricRepresentation_mem_roots cs _ hroot
  have hγj : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j = -β j := by
    rw [Glue.simple_apply_apply_self, form_simpleRoot_eq_apply_of_indep hj hind]
    ring
  have hγneg : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j < 0 := by
    rw [hγj]
    linarith
  have hneg : -CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs :=
    Glue.neg_mem_positiveRoots_of_neg cs hγroot hγneg
  refine ⟨j, Glue.eq_simpleRoot_of_support cs hroot hnn j ?_⟩
  intro l hl
  have h1 : 0 ≤ (-CoxeterSystem.geometricRepresentation cs (cs.simple j) β) l :=
    ((Glue.mem_positiveRoots_iff cs _).mp hneg).2 l
  rw [Finsupp.neg_apply, Glue.simple_apply_apply_of_ne cs j β hl] at h1
  linarith [hnn l]

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem positiveRoots_finite [Finite W] (cs : CoxeterSystem M W) : (positiveRoots cs).Finite := by
  have := Glue.finite_index cs
  refine (Set.finite_range (fun x : W × B =>
    CoxeterSystem.geometricRepresentation cs x.1 (simpleRoot x.2))).subset ?_
  rintro β ⟨⟨w, i, rfl⟩, -⟩
  exact ⟨(w, i), rfl⟩

theorem supp_c (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  intro β hβ hind
  rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · obtain ⟨k, hk⟩ := supp_c_pos cs ((Glue.mem_positiveRoots_iff cs β).mpr ⟨hβ, hnn⟩) hind
    exact ⟨k, Or.inl hk⟩
  · have hind' : ∀ i j, (-β) i ≠ 0 → (-β) j ≠ 0 → ¬ (coxeterGraph M).Adj i j := by
      intro i j hi hj
      rw [Finsupp.neg_apply, neg_ne_zero] at hi hj
      exact hind i j hi hj
    obtain ⟨k, hk⟩ := supp_c_pos cs (neg_mem_positiveRoots_of_nonpos cs hβ hnp) hind'
    refine ⟨k, Or.inr ?_⟩
    rw [← hk, neg_neg]

end Exports

end Supp

end F19
