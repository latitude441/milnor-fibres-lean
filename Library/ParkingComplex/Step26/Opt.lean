/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue

@[expose] public section

/-!
# The number of the roots is `n h`: the count

HAND PROOF. The two alternating words with `h` classes, one for each first colour, are words for the
longest element `w₀`, and both are reduced. So each of them has `ℓ(w₀)` letters. At each of the `h`
steps one of the words has the class of one colour and the other word has the other class, so
together the words have `n h` letters (`length_awList_add`). So `2 ℓ(w₀) = n h`.

`ℓ(w₀)` is the number of the positive roots, because `w₀` sends each positive root to a negative
root. The roots are the positive roots and their negatives, and no root is both; so there are `2
ℓ(w₀) = n h` roots.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

namespace Opt

section Lengths

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The two colour classes partition `B`: `|class e| + |class !e| = n` (`Finset.card_filter_add_card_filter_not`). -/
theorem length_classList_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    (classList χ e).length + (classList χ (!e)).length = Fintype.card B := by
  have key : (classList χ true).length + (classList χ false).length = Fintype.card B := by
    rw [Glue.length_classList, Glue.length_classList, ← Finset.card_univ]
    have hf : (Finset.univ.filter (fun i => χ.colour i = false)) =
        (Finset.univ.filter (fun i => ¬ χ.colour i = true)) :=
      Finset.filter_congr (fun x _ => by simp)
    rw [hf]
    exact Finset.card_filter_add_card_filter_not (fun i => χ.colour i = true)
  cases e
  · show (classList χ false).length + (classList χ true).length = Fintype.card B
    rw [Nat.add_comm]
    exact key
  · exact key

/-- `|awList χ e K| + |awList χ (!e) K| = K n` (induction on `K`; the two colours swap at each step). -/
theorem length_awList_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : ℕ) :
    ∀ e, (awList χ e K).length + (awList χ (!e) K).length = K * Fintype.card B := by
  induction K with
  | zero =>
    intro e
    simp [Glue.awList_zero]
  | succ K ih =>
    intro e
    rw [Glue.awList_succ, Glue.awList_succ, Bool.not_not, List.length_append, List.length_append,
      Nat.add_mul, Nat.one_mul]
    have h1 := ih e
    have h2 := length_classList_add χ e
    omega

end Lengths

section Longest

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- From `hRED`: `|awList χ e h| = ℓ(w₀)` (`Glue.wordProd_awList`, `Glue.altProd_order_eq_longest`). -/
theorem length_awList_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (e : Bool) :
    (awList χ e χ.order).length = cs.length (longest cs Set.univ) := by
  have hw : cs.wordProd (awList χ e χ.order) = longest cs Set.univ := by
    rw [Glue.wordProd_awList]
    cases e
    · exact (Glue.altProd_order_eq_longest cs hirr χ).2
    · exact (Glue.altProd_order_eq_longest cs hirr χ).1
  have h : cs.length (cs.wordProd (awList χ e χ.order)) = (awList χ e χ.order).length := (hRED e).eq
  rw [hw] at h
  exact h.symm

/-- `ℓ(w₀) = |Φ⁺|`: the inversion set of `w₀` is all of `Φ⁺` (`Glue.inversionSet_finite_ncard`, `Glue.longest_inv`,
`Glue.longest_roots_univ`). -/
theorem length_longest_eq_ncard [Finite W] (cs : CoxeterSystem M W) :
    cs.length (longest cs Set.univ) = (positiveRoots cs).ncard := by
  have h := (Glue.inversionSet_finite_ncard cs (longest cs Set.univ)).2
  rw [← h]
  congr 1
  ext β
  constructor
  · intro hβ
    exact hβ.1
  · intro hβ
    show β ∈ positiveRoots cs ∧ ∀ i, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ)⁻¹ β i ≤ 0
    refine ⟨hβ, ?_⟩
    rw [Glue.longest_inv cs]
    have hmem : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β ∈
        (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs :=
      Set.mem_image_of_mem _ hβ
    rw [(Glue.longest_roots_univ cs).1] at hmem
    exact hmem.2

end Longest

section Roots

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `Φ = Φ⁺ ∪ -Φ⁺` (`Glue.root_nonneg_or_nonpos`, `Glue.neg_mem_roots_iff`). -/
theorem roots_eq_union (cs : CoxeterSystem M W) :
    roots cs = positiveRoots cs ∪ (Neg.neg '' positiveRoots cs) := by
  ext β
  constructor
  · intro hβ
    rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
    · exact Or.inl ((Glue.mem_positiveRoots_iff cs β).2 ⟨hβ, hnn⟩)
    · refine Or.inr ⟨-β, (Glue.mem_positiveRoots_iff cs (-β)).2 ⟨(Glue.neg_mem_roots_iff cs β).2 hβ, ?_⟩,
        neg_neg β⟩
      intro i
      rw [Finsupp.neg_apply]
      linarith [hnp i]
  · rintro (hβ | ⟨γ, hγ, rfl⟩)
    · exact ((Glue.mem_positiveRoots_iff cs β).1 hβ).1
    · exact (Glue.neg_mem_roots_iff cs γ).2 ((Glue.mem_positiveRoots_iff cs γ).1 hγ).1

/-- `Φ⁺` and `-Φ⁺` are disjoint (a root is not both `≥ 0` and `≤ 0`: `Glue.root_nonneg_or_nonpos`). -/
theorem disjoint_pos_neg (cs : CoxeterSystem M W) :
    Disjoint (positiveRoots cs) (Neg.neg '' positiveRoots cs) := by
  rw [Set.disjoint_left]
  rintro β hβ ⟨γ, hγ, rfl⟩
  have h1 := (Glue.mem_positiveRoots_iff cs _).1 hβ
  have h2 := (Glue.mem_positiveRoots_iff cs γ).1 hγ
  apply ((Glue.root_nonneg_or_nonpos cs γ h2.1).2)
  refine ⟨h2.2, fun i => ?_⟩
  have h3 : 0 ≤ (-γ) i := h1.2 i
  rw [Finsupp.neg_apply] at h3
  linarith

/-- `|Φ| = 2 |Φ⁺|` for finite `W` (`Set.ncard_union_eq`, `Set.ncard_image_of_injective`, `Glue.positiveRoots_finite`). -/
theorem ncard_roots [Finite W] (cs : CoxeterSystem M W) :
    (roots cs).ncard = 2 * (positiveRoots cs).ncard := by
  have hfin := Glue.positiveRoots_finite cs
  rw [roots_eq_union cs, Set.ncard_union_eq (disjoint_pos_neg cs) hfin (hfin.image _),
    Set.ncard_image_of_injective _ neg_injective, Nat.two_mul]

end Roots

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem coxnum [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) :
    (roots cs).ncard = Fintype.card B * χ.order := by
  have hL := length_awList_add χ χ.order true
  rw [length_awList_order cs hirr χ hRED true, length_awList_order cs hirr χ hRED (!true),
    length_longest_eq_ncard cs] at hL
  rw [ncard_roots cs, Nat.mul_comm (Fintype.card B)]
  omega

end Exports

end Opt

end F26
