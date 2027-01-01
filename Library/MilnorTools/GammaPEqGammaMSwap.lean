/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FormNonnegOfNonneg

@[expose] public section

/-!
# Two conventions for the coloured cluster complex agree after a change of the colours

HAND PROOF. Let `χ` be a two-colouring and `swapC χ` the colouring with the two colours exchanged.
1. `swapC_prod`: the product of the simple reflections of colour `b` for `swapC χ` is the product of those of colour `!b` for `χ`, because the two products are over the same set.
2. `RP_eq_Rphi_swap`: both rotations of the roots change the sign of a root in the exceptional cases, and apply the product of the two colour products in the other cases. With step 1 the exceptional cases and the products are the same after the exchange. The proof goes by these cases.
3. `rotP_eq_rotM_swap`: the rotation of the coloured roots is defined from the rotation of the roots by one formula, so it is also the same.
4. `gammaP_eq_gammaM_swap`: compatibility is defined by the rotation, and a face is a set of labels that are pairwise compatible. So the two complexes are equal.

FIDELITY. This is a support file and states no printed result. It joins two definitions of the library that differ only in the name of the colours.
-/

namespace P1F1

open F1 F16 FUSS P1OF

section Sanity

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (filter membership, any decidability instance) -/
theorem mem_filter_any' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

/-- (the swapped colouring) the colouring with the two classes exchanged, the paper's `(K, J)`. -/
def swapC {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)

/-- (the swapped colouring) its class products are those of the other colour. -/
theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in
theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos a, if_pos (h1.2 a)]
  · rw [if_neg a, if_neg (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos b, if_pos (h2.2 b)]
    · rw [if_neg b, if_neg (fun h => b (h2.1 h))]
      rfl

/-- (BRIDGE, the rotation of the labels) the paper's `R` is `FUSS.rotM` of the swapped colouring. -/
theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem gammaP_eq_gammaM_swap [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (swapC χ) m := by
  have h : CompatP χ m = CompatM (swapC χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [rotP_eq_rotM_swap]
  ext f
  unfold gammaP gammaM
  rw [mem_filter_any', mem_filter_any', h]

end Sanity

end P1F1
