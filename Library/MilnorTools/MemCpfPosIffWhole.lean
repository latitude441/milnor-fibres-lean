/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorTools.PaperListExists
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.PfSubIff
public import Library.MilnorTools.RootImage

@[expose] public section

/-!
# A list of the facets of the positive part of the parking complex

HAND PROOF.
1. `empty_mem_cpfPos`. The empty face is in the positive part: take the empty set of labels and the element `1` of `W`.
2. `posListExists`. Let `m ≥ 1`, and let `ρ` be an order of the labels. A facet of the positive part is a pair of an `m`-cluster `C` of positive labels and an element `w` of `W`. Give it the key that consists of the length of `w c_K`, then the number of `w` in a fixed numbering of `W`, then the increasing list of the `ρ`-ranks of the labels `H C`, where `H` is the half step. The key is injective. The second entry gives `w`. The third entry gives the set `H C`, because `ρ` is injective on the labels, and this set gives `C`, because `H` is injective on the labels. A finite set with an injective key in a linear order can be listed with increasing keys (`enumerateByKey`). This is the list that the statement asks for.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXP1PALLAux

open F1 F16 FUSS P1OF HXBRGAux

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FussVtx.linearOrder

/-- The empty face lies in the positive part. -/
theorem empty_mem_cpfPos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    (∅ : Finset (FussVtx B)) ∈ P1T51B.cpfPos cs χ m := by
  classical
  rw [HXP1T51BAux.mem_cpfPos_iff χ]
  refine ⟨∅, 1, ?_, fun a ha => absurd ha (Finset.notMem_empty a), ?_⟩
  · rw [HXP1T51BAux.face_iff χ]
    exact ⟨Finset.empty_subset _, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  · unfold pf
    exact Finset.image_empty _

/-- A listing of the facets of the positive part in the order of Theorem 5.1 (B) exists, for every order `ρ` of the
labels by the positions of the colouring `(K, J)`: the pairs (positive `m`-cluster, `w`) sorted by the length of
`w c_K`, then by a numbering of `W`, then by LEX of `(K, J)` on `H C`. -/
theorem posListExists {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) :
    ∃ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W), P1T51B.IsPosList cs χ m ρ N Cs ws := by
  let : Fintype W := Fintype.ofFinite W
  let pairs := (@Finset.filter _ (fun C : Finset ((B →₀ ℝ) × ℕ) =>
      C.card = Fintype.card B ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (fun _ => Classical.propDecidable _) (gammaP χ m)) ×ˢ
    (Finset.univ : Finset W)
  have mem_pairs (q : Finset ((B →₀ ℝ) × ℕ) × W) :
      q ∈ pairs ↔ IsCl χ m q.1 ∧ ∀ a ∈ q.1, a.1 ∈ positiveRoots cs := by
    constructor
    · intro h
      obtain ⟨hg, hc, hp⟩ := P1FCP.mem_filter_any.mp (Finset.mem_product.mp h).1
      exact ⟨⟨hg, hc⟩, hp⟩
    · rintro ⟨⟨hg, hc⟩, hp⟩
      exact Finset.mem_product.mpr ⟨P1FCP.mem_filter_any.mpr ⟨hg, hc, hp⟩, P1FCP.mem_univ_any _⟩
  have sub_labels {C} (hc : IsCl χ m C) : C ⊆ labelsM cs m :=
    Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hc.1).1
  have H_labels {C} (hC : C ⊆ labelsM cs m) : C.image (P1T51B.H χ m) ⊆ labelsM cs m := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact HXP1T51BAux.Half.halfStep_mem_labels χ m hm a (hC ha)
  let ranks (C : Finset ((B →₀ ℝ) × ℕ)) := ((C.image (P1T51B.H χ m)).image ρ).sort (· ≤ ·)
  let number (z : W) := ((Fintype.equivFin W) z).val
  let key (q : Finset ((B →₀ ℝ) × ℕ) × W) := cs.length (q.2 * χ.prod false) :: number q.2 :: ranks q.1
  have hinj : Set.InjOn key ↑pairs := by
    intro q hq q' hq' h
    obtain ⟨hz, hr⟩ := List.cons.inj (List.cons.inj h).2
    have hl := sub_labels ((mem_pairs q).mp hq).1
    have hl' := sub_labels ((mem_pairs q').mp hq').1
    have hH : q.1.image (P1T51B.H χ m) = q'.1.image (P1T51B.H χ m) := by
      apply (Finset.image_eq_image_iff_of_injOn hρ.1 (H_labels hl) (H_labels hl')).mp
      simpa only [ranks, Finset.sort_toFinset] using congrArg List.toFinset hr
    apply Prod.ext
    · exact (Finset.image_eq_image_iff_of_injOn (HXP1T51BAux.halfStep_injOn χ hm) hl hl').mp hH
    · exact (Fintype.equivFin W).injective (Fin.ext hz)
  obtain ⟨N, q, hmem, hcov, huniq, hord⟩ := HXP1LISTXAux.enumerateByKey pairs (∅, 1) key hinj
  refine ⟨N, fun i => (q i).1, fun i => (q i).2, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (mem_pairs (q i)).mp (hmem i hi)
  · intro C w hC hpos
    obtain ⟨i, hi, heq⟩ := hcov (C, w) ((mem_pairs (C, w)).mpr ⟨hC, hpos⟩)
    exact ⟨i, hi, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro i hi j hj hC hz
    exact huniq i hi j hj (Prod.ext hC hz)
  · intro i j hij hj
    have h := hord i j hij hj
    change List.Lex (· < ·) (cs.length ((q i).2 * χ.prod false) :: number (q i).2 :: ranks (q i).1)
      (cs.length ((q j).2 * χ.prod false) :: number (q j).2 :: ranks (q j).1) at h
    refine ⟨List.head_le_of_lt h, ?_⟩
    intro hz
    change (q i).2 = (q j).2 at hz
    rw [hz] at h
    exact List.lex_cons_iff.mp (List.lex_cons_iff.mp h)

end HXP1PALLAux
