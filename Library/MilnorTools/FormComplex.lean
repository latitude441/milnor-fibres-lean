/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.MapMemFacesPush

@[expose] public section

/-!
# The parking complex is closed under subsets

HAND PROOF. A face of `CPF^(m)(W)` is a set `[f, z]`, the image of a compatible set `f` of coloured
roots under `a ↦ (a, z λ(a))`. The empty set is compatible, so the empty face is there. A subset of
`[f, z]` is the image of a subset `g` of `f`, and `g` is again compatible, because compatibility is
a condition on pairs; so the subset is the face `[g, z]`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

namespace HXP1T51ASAux

open F1 F16 FUSS P1OF SHL

attribute [local instance] FUSS.FussVtx.linearOrder

/-- `CPF^(m)(W)` is a simplicial complex: it holds the empty face, and with a face `[f, z]` every subset, which is
`[f', z]` for a subset `f'` of `f`. -/
theorem cpfL_complex {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) : IsComplex (cpfL cs χ m) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  constructor
  · unfold cpfL
    refine Finset.mem_image.mpr ⟨(∅, 1), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      unfold gammaP
      refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩
      intro a ha
      exact absurd ha (Finset.notMem_empty a)
    · simp [pf]
  · intro s hs t ht
    unfold cpfL at hs ⊢
    obtain ⟨⟨f, z⟩, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hf, -⟩ := Finset.mem_product.mp hp
    unfold pf at ht
    obtain ⟨g, hg, rfl⟩ := Finset.subset_image_iff.mp ht
    refine Finset.mem_image.mpr ⟨(g, z), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    unfold gammaP at hf ⊢
    obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hg.trans (Finset.mem_powerset.mp hf1)), ?_⟩
    intro a ha b hb hab
    exact hf2 a (hg ha) b (hg hb) hab

end HXP1T51ASAux
