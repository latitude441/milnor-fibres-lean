/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Basic

@[expose] public section

/-!
# The noncrossing complex is the clique complex of the compatibility relation

HAND PROOF. The theorem `gamma_of_fc_edge` compares two families of sets of almost positive roots: `gammaJV` (the ordered product of the reflections
is reduced and lies below `c`) and `gammaC` (the roots are compatible in pairs). It takes two facts as hypotheses: a set is in the first family
exactly when its pairs are edges, and a pair is an edge exactly when it is compatible. Put one after the other, they say that the two families are
equal. The first theorem of the file only opens the definition of `gammaJV`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Gamma

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem mem_gammaJV [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) :
    f ∈ gammaJV χ ↔ f ⊆ aPos cs ∧
      (absLe cs (jvProd χ f) (χ.prod true * χ.prod false) ∧ reflLength cs (jvProd χ f) = f.card) := by
  unfold gammaJV
  exact Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)

open Classical in
theorem gamma_of_fc_edge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hFC : ∀ f : Finset (B →₀ ℝ), f ⊆ aPos cs →
      ((absLe cs (jvProd χ f) (χ.prod true * χ.prod false) ∧ reflLength cs (jvProd χ f) = f.card) ↔
        ∀ a ∈ f, ∀ b ∈ f, a ≠ b → exEdge χ a b))
    (hED : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (Compat χ a b ↔ exEdge χ a b)) :
    gammaJV χ = gammaC χ := by
  ext f
  unfold gammaJV gammaC
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun a ha b hb hab => (hED a (hf ha) b (hf hb) hab).mpr (((hFC f hf).mp h) a ha b hb hab)⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, (hFC f hf).mpr fun a ha b hb hab => (hED a (hf ha) b (hf hb) hab).mp (h a ha b hb hab)⟩

end F48.Gamma
