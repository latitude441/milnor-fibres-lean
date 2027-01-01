/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.ExApi
public import Library.ParkingComplex.Step48.Ec
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.EdgeAux

@[expose] public section

/-!
# Cluster compatibility is the edge relation of the noncrossing complex

HAND PROOF. For two different almost positive roots `a`, `b` the theorem `lemma_edge` says that they are compatible (in the sense of the bipartite
rotation `R`) exactly when they are an edge in the exchange sense (`exEdge`), that is, when the product of their reflections, in the order of the
levels, lies below the Coxeter element. Each root has exactly one level. Let `p ≤ q` be the levels of `a` and `b`; the other case follows because both
relations are symmetric. By `compat_iff_form`, compatibility is `B(x_b, a) = 0`. By `exEdge_iff_of_le`, the edge relation is `a ≠ -b` and `t_b t_a ≤_T
c`. If `a = -b`, then `B(x_b, a) = -1/2 ≠ 0`, so both sides fail. If `a ≠ -b`, the theorem `Ec.ec` says that `t_b t_a ≤_T c` exactly when `B(x_b, a) =
0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Edge

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem lemma_edge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) (hC1 : CompatC1 χ) (a b : B →₀ ℝ) (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ a b ↔ exEdge χ a b := by
  obtain ⟨p, ⟨hp, hap⟩, -⟩ := hL.2.1 a ha
  obtain ⟨q, ⟨hq, hbq⟩, -⟩ := hL.2.1 b hb
  have key : ∀ {a b : B →₀ ℝ} {p q : ℕ}, a ∈ aPos cs → b ∈ aPos cs → a ≠ b → p ≤ q → q ≤ χ.order + 1 →
      a ∈ lev χ p → b ∈ lev χ q → (Compat χ a b ↔ exEdge χ a b) := by
    intro a b p q ha hb hab hpq hq hap hbq
    rw [F48.EdgeAux.compat_iff_form cs χ hL hC1 hpq hq hap hbq,
      F48.ExApi.exEdge_iff_of_le cs χ hL hpq hq hap hbq]
    by_cases hneg : a = -b
    · subst hneg
      have hr : b ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs hb
      have h12 := F48.XApi.geometricForm_xv_self cs χ hr
      simp only [map_neg, h12]
      constructor
      · intro h; norm_num at h
      · intro h; exact absurd rfl h.1
    · have hra : a ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs ha
      have hrb : b ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs hb
      rw [← F48.Ec.ec cs χ a b hra hrb hab hneg]
      exact ⟨fun h => ⟨hneg, h⟩, fun h => h.2⟩
  rcases le_total p q with hpq | hqp
  · exact key ha hb hab hpq hq hap hbq
  · rw [hC1.1 a ha b hb, F48.ExApi.exEdge_comm]
    exact key hb ha (Ne.symm hab) hqp hp hbq hap

end F48.Edge
