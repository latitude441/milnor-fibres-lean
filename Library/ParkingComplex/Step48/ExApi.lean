/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Levels
public import Library.ParkingComplex.Step48.RlApi

@[expose] public section

/-!
# The edge relation read in the order of the levels

HAND PROOF. The relation `exEdge` is symmetric by its definition (`exEdge_comm`). The theorem `exEdge_iff_of_le` says: for `a ∈ L_p`, `b ∈ L_q` with
`p ≤ q`, `a` and `b` are an edge exactly when `a ≠ -b` and `t_b t_a ≤_T c`. The definition uses the product `t_a t_b` and the inverse `c⁻¹`, and a
choice of levels. Inversion keeps the absolute order, so `t_a t_b ≤_T c⁻¹` is the same as `t_b t_a ≤_T c`. The level of a root is unique, so the
levels in the definition are `p` and `q`. If the definition holds with the two roots in the other order, then `p = q`, the two reflections commute
(`Levels.levc`), and the order of the product does not matter.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.ExApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem exEdge_comm [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    exEdge χ a b ↔ exEdge χ b a := by
  unfold exEdge
  exact Or.comm

theorem exEdge_iff_of_le [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {a b : B →₀ ℝ} {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ χ.order + 1) (hap : a ∈ lev χ p)
    (hbq : b ∈ lev χ q) :
    exEdge χ a b ↔ (a ≠ -b ∧ absLe cs (rootRefl cs b * rootRefl cs a) (χ.prod true * χ.prod false)) := by
  have hra : a ∈ roots cs :=
    F48.RootApi.mem_roots_of_mem_aPos cs (F48.Levels.mem_aPos_of_mem_lev cs χ hL (hpq.trans hq) hap)
  have hrb : b ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (F48.Levels.mem_aPos_of_mem_lev cs χ hL hq hbq)
  have hinv : absLe cs (rootRefl cs a * rootRefl cs b) (χ.prod true * χ.prod false)⁻¹ ↔
      absLe cs (rootRefl cs b * rootRefl cs a) (χ.prod true * χ.prod false) := by
    have : rootRefl cs a * rootRefl cs b = (rootRefl cs b * rootRefl cs a)⁻¹ := by
      rw [mul_inv_rev, F48.RootApi.rootRefl_inv cs hra, F48.RootApi.rootRefl_inv cs hrb]
    rw [this]
    exact F48.RlApi.absLe_inv_iff cs _ _
  unfold exEdge exLt
  constructor
  · rintro (⟨hne, p', q', -, -, -, -, h⟩ | ⟨hne, p', q', hpq', hq', hbp', haq', h⟩)
    · exact ⟨hne, hinv.mp h⟩
    · have e1 : p' = q := F48.Levels.lev_unique cs χ hL (hpq'.trans hq') hq hbp' hbq
      have e2 : q' = p := F48.Levels.lev_unique cs χ hL hq' (hpq.trans hq) haq' hap
      have hpe : p = q := by omega
      subst hpe
      have hcomm := (F48.Levels.levc cs χ hL p hq a b hap hbq).2
      refine ⟨fun h' => hne (by rw [h', neg_neg]), ?_⟩
      rw [← hcomm.eq] at h
      exact hinv.mp h
  · rintro ⟨hne, h⟩
    exact Or.inl ⟨hne, p, q, hpq, hq, hap, hbq, hinv.mpr h⟩

end F48.ExApi
