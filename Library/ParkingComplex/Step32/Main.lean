/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step32.Glue
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step26.Main

@[expose] public section

/-!
# Walks of almost positive roots, without hypotheses

HAND PROOF. The file states the theorems on the walks with both hypotheses removed: the alternating
word of `h` colour classes is reduced, and a root whose support has no edge is simple up to the
sign. The results are: `τ_e` and `R` are bijections of the almost positive roots (`tau_aPos`); for
an irreducible group the walk from `-α_t` ends at `-α_(t')` after `h + 1` steps, with positive roots
between (`path_P`); the orbit of `-α_t` under `τ_+` and `τ_-` is the set of the terms of the walk
(`path_O`); each almost positive root is in a walk, and a power of `R` sends it to a negative simple
root (`path_E`). `ifr22_fzDC` adds the compatibility degree: compatibility is symmetric, invariant
under `R` and `τ_e`, and holds exactly when the degree is `0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F32

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F20.tau_aPos cs (Glue.toF20 χ) (Glue.hsc20 cs)

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_P cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_O cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  simp only [Glue.qWalk_eq]
  exact F20.path_E cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)

theorem ifr22_fzDC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
      (Compat χ a b ↔ Compat χ b a) ∧ (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b) ∧
        (∀ e, Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b) ∧ (Compat χ a b ↔ fzDC χ a b = 0)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, Compat χ (-simpleRoot i) β ↔ β i = 0) ∧
      (∀ i j, i ≠ j → Compat χ (-simpleRoot i) (-simpleRoot j)) ∧
      ∀ a, ¬ Compat χ a a := by
  exact F20.ifr22 cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
    (F26.fzDC (Glue.toF26 χ)) (F26.hfz_fzDC cs (Glue.toF26 χ))

end CORE

end F32
