/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.Levels
public import Library.ParkingComplex.Step48.Ec
public import Library.ParkingComplex.Step48.Edge
public import Library.ParkingComplex.Step48.Fc
public import Library.ParkingComplex.Step48.Gamma

@[expose] public section

/-!
# The noncrossing complex and the cluster complex: collected statements

HAND PROOF. This file collects the results of the files of this folder under short names. `ncc`: the bipartite Coxeter element has reflection length
`n` and each reflection lies below it. `levc`: roots of one level are orthogonal and their reflections commute. `ec`: `t_τ t_σ ≤_T c` exactly when
`B(x_τ, σ) = 0`. `lemma_edge`: compatibility is the edge relation. `gammaJV_eq` is the main result: the complex of the reduced ordered factors of `c`
is the clique complex of the compatibility relation. It follows from `Gamma.gamma_of_fc_edge`, with the clique criterion `Fc.lemma_fc` and the edge
criterion `Edge.lemma_edge` in the place of its two hypotheses.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem ncc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    reflLength cs (χ.prod true * χ.prod false) = Fintype.card B ∧
      ∀ t : W, cs.IsReflection t → absLe cs t (χ.prod true * χ.prod false) := by
  exact Ncc.ncc cs χ

theorem levc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (i : ℕ) (hi : i ≤ χ.order + 1) (a b : B →₀ ℝ) (ha : a ∈ lev χ i) (hb : b ∈ lev χ i) :
    (a ≠ b → F16.CoxeterMatrix.geometricForm M a b = 0) ∧ Commute (rootRefl cs a) (rootRefl cs b) := by
  exact Levels.levc cs χ hL i hi a b ha hb

theorem ec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ τ : B →₀ ℝ)
    (hσ : σ ∈ roots cs) (hτ : τ ∈ roots cs) (hne : σ ≠ τ) (hneg : σ ≠ -τ) :
    absLe cs (rootRefl cs τ * rootRefl cs σ) (χ.prod true * χ.prod false) ↔
      F16.CoxeterMatrix.geometricForm M (xv χ τ) σ = 0 := by
  exact Ec.ec cs χ σ τ hσ hτ hne hneg

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem lemma_edge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) (hC1 : CompatC1 χ) (a b : B →₀ ℝ) (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ a b ↔ exEdge χ a b := by
  exact Edge.lemma_edge cs hirr χ hL hC1 a b ha hb hab

theorem gammaJV_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) (hC1 : CompatC1 χ) :
    gammaJV χ = gammaC χ := by
  exact Gamma.gamma_of_fc_edge cs χ (fun f hf => Fc.lemma_fc cs χ hL f hf)
    (fun a ha b hb hab => Edge.lemma_edge cs hirr χ hL hC1 a b ha hb hab)

end CORE2

end F48
