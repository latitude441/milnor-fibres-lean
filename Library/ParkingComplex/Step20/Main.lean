/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step20.TauApi
public import Library.ParkingComplex.Step20.L0Api
public import Library.ParkingComplex.Step20.PathApi
public import Library.ParkingComplex.Step20.OrbApi
public import Library.ParkingComplex.Step20.VecApi

@[expose] public section

/-!
# Walks of almost positive roots under the two maps of Fomin and Zelevinsky

HAND PROOF. For a simple root `α_t` the walk `q_1 = -α_t, q_2 = α_t, q_3, …` applies `τ_+` and `τ_-`
in turn. The file collects: `S = τ_+` and `R = τ_+ τ_-`, and both are bijections of the almost
positive roots (`tau_eq`, `tau_aPos`); a diagram automorphism commutes with all these maps and acts
on `CPF(W)` (`lemma0_comm`, `lemma0_stable`, `lemma0_cpf`); the terms `q_2, …, q_(h+1)` are positive
roots and `q_(h+2) = -α_(t')`, where `w₀ α_t = -α_(t')` (`path_P`); what happens in the middle of
the walk (`path_O`); each almost positive root is in some walk, and a power of `R` sends it to a
negative simple root (`path_E`); and the properties of compatibility that follow (`ifr22`). The
proofs are in the other files of this folder.

Two inputs are hypotheses in some statements here and are proved in later files: the alternating
word of `h` colour classes is reduced, and a root whose support has no edge is simple up to the
sign.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F20

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  exact TauApi.tau_eq cs χ

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact TauApi.tau_aPos cs χ hSC

theorem lemma0_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    (∀ e v, thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) =
        CoxeterSystem.geometricRepresentation cs (χ.prod e) (thetaV θ v)) ∧
      (∀ v, thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (thetaV θ v)) ∧
      (∀ i v, thetaV θ (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) =
        CoxeterSystem.geometricRepresentation cs (cs.simple (θ i)) (thetaV θ v)) ∧
      ∀ a, thetaV θ (xv χ a) = xv χ (thetaV θ a) := by
  exact L0Api.lemma0_comm cs χ θ hM hχ

theorem lemma0_stable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    thetaV θ '' (aPos cs : Set (B →₀ ℝ)) = (aPos cs : Set (B →₀ ℝ)) ∧
      thetaV θ '' positiveRoots cs = positiveRoots cs ∧
      (∀ e, thetaV θ '' {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i} =
        {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i}) ∧
      ∀ a, thetaV θ (Sphi χ a) = Sphi χ (thetaV θ a) ∧ thetaV θ (Rphi χ a) = Rphi χ (thetaV θ a) ∧
        ∀ e, thetaV θ (tauC χ e a) = tauC χ e (thetaV θ a) := by
  exact L0Api.lemma0_stable cs χ θ hM hχ

open Classical in
theorem lemma0_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    (∀ a b, Compat χ (thetaV θ a) (thetaV θ b) ↔ Compat χ a b) ∧
      (∀ f, f ∈ gammaC χ ↔ f.image (thetaV θ) ∈ gammaC χ) ∧
      (∀ z : W, ∃ z' : W, ∀ v, thetaV θ (CoxeterSystem.geometricRepresentation cs z v) =
        CoxeterSystem.geometricRepresentation cs z' (thetaV θ v)) ∧
      ∀ f, f ∈ cpf cs χ ↔ f.image (Dtheta θ) ∈ cpf cs χ := by
  exact L0Api.lemma0_cpf cs χ θ hM hχ

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  exact PathApi.path_P cs hirr χ hRED hSC t

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  exact OrbApi.path_O cs hirr χ hRED hSC t

theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  exact ⟨PathApi.walk_cover cs hirr χ hRED hSC, OrbApi.Rphi_orbit cs hirr χ hRED hSC⟩

theorem ifr22 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (D : (B →₀ ℝ) → (B →₀ ℝ) → ℝ)
    (hFZ : (∀ i, ∀ β ∈ aPos cs, D (-simpleRoot i) β = max (β i) 0) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D a b = D b a) ∧
      (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D (tauC χ e a) (tauC χ e b) = D a b)) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
      (Compat χ a b ↔ Compat χ b a) ∧ (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b) ∧
        (∀ e, Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b) ∧ (Compat χ a b ↔ D a b = 0)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, Compat χ (-simpleRoot i) β ↔ β i = 0) ∧
      (∀ i j, i ≠ j → Compat χ (-simpleRoot i) (-simpleRoot j)) ∧
      ∀ a, ¬ Compat χ a a := by
  exact TauApi.ifr22_of cs χ hSC (OrbApi.Rphi_orbit cs hirr χ hRED hSC) D hFZ

end CORE

end F20
