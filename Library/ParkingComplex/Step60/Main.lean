/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step51.XwApi
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Order.Units
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step60.Sconn
public import Library.ParkingComplex.Step60.Stab
public import Library.ParkingComplex.Step60.Ridge
public import Library.ParkingComplex.Step48.MainOpt
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step60.StabFacAux
public import Library.ParkingComplex.Step60.StabAux3

@[expose] public section

/-!
# The cluster complex and the parking complex: collected statements

HAND PROOF. This file collects results of the files of this folder; each proof is one reference. `gamma_pure`: each face of the cluster complex lies
in a face with `n` elements. `gamma_ridge2`: a face with `n - 1` elements lies in exactly two such facets. `gamma_strongConn`: two facets are joined
by a chain of facets in which neighbours have `n - 1` common elements. `cluster_stab`: for a facet `f`, only the identity fixes all `x_a`, `a ∈ f`,
and for each `a ∈ f` only the identity and one reflection fix all `x_b`, `b ∈ f`, `b ≠ a`. `ridge_cpf`: the facets of the parking complex have `n`
vertices, and each face with `n - 1` vertices lies in exactly four facets.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE2CHAIN

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem gamma_pure [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ f ∈ gammaC χ, f.card ≤ Fintype.card B ∧ ∃ g ∈ gammaC χ, f ⊆ g ∧ g.card = Fintype.card B := by
  exact Gamma.gamma_pure cs χ

open Classical in
theorem gamma_ridge2 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ g ∈ gammaC χ, g.card + 1 = Fintype.card B →
      ((gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B)).card = 2 := by
  exact Gamma.gamma_ridge2 cs χ

open Classical in
theorem gamma_strongConn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ f ∈ gammaC χ, ∀ f' ∈ gammaC χ, f.card = Fintype.card B → f'.card = Fintype.card B →
      Relation.ReflTransGen (fun g g' : Finset (B →₀ ℝ) => g ∈ gammaC χ ∧ g' ∈ gammaC χ ∧
        g.card = Fintype.card B ∧ g'.card = Fintype.card B ∧ (g ∩ g').card + 1 = Fintype.card B) f f' := by
  exact Sconn.gamma_strongConn cs χ

open Classical in
theorem cluster_stab [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hcard : f.card = Fintype.card B) :
    (∀ u : W, (∀ a ∈ f, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = xv χ a) → u = 1) ∧
      ∀ a ∈ f, ∃ t : W, cs.IsReflection t ∧ ∀ u : W,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔ (u = 1 ∨ u = t)) := by
  exact Stab.cluster_stab cs χ f hf hcard

open Classical in
theorem ridge_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ s ∈ facets (cpf cs χ), s.card = Fintype.card B) ∧
      ∀ r ∈ cpf cs χ, r.card + 1 = Fintype.card B → ((facets (cpf cs χ)).filter (fun s => r ⊆ s)).card = 4 := by
  exact Ridge.ridge_cpf cs χ

end CORE2CHAIN

end F60
