/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step10.Links
public import Library.ParkingComplex.Step10.SubHS
public import Library.ParkingComplex.Step10.Defs
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step1.Glue
public import Library.ParkingComplex.Step4.Main
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step6.Main
public import Library.ParkingComplex.Step2.Defs

@[expose] public section

/-!
# Faces of a stellar subdivision; Cohen-Macaulay complexes are pure

HAND PROOF. `mem_stellar` lists the faces of the stellar subdivision of `Δ` at `τ` with the new
vertex `n`: the faces of `Δ` that do not contain `τ`, and the sets `n ∪ α ∪ β` with `α` a proper
subset of `τ` and `β` in the link of `τ`. `stellar_isComplex`: the subdivision at a non-empty face,
with a new vertex `n`, is a complex; it follows from this list. `isPure_of_isCM`: a complex that is
Cohen-Macaulay over `ℤ` is pure. The proof is an induction on the dimension: the links of the
vertices are Cohen-Macaulay and thus pure, and `H~_0 = 0` makes the complex connected. The proofs
are in the files on stellar subdivision and on purity of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F10

open F1

attribute [local instance high] Finset.decidableDforallFinset

section ST

variable {V : Type} [LinearOrder V]

theorem mem_stellar (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (ρ : Finset V) :
    ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β) := by
  exact Stellar.mem_stellar' Δ τ n ρ

theorem stellar_isComplex (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (hΔ : IsComplex Δ)
    (hτ : τ ∈ Δ) (hne : τ.Nonempty) (hn : ∀ s ∈ Δ, n ∉ s) : IsComplex (stellar Δ τ n) := by
  exact Stellar.stellar_isComplex' Δ τ n hΔ hτ hne hn

end ST

section PURE

variable {V : Type} [LinearOrder V]

theorem isPure_of_isCM (Δ : Finset (Finset V)) (h : IsCM Δ) : IsPure Δ := by
  exact PureConn.isPure_of_isCM' Stellar.pushFacts Δ h

end PURE

end F10
