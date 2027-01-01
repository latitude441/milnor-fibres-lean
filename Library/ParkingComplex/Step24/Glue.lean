/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step24.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step7.Main
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step7.Basic
public import Library.ParkingComplex.Step10.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step6.Main
public import Library.ParkingComplex.Step6.LesMaps
public import Library.ParkingComplex.Step6.LesExact
public import Library.ParkingComplex.Step6.RelChain
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step2.CsContract
public import Library.ParkingComplex.Step10.Main
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Stellar
public import Mathlib.LinearAlgebra.Isomorphisms
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

/-!
# Four statements on roots, repeated for this folder

HAND PROOF. The negative of a root is a root; the Coxeter graph of a finite Coxeter group has no
cycle; each root has all coordinates `≥ 0` or all coordinates `≤ 0`, and not both; and for a finite
group there are fundamental weights. Each statement is taken from an earlier file. The proof here
only identifies the two copies of the definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F24

namespace Glue

open Real

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F16.Glue.neg_mem_roots_iff cs β

theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F16.Glue.coxeterGraph_isAcyclic cs

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((∀ i, 0 ≤ β i) ∨ (∀ i, β i ≤ 0)) ∧ ¬ ((∀ i, 0 ≤ β i) ∧ (∀ i, β i ≤ 0)) :=
  F8.root_nonneg_or_nonpos cs

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F8.exists_isFundamentalWeights cs

end F8Lemmas

open F1

end Glue

end F24
