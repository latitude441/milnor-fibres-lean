/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.Defs
public import Mathlib.Algebra.Module.Submodule.Union
public import Library.ParkingComplex.Step27.Irred
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# A subspace that is stable under all simple reflections is zero or the whole space

HAND PROOF. The simple roots span the space and the Coxeter graph of an irreducible system is connected. If a stable subspace is not contained in all mirrors of the simple reflections, it contains a simple root, then each neighbour of this root in the graph, and so all simple roots. If it is contained in all these mirrors, it is `0`. In Lean `inv_sub` applies the theorem
`F27.Irred.irred` to the set of all nodes.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXD1DET

open F16

section

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- A subspace that is stable under all simple reflections is `0` or `V`. -/
theorem inv_sub [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (U : Submodule ℝ (B →₀ ℝ))
    (hU : ∀ j, ∀ u ∈ U, F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hspan : Submodule.span ℝ (F27.simpleRoot '' (Set.univ : Set B)) = ⊤ := by
    rw [Set.image_univ]
    have h := (Finsupp.basisSingleOne (R := ℝ) (ι := B)).span_eq
    rw [Finsupp.coe_basisSingleOne] at h
    exact h
  have hc : ((F27.coxeterGraph M).induce Set.univ).Connected :=
    (SimpleGraph.induceUnivIso (F27.coxeterGraph M)).connected_iff.2 hirr.2
  have := F27.Irred.irred cs Set.univ hc U (by rw [hspan]; exact le_top) (fun j _ u hu => hU j u hu)
  rwa [hspan] at this

end

end HXD1DET
