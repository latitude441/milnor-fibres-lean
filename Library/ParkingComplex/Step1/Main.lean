/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Chain
public import Library.ParkingComplex.Step1.Bridge
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step1.Cols
public import Library.ParkingComplex.Step1.Orient
public import Library.ParkingComplex.Step1.Rows
public import Library.ParkingComplex.Step1.Dual
public import Library.ParkingComplex.Step1.Glue

@[expose] public section

/-!
# Alexander duality for induced subcomplexes of a homology sphere

HAND PROOF. For a homology `d`-sphere `Δ` over `ℤ` and a set `A` of vertices, `H~_i(Δ[A]) ≅
H~^{d-1-i}(Δ[Aᶜ])` for all `i`. The proof puts together the parts of this folder: the chain
identities, the links of a sphere, an orientation of the sphere, the exact columns (which compute
`H~_i(Δ[A])`), the exact rows (which compute the homology of the span of the slants) and the
identification of that span with the cochains of `Δ[Aᶜ]`. The conclusion is `Glue.adProp_of`.

FIDELITY. This is a support file. It states no printed result of the paper. The statement is a
combinatorial form of the classical Alexander duality; "homology sphere" means that the link of each
face with `j` vertices has the reduced integral homology of a sphere of dimension `d - j`.
-/

namespace F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

theorem alexander_duality [Fintype V] (Δ : Finset (Finset V)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) (A : Finset V) (i : ℤ) :
    Nonempty (homology (induced Δ A) i ≃ₗ[ℤ] cohomology (induced Δ Aᶜ) (d - 1 - i)) := by
  exact Glue.adProp_of (V := V) Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts
    (Cols.colFacts Chain.chainFacts)
    (Orient.orientExists Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts)
    (Rows.rowFacts Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts)
    (Dual.dualFacts Chain.chainFacts Sphere.sphereFacts) Δ d hΔ A i

end F1
