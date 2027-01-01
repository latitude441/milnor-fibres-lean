/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step74.Basic
public import Library.ParkingComplex.Step76.Coord
public import Library.ParkingComplex.Step79.Kit
public import Library.ParkingComplex.Tool6.Main
public import Library.ParkingComplex.Tool13.Main
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step79.MainOpt
public import Library.ParkingComplex.Step84.Main
public import Library.ParkingComplex.Step84.Opt
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step16.Main
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Library.MilnorTools.SheetMemFacets
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.ZtZtNe

@[expose] public section

/-!
# Vertices of a family of finite sets

HAND PROOF. By definition `verts X` is the set of the members `v` of the union of `X` with `{v} ∈ X`. If `{v} ∈ X`, then `v` is in the union, because it is in `{v}`. So `v ∈ verts X` if and only if `{v} ∈ X`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANUNIQ

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Sc

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

theorem vert_iff (X : Finset (Finset ι)) (v : ι) : v ∈ verts X ↔ ({v} : Finset ι) ∈ X :=
  ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩⟩

end Sc

end FANUNIQ
