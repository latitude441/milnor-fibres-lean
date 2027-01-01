/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step4.Purity
public import Library.ParkingComplex.Step4.TopUct
public import Library.ParkingComplex.Step4.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.CsContract
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step4.RelPreds
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step2.Main

@[expose] public section

/-!
# Two complementary induced subcomplexes of a homology sphere

HAND PROOF. Let `Δ` be a homology sphere of dimension `N` over `ℤ`, and let its vertices be divided
into `W` and the complement. Assume that the dimensions of the two induced subcomplexes have a sum
of at most `N - 1`.

`completion_facets`: then the sum is `N - 1`, `Δ` is pure of dimension `N`, and each facet of `Δ`
meets each part in a face of the largest possible size. The proof counts vertices.

`completion_isCM`: both induced subcomplexes are pure and Cohen-Macaulay over `ℤ`. This follows from
the first statement and the theorem on such pairs of subcomplexes in a homology sphere, which is
proved in an earlier file under the hypothesis that the sum is `N - 1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F4

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Completion

variable {V : Type*} [LinearOrder V]

theorem completion_facets [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    IsPure Δ ∧ dim Δ = N ∧ dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 ∧
      ∀ s ∈ facets Δ, ((s ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
        ((s \ W).card : ℤ) = dim (induced Δ Wᶜ) + 1 := by
  exact Purity.completionFacetsProp Δ N W hΔ hdim

theorem completion_isCM [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    (IsPure (induced Δ W) ∧ IsCM (induced Δ W)) ∧
      (IsPure (induced Δ Wᶜ) ∧ IsCM (induced Δ Wᶜ)) := by
  exact F2.colourSphere_isCM Δ N W hΔ (completion_facets Δ N W hΔ hdim).2.2.1

end Completion

end F4
