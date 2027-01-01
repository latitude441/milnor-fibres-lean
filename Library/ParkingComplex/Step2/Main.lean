/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step2.CsContract
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.MorseAlg
public import Library.ParkingComplex.Step2.MorseComb
public import Library.ParkingComplex.Step2.CoxGeom
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership

@[expose] public section

/-!
# Two tools for the homology of a complex

HAND PROOF. `colourSphere_isCM`: if `Δ` is a homology `N`-sphere and `dim Δ[W] + dim Δ[Wᶜ] = N - 1`,
then `Δ[W]` and `Δ[Wᶜ]` are pure and Cohen-Macaulay. Each facet of `Δ` meets `W` in a constant
number of vertices by a count, and Alexander duality in the links gives the homology.

`morse_homology`: if a complex has an acyclic matching of its faces (the empty face included) whose
critical faces all have dimension `d`, then its reduced homology is `0` outside the degree `d` and
is free on the critical faces in the degree `d`. This is the theorem of discrete Morse theory in
this case. The proofs are in the other files of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F2

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Spheres

variable {V : Type*} [LinearOrder V]

theorem colourSphere_isCM [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1) :
    (IsPure (induced Δ W) ∧ IsCM (induced Δ W)) ∧
      (IsPure (induced Δ Wᶜ) ∧ IsCM (induced Δ Wᶜ)) := by
  exact CsContract.colourSphere_isCM' Δ N W hΔ hdim

theorem morse_homology [Fintype V] (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (M : Finset (Finset V × Finset V)) (hM : IsMatching Δ M) (hacyc : IsAcyclic Δ M) (d : ℤ)
    (hcrit : ∀ s ∈ critical Δ M, (s.card : ℤ) = d + 1) :
    (∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i)) ∧
      Nonempty (homology Δ d ≃ₗ[ℤ] (critical Δ M → ℤ)) := by
  exact MorseAlg.morseProp_of MorseComb.morseLevelProp Δ M d hΔ hM hacyc hcrit

end Spheres

end F2
