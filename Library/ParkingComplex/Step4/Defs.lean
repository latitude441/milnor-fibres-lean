/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step2.Basic

@[expose] public section

namespace F4

open F1

attribute [local instance high] Finset.decidableDforallFinset

section InterfacesFin

variable (V : Type*) [LinearOrder V] [Fintype V]

def CompletionFacetsProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V), IsHomologySphere Δ N →
    dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1 →
    IsPure Δ ∧ dim Δ = N ∧ dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 ∧
      ∀ s ∈ facets Δ, ((s ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
        ((s \ W).card : ℤ) = dim (induced Δ Wᶜ) + 1

end InterfacesFin

section InterfacesRel

variable (V V' : Type*) [LinearOrder V] [LinearOrder V']

def RelHomologyProp : Prop :=
  ∀ (e : V ≃ V') (Δ : Finset (Finset V)) (i : ℤ),
    Nonempty (homology Δ i ≃ₗ[ℤ] homology (relabel e Δ) i)

end InterfacesRel

end F4
