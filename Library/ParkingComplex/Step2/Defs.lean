/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step1.Defs
public import Mathlib.GroupTheory.Coxeter.Length

@[expose] public section

namespace F2

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Morse

variable {V : Type*} [LinearOrder V]

/-- A level function for the matching `M`: along every gradient step `τ ⟶ σ' ⟶ τ'` (`p = (σ, τ) ∈ M`, `σ'` a facet of
`τ` that is the lower face of another pair `q = (σ', τ') ∈ M`) the level strictly drops. -/
def IsMorseLevel (M : Finset (Finset V × Finset V)) (r : Finset V → ℕ) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, q ≠ p → IsCover q.1 p.2 → r q.2 < r p.2

/-- A shelling partition of `Δ` (Björner's restriction map in partition form): intervals `[R i, F i]`, `i ∈ I`, of
finite sets, every set of an interval a face, every face in exactly one interval, and deleting a vertex of `R i` from a
face of the interval `i` leads into an interval of strictly smaller rank. -/
structure ShellingPartition (Δ : Finset (Finset V)) {ι : Type*} (I : Finset ι) (F R : ι → Finset V)
    (rk : ι → ℕ) : Prop where
  sub : ∀ i ∈ I, R i ⊆ F i
  mem : ∀ i ∈ I, ∀ G : Finset V, R i ⊆ G → G ⊆ F i → G ∈ Δ
  cover : ∀ G ∈ Δ, ∃ i ∈ I, R i ⊆ G ∧ G ⊆ F i
  unique : ∀ i ∈ I, ∀ j ∈ I, ∀ G : Finset V, R i ⊆ G → G ⊆ F i → R j ⊆ G → G ⊆ F j → i = j
  drop : ∀ i ∈ I, ∀ j ∈ I, ∀ G : Finset V, R i ⊆ G → G ⊆ F i → ∀ v ∈ R i,
    R j ⊆ G.erase v → G.erase v ⊆ F j → rk j < rk i

end Morse

section Interfaces

def MorseLevelProp (V : Type*) [LinearOrder V] : Prop :=
  ∀ (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)), IsMatching Δ M → IsAcyclic Δ M →
    ∃ r : Finset V → ℕ, IsMorseLevel M r

def MorseProp (V : Type*) [LinearOrder V] : Prop :=
  ∀ (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) (d : ℤ), IsComplex Δ → IsMatching Δ M →
    IsAcyclic Δ M → (∀ s ∈ critical Δ M, (s.card : ℤ) = d + 1) →
    (∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i)) ∧ Nonempty (homology Δ d ≃ₗ[ℤ] (critical Δ M → ℤ))

def ShellMatchProp (V : Type*) [LinearOrder V] (ι : Type*) : Prop :=
  ∀ (Δ : Finset (Finset V)) (I : Finset ι) (F R : ι → Finset V) (rk : ι → ℕ), IsComplex Δ →
    ShellingPartition Δ I F R rk →
    ∃ M : Finset (Finset V × Finset V), IsMatching Δ M ∧ IsAcyclic Δ M ∧
      critical Δ M = (I.filter (fun i => R i = F i)).image F

end Interfaces

end F2
