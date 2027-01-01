/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Basic
public import Mathlib.Order.Hom.Basic

@[expose] public section

namespace F10

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Defs

variable {V : Type*} [LinearOrder V]

/-- The image of `K` (on `W`) under the order embedding `f : W ↪o V`: `{f(s) : s ∈ K}`. -/
def push {W : Type*} [LinearOrder W] (f : W ↪o V) (K : Finset (Finset W)) : Finset (Finset V) :=
  K.image (Finset.map f.toEmbedding)

end Defs

section Interfaces

def StellarMemProp : Prop :=
  ∀ (W : Type) [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W) (ρ : Finset W),
    ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β)

structure PushFacts : Prop where
  push_isComplex : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W)),
    IsComplex (push f K) ↔ IsComplex K
  push_link : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W))
    (s : Finset W), link (push f K) (s.map f.toEmbedding) = push f (link K s)
  push_homology : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W))
    (i : ℤ), Nonempty (homology (push f K) i ≃ₗ[ℤ] homology K i)
  push_isHomologySphere : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V)
    (K : Finset (Finset W)) (d : ℤ), IsHomologySphere (push f K) d ↔ IsHomologySphere K d
  push_isCM : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W)),
    IsCM (push f K) ↔ IsCM K
  push_stellar : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W))
    (τ : Finset W) (m : W), stellar (push f K) (τ.map f.toEmbedding) (f m) = push f (stellar K τ m)
  exists_pull : ∀ (V : Type) [LinearOrder V] (Δ : Finset (Finset V)) (S : Finset V), (∀ s ∈ Δ, s ⊆ S) →
    ∃ K : Finset (Finset {x // x ∈ S}), push (OrderEmbedding.subtype (fun x => x ∈ S)) K = Δ

def StellarHomologyProp : Prop :=
  ∀ (W : Type) [LinearOrder W] [Fintype W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W),
    IsComplex Δ → τ ∈ Δ → τ.Nonempty → (∀ s ∈ Δ, n ∉ s) →
      ∀ i : ℤ, Nonempty (homology (stellar Δ τ n) i ≃ₗ[ℤ] homology Δ i)

def LinkOldProp : Prop :=
  ∀ (W : Type) [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W), IsComplex Δ →
    τ ∈ Δ → τ.Nonempty → (∀ s ∈ Δ, n ∉ s) → ∀ s ∈ stellar Δ τ n, n ∉ s →
      s ∈ Δ ∧ ¬ τ ⊆ s ∧ (s ∪ τ ∉ Δ → link (stellar Δ τ n) s = link Δ s) ∧
        (s ∪ τ ∈ Δ → link (stellar Δ τ n) s = stellar (link Δ s) (τ \ s) n ∧ τ \ s ∈ link Δ s ∧
          (τ \ s).Nonempty ∧ ∀ t ∈ link Δ s, n ∉ t)

end Interfaces

end F10
