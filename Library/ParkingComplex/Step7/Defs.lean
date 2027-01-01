/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step7.Basic

@[expose] public section

namespace F7

open F1

open DoubleCoset

attribute [local instance high] Finset.decidableDforallFinset

section CoxeterProps

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def LongestFacts (cs : CoxeterSystem M W) (K : Set B) : Prop :=
  longest cs K ∈ parabolic cs K ∧
    (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
    (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
    cs.length (longest cs K) =
      Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
    longest cs K * longest cs K = 1 ∧
    (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
    (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K)

def OppFacts (cs : CoxeterSystem M W) (K : Set B) : Prop :=
  (∀ i ∈ K, opp cs K i ∈ K ∧
      longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
    (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
    (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j)

def LongestUnivFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
    cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
    longest cs Set.univ * longest cs Set.univ = 1 ∧
    (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
    (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ)

def OppUnivFacts (cs : CoxeterSystem M W) : Prop :=
  Function.Involutive (opp cs Set.univ) ∧
    (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
      cs.simple (opp cs Set.univ i)) ∧
    (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j)

end CoxeterProps

def BipCardProp (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G), (∀ v, φ (φ v) = v) → (∀ v, c (φ v) ≠ c v) →
    Even (Fintype.card V)

end F7
