/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step7.DC
public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step7.Bridge
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership
public import Library.ParkingComplex.Step2.CoxGeom
public import Library.ParkingComplex.Step7.W0
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Library.ParkingComplex.Step7.Bip
public import Library.ParkingComplex.Step7.CC
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step1.Glue
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.CsContract

@[expose] public section

/-!
# Longest elements, the opposition and the parity of the Coxeter number: collected statements

HAND PROOF. This file collects the results of the files of this folder; each proof is one reference. Each `x` is `a x'` with `a` in a parabolic
subgroup `W_J`, `x'` of least length in `W_J x`, and added lengths. For a finite `W_K` the longest element `w_0(K)` is an involution, its length is
the number of reflections of `W_K`, `ℓ(w_0 v) = ℓ(w_0) - ℓ(v)`, and it is the only element of greatest length. Conjugation with it permutes the simple
reflections of `K` by an involution that keeps the labels. The same facts are stated for the full group. The last theorem, `cc_of_awWord`, relates the
parity of the order `h` of the Coxeter element to the opposition: for `h` even it keeps the colours, for `h` odd it changes them, and then the rank is
even.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F7

open F1

attribute [local instance high] Finset.decidableDforallFinset

section DoubleCosets

open DoubleCoset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_mul_minRepLeft (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    ∃ a ∈ parabolic cs J, ∃ x' : W, x = a * x' ∧ IsMinRepLeft cs J x' ∧
      cs.length x = cs.length a + cs.length x' := by
  exact DC.exists_mul_minRepLeft' cs J x

end DoubleCosets

section Longest

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K ∈ parabolic cs K ∧
      (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
      cs.length (longest cs K) =
        Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
      longest cs K * longest cs K = 1 ∧
      (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K) := by
  exact W0.longest_spec' cs K hK

theorem opp_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    (∀ i ∈ K, opp cs K i ∈ K ∧
        longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
      (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
      (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j) := by
  exact W0.opp_spec' cs K hK (longest_spec cs K hK)

theorem longest_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
      cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
      longest cs Set.univ * longest cs Set.univ = 1 ∧
      (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
      (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ) := by
  exact W0.longest_univ_spec' cs (longest_spec cs Set.univ inferInstance)

theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) := by
  exact W0.opp_univ_spec' cs (longest_spec cs Set.univ inferInstance)

end Longest

section Bipartite

variable {V : Type*}

theorem bip_swap_card_even [Fintype V] (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hinv : ∀ v, φ (φ v) = v) (hswap : ∀ v, c (φ v) ≠ c v) :
    Even (Fintype.card V) := by
  exact Bip.bip_swap_card_even' G c φ hinv hswap

end Bipartite

section CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem cc_of_awWord [Fintype B] [Nonempty B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hAW : χ.AWWord) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  exact CC.cc_of_awWord' cs (fun G c φ hinv hswap => bip_swap_card_even G c φ hinv hswap)
    (longest_univ_spec cs) (opp_univ_spec cs) χ hAW

end CC

end F7
