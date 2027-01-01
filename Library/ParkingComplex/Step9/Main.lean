/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.L0
public import Library.ParkingComplex.Step9.Plane
public import Library.ParkingComplex.Step9.Angle
public import Library.ParkingComplex.Step9.Word
public import Library.ParkingComplex.Step9.Iota
public import Library.ParkingComplex.Step9.Defs
public import Library.ParkingComplex.Step9.CarterRoot
public import Library.ParkingComplex.Step9.Carter
public import Library.ParkingComplex.Step9.CarterB

@[expose] public section

/-!
# Longest element, Coxeter number and reflection length: collected statements

HAND PROOF. This file collects results of the files of this folder. The longest element `w_0` sends `α_i` to `-α_(i')`, with the opposition `i ↦ i'`,
which is an involution and keeps the Coxeter matrix. The Coxeter element fixes only `0`. For an irreducible finite group both alternating products of
`h` factors of the two colour products are `w_0`, and `cos(π/h)` is the largest eigenvalue of the matrix of the cosines. The proof has two cases. For
one node it is direct. If not, the plane of Steinberg exists with a parameter `μ`, which is the largest eigenvalue; `μ = cos(π/p)` for a natural
number `p`, and then `h = p`. From this: `h` is even exactly when the opposition keeps the colours, and if `h` is odd, the opposition exchanges the
colours, has no fixed node, and `n` is even. The last three theorems are the formula of Carter for the reflection length and the criterion by
independent roots; the hypothesis of these theorems is supplied by the root orthogonal to the fixed space.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9

attribute [local instance high] Finset.decidableDforallFinset

section IOTA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) := by
  exact Iota.longest_simpleRoot' cs i

theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j := by
  exact Iota.opp_univ_involutive' cs

end IOTA

section L0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) :
    v = 0 := by
  exact L0.lemma0_fix' cs χ v hv

end L0

section AW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : χ.AWWord := by
  classical
  rcases Plane.exists_plane' cs hirr χ with h1 | ⟨a, b, μ, hP, -⟩
  · exact (Word.awWord_rank_one' cs χ h1).1
  · obtain ⟨p, -, rfl⟩ := Angle.angle' cs χ hP
    exact (Word.awWord_of_plane' cs χ hP).1

theorem lemmaAW_perron [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    IsPerronValue (cosMatrix M) (Real.cos (Real.pi / (χ.order : ℝ))) := by
  rcases Plane.exists_plane' cs hirr χ with h1 | ⟨a, b, μ, hP, hμ⟩
  · rw [(Word.awWord_rank_one' cs χ h1).2]
    exact Plane.perron_rank_one' M h1
  · obtain ⟨p, -, rfl⟩ := Angle.angle' cs χ hP
    rw [(Word.awWord_of_plane' cs χ hP).2]
    exact hμ

end AW

section CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  have := hirr.1
  exact Glue.cc_of_awWord cs χ (lemmaAW_word cs hirr χ)

end CC

section CARTER

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem carter_reflLength [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w =
      Module.finrank ℝ (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) := by
  exact Carter.carter_reflLength' cs (CarterRoot.exists_root_perp_fix' cs) w

theorem carter_reflLength_add_finrank_ker [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w +
        Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) =
      Fintype.card B := by
  exact Carter.carter_reflLength_add_finrank_ker' cs
    (CarterRoot.exists_root_perp_fix' cs) w

theorem carter_reduced_iff_linearIndependent [Finite W] (cs : CoxeterSystem M W) {k : ℕ}
    (t : Fin k → W) (β : Fin k → B →₀ ℝ) (hβ : ∀ j, IsPosRootOf cs (t j) (β j)) :
    reflLength cs (List.ofFn t).prod = k ↔ LinearIndependent ℝ β := by
  exact CarterB.carter_reduced_iff' cs (fun w => carter_reflLength cs w) t β hβ

end CARTER

end F9
