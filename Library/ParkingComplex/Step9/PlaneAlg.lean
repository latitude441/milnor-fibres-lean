/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Defs

@[expose] public section

/-!
# Alternating products on the plane

HAND PROOF. Let `a`, `b` be the two vectors of the plane of Steinberg, with `c_b a = -a`, `c_b b = b + 2 μ a`, `c_w b = -b`, `c_w a = a + 2 μ b`.
Define `u_0 = 0`, `u_1 = 1`, `u_(k+2) = 2 μ u_(k+1) - u_k`. (1) For `μ = cos θ`, `u_k sin θ = sin(kθ)`, by induction with the addition formula. (2)
The alternating product of `k` factors that starts with `c_b` sends `a` (`k` even) or `b` (`k` odd) to `u_(k+1) a + u_k b`; the one that starts with
`c_w` sends `b` (`k` even) or `a` (`k` odd) to `u_k a + u_(k+1) b`. Prove both at the same time by induction on `k`: put one more factor in front and
use the four formulas and the recursion.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.PlaneAlg

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `u_0 = 0`. -/
theorem planeSeq_zero (μ : ℝ) : planeSeq μ 0 = 0 := rfl

/-- `u_1 = 1`. -/
theorem planeSeq_one (μ : ℝ) : planeSeq μ 1 = 1 := rfl

/-- The recursion `u_{k+2} = 2 μ u_{k+1} - u_k`. -/
theorem planeSeq_add_two (μ : ℝ) (k : ℕ) :
    planeSeq μ (k + 2) = 2 * μ * planeSeq μ (k + 1) - planeSeq μ k := rfl

/-- `sin ((k + 2) θ) = 2 cos θ sin ((k + 1) θ) - sin (k θ)`. -/
theorem sin_add_two_mul (θ : ℝ) (k : ℕ) :
    Real.sin (((k + 2 : ℕ) : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by
  have e1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have e2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]
  ring

/-- `u_k sin θ = sin (k θ)` for `u = planeSeq (cos θ)`. -/
theorem planeSeq_mul_sin' (θ : ℝ) (k : ℕ) :
    planeSeq (Real.cos θ) k * Real.sin θ = Real.sin (k * θ) := by
  have key : ∀ n : ℕ, planeSeq (Real.cos θ) n * Real.sin θ = Real.sin ((n : ℝ) * θ) ∧
      planeSeq (Real.cos θ) (n + 1) * Real.sin θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [planeSeq_zero, Nat.cast_zero, zero_mul, zero_mul, Real.sin_zero]
      · rw [zero_add, planeSeq_one, Nat.cast_one, one_mul, one_mul]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [planeSeq_add_two, sin_add_two_mul, ← ih.1, ← ih.2]
      ring
  exact (key k).1

/-- Flipping the parity in an `if Even` (`Nat.even_add_one`). -/
theorem ite_even_succ {α : Sort*} (k : ℕ) (x y : α) :
    (if Even (k + 1) then x else y) = (if Even k then y else x) := by
  by_cases hk : Even k
  · rw [ite_eq_left hk, ite_eq_right (fun h => (Nat.even_add_one.mp h) hk)]
  · rw [ite_eq_right hk, ite_eq_left (Nat.even_add_one.mpr hk)]

/-- Both plane formulas at once (induction on `k`). -/
theorem altProd_apply_both [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) k)
        (if Even k then a else b) =
      planeSeq μ (k + 1) • a + planeSeq μ k • b ∧
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) k)
        (if Even k then b else a) =
      planeSeq μ k • a + planeSeq μ (k + 1) • b := by
  induction k with
  | zero =>
    rw [ite_eq_left Even.zero, ite_eq_left Even.zero, Glue.altProd_zero, Glue.altProd_zero,
      Glue.geometricRepresentation_one_apply, Glue.geometricRepresentation_one_apply, zero_add,
      planeSeq_one, planeSeq_zero, one_smul, zero_smul, one_smul, zero_smul, add_zero, zero_add]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ihb, ihw⟩ := ih
    rw [ite_even_succ k a b, ite_even_succ k b a, Glue.altProd_succ, Glue.altProd_succ,
      Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, ihb, ihw,
      planeSeq_add_two]
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hP.black_a, hP.black_b]
      module
    · rw [map_add, map_smul, map_smul, hP.white_a, hP.white_b]
      module

/-- The alternating product of `k` factors starting with `c_b` sends `a` (`k` even) or `b` (`k` odd) to
`u_{k+1} a + u_k b`. -/
theorem altProd_apply_black' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) k)
        (if Even k then a else b) =
      planeSeq μ (k + 1) • a + planeSeq μ k • b := by
  exact (altProd_apply_both cs χ hP k).1

/-- The alternating product of `k` factors starting with `c_w` sends `b` (`k` even) or `a` (`k` odd) to
`u_k a + u_{k+1} b`. -/
theorem altProd_apply_white' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) k)
        (if Even k then b else a) =
      planeSeq μ k • a + planeSeq μ (k + 1) • b := by
  exact (altProd_apply_both cs χ hP k).2

end F9.PlaneAlg
