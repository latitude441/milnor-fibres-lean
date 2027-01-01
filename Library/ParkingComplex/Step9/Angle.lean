/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.PlaneAlg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The angle of the plane of Steinberg

HAND PROOF. Let `a`, `b` be the two vectors of the plane on which the two colour products act as reflections, with `B(a, b) = -μ`, `0 < μ < 1`. The
theorem `angle'` says that `μ = cos(π/p)` for a natural number `p ≥ 2`. (1) Let `u_0 = 0`, `u_1 = 1`, `u_(k+2) = 2 μ u_(k+1) - u_k`. The alternating
products send `a` and `b` to combinations with the coefficients `u_k`, and `u_k sin θ = sin(kθ)` for `μ = cos θ`. (2) If `π/θ` is not a natural
number, let `q + 1` be its integer part; then `u_(q+1) > 0 > u_(q+2)` (`trig_cases`). (3) This is impossible (`false_of_sign`): the vector `v = μ a +
b` is fixed by the first colour product `c_b`. By the signs of the coefficients some alternating product `Z` sends `v` to the negative of a point of
the open chamber. Then `Z c_b Z⁻¹` fixes a point of the open chamber, so it is `1`, and `c_b = 1`; but `c_b a = -a ≠ a`. So `π/θ` is a natural number.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.Angle

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The last-factor form of the alternating product: `altProd x y (k + 1) = altProd x y k * (x or y)`. -/
theorem altProd_succ_right {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (k + 1) = altProd x y k * (if Even k then x else y) := by
  induction k generalizing x y with
  | zero =>
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    rw [Glue.altProd_succ, Glue.altProd_zero, Glue.altProd_zero, ite_eq_left h0, mul_one, one_mul]
  | succ k ih =>
    rw [Glue.altProd_succ x y (k + 1), ih y x, Glue.altProd_succ x y k, mul_assoc]
    congr 2
    by_cases h : Even k
    · have h' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      rw [ite_eq_left h, ite_eq_right h']
    · have h' : Even (k + 1) := by rw [Nat.even_add_one]; exact h
      rw [ite_eq_right h, ite_eq_left h']

/-- The recurrence of `planeSeq`. -/
theorem planeSeq_add_two (μ : ℝ) (k : ℕ) :
    planeSeq μ (k + 2) = 2 * μ * planeSeq μ (k + 1) - planeSeq μ k := rfl

/-- The other vector for the word starting with `c_b`: `σ(X_{k+1}) e_k = -(u_{k+1} a + u_k b)`. -/
theorem altProd_apply_black_other [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (k + 1))
        (if Even k then a else b) =
      -(planeSeq μ (k + 1) • a + planeSeq μ k • b) := by
  have hk := PlaneAlg.altProd_apply_black' cs χ hP k
  rw [altProd_succ_right, Glue.geometricRepresentation_mul_apply]
  by_cases h : Even k
  · rw [ite_eq_left h] at hk ⊢
    rw [ite_eq_left h, hP.black_a, map_neg, hk]
  · rw [ite_eq_right h] at hk ⊢
    rw [ite_eq_right h, hP.white_b, map_neg, hk]

/-- The other vector for the word starting with `c_w`: `σ(Y_{k+1}) f_k = -(u_k a + u_{k+1} b)`. -/
theorem altProd_apply_white_other [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) (k + 1))
        (if Even k then b else a) =
      -(planeSeq μ k • a + planeSeq μ (k + 1) • b) := by
  have hk := PlaneAlg.altProd_apply_white' cs χ hP k
  rw [altProd_succ_right, Glue.geometricRepresentation_mul_apply]
  by_cases h : Even k
  · rw [ite_eq_left h] at hk ⊢
    rw [ite_eq_left h, hP.white_b, map_neg, hk]
  · rw [ite_eq_right h] at hk ⊢
    rw [ite_eq_right h, hP.black_a, map_neg, hk]

/-- `c_b` fixes `v = μ a + b`. -/
theorem black_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true) (μ • a + b) = μ • a + b := by
  rw [map_add, map_smul, hP.black_a, hP.black_b]
  module

/-- For no `Z : W` does `-σ(Z) (μ a + b)` lie in the open chamber: otherwise the conjugate `Z c_b Z⁻¹` fixes a
point of the open chamber, so it is `1` (simple transitivity), so `c_b = 1`, against `c_b a = -a` with `a ≠ 0`. -/
theorem false_of_neg_mem_openChamber [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (Z : W)
    (hZ : -CoxeterSystem.geometricRepresentation cs Z (μ • a + b) ∈ openChamber M) : False := by
  set σ := CoxeterSystem.geometricRepresentation cs with hσ
  have hfix : σ (Z * χ.prod true * Z⁻¹) (-σ Z (μ • a + b)) = -σ Z (μ • a + b) := by
    rw [hσ, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, map_neg,
      Glue.geometricRepresentation_inv_apply_apply, map_neg, black_fix cs χ hP, map_neg]
  have hR : Z * χ.prod true * Z⁻¹ = 1 :=
    Glue.eq_one_of_mem_openChamber cs hZ (by rw [hfix]; exact hZ)
  have hcb : χ.prod true = 1 := by
    have h1 : Z * χ.prod true = Z := mul_inv_eq_one.mp hR
    exact mul_eq_left.mp h1
  have ha : a = -a := by
    have h := hP.black_a
    rw [hcb, Glue.geometricRepresentation_one_apply] at h
    exact h
  have h2 : (2 : ℝ) • a + (0 : ℝ) • b = 0 := by
    rw [two_smul, zero_smul, add_zero]
    nth_rewrite 2 [ha]
    exact add_neg_cancel a
  exact two_ne_zero (hP.indep 2 0 h2).1

/-- The contradiction in the sector case: `u_{q+1} > 0 > u_{q+2}` is impossible. -/
theorem false_of_sign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (q : ℕ)
    (h1 : 0 < planeSeq μ (q + 1)) (h2 : planeSeq μ (q + 2) < 0) : False := by
  have hrec := planeSeq_add_two μ q
  have hμ0 := hP.mu_pos
  have hμ1 := hP.mu_lt_one
  have hμ2 : 0 < 1 - μ ^ 2 := by nlinarith
  by_cases hq : Even q
  ·
    have hq1 : ¬ Even (q + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hq
    have hA := PlaneAlg.altProd_apply_white' cs χ hP (q + 1)
    rw [ite_eq_right hq1] at hA
    have hB := altProd_apply_white_other cs χ hP q
    rw [ite_eq_left hq] at hB
    refine false_of_neg_mem_openChamber cs χ hP (altProd (χ.prod false) (χ.prod true) (q + 1)) ?_
    have hx : -CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) (q + 1))
        (μ • a + b) =
        (planeSeq μ q - μ * planeSeq μ (q + 1)) • a +
          (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) • b := by
      rw [map_add, map_smul, hA, hB]
      module
    rw [hx, hP.chamber]
    constructor
    · have : (planeSeq μ q - μ * planeSeq μ (q + 1)) -
          μ * (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) = (1 - μ ^ 2) * (-planeSeq μ (q + 2)) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 (neg_pos.mpr h2)]
    · have : (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) -
          μ * (planeSeq μ q - μ * planeSeq μ (q + 1)) = (1 - μ ^ 2) * planeSeq μ (q + 1) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 h1]
  ·
    have hq1 : Even (q + 1) := by rw [Nat.even_add_one]; exact hq
    have hA := PlaneAlg.altProd_apply_black' cs χ hP (q + 1)
    rw [ite_eq_left hq1] at hA
    have hB := altProd_apply_black_other cs χ hP q
    rw [ite_eq_right hq] at hB
    refine false_of_neg_mem_openChamber cs χ hP (altProd (χ.prod true) (χ.prod false) (q + 1)) ?_
    have hx : -CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (q + 1))
        (μ • a + b) =
        (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) • a +
          (planeSeq μ q - μ * planeSeq μ (q + 1)) • b := by
      rw [map_add, map_smul, hA, hB]
      module
    rw [hx, hP.chamber]
    constructor
    · have : (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) -
          μ * (planeSeq μ q - μ * planeSeq μ (q + 1)) = (1 - μ ^ 2) * planeSeq μ (q + 1) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 h1]
    · have : (planeSeq μ q - μ * planeSeq μ (q + 1)) -
          μ * (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) = (1 - μ ^ 2) * (-planeSeq μ (q + 2)) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 (neg_pos.mpr h2)]

/-- The trigonometric part: with `θ = arccos μ` and `p = ⌊π / θ⌋₊`, either `μ = cos (π / p)` with `p ≥ 2`, or
`u_p > 0 > u_{p+1}` for some `p = q + 1`. -/
theorem trig_cases {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (∃ p : ℕ, 2 ≤ p ∧ μ = Real.cos (Real.pi / p)) ∨
      ∃ q : ℕ, 0 < planeSeq μ (q + 1) ∧ planeSeq μ (q + 2) < 0 := by
  set θ := Real.arccos μ with hθdef
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hμ1
  have hθ1 : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hμ0
  have hcos : Real.cos θ = μ := Real.cos_arccos (by linarith) hμ1.le
  have hpi := Real.pi_pos
  have hdiv0 : 0 ≤ Real.pi / θ := (div_pos hpi hθ0).le
  set p := ⌊Real.pi / θ⌋₊ with hpdef
  have hp_le : (p : ℝ) * θ ≤ Real.pi := (le_div_iff₀ hθ0).mp (Nat.floor_le hdiv0)
  have hp_lt : Real.pi < ((p : ℝ) + 1) * θ := (div_lt_iff₀ hθ0).mp (Nat.lt_floor_add_one _)
  have hp2 : 2 ≤ p := by
    apply Nat.le_floor
    rw [le_div_iff₀ hθ0]
    push_cast
    linarith
  rcases eq_or_lt_of_le hp_le with heq | hlt
  · left
    refine ⟨p, hp2, ?_⟩
    have hpne : (p : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    rw [← hcos]
    congr 1
    rw [eq_div_iff hpne, mul_comm]
    exact heq
  · right
    obtain ⟨q, hq⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
    refine ⟨q, ?_, ?_⟩
    · have hs := PlaneAlg.planeSeq_mul_sin' θ (q + 1)
      rw [hcos] at hs
      have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hpθ : 0 < ((q + 1 : ℕ) : ℝ) * θ := by
        apply mul_pos _ hθ0
        exact_mod_cast Nat.succ_pos q
      have hsin : 0 < Real.sin (((q + 1 : ℕ) : ℝ) * θ) := by
        apply Real.sin_pos_of_pos_of_lt_pi hpθ
        rw [← hq]
        exact hlt
      rw [← hs] at hsin
      exact pos_of_mul_pos_left hsin hsinθ.le
    · have hs := PlaneAlg.planeSeq_mul_sin' θ (q + 2)
      rw [hcos] at hs
      have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hcast : ((q + 2 : ℕ) : ℝ) * θ = ((p : ℝ) + 1) * θ := by
        rw [hq]; push_cast; ring
      have hx0 : 0 < ((q + 2 : ℕ) : ℝ) * θ - Real.pi := by rw [hcast]; linarith
      have hx1 : ((q + 2 : ℕ) : ℝ) * θ - Real.pi < Real.pi := by
        rw [hcast]
        nlinarith
      have hsub := Real.sin_pos_of_pos_of_lt_pi hx0 hx1
      rw [Real.sin_sub_pi, ← hs] at hsub
      have hneg : planeSeq μ (q + 2) * Real.sin θ < 0 := by linarith
      exact neg_of_mul_neg_left hneg hsinθ.le

/-- For finite `W`, the parameter `μ` of Steinberg's plane is `cos (π / p)` for a natural number `p ≥ 2`
(simple transitivity on chambers forbids a reflection of the plane through the open sector). -/
theorem angle' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) :
    ∃ p : ℕ, 2 ≤ p ∧ μ = Real.cos (Real.pi / p) := by
  rcases trig_cases hP.mu_pos hP.mu_lt_one with h | ⟨q, h1, h2⟩
  · exact h
  · exact (false_of_sign cs χ hP q h1 h2).elim

end F9.Angle
