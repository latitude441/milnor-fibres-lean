/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step26.Defs
public import Library.ParkingComplex.Step9.Plane
public import Library.ParkingComplex.Step9.PlaneAlg
public import Library.ParkingComplex.Step9.Angle
public import Library.ParkingComplex.Step9.Word

@[expose] public section

/-!
# Alternating products of colour classes keep simple roots positive

HAND PROOF. The claim: for `k < h` and `i` of the colour of the class `k + 1`, the root `w α_i` is
positive, where `w = c_e c_(-e) ⋯` has `k` factors.

If there is one simple reflection, then `h = 1`, `k = 0` and the root is `α_i`. If not, take the
Coxeter plane, spanned by unit vectors `a` and `b` on which `c_b` and `c_w` act as reflections, with
`B(a, b) = -μ` and `μ = cos(π/h)`. The vector `a + b` is in the open chamber (`form_add_pos`). For
`i` black `B(α_i, b) = -μ B(α_i, a)`, because `c_b α_i = -α_i` and `c_b` keeps `B`; for `i` white
the roles of `a` and `b` change. So `κ_i = B(α_i, a)`, or `B(α_i, b)`, is positive.

In the basis `a, b` the products act by the numbers `u_k = sin(kπ/h)/sin(π/h)`. This gives `B(w α_i,
a + b) = B(α_i, w⁻¹(a + b)) = κ_i (1 - μ)(u_k + u_(k+1)) > 0` for `k < h` (`pair_black`,
`pair_white`). A root that has a positive product with a point of the open chamber is positive. So
`w α_i` is a positive root.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

namespace PlanePos

section Common

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Moving `σ(w)` across the form: `B(σ(w) u, v) = B(u, σ(w⁻¹) v)` (invariance at `w⁻¹`). -/
theorem form_apply_eq_form_inv (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u) v =
      CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs w⁻¹ v) := by
  have h := Glue.geometricForm_geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w u) v
  rw [Glue.geometricRepresentation_inv_apply_apply] at h
  exact h.symm

/-- The inverse of `w = c_e c_{!e} ⋯` (`k` factors) is the alternating product of `k` factors starting with
`c_{!d}`, where `d` is the colour of the `(k+1)`-st factor (`Glue.altProd_inv`, `c_e² = 1`). -/
theorem altProd_inv_colour [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : ℕ)
    (d : Bool) (hd : d = if Even k then e else !e) :
    (F9.altProd (χ.prod e) (χ.prod (!e)) k)⁻¹ = F9.altProd (χ.prod (!d)) (χ.prod d) k := by
  subst hd
  rw [Glue.altProd_inv _ _ (Glue.prod_mul_self cs χ e) (Glue.prod_mul_self cs χ (!e)) k]
  by_cases hk : Even k
  · simp only [ite_eq_left hk]
  · simp only [ite_eq_right hk, Bool.not_not]

end Common

section RankOne

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem planePos_rankOne [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (h1 : ∃ i0 : B, ∀ j : B, j = i0) : Defs.PlanePos cs χ := by
  have hord : χ.order = 2 := (F9.Word.awWord_rank_one' cs (Glue.toF9 χ) h1).2
  obtain ⟨i0, hi0⟩ := h1
  intro e k hk i hcol
  rw [hord] at hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply]
    exact Glue.simpleRoot_mem_positiveRoots cs i
  · have hodd : ¬ Even (1 : ℕ) := Nat.not_even_one
    rw [ite_eq_right hodd] at hcol
    have hpe : χ.prod e = 1 := by
      have h : χ.prod e = if χ.colour i0 = e then cs.simple i0 else 1 :=
        F9.Word.prod_eq_of_unique cs (Glue.toF9 χ) hi0 e
      have hne : ¬ χ.colour i0 = e := by
        rw [← hi0 i, hcol]
        cases e <;> simp
      rw [h, ite_eq_right hne]
    rw [F9.Word.altProd_one, hpe, Glue.geometricRepresentation_one_apply]
    exact Glue.simpleRoot_mem_positiveRoots cs i

end RankOne

section Plane

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- For `i` black: `B(α_i, b) = -μ B(α_i, a)` (PROD-NEG `σ(c_b) α_i = -α_i`, `σ(c_b) b = b + 2 μ a`, invariance). -/
theorem form_b_of_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = true) :
    CoxeterMatrix.geometricForm M (simpleRoot i) b = -μ * CoxeterMatrix.geometricForm M (simpleRoot i) a := by
  have hbb : CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b + (2 * μ) • a := hP.black_b
  have h1 := Glue.geometricForm_geometricRepresentation cs (χ.prod true) (simpleRoot i) b
  rw [Glue.prod_apply_simpleRoot_of_colour_eq cs χ hi, hbb] at h1
  simp only [map_neg, LinearMap.neg_apply, map_add, map_smul, smul_eq_mul] at h1
  linarith

/-- For `i` white: `B(α_i, a) = -μ B(α_i, b)` (PROD-NEG `σ(c_w) α_i = -α_i`, `σ(c_w) a = a + 2 μ b`, invariance). -/
theorem form_a_of_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = false) :
    CoxeterMatrix.geometricForm M (simpleRoot i) a = -μ * CoxeterMatrix.geometricForm M (simpleRoot i) b := by
  have hwa : CoxeterSystem.geometricRepresentation cs (χ.prod false) a = a + (2 * μ) • b := hP.white_a
  have h1 := Glue.geometricForm_geometricRepresentation cs (χ.prod false) (simpleRoot i) a
  rw [Glue.prod_apply_simpleRoot_of_colour_eq cs χ hi, hwa] at h1
  simp only [map_neg, LinearMap.neg_apply, map_add, map_smul, smul_eq_mul] at h1
  linarith

theorem form_add_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) :
    ∀ j : B, 0 < CoxeterMatrix.geometricForm M (simpleRoot j) (a + b) :=
  F9.Word.add_mem_openChamber cs (Glue.toF9 χ) hP

/-- `κ_i = B(α_i, a) > 0` for `i` black: `B(α_i, a + b) = κ_i (1 - μ) > 0` and `μ < 1`. -/
theorem kappa_pos_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = true) :
    0 < CoxeterMatrix.geometricForm M (simpleRoot i) a := by
  have hch := form_add_pos cs χ hP i
  rw [map_add, form_b_of_black cs χ hP hi] at hch
  have hμ : μ < 1 := hP.mu_lt_one
  nlinarith

/-- `κ_i = B(α_i, b) > 0` for `i` white: `B(α_i, a + b) = κ_i (1 - μ) > 0` and `μ < 1`. -/
theorem kappa_pos_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = false) :
    0 < CoxeterMatrix.geometricForm M (simpleRoot i) b := by
  have hch := form_add_pos cs χ hP i
  rw [map_add, form_a_of_white cs χ hP hi] at hch
  have hμ : μ < 1 := hP.mu_lt_one
  nlinarith

theorem white_first_apply_add [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ}
    {μ : ℝ} (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) k) (a + b) =
      ((1 - 2 * μ) * F9.planeSeq μ k + F9.planeSeq μ (k + 1)) • a +
        (F9.planeSeq μ (k + 1) - F9.planeSeq μ k) • b := by
  cases k with
  | zero =>
    rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply, zero_add, F9.PlaneAlg.planeSeq_zero,
      F9.PlaneAlg.planeSeq_one]
    module
  | succ k =>
    have hA : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) (k + 1))
        (if Even (k + 1) then b else a) = F9.planeSeq μ (k + 1) • a + F9.planeSeq μ (k + 1 + 1) • b :=
      F9.PlaneAlg.altProd_apply_white' cs (Glue.toF9 χ) hP (k + 1)
    have hB : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) (k + 1))
        (if Even k then b else a) = -(F9.planeSeq μ k • a + F9.planeSeq μ (k + 1) • b) :=
      F9.Angle.altProd_apply_white_other cs (Glue.toF9 χ) hP k
    rw [F9.PlaneAlg.ite_even_succ] at hA
    have hrec : F9.planeSeq μ (k + 1 + 1) = 2 * μ * F9.planeSeq μ (k + 1) - F9.planeSeq μ k :=
      F9.PlaneAlg.planeSeq_add_two μ k
    have hab : a + b = (if Even k then a else b) + (if Even k then b else a) := by
      split_ifs
      · rfl
      · exact add_comm a b
    rw [hab, map_add, hA, hB, hrec]
    module

theorem black_first_apply_add [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ}
    {μ : ℝ} (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) k) (a + b) =
      (F9.planeSeq μ (k + 1) - F9.planeSeq μ k) • a +
        ((1 - 2 * μ) * F9.planeSeq μ k + F9.planeSeq μ (k + 1)) • b := by
  cases k with
  | zero =>
    rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply, zero_add, F9.PlaneAlg.planeSeq_zero,
      F9.PlaneAlg.planeSeq_one]
    module
  | succ k =>
    have hA : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) (k + 1))
        (if Even (k + 1) then a else b) = F9.planeSeq μ (k + 1 + 1) • a + F9.planeSeq μ (k + 1) • b :=
      F9.PlaneAlg.altProd_apply_black' cs (Glue.toF9 χ) hP (k + 1)
    have hB : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) (k + 1))
        (if Even k then a else b) = -(F9.planeSeq μ (k + 1) • a + F9.planeSeq μ k • b) :=
      F9.Angle.altProd_apply_black_other cs (Glue.toF9 χ) hP k
    rw [F9.PlaneAlg.ite_even_succ] at hA
    have hrec : F9.planeSeq μ (k + 1 + 1) = 2 * μ * F9.planeSeq μ (k + 1) - F9.planeSeq μ k :=
      F9.PlaneAlg.planeSeq_add_two μ k
    have hab : a + b = (if Even k then b else a) + (if Even k then a else b) := by
      split_ifs
      · exact add_comm a b
      · rfl
    rw [hab, map_add, hA, hB, hrec]
    module

/-- For `i` black (`d = true`, `w⁻¹ = c_w c_b ⋯`): `B(α_i, σ(w⁻¹)(a + b)) = κ_i (1 - μ) (u_k + u_{k+1})`. -/
theorem pair_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = true) (k : ℕ) :
    CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) k) (a + b)) =
      CoxeterMatrix.geometricForm M (simpleRoot i) a * (1 - μ) *
        (F9.planeSeq μ k + F9.planeSeq μ (k + 1)) := by
  rw [white_first_apply_add cs χ hP k, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    form_b_of_black cs χ hP hi]
  ring

/-- For `i` white (`d = false`, `w⁻¹ = c_b c_w ⋯`): `B(α_i, σ(w⁻¹)(a + b)) = κ_i (1 - μ) (u_k + u_{k+1})`. -/
theorem pair_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = false) (k : ℕ) :
    CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) k) (a + b)) =
      CoxeterMatrix.geometricForm M (simpleRoot i) b * (1 - μ) *
        (F9.planeSeq μ k + F9.planeSeq μ (k + 1)) := by
  rw [black_first_apply_add cs χ hP k, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    form_a_of_white cs χ hP hi]
  ring

theorem planePos_plane [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hS : Defs.SeqPos) (hQ : Defs.PairPos cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) : Defs.PlanePos cs χ := by
  obtain ⟨p, -, rfl⟩ := F9.Angle.angle' cs (Glue.toF9 χ) hP
  have hord : χ.order = p := (F9.Word.awWord_of_plane' cs (Glue.toF9 χ) hP).2
  have hp3 : 3 ≤ p := F9.Word.three_le_of_isPlane cs (Glue.toF9 χ) hP
  have hμ1 : Real.cos (Real.pi / p) < 1 := hP.mu_lt_one
  intro e k hk i hcol
  rw [hord] at hk
  have hu := hS p k hp3 hk
  refine hQ _ (Glue.apply_simpleRoot_mem_roots cs _ i) (a + b) (form_add_pos cs χ hP) ?_
  rw [form_apply_eq_form_inv cs, altProd_inv_colour cs χ e k (χ.colour i) hcol]
  cases hd : χ.colour i
  · rw [Bool.not_false, pair_white cs χ hP hd k]
    exact mul_pos (mul_pos (kappa_pos_white cs χ hP hd) (by linarith)) hu
  · rw [Bool.not_true, pair_black cs χ hP hd k]
    exact mul_pos (mul_pos (kappa_pos_black cs χ hP hd) (by linarith)) hu

end Plane

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem planePos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hS : Defs.SeqPos) (hQ : Defs.PairPos cs) : Defs.PlanePos cs χ := by
  classical
  rcases F9.Plane.exists_plane' cs hirr (Glue.toF9 χ) with h1 | ⟨a, b, μ, hP, -⟩
  · exact planePos_rankOne cs χ h1
  · exact planePos_plane cs χ hS hQ hP

end Exports

end PlanePos

end F26
