/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Prim
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.Orth
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step64.Xv

@[expose] public section

/-!
# The points of the negative simple roots

HAND PROOF. Let `ρ_i = R(-α_i)`; this is `α_i` for `i` black and `c_b α_i` for `i` white. (1) The products of the simple roots with `x_r` are given by
the coordinates of `r` (`Prim.coxOn_coord`). For `r = ρ_i` this gives `B(α_j, x_(ρ_i)) = 1/2` for `j = i` and `0` for `j ≠ i`, by cases on the colours
of `i` and `j`. (2) For `i` black `x_(-α_i) = -x_(ρ_i)`, because `x` is linear. For `i` white `x_(-α_i) = c_w x_(ρ_i)`, by the rule for `x` under one
colour product. (3) By (1), `B(x_(ρ_i), v) = v_i / 2`. With the rule `B(u, x_v) + B(x_u, v) = B(u, v)` and the invariance of the form this gives
`B(ρ_i, x_v) = -(c⁻¹ v)_i / 2` (`pair_identity`). The last two statements restate the rules for `x`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.Points

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem point_ids [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    Rphi χ (-simpleRoot i) = rhoLev χ i ∧
      (∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (rhoLev χ i)) = if j = i then 1 / 2 else 0) ∧
      xv χ (-simpleRoot i) =
        if χ.colour i = true then -xv χ (rhoLev χ i)
        else F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (rhoLev χ i)) := by
  have hsq : ∀ (b : Bool) (v : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs (χ.prod b)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v := by
    intro b v
    rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have hself : ∀ (b : Bool) (k : B), χ.colour k = b →
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (simpleRoot k) = -simpleRoot k := by
    intro b k hk
    exact Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ b (Finset.mem_univ k) hk
  have hsingle : ∀ k j : B, (simpleRoot k : B →₀ ℝ) j = if j = k then 1 else 0 := by
    intro k j
    simp [simpleRoot, Finsupp.single_apply, eq_comm]
  have hBjk : ∀ j k : B, χ.colour j = χ.colour k →
      F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = if j = k then 1 else 0 := by
    intro j k hjk
    by_cases h : j = k
    · subst h
      rw [F16.Glue.geometricForm_simpleRoot_self, if_pos rfl]
    · rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h hjk, if_neg h]
  have hB : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (rhoLev χ i)) =
      if j = i then 1 / 2 else 0 := by
    intro j
    have hc := Prim.coxOn_coord cs χ Finset.univ (rhoLev χ i) (xv χ (rhoLev χ i))
      (F44.Bridge.xv_sub cs χ (rhoLev χ i)) (Finset.mem_univ j)
    by_cases hi : χ.colour i = true
    · have hr : rhoLev χ i = simpleRoot i := by simp [rhoLev, hi]
      rw [hr] at hc ⊢
      rw [hsingle] at hc
      by_cases hj : χ.colour j = true
      · rw [if_pos hj, hBjk j i (hj.trans hi.symm)] at hc
        by_cases hji : j = i
        · simp only [if_pos hji] at hc
          rw [if_pos hji]
          linarith
        · simp only [if_neg hji] at hc
          rw [if_neg hji]
          linarith
      · have hji : j ≠ i := fun h => hj (h ▸ hi)
        rw [if_neg hj, if_neg hji] at hc
        rw [if_neg hji]
        linarith
    · have hr : rhoLev χ i =
          F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i) := by
        simp [rhoLev, hi]
      have hcoord : (rhoLev χ i) j = (if j = i then 1 else 0) -
          (if χ.colour j = true then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i)
            else 0) := by
        rw [hr, F44.Bridge.prod_apply, Finsupp.sub_apply, Prim.sum_smul_simpleRoot_apply, hsingle]
        simp [Finset.mem_filter]
      by_cases hj : χ.colour j = true
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        have hBr : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (rhoLev χ i) =
            -F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) := by
          rw [hr, ← F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ true), hself true j hj, map_neg,
            LinearMap.neg_apply]
        rw [if_pos hj, hBr, hcoord, if_pos hj, if_neg hji] at hc
        rw [if_neg hji]
        linarith
      · rw [if_neg hj, hcoord, if_neg hj] at hc
        by_cases hji : j = i
        · rw [if_pos hji] at hc
          rw [if_pos hji]
          linarith
        · rw [if_neg hji] at hc
          rw [if_neg hji]
          linarith
  refine ⟨Prim.Rphi_neg_simpleRoot χ i, hB, ?_⟩
  by_cases hi : χ.colour i = true
  · rw [if_pos hi, F44.Orth.xv_neg]
    simp [rhoLev, hi]
  · rw [if_neg hi]
    have hr : rhoLev χ i =
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i) := by
      simp [rhoLev, hi]
    rw [hr, (F44.Bridge.x_comm cs χ (simpleRoot i)).1, map_neg, hsq, F44.Orth.xv_neg]

theorem pair_identity [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (rhoLev χ i) (xv χ x) =
      -(1 / 2 : ℝ) * (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ x) i := by
  classical
  have hω := Prim.form_eq_half_coord (point_ids cs χ i).2.1
  have hρ := F44.Bridge.xv_sub cs χ (rhoLev χ i)
  have h1 : F16.CoxeterMatrix.geometricForm M (rhoLev χ i) (xv χ x) +
      F16.CoxeterMatrix.geometricForm M (xv χ (rhoLev χ i)) x =
        F16.CoxeterMatrix.geometricForm M (rhoLev χ i) x := by
    have h := (F64.Xv.xv_algebra cs χ).2.2.1 (rhoLev χ i) x
    rw [F16.Glue.geometricForm_comm (rhoLev χ i) (xv χ x)]
    linarith
  have h2 : F16.CoxeterMatrix.geometricForm M (rhoLev χ i) x =
      F16.CoxeterMatrix.geometricForm M (xv χ (rhoLev χ i)) x -
        F16.CoxeterMatrix.geometricForm M (xv χ (rhoLev χ i))
          (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ x) := by
    conv_lhs => rw [← hρ]
    rw [map_sub, LinearMap.sub_apply, F59.BaseApi.bh_form_sigma_right, inv_inv]
  rw [F16.Glue.geometricForm_comm (xv χ (rhoLev χ i)) x, hω,
    F16.Glue.geometricForm_comm (xv χ (rhoLev χ i)), hω] at h2
  rw [F16.Glue.geometricForm_comm (xv χ (rhoLev χ i)) x, hω] at h1
  linarith

theorem form_xv_add [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u (xv χ v) + F16.CoxeterMatrix.geometricForm M (xv χ u) v =
      F16.CoxeterMatrix.geometricForm M u v := by
  have h := (F64.Xv.xv_algebra cs χ).2.2.1 u v
  rw [F16.Glue.geometricForm_comm u (xv χ v)]
  linarith

theorem form_self_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M r (xv χ r) = (1 / 2 : ℝ) * F16.CoxeterMatrix.geometricForm M r r := by
  rw [F44.Orth.form_xv_self]
  ring

end F72.Points
