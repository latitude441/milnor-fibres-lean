/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Points
public import Library.ParkingComplex.Step72.Par
public import Library.ParkingComplex.Step44.Main

@[expose] public section

/-!
# The negative simple roots of a face

HAND PROOF. Let `N` be a set of nodes, `p` the product of the white reflections of `N`, and `ρ_i = R(-α_i)`. (1) `negpt`: for `i ∈ N`, `p x_(-α_i)` is
`-x_(ρ_i)` for `i` black and `x_(ρ_i)` for `i` white. The vector `x_(ρ_i)` has product `1/2` with `α_i` and `0` with the other simple roots. So the
product of all white reflections and `p` move it in the same way, and `x_(-α_i) = -x_(ρ_i)`, or `c_w x_(ρ_i) = p x_(ρ_i)`; and `p² = 1`. (2)
`fix_xv_of_vanish`: if the coordinates of `r` at `N` are `0`, then `p x_r = x_r`, because `B(α_k, x_r) = r_k/2 = 0` for each white `k ∈ N`. (3)
`perp_eq_span`: the space orthogonal to the `α_j`, `j ∉ N`, is the span of the `x_(ρ_i)`, `i ∈ N`: a vector is determined by its products with the
simple roots.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.NegPart

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem negpt [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (N : Finset B)
    {i : B} (hi : i ∈ N) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ N false) (xv χ (-simpleRoot i)) =
      if χ.colour i = true then -xv χ (rhoLev χ i) else xv χ (rhoLev χ i) := by
  obtain ⟨-, hB, hT⟩ := Points.point_ids cs χ i
  have hw : ∀ J : Finset B, F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J false) (xv χ (rhoLev χ i)) =
      xv χ (rhoLev χ i) - if i ∈ J ∧ χ.colour i = false then simpleRoot i else 0 := by
    intro J
    rw [Prim.prodOn_apply]
    congr 1
    split_ifs with h
    · rw [Finset.sum_eq_single i]
      · rw [hB i, if_pos rfl]
        norm_num
      · intro k _ hki
        rw [hB k, if_neg hki]
        simp
      · intro hi'
        exact absurd (Finset.mem_filter.mpr h) hi'
    · refine Finset.sum_eq_zero (fun k hk => ?_)
      obtain ⟨hkJ, hkw⟩ := Finset.mem_filter.mp hk
      have hki : k ≠ i := by
        rintro rfl
        exact h ⟨hkJ, hkw⟩
      rw [hB k, if_neg hki]
      simp
  by_cases hc : χ.colour i = true
  · rw [if_pos hc] at hT ⊢
    have hnw : ¬ (i ∈ N ∧ χ.colour i = false) := fun h => by simp [hc] at h
    rw [hT, map_neg, hw N, if_neg hnw, sub_zero]
  · rw [if_neg hc] at hT ⊢
    have hcw : χ.colour i = false := by simpa using hc
    have hu := hw Finset.univ
    rw [if_pos (show i ∈ Finset.univ ∧ χ.colour i = false from ⟨Finset.mem_univ i, hcw⟩)] at hu
    have hu' : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (rhoLev χ i)) =
        xv χ (rhoLev χ i) - simpleRoot i := hu
    rw [hT, hu', map_sub, hw N, if_pos (show i ∈ N ∧ χ.colour i = false from ⟨hi, hcw⟩),
      Prim.prodOn_apply_simpleRoot_self cs χ N false hi hcw]
    abel

theorem fix_xv_of_vanish [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (N : Finset B)
    (r : B →₀ ℝ) (hr : ∀ i ∈ N, r i = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ N false) (xv χ r) = xv χ r := by
  rw [Prim.prodOn_apply, sub_eq_self]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  obtain ⟨hkN, hkw⟩ := Finset.mem_filter.mp hk
  rw [(F44.form_xv cs χ r).1 k hkw, hr k hkN]
  simp

theorem perp_eq_span [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (N : Finset B) :
    ((⨅ j ∈ Nᶜ, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) : Submodule ℝ (B →₀ ℝ)) =
      Submodule.span ℝ ((fun i => xv χ (rhoLev χ i)) '' (N : Set B)) := by
  have hB : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (rhoLev χ i)) =
      if j = i then 1 / 2 else 0 := fun i => (Points.point_ids cs χ i).2.1
  apply le_antisymm
  · intro v hv
    rw [Prim.mem_perp_iff] at hv
    have hdec : v = ∑ i ∈ N, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • xv χ (rhoLev χ i) := by
      refine F59.BaseApi.eq_of_form_simpleRoot cs (fun j => ?_)
      rw [map_sum]
      by_cases hj : j ∈ N
      · rw [Finset.sum_eq_single j]
        · rw [map_smul, hB j j, if_pos rfl, smul_eq_mul]
          ring
        · intro k _ hkj
          rw [map_smul, hB k j, if_neg (Ne.symm hkj), smul_zero]
        · intro hj'
          exact absurd hj hj'
      · rw [hv j (Finset.mem_compl.mpr hj)]
        refine (Finset.sum_eq_zero (fun k hk => ?_)).symm
        have hkj : j ≠ k := fun h => hj (h ▸ hk)
        rw [map_smul, hB k j, if_neg hkj, smul_zero]
    rw [hdec]
    refine Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i ∈ N := Finset.mem_coe.mp hi
    dsimp only
    rw [SetLike.mem_coe, Prim.mem_perp_iff]
    intro j hj
    have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h ▸ hi')
    rw [hB i j, if_neg hji]

end F72.NegPart
