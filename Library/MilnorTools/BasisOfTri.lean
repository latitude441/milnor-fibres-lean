/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.RootCoordinateDetSq

@[expose] public section

/-!
# The fundamental weights are dual to the simple roots

HAND PROOF. `G` is the invariant form of a finite Coxeter group, and `G(α_i, α_i) = 1`. (1) `perp0`: if `G(α_j, x) = 0` for all `j`, then `G(y, x) = 0` for all `y` by linearity, so `G(x, x) = 0`. The form is positive definite, so `x = 0`. (2) `wt`: by (1) the linear map
`x ↦ (G(α_k, x))_k` is injective. Both spaces have the dimension `|B|`, so it is surjective, and there is a vector with the pairings of `ω_i`. The vector `ω_i = fundW M i` is defined by a choice among such vectors, so `2 G(α_j, ω_i)` is 1 for `j = i` and 0 for `j ≠ i`.
(3) `expand`: the difference `v - ∑_j 2 G(α_j, v) ω_j` has the pairing 0 with each `α_i` by (2). So it is 0 by (1).

FIDELITY. This is a support file. It states no printed result of the paper.
-/


namespace FUSSORBAux

open F1 F16 FUSS P1OF R3EVEN

attribute [local instance] FUSS.FussVtx.linearOrder

section Lat

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "O" => P1PAR.ZW M

include cs in
theorem perp0 (x : B →₀ ℝ) (h : ∀ j, G (simpleRoot j) x = 0) : x = 0 := by
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs x hne
  have h2 : ∀ y : B →₀ ℝ, G y x = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | single i c =>
      have : Finsupp.single i c = c • simpleRoot i := by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul, LinearMap.smul_apply, h, smul_zero]
  rw [h2] at h1; exact lt_irrefl _ h1

include cs in
theorem wt (i j : B) : 2 * G (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := by
  classical
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun k => G (simpleRoot k)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact perp0 cs x fun k => congrFun hx k
  have hsur : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card]
  have h : ∃ x : B →₀ ℝ, ∀ j : B, TWM.corootPair M x j = if j = i then 1 else 0 := by
    obtain ⟨x, hx⟩ := hsur fun k => if k = i then 1 / 2 else 0
    refine ⟨x, fun j => ?_⟩
    have h1 : G (simpleRoot j) x = if j = i then 1 / 2 else 0 := congrFun hx j
    unfold TWM.corootPair
    rw [F16.Glue.geometricForm_simpleRoot_self, F16.Glue.geometricForm_comm, h1]
    split_ifs <;> norm_num
  have key : TWM.corootPair M (TWM.fundW M i) j = if j = i then 1 else 0 := by
    have h2 := Classical.epsilon_spec h j
    unfold TWM.fundW
    convert h2
  unfold TWM.corootPair at key
  rwa [F16.Glue.geometricForm_simpleRoot_self, div_one, F16.Glue.geometricForm_comm] at key

include cs in
theorem expand (v : B →₀ ℝ) : v = ∑ j, (2 * G (simpleRoot j) v) • TWM.fundW M j := by
  rw [← sub_eq_zero]
  refine perp0 cs _ fun i => ?_
  have h : 2 * G (simpleRoot i) (∑ j, (2 * G (simpleRoot j) v) • TWM.fundW M j) = 2 * G (simpleRoot i) v := by
    rw [map_sum, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
      have := wt cs i i
      rw [ite_eq_left rfl] at this
      linear_combination (2 * G (simpleRoot i) v) * this
    · intro j _ hj
      rw [map_smul, smul_eq_mul]
      have := wt cs j i
      rw [ite_eq_right hj.symm] at this
      linear_combination (2 * G (simpleRoot j) v) * this
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [map_sub]; linarith

variable (hirr : IsIrreducible M)

end Lat

end FUSSORBAux
