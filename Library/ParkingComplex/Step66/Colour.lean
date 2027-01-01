/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step59.BaseApi
public import Library.ParkingComplex.Step41.Main

@[expose] public section

/-!
# The products of one colour on simple roots and on fundamental weights

HAND PROOF. Let `c_e` be the product of the simple reflections of the colour `e`, `c_e v = v - ∑ 2 B(α_j, v) α_j` over the nodes `j` of this colour.
It is its own inverse. For `k` of the colour `e`, `c_e α_k = -α_k`, because the simple roots of one colour are orthogonal and `B(α_k, α_k) = 1`. For a
node `i` of the other colour the fundamental weight `ω_i` is orthogonal to all `α_j` in the sum, so `c_e ω_i = ω_i`. The last statement says that
`B(ω_i, v)` is the coordinate `v_i`; both sides are linear in `v` and agree on simple roots.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F66

namespace Colour

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prod_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    (χ.prod e)⁻¹ = χ.prod e :=
  inv_eq_of_mul_eq_one_right (F49.BaseApi.prod_mul_self16 cs χ e)

theorem prod_simpleRoot_of_colour [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B)
    (hk : χ.colour k = e) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (F16.simpleRoot k) = -F16.simpleRoot k := by
  rw [F49.BaseApi.prod_apply16 cs χ e]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
      (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (F16.simpleRoot k)) • F16.simpleRoot j =
        (2 : ℝ) • F16.simpleRoot k := by
    rw [Finset.sum_eq_single k]
    · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
    · intro j hj hjk
      rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hjk
        (by rw [(Finset.mem_filter.1 hj).2, hk]), mul_zero, zero_smul]
    · intro hk'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) hk'
  rw [hsum, two_smul]
  abel

theorem prod_fundWt_of_colour_ne [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (e : Bool) (i : B) (hi : χ.colour i ≠ e) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i := by
  rw [F49.BaseApi.prod_apply16 cs χ e]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
      (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (ω i)) • F16.simpleRoot j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact hi (Finset.mem_filter.1 hj).2
    rw [hω i j, ite_eq_right hji, mul_zero, zero_smul]
  rw [hsum, sub_zero]

theorem form_fundWt_apply [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (i : B) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (ω i) v = v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, Finsupp.add_apply]
  | single j r =>
    rw [F59.BaseApi.bh_single_eq_smul, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm, hω i j,
      Finsupp.smul_apply, smul_eq_mul]
    unfold F16.simpleRoot
    by_cases h : j = i
    · subst h
      simp
    · rw [ite_eq_right h, Finsupp.single_eq_of_ne (Ne.symm h)]

end Colour

end F66
