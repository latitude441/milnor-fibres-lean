/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.MainOpt
public import Library.ParkingComplex.Step41.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Orth
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.BaseApi

@[expose] public section

/-!
# Fundamental weights and longest elements

HAND PROOF. The file collects basic facts in the notation that is needed. The simple roots are different from each other and from all negative simple
roots; `B(u, w x) = B(w⁻¹ u, x)`. Fundamental weights exist, and the elements that fix the weights `ω_t`, `t ∈ T`, are the parabolic subgroup of the
complement of `T`; both are from an earlier file. A vector is determined by its products with the simple roots, because the form is positive definite:
a vector orthogonal to all simple roots is orthogonal to itself. For a set `K` of nodes, the longest element of `W_K` is an involution in `W_K` and
sends `α_i` to `-α_(i*)`, where `i ↦ i*` is an involution of `K`; these facts are from an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F59.BaseApi

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- helper: `single k a = a • α_k`. -/
theorem bh_single_eq_smul (k : B) (a : ℝ) : Finsupp.single k a = a • F16.simpleRoot k := by
  unfold F16.simpleRoot
  rw [Finsupp.smul_single_one]

/-- helper: `α_i ≠ -α_k`. -/
theorem bh_simpleRoot_ne_neg (i k : B) : F16.simpleRoot i ≠ -F16.simpleRoot k := by
  classical
  intro h
  have h1 : (F16.simpleRoot i : B →₀ ℝ) i = (-F16.simpleRoot k : B →₀ ℝ) i := by rw [h]
  rw [Finsupp.neg_apply] at h1
  unfold F16.simpleRoot at h1
  rw [Finsupp.single_eq_same, Finsupp.single_apply] at h1
  split_ifs at h1 <;> norm_num at h1

/-- helper: the simple roots are distinct. -/
theorem bh_simpleRoot_injective : Function.Injective (F16.simpleRoot : B → B →₀ ℝ) := by
  intro i j h
  unfold F16.simpleRoot at h
  exact Finsupp.single_left_injective one_ne_zero h

/-- helper: `B(u, σ(w) x) = B(σ(w⁻¹) u, x)`. -/
theorem bh_form_sigma_right (cs : CoxeterSystem M W) (w : W) (u x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs w x) =
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs w⁻¹ u) x := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs w⁻¹ u
    (F16.CoxeterSystem.geometricRepresentation cs w x), F16.Glue.geometricRepresentation_inv_apply_apply]

end Helpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem exists_isFundWt [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundWt M ω :=
  F8.exists_isFundamentalWeights cs

theorem eq_of_form_simpleRoot [Finite W] (cs : CoxeterSystem M W) {x y : B →₀ ℝ}
    (h : ∀ j, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) x =
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) y) : x = y := by
  have hd : ∀ j, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (x - y) = 0 := by
    intro j
    rw [map_sub, h j, sub_self]
  have hlin : F16.CoxeterMatrix.geometricForm M (x - y) = 0 := by
    apply Finsupp.lhom_ext
    intro j b
    rw [LinearMap.zero_apply, bh_single_eq_smul, map_smul, F16.Glue.geometricForm_comm, hd j, smul_zero]
  by_contra hne
  have hpos : 0 < F16.CoxeterMatrix.geometricForm M (x - y) (x - y) :=
    F8.geometricForm_pos cs (x - y) (sub_ne_zero.mpr hne)
  rw [hlin, LinearMap.zero_apply] at hpos
  exact lt_irrefl 0 hpos

theorem fixer_fundWt [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, F16.CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ F16.parabolic cs Tᶜ :=
  F8.fixer_fundamentalWeights cs hω T w

/-- (B2a) `ι_K` maps `K` into `K` (finite `W`). -/
theorem opp_mem [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    F16.opp cs K i ∈ K :=
  (F13.longest_simpleRoot_parabolic cs K inferInstance hi).1

/-- (B2b) `σ(w₀(K)) α_i = -α_{ι_K i}` for `i ∈ K` (finite `W`). -/
theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs K) (F16.simpleRoot i) =
      -F16.simpleRoot (F16.opp cs K i) :=
  (F13.longest_simpleRoot_parabolic cs K inferInstance hi).2

/-- (B2c) `w₀(K) ∈ W_K` (finite `W`). -/
theorem longest_mem [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    F16.longest cs K ∈ F16.parabolic cs K :=
  (F13.Glue.longest_spec cs K inferInstance).1

/-- (B2d) `w₀(K)` is an involution (finite `W`). -/
theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    F16.longest cs K * F16.longest cs K = 1 :=
  F13.Glue.longest_mul_self cs K inferInstance

/-- (B2e) `ι_K` is an involution on `K` (finite `W`). -/
theorem opp_opp [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    F16.opp cs K (F16.opp cs K i) = i :=
  (F13.Glue.opp_spec cs K inferInstance).2.1 i hi

end Exports

end F59.BaseApi
