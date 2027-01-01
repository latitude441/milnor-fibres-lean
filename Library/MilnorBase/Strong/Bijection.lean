/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Strong.Range
public import Library.MilnorBase.Strong.RangeConclusion
public import Library.MilnorBase.Strong.EverySystem
public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength
public import Library.MilnorBase.Koszul.DeformationForParking
public import Library.MilnorBase.Koszul.DualityForParking

@[expose] public section

/-!
# The bijection alone gives the strong form

HAND PROOF. Let `T` be a system of degree `D = k h + 1`. The multiplicities of its fixed points have the sum `D^n`. So, if `T`
has `D^n` fixed points, each multiplicity is `1`, that is, each fixed point is simple. The set of the parking functions has
`D^n` elements; this follows from the Intermediate Conjecture for one system. So an equivariant bijection from the parking
functions to the fixed points gives the number `D^n`, and all fixed points are simple. So the form of the conjecture that
asks only for the bijection is equivalent to the strong form. With the theorem on the range, it holds if and only if
`n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd.

FIDELITY. The file gives, for the form with the bijection only, the statement of the theorem on the range (Theorem 1.1, proved
as Theorem 12.1) of the paper "The exact range of the Strong Parking Conjecture for real reflection groups". Here `k = m + 1`.
-/

open MvPolynomial Module Matrix

namespace PARKSTRONGBIJ

variable {n : ℕ}

/-- a system with `D ^ n` fixed points has only simple fixed points -/
theorem simple_of_count {D : ℕ} (hD : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0)
    (hc : (ComplexParking.VT T).ncard = D ^ n) : ∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1 := by
  classical
  have := (PARKDEGEN.quot_finrank hD hT h0).1
  have hZ := PARKDEGEN.VT_finite hD hT h0
  have h1 := PARKDEGEN.sum_mult hD hT h0
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ, ← hc, Set.ncard_eq_toFinset_card _ hZ] at h1
  have h2 : ∀ v ∈ hZ.toFinset, 1 ≤ PARKDEGEN.mult T v := fun v hv => PARKDEGEN.mult_pos (hZ.mem_toFinset.mp hv)
  have h3 : ∑ v ∈ hZ.toFinset, 1 = ∑ v ∈ hZ.toFinset, PARKDEGEN.mult T v := by rw [h1]; simp
  intro v hv
  exact ((Finset.sum_eq_sum_iff_of_le h2).mp h3 v (hZ.mem_toFinset.mpr hv)).symm

/-- the Strong Conjecture for `W`, `c` and `k = m + 1` as the paper says it: for every system of degree `k h + 1` there is a bijection of the fixed points with `Park_c(k)` that commutes with `W` and with the cyclic group. No word on the count or on simple points -/
def StrongBij (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ) : Prop :=
  ∀ θ, PARKSTRONG.Choice W c m θ → GSTRONG.ParkIso W c m θ

/-- the bijection alone gives the three clauses -/
theorem strongBij_iff_strong (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ) (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) :
    StrongBij W c m ↔ PARKSTRONG.Strong W c m := by
  refine ⟨fun h θ hθ => ?_, fun h θ hθ => (h θ hθ).2.2⟩
  have hD := PARKDEGEN.deg_two (orderOf_pos_iff.mpr (by have : Finite W := hW.fin; exact isOfFinOrder_of_finite c)) m
  have hP : (C86.RPark W c (m + 1)).ncard = ((m + 1) * orderOf c + 1) ^ n := by
    obtain ⟨θ0, a, z, f, e, -, s, Φ, h1, -⟩ := C86.unit_RHOINT _ W c m hW hc
    rw [← (PARKRANGE.conclusion_of_simple hW hc ⟨a, z, f, e⟩ s).1, ← h1.image_eq, h1.injOn.ncard_image]
  have hcount : (C86.VT θ).ncard = ((m + 1) * orderOf c + 1) ^ n := by
    obtain ⟨Φ, b, -⟩ := h θ hθ
    rw [← hP, ← b.image_eq, b.injOn.ncard_image]
  refine ⟨hcount, fun x hx => ?_, h θ hθ⟩
  rw [GSTRONG.VT_eq] at hcount hx
  have := (PARKDEGEN.quot_finrank hD hθ.hom hθ.zero).1
  exact (PARKDEGEN.det_iff θ x).mp ((PARKDEGEN.mult_eq_one_iff hx).mp (simple_of_count hD hθ.hom hθ.zero hcount x hx))

/-- **the bijection-only form**: it holds if and only if `n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd (`k = m + 1`) -/
theorem strongBij_iff (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ) (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) :
    StrongBij W c m ↔ PARKRANGE.InRange n (m + 1) (orderOf c) := (strongBij_iff_strong W c m hW hc).trans (PARKRANGE.strong_iff W c m hW hc)

end PARKSTRONGBIJ
