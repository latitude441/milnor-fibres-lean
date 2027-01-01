/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step59.BaseApi

@[expose] public section

/-!
# Products of commuting simple reflections, and a point of the open chamber

HAND PROOF. Two different simple reflections that commute have the label `2`, because the label is the order of the product; so their simple roots are
orthogonal. So for a set `T` of nodes with commuting reflections the product `p` acts by `p v = v - ∑_(k ∈ T) 2 B(α_k, v) α_k`, and `p² = 1`; both by
induction on `T`. The set of roots of a finite group is finite, because each root is `w α_i`. The sum of the fundamental weights has product `1` with
each simple root, so it is a point of the open chamber.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F70.Ncp

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem form_simpleRoot_eq_zero_of_commute (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    (h : Commute (cs.simple i) (cs.simple j)) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j) = 0 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [h.mul_pow, pow_two, pow_two, cs.simple_mul_simple_self, cs.simple_mul_simple_self, one_mul]
  have hdvd : M i j ∣ 2 := by
    rw [← F16.Glue.orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  have h0 : M i j ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by norm_num)
  have hle : M i j ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  have hM : M i j = 2 := by omega
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
  norm_num

theorem noncommProd_apply (cs : CoxeterSystem M W) (T : Finset B)
    (comm : (T : Set B).Pairwise (Function.onFun Commute cs.simple)) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (T.noncommProd cs.simple comm) v =
      v - ∑ k ∈ T, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, F16.Glue.geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have comm' : (S : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      comm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    have h0 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a)
        (∑ k ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      have hc : Commute (cs.simple a) (cs.simple k) :=
        comm (Finset.mem_coe.mpr (Finset.mem_insert_self a S)) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk)) hak
      rw [map_smul, form_simpleRoot_eq_zero_of_commute cs hak hc, smul_zero]
    have h1 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a)
        (v - ∑ k ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k) =
          F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, F16.Glue.geometricRepresentation_mul_apply,
      ih comm', F16.Glue.geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

theorem noncommProd_mul_self (cs : CoxeterSystem M W) (T : Finset B)
    (comm : (T : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    T.noncommProd cs.simple comm * T.noncommProd cs.simple comm = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, one_mul]
  | insert a S ha ih =>
    have comm' : (S : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      comm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    have hc : Commute (cs.simple a) (S.noncommProd cs.simple comm') :=
      Finset.noncommProd_commute S cs.simple comm' (cs.simple a) (fun k hk =>
        comm (Finset.mem_coe.mpr (Finset.mem_insert_self a S)) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk))
          (fun h => ha (h ▸ hk)))
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha]
    change cs.simple a * S.noncommProd cs.simple comm' * (cs.simple a * S.noncommProd cs.simple comm') = 1
    rw [hc.symm.mul_mul_mul_comm, cs.simple_mul_simple_self, ih comm', one_mul]

theorem roots_finite [Finite B] [Finite W] (cs : CoxeterSystem M W) : (F16.roots cs).Finite := by
  have h : F16.roots cs ⊆
      Set.range (fun p : W × B => F16.CoxeterSystem.geometricRepresentation cs p.1 (F16.simpleRoot p.2)) := by
    rintro v ⟨w, i, rfl⟩
    exact ⟨(w, i), rfl⟩
  exact (Set.finite_range _).subset h

theorem exists_openChamber [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    ∃ z : B →₀ ℝ, ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) z := by
  classical
  obtain ⟨ω, hω⟩ := F59.BaseApi.exists_isFundWt cs
  refine ⟨∑ i, ω i, fun j => ?_⟩
  have hω' : ∀ i, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (ω i) = if j = i then 1 else 0 :=
    fun i => hω i j
  rw [map_sum]
  simp only [hω', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  norm_num

end F70.Ncp
