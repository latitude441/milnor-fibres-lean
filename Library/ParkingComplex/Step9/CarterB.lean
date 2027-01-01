/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Defs
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Reduced products of reflections and independent roots

HAND PROOF. The theorem says that a product `t_1 ⋯ t_k` of reflections with the roots `β_1, ..., β_k` has the reflection length `k` exactly when the
roots are linearly independent. By the formula of Carter (a hypothesis here) the length is the dimension of the range of `w - 1`. (1) `exists_coeff`:
`w x = x - ∑ c_j β_j` for some coefficients, by induction on `k`, removing the first factor; and one can take them such that if all `c_j` are `0`, all
products `B(β_j, x)` are `0`. So the range lies in the span of the roots, which has dimension at most `k`; if the length is `k`, the roots are
independent. (2) If the roots are independent and `w x = x`, all `c_j` are `0`, so `x` is orthogonal to all `β_j`. So the fixed space lies in the
orthogonal space of the span, which has dimension `n - k`, and the range has dimension at least `k`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.CarterB

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- (R) The reflection `t` with positive root `β` acts by `σ(t) v = v - 2 B(β, v) β`. -/
theorem apply_of_isPosRootOf (cs : CoxeterSystem M W) {t : W} {β : B →₀ ℝ}
    (h : IsPosRootOf cs t β) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs t v =
      v - (2 * CoxeterMatrix.geometricForm M β v) • β := by
  obtain ⟨-, u, i, hu, rfl⟩ := h
  rw [Glue.geometricRepresentation_conj_apply cs u i v, hu]

/-- Carter's Lemma 3 (internal form): for reflections `t j` acting by `v ↦ v - 2 B(β_j, v) β_j` and every `x`,
there are coefficients `c` with `σ(t_0 ⋯ t_{k-1}) x = x - Σ_j c_j β_j`, and if every `c_j` is `0` then every
`B(β_j, x)` is `0`. By induction on `k`, peeling off `t_0`. -/
theorem exists_coeff (cs : CoxeterSystem M W) :
    ∀ (k : ℕ) (t : Fin k → W) (β : Fin k → B →₀ ℝ),
      (∀ j v, CoxeterSystem.geometricRepresentation cs (t j) v =
        v - (2 * CoxeterMatrix.geometricForm M (β j) v) • β j) →
      ∀ x : B →₀ ℝ, ∃ c : Fin k → ℝ,
        CoxeterSystem.geometricRepresentation cs (List.ofFn t).prod x = x - ∑ j, c j • β j ∧
        ((∀ j, c j = 0) → ∀ j, CoxeterMatrix.geometricForm M (β j) x = 0) := by
  intro k
  induction k with
  | zero =>
    intro t β _ x
    refine ⟨fun _ => 0, ?_, fun _ j => j.elim0⟩
    simp only [List.ofFn_zero, List.prod_nil, Glue.geometricRepresentation_one_apply,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  | succ k ih =>
    intro t β hR x
    obtain ⟨c', hc', hz'⟩ :=
      ih (fun j => t j.succ) (fun j => β j.succ) (fun j v => hR j.succ v) x
    refine ⟨Fin.cons (2 * CoxeterMatrix.geometricForm M (β 0)
      (CoxeterSystem.geometricRepresentation cs (List.ofFn fun j => t j.succ).prod x)) c', ?_, ?_⟩
    · rw [List.ofFn_succ, List.prod_cons, Glue.geometricRepresentation_mul_apply, hR 0,
        Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hc']
      abel
    · intro hc j
      have h0 := hc 0
      rw [Fin.cons_zero] at h0
      have hc'0 : ∀ j, c' j = 0 := fun j => by
        have := hc j.succ
        rwa [Fin.cons_succ] at this
      have hyx : CoxeterSystem.geometricRepresentation cs (List.ofFn fun j => t j.succ).prod x = x := by
        rw [hc']
        simp only [hc'0, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hyx] at h0
      refine Fin.cases ?_ (fun j => hz' hc'0 j) j
      linarith

theorem carter_reduced_iff' [Finite W] (cs : CoxeterSystem M W) (hcarter : CarterRank cs) {k : ℕ}
    (t : Fin k → W) (β : Fin k → B →₀ ℝ) (hβ : ∀ j, IsPosRootOf cs (t j) (β j)) :
    reflLength cs (List.ofFn t).prod = k ↔ LinearIndependent ℝ β := by
  classical
  have : Finite B := Glue.finite_index cs
  have hR : ∀ j v, CoxeterSystem.geometricRepresentation cs (t j) v =
      v - (2 * CoxeterMatrix.geometricForm M (β j) v) • β j :=
    fun j v => apply_of_isPosRootOf cs (hβ j) v
  have hrange : LinearMap.range (CoxeterSystem.geometricRepresentation cs (List.ofFn t).prod -
      LinearMap.id) ≤ Submodule.span ℝ (Set.range β) := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    obtain ⟨c, hc, -⟩ := exists_coeff cs k t β hR x
    rw [LinearMap.sub_apply, LinearMap.id_apply, hc]
    have hneg : x - ∑ j, c j • β j - x = -∑ j, c j • β j := by abel
    rw [hneg]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hdS := Submodule.finrank_mono hrange
  have hSk : Module.finrank ℝ (Submodule.span ℝ (Set.range β)) ≤ k := by
    have h := finrank_range_le_card (R := ℝ) β
    rw [Fintype.card_fin] at h
    exact h
  rw [hcarter (List.ofFn t).prod]
  constructor
  ·
    intro hd
    have hS : Module.finrank ℝ (Submodule.span ℝ (Set.range β)) = k := by omega
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact hS.symm
  ·
    intro hli
    have hSk' : Module.finrank ℝ (Submodule.span ℝ (Set.range β)) = k := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hdisj : Disjoint (LinearMap.ker (CoxeterSystem.geometricRepresentation cs (List.ofFn t).prod -
        LinearMap.id)) (Submodule.span ℝ (Set.range β)) := by
      rw [Submodule.disjoint_def]
      intro x hxker hxS
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hxker
      obtain ⟨c, hc, hz⟩ := exists_coeff cs k t β hR x
      rw [hxker] at hc
      have hsum : ∑ j, c j • β j = 0 := sub_eq_self.mp hc.symm
      have hc0 : ∀ j, c j = 0 := Fintype.linearIndependent_iff.mp hli c hsum
      have hperp := hz hc0
      have hle : Submodule.span ℝ (Set.range β) ≤
          LinearMap.ker (LinearMap.flip (CoxeterMatrix.geometricForm M) x) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
        exact hperp j
      have hxx : CoxeterMatrix.geometricForm M x x = 0 := by
        have h := hle hxS
        rwa [LinearMap.mem_ker, LinearMap.flip_apply] at h
      by_contra hne
      exact (Glue.geometricForm_pos cs x hne).ne' hxx
    have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdisj
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (CoxeterSystem.geometricRepresentation cs (List.ofFn t).prod - LinearMap.id)
    omega

end F9.CarterB
