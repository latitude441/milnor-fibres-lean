/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: PaperLib (github.com/google-deepmind/formal-papers), commit 91adefe6, file PaperLib/AlgebraicGeometry/SingularityTheory/WeightedNullstellensatz.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.PaperLib.AlgebraicGeometry.SingularityTheory.WeightedHilbert
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

section

namespace MvPolynomial

section NullstellensatzLifting

/-- If every coordinate power `(X i) ^ N_i` lies in `jacobianIdeal g`, then `g` has finite
Milnor number. -/
theorem hasFiniteMilnorNumber_of_forall_exists_X_pow_mem {k σ : Type*} [Field k] [Finite σ]
    {g : MvPolynomial σ k} (h : ∀ i : σ, ∃ N : ℕ, (X i : MvPolynomial σ k) ^ N ∈ jacobianIdeal g) :
    HasFiniteMilnorNumber g := by
  classical
  cases nonempty_fintype σ
  choose N hN using h
  change RingTheory.HasFiniteMilnorNumber (MvPolynomial.pderiv (R := k)) g
  rw [RingTheory.hasFiniteMilnorNumber_iff_finite]
  let S : Finset (MilnorAlgebra g) :=
    (Finset.univ : Finset (∀ i : σ, Fin (N i))).image
      fun m ↦ mkMilnor g (∏ i : σ, X i ^ (m i : ℕ))
  refine Module.finite_def.mpr ⟨S, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨P, rfl⟩ := RingTheory.mkMilnor_surjective (MvPolynomial.pderiv (R := k)) g x
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  rw [show mkMilnor g (monomial e (P.coeff e)) = P.coeff e • mkMilnor g (monomial e (1 : k)) by
    rw [← AlgHom.map_smul_of_tower, smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  by_cases hlt : ∀ i : σ, e i < N i
  · let m : ∀ i : σ, Fin (N i) := fun i ↦ ⟨e i, hlt i⟩
    have hmon : (monomial e (1 : k) : MvPolynomial σ k) = ∏ i : σ, X i ^ (m i : ℕ) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact hmon ▸ Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
  · push Not at hlt
    obtain ⟨i, hi⟩ := hlt
    rw [RingTheory.mkMilnor_eq_zero_iff.mpr (monomial_mem_jacobianIdeal_of_X_pow_mem (hN i) hi 1)]
    exact Submodule.zero_mem _

/-- Over any algebraically closed extension `K / k`, if `zeroLocus K I ⊆ {0}` for an ideal
`I ⊆ k[X_i : i ∈ σ]` (`[Finite σ]`), then every variable power `(X i) ^ N_i` belongs to `I`. -/
theorem exists_X_pow_mem_of_zeroLocus_subset_zero {k K σ : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hzero : MvPolynomial.zeroLocus K I ⊆ {0}) (i : σ) :
    ∃ N : ℕ, (X i : MvPolynomial σ k) ^ N ∈ I := by
  have hmem : (X i : MvPolynomial σ k) ∈
      MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus K I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := hzero hx
    subst hx0; simp
  rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem

/-- If `zeroLocus K (jacobianIdeal g) ⊆ {0}` for an algebraically closed extension `K / k`, then
`g` has finite Milnor number. -/
theorem hasFiniteMilnorNumber_of_zeroLocus_subset_zero {k K σ : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ] {g : MvPolynomial σ k}
    (hzero : MvPolynomial.zeroLocus K (jacobianIdeal g) ⊆ {0}) :
    HasFiniteMilnorNumber g :=
  hasFiniteMilnorNumber_of_forall_exists_X_pow_mem
    (fun i ↦ exists_X_pow_mem_of_zeroLocus_subset_zero hzero i)

end NullstellensatzLifting

end MvPolynomial
