/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Library.ThirdParty.Algebra.Homology.EulerCharacteristic.ChainComplex
public import Library.ThirdParty.AlgebraicTopology.Cellular.Projective

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Cellular/EulerCharacteristic/Basic.lean). -/

public section

noncomputable section

open CategoryTheory Limits Module Topology Topology.RelCWComplex DirectSum

universe w u

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The **Euler characteristic** of a relative CW complex `(C, D)`: the alternating count
`∑ₙ (-1)ⁿ · #(n-cells)` of its relative cells.  It is meant for finite complexes, where the sum has
finite support; for an absolute CW complex it is the Euler characteristic of `C`. -/
def cwEulerChar : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (cell C n)

theorem cwEulerChar_def : cwEulerChar C = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (cell C n) :=
  (rfl)

/-- The alternating cell count of a complex with no cells in dimensions `n ≥ N` is the finite sum
`∑_{n < N} (-1)ⁿ · #(n-cells)`. -/
theorem cwEulerChar_eq_sum_range {N : ℕ} (h : ∀ n, N ≤ n → IsEmpty (cell C n)) :
    cwEulerChar C = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card (cell C n) :=
  finsum_eq_sum_of_support_subset _ fun n hn ↦ by
    by_contra hN
    have := h n (by simpa using hN)
    simp at hn

variable [T2Space X]

section Ring

variable {k : Type u} [Ring k] (M : ModuleCat.{w} k)

open scoped Classical in
/-- The cellular chain group in degree `n`, as a `k`-module, is the direct sum of one copy of `M`
for each `n`-cell. -/
private def cellularChainGroupLinearEquiv (n : ℕ) :
    (cellularChainGroup C M n : ModuleCat k) ≃ₗ[k] ⨁ _ : cell C n, M :=
  (cellularChainGroupIso C M n ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv

/-- With finitely generated coefficients, the cellular chain group in a degree with finitely many
cells is finitely generated. -/
instance finite_cellularChainGroup [Module.Finite k M] (n : ℕ) [Finite (cell C n)] :
    Module.Finite k (cellularChainGroup C M n : ModuleCat k) :=
  .equiv (cellularChainGroupLinearEquiv C M n).symm

/-- For free coefficients `M`, the cellular chain group in degree `n` satisfies
`finrank = Nat.card (cell C n) * finrank k M`. No finiteness is assumed: if there are infinitely
many `n`-cells or `M` is not finitely generated, both sides are `0` by the conventions for
`Module.finrank` and `Nat.card`. -/
theorem finrank_cellularChainGroup [StrongRankCondition k] [Module.Free k M] (n : ℕ) :
    finrank k (cellularChainGroup C M n : ModuleCat k) = Nat.card (cell C n) * finrank k M := by
  rw [(cellularChainGroupLinearEquiv C M n).finrank_eq, Module.finrank, rank_directSum,
    Cardinal.sum_const, Cardinal.toNat_mul, Cardinal.toNat_lift, Cardinal.toNat_lift,
    Module.finrank, Nat.card]

/-- For free coefficients `M`, the degree-`i` term of the cellular chain complex satisfies
`finrank = Nat.card (cell C i) * finrank k M`. No finiteness is assumed: if there are infinitely
many `i`-cells or `M` is not finitely generated, both sides are `0`. -/
theorem finrank_cellularChainComplex_X [StrongRankCondition k] [Module.Free k M] (i : ℕ) :
    finrank k ((cellularChainComplex C M).X i) = Nat.card (cell C i) * finrank k M := by
  rw [cellularChainComplex_X, finrank_cellularChainGroup]

/-- For free coefficients `M`, the Euler characteristic `∑ᶠ i, (-1)ⁱ · finrank k (Cᵢ)` of the
cellular chain complex is `finrank k M · cwEulerChar C`. No finiteness is assumed: both sides are
sums over all degrees with the `finsum` convention (an infinite support gives `0`), and it is the
expected identity when `M` is finitely generated and every degree has finitely many cells, with
finitely many nonempty degrees. -/
theorem eulerChar_cellularChainComplex [StrongRankCondition k] [Module.Free k M] :
    (cellularChainComplex C M).eulerChar =
      finrank k M * cwEulerChar C := by
  rw [HomologicalComplex.eulerChar, GradedObject.eulerChar, cwEulerChar, mul_finsum]
  refine finsum_congr fun i ↦ ?_
  rw [finrank_cellularChainComplex_X]
  simp only [ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]
  push_cast
  ring

/-- Over a noetherian ring, with finitely generated coefficients, the cellular homology in a degree
with finitely many cells is finitely generated. -/
theorem finite_cellularHomology [IsNoetherianRing k] [Module.Finite k M] (n : ℕ)
    [Finite (cell C n)] : Module.Finite k ((cellularChainComplex C M).homology n) :=
  have : Module.Finite k ((cellularChainComplex C M).sc n).X₂ := by
    rw [HomologicalComplex.shortComplexFunctor_obj_X₂, cellularChainComplex_X]
    infer_instance
  ((cellularChainComplex C M).sc n).finite_homology

end Ring

variable {k : Type w} [DivisionRing k] (M : ModuleCat.{w} k) [Module.Finite k M]

/-- The degree-`i` term of the cellular chain complex is finite-dimensional when there are finitely
many `i`-cells. -/
theorem finite_cellularChainComplex_X (i : ℕ) [Finite (cell C i)] :
    Module.Finite k ((cellularChainComplex C M).X i) := by
  rw [cellularChainComplex_X]
  infer_instance

/-- **Euler--Poincaré for a finite relative CW complex.**  The alternating sum of the dimensions
of the cellular homology groups of a finite relative CW complex, with coefficients in a
finite-dimensional module `M`, is `dim M` times the alternating count of its cells. -/
theorem homologyEulerChar_cellularChainComplex [RelCWComplex.Finite C] :
    (cellularChainComplex C M).homologyEulerChar =
      finrank k M * cwEulerChar C := by
  have (i : ℕ) :=
    have := FiniteType.finite_cell (C := C) (D := D) i
    finite_cellularChainComplex_X C M i
  rw [← ChainComplex.eulerChar_eq_homologyEulerChar _
      (by simpa only [cellularChainComplex_X] using eventually_isZero_cellularChainGroup C M),
    eulerChar_cellularChainComplex]

end TauCeti
