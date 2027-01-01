/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/RegularLocalRing/PowerSeries.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.PowerSeries
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.PowerSeries.Ideal

@[expose] public section

section

namespace TauCeti

namespace PowerSeries

open _root_.PowerSeries IsLocalRing Ideal

variable {R : Type*} [CommRing R]

section IsLocalRing

variable [IsLocalRing R]

/-- The maximal ideal of `R⟦X⟧` over a local ring `R` consists of the series whose constant
coefficient lies in the maximal ideal of `R`. -/
theorem maximalIdeal_eq_comap_constantCoeff :
    maximalIdeal R⟦X⟧ = (maximalIdeal R).comap constantCoeff :=
  (maximalIdeal_comap (constantCoeff (R := R))).symm

/-- Over a local ring, the variable lies in the maximal ideal of the power series ring. -/
theorem X_mem_maximalIdeal : (X : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ := by
  simp [maximalIdeal_eq_comap_constantCoeff]

/-- The constant coefficients of the series in the maximal ideal of `R⟦X⟧` form the maximal ideal
of `R`. -/
@[simp]
theorem map_constantCoeff_maximalIdeal :
    (maximalIdeal R⟦X⟧).map constantCoeff = maximalIdeal R := by
  rw [maximalIdeal_eq_comap_constantCoeff, map_comap_of_surjective _ constantCoeff_surj]

/-- The maximal ideal of `R⟦X⟧` needs at most one generator more than that of `R`. -/
theorem spanFinrank_maximalIdeal_le :
    (maximalIdeal R⟦X⟧).spanFinrank ≤ (maximalIdeal R).spanFinrank + 1 := by
  simpa using spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem
    (X_mem_maximalIdeal (R := R))

end IsLocalRing

/-- **Power series over a regular local ring form a regular local ring.** A regular system of
parameters of `R` together with `X` is one of `R⟦X⟧` (`maximalIdeal_eq_span_insert_X`). -/
instance isRegularLocalRing [IsRegularLocalRing R] : IsRegularLocalRing R⟦X⟧ := by
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [ringKrullDim_of_isNoetherianRing,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast spanFinrank_maximalIdeal_le

section IsDiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R]

end IsDiscreteValuationRing

end PowerSeries

end TauCeti
