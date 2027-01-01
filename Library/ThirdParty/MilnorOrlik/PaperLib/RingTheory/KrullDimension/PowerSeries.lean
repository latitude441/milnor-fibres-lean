/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: PaperLib (github.com/google-deepmind/formal-papers), commit 91adefe6, file PaperLib/RingTheory/KrullDimension/PowerSeries.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.PowerSeries
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.Quotient
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.PowerSeries.Ideal
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.RegularLocalRing.PowerSeries

@[expose] public section

section

namespace MvPowerSeries

section Semiring

variable {σ R : Type*} [Semiring R]

end Semiring

section Ring

variable {σ R : Type*} [Ring R]

end Ring

end MvPowerSeries

namespace PowerSeries

section Ring

variable {R : Type*} [Ring R]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

end CommRing

end PowerSeries

namespace MvPowerSeries

section MaximalSpectrum

variable {σ R : Type*} [CommRing R]

end MaximalSpectrum

end MvPowerSeries

namespace PowerSeries

section MaximalSpectrum

variable {R : Type*} [CommRing R]

end MaximalSpectrum

end PowerSeries

namespace MvPowerSeries

section LowerBounds

variable {σ R : Type*} [CommRing R]

/-- Over any commutative ring `R`, a multivariate formal power series ring in an empty index type
has the same Krull dimension as `R`. -/
@[simp]
theorem ringKrullDim_of_isEmpty [IsEmpty σ] :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R :=
  ringKrullDim_eq_of_ringEquiv (isEmptyEquiv σ R).toRingEquiv

end LowerBounds

end MvPowerSeries

namespace PowerSeries

section Noetherian

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

end Noetherian

end PowerSeries

namespace MvPowerSeries

section OptionConstantCoeff

variable {σ τ R : Type*} [CommRing R]

end OptionConstantCoeff

section Noetherian

variable {σ R : Type*} [CommRing R] [IsNoetherianRing R]

/-- Over any Noetherian commutative ring `R` and finite variable index type `σ`,
`ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Nat.card σ`. -/
@[simp]
theorem ringKrullDim_of_isNoetherianRing_of_finite [Finite σ] :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Nat.card σ := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    convert ← ih using 1
    · exact ringKrullDim_eq_of_ringEquiv (renameEquiv R e).toRingEquiv
    · rw [Nat.card_congr e]
  | h_empty => simp
  | h_option ih =>
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
      ← add_assoc] at ih ⊢
    rw [ringKrullDim_eq_of_ringEquiv (optionEquivLeft _ R).toRingEquiv,
      PowerSeries.ringKrullDim_of_isNoetherianRing, ih]

end Noetherian

section RegularAndCorollaries

/-- Multivariate formal power series in finitely many variables over a regular local ring form a
regular local ring. -/
instance instIsRegularLocalRing {σ R : Type*} [CommRing R] [IsRegularLocalRing R] [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e _ =>
    exact IsRegularLocalRing.of_ringEquiv (renameEquiv R e).toRingEquiv
  | h_empty =>
    exact IsRegularLocalRing.of_ringEquiv (isEmptyEquiv _ R).toRingEquiv.symm
  | h_option _ =>
    exact IsRegularLocalRing.of_ringEquiv (optionEquivLeft _ R).toRingEquiv.symm

end RegularAndCorollaries

end MvPowerSeries

section Witnesses

open scoped PowerSeries

end Witnesses
