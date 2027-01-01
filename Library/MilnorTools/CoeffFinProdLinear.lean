/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.PositiveDimIffMoved
public import Library.MilnorTools.NegOnePowMulEvalNeg
public import Library.MilnorTools.MarkedChamberCoordinates
public import Library.MilnorTools.FlatIffMemMeets
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The flags of flats are finitely many

HAND PROOF. The file gives definitions and small facts on flats and flags. The main fact is `finite_flags`: the saturated flags of length k of flats at X are finitely many. The arrangement is finite, so it has finitely many flats (`flats_finite`). A flag of length k is a function from k + 1 indices to this finite set, and a function is determined by its values.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXP2T2ABAux

open Finset F1 F16 Polynomial

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

local notation "dim" => Module.finrank ℝ

private theorem finite_flags (X : Space) (k : ℕ) :
    {Q : Fin (k + 1) → Space | P2C12.IsSatFlag cs X k Q}.Finite := by
  classical
  let flatFintype : Fintype {Y : Space | P2T1.IsFlat cs Y} := (HXP1FLMAux.flats_finite cs).fintype
  refine (Set.finite_range (fun Q : Fin (k + 1) → {Y : Space | P2T1.IsFlat cs Y} =>
    fun i => (Q i).val)).subset ?_
  intro Q hQ
  exact ⟨fun i => ⟨Q i, hQ.1 i⟩, rfl⟩

open private roots_finite loc_bot localized_mobius restricted_chi region_count_eq from Library.MilnorTools.RestrictedFlatSetEq

end HXP2T2ABAux
