/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.PositiveDimIffMoved
import Library.MilnorTools.NegOnePowMulEvalNeg
import Library.MilnorTools.MarkedChamberCoordinates
import Library.MilnorTools.FlatIffMemMeets
import Library.MilnorTools.RestrictedFlatSetEq
import Library.MilnorTools.IntervalRepresentative
import Library.MilnorTools.CardWXNeZero
import Library.MilnorTools.EGamGam
import Library.MilnorTools.LayerPositivity
import Library.MilnorTools.SubMemMov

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
