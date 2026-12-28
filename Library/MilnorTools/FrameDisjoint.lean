/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.ForkAltProdZero
import Library.MilnorTools.ShellingOrder
import Library.MilnorTools.FormSimpleEmbPos
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.MapMemFacesPush
import Library.ParkingComplex.Step74.Main
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step39.Shared
import Library.ParkingComplex.Step16.OrbitApi
import Library.ParkingComplex.Step73.Main
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The value of a decoration at an almost positive root

HAND PROOF. For a finite irreducible `W` a decoration `k` is determined on the almost positive
roots: `k(a)` is the class modulo `2 (h + 2)` of the level index of `a` (`eq_kDec_of_isDecoration`
of the library). The index is less than `2 (h + 2)`, so the representative of the class `k(a)` is
the index itself.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

open Finset

open Finset

open Finset

open Finset

open Finset

namespace SGC

open F1 F16 F74 ROTCM

open HXT41 (levIdx)

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "gf" => F16.CoxeterMatrix.geometricForm

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem kval (hM : IsIrreducible M) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {a : V} (ha : a ∈ aPos cs) : (k a).val = levIdx χ a := by
  have hn := (HXT41.levIdx_spec cs hM χ ha).1
  rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk a ha]
  unfold HXT41.kDec
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

end SGC

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
