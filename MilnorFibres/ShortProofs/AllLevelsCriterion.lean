/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.FacetBasis
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.ConeDense
import all Library.MilnorTools.FrameSymm
import all Library.MilnorTools.HopfGeTwo
import all Library.MilnorTools.IpSmul
import all Library.MilnorTools.PathConnOfNull
import all Library.MilnorTools.RotToPMul
import all MilnorFibres.ShortProofs.Criterion
import all MilnorFibres.ShortProofs.CriterionPrinted
import all MilnorFibres.ShortProofs.CriterionSteps
import all MilnorFibres.ShortProofs.GoodForms
import all MilnorFibres.ShortProofs.PeriodCone
import all MilnorFibres.ShortProofs.PeriodExistence
import all MilnorFibres.ShortProofs.PeriodStages
public import MilnorFibres.ShortProofs.AllLevelsRows

@[expose] public section

/-!
# The retraction of Lemma 4.2, the period cone (Proposition 3.7) and Theorem 4.1 for every level `m ≥ 1`

The command `port_level` (`LevelPort.lean`) takes the proof term of each theorem below, with `1 ≤ m` in the place of `2 ≤ m`, and gives the new theorem the old name with `LV1.` before it. The kernel checks each new theorem.
-/
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.GoodForms.retract MilnorFibres.PeriodCone.period_cone MilnorFibres.CriterionPrinted.criterion_printed MilnorFibres.CriterionPrinted.criterion_all
