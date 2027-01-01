/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.CKApply
import all Library.MilnorSteps.ChPCont
import all Library.MilnorSteps.ChainPath
import all Library.MilnorSteps.CoordWall
import all Library.MilnorSteps.DimTwo
import all Library.MilnorSteps.FlatSpan
import all Library.MilnorSteps.FullSt
import all Library.MilnorSteps.InnConst
import all Library.MilnorSteps.IsRootOf
import all Library.MilnorSteps.LoopsExist
import all Library.MilnorSteps.PlFct
import all Library.MilnorSteps.ProdInvOm
import all Library.MilnorSteps.QuoHty
import all Library.MilnorSteps.RpUniq
import all Library.MilnorSteps.SameOn
import all Library.MilnorSteps.SingleFlip
import all Library.MilnorSteps.Tilt
import all Library.MilnorSteps.WOCont
import all Library.MilnorSteps.WallVal
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.FlatHomeo
import all Library.MilnorTools.FlatOfCoord
import all Library.MilnorTools.FrameSymm
import all Library.MilnorTools.PerOfHol
import all Library.MilnorTools.PerRegOfHolFormm
import all Library.MilnorTools.PfSum
import all Library.MilnorTools.ReDual
import all Library.MilnorTools.WaRmFix
import all MilnorFibres.ShortProofs.BaseLoops
import all MilnorFibres.ShortProofs.PeriodAppendix
import all MilnorFibres.ShortProofs.PeriodMap
public import MilnorFibres.ShortProofs.AllLevelsPaths

@[expose] public section

/-!
# The period map with the loops (Proposition A.13) for every level `m ≥ 1`

The command `port_level` (`LevelPort.lean`) takes the proof term of each theorem below, with `1 ≤ m` in the place of `2 ≤ m`, and gives the new theorem the old name with `LV1.` before it. The kernel checks each new theorem.
-/
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.BaseLoops.full_loops_new MilnorFibres.BaseLoops.full_c_new MilnorFibres.BaseLoops.loopO_new MilnorFibres.BaseLoops.loop_mono_new MilnorFibres.PeriodAppendix.full_period_map
