/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.BallReg
import all Library.MilnorSteps.CKApply
import all Library.MilnorSteps.ChPCont
import all Library.MilnorSteps.ChainPath
import all Library.MilnorSteps.CoordWall
import all Library.MilnorSteps.FibEx
import all Library.MilnorSteps.FlatSpan
import all Library.MilnorSteps.FullSt
import all Library.MilnorSteps.InnConst
import all Library.MilnorSteps.LemHBall
import all Library.MilnorSteps.LemHPz
import all Library.MilnorSteps.LoopsExist
import all Library.MilnorSteps.PjChS
import all Library.MilnorSteps.PlFct
import all Library.MilnorSteps.QuoHty
import all Library.MilnorSteps.RealGerm
import all Library.MilnorSteps.SameOn
import all Library.MilnorSteps.TurnSmul
import all Library.MilnorSteps.WallVal
import all Library.MilnorTools.AtOfLnk
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.FlatHomeo
import all Library.MilnorTools.FlatOfCoord
import all Library.MilnorTools.FrameSymm
import all Library.MilnorTools.PerRegOfHolFormm
import all Library.MilnorTools.PeriodOdd
import all Library.MilnorTools.PrevLink
import all Library.MilnorTools.ReDual
import all MilnorFibres.ShortProofs.LoopProjection
import all MilnorFibres.ShortProofs.StarProjection
public import MilnorFibres.ShortProofs.AllLevelsChordLink

@[expose] public section

/-!
# The projection at a vertex and the height function (Lemmas A.14 and A.15) for every level `m ≥ 1`

The command `port_level` (`LevelPort.lean`) takes the proof term of each theorem below, with `1 ≤ m` in the place of `2 ≤ m`, and gives the new theorem the old name with `LV1.` before it. The kernel checks each new theorem.
-/
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.LoopProjection.proj_full_new MilnorFibres.LoopProjection.projW_new MilnorFibres.LoopProjection.loops_exist_new PLZ5.vertex_projection PLZ5.lem_h_ball PLZ5.lem_h PLZ5.height_function
