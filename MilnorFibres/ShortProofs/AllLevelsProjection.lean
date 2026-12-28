/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.AllLevelsChordLink

/-!
# The projection at a vertex and the height function (Lemmas A.14 and A.15) for every level `m ≥ 1`

The command `port_level` (`LevelPort.lean`) takes the proof term of each theorem below, with `1 ≤ m` in the place of `2 ≤ m`, and gives the new theorem the old name with `LV1.` before it. The kernel checks each new theorem.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.LoopProjection.proj_full_new MilnorFibres.LoopProjection.projW_new MilnorFibres.LoopProjection.loops_exist_new PLZ5.vertex_projection PLZ5.lem_h_ball PLZ5.lem_h PLZ5.height_function
