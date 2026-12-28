/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.AllLevelsPaths

/-!
# The period map with the loops (Proposition A.13) for every level `m ≥ 1`

The command `port_level` (`LevelPort.lean`) takes the proof term of each theorem below, with `1 ≤ m` in the place of `2 ≤ m`, and gives the new theorem the old name with `LV1.` before it. The kernel checks each new theorem.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.BaseLoops.full_loops_new MilnorFibres.BaseLoops.full_c_new MilnorFibres.BaseLoops.loopO_new MilnorFibres.BaseLoops.loop_mono_new MilnorFibres.PeriodAppendix.full_period_map 
