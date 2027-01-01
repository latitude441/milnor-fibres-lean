/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.ExplicitSdr
import all Library.MilnorSteps.OddRetraction
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.FermatFibBouquet
import all Library.MilnorTools.HopfGeTwo
public import MilnorFibres.ShortProofs.AllLevelsCriterion
public import Library.MilnorSteps.OddRetraction

@[expose] public section

/-!
# The criterion with the embedded retraction (Theorem 4.1 (4)) for every level `m ≥ 1`

The command `port_level` (`LevelPort.lean`) takes the proof term of each theorem below, with `1 ≤ m` in the place of `2 ≤ m`, and gives the new theorem the old name with `LV1.` before it. The kernel checks each new theorem.
-/
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level PLF5.rot_ex PLF5.sdr_criterion
