/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.AllLevelsPeriod

/-!
# The local fans, the charts and the complex structure for every level `m ≥ 1` (Appendix A)

The command `port_level` (`LevelPort.lean`) takes the proof term of each theorem below, with `1 ≤ m` in the place of `2 ≤ m`, and gives the new theorem the old name with `LV1.` before it. The kernel checks each new theorem.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.PeriodAppendix.local_fans MilnorFibres.PeriodAppendix.wall_roots MilnorFibres.PeriodAppendix.mirror_criterion MilnorFibres.PeriodAppendix.flat_chart MilnorFibres.FlatCoordinates.flatchart_new MilnorFibres.PeriodAppendix.tilt_flat PLZ5.mfd MilnorFibres.PeriodAppendix.complex_structure PLZ5.Pk MilnorFibres.PeriodAppendix.quotient_projective
