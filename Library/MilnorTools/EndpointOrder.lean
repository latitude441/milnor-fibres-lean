/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ShellingOrder

@[expose] public section

/-!
# The shelling theorem under a second name

HAND PROOF. The theorem of this file is the shelling theorem of the imported file, stated under a second name. Its proof is that theorem; there is no new
argument.

FIDELITY. Support file. It states no printed result of the paper.
-/

theorem ENDT.unitProof_ENDT : SHFIN.UNIT_SHFIN :=
  SHFIN.unitProof_SHFIN
