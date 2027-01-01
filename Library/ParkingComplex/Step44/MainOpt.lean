/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step18.MainOpt

@[expose] public section

/-!
# The two reflections act on `CPF(W)`, without hypotheses

HAND PROOF. `levels_L1`: the `h + 2` levels are a partition of the almost positive roots, and `R`
maps the level `i` onto the level `i + 2` modulo `h + 2`. `jvtgt`: `S` and `S R` are automorphisms
of `CPF(W)` that commute with `W`, and each of them is an involution. The second statement follows
from the first and the file `Main` of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem levels_L1 : L1 := by
  intro Wc
  exact OptApi.levelsL1_at Wc.cs Wc.irr Wc.chi

theorem jvtgt : JVTGT := by
  exact jvtgt_of levels_L1

end F44
