/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EvenEnds
public import Library.MilnorTools.LnGConvex

@[expose] public section

/-!
# The period theorem at each even level

HAND PROOF. `unitProof_EVEN`: the lemma `even_of_rank2` reduces the statement for each finite irreducible Coxeter group and each even `m ≥ 2` to the statement on rank two, and `RK2E.unitProof_RANK2` proves the statement on rank two. `unit_even_text` writes the statement out: for each even `m ≥ 1`, each two-colouring and each map `i ↦ i*` with `F_h α_i = -α_(i*)`, there is a period map (`HOLM.HolFormm`). The two forms are equal by definition.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.style.longLine false

set_option linter.unusedVariables false

namespace EVEN

open F1 F16 FUSSPL VIII11M

theorem unitProof_EVEN : UNIT_EVEN := even_of_rank2 RK2E.unitProof_RANK2

theorem unit_even_text : UNIT_EVEN ↔
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
      ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) → HOLM.HolFormm cs χ st m := Iff.rfl

end EVEN
