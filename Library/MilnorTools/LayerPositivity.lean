/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts
public import Library.MilnorTools.CompEqOfCommon
public import Library.MilnorTools.EqOfAbsOrdOfEqLength

@[expose] public section

/-!
# The counts of chains and faces by the type of a flat

HAND PROOF. The theorem is the count `THM1`. Let `W` be a finite irreducible Coxeter group, `X` a flat of dimension `k`, `h` the Coxeter number and `m ≥ 1`. Then the number of the `m`-chains of noncrossing partitions whose first fixed space has the type of `X`, times
`|N(X)|`, is `χ(X, mh + 1) |W_X|`, and the two counts of faces of the type of `X` are, with the same factors, `(-1)^k χ(X, -mh - 1)` and `(-1)^k χ(X, 1 - mh)`. The proof here is one step: the reduction `P2T1A.unitProof_P2T1A` derives `THM1` from the sum over the proper
parabolic subgroups, and `P2PS.unitProof_P2PS` proves that sum. The two arguments are in the files that prove these two theorems.

FIDELITY. A support file for the folder `MilnorFibres/`: the count is not a numbered statement of the paper. There is no hypothesis: `W` is any finite irreducible Coxeter group with any two-colouring. The index `[N(X) : W_X]` is cleared, so no division occurs.
-/

theorem P2T1.unitProof_P2T1 : P2T1.UNIT_P2T1 := by
  exact P2T1A.unitProof_P2T1A P2PS.unitProof_P2PS
