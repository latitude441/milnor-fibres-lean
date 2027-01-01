/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.WallTrack
public import Library.MilnorTools.ChainPart
public import Library.MilnorTools.ExitPart
public import Library.MilnorTools.TwoOfCos
public import Library.MilnorTools.FrameAt
public import Library.MilnorTools.GoalGeTwoStart
public import Library.MilnorTools.RegOfTube

@[expose] public section

/-!
# The period map at each level m ≥ 2 (Theorem 3.5, existence)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Theorem 3.5, the part on the existence of the map, and Appendix A.

HAND PROOF of `period`.
1. Even `m` (`LASTJ.goal_even`). Let `q` be the equivariant polynomial map of Proposition 6.1; its coordinates are a basis of the flat functions. Take the connected components of the set of the regular points with real `q`. The map `q` carries each of them one to one onto an open convex cone. The chamber is one of them. A half turn at a wall goes from one component to a neighbour. Near a vertex, by induction on the rank, and in rank two by a separate argument, the components correspond to the facets of `Δ`, and the walls correspond to the flips. So the components correspond to the facets, and the inverses of `q` on the tubes over the cones fit together to the period map.
2. Odd `m` (`LASTJ.goal_odd`), by induction on the rank. Rank one is proved directly. In rank `n ≥ 2` the values of the edge basis of Lemma 3.2 give, over the facets of the belts, maps from tubes `{Re p > 0}` to `V_ℂ^reg / W`. Rank two is closed by these facets and their rotations.
3. Charts at the vertices, for rank at least three and for the continuation to the weights. The stabiliser of a vertex is a product of reflection groups of smaller rank. By induction these groups have period maps. In the directions of the smaller groups the new chart is the product of these maps. In the remaining direction it is a shear by one function `k`. The start value of `k` comes from a facet of a belt near the vertex (`start`). It satisfies the equations at the mirrors of the stabiliser (`wall`): there one compares the solutions `α^(m+1) v` and `H + c α^(m+1) v log α` before and after a half turn with the numbers of the `m + 1` flips round the mirror. So `k` is one function on the regular points near the vertex, and it extends continuously over the mirrors.
4. The charts give maps from the tubes on all facets that fit together at the walls. Together they are a covering map to `V_ℂ^reg / W` that does not see `W`. As a map from the quotient by `W` it has one sheet, so it is the orbit map after a homeomorphism `Φ` of the regular part. By the charts at the rays of the fundamental weights `Φ` extends there over the mirrors, and then, with its inverse, to all of `V_ℂ`.
Here `wall` and `start` close step 3, and `goal_ge_two_start` is the rest of the steps 1 to 4.

FIDELITY STATEMENT. `GOAL fun m => 2 ≤ m` says: for each finite irreducible `W`, each two-colouring, each `m ≥ 2` and the permutation `st`, that is `i ↦ i*`, there is a homeomorphism `Φ` of `V_ℂ` with `Φ(0) = 0` that commutes with `W`, with the complex conjugation and with `ζ`, such that a point is in the chamber if and only if its image is, and such that near each regular point the flat coordinates of the fan are a frame of flat functions of level `m` (`HOLM.HolFormm`).
Differences: `Φ` is the inverse of the printed `Ψ`. The statement does not give the radial law, the real basis near `Ψ(C_1(A)°)` and part (3). These are in `Z3Per.thm_period`. The order of the steps is not the order of Appendix A, which first gives a complex structure and then the coordinate; the statements of the appendix have their own theorems.
READER VERDICTS. No separate reader has a line for `period`.
-/


namespace MPO

open RSTART ODDPLAN

theorem wall : UNIT_WALL :=
  WALLN.wall_of ENDSEC.unitProof_END KAPU.unitProof_KAP CNTU.unitProof_CNT unitProof_CHN unitProof_XIT WALLX.unitProof_XIO

theorem start : REGKSEAM.UNIT_START :=
  start_of unitProof_HUB SECTU.unitProof_SECT wall SEEDU.unitProof_SEED

theorem period : GOAL fun m => 2 ≤ m := LASTJ.goal_ge_two_start start

end MPO
