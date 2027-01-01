/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PfSubIff
public import Library.MilnorTools.RootImage
public import Library.MilnorTools.LexAsymmNat
public import Library.MilnorTools.MemKIff
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.ClSubLabels
public import Library.MilnorTools.ProvedLemmaCounts
public import Library.MilnorTools.SimpleSelf

@[expose] public section

/-!
# The shelling theorem for the complex of the positive clusters, from the proved lemmas

HAND PROOF. Each of the three theorems applies a conditional theorem to hypotheses that are proved in other files.
(1) `cor46_proved`: for an `m`-cluster `C` there is a set `D(C)` of labels such that `C` is the first cluster over a face `f ⊆ C` exactly if `D(C) ⊆ f`, and the wall roots of the labels of `C ∖ D(C)` are the simple roots of the root system orthogonal to `D(C)`. It follows from the lemma on clusters that are
minimal over a face (`lem45_proved`).
(2) `thm52_proved`: the facets `[C, z]` are listed by the length of `z` and then by the order of the clusters. A face `[f, z]` of `[C, z]` is in no earlier facet exactly if `f` contains `T(C, z)`: the set `D(C)` together with the labels whose wall root `z` makes negative. Indeed `[f, z]` is new exactly if `C` is the first cluster
over `f` and `z` keeps all positive roots orthogonal to `f` positive (`s51_proved`). If this holds and `x ∉ f`, the wall root of `x` is orthogonal to `f` (`l44_proved`), so `z` keeps it positive. Conversely, each positive root orthogonal to `f` is a nonnegative combination of the wall roots in (1)
(`pos_proved`), and `z` cannot make it negative if it keeps those outside `T(C, z)` positive (`dich_proved`).
(3) `thm51a_proved`: so the list of the facets is a shelling with the restriction faces `[T(C, z), z]`. In addition each face is in a facet, because each face of the cluster complex is in a cluster (`lem43b_proved`).

FIDELITY. This is a support file. It states no result that is printed in the paper. The group is finite and irreducible, `m ≥ 1`, and the order of the labels is each order by the position.
-/

namespace P1MIN6

theorem cor46_proved : P1F4R.COR46 := P1F3R.unitProof_COR46R P1MIN5.lem45_proved

theorem thm52_proved : P1F5.THM52 :=
  P1F4R.unitProof_THM52R cor46_proved P1MIN3.s51_proved P1MIN2.l44_proved P1MIN1.pos_proved P1MIN1.dich_proved

theorem thm51a_proved : P1F5.THM51A := P1F5.unitProof_THM51A thm52_proved P1MIN4.lem43b_proved

end P1MIN6
