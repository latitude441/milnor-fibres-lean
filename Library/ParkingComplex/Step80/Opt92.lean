/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Basic
public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step74.Basic
public import Library.ParkingComplex.Step75.Basic
public import Library.ParkingComplex.Tool92.Main

@[expose] public section

/-!
# The rotation of clusters and of the products of labels

HAND PROOF. This file joins two theorems of an earlier file in the form that later files take as a hypothesis. The rotation `R` sends clusters to
clusters, and only clusters. The equality `B(y_C(e), y_C(f)) = B(x_e, x_f)` for the labels over a cluster `C` holds exactly when it holds for `R C`,
`R e`, `R f`. The proof here is only the reference.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt92

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx92 : F78.HX92 := by
  unfold F78.HX92
  exact ⟨@HXT92.isCluster_rot_iff, @HXT92.gram_rot_iff⟩

end F80.Opt92
