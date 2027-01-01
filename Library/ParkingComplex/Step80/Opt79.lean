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
public import Library.ParkingComplex.Tool79.Main

@[expose] public section

/-!
# Five statements on determinants

HAND PROOF. This file joins five theorems of an earlier file in the form that later files take as a hypothesis: the determinant of the rays `(cos α_i
b_i, sin α_i b_i)` and `(cos β_j v_j, sin β_j v_j)` in the basis `b × b` is `det(sin(β_j - α_i) Y_ij)`, where `v_j = ∑ Y_ij b_i`; a map `g × g`
multiplies a determinant by `det(g)²`; a change of basis `b × b` gives the square of the determinant of the change; replacing one vector of a family
by a combination multiplies the determinant by its coefficient; and if this makes the determinant change its sign, the coefficient is negative. The
proof here is only the reference.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt79

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx79 : F79.HX79 := by
  unfold F79.HX79
  exact ⟨@HXT79.rays_det, @HXT79.prod_det_map, @HXT79.prod_det_basis, @HXT79.det_update_eq, @HXT79.coord_neg_of_det_mul_neg⟩

end F80.Opt79
