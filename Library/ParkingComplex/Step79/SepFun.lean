/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Basic

@[expose] public section

/-!
# A separating functional from determinants

HAND PROOF. Let `f` be a list of `dim U` vectors, `u` an index and `w` a vector, and let the determinant of `f` and the determinant of `f` with `f_u`
replaced by `w` have a negative product. Then a linear functional `ℓ` has `ℓ(f_u) = 1`, `ℓ(f_v) = 0` for `v ≠ u`, and `ℓ(w) < 0`. The first
determinant is not `0`, so `f` is a basis; let `ℓ` be the coordinate at `f_u`. By Cramer's rule the coordinate of `w` is the quotient of the two
determinants, so it is negative. (The last step is one of the determinant statements that are given as hypotheses.)

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.SepFun

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem sep_functional (hT79 : HX79) {κ U : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup U] [Module ℝ U]
    (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ) (w : U)
    (hneg : e.det f * e.det (Function.update f u w) < 0) :
    ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (f u) = 1 ∧ (∀ v, v ≠ u → ℓ (f v) = 0) ∧ ℓ w < 0 := by
  have hdet : e.det f ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hneg
    exact lt_irrefl _ hneg
  have hb := (Module.Basis.is_basis_iff_det e).2 (isUnit_iff_ne_zero.2 hdet)
  let bf : Module.Basis κ ℝ U := Module.Basis.mk hb.1 (le_of_eq hb.2.symm)
  have hcoe : ⇑bf = f := Module.Basis.coe_mk _ _
  have hw : w = ∑ j, bf.repr w j • f j := by
    conv_lhs => rw [← bf.sum_repr w]
    rw [hcoe]
  refine ⟨bf.coord u, Module.Basis.mk_coord_apply_eq u, fun v hv => Module.Basis.mk_coord_apply_ne hv, ?_⟩
  exact hT79.2.2.2.2 e f u (fun j => bf.repr w j) w hw hneg

end U3

end F79.SepFun
