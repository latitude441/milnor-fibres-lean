/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.BrOfLe
public import Library.MilnorTools.FaceOfSummands

@[expose] public section

/-!
# Two definitions and a coordinate formula

HAND PROOF. `Yc` is the connected component of a base point `v0` in the complement of the union of
the cones of the fan inside the hyperplanes of the roots of `N(q)`, and `FaceZ` is the common face
of a set of walls of a simplicial cone. The one theorem, `form_coe`, says that the linear form `form
Q F d`, written in coordinates, sends the vector `v` to the sign of `F` times the bilinear form of
`d` and `v`; the coordinate map and its inverse cancel (`eval_coe`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

namespace SNV

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `Y`: the component of `V - O` that contains `v0`; `O` is the union of the cones of the fan inside the hyperplanes of the roots of `N(q)`. -/
def Yc (Q : CoxFactor) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {v | ⇑v ∈ connectedComponentIn (HXU06.ZN Q (HXU06.Nq Q q))ᶜ ⇑v0}

/-- The common face of the walls `t_k = 0`, `k ∈ Z`, of the cone of the `r_k`. -/
def FaceZ (Q : CoxFactor) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (Z : Set (Fin n)) : Set (Q.B →₀ ℝ) :=
  {v | v ∈ STR.ConeR Q n r ∧ ∀ k ∈ Z, v ∈ STR.WallR Q n r k}

end SNV

namespace HXNFOAux

open F1 F16 F18 HXRF HXU06 HXU06.U06dAux STR

open Set

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)

local notation "E" => (Q.B → ℝ)

theorem eval_coe (r v : V) : rootForm Q r (⇑v : Q.B → ℝ) = bf Q r v := by
  change gf Q r ((U06dAux.toPi Q).symm ((U06dAux.toPi Q) v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

noncomputable def form (F : Refl) (d : V) : E →ₗ[ℝ] ℝ := epsJ F • rootForm Q d

@[simp] theorem form_coe (F : Refl) (d v : V) :
    form Q F d (toPi Q v) = epsJ F * bf Q d v := by
  exact congrArg (epsJ F * ·) (eval_coe Q d v)

end HXNFOAux
