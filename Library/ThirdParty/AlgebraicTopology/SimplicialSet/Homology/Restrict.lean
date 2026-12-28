/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Restrict

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialSet/Homology/Restrict.lean). -/

public section

noncomputable section

open CategoryTheory Limits

universe w

namespace SSetPair

variable {P : SSetPair.{w}} {S : P.right.Subcomplex}
  {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A]

/-- If the inclusions of a subcomplex `S` of the ambient simplicial set of a pair `P` and of its
preimage in the subcomplex of `P` are quasi-isomorphisms on chains, then the inclusion of the
restricted pair induces isomorphisms on relative homology. -/
lemma isIso_homologyMap_restrictι (R : A)
    (h₁ : QuasiIso (SSet.chainComplexMap (S.preimage P.hom).ι R))
    (h₂ : QuasiIso (SSet.chainComplexMap S.ι R)) (n : ℕ) :
    IsIso (SSetPair.homologyMap (P.restrictι S) R n) := by
  have : QuasiIso (SSet.chainComplexMap (P.restrictι S).left R) := by
    rw [restrictι_left]
    exact h₁
  have : QuasiIso (SSet.chainComplexMap (P.restrictι S).right R) := by
    rw [restrictι_right]
    exact h₂
  exact isIso_homologyMap_of_quasiIso _ R n

end SSetPair
