/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Zero

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialSet/Homology/Relative/Class.lean). -/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSetPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] (R : C)
  (Q : SSetPair.{w}) (s : Q.right _⦋1⦌) (v₀ v₁ : Q.left _⦋0⦌)
  (h₀ : Q.right.δ 1 s = Q.hom.app _ v₀) (h₁ : Q.right.δ 0 s = Q.hom.app _ v₁)

section

variable [Preadditive C]

/-- The chain of a vertex in the subcomplex vanishes in relative chains. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_hom_app_comp_chainComplexπ (v : Q.left _⦋0⦌) :
    Q.right.ιChainComplex (R := R) (Q.hom.app (F := Q.left) (G := Q.right) _ v) ≫
      (Q.chainComplexπ R).f 0 = 0 := by
  rw [← SSet.ι_chainComplexMap_f Q.left Q.right Q.hom R v, Category.assoc]
  simp

include h₀ h₁ in
/-- A simplex whose endpoints lie in the subcomplex defines a relative cycle. -/
lemma relClass₁_cycle :
    (Q.right.ιChainComplex (R := R) s ≫ (Q.chainComplexπ R).f 1) ≫ (Q.chainComplex R).d 1 0 =
      0 := by
  rw [Category.assoc, (Q.chainComplexπ R).comm, ← Category.assoc, SSet.ιChainComplex_d,
    Fin.sum_univ_two, h₀, h₁]
  simp

variable [CategoryWithHomology C]

/-- The relative homology class of a `1`-simplex of the ambient simplicial set whose two faces
lie in the subcomplex. -/
def relClass₁ : R ⟶ Q.homology R 1 :=
  (Q.chainComplex R).liftCycles (Q.right.ιChainComplex s ≫ (Q.chainComplexπ R).f 1) 0
    (by simp) (relClass₁_cycle R Q s v₀ v₁ h₀ h₁) ≫ (Q.chainComplex R).homologyπ 1

end

variable [Abelian C]

/-- **The connecting morphism on the relative class of a `1`-simplex** is the difference of the
classes of its two vertices in the subcomplex. -/
@[reassoc (attr := simp)]
lemma relClass₁_homologyδ :
    relClass₁ R Q s v₀ v₁ h₀ h₁ ≫ Q.homologyδ R 1 0 =
      SSet.ιHomology₀ R v₁ - SSet.ιHomology₀ R v₀ := by
  have hx₁ : (Q.left.ιChainComplex (R := R) v₁ - Q.left.ιChainComplex v₀) ≫
      (SSet.chainComplexMap Q.hom R).f 0 =
        Q.right.ιChainComplex s ≫ (Q.right.chainComplex R).d 1 0 := by
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two, h₀, h₁, Preadditive.sub_comp,
      SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
    simp [sub_eq_add_neg]
  have := (Q.shortExact_chainComplexShortComplex R).δ_eq 1 0 (by simp)
    (Q.right.ιChainComplex s ≫ (Q.chainComplexπ R).f 1) (relClass₁_cycle R Q s v₀ v₁ h₀ h₁)
    (Q.right.ιChainComplex s) rfl _ hx₁ 0 (by simp)
  rw [relClass₁, Category.assoc]
  refine this.trans ?_
  rw [SSet.ιHomology₀_def, SSet.ιHomology₀_def, ← Preadditive.sub_comp]
  congr 1
  rw [← cancel_mono ((Q.left.chainComplex R).iCycles 0)]
  simp

end SSetPair
