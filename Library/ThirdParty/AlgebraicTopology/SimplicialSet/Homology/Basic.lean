/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialSet/Homology/Basic.lean). -/

public section

noncomputable section

open CategoryTheory Limits

open scoped Simplicial

universe w v u

namespace SSet

/-- The simplicial chain modules `Cₙ(X; M) = ⨁ M` with semisimple coefficients `M` are
semisimple. -/
instance isSemisimpleModule_chainComplex_X {k : Type*} [Ring k] (X : SSet.{w})
    (M : ModuleCat.{w} k) [IsSemisimpleModule k M] (n : ℕ) :
    IsSemisimpleModule k ((X.chainComplex M).X n) := by
  classical
  exact .congr ((ModuleCat.coprodIsoDirectSum fun _ : X _⦋n⦌ ↦ M).toLinearEquiv.trans
    (finsuppLequivDFinsupp k).symm)

/-- The simplicial chain modules `Cₙ(X; M) = ⨁ M` with projective coefficients `M` are
projective. -/
instance projective_chainComplex_X {k : Type*} [Ring k] (X : SSet.{w})
    (M : ModuleCat.{w} k) [Module.Projective k M] (n : ℕ) :
    Module.Projective k ((X.chainComplex M).X n) := by
  classical
  exact .of_equiv' (ModuleCat.coprodIsoDirectSum fun _ : X _⦋n⦌ ↦ M).toLinearEquiv.symm

/-- The simplicial chains `Cₙ(X; R) = ∐ R` with coefficients in a projective object `R` of a
preadditive category with coproducts are projective. -/
instance projective_chainComplex_X_of_projective {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Preadditive C] (X : SSet.{w}) (R : C) [Projective R] (n : ℕ) :
    Projective ((X.chainComplex R).X n) where
  factors f e _ := ⟨Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n)
      fun x ↦ Projective.factorThru (X.ιChainComplex x ≫ f) e,
    X.chainComplex_hom_ext fun x ↦
      (Cofan.IsColimit.fac_assoc _ _ x _).trans (Projective.factorThru_comp _ _)⟩

section Chains

variable (X : SSet.{w}) {k : Type*} [Ring k]

variable {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

variable (V n) in
open scoped Classical in
/-- **The simplicial `n`-chains are the finitely supported functions on `n`-simplices**: the linear
equivalence sending the chain of a simplex `σ` with coefficient `v` to the function supported at
`σ` with value `v`. -/
def chainsLinearEquivFinsupp :
    (X.chainComplex (ModuleCat.of k V)).X n ≃ₗ[k] (X _⦋n⦌ →₀ V) :=
  (ModuleCat.coprodIsoDirectSum fun _ : X _⦋n⦌ ↦ ModuleCat.of k V).toLinearEquiv.trans
    (finsuppLEquivDirectSum k V (X _⦋n⦌)).symm

/-- The chain of a simplex `σ` with coefficient `v` is the function supported at `σ` with value
`v`. -/
@[simp]
theorem chainsLinearEquivFinsupp_ιChainComplex (σ : X _⦋n⦌) (v : V) :
    X.chainsLinearEquivFinsupp V n (X.ιChainComplex (R := ModuleCat.of k V) σ v) =
      Finsupp.single σ v := by
  rw [chainsLinearEquivFinsupp, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, ιChainComplex,
    ModuleCat.ι_coprodIsoDirectSum_hom_apply, finsuppLEquivDirectSum_symm_lof]

/-- The function supported at a simplex `σ` with value `v` is the chain of `σ` with coefficient
`v`. -/
@[simp]
theorem chainsLinearEquivFinsupp_symm_single (σ : X _⦋n⦌) (v : V) :
    (X.chainsLinearEquivFinsupp V n).symm (Finsupp.single σ v) =
      X.ιChainComplex (R := ModuleCat.of k V) σ v := by
  rw [LinearEquiv.symm_apply_eq, chainsLinearEquivFinsupp_ιChainComplex]

end Chains

end SSet
