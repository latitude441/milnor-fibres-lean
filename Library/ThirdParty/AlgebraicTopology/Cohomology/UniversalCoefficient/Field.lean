/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Library.ThirdParty.AlgebraicTopology.Cohomology.UniversalCoefficient

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Cohomology/UniversalCoefficient/Field.lean). -/

public section

noncomputable section

open CategoryTheory Module AlgebraicTopology

universe w

variable {k : Type w} [Field k]

namespace TopCat

variable (X : TopCat.{w})

/-- **The universal coefficient theorem over a field**: singular cohomology with coefficients in
a field `k` is the dual of singular homology, `Hⁿ(X; k) ≃ₗ[k] Module.Dual k (Hₙ(X; k))`.  It sends
a class to the linear form underlying its Kronecker pairing
(`TopCat.singularCohomologyDualEquiv_apply`). -/
def singularCohomologyDualEquiv (n : ℕ) :
    X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  X.singularKroneckerEquivOfProjectiveHomology _ _ n ≪≫ₗ ModuleCat.homLinearEquiv

/-- The equivalence `TopCat.singularCohomologyDualEquiv` is the Kronecker map. -/
@[simp]
lemma singularCohomologyDualEquiv_apply (n : ℕ)
    (α : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    X.singularCohomologyDualEquiv n α = (X.singularKronecker k n α).hom := by
  rw [singularCohomologyDualEquiv, LinearEquiv.trans_apply,
    singularKroneckerEquivOfProjectiveHomology_apply]
  exact ModuleCat.homLinearEquiv_apply _

/-- The inverse of `TopCat.singularCohomologyDualEquiv` sends a linear form `φ` to the class whose
Kronecker pairing is `φ`. -/
@[simp]
lemma singularKronecker_singularCohomologyDualEquiv_symm (n : ℕ)
    (φ : Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)) :
    X.singularKronecker k n ((X.singularCohomologyDualEquiv n).symm φ) = ModuleCat.ofHom φ := by
  ext x
  rw [← singularCohomologyDualEquiv_apply, LinearEquiv.apply_symm_apply, ModuleCat.hom_ofHom]

/-- Over a field, singular cohomology and singular homology have the same `finrank` in every
degree.  When `Hₙ(X; k)` is infinite-dimensional both sides have `finrank` zero; their cardinal
dimensions then need not agree. -/
@[simp]
theorem finrank_singularCohomology (n : ℕ) :
    finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      finrank k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (X.singularCohomologyDualEquiv n).finrank_eq.trans Subspace.dual_finrank_eq

/-- Over a field, singular cohomology is finite-dimensional in a given degree exactly when singular
homology is. -/
theorem finite_singularCohomology_iff (n : ℕ) :
    Module.Finite k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↔
      Module.Finite k
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (Module.Finite.equiv_iff (X.singularCohomologyDualEquiv n)).trans (finite_dual_iff k)

end TopCat

namespace TopPair

variable (P : TopPair.{w})

/-- **The relative universal coefficient theorem over a field**: the relative singular cohomology
of a pair with coefficients in a field `k` is the dual of its relative singular homology,
`Hⁿ(X, A; k) ≃ₗ[k] Module.Dual k (Hₙ(X, A; k))`.  It sends a class to the linear form underlying
its relative Kronecker pairing (`TopPair.singularCohomologyDualEquiv_apply`). -/
def singularCohomologyDualEquiv (n : ℕ) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      Dual k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  P.singularKroneckerEquivOfProjectiveHomology _ _ n ≪≫ₗ ModuleCat.homLinearEquiv

/-- The equivalence `TopPair.singularCohomologyDualEquiv` is the relative Kronecker map. -/
@[simp]
lemma singularCohomologyDualEquiv_apply (n : ℕ)
    (α : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    P.singularCohomologyDualEquiv n α = (P.singularKronecker k n α).hom := by
  rw [singularCohomologyDualEquiv, LinearEquiv.trans_apply,
    singularKroneckerEquivOfProjectiveHomology_apply]
  exact ModuleCat.homLinearEquiv_apply _

/-- The inverse of `TopPair.singularCohomologyDualEquiv` sends a linear form `φ` to the class whose
Kronecker pairing is `φ`. -/
@[simp]
lemma singularKronecker_singularCohomologyDualEquiv_symm (n : ℕ)
    (φ : Dual k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n)) :
    P.singularKronecker k n ((P.singularCohomologyDualEquiv n).symm φ) = ModuleCat.ofHom φ := by
  ext x
  rw [← singularCohomologyDualEquiv_apply, LinearEquiv.apply_symm_apply, ModuleCat.hom_ofHom]

/-- Over a field, relative singular cohomology and relative singular homology of a pair have the
same `finrank` in every degree.  When `Hₙ(X, A; k)` is infinite-dimensional both sides have
`finrank` zero; their cardinal dimensions then need not agree. -/
@[simp]
theorem finrank_singularCohomology (n : ℕ) :
    finrank k (P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      finrank k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  (P.singularCohomologyDualEquiv n).finrank_eq.trans Subspace.dual_finrank_eq

end TopPair
