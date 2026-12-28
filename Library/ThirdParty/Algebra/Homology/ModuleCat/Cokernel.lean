/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/ModuleCat/Cokernel.lean). -/

public section

open CategoryTheory Limits

namespace HomologicalComplex

universe v

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {A B : HomologicalComplex (ModuleCat.{v} R) c} (φ : B ⟶ A)

/-- An element of `A_i` vanishes in the cokernel of `φ` exactly when it lies in the range of
`φ.f i`. -/
@[simp]
lemma cokernel_π_f_apply_eq_zero_iff (i : ι) (y : A.X i) :
    (cokernel.π φ).f i y = 0 ↔ y ∈ LinearMap.range (φ.f i).hom := by
  constructor
  · intro h
    have hS := (exact_iff_degreewise_exact _).1 (ShortComplex.exact_cokernel φ) i
    rw [ShortComplex.moduleCat_exact_iff] at hS
    exact hS y h
  · rintro ⟨u, rfl⟩
    rw [← ConcreteCategory.comp_apply, ← comp_f, cokernel.condition, zero_f]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The projection onto the cokernel of `φ` is surjective in each degree. -/
lemma cokernel_π_f_surjective (i : ι) : Function.Surjective ((cokernel.π φ).f i) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

section Map

variable {A' B' : HomologicalComplex (ModuleCat.{v} R) c} (ψ : B' ⟶ A') (u : B ⟶ B') (v : A ⟶ A')
  (w : u ≫ ψ = φ ≫ v)

/-- The map `cokernel φ ⟶ cokernel ψ` induced by `v`, on representatives. -/
@[simp]
lemma cokernel_map_f_cokernel_π_f_apply (i : ι) (y : A.X i) :
    (cokernel.map φ ψ u v w.symm).f i ((cokernel.π φ).f i y) = (cokernel.π ψ).f i (v.f i y) := by
  rw [← ConcreteCategory.comp_apply, ← comp_f, cokernel.π_desc, comp_f,
    ConcreteCategory.comp_apply]

end Map

variable {n m p : ι} (hm : c.next n = m) (hp : c.prev n = p)

include hp

end HomologicalComplex
