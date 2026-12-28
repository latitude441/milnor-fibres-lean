/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Library.ThirdParty.Algebra.Homology.Boundaries
public import Library.ThirdParty.LinearAlgebra.FreeModule.PID
public import Library.ThirdParty.Algebra.Homology.Split

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/PrincipalIdealRing.lean). -/

public section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex

variable {k : Type u} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k]
  {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} k) c) (i : ι)

/-- Over a principal ideal ring without zero divisors, the cycles of a projective term of a
complex of modules are free. -/
instance free_cycles_of_isPrincipalIdealRing [Module.Projective k (K.X i)] :
    Module.Free k (K.cycles i) :=
  .of_injective_of_projective_of_isPrincipalIdealRing (K.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

/-- Over a principal ideal ring without zero divisors, the inclusion of the cycles into a term of a
complex of modules is a split monomorphism when the next term is projective: the differential maps
the term onto the boundaries, which are projective as a submodule of the next term. -/
instance isSplitMono_iCycles_of_isPrincipalIdealRing [Module.Projective k (K.X (c.next i))] :
    IsSplitMono (K.iCycles i) := by
  by_cases h : c.Rel i (c.next i)
  ·
    have := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
      (kernel.ι (K.homologyπ (c.next i)) ≫ K.iCycles (c.next i)).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
    exact K.isSplitMono_iCycles_of_projective_kernel_homologyπ h
  ·
    have := K.isIso_iCycles i (c.next i) rfl (K.shape _ _ h)
    exact IsSplitMono.of_iso _

/-- Over a principal ideal ring without zero divisors, the quotient of a term of a complex of
modules by its cycles is free when the next term is projective: the differential embeds the
quotient into the next term. -/
instance free_cokernel_iCycles_of_isPrincipalIdealRing [Module.Projective k (K.X (c.next i))] :
    Module.Free k (cokernel (K.iCycles i) : ModuleCat.{v} k) :=
  .of_injective_of_projective_of_isPrincipalIdealRing
    (cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _)).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

end HomologicalComplex
