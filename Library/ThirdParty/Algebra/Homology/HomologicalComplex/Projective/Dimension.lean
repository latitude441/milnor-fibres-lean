/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Homology.Split
public import Library.ThirdParty.CategoryTheory.Abelian.Projective.Dimension

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/HomologicalComplex/Projective/Dimension.lean). -/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  [∀ X : C, HasProjectiveDimensionLE X 1] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex C c) (i : ι)

/-- If every object has projective dimension at most one, the cycles of a projective term are
projective. -/
instance projective_cycles_of_hasProjectiveDimensionLE_one [Projective (K.X i)] :
    Projective (K.cycles i) :=
  projective_of_mono_of_hasProjectiveDimensionLE_one (K.iCycles i)

/-- If every object has projective dimension at most one, the boundaries in a projective term are
projective. -/
instance projective_kernel_homologyπ_of_hasProjectiveDimensionLE_one [Projective (K.X i)] :
    Projective (kernel (K.homologyπ i)) :=
  projective_of_mono_of_hasProjectiveDimensionLE_one (kernel.ι _ ≫ K.iCycles i)

/-- If every object has projective dimension at most one, the quotient of a term by its cycles is
projective when the next term is projective. Consequently the cycles split off the term. -/
instance projective_cokernel_iCycles_of_hasProjectiveDimensionLE_one
    [Projective (K.X (c.next i))] : Projective (cokernel (K.iCycles i)) :=
  projective_of_mono_of_hasProjectiveDimensionLE_one
    (cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _))

end HomologicalComplex
