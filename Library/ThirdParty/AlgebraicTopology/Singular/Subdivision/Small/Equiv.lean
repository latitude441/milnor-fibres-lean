/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.DeformationRetract
public import Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Chains

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Subdivision/Small/Equiv.lean). -/

public section

noncomputable section

open CategoryTheory Limits Convexity Simplicial AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)

variable {R} in
/-- Barycentric subdivision preserves the chains of an affinely stable subcomplex, such as the
chains subordinate to an open cover. -/
lemma comp_singularSubdivisionX_mem_chainRange {T : (TopCat.toSSet.obj X).Subcomplex}
    [T.IsAffineStable] {n : ℕ} {f : R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n}
    (hf : f ∈ chainRange R T.ι n) :
    f ≫ singularSubdivisionX R X n ∈ chainRange R T.ι n := by
  obtain ⟨g, rfl⟩ := (mem_chainRange_iff _).1 hf
  exact (mem_chainRange_iff _).2 ⟨g ≫ subcomplexSubdivisionX R T n, by simp⟩

variable {R} in
/-- The prism operator of barycentric subdivision preserves the chains of an affinely stable
subcomplex, such as the chains subordinate to an open cover. -/
lemma comp_singularPrismX_mem_chainRange {T : (TopCat.toSSet.obj X).Subcomplex}
    [T.IsAffineStable] {n : ℕ} {f : R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n}
    (hf : f ∈ chainRange R T.ι n) :
    f ≫ singularPrismX R X n ∈ chainRange R T.ι (n + 1) := by
  obtain ⟨g, rfl⟩ := (mem_chainRange_iff _).1 hf
  exact (mem_chainRange_iff _).2 ⟨g ≫ subcomplexPrismX R T n, by simp⟩

variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)

include hU hcov

/-- **Chains subordinate to an open cover are a deformation retract of all singular chains.**
The inclusion of the chains subordinate to an open cover `U` into the singular chain complex is a
chain homotopy equivalence, whose homotopy inverse is even a strict retraction. -/
def smallSingularChainHomotopyEquiv :
    HomotopyEquiv ((X.smallSingularSubcomplex U : SSet).chainComplex R)
      ((TopCat.toSSet.obj X).chainComplex R) :=
  chainComplexMapHomotopyEquivOfSubdivision (R := R) (i := (X.smallSingularSubcomplex U).ι)
    (h := singularSubdivisionHomotopy R X)
    (fun _ _ hf ↦ by
      simpa only [singularSubdivisionChainMap_f] using comp_singularSubdivisionX_mem_chainRange hf)
    (fun _ _ hf ↦ by
      simpa only [singularSubdivisionHomotopy_hom] using comp_singularPrismX_mem_chainRange hf)
    (fun _ σ ↦ by
      obtain ⟨m, hm⟩ := exists_iterate_singularSubdivision_factor_small R U hU hcov σ
      exact ⟨m, (mem_chainRange_iff _).2 (hm m le_rfl)⟩)

/-- The forward map of the small-chain homotopy equivalence is the inclusion of the chains
subordinate to the cover. -/
@[simp]
lemma smallSingularChainHomotopyEquiv_hom :
    (smallSingularChainHomotopyEquiv R U hU hcov).hom =
      SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R :=
  chainComplexMapHomotopyEquivOfSubdivision_hom _ _ _

/-- The isomorphism on homology induced by the inclusion of the chains subordinate to an open
cover.  Since the inclusion is natural in the covered space, so is this isomorphism, whereas the
homotopy inverse underlying it is not. -/
def smallSingularHomologyIso [CategoryWithHomology C] (n : ℕ) :
    ((X.smallSingularSubcomplex U : SSet).chainComplex R).homology n ≅
      ((TopCat.toSSet.obj X).chainComplex R).homology n :=
  (smallSingularChainHomotopyEquiv R U hU hcov).toHomologyIso n

@[simp]
lemma smallSingularHomologyIso_hom [CategoryWithHomology C] (n : ℕ) :
    (smallSingularHomologyIso R U hU hcov n).hom = HomologicalComplex.homologyMap
      (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) n := by
  rw [← smallSingularChainHomotopyEquiv_hom R U hU hcov]
  rfl

/-- The inclusion of the chains subordinate to an open cover induces an isomorphism on homology
in every degree. -/
theorem isIso_homologyMap_smallSingularChainι [CategoryWithHomology C] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) n) := by
  rw [← smallSingularHomologyIso_hom R U hU hcov n]
  infer_instance

/-- The inclusion of the chains subordinate to an open cover is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_smallSingularSubcomplex_ι [CategoryWithHomology C] :
    QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_smallSingularChainι R U hU hcov n

end TauCeti
