/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Homotopy
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import Library.ThirdParty.Algebra.Homology.Homotopy

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Subdivision/Subcomplex.lean). -/

public section

noncomputable section

open CategoryTheory Limits Convexity Simplicial AlgebraicTopology Opposite

universe w v u

namespace SSet.Subcomplex

variable {X : TopCat.{w}}

/-- A subcomplex of the singular simplicial set of a space is *affinely stable* when the composite
of any of its simplices `σ : Δᵐ → X` with an affine map `Δᵏ → Δᵐ` of standard simplices, given by
its vertices `v`, is again a simplex of the subcomplex. -/
class IsAffineStable (S : (TopCat.toSSet.obj X).Subcomplex) : Prop where
  /-- Precomposing a simplex of the subcomplex with an affine map gives a simplex of the
  subcomplex. -/
  comp_affineMapMk_mem {m k : ℕ} {σ : TopCat.toSSet.obj X _⦋m⦌} (hσ : σ ∈ S.obj (op ⦋m⦌))
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ σ).comp (StdSimplex.continuousAffineMapMk v)) ∈
      S.obj (op ⦋k⦌)

/-- The intersection of two affinely stable subcomplexes is affinely stable. -/
instance (S T : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable] [T.IsAffineStable] :
    (S ⊓ T).IsAffineStable where
  comp_affineMapMk_mem hσ v :=
    ⟨IsAffineStable.comp_affineMapMk_mem hσ.1 v, IsAffineStable.comp_affineMapMk_mem hσ.2 v⟩

end SSet.Subcomplex

namespace TauCeti

open AffineChain SSet.Subcomplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (S : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable]

namespace AffineChain

/-- Push an affine chain of `Δᵐ` forward along a simplex `σ` of an affinely stable subcomplex `S`,
with values in the chains of `S`: a vertex tuple `v` is sent to the summand of the simplex
`σ ∘ StdSimplex.continuousAffineMapMk v` of `S`. -/
def subcomplexChain {m : ℕ} (σ : (S : SSet) _⦋m⦌) (k : ℕ) :
    ((Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) →ₗ[ℤ]
      (R ⟶ ((S : SSet).chainComplex R).X k) :=
  Finsupp.linearCombination ℤ fun v ↦ (S : SSet).ιChainComplex
    ⟨(X.toSSetObjEquiv _).symm
      ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v)),
      IsAffineStable.comp_affineMapMk_mem σ.property v⟩

@[simp]
lemma subcomplexChain_single {m k : ℕ} (σ : (S : SSet) _⦋m⦌)
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (a : ℤ) :
    subcomplexChain R S σ k (Finsupp.single v a) = a • (S : SSet).ιChainComplex
      ⟨(X.toSSetObjEquiv _).symm
        ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v)),
        IsAffineStable.comp_affineMapMk_mem σ.property v⟩ := by
  simp [subcomplexChain]

/-- Pushing forward inside an affinely stable subcomplex agrees with the ordinary push-forward
after inclusion into singular chains. -/
@[reassoc (attr := simp)]
lemma subcomplexChain_ι {m k : ℕ} (σ : (S : SSet) _⦋m⦌)
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) :
    subcomplexChain R S σ k c ≫ (SSet.chainComplexMap S.ι R).f k =
      singularChain R (X.toSSetObjEquiv _ σ.val) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Preadditive.add_comp, hc, hd]
  | single v a => simp [SSet.ι_chainComplexMap_f]

end AffineChain

/-- Barycentric subdivision restricted to the chains of an affinely stable subcomplex, in
degree `n`. -/
def subcomplexSubdivisionX (n : ℕ) :
    ((S : SSet).chainComplex R).X n ⟶ ((S : SSet).chainComplex R).X n :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n)
    fun σ ↦ subcomplexChain R S σ n (subdivision _ n (simplex n))

@[reassoc (attr := simp)]
lemma ιChainComplex_subcomplexSubdivisionX {n : ℕ} (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ subcomplexSubdivisionX R S n =
      subcomplexChain R S σ n (subdivision _ n (simplex n)) :=
  Cofan.IsColimit.fac _ _ σ

/-- Inclusion intertwines the restricted and ordinary subdivision operators. -/
@[reassoc (attr := simp)]
lemma subcomplexSubdivisionX_ι (n : ℕ) :
    subcomplexSubdivisionX R S n ≫ (SSet.chainComplexMap S.ι R).f n =
      (SSet.chainComplexMap S.ι R).f n ≫ singularSubdivisionX R X n := by
  ext σ
  simp [singularChain_subdivision_simplex, SSet.ι_chainComplexMap_f_assoc]

@[simp]
lemma subcomplexSubdivisionX_zero : subcomplexSubdivisionX R S 0 = 𝟙 _ := by
  apply (cancel_mono ((SSet.chainComplexMap S.ι R).f 0)).1
  simp

/-- Barycentric subdivision as a chain endomorphism of the chains of an affinely stable
subcomplex. -/
def subcomplexSubdivisionChainMap : (S : SSet).chainComplex R ⟶ (S : SSet).chainComplex R where
  f n := subcomplexSubdivisionX R S n
  comm' i j _ := by
    apply (cancel_mono ((SSet.chainComplexMap S.ι R).f j)).1
    simp only [Category.assoc, ← HomologicalComplex.Hom.comm,
      ← HomologicalComplex.Hom.comm_assoc, subcomplexSubdivisionX_ι_assoc,
      subcomplexSubdivisionX_ι]
    simpa only [singularSubdivisionChainMap_f, Category.assoc] using
      congrArg ((SSet.chainComplexMap S.ι R).f i ≫ ·) ((singularSubdivisionChainMap R X).comm i j)

@[simp]
lemma subcomplexSubdivisionChainMap_f (n : ℕ) :
    (subcomplexSubdivisionChainMap R S).f n = subcomplexSubdivisionX R S n := (rfl)

/-- The prism operator of barycentric subdivision restricted to the chains of an affinely stable
subcomplex. -/
def subcomplexPrismX (n : ℕ) :
    ((S : SSet).chainComplex R).X n ⟶ ((S : SSet).chainComplex R).X (n + 1) :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n)
    fun σ ↦ subcomplexChain R S σ (n + 1) (prismModel n)

@[reassoc (attr := simp)]
lemma ιChainComplex_subcomplexPrismX {n : ℕ} (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ subcomplexPrismX R S n =
      subcomplexChain R S σ (n + 1) (prismModel n) :=
  Cofan.IsColimit.fac _ _ σ

/-- Inclusion intertwines the restricted and ordinary prism operators. -/
@[reassoc (attr := simp)]
lemma subcomplexPrismX_ι (n : ℕ) :
    subcomplexPrismX R S n ≫ (SSet.chainComplexMap S.ι R).f (n + 1) =
      (SSet.chainComplexMap S.ι R).f n ≫ singularPrismX R X n := by
  ext σ
  simp [SSet.ι_chainComplexMap_f_assoc]

@[simp]
lemma subcomplexPrismX_zero : subcomplexPrismX R S 0 = 0 := by
  ext σ
  simp

/-- The prism homotopy formula holds on the chains of an affinely stable subcomplex. -/
lemma subcomplexPrismX_boundary_add_boundary_subcomplexPrismX (n : ℕ) :
    ((S : SSet).chainComplex R).d (n + 1) n ≫ subcomplexPrismX R S n +
        subcomplexPrismX R S (n + 1) ≫ ((S : SSet).chainComplex R).d (n + 2) (n + 1) =
      𝟙 _ - subcomplexSubdivisionX R S (n + 1) := by
  apply (cancel_mono ((SSet.chainComplexMap S.ι R).f (n + 1))).1
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
    ← HomologicalComplex.Hom.comm, ← HomologicalComplex.Hom.comm_assoc,
    subcomplexPrismX_ι_assoc, subcomplexPrismX_ι, subcomplexSubdivisionX_ι, Category.id_comp]
  simpa only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id, Category.assoc] using
    congrArg ((SSet.chainComplexMap S.ι R).f (n + 1) ≫ ·)
      (singularPrismX_boundary_add_boundary_singularPrismX R X n)

/-- Subdivision of the chains of an affinely stable subcomplex is chain homotopic to the
identity, through the prism operator. -/
def subcomplexSubdivisionHomotopy : Homotopy (𝟙 _) (subcomplexSubdivisionChainMap R S) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _ (subcomplexPrismX R S) (by simp)
    fun n ↦ by simp [subcomplexPrismX_boundary_add_boundary_subcomplexPrismX]

@[simp]
lemma subcomplexSubdivisionHomotopy_hom (n : ℕ) :
    (subcomplexSubdivisionHomotopy R S).hom n (n + 1) = subcomplexPrismX R S n :=
  Homotopy.mkChainComplex_hom_succ _ _ _ _ n

/-- Subdivision acts as the identity on the homology of the chains of an affinely stable
subcomplex. -/
@[simp]
lemma homologyMap_subcomplexSubdivisionChainMap [CategoryWithHomology C] (n : ℕ) :
    HomologicalComplex.homologyMap (subcomplexSubdivisionChainMap R S) n = 𝟙 _ := by
  rw [← (subcomplexSubdivisionHomotopy R S).homologyMap_eq n,
    HomologicalComplex.homologyMap_id]

variable {Y : TopCat.{w}} (T : (TopCat.toSSet.obj Y).Subcomplex) [T.IsAffineStable]
  (f : X ⟶ Y) (g : (S : SSet) ⟶ (T : SSet)) (hg : g ≫ T.ι = S.ι ≫ TopCat.toSSet.map f)

include hg

end TauCeti
