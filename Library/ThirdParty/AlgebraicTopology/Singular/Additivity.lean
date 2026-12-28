/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.ContinuousMap.Sigma
public import Mathlib.Topology.Sets.Opens
public import Library.ThirdParty.Algebra.Homology.ShortComplex.Colimit
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.TopAdj
public import Library.ThirdParty.AlgebraicTopology.Singular.Relative
public import Library.ThirdParty.Topology.Category.TopPair
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Additivity.lean). -/

public section

noncomputable section

open CategoryTheory Limits Convexity TopCat

universe w v u

namespace TauCeti

variable {ι : Type w} (X : ι → TopCat.{w}) (n : SimplexCategoryᵒᵖ)

/-- In each degree, the singular simplices of a disjoint union of spaces are exactly the singular
simplices of the summands: the topological simplex is connected, so a singular simplex of
`Σ i, X i` comes from a unique summand and a unique singular simplex there. -/
lemma toSSet_map_sigmaι_app_bijective : Function.Bijective
    (fun p : Σ i, (toSSet.obj (X i)).obj n ↦ (toSSet.map (sigmaι X p.1)).app n p.2) := by
  have key : Function.Bijective
      (fun p : Σ i, C(StdSimplex ℝ (Fin (n.unop.len + 1)), X i) ↦
        (ContinuousMap.sigmaMk (X := fun i ↦ ((X i : TopCat.{w}) : Type w)) p.1).comp p.2) := by
    have hcoe : ⇑(ContinuousMap.sigmaCodHomeomorph (StdSimplex ℝ (Fin (n.unop.len + 1)))
        (fun i ↦ ((X i : TopCat.{w}) : Type w))).symm =
        fun p ↦ (ContinuousMap.sigmaMk p.1).comp p.2 :=
      funext fun p ↦ ContinuousMap.sigmaCodHomeomorph_symm_apply _ _ p
    have h := (ContinuousMap.sigmaCodHomeomorph (StdSimplex ℝ (Fin (n.unop.len + 1)))
      (fun i ↦ ((X i : TopCat.{w}) : Type w))).symm.bijective
    rwa [hcoe] at h
  have hfun : (fun p : Σ i, (toSSet.obj (X i)).obj n ↦ (toSSet.map (sigmaι X p.1)).app n p.2) =
      (toSSetObjEquiv (of (Σ i, X i)) n).symm ∘
        (fun p : Σ i, C(StdSimplex ℝ (Fin (n.unop.len + 1)), X i) ↦
          (ContinuousMap.sigmaMk (X := fun i ↦ ((X i : TopCat.{w}) : Type w)) p.1).comp p.2) ∘
        (Equiv.sigmaCongrRight fun i ↦ toSSetObjEquiv (X i) n) := by
    ext ⟨i, x⟩
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply,
      TopCat.toSSetObjEquiv_toSSet_map_app]
    change (ContinuousMap.sigmaMk i).comp _ = _
    rfl
  rw [hfun]
  exact (Equiv.bijective _).comp (key.comp (Equiv.bijective _))

/-- In each degree, the singular simplices of a disjoint union form the coproduct of the singular
simplices of the summands. -/
def isColimitCofanToSSetObj :
    IsColimit (Cofan.mk ((toSSet.obj (of (Σ i, X i))).obj n)
      (fun i ↦ (toSSet.map (sigmaι X i)).app n) : Cofan fun i ↦ (toSSet.obj (X i)).obj n) :=
  ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
    (toSSet_map_sigmaι_app_bijective X n)).some

/-- The step from the degreewise statement to the functorial one: `TopCat.toSSet` preserves the
coproduct of the single family `X`, because colimits of simplicial sets are computed degreewise.
Only the shape-wide instance below is needed downstream. -/
private instance preservesColimit_discreteFunctor_toSSet :
    PreservesColimit (Discrete.functor X) toSSet.{w} :=
  preservesColimit_of_evaluation _ _ fun n ↦
    preservesColimit_of_preserves_colimit_cocone (sigmaCofanIsColimit X)
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm (isColimitCofanToSSetObj X n))

/-- The singular simplicial set functor preserves coproducts of families indexed by `ι`. -/
instance : PreservesColimitsOfShape (Discrete ι) toSSet.{w} where
  preservesColimit := preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm

section Chains

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- The singular chain complex with coefficients in `R` preserves coproducts of families indexed
by `ι`: it is the singular simplicial set functor followed by the simplicial chain complex
functor, and both preserve them. -/
instance : PreservesColimitsOfShape (Discrete ι)
    ((AlgebraicTopology.singularChainComplexFunctor.{w} C).obj R) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete ι)
    (toSSet.{w} ⋙ (SSet.chainComplexFunctor.{w} C).obj R))

/-- **Additivity of singular chains.** The singular chain complex of a disjoint union of spaces,
with coefficients in `R`, is the coproduct of the singular chain complexes of the summands, with
the inclusions of the summands as the cofan legs. -/
def isColimitCofanSingularChainComplex :
    IsColimit (Cofan.mk
      (((AlgebraicTopology.singularChainComplexFunctor.{w} C).obj R).obj (of (Σ i, X i)))
      (fun i ↦ ((AlgebraicTopology.singularChainComplexFunctor.{w} C).obj R).map (sigmaι X i)) :
      Cofan fun i ↦ ((AlgebraicTopology.singularChainComplexFunctor.{w} C).obj R).obj (X i)) :=
  isColimitCofanMkObjOfIsColimit _ X _ (sigmaCofanIsColimit X)

end Chains

section Homology

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete ι) C] (R : C) (k : ℕ)

/-- Singular homology in each degree, with coefficients in `R`, preserves coproducts of families
indexed by `ι` when such coproducts are exact in `C`: it is the singular chain complex followed by
homology, and both preserve them. -/
instance : PreservesColimitsOfShape (Discrete ι)
    ((AlgebraicTopology.singularHomologyFunctor.{w} C k).obj R) := by
  have h : (AlgebraicTopology.singularHomologyFunctor.{w} C k).obj R =
      (AlgebraicTopology.singularChainComplexFunctor.{w} C).obj R ⋙
        HomologicalComplex.homologyFunctor C _ k := by
    rfl
  rw [h]
  infer_instance

end Homology

end TauCeti

namespace TopPair

variable {ι : Type w} (P : ι → TopPair.{w})

section Chains

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- **Additivity of relative singular chains.** The relative singular chain complex of the
disjoint union `∐ᵢ (Xᵢ, Aᵢ)` of a family of topological pairs, with coefficients in `R`, is the
coproduct of the relative singular chain complexes of the pairs, with the inclusions of the
summands as the cofan legs. -/
def isColimitCofanSingularChainComplex :
    IsColimit (Cofan.mk ((sigma P).singularChainComplex R)
      fun i ↦ singularChainComplexMap (sigmaι P i) R) :=
  TauCeti.isColimitCofanMkCokernelCofork
    (fun i ↦ (P i).isColimitCokernelCoforkSingularChainComplex R)
    (TauCeti.isColimitCofanSingularChainComplex (fun i ↦ (P i).snd) C R)
    (TauCeti.isColimitCofanSingularChainComplex (fun i ↦ (P i).fst) C R)
    (fun i ↦ ((Functor.map_comp _ _ _).symm.trans
      ((congrArg ((AlgebraicTopology.singularChainComplexFunctor.{w} C).obj R).map
        (Hom.w (sigmaι P i))).trans (Functor.map_comp _ _ _))))
    ((sigma P).isColimitCokernelCoforkSingularChainComplex R) _
    (fun i ↦ (((SSetPair.chainComplexFunctorπ C).app R).naturality
      (toSSetPair.map (sigmaι P i))).symm)

end Chains

section Homology

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete ι) C] (R : C) (k : ℕ)

/-- **Additivity of relative singular homology.** If coproducts indexed by `ι` are exact in `C`,
then in every degree the relative singular homology of the disjoint union `∐ᵢ (Xᵢ, Aᵢ)` of a
family of topological pairs, with coefficients in `R`, is the coproduct of the relative singular
homologies of the pairs, with the maps induced by the inclusions of the summands as the cofan
legs. -/
def isColimitCofanSingularHomology :
    IsColimit (Cofan.mk ((sigma P).singularHomology R k)
      fun i ↦ TopPair.singularHomologyMap (sigmaι P i) R k) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor C _ k) _ _
    (isColimitCofanSingularChainComplex P C R)

variable {P} in
/-- **Additivity of relative singular homology along any coproduct of pairs.** If coproducts
indexed by `ι` are exact in `C`, relative singular homology carries every coproduct cofan of
topological pairs, not only the disjoint union `∐ᵢ (Xᵢ, Aᵢ)`, to a coproduct cofan in every
degree. -/
def isColimitCofanSingularHomologyOfIsColimit {c : Cofan P} (hc : IsColimit c) :
    IsColimit (Cofan.mk (c.pt.singularHomology R k)
      fun i ↦ TopPair.singularHomologyMap (c.inj i) R k) :=
  let e := (sigmaCofanIsColimit P).coconePointUniqueUpToIso hc
  IsColimit.ofIsoColimit (isColimitCofanSingularHomology P C R k)
    (Cofan.ext
      { hom := TopPair.singularHomologyMap e.hom R k
        inv := TopPair.singularHomologyMap e.inv R k
        hom_inv_id := by
          rw [← singularHomologyMap_comp, e.hom_inv_id, singularHomologyMap_id]
          rfl
        inv_hom_id := by
          rw [← singularHomologyMap_comp, e.inv_hom_id, singularHomologyMap_id]
          rfl }
      fun i ↦ (singularHomologyMap_comp _ _ _ _).symm.trans
        (congrArg (TopPair.singularHomologyMap · R k)
          ((sigmaCofanIsColimit P).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩)))

end Homology

end TopPair
