/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import all Library.ThirdParty.Algebra.BigOperators.AlternatingSum
import all Library.ThirdParty.Algebra.BigOperators.Finset.PartialSum
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.Basic
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.Biprod
import all Library.ThirdParty.Algebra.Homology.HomologySequenceBiprod
import all Library.ThirdParty.Algebra.Homology.Homotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialObject.ChainHomotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Fiber
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.DeformationRetract
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Zero
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.InternalHom
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Restrict
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.StdSimplex
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.TopAdj
import all Library.ThirdParty.AlgebraicTopology.Singular.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Contractible
import all Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
import all Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Reduced
import all Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Reduced
import all Library.ThirdParty.AlgebraicTopology.Singular.ReducedRelative
import all Library.ThirdParty.AlgebraicTopology.Singular.Relative
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.AffineChain
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Homotopy
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Chains
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Subcomplex
import all Library.ThirdParty.AlgebraicTopology.Singular.Subspace
import all Library.ThirdParty.AlgebraicTopology.TopologicalSimplex
import all Library.ThirdParty.Analysis.Convex.StdSimplex
import all Library.ThirdParty.Analysis.Normed.Affine.Centroid
import all Library.ThirdParty.CategoryTheory.Limits.Shapes.Products
import all Library.ThirdParty.Data.Set.Lattice
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Barycenter
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Dist
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Topology
import all Library.ThirdParty.LinearAlgebra.AffineSpace.Centroid
import all Library.ThirdParty.Topology.Category.TopCat.Action
import all Library.ThirdParty.Topology.Category.TopCat.Fiber
import all Library.ThirdParty.Topology.Category.TopCat.Subspace
import all Library.ThirdParty.Topology.Category.TopPair
import all Library.ThirdParty.Topology.ContinuousMap.RestrictPreimage
import all Library.ThirdParty.Topology.Homotopy.Contractible
import all Library.ThirdParty.Topology.Sets.FinTwo
public import Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance

@[expose] public section

/-! Changed copy of lemmas of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/HomologySequenceBiprod.lean, TauCeti/AlgebraicTopology/SimplicialSet/Homology/MayerVietoris.lean,
TauCeti/AlgebraicTopology/Singular/Subdivision/Small and TauCeti/AlgebraicTopology/Singular/MayerVietoris/Basic.lean, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77): exactness of the Mayer-Vietoris sequence at the sum,
and naturality of the connecting map. The other lemmas of these files are in this library already. -/
set_option linter.all false
noncomputable section
open CategoryTheory Limits Topology
universe w v u

namespace SSet
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
variable {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
variable {Y₁ Y₂ Y₃ Y₄ : SSet.{w}} {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
  (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄)

theorem mv_zero (sq : CommSq t l r b) (n : ℕ) : mayerVietorisToBiprod R t l n ≫ mayerVietorisFromBiprod R r b n = 0 := by
  simp [mayerVietorisToBiprod, mayerVietorisFromBiprod, ← homologyMap_comp, sq.w]

/-- exactness of the Mayer-Vietoris sequence at the sum -/
theorem mv_exact₂ (sq : IsPushout t l r b) [Mono t] (n : ℕ) : (ShortComplex.mk _ _ (mv_zero R sq.toCommSq n)).Exact := by
  have hS := shortExact_mayerVietoris R sq
  refine (ShortComplex.exact_iff_of_iso ?_).1 (hS.homology_exact₂ n)
  refine ShortComplex.isoMk (Iso.refl _) (HomologicalComplex.homologyBiprodIso _ _ n) (Iso.refl _) ?_ ?_
  · refine (Category.id_comp _).trans (Eq.trans ?_ (HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom n).symm)
    show mayerVietorisToBiprod R t l n = _
    rw [mayerVietorisToBiprod, HomologicalComplex.homologyMap_neg]
  · exact (HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap n).trans (Category.comp_id _).symm

/-- naturality of the connecting map -/
theorem mv_naturality (sq : IsPushout t l r b) [Mono t] (sq' : IsPushout t' l' r' b') [Mono t']
    (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l') (hr : r ≫ φ₄ = φ₂ ≫ r')
    (hb : b ≫ φ₄ = φ₃ ≫ b') (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisδ R sq n m h ≫ SSet.homologyMap φ₁ R m =
      SSet.homologyMap φ₄ R n ≫ mayerVietorisδ R sq' n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (mayerVietorisShortComplexMap R sq sq' ht hl hr hb) _ _ n m h
end SSet

namespace TopCat
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

theorem small_ι {Y : TopCat.{w}} {ι κ : Type} (U : ι → Set X) (V : κ → Set Y) (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    X.smallSingularSubcomplexMap U V f r hf ≫ (Y.smallSingularSubcomplex V).ι = (X.smallSingularSubcomplex U).ι ≫ TopCat.toSSet.map f :=
  SSet.Subcomplex.lift_ι _ _

theorem small_nat {Y : TopCat.{w}} {ι κ : Type} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) (V : κ → Set Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) (hV : ∀ j, IsOpen (V j)) (hcovV : ⋃ j, V j = Set.univ) (n : ℕ) :
    (TauCeti.smallSingularHomologyIso R U hU hcov n).hom ≫ SSet.homologyMap (TopCat.toSSet.map f) R n =
      SSet.homologyMap (X.smallSingularSubcomplexMap U V f r hf) R n ≫ (TauCeti.smallSingularHomologyIso R V hV hcovV n).hom := by
  rw [TauCeti.smallSingularHomologyIso_hom, TauCeti.smallSingularHomologyIso_hom]
  show SSet.homologyMap _ R n ≫ _ = _ ≫ SSet.homologyMap _ R n
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, small_ι]

theorem to_small {Y : TopCat.{w}} {ι κ : Type} (U : ι → Set X) (V : κ → Set Y) (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
    {S : Set X} {S' : Set Y} {i : ι} (h : S ⊆ U i) (h' : S' ⊆ V (r i)) (hS : Set.MapsTo f S S') :
    toSmallSingularSubcomplex U h ≫ X.smallSingularSubcomplexMap U V f r hf = toSSet.map (ofHom ⟨hS.restrict, f.hom.continuous.restrict hS⟩) ≫ toSmallSingularSubcomplex V h' := by
  rw [← cancel_mono (Y.smallSingularSubcomplex V).ι, Category.assoc, small_ι, toSmallSingularSubcomplex_ι_assoc, Category.assoc, toSmallSingularSubcomplex_ι, ← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem mv_sq (U V : Set X) : CommSq (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) (toSSet.map (ofHom (ContinuousMap.subtypeVal U)))
      (toSSet.map (ofHom (ContinuousMap.subtypeVal V))) := ⟨by rw [← Functor.map_comp, ← Functor.map_comp]; rfl⟩

include hU hV hUV in
/-- exactness of the Mayer-Vietoris sequence at `Hₙ(U) ⊞ Hₙ(V)` -/
theorem mv_exact₂ (n : ℕ) : (ShortComplex.mk _ _ (SSet.mv_zero R (mv_sq U V) n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (SSet.mv_exact₂ R (isPushout_toSSet_inter_smallSingularSubcomplex U V) n)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (TauCeti.smallSingularHomologyIso R _ (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) n)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]) ?_
  dsimp only
  rw [TauCeti.smallSingularHomologyIso_hom, Iso.refl_hom, Category.id_comp]
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [SSet.inl_mayerVietorisFromBiprod, SSet.inl_mayerVietorisFromBiprod_assoc]
    show _ = _ ≫ SSet.homologyMap _ R n
    rw [← SSet.homologyMap_comp, toSmallSingularSubcomplex_ι]
  · rw [SSet.inr_mayerVietorisFromBiprod, SSet.inr_mayerVietorisFromBiprod_assoc]
    show _ = _ ≫ SSet.homologyMap _ R n
    rw [← SSet.homologyMap_comp, toSmallSingularSubcomplex_ι]

variable {Y : TopCat.{w}} {U' V' : Set Y} (hU' : IsOpen U') (hV' : IsOpen V')
  (hUV' : U' ∪ V' = Set.univ) (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')

/-- naturality of the Mayer-Vietoris connecting map of an open cover -/
theorem mv_naturality (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisδ R hU hV hUV n m h ≫
        SSet.homologyMap (toSSet.map (ofHom ⟨(hfU.inter_inter hfV).restrict,
          f.hom.continuous.restrict (hfU.inter_inter hfV)⟩)) R m =
      SSet.homologyMap (toSSet.map f) R n ≫ mayerVietorisδ R hU' hV' hUV' n m h := by
  have hf : ∀ i, Set.MapsTo f (![U, V] i) (![U', V'] (id i)) := by
    simp [Fin.forall_fin_two, hfU, hfV]
  have hsmall := small_nat R ![U, V] (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) ![U', V'] f id hf
    (hU'.vecCons hV') ((U'.iUnion_vecCons_pair V').trans hUV') n
  have hnat := SSet.mv_naturality R
    (toSSet.map (ofHom ⟨(hfU.inter_inter hfV).restrict, f.hom.continuous.restrict (hfU.inter_inter hfV)⟩))
    (toSSet.map (ofHom ⟨hfU.restrict, f.hom.continuous.restrict hfU⟩))
    (toSSet.map (ofHom ⟨hfV.restrict, f.hom.continuous.restrict hfV⟩))
    (X.smallSingularSubcomplexMap ![U, V] ![U', V'] f id hf)
    (isPushout_toSSet_inter_smallSingularSubcomplex U V)
    (isPushout_toSSet_inter_smallSingularSubcomplex U' V') ?_ ?_ ?_ ?_ n m h
  · rw [mayerVietorisδ, mayerVietorisδ, Category.assoc, hnat, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, hsmall, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  · rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  · exact to_small _ _ f id hf _ _ hfU
  · exact to_small _ _ f id hf _ _ hfV
end TopCat
end
