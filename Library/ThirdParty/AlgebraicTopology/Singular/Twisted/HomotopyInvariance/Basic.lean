/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homotopy
public import Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Basic
public import Library.ThirdParty.CategoryTheory.EqToHom
public import Library.ThirdParty.Topology.UnitInterval.Contractible

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Twisted/HomotopyInvariance/Basic.lean). -/

public section

noncomputable section

open CategoryTheory SimplexCategory Opposite TauCeti.LocalCoefficientSystem

open scoped Simplicial

universe u v w

namespace TopCat.Homotopy

variable {R : Type u} [Ring R] {X Y : TopCat.{v}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)

/-- The simplices of the combinatorial homotopy extracted from a homotopy `H` are obtained by
evaluating `H` on a degeneracy of the given simplex and on a parametrization of the unit
interval. -/
lemma simplexMap_toSimplicialObjectHomotopy_h_apply {n : ℕ} (i : Fin (n + 1))
    (x : (TopCat.toSSet.obj X) _⦋n⦌) (p : SimplexCategory.toTop.{v}.obj ⦋n + 1⦌) :
    TauCeti.TopCat.simplexMap (H.toSSet.toSimplicialObjectHomotopy.h i x) p =
      H (TopCat.I.homeomorph (TauCeti.TopCat.simplexMap
          (SSet.stdSimplex.toSSetObjI.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc)) p),
        TauCeti.TopCat.simplexMap x (SimplexCategory.toTop.map (SimplexCategory.σ i) p)) := by
  change H.h (TauCeti.TopCat.simplexMap
    ((Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I).app _ ⟨_, _⟩) p) = _
  rw [TauCeti.TopCat.simplexMap_μ_apply]
  rfl

/-- The combinatorial homotopy extracted from a homotopy `H` from `f` to `g` starts every simplex
at the image under `f` of its initial vertex. -/
lemma initialVertex_toSimplicialObjectHomotopy_h {n : ℕ} (i : Fin (n + 1))
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    initialVertex (H.toSSet.toSimplicialObjectHomotopy.h i σ) =
      (FundamentalGroupoid.map f.hom).obj (initialVertex σ) := by
  have h := congr(TauCeti.TopCat.simplexMap
    $(SSet.Homotopy.map_const_toSimplicialObjectHomotopy_h H.toSSet i σ)
    (toTopInitialVertex ⦋0⦌))
  simp only [TauCeti.TopCat.simplexMap_map, TauCeti.TopCat.simplexMap_app,
    ContinuousMap.comp_apply] at h
  rw [toTop_map_toTopInitialVertex _ rfl, toTop_map_toTopInitialVertex _ rfl] at h
  exact congrArg FundamentalGroupoid.mk h

/-- The first edge of the image of a vertex `y` under the combinatorial homotopy extracted from a
homotopy `H` runs along the path `t ↦ H (t, y)`. -/
lemma pathTransport_toSimplicialObjectHomotopy_h_zero_heq (y : (TopCat.toSSet.obj X) _⦋0⦌) :
    pathTransport (H.toSSet.toSimplicialObjectHomotopy.h 0 y) (toTopInitialVertex ⦋1⦌)
        (toTop.map (δ 0) (toTopInitialVertex ⦋0⦌)) ≍
      (⟦H.evalAt (TauCeti.TopCat.simplexMap y (toTopInitialVertex ⦋0⦌))⟧ :
        FundamentalGroupoid.mk (f (TauCeti.TopCat.simplexMap y (toTopInitialVertex ⦋0⦌))) ⟶
          FundamentalGroupoid.mk (g (TauCeti.TopCat.simplexMap y (toTopInitialVertex ⦋0⦌)))) := by
  set x := TauCeti.TopCat.simplexMap y (toTopInitialVertex ⦋0⦌)
  let ψ : C(toTop.{v}.obj ⦋1⦌, unitInterval) :=
    ⟨fun p ↦ TopCat.I.homeomorph (TauCeti.TopCat.simplexMap
      (SSet.stdSimplex.toSSetObjI.app (op ⦋1⦌) (SSet.stdSimplex.objMk₁ 1)) p), by fun_prop⟩
  let Γ : C(unitInterval, Y) := ⟨fun t ↦ H (t, x), by fun_prop⟩
  have hF : TauCeti.TopCat.simplexMap (H.toSSet.toSimplicialObjectHomotopy.h 0 y) =
      Γ.comp ψ := by
    ext p
    rw [simplexMap_toSimplicialObjectHomotopy_h_apply]
    exact congrArg (fun z ↦ H (_, TauCeti.TopCat.simplexMap y z)) (Subsingleton.elim _ _)
  have hz : ψ (toTopInitialVertex ⦋1⦌) = 0 :=
    TauCeti.TopCat.homeomorph_simplexMap_toSSetObjI_toTopInitialVertex
  have hw : ψ (toTop.map (δ 0) (toTopInitialVertex ⦋0⦌)) = 1 :=
    TauCeti.TopCat.homeomorph_simplexMap_toSSetObjI_toTop_map_δ_zero
  let path01 : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  rw [pathTransport_def, hF, FundamentalGroupoid.map_comp_map,
    Subsingleton.elim ((FundamentalGroupoid.map ψ).map _) ⟦path01.cast hz hw⟧]
  refine HEq.trans (heq_of_eq ?_) (Path.Homotopic.Quotient.cast_heq
    ((congrArg (fun t ↦ H (t, x)) hz).trans (H.apply_zero x))
    ((congrArg (fun t ↦ H (t, x)) hw).trans (H.apply_one x)))
  exact congrArg _ (Path.ext rfl)

/-- On the summand of a simplex `σ` with at least one edge, the transport along the zeroth face of
the simplex `h (j + 1) σ` of the combinatorial homotopy is the image under `f` of the transport
along the zeroth face of `σ`. -/
lemma vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_succ_heq {k : ℕ} (j : Fin (k + 1))
    (σ : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    vertexTransport (δ 0).op (H.toSSet.toSimplicialObjectHomotopy.h j.succ σ) ≍
      (FundamentalGroupoid.map f.hom).map (vertexTransport (δ 0).op σ) := by
  refine (vertexTransport_δ_zero_heq _).trans ?_
  refine (pathTransport_heq
    (SSet.Homotopy.map_mkOfLe_toSimplicialObjectHomotopy_h_succ H.toSSet j σ) rfl rfl).trans ?_
  rw [← map_pathTransport]
  refine Functor.map_heq _ ?_ ?_ (vertexTransport_δ_zero_heq σ).symm
  · exact congrArg (fun z ↦ (⟨TauCeti.TopCat.simplexMap σ z⟩ : FundamentalGroupoid X))
      (toTop_map_mkOfLe_toTopInitialVertex k)
  · exact congrArg (fun z ↦ (⟨TauCeti.TopCat.simplexMap σ z⟩ : FundamentalGroupoid X))
      (toTop_map_mkOfLe_toTop_map_δ_zero k)

/-- On the summand of a simplex `σ`, the transport along the zeroth face of the simplex `h 0 σ` of
the combinatorial homotopy is transport along the path traced by `H` at the initial vertex of
`σ`. -/
lemma vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_zero_heq {k : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    vertexTransport (δ 0).op (H.toSSet.toSimplicialObjectHomotopy.h 0 σ) ≍
      (⟦H.evalAt (TauCeti.TopCat.simplexMap σ (toTopInitialVertex ⦋k⦌))⟧ :
        FundamentalGroupoid.mk (f (TauCeti.TopCat.simplexMap σ (toTopInitialVertex ⦋k⦌))) ⟶
          FundamentalGroupoid.mk (g (TauCeti.TopCat.simplexMap σ (toTopInitialVertex ⦋k⦌)))) := by
  refine (vertexTransport_δ_zero_heq _).trans ?_
  refine (pathTransport_heq
    (SSet.Homotopy.map_mkOfLe_toSimplicialObjectHomotopy_h_zero H.toSSet σ) rfl rfl).trans ?_
  refine (pathTransport_toSimplicialObjectHomotopy_h_zero_heq H _).trans ?_
  have hx : TauCeti.TopCat.simplexMap
      ((TopCat.toSSet.obj X).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op σ)
      (toTopInitialVertex ⦋0⦌) = TauCeti.TopCat.simplexMap σ (toTopInitialVertex ⦋k⦌) :=
    congrArg (TauCeti.TopCat.simplexMap σ) (toTop_map_toTopInitialVertex _ rfl)
  rw [hx]

variable (L : TauCeti.LocalCoefficientSystem.{u, v, max v w} R Y)

/-- The coefficient module of the pullback system at the initial vertex of a simplex is the
coefficient module at the initial vertex of its image under the combinatorial homotopy. -/
lemma obj_initialVertex_toSimplicialObjectHomotopy_h {n : ℕ} (i : Fin (n + 1))
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ((pullback f.hom).obj L).obj (initialVertex σ) =
      L.obj (initialVertex (H.toSSet.toSimplicialObjectHomotopy.h i σ)) :=
  congrArg L.obj (initialVertex_toSimplicialObjectHomotopy_h H i σ).symm

/-- The components of the simplicial homotopy of twisted chains induced by a homotopy. -/
private def twistedChainsHomotopyApp {n : ℕ} (i : Fin (n + 1)) :
    (twistedChains ((pullback f.hom).obj L)) _⦋n⦌ ⟶ (twistedChains L) _⦋n + 1⦌ :=
  twistedChainsDesc _ fun σ ↦ eqToHom (obj_initialVertex_toSimplicialObjectHomotopy_h H L i σ) ≫
    ιTwistedChains L (H.toSSet.toSimplicialObjectHomotopy.h i σ)

@[reassoc]
private lemma ιTwistedChains_twistedChainsHomotopyApp {n : ℕ} (i : Fin (n + 1))
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ιTwistedChains ((pullback f.hom).obj L) σ ≫ twistedChainsHomotopyApp H L i =
      eqToHom (obj_initialVertex_toSimplicialObjectHomotopy_h H L i σ) ≫
        ιTwistedChains L (H.toSSet.toSimplicialObjectHomotopy.h i σ) :=
  ιTwistedChains_twistedChainsDesc _ _ _

/-- A homotopy `H` from `f` to `g` induces a simplicial homotopy from the morphism of twisted
chains induced by `f` to the morphism induced by `g`, preceded by the identification of the
pullback systems along `H`. It sends the summand of a simplex `σ` identically onto the summand of
the simplex `h i σ` of the combinatorial homotopy `H.toSSet.toSimplicialObjectHomotopy`. -/
def twistedChainsHomotopy :
    SimplicialObject.Homotopy (twistedChainsMap f L)
      (twistedChainsCoefficientMap ((pullbackHomotopyIso H).hom.app L) ≫ twistedChainsMap g L)
    where
  h i := twistedChainsHomotopyApp H L i
  h_zero_comp_δ_zero n := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    simp only [SimplicialObject.δ, NatTrans.comp_app, ιTwistedChains_twistedChainsHomotopyApp_assoc,
      ιTwistedChains_twistedChainsMap_app, ιTwistedChains_twistedChainsCoefficientMap_app_assoc,
      ιTwistedChains_map, pullbackHomotopyIso_hom_app_app]
    have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_zero_comp_δ_zero n) σ)
    rw [← Category.assoc]
    exact comp_ιTwistedChains_eq_of_heq L hτ ((eqToHom_comp_heq _ _).trans (Functor.map_heq L
      (initialVertex_toSimplicialObjectHomotopy_h H 0 σ) (congrArg initialVertex hτ)
      (vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_zero_heq H σ)))
  h_last_comp_δ_last n := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    simp only [SimplicialObject.δ, ιTwistedChains_twistedChainsHomotopyApp_assoc,
      ιTwistedChains_twistedChainsMap_app, ιTwistedChains_map_δ_of_ne_zero L Fin.last_pos.ne']
    rw [eqToHom_trans_assoc]
    exact (eqToHom_comp_ιTwistedChains_eq L
      congr($(H.toSSet.toSimplicialObjectHomotopy.h_last_comp_δ_last n) σ) _ rfl).trans
      (Category.id_comp _)
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_succ_comp_δ_castSucc_of_lt i j hij) σ)
    obtain rfl | hi := eq_or_ne i 0
    ·
      simp only [SimplicialObject.δ, ιTwistedChains_twistedChainsHomotopyApp_assoc,
        ιTwistedChains_map_assoc, ιTwistedChains_map, ιTwistedChains_twistedChainsHomotopyApp]
      rw [← Category.assoc, ← Category.assoc]
      exact comp_ιTwistedChains_eq_of_heq L hτ ((eqToHom_comp_heq _ _).trans ((Functor.map_heq L
        (initialVertex_toSimplicialObjectHomotopy_h H j.succ σ)
        ((congrArg initialVertex hτ).trans (initialVertex_toSimplicialObjectHomotopy_h H j _))
        (vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_succ_heq H j σ)).trans
        (comp_eqToHom_heq _ _).symm))
    · simp only [SimplicialObject.δ, ιTwistedChains_twistedChainsHomotopyApp_assoc,
        ιTwistedChains_map_δ_of_ne_zero L (Fin.castSucc_ne_zero_iff.mpr hi),
        ιTwistedChains_map_δ_of_ne_zero_assoc _ hi, ιTwistedChains_twistedChainsHomotopyApp]
      rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
      exact eqToHom_comp_ιTwistedChains_eq L hτ _ _
  h_succ_comp_δ_castSucc_succ j := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    simp only [SimplicialObject.δ, ιTwistedChains_twistedChainsHomotopyApp_assoc,
      ιTwistedChains_map_δ_of_ne_zero L (Fin.succ_ne_zero _)]
    rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    exact eqToHom_comp_ιTwistedChains_eq L
      congr($(H.toSSet.toSimplicialObjectHomotopy.h_succ_comp_δ_castSucc_succ j) σ) _ _
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    have hi : i ≠ 0 := by
      rintro rfl
      exact Fin.not_lt_zero _ hji
    simp only [SimplicialObject.δ, ιTwistedChains_twistedChainsHomotopyApp_assoc,
      ιTwistedChains_map_δ_of_ne_zero L (Fin.succ_ne_zero _),
      ιTwistedChains_map_δ_of_ne_zero_assoc _ hi, ιTwistedChains_twistedChainsHomotopyApp]
    rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    exact eqToHom_comp_ιTwistedChains_eq L
      congr($(H.toSSet.toSimplicialObjectHomotopy.h_castSucc_comp_δ_succ_of_lt i j hji) σ) _ _
  h_comp_σ_castSucc_of_le i j hij := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    simp only [SimplicialObject.σ, ιTwistedChains_twistedChainsHomotopyApp_assoc,
      ιTwistedChains_map_σ, ιTwistedChains_map_σ_assoc, ιTwistedChains_twistedChainsHomotopyApp]
    rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    exact eqToHom_comp_ιTwistedChains_eq L
      congr($(H.toSSet.toSimplicialObjectHomotopy.h_comp_σ_castSucc_of_le i j hij) σ) _ _
  h_comp_σ_succ_of_lt i j hji := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    simp only [SimplicialObject.σ, ιTwistedChains_twistedChainsHomotopyApp_assoc,
      ιTwistedChains_map_σ, ιTwistedChains_map_σ_assoc, ιTwistedChains_twistedChainsHomotopyApp]
    rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    exact eqToHom_comp_ιTwistedChains_eq L
      congr($(H.toSSet.toSimplicialObjectHomotopy.h_comp_σ_succ_of_lt i j hji) σ) _ _

/-- A homotopy `H` from `f` to `g` induces a chain homotopy from the map of twisted chain
complexes induced by `f` to the map induced by `g`, preceded by the identification of the pullback
systems along `H`. -/
def twistedChainComplexHomotopy :
    _root_.Homotopy (twistedChainComplexMap f L)
      (twistedChainComplexCoefficientMap ((pullbackHomotopyIso H).hom.app L) ≫
        twistedChainComplexMap g L) :=
  (H.twistedChainsHomotopy L).toTwistedChainComplexHomotopy

/-- **Homotopy invariance of homology with local coefficients**: homotopic maps induce the same map
on twisted singular homology, after the identification of the two pullback systems by transport
along the homotopy. -/
lemma twistedHomologyMap_eq_comp (k : ℕ) :
    twistedHomologyMap f L k =
      twistedHomologyCoefficientMap ((pullbackHomotopyIso H).hom.app L) k ≫
        twistedHomologyMap g L k :=
  ((H.twistedChainComplexHomotopy L).homologyMap_eq k).trans
    (HomologicalComplex.homologyMap_comp _ _ k)

end TopCat.Homotopy

namespace TopCat.Homotopy

variable {R : Type u} [Ring R] {X Y : TopCat.{v}} {a : X ⟶ Y} {b : Y ⟶ X}

/-- If `a ≫ b` is homotopic to the identity, then the composite of the maps induced by `a` and `b`
on twisted homology, preceded by the identification of `(a ≫ b)⁎M` with `a⁎(b⁎M)`, is an
isomorphism. -/
private lemma isIso_twistedHomologyMap_comp (H : TopCat.Homotopy (a ≫ b) (𝟙 X))
    (M : TauCeti.LocalCoefficientSystem.{u, v, max v w} R X) (k : ℕ) :
    IsIso (twistedHomologyCoefficientMap ((pullbackCompIso a.hom b.hom).hom.app M) k ≫
      twistedHomologyMap a ((pullback b.hom).obj M) k ≫ twistedHomologyMap b M k) := by
  rw [← twistedHomologyMap_comp, H.twistedHomologyMap_eq_comp, twistedHomologyMap_id]
  infer_instance

end TopCat.Homotopy

namespace ContinuousMap.HomotopyEquiv

variable {R : Type u} [Ring R] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A homotopy equivalence induces isomorphisms on singular homology with local
coefficients**: for a homotopy equivalence `e : X ≃ₕ Y` and a local coefficient system `L` on `Y`,
the map `H_k(X; e⁎L) ⟶ H_k(Y; L)` is an isomorphism. -/
theorem isIso_twistedHomologyMap (e : X ≃ₕ Y)
    (L : TauCeti.LocalCoefficientSystem.{u, v, max v w} R (TopCat.of Y)) (k : ℕ) :
    IsIso (twistedHomologyMap (TopCat.ofHom e.toFun) L k) := by
  let f := TopCat.ofHom e.toFun
  let g := TopCat.ofHom e.invFun
  have h₁ := TopCat.Homotopy.isIso_twistedHomologyMap_comp (a := g) (b := f) e.right_inv.some L k
  have h₂ := TopCat.Homotopy.isIso_twistedHomologyMap_comp (a := f) (b := g) e.left_inv.some
    ((pullback f.hom).obj L) k
  rw [← Category.assoc] at h₁ h₂
  have : Mono (twistedHomologyMap g ((pullback f.hom).obj L) k) :=
    (mono_comp_iff_of_isIso
      (twistedHomologyCoefficientMap ((pullbackCompIso g.hom f.hom).hom.app L) k) _).1
        (mono_of_mono _ (twistedHomologyMap f L k))
  have : Epi (twistedHomologyMap g ((pullback f.hom).obj L) k) :=
    @epi_of_epi _ _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ h₂)
  have := isIso_of_mono_of_epi (twistedHomologyMap g ((pullback f.hom).obj L) k)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ (twistedHomologyMap f L k) (by infer_instance) h₁

/-- **A homotopy equivalence induces a quasi-isomorphism of singular chains with local
coefficients.** -/
theorem quasiIso_twistedChainComplexMap (e : X ≃ₕ Y)
    (L : TauCeti.LocalCoefficientSystem.{u, v, max v w} R (TopCat.of Y)) :
    QuasiIso (twistedChainComplexMap (TopCat.ofHom e.toFun) L) :=
  (quasiIso_iff _).2 fun k ↦
    (quasiIsoAt_iff_isIso_homologyMap _ k).2 (e.isIso_twistedHomologyMap L k)

end ContinuousMap.HomotopyEquiv
