/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Library.ThirdParty.AlgebraicTopology.TopologicalSimplex
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.TopAdj

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/ModuleChains/Basic.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

universe u

namespace TauCeti

variable (k : Type u) [Ring k]

/-- The **simplicial singular chain complex** functor with coefficients in the ring `k`. -/
abbrev singularChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)

/-- Singular homology with coefficients in `k` is, by definition, the homology of the simplicial
singular chains `singularChains k`. -/
theorem singularHomologyFunctor_obj_obj (X : TopCat.{u}) (i : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj X =
      ((singularChains k).obj X).homology i :=
  rfl

section Singular

variable {k}

/-- The chain of a singular simplex, with coefficient `a`. -/
abbrev simplexChain {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    ((singularChains k).obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ a

/-- Linear maps out of simplicial singular chains agree when they agree on simplices. -/
theorem singularChains_linearMap_ext {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module k V] {L L' : ((singularChains k).obj X).X n →ₗ[k] V}
    (h : ∀ σ, L (simplexChain σ 1) = L' (simplexChain σ 1)) : L = L' := by
  have : ModuleCat.ofHom L = ModuleCat.ofHom L' := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact h σ
  exact congrArg ModuleCat.Hom.hom this

/-- Pushing the chain of a simplex forward along a continuous map gives the chain of the
pushed-forward simplex, with the same coefficient. -/
theorem singularChains_map_f_simplexChain {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    ((singularChains k).map f).f n (simplexChain σ a) =
      simplexChain ((TopCat.toSSet.map f).app _ σ) a := by
  change (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k)).f n
    ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ a) =
      (TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of k k) _ a
  rw [← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]

/-- The linear map out of the singular `n`-chains with the given values on singular simplices. -/
def chainsDesc {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
    (f : (TopCat.toSSet.obj X) _⦋n⦌ → V) : ((singularChains k).obj X).X n →ₗ[k] V :=
  (Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f s)))).hom

/-- The linear map with given values on simplices takes the chain of a simplex with coefficient
`a` to `a` times the value on the simplex. -/
@[simp]
theorem chainsDesc_simplexChain {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module k V] (f : (TopCat.toSSet.obj X) _⦋n⦌ → V) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    chainsDesc f (simplexChain s a) = a • f s := by
  have h := Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f s))) s
  simp only [SSet.chainComplexXCofan, Cofan.inj, Cofan.mk_ι_app] at h
  exact congrArg (fun g ↦ g.hom a) h

end Singular

/-- The augmentation of the simplicial singular chains: the sum of the coefficients. -/
def singularAugment (X : TopCat.{u}) : ((singularChains k).obj X).X 0 →ₗ[k] k :=
  chainsDesc fun _ ↦ (1 : k)

variable {k} in
/-- The augmentation of the chain of a `0`-simplex with coefficient `a` is `a`. -/
@[simp]
theorem singularAugment_simplexChain (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋0⦌)
    (a : k) : singularAugment k X (simplexChain σ a) = a := by
  rw [singularAugment, chainsDesc_simplexChain, smul_eq_mul, mul_one]

variable {k}

/-- The augmentation of the simplicial singular chains is natural. -/
theorem singularAugment_map {X Y : TopCat.{u}} (f : X ⟶ Y) (x : ((singularChains k).obj X).X 0) :
    singularAugment k Y (((singularChains k).map f).f 0 x) = singularAugment k X x := by
  have := singularChains_linearMap_ext
    (L := singularAugment k Y ∘ₗ (((singularChains k).map f).f 0).hom)
    (L' := singularAugment k X) fun σ ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, singularChains_map_f_simplexChain,
        singularAugment_simplexChain]
  exact LinearMap.congr_fun this x

/-- The boundary of a singular simplex is the alternating sum of its faces. -/
@[simp]
theorem singularChains_d_simplexChain {X : TopCat.{u}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (a : k) :
    ((singularChains k).obj X).d (n + 1) n (simplexChain σ a) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • simplexChain ((TopCat.toSSet.obj X).δ i σ) a := by
  have h := congrArg (fun g ↦ g.hom a)
    (SSet.ιChainComplex_d (R := ModuleCat.of k k) (TopCat.toSSet.obj X) (n := n) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

/-- The augmentation of the simplicial singular chains vanishes on boundaries. -/
@[simp]
theorem singularAugment_d (X : TopCat.{u}) (x : ((singularChains k).obj X).X 1) :
    singularAugment k X (((singularChains k).obj X).d 1 0 x) = 0 := by
  have := singularChains_linearMap_ext
    (L := singularAugment k X ∘ₗ (((singularChains k).obj X).d 1 0).hom) (L' := 0) fun σ ↦ by
      rw [LinearMap.comp_apply, singularChains_d_simplexChain, map_sum]
      simp [Fin.sum_univ_succ, singularAugment_simplexChain]
  exact LinearMap.congr_fun this x

variable (k) in
/-- The augmentation of the simplicial singular chains, as a chain map to the coefficient ring
placed in degree `0`. -/
def singularChainsAugmentation (X : TopCat.{u}) :
    (singularChains k).obj X ⟶ (ChainComplex.single₀ (ModuleCat.{u} k)).obj (ModuleCat.of k k) :=
  (((singularChains k).obj X).toSingle₀Equiv _).symm
    ⟨ModuleCat.ofHom (singularAugment k X), by ext x; exact singularAugment_d X x⟩

variable (k) in
/-- In degree `0` the augmentation chain map is the augmentation. -/
@[simp]
theorem singularChainsAugmentation_f_zero (X : TopCat.{u}) :
    (singularChainsAugmentation k X).f 0 = ModuleCat.ofHom (singularAugment k X) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end TauCeti

namespace ContinuousMap

open TauCeti

variable (k : Type u) [Ring k] (n : ℕ)

/-- The map induced on degree-`n` singular homology with coefficients in `k` by a continuous
map. -/
abbrev singularHomologyMap {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) :
    ((singularChains k).obj (TopCat.of Y)).homology n →ₗ[k]
      ((singularChains k).obj (TopCat.of Z)).homology n :=
  (HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom g)) n).hom

variable {k n} in
/-- The identity map induces the identity on singular homology. -/
theorem singularHomologyMap_id {Y : Type u} [TopologicalSpace Y] (x) :
    singularHomologyMap k n (ContinuousMap.id Y) x = x := by
  rw [singularHomologyMap, TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply]

variable {k n} in
/-- Singular homology respects composition of continuous maps. -/
theorem singularHomologyMap_comp {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] (g : C(Z, W)) (g' : C(Y, Z)) (x) :
    singularHomologyMap k n (g.comp g') x =
      singularHomologyMap k n g (singularHomologyMap k n g' x) := by
  simp only [singularHomologyMap, TopCat.ofHom_comp, Functor.map_comp,
    HomologicalComplex.homologyMap_comp]
  rfl

variable {k n} in
/-- The identity map induces the identity linear map on singular homology. -/
@[simp]
theorem singularHomologyMap_id' {Y : Type u} [TopologicalSpace Y] :
    singularHomologyMap k n (ContinuousMap.id Y) = LinearMap.id :=
  LinearMap.ext singularHomologyMap_id

end ContinuousMap
