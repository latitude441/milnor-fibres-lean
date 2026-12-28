/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Isomorphism
public import Library.ThirdParty.AlgebraicTopology.Singular.Coefficients.ULift
public import Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Reduced

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Comparison.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

open scoped Topology Topology.Homotopy

universe u v w

namespace HomotopyGroup

open TauCeti

section Small

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {n : ℕ}

/-- **The cubical Hurewicz equivalence with ordinary singular homology.** If
`πₖ(X, x)` is trivial for every `k < n + 2`, then `πₙ₊₂(X, x)` is additively equivalent to
degree-`n + 2` singular homology with integer coefficients.  Its forward map is the cubical
Hurewicz homomorphism followed by the inverse cubical--simplicial homology comparison. -/
def cubicalHurewiczSingularHomologyAddEquiv
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((singularChains ℤ).obj (TopCat.of X)).homology (n + 2) :=
  (cubicalHurewiczAddEquiv hX).trans
    (singularCubicalHomologyIso ℤ (TopCat.of X) (n + 2)).symm.toLinearEquiv.toAddEquiv

/-- The cubical Hurewicz equivalence with singular homology sends a homotopy class to its
cubical Hurewicz class, transported through the inverse cubical--simplicial comparison. -/
@[simp]
theorem cubicalHurewiczSingularHomologyAddEquiv_apply
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    cubicalHurewiczSingularHomologyAddEquiv hX a =
      (singularCubicalHomologyIso ℤ (TopCat.of X) (n + 2)).inv
        (cubicalHurewiczHom ℤ (n + 1) a) := by
  rw [cubicalHurewiczSingularHomologyAddEquiv, AddEquiv.trans_apply,
    cubicalHurewiczAddEquiv_apply]
  rfl

end Small

/-- The cubical Hurewicz class, transported to singular homology through the inverse
cubical--simplicial comparison, is natural in based maps, for coefficients in any ring `k` in the
same universe as the spaces. No connectivity hypothesis is needed. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ} (k : Type u) [Ring k]
    (f : C(X, Y)) (hf : f x = y) (a : Additive (HomotopyGroup (Fin (n + 1)) X x)) :
    HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) (n + 1)
        ((singularCubicalHomologyIso k (TopCat.of X) (n + 1)).inv (cubicalHurewiczHom k n a)) =
      (singularCubicalHomologyIso k (TopCat.of Y) (n + 1)).inv
        (cubicalHurewiczHom k n (Additive.ofMul (HomotopyGroup.map f hf a.toMul))) := by
  have hcomp :
      (singularCubicalHomologyIso k (TopCat.of X) (n + 1)).inv ≫
          HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) (n + 1) =
        HomologicalComplex.homologyMap
            ((normalizedCubicalChainComplex k).map (TopCat.ofHom f)) (n + 1) ≫
          (singularCubicalHomologyIso k (TopCat.of Y) (n + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact singularCubicalHomologyIso_hom_naturality (k := k) (TopCat.ofHom f) (n + 1)
  rw [← ModuleCat.comp_apply, hcomp, ModuleCat.comp_apply,
    cubicalHurewiczHom_apply, cubicalHurewiczHom_apply]
  exact congrArg (singularCubicalHomologyIso k (TopCat.of Y) (n + 1)).inv.hom
    (cubicalHurewicz_map k n f hf a.toMul).symm

section Universe

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ}

/-- **The cubical Hurewicz equivalence with ordinary singular homology in an arbitrary universe.**
If `πₖ(X, x)` is trivial for every `k < n + 2`, then `πₙ₊₂(X, x)` is additively equivalent to
degree-`n + 2` singular homology with universe-lifted integer coefficients
`ModuleCat.of ℤ (ULift.{u} ℤ)`. Its forward map is the cubical Hurewicz homomorphism over
`ULift.{u} ℤ`, transported through the inverse cubical--simplicial comparison and
`(TopCat.singularHomologyUliftAddEquiv ℤ (n + 2)).symm`. -/
def cubicalHurewiczSingularHomologyUliftAddEquiv
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) :=
  ((cubicalHurewiczUliftAddEquiv hX).trans
      (singularCubicalHomologyIso (ULift.{u} ℤ) (TopCat.of X)
        (n + 2)).symm.toLinearEquiv.toAddEquiv).trans
    ((TopCat.of X).singularHomologyUliftAddEquiv.{u, 0} ℤ (n + 2)).symm

/-- Explicit forward evaluation of `HomotopyGroup.cubicalHurewiczSingularHomologyUliftAddEquiv`. -/
@[simp]
theorem cubicalHurewiczSingularHomologyUliftAddEquiv_apply
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    cubicalHurewiczSingularHomologyUliftAddEquiv hX a =
      ((TopCat.of X).singularHomologyUliftAddEquiv.{u, 0} ℤ (n + 2)).symm
        ((singularCubicalHomologyIso (ULift.{u} ℤ) (TopCat.of X) (n + 2)).inv
          (cubicalHurewiczHom (ULift.{u} ℤ) (n + 1) a)) := by
  rw [cubicalHurewiczSingularHomologyUliftAddEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    cubicalHurewiczUliftAddEquiv_apply]
  rfl

end Universe

end HomotopyGroup
