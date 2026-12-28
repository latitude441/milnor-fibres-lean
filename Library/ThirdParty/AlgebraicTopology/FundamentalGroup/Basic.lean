/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Library.ThirdParty.Compat437
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Basic
public import Library.ThirdParty.CategoryTheory.Groupoid.SingleObj
public import Library.MilnorBase.ThirdParty.PathHomotopy

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/FundamentalGroup/Basic.lean). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open CategoryTheory

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable {x : X} {y : Y} {z : Z}

/-- The identity map induces the identity homomorphism on fundamental groups. -/
@[simp]
theorem map_id {X : Type*} [TopologicalSpace X] (x : X) :
    map (ContinuousMap.id X) x = MonoidHom.id _ := by
  ext ⟨p⟩ : 1
  induction p using Path.Homotopic.Quotient.ind
  rfl

/-- The map on fundamental groups induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    map (g.comp f) x = (map g (f x)).comp (map f x) :=
  MonoidHom.ext fun p ↦ End.ext (FundamentalGroupoid.map_comp_map g f p.asHom)

/-- Converting a path-homotopy class of loops to the fundamental group and back is the identity. -/
@[simp]
theorem toPath_fromPath {X : Type*} [TopologicalSpace X] {x : X}
    (q : Path.Homotopic.Quotient x x) :
    toPath (fromPath q) = q :=
  rfl

/-- Every element of the fundamental group is the class of a chosen representative loop. -/
@[simp]
theorem fromPath_mk_out {X : Type*} [TopologicalSpace X] {x : X} (g : FundamentalGroup X x) :
    fromPath (Path.Homotopic.Quotient.mk (Quotient.out (toPath g))) = g :=
  congrArg End.of (Quotient.out_eq _)

/-- The maps induced on fundamental groups by two continuous maps compose to the map induced by
their composite: `mapOfEq g hg (mapOfEq f hf p) = mapOfEq (g.comp f) _ p`. -/
theorem mapOfEq_comp (g : C(Y, Z)) (f : C(X, Y)) (hf : f x = y) (hg : g y = z)
    (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf p) =
      FundamentalGroup.mapOfEq (g.comp f)
        (show (g.comp f) x = z by rw [ContinuousMap.comp_apply, hf, hg]) p := by
  simp only [FundamentalGroup.mapOfEq_apply]
  rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast,
    ← Path.Homotopic.Quotient.map_comp]

/-- Transporting the target basepoint along the reflexivity proof does nothing: `mapOfEq f rfl`
is Mathlib's `FundamentalGroup.map f x`.
This is the comparison needed whenever a statement phrased with a general basepoint equation
`f x = y` is applied to a lifting criterion phrased at the basepoint `f x` itself. -/
@[simp]
theorem mapOfEq_rfl (f : C(X, Y)) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext γ
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- The map induced on fundamental groups by the identity continuous map is the identity. -/
@[simp]
theorem mapOfEq_id (h : (ContinuousMap.id X) x = x) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) h p = p := by
  have h1 : FundamentalGroup.mapOfEq (ContinuousMap.id X) h p =
      FundamentalGroup.mapOfEq (ContinuousMap.id X)
        (rfl : (ContinuousMap.id X) x = (ContinuousMap.id X) x) p := by
    rfl
  have h2 : FundamentalGroup.mapOfEq (ContinuousMap.id X)
      (rfl : (ContinuousMap.id X) x = (ContinuousMap.id X) x) p = p := by
    rw [mapOfEq_rfl (f := ContinuousMap.id X), map_id]
    rfl
  exact h1.trans h2

/-- The induced map `mapOfEq` depends only on the underlying continuous map, not on the chosen
proof of the basepoint equation: two equal continuous maps induce the same map. -/
theorem mapOfEq_congr {f₁ f₂ : C(X, Y)} (hfe : f₁ = f₂) (h₁ : f₁ x = y) (h₂ : f₂ x = y)
    (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f₁ h₁ p = FundamentalGroup.mapOfEq f₂ h₂ p := by
  subst hfe
  rfl

/-- If `g ∘ f` is the identity, then the induced map of `g` undoes the induced map of `f`. -/
theorem mapOfEq_mapOfEq_of_comp_eq_id (g : C(Y, X)) (f : C(X, Y)) (hf : f x = y) (hg : g y = x)
    (hgf : g.comp f = ContinuousMap.id X) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf p) = p := by
  rw [mapOfEq_comp g f hf hg]
  exact (mapOfEq_congr hgf _ rfl p).trans (mapOfEq_id rfl p)

end FundamentalGroup

namespace TauCeti

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

variable {A : Type*} [TopologicalSpace A]

/-- Mapping a loop class represented by a path is represented by mapping that path. -/
theorem FundamentalGroup.map_fromPath {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (base : X)
    (q : Path base base) :
    _root_.FundamentalGroup.map f base
        (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map f.continuous)) := by
  simp only [← Path.Homotopic.Quotient.mk''_eq_mk]
  rfl

/-- **The induced map is trivial exactly loop by loop.** The map on fundamental groups induced by
`f` has trivial range if and only if every loop at the basepoint becomes nullhomotopic after
applying `f`. -/
theorem FundamentalGroup.map_range_eq_bot_iff {Y : Type*} [TopologicalSpace Y] (f : C(X, Y))
    (base : X) :
    (_root_.FundamentalGroup.map f base).range = ⊥ ↔
      ∀ γ : Path base base, (γ.map f.continuous).Homotopic (Path.refl (f base)) := by
  rw [MonoidHom.range_eq_bot_iff]
  constructor
  · intro h γ
    have h_map : _root_.FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ =
        _root_.FundamentalGroup.fromPath ⟦Path.refl (f base)⟧ := by
      simp only [Path.Homotopic.Quotient.mk''_eq_mk]
      rw [← FundamentalGroup.map_fromPath f base γ, h]
      simp only [MonoidHom.one_apply, _root_.FundamentalGroup.one_def,
        Path.Homotopic.Quotient.mk_refl]
    exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mp (congrArg End.asHom h_map)
  · intro h
    ext ⟨p⟩ : 1
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep p
    have hnull : _root_.FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ =
        _root_.FundamentalGroup.fromPath ⟦Path.refl (f base)⟧ :=
      congrArg End.of ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mpr (h γ))
    simp only [Path.Homotopic.Quotient.mk''_eq_mk] at hnull ⊢
    rw [FundamentalGroup.map_fromPath f base γ, hnull]
    simp only [MonoidHom.one_apply, _root_.FundamentalGroup.one_def,
      Path.Homotopic.Quotient.mk_refl]

/-- If the source fundamental group is subsingleton, the range of any induced map from it is
trivial. -/
@[simp]
theorem FundamentalGroup.map_range_eq_bot_of_subsingleton
    [Subsingleton (_root_.FundamentalGroup A a₀)] (f : C(A, X)) :
    (_root_.FundamentalGroup.map f a₀).range = ⊥ := by
  have : Subsingleton ((_root_.FundamentalGroup.map f a₀).range) :=
    (Set.subsingleton_coe _).mpr ((_root_.FundamentalGroup.map f a₀).subsingleton_coe_range)
  exact Subgroup.eq_bot_of_subsingleton _

/-- If the source fundamental group is subsingleton, the range of the induced map transported to
a prescribed target basepoint is trivial. -/
@[simp]
theorem FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton
    [Subsingleton (_root_.FundamentalGroup A a₀)] (f : C(A, X)) {x : X} (h : f a₀ = x) :
    (_root_.FundamentalGroup.mapOfEq f h).range = ⊥ := by
  have : Subsingleton ((_root_.FundamentalGroup.mapOfEq f h).range) :=
    (Set.subsingleton_coe _).mpr ((_root_.FundamentalGroup.mapOfEq f h).subsingleton_coe_range)
  exact Subgroup.eq_bot_of_subsingleton _

/-- **The fundamental group is trivial exactly when every loop is nullhomotopic**: the fundamental
group at `x` is a subsingleton if and only if every loop at `x` is homotopic, relative to its
endpoints, to the constant loop. -/
theorem subsingleton_fundamentalGroup_iff {x : X} :
    Subsingleton (_root_.FundamentalGroup X x) ↔ ∀ γ : Path x x, γ.Homotopic (Path.refl x) := by
  refine ⟨fun _ γ ↦ ?_, fun h ↦ ⟨fun g g' ↦ ?_⟩⟩
  · simpa using (FundamentalGroup.map_range_eq_bot_iff (ContinuousMap.id X) x).1
      (FundamentalGroup.map_range_eq_bot_of_subsingleton _) γ
  have key (g : _root_.FundamentalGroup X x) :
      g = _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) := by
    rw [← FundamentalGroup.fromPath_mk_out g]
    exact congrArg _ (Quotient.sound (h _))
  rw [key g, key g']

variable {K : Type*} [Monoid K]

end TauCeti
