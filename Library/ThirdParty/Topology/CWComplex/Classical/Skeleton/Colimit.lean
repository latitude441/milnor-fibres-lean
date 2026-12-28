/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Induction

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/CWComplex/Classical/Skeleton/Colimit.lean). -/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The skeleta `skeletonLT C j` of a relative CW complex and their inclusions, as a sequential
diagram of spaces. -/
abbrev skeletonFunctor : ℕ ⥤ TopCat.{w} where
  obj j := skeletonObj C j
  map f := TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_mono (mod_cast f.le)))

/-- The inclusions of the skeleta into the whole complex. -/
@[expose] def skeletonCocone : Cocone (skeletonFunctor C) where
  pt := TopCat.of C
  ι := { app j := TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C (j : ℕ∞)).subset_complex) }

end TauCeti
