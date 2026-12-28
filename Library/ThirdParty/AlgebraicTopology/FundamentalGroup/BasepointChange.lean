/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Library.ThirdParty.Algebra.Group.Conj
public import Library.ThirdParty.Algebra.Group.NormalizerQuotient.Conjugation
public import Mathlib.Tactic.Group
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.Basic
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.Homeomorph
public import Library.MilnorBase.ThirdParty.PathHomotopy

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/FundamentalGroup/BasepointChange.lean). -/

public section

open TauCeti

namespace FundamentalGroup

open CategoryTheory in
/-- The inverse basepoint-change equivalence is represented by conjugation with the reverse path.
This path-quotient formula is the interface for computations with the equivalence. -/
@[simp]
lemma fundamentalGroupMulEquivOfPath_symm_apply
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (g : FundamentalGroup X x₁) :
    (fundamentalGroupMulEquivOfPath γ).symm g =
      .of (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ)
        (Path.Homotopic.Quotient.trans g.asHom (Path.Homotopic.Quotient.mk γ).symm)) := by
  let γq : Path.Homotopic.Quotient x₀ x₁ := Path.Homotopic.Quotient.mk γ
  let α : FundamentalGroupoid.mk x₀ ≅ FundamentalGroupoid.mk x₁ :=
    (Groupoid.isoEquivHom _ _).symm γq
  have hα_hom : α.hom = γq := by
    exact (Groupoid.isoEquivHom (FundamentalGroupoid.mk x₀)
      (FundamentalGroupoid.mk x₁)).apply_symm_apply γq
  have hα_inv : α.inv = γq.symm := by
    apply (cancel_mono γq).1
    calc
      α.inv ≫ γq = α.inv ≫ α.hom := by rw [hα_hom]
      _ = 𝟙 (FundamentalGroupoid.mk x₁) := α.inv_hom_id
      _ = γq.symm ≫ γq := by
        rw [FundamentalGroupoid.id_eq_path_refl]
        exact (Path.Homotopic.Quotient.symm_trans γq).symm
  rw [MulEquiv.symm_apply_eq]
  have hconj : (End.of (Path.Homotopic.Quotient.trans γq
      (Path.Homotopic.Quotient.trans g.asHom γq.symm)) : FundamentalGroup X x₀) =
        α.symm.conj g := by
    ext
    rw [CategoryTheory.Iso.conj_apply_asHom, CategoryTheory.Iso.symm_inv,
      CategoryTheory.Iso.symm_hom, hα_hom, hα_inv]
    simp only [FundamentalGroupoid.comp_eq]
  rw [hconj]
  exact (α.self_symm_conj g).symm

/-- **Basepoint change along a loop is an inner automorphism.** For a loop `γ` at `x`, changing
basepoint along `γ` is conjugation by the class of `γ` in `π₁(X, x)`. In particular it is invisible
to any homomorphism from `π₁(X, x)` to a commutative group. -/
lemma fundamentalGroupMulEquivOfPath_eq_conj {X : Type*}
    [TopologicalSpace X] {x : X} (γ : Path x x) :
    fundamentalGroupMulEquivOfPath γ =
      MulAut.conj (fromPath (Path.Homotopic.Quotient.mk γ)) := by
  ext g : 1
  rw [MulAut.conj_apply, ← MulEquiv.eq_symm_apply,
    fundamentalGroupMulEquivOfPath_symm_apply]
  let c : FundamentalGroup X x := fromPath (Path.Homotopic.Quotient.mk γ)
  change g = c⁻¹ * (c * g * c⁻¹) * c
  group

open CategoryTheory in
/-- Basepoint change along `γ` is represented by conjugation with `γ` in the path quotient: a loop
`g` at `x₀` goes to the class of `γ⁻¹ ⬝ g ⬝ γ`. This is the forward counterpart of
`FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply`. -/
@[simp]
lemma fundamentalGroupMulEquivOfPath_apply
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (g : FundamentalGroup X x₀) :
    fundamentalGroupMulEquivOfPath γ g =
      .of (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ).symm
        (Path.Homotopic.Quotient.trans g.asHom (Path.Homotopic.Quotient.mk γ))) := by
  let γq : Path.Homotopic.Quotient x₀ x₁ := Path.Homotopic.Quotient.mk γ
  let α : FundamentalGroupoid.mk x₀ ≅ FundamentalGroupoid.mk x₁ :=
    (Groupoid.isoEquivHom _ _).symm γq
  change α.conj g = .of (γq.symm.trans (g.asHom.trans γq))
  ext
  rw [CategoryTheory.Iso.conj_apply_asHom]
  rfl

open CategoryTheory in
/-- Basepoint change along a concatenated path is basepoint change along each piece in turn. -/
@[simp]
lemma fundamentalGroupMulEquivOfPath_trans
    {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ : X} (γ : Path x₀ x₁) (δ : Path x₁ x₂) :
    fundamentalGroupMulEquivOfPath (γ.trans δ) =
      (fundamentalGroupMulEquivOfPath γ).trans
        (fundamentalGroupMulEquivOfPath δ) := by
  let α : FundamentalGroupoid.mk x₀ ≅ FundamentalGroupoid.mk x₁ :=
    (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk γ)
  let β : FundamentalGroupoid.mk x₁ ≅ FundamentalGroupoid.mk x₂ :=
    (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk δ)
  have h : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x₀)
      (FundamentalGroupoid.mk x₂)).symm (Path.Homotopic.Quotient.mk (γ.trans δ)) =
        α ≪≫ β := by
    apply CategoryTheory.Iso.ext
    change Path.Homotopic.Quotient.mk (γ.trans δ) =
      Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ)
        (Path.Homotopic.Quotient.mk δ)
    exact Path.Homotopic.Quotient.mk_trans γ δ
  ext g : 1
  change ((Groupoid.isoEquivHom _ _).symm
      (Path.Homotopic.Quotient.mk (γ.trans δ))).conj g = β.conj (α.conj g)
  rw [h]
  exact CategoryTheory.Iso.trans_conj α β g

/-- Reversing a basepoint-change path gives the inverse equivalence of fundamental groups. -/
@[simp]
lemma fundamentalGroupMulEquivOfPath_symm
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (γ : Path x₀ x₁) :
    fundamentalGroupMulEquivOfPath γ.symm =
      (fundamentalGroupMulEquivOfPath γ).symm := by
  ext g
  simp

/-- Basepoint change along the constant path is the identity equivalence. -/
@[simp]
lemma fundamentalGroupMulEquivOfPath_refl
    {X : Type*} [TopologicalSpace X] (x : X) :
    fundamentalGroupMulEquivOfPath (Path.refl x) =
      MulEquiv.refl (FundamentalGroup X x) := by
  ext g
  simp

/-- Changing basepoint along a path induces an equivalence between conjugacy classes in the two
fundamental groups. -/
noncomputable def conjClassesEquivOfPath
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (γ : Path x₀ x₁) :
    ConjClasses (FundamentalGroup X x₀) ≃
      ConjClasses (FundamentalGroup X x₁) :=
  (fundamentalGroupMulEquivOfPath γ).conjClassesEquiv

/-- On a representative, transport of conjugacy classes is induced by the usual basepoint-change
equivalence of fundamental groups. -/
@[simp]
lemma conjClassesEquivOfPath_mk
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (γ : Path x₀ x₁)
    (g : FundamentalGroup X x₀) :
    conjClassesEquivOfPath γ (ConjClasses.mk g) =
      ConjClasses.mk (fundamentalGroupMulEquivOfPath γ g) := by
  exact MulEquiv.conjClassesEquiv_mk
    (fundamentalGroupMulEquivOfPath γ) g

/-- Transport of conjugacy classes along a concatenated path is transport along each piece in
turn. -/
@[simp]
lemma conjClassesEquivOfPath_trans
    {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ : X} (γ : Path x₀ x₁) (δ : Path x₁ x₂) :
    conjClassesEquivOfPath (γ.trans δ) =
      (conjClassesEquivOfPath γ).trans
        (conjClassesEquivOfPath δ) := by
  simp only [conjClassesEquivOfPath,
    fundamentalGroupMulEquivOfPath_trans,
    MulEquiv.conjClassesEquiv_trans]

/-- Reversing a path gives the inverse equivalence on conjugacy classes. -/
@[simp]
lemma conjClassesEquivOfPath_symm
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (γ : Path x₀ x₁) :
    conjClassesEquivOfPath γ.symm =
      (conjClassesEquivOfPath γ).symm := by
  simp only [conjClassesEquivOfPath,
    fundamentalGroupMulEquivOfPath_symm,
    MulEquiv.conjClassesEquiv_symm]

/-- Inverse transport of a conjugacy-class representative is induced by inverse basepoint
change on the representative. -/
@[simp]
lemma conjClassesEquivOfPath_symm_mk
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (γ : Path x₀ x₁)
    (g : FundamentalGroup X x₁) :
    (conjClassesEquivOfPath γ).symm (ConjClasses.mk g) =
      ConjClasses.mk
        ((fundamentalGroupMulEquivOfPath γ).symm g) := by
  exact MulEquiv.conjClassesEquiv_symm_mk
    (fundamentalGroupMulEquivOfPath γ) g

/-- Transport along the constant path is the identity on conjugacy classes. -/
@[simp]
lemma conjClassesEquivOfPath_refl
    {X : Type*} [TopologicalSpace X] (x : X) :
    conjClassesEquivOfPath (Path.refl x) =
      Equiv.refl (ConjClasses (FundamentalGroup X x)) := by
  simp only [conjClassesEquivOfPath,
    fundamentalGroupMulEquivOfPath_refl,
    MulEquiv.conjClassesEquiv_refl]

/-- **Conjugacy-class basepoint change is independent of the path.** Two paths with the same
endpoints can change individual fundamental-group elements by an inner automorphism, but induce
the same equivalence on conjugacy classes. -/
lemma conjClassesEquivOfPath_eq
    {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (γ δ : Path x₀ x₁) :
    conjClassesEquivOfPath γ =
      conjClassesEquivOfPath δ := by
  let q := fromPath
    (Path.Homotopic.Quotient.mk (γ.symm.trans δ))
  have htransport :
      (fundamentalGroupMulEquivOfPath γ).symm.trans
          (fundamentalGroupMulEquivOfPath δ) =
        MulAut.conj q := by
    rw [← fundamentalGroupMulEquivOfPath_symm,
      ← fundamentalGroupMulEquivOfPath_trans]
    exact fundamentalGroupMulEquivOfPath_eq_conj (γ.symm.trans δ)
  have h : fundamentalGroupMulEquivOfPath δ =
      (fundamentalGroupMulEquivOfPath γ).trans (MulAut.conj q) := by
    ext g
    rw [MulEquiv.trans_apply, ← htransport, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
  ext C
  simp only [conjClassesEquivOfPath]
  rw [h, MulEquiv.conjClassesEquiv_trans, Equiv.trans_apply,
    MulAut.conjClassesEquiv_apply, TauCeti.mulAut_conj_smul_conjClasses]

/-- In a path-connected space, conjugacy classes of fundamental groups at two points are
canonically equivalent: the result does not depend on the path chosen by the instance. -/
noncomputable def conjClassesEquivOfPathConnected
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ x₁ : X) :
    ConjClasses (FundamentalGroup X x₀) ≃
      ConjClasses (FundamentalGroup X x₁) :=
  (fundamentalGroupMulEquivOfPathConnected x₀ x₁).conjClassesEquiv

/-- Canonical transport sends the conjugacy class of a representative to the class of its
image under Mathlib's canonical basepoint-change equivalence. -/
@[simp]
lemma conjClassesEquivOfPathConnected_mk
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ x₁ : X)
    (g : FundamentalGroup X x₀) :
    conjClassesEquivOfPathConnected x₀ x₁ (ConjClasses.mk g) =
      ConjClasses.mk
        (fundamentalGroupMulEquivOfPathConnected x₀ x₁ g) := by
  exact MulEquiv.conjClassesEquiv_mk
    (fundamentalGroupMulEquivOfPathConnected x₀ x₁) g

/-- The canonical equivalence of conjugacy classes in a path-connected space agrees with
transport along any specified path. -/
lemma conjClassesEquivOfPathConnected_eq
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) :
    conjClassesEquivOfPathConnected x₀ x₁ =
      conjClassesEquivOfPath γ :=
  conjClassesEquivOfPath_eq _ _

/-- Canonical conjugacy-class transport from a point to itself is the identity. -/
@[simp]
lemma conjClassesEquivOfPathConnected_self
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    conjClassesEquivOfPathConnected x x =
      Equiv.refl (ConjClasses (FundamentalGroup X x)) := by
  rw [conjClassesEquivOfPathConnected_eq (Path.refl x),
    conjClassesEquivOfPath_refl]

/-- Reversing the endpoints of canonical conjugacy-class transport gives its inverse. -/
@[simp]
lemma conjClassesEquivOfPathConnected_symm
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ x₁ : X) :
    (conjClassesEquivOfPathConnected x₀ x₁).symm =
      conjClassesEquivOfPathConnected x₁ x₀ := by
  let γ := PathConnectedSpace.somePath x₀ x₁
  rw [conjClassesEquivOfPathConnected_eq γ,
    conjClassesEquivOfPathConnected_eq γ.symm,
    conjClassesEquivOfPath_symm]

/-- Canonical conjugacy-class transport in a path-connected space is compatible with subsequent
transport along a specified path. -/
@[simp]
lemma conjClassesEquivOfPathConnected_trans
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (b : X) {x₀ x₁ : X}
    (γ : Path x₀ x₁) :
    (conjClassesEquivOfPathConnected b x₀).trans
        (conjClassesEquivOfPath γ) =
      conjClassesEquivOfPathConnected b x₁ := by
  rw [conjClassesEquivOfPathConnected_eq
      (PathConnectedSpace.somePath b x₀),
    ← conjClassesEquivOfPath_trans]
  exact conjClassesEquivOfPath_eq _ _

/-- Applying path transport after canonical transport is canonical transport to the new
basepoint. -/
@[simp]
lemma conjClassesEquivOfPath_conjClassesEquivOfPathConnected
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (b : X) {x₀ x₁ : X}
    (γ : Path x₀ x₁) (C : ConjClasses (FundamentalGroup X b)) :
    conjClassesEquivOfPath γ
        (conjClassesEquivOfPathConnected b x₀ C) =
      conjClassesEquivOfPathConnected b x₁ C := by
  rw [← Equiv.trans_apply,
    conjClassesEquivOfPathConnected_trans]

/-- Applying canonical transport twice is canonical transport directly to the final basepoint. -/
@[simp]
lemma conjClassesEquivOfPathConnected_trans_conjClassesEquivOfPathConnected
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (b x₀ x₁ : X)
    (C : ConjClasses (FundamentalGroup X b)) :
    conjClassesEquivOfPathConnected x₀ x₁
        (conjClassesEquivOfPathConnected b x₀ C) =
      conjClassesEquivOfPathConnected b x₁ C := by
  rw [conjClassesEquivOfPathConnected_eq
      (PathConnectedSpace.somePath x₀ x₁),
    conjClassesEquivOfPath_conjClassesEquivOfPathConnected]

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}

/-- The subgroup of `π₁(X, x₁)` obtained from `H ≤ π₁(X, x₀)` by changing basepoint along a
path `γ : Path x₀ x₁`. This is the subgroup-level form of conjugating loops by `γ`. -/
noncomputable def basepointChangeSubgroup (γ : Path x₀ x₁)
    (H : Subgroup (FundamentalGroup X x₀)) :
    Subgroup (FundamentalGroup X x₁) :=
  H.map (((fundamentalGroupMulEquivOfPath γ) :
    FundamentalGroup X x₀ →* FundamentalGroup X x₁))

/-- Membership in a transported subgroup, expressed by applying the inverse basepoint-change
isomorphism. -/
@[simp]
lemma mem_basepointChangeSubgroup_iff (γ : Path x₀ x₁) (H : Subgroup (FundamentalGroup X x₀))
    (g : FundamentalGroup X x₁) :
    g ∈ basepointChangeSubgroup γ H ↔
      (fundamentalGroupMulEquivOfPath γ).symm g ∈ H := by
  simpa [basepointChangeSubgroup] using
    (Subgroup.mem_map_equiv
      (f := fundamentalGroupMulEquivOfPath γ) (K := H) (x := g))

/-- The normalizer quotient `N(H) / H` transported along a basepoint-change path. -/
noncomputable def basepointChangeNormalizerQuotientEquiv (γ : Path x₀ x₁)
    (H : Subgroup (FundamentalGroup X x₀)) :
    Subgroup.normalizerQuotient H ≃*
      Subgroup.normalizerQuotient (basepointChangeSubgroup γ H) :=
  (Subgroup.normalizerQuotientEquivMap H
    (fundamentalGroupMulEquivOfPath γ)).trans
    (Subgroup.normalizerQuotientCongr (by rw [basepointChangeSubgroup]))

/-- On normalizer representatives, basepoint-change transport is induced by the
path-conjugation isomorphism of fundamental groups. -/
@[simp]
lemma basepointChangeNormalizerQuotientEquiv_mk (γ : Path x₀ x₁)
    (H : Subgroup (FundamentalGroup X x₀))
    (g : Subgroup.normalizer (H : Set (FundamentalGroup X x₀))) :
    basepointChangeNormalizerQuotientEquiv γ H (g : Subgroup.normalizerQuotient H) =
      ((MulEquiv.subgroupCongr (by rw [basepointChangeSubgroup])
          (Subgroup.normalizerEquivMap H
            (fundamentalGroupMulEquivOfPath γ) g) :
          Subgroup.normalizer
            ((basepointChangeSubgroup γ H) : Set (FundamentalGroup X x₁))) :
        Subgroup.normalizerQuotient (basepointChangeSubgroup γ H)) := by
  rw [← Subgroup.normalizerQuotientMk_apply, ← Subgroup.normalizerQuotientMk_apply,
    basepointChangeNormalizerQuotientEquiv, MulEquiv.trans_apply,
    Subgroup.normalizerQuotientEquivMap_mk,
    Subgroup.normalizerQuotientCongr_mk]

/-- The inverse basepoint-change transport sends a target representative to the inverse
path-conjugation representative. -/
@[simp]
lemma basepointChangeNormalizerQuotientEquiv_symm_mk (γ : Path x₀ x₁)
    (H : Subgroup (FundamentalGroup X x₀)) (g : Subgroup.normalizer
      ((basepointChangeSubgroup γ H) : Set (FundamentalGroup X x₁))) :
    (basepointChangeNormalizerQuotientEquiv γ H).symm
        (g : Subgroup.normalizerQuotient (basepointChangeSubgroup γ H)) =
      (((Subgroup.normalizerEquivMap H
          (fundamentalGroupMulEquivOfPath γ)).symm
          ((MulEquiv.subgroupCongr (by rw [basepointChangeSubgroup])).symm g)) :
        Subgroup.normalizerQuotient H) := by
  rw [← Subgroup.normalizerQuotientMk_apply, ← Subgroup.normalizerQuotientMk_apply,
    basepointChangeNormalizerQuotientEquiv, MulEquiv.symm_trans_apply,
    Subgroup.normalizerQuotientCongr_symm_mk, Subgroup.normalizerQuotientEquivMap_symm_mk]
  rfl

end FundamentalGroup
