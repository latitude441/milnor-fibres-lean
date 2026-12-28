/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Finiteness.Basic
public import Library.ThirdParty.LinearAlgebra.Graded.LinearMap
public import Library.ThirdParty.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.Bounds.OrderIso

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Module/GradedModule/Internal.lean). -/

public section

open scoped DirectSum

namespace TauCeti

universe u v w

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

/-- An internal grading of an `R`-module `M` indexed by `ι`, with integer degrees by default.
The `isInternal` field says that the canonical map from the external direct sum of the `piece p`
to `M` is bijective.  Thus elements of `M` have unique finite homogeneous decompositions.
The index equality instance is required by Mathlib's `DirectSum.IsInternal` and
`DirectSum.Decomposition`. For an index type without a computable equality instance, use
`classical` locally to supply it; no computability assumption on the index type is needed. -/
structure InternalGrading (ι : Type := ℤ) [DecidableEq ι] where
  /-- The submodule of elements of degree `p`. -/
  piece : ι → Submodule R M
  /-- The homogeneous pieces form an internal direct sum. -/
  isInternal : DirectSum.IsInternal piece

namespace InternalGrading

variable {R M} {ι : Type} [DecidableEq ι]

/-- Two internal gradings of the same module are equal as soon as their homogeneous pieces
agree. -/
@[ext]
theorem ext : ∀ {G H : InternalGrading R M ι}, (∀ p, G.piece p = H.piece p) → G = H
  | ⟨_, _⟩, ⟨_, _⟩, h => by
    obtain rfl := funext h
    rfl

/-- The decomposition attached to an internal grading. -/
noncomputable instance (G : InternalGrading R M ι) : DirectSum.Decomposition G.piece :=
  G.isInternal.chooseDecomposition

/-- The internal grading carried by a family of submodules with a `DirectSum.Decomposition`.  This
is the bridge from Mathlib's decomposition typeclass, under which graded algebras are stated, to
the bundled internal grading of this file. -/
noncomputable def ofDecomposition (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] :
    InternalGrading R M ι :=
  ⟨ℳ, DirectSum.Decomposition.isInternal ℳ⟩

@[simp]
theorem ofDecomposition_piece (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] :
    (ofDecomposition ℳ).piece = ℳ := (rfl)

/-- A submodule is homogeneous for the internal grading `ofDecomposition ℳ` exactly when it is
homogeneous for `ℳ`: the decomposition carried by `ofDecomposition ℳ` is the given one, as
decompositions are unique. -/
@[simp]
theorem isHomogeneous_ofDecomposition_piece_iff (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (U : Submodule R M) :
    DirectSum.SetLike.IsHomogeneous (ofDecomposition ℳ).piece U ↔
      DirectSum.SetLike.IsHomogeneous ℳ U :=
  Iff.of_eq (congrArg (fun d ↦ @DirectSum.SetLike.IsHomogeneous _ _ _ _ _ _ _ ℳ d _ _ U)
    (Subsingleton.elim _ _))

/-- The homogeneous elements of an internally graded module span it over any scalar semiring
acting on the total module. No compatibility between that action and the grading is needed. -/
theorem span_setOf_exists_mem_piece_eq_top (S : Type*) [Semiring S] [Module S M]
    (G : InternalGrading R M ι) : Submodule.span S {x : M | ∃ p, x ∈ G.piece p} = ⊤ := by
  classical
  apply top_unique
  intro y _
  rw [← DirectSum.sum_support_decompose G.piece y]
  exact Submodule.sum_mem _ fun p _ => Submodule.subset_span
    ⟨p, (DirectSum.decompose G.piece y p).property⟩

/-- Two linear maps over any scalar semiring on an internally graded module agree if they agree
on homogeneous elements. No compatibility between the scalar action and the grading is needed. -/
theorem linearMap_ext {S : Type*} [Semiring S] [Module S M]
    {N : Type w} [AddCommMonoid N] [Module S N]
    (G : InternalGrading R M ι) {f g : M →ₗ[S] N}
    (h : ∀ (p : ι) (x : M), x ∈ G.piece p → f x = g x) : f = g := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top f g
    (G.span_setOf_exists_mem_piece_eq_top S)).2
  rintro ⟨x, p, hx⟩
  exact h p x hx

section Map

variable {N : Type w} [AddCommMonoid N] [Module R N]

private noncomputable def mapPiecesEquiv (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) :
    (⨁ p : ι, G.piece p) ≃ₗ[R] (⨁ p : ι, (G.piece p).map e.toLinearMap) :=
  DirectSum.congrLinearEquiv fun p ↦
    Submodule.equivMapOfInjective e.toLinearMap e.injective (G.piece p)

private theorem mapPiecesEquiv_lof (G : InternalGrading R M ι) (e : M ≃ₗ[R] N)
    (p : ι) (x : G.piece p) :
    mapPiecesEquiv G e (DirectSum.lof R ι (fun i ↦ G.piece i) p x) =
      DirectSum.lof R ι (fun i ↦ (G.piece i).map e.toLinearMap) p
        ((Submodule.equivMapOfInjective e.toLinearMap e.injective (G.piece p)).toLinearMap x) := by
  change (mapPiecesEquiv G e).toLinearMap
    (DirectSum.lof R ι (fun i ↦ G.piece i) p x) = _
  rw [mapPiecesEquiv, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof]

private theorem coeLinearMap_comp_mapPiecesEquiv (G : InternalGrading R M ι)
    (e : M ≃ₗ[R] N) :
    (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap) ∘ₗ
        (mapPiecesEquiv G e).toLinearMap =
      e.toLinearMap ∘ₗ DirectSum.coeLinearMap G.piece := by
  apply DirectSum.linearMap_ext R
  intro p
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  calc
    (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap)
        ((mapPiecesEquiv G e).toLinearMap
          (DirectSum.lof R ι (fun i ↦ G.piece i) p x)) =
        (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap)
          (DirectSum.lof R ι (fun i ↦ (G.piece i).map e.toLinearMap) p
            ((Submodule.equivMapOfInjective e.toLinearMap e.injective
              (G.piece p)).toLinearMap x)) :=
      congrArg _ (mapPiecesEquiv_lof G e p x)
    _ = e x := by
      rw [DirectSum.coeLinearMap_lof]
      exact Submodule.coe_equivMapOfInjective_apply e.toLinearMap e.injective (G.piece p) x
    _ = e.toLinearMap (DirectSum.coeLinearMap G.piece
        (DirectSum.lof R ι (fun i ↦ G.piece i) p x)) := by
      rw [DirectSum.coeLinearMap_lof]
      rfl

/-- Transport an internal grading across a linear equivalence. The degree-`p` piece of the target
is the image of the degree-`p` piece of the source. -/
noncomputable def map (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) : InternalGrading R N ι where
  piece p := (G.piece p).map e.toLinearMap
  isInternal := by
    change Function.Bijective
      (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap)
    let E := mapPiecesEquiv G e
    have hcomp : Function.Bijective
        ((DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap) ∘ₗ E.toLinearMap) := by
      rw [coeLinearMap_comp_mapPiecesEquiv]
      exact e.bijective.comp G.isInternal
    constructor
    · intro x y hxy
      obtain ⟨x', rfl⟩ := E.surjective x
      obtain ⟨y', rfl⟩ := E.surjective y
      exact congrArg E (hcomp.injective (by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hxy))
    · intro y
      obtain ⟨x, hx⟩ := hcomp.surjective y
      exact ⟨E x, by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hx⟩

/-- The degree-`p` piece of a transported grading is the image of the original piece. -/
@[simp]
theorem map_piece (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (p : ι) :
    (G.map e).piece p = (G.piece p).map e.toLinearMap :=
  (rfl)

/-- Membership in a transported piece can be checked after applying the inverse equivalence.
This is not a `simp` lemma: `map_piece` already rewrites the left-hand side to a `Submodule.map`,
on which the `simp` set fires `Submodule.mem_map_equiv` to reach the same right-hand side. -/
theorem mem_map_piece_iff (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (p : ι) (y : N) :
    y ∈ (G.map e).piece p ↔ e.symm y ∈ G.piece p := by
  exact Submodule.mem_map_equiv (p := G.piece p) (e := e)

/-- The equivalence used to transport a grading is homogeneous of degree zero. -/
theorem isHomogeneous_map [AddMonoid ι] (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) :
    TauCeti.LinearMap.IsHomogeneous e.toLinearMap G.piece (G.map e).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  simpa using hx

/-- Transport along the identity equivalence leaves an internal grading unchanged. -/
@[simp]
theorem map_refl (G : InternalGrading R M ι) : G.map (LinearEquiv.refl R M) = G := by
  apply InternalGrading.ext
  intro p
  apply Submodule.ext
  intro x
  simp

/-- Successive transport agrees with transport along the composite equivalence. -/
@[simp]
theorem map_trans {P : Type*} [AddCommMonoid P] [Module R P]
    (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) :
    (G.map e).map f = G.map (e.trans f) := by
  apply InternalGrading.ext
  intro p
  apply Submodule.ext
  intro x
  simp

end Map

end InternalGrading

namespace LinearMap.IsHomogeneous

variable {R S : Type*} {M : Type v} {N : Type w} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [Module S M] [AddCommMonoid N] [Module R N] [Module S N]

/-- The inverse of a degree-zero homogeneous linear equivalence of internally graded modules is
again homogeneous of degree zero. The equivalence may be linear over a ring `S` other than the
ring `R` over which the homogeneous pieces are submodules. -/
theorem linearEquiv_symm {ι : Type} [DecidableEq ι] [AddMonoid ι]
    {G : InternalGrading R M ι} {H : InternalGrading R N ι} {e : M ≃ₗ[S] N}
    (he : IsHomogeneous e.toLinearMap G.piece H.piece 0) :
    IsHomogeneous e.symm.toLinearMap H.piece G.piece 0 := by
  let ep : (p : ι) → G.piece p →+ H.piece p := fun p ↦
    { toFun := fun x ↦ ⟨e.toLinearMap x, by simpa only [add_zero] using he.map_mem x.2⟩
      map_zero' := Subtype.ext (map_zero e.toLinearMap)
      map_add' := fun x y ↦ Subtype.ext (map_add e.toLinearMap (x : M) (y : M)) }
  have hcomm : (DirectSum.coeAddMonoidHom H.piece).comp (DirectSum.map ep) =
      e.toAddEquiv.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom G.piece) := by
    apply DirectSum.addHom_ext
    intro p x
    simp [ep]
  have hmap_surj : Function.Surjective (DirectSum.map ep) := by
    intro y
    obtain ⟨x, hx⟩ := G.isInternal.surjective (e.symm (DirectSum.coeAddMonoidHom H.piece y))
    refine ⟨x, H.isInternal.injective ?_⟩
    have hc := DFunLike.congr_fun hcomm x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hx] at hc
    exact hc.trans (e.apply_symm_apply _)
  rw [LinearMap.isHomogeneous_def]
  intro p y hy
  obtain ⟨x, hx⟩ := (DirectSum.map_surjective ep).mp hmap_surj p ⟨y, hy⟩
  have hxy : e.symm y = x := by
    rw [← e.symm_apply_apply (x : M)]
    exact congrArg e.symm (congrArg Subtype.val hx).symm
  simpa only [add_zero, LinearEquiv.coe_coe, hxy] using x.2

section Decompose

variable {ι : Type} [DecidableEq ι] [AddRightCancelMonoid ι]
  {R S : Type*} {M : Type v} {N : Type w} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [Module S M]
  [AddCommMonoid N] [Module R N] [Module S N]
  {f : M →ₗ[S] N} {r : ι}

/-- A homogeneous linear map of degree `r` carries the degree-`p` component of an element to the
degree-`(p + r)` component of its image.  The gradings are any families of submodules with
`DirectSum.Decomposition` instances, so this applies to the pieces of internal gradings and to
Mathlib's graded algebras alike. -/
theorem map_decompose {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝] (hf : LinearMap.IsHomogeneous f ℳ 𝓝 r)
    (p : ι) (x : M) :
    f (DirectSum.decompose ℳ x p : M) = (DirectSum.decompose 𝓝 (f x) (p + r) : N) :=
  DirectSum.map_decompose_shift ℳ 𝓝 f.toAddMonoidHom (· + r)
    (add_left_injective r) (fun _ _ hx ↦ hf.map_mem hx) p x

variable {G : InternalGrading R M ι} {H : InternalGrading R N ι}

/-- The kernel of a homogeneous linear map is a homogeneous submodule. -/
theorem isHomogeneous_ker (hf : LinearMap.IsHomogeneous f G.piece H.piece r) :
    DirectSum.SetLike.IsHomogeneous G.piece (_root_.LinearMap.ker f) := fun p x hx ↦ by
  rw [_root_.LinearMap.mem_ker] at hx ⊢
  rw [hf.map_decompose, hx, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

end Decompose

/-- The image of a homogeneous linear map is a homogeneous submodule. -/
theorem isHomogeneous_range {ι : Type} [DecidableEq ι] [AddGroup ι]
    {G : InternalGrading R M ι} {H : InternalGrading R N ι} {f : M →ₗ[S] N} {r : ι}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece r) :
    DirectSum.SetLike.IsHomogeneous H.piece (_root_.LinearMap.range f) := by
  rintro q _ ⟨x, rfl⟩
  exact ⟨_, (hf.map_decompose (q - r) x).trans (by rw [sub_add_cancel])⟩

end LinearMap.IsHomogeneous

section KoszulTwist

variable {R : Type u} {M : Type v} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The Koszul twist of parameter `q`: on the homogeneous piece of degree `e` it acts as the
scalar `(-1)^(q * e)`.
This is multiplication by the same coefficient that `MultilinearMap.koszulSign` records for a
single homogeneous input of degree `e`.  Downstream modules express their Koszul signs through this
operator: the sign acquired by moving an operation of degree `q` past homogeneous inputs of total
degree `D` is the scalar by which `koszulTwist G q` scales those inputs. -/
noncomputable def InternalGrading.koszulTwist (G : InternalGrading R M) (q : ℤ) : M →ₗ[R] M :=
  DirectSum.coeLinearMap (fun e => G.piece e) ∘ₗ
    DirectSum.toModule R ℤ (⨁ e : ℤ, G.piece e)
      (fun e => (((q * e).negOnePow : ℤ) : R) •
        DirectSum.lof R ℤ (fun e => G.piece e) e) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := G.piece)).toLinearMap

/-- The tuple `x` with exactly the letters at positions in the half-open interval `[a, a + p)`
Koszul-twisted.  Downstream, the Taylor summand collapsing the block of length `d` starting at
`a + p` is supported on this tuple: the collapse carries the Koszul sign of moving the operation
past those preceding letters, and twisting them is how that sign is encoded. -/
noncomputable def InternalGrading.twistedTuple (G : InternalGrading R M) (q : ℤ) {n : ℕ}
    (x : Fin n → M) (a p : ℕ) : Fin n → M :=
  fun i => if a ≤ i.val ∧ i.val < a + p then koszulTwist G q (x i) else x i

end KoszulTwist

section KoszulTwistLemmas

variable {R : Type u} {M : Type v} [CommRing R] [AddCommMonoid M] [Module R M]

/-- On a homogeneous element of degree `e`, the Koszul twist of parameter `q` acts as the scalar
`(-1)^(q * e)`. -/
theorem InternalGrading.koszulTwist_apply_of_mem (G : InternalGrading R M) {x : M} {e : ℤ}
    (hx : x ∈ G.piece e) (q : ℤ) :
    koszulTwist G q x = (((q * e).negOnePow : ℤ) : R) • x := by
  rw [koszulTwist]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem (ℳ := G.piece) hx,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ => G.piece i)]
  simp [DirectSum.toModule_lof]

/-- The Koszul twist of parameter zero is the identity. -/
@[simp]
theorem InternalGrading.koszulTwist_zero (G : InternalGrading R M) :
    koszulTwist G 0 = LinearMap.id := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun e => ?_
  ext x
  simp only [LinearMap.comp_apply]
  have h := InternalGrading.koszulTwist_apply_of_mem G (Submodule.coe_mem x) 0
  simpa using h

/-- Koszul twists compose by adding their parameters. -/
theorem InternalGrading.koszulTwist_comp (G : InternalGrading R M) (q q' : ℤ) :
    koszulTwist G q ∘ₗ koszulTwist G q' = koszulTwist G (q + q') := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun e => ?_
  ext x
  have hx : (x : M) ∈ G.piece e := Submodule.coe_mem x
  have : koszulTwist G q (koszulTwist G q' (x : M)) = koszulTwist G (q + q') (x : M) := by
    rw [koszulTwist_apply_of_mem G hx q', map_smul, koszulTwist_apply_of_mem G hx q,
      koszulTwist_apply_of_mem G hx (q + q'), smul_smul]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_mul, add_comm]
  simpa [LinearMap.comp_apply] using this

/-- The Koszul twist of an even parameter is the identity. -/
@[simp]
theorem InternalGrading.koszulTwist_two_mul (G : InternalGrading R M) (q : ℤ) :
    koszulTwist G (2 * q) = LinearMap.id := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun e => ?_
  ext x
  have hx : (x : M) ∈ G.piece e := Submodule.coe_mem x
  have : koszulTwist G (2 * q) (x : M) = (x : M) := by
    rw [koszulTwist_apply_of_mem G hx (2 * q), mul_assoc, Int.negOnePow_two_mul]
    simp
  simpa [LinearMap.comp_apply] using this

/-- The Koszul twist of parameter two is the identity. -/
@[simp]
theorem InternalGrading.koszulTwist_two (G : InternalGrading R M) :
    koszulTwist G 2 = LinearMap.id := by
  simpa using koszulTwist_two_mul G 1

/-- The Koszul twist of any parameter is an involution. -/
@[simp]
theorem InternalGrading.koszulTwist_comp_self (G : InternalGrading R M) (q : ℤ) :
    koszulTwist G q ∘ₗ koszulTwist G q = LinearMap.id := by
  rw [koszulTwist_comp, ← two_mul, koszulTwist_two_mul]

/-- The Koszul twist of any parameter is an involution, pointwise. -/
@[simp]
theorem InternalGrading.koszulTwist_koszulTwist (G : InternalGrading R M) (q : ℤ) (x : M) :
    koszulTwist G q (koszulTwist G q x) = x := by
  have h := LinearMap.congr_fun (koszulTwist_comp_self G q) x
  rwa [LinearMap.comp_apply, LinearMap.id_apply] at h

namespace LinearMap.IsHomogeneous

variable {N : Type w} [AddCommMonoid N] [Module R N]

/-- A homogeneous linear map of degree `r` commutes with the Koszul twist of parameter `q` up to
the scalar `(-1)^(q * r)`. This is the operator form of the sign acquired by moving a degree-`r`
map past a homogeneous input. -/
theorem koszulTwist_comp {G : InternalGrading R M} {H : InternalGrading R N}
    {f : M →ₗ[R] N} {r : ℤ} (hf : LinearMap.IsHomogeneous f G.piece H.piece r) (q : ℤ) :
    H.koszulTwist q ∘ₗ f =
      ((((q * r).negOnePow : ℤ) : R) • (f ∘ₗ G.koszulTwist q)) := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun p ↦ ?_
  ext x
  have hx : (x : M) ∈ G.piece p := Submodule.coe_mem x
  have hfx : f (x : M) ∈ H.piece (p + r) := hf.map_mem hx
  have hcalc : H.koszulTwist q (f (x : M)) =
      (((q * r).negOnePow : ℤ) : R) • f (G.koszulTwist q (x : M)) := by
    rw [H.koszulTwist_apply_of_mem hfx q, G.koszulTwist_apply_of_mem hx q, map_smul,
      smul_smul]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 2
    ring_nf
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.coe_subtype] using hcalc

end LinearMap.IsHomogeneous

/-- Evaluation of `twistedTuple` on an index inside the twisted interval `[a, a + p)`. -/
@[simp]
theorem InternalGrading.twistedTuple_apply_of_mem_Ico (G : InternalGrading R M) (q : ℤ)
    {n : ℕ} (x : Fin n → M) (a p : ℕ) (i : Fin n) (hi : a ≤ i.val ∧ i.val < a + p) :
    twistedTuple G q x a p i = koszulTwist G q (x i) :=
  ite_eq_left hi

/-- Evaluation of `twistedTuple` on an index outside the twisted interval `[a, a + p)`. -/
@[simp]
theorem InternalGrading.twistedTuple_apply_of_not_mem_Ico (G : InternalGrading R M) (q : ℤ)
    {n : ℕ} (x : Fin n → M) (a p : ℕ) (i : Fin n) (hi : ¬(a ≤ i.val ∧ i.val < a + p)) :
    twistedTuple G q x a p i = x i :=
  ite_eq_right hi

/-- Unfolding of `twistedTuple` as a branch on membership in `[a, a + p)`. -/
@[simp]
theorem InternalGrading.twistedTuple_apply (G : InternalGrading R M) (q : ℤ) {n : ℕ}
    (x : Fin n → M) (a p : ℕ) (i : Fin n) :
    twistedTuple G q x a p i =
      if a ≤ i.val ∧ i.val < a + p then koszulTwist G q (x i) else x i := by
  split_ifs with h
  · exact twistedTuple_apply_of_mem_Ico G q x a p i h
  · exact twistedTuple_apply_of_not_mem_Ico G q x a p i h

/-- Twisting an empty interval leaves the tuple unchanged. -/
@[simp]
theorem InternalGrading.twistedTuple_zero_length (G : InternalGrading R M) (q : ℤ) {n : ℕ}
    (x : Fin n → M) (a : ℕ) : twistedTuple G q x a 0 = x := by
  funext i
  exact twistedTuple_apply_of_not_mem_Ico G q x a 0 i (by omega)

/-- The Koszul twist of parameter zero leaves every letter of the tuple unchanged. -/
@[simp]
theorem InternalGrading.twistedTuple_zero_twist (G : InternalGrading R M) {n : ℕ}
    (x : Fin n → M) (a p : ℕ) : twistedTuple G 0 x a p = x := by
  funext i
  simp [twistedTuple]

end KoszulTwistLemmas

namespace InternalGrading

section QuadraticTwist

variable {R : Type u} {M : Type v}
  [CommRing R] [AddCommMonoid M] [Module R M]

/-- The quadratic sign exponent attached to degree `p`, namely the generalized binomial
coefficient `p choose 2`. -/
def quadraticExponent (p : ℤ) : ℤ := Ring.choose p 2

/-- The quadratic exponent vanishes in degree zero. -/
@[simp]
theorem quadraticExponent_zero : quadraticExponent 0 = 0 := by
  norm_num [quadraticExponent]

/-- The quadratic twist multiplies the degree-`p` component by `(-1) ^ (p choose 2)`.
Transporting the ordinary opposite multiplication through this involution produces the
Koszul-signed opposite multiplication. -/
noncomputable def quadraticTwist (G : InternalGrading R M) : M →ₗ[R] M :=
  DirectSum.coeLinearMap (fun p => G.piece p) ∘ₗ
    DirectSum.toModule R ℤ (⨁ p : ℤ, G.piece p)
      (fun p => (((quadraticExponent p).negOnePow : ℤ) : R) •
        DirectSum.lof R ℤ (fun p => G.piece p) p) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := G.piece)).toLinearMap

/-- On a homogeneous element of degree `p`, the quadratic twist is multiplication by
`(-1) ^ (p choose 2)`. -/
theorem quadraticTwist_apply_of_mem (G : InternalGrading R M) {x : M} {p : ℤ}
    (hx : x ∈ G.piece p) :
    G.quadraticTwist x = (((quadraticExponent p).negOnePow : ℤ) : R) • x := by
  rw [quadraticTwist]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem (ℳ := G.piece) hx,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ => G.piece i)]
  simp [DirectSum.toModule_lof]

/-- Applying the quadratic twist twice is the identity. -/
theorem quadraticTwist_involutive (G : InternalGrading R M) :
    Function.Involutive G.quadraticTwist :=
  fun x => by
    have hmaps : G.quadraticTwist ∘ₗ G.quadraticTwist = LinearMap.id := by
      apply G.linearMap_ext
      intro p y hy
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [G.quadraticTwist_apply_of_mem hy, map_smul, G.quadraticTwist_apply_of_mem hy,
        smul_smul]
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    exact LinearMap.congr_fun hmaps x

/-- The quadratic twist as a linear involution. -/
noncomputable def quadraticTwistEquiv (G : InternalGrading R M) : M ≃ₗ[R] M :=
  LinearEquiv.ofInvolutive G.quadraticTwist G.quadraticTwist_involutive

@[simp]
theorem quadraticTwistEquiv_apply (G : InternalGrading R M) (x : M) :
    G.quadraticTwistEquiv x = G.quadraticTwist x := by
  exact congr_fun (LinearEquiv.coe_ofInvolutive G.quadraticTwist
    G.quadraticTwist_involutive) x

@[simp]
theorem quadraticTwistEquiv_symm_apply (G : InternalGrading R M) (x : M) :
    G.quadraticTwistEquiv.symm x = G.quadraticTwist x := by
  rfl

end QuadraticTwist

end InternalGrading

end TauCeti
