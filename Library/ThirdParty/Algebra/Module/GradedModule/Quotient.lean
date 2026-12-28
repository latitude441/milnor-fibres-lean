/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Library.ThirdParty.Algebra.DirectSum.Internal
public import Library.ThirdParty.Algebra.Module.GradedModule.Internal
public import Library.ThirdParty.LinearAlgebra.Graded.LinearMap

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Module/GradedModule/Quotient.lean). -/

public section

open DirectSum

namespace TauCeti.InternalGrading

variable {R M : Type*} {ι : Type} [DecidableEq ι]

section Submodule

variable {S : Type*} [Semiring R] [Semiring S] [SMul R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  (G : InternalGrading R M ι) (U : Submodule S M) (hU : SetLike.IsHomogeneous G.piece U)

include hU in
/-- The internal grading of a homogeneous `S`-submodule: its degree-`p` piece consists of the
elements lying in the degree-`p` piece of the ambient `R`-grading. -/
noncomputable def submodule : InternalGrading R U ι where
  piece p := (G.piece p).comap (U.subtype.restrictScalars R)
  isInternal := DirectSum.isInternal_comap G.piece _ (U.subtype.restrictScalars R)
    Subtype.val_injective
    (fun _ _ ↦ Iff.rfl) fun p x ↦ ⟨⟨_, hU p x.2⟩, rfl⟩

@[simp]
theorem submodule_piece (p : ι) :
    (G.submodule U hU).piece p = (G.piece p).comap (U.subtype.restrictScalars R) :=
  (rfl)

theorem mem_submodule_piece {p : ι} {x : U} :
    x ∈ (G.submodule U hU).piece p ↔ (x : M) ∈ G.piece p :=
  Iff.rfl

/-- Homogeneous projection in a homogeneous submodule is homogeneous projection in the ambient
module. -/
@[simp]
theorem coe_decompose_submodule (p : ι) (x : U) :
    ((decompose (G.submodule U hU).piece x p : U) : M) = decompose G.piece (x : M) p :=
  DirectSum.map_decompose_restrict G.piece (G.submodule U hU).piece (U.subtype.restrictScalars R)
    (fun _ _ ↦ Iff.rfl) p x

end Submodule

section Ker

variable [AddRightCancelMonoid ι]

variable {S N : Type*} [Semiring R] [Semiring S] [SMul R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N]
  (G : InternalGrading R M ι) {H : InternalGrading R N ι} {f : M →ₗ[S] N} {r : ι}
  (hf : LinearMap.IsHomogeneous f G.piece H.piece r)

include hf in
/-- The internal grading of the kernel of a homogeneous linear map: its degree-`p` piece consists
of the elements of the kernel lying in the degree-`p` piece of `M`. -/
noncomputable def ker : InternalGrading R (_root_.LinearMap.ker f) ι :=
  G.submodule (_root_.LinearMap.ker f) hf.isHomogeneous_ker

/-- An element of the kernel of `f` is homogeneous of degree `p` exactly when it is homogeneous of
degree `p` in `M`. -/
@[simp]
theorem mem_ker_piece {p : ι} {z : _root_.LinearMap.ker f} :
    z ∈ (G.ker hf).piece p ↔ (z : M) ∈ G.piece p :=
  G.mem_submodule_piece (_root_.LinearMap.ker f) hf.isHomogeneous_ker

/-- Homogeneous projection in the kernel of `f` is homogeneous projection in `M`. -/
@[simp]
theorem coe_decompose_ker (p : ι) (z : _root_.LinearMap.ker f) :
    ((decompose (G.ker hf).piece z p : _root_.LinearMap.ker f) : M) =
      decompose G.piece (z : M) p :=
  G.coe_decompose_submodule (_root_.LinearMap.ker f) hf.isHomogeneous_ker p z

end Ker

section Quotient

variable [Ring R] [AddCommGroup M] [Module R M] (G : InternalGrading R M ι)
  (U : Submodule R M) (hU : SetLike.IsHomogeneous G.piece U)

include hU in
/-- A homogeneous submodule is the sum of its intersections with the homogeneous pieces. -/
private theorem le_iSup_inf_piece : U ≤ ⨆ p, U ⊓ G.piece p := by
  classical
  intro x hx
  rw [← DirectSum.sum_support_decompose G.piece x]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.mem_iSup_of_mem p ⟨hU p hx, SetLike.coe_mem _⟩

include hU in
/-- The internal grading of the quotient by a homogeneous submodule: its degree-`p` piece is the
image of the degree-`p` piece of `M`. -/
noncomputable def quotient : InternalGrading R (M ⧸ U) ι where
  piece p := (G.piece p).map U.mkQ
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (G.isInternal.submodule_iSupIndep.map_of_ker_inf_iSup_le U.mkQ ?_) ?_
    · simpa only [Submodule.ker_mkQ] using
        inf_le_left.trans (le_iSup_inf_piece G U hU)
    · rw [← Submodule.map_iSup, G.isInternal.submodule_iSup_eq_top, Submodule.map_top,
        Submodule.range_mkQ]

@[simp]
theorem quotient_piece (p : ι) :
    (G.quotient U hU).piece p = (G.piece p).map U.mkQ :=
  (rfl)

/-- An element of the quotient has degree `p` exactly when it is the class of an element of
degree `p`. -/
theorem mem_quotient_piece_iff {p : ι} {y : M ⧸ U} :
    y ∈ (G.quotient U hU).piece p ↔ ∃ x ∈ G.piece p, Submodule.Quotient.mk x = y := by
  simp only [quotient_piece, Submodule.mem_map, Submodule.mkQ_apply]

/-- The class of an element of degree `p` has degree `p`. -/
theorem mk_mem_quotient_piece {p : ι} {x : M} (hx : x ∈ G.piece p) :
    (Submodule.Quotient.mk x : M ⧸ U) ∈ (G.quotient U hU).piece p :=
  (G.mem_quotient_piece_iff U hU).2 ⟨x, hx, rfl⟩

/-- Homogeneous projection commutes with the quotient map. -/
@[simp]
theorem decompose_quotient_mk (p : ι) (x : M) :
    (decompose (G.quotient U hU).piece (Submodule.Quotient.mk x : M ⧸ U) p : M ⧸ U) =
      Submodule.Quotient.mk (decompose G.piece x p : M) :=
  (DirectSum.map_decompose_shift G.piece (G.quotient U hU).piece U.mkQ.toAddMonoidHom
    id Function.injective_id (fun _ _ hx ↦ G.mk_mem_quotient_piece U hU hx) p x).symm

end Quotient

end TauCeti.InternalGrading
