/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Module.GradedModule.Internal

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Module/GradedModule/Shift.lean). -/

public section

namespace TauCeti

universe u v

private theorem isInternal_comp_symm {ι : Type*} {κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {M : Type*} {σ : Type*} [AddCommMonoid M] [SetLike σ M] [AddSubmonoidClass σ M]
    {A : ι → σ} (h : DirectSum.IsInternal A) (e : ι ≃ κ) :
    DirectSum.IsInternal fun k ↦ A (e.symm k) := by
  have hcomp : (DirectSum.coeAddMonoidHom A).comp
      (DirectSum.equivCongrLeft (β := fun i ↦ (A i : Type _)) e).symm.toAddMonoidHom =
      DirectSum.coeAddMonoidHom fun k ↦ A (e.symm k) := by
    refine DirectSum.addHom_ext' fun k ↦ AddMonoidHom.ext fun y ↦ ?_
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      DirectSum.coeAddMonoidHom_of]
    rw [← DirectSum.equivCongrLeft_of (β := fun i ↦ (A i : Type _)) e k y,
      AddEquiv.symm_apply_apply, DirectSum.coeAddMonoidHom_of]
  have hbij : Function.Bijective (DirectSum.coeAddMonoidHom fun k ↦ A (e.symm k)) := by
    rw [← hcomp]
    simpa only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom] using
      h.comp (AddEquiv.bijective _)
  exact hbij

namespace InternalGrading

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The shift of an internal grading by `c`: its degree-`p` piece is the degree-`(p + c)` piece of
the original grading. The underlying module is unchanged. -/
def shift (G : InternalGrading R M) (c : ℤ) : InternalGrading R M where
  piece := fun p ↦ G.piece (p + c)
  isInternal :=
    isInternal_comp_symm G.isInternal
      ⟨fun p ↦ p - c, fun p ↦ p + c, fun p ↦ by ring, fun p ↦ by ring⟩

@[simp]
theorem shift_piece (G : InternalGrading R M) (c p : ℤ) :
    (G.shift c).piece p = G.piece (p + c) :=
  (rfl)

@[simp]
theorem shift_zero (G : InternalGrading R M) : G.shift 0 = G := by
  ext p
  simp

/-- Shifting twice shifts by the sum of the two amounts. -/
@[simp]
theorem shift_shift (G : InternalGrading R M) (c d : ℤ) :
    (G.shift c).shift d = G.shift (d + c) := by
  ext p
  simp [add_assoc]

end InternalGrading

/-- Shifting the source and the target internal grading by the same amount leaves the degree of a
homogeneous linear map unchanged. -/
theorem LinearMap.isHomogeneous_shift_piece_iff {R : Type u} {M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {G : InternalGrading R M}
    {H : InternalGrading R N} {f : M →ₗ[R] N} {c q : ℤ} :
    LinearMap.IsHomogeneous f (G.shift c).piece (H.shift c).piece q ↔
      LinearMap.IsHomogeneous f G.piece H.piece q := by
  simp only [LinearMap.isHomogeneous_def, InternalGrading.shift_piece]
  constructor
  · intro hf p x hx
    simpa only [sub_add_cancel, sub_add_eq_add_sub] using hf (p - c) x (by rwa [sub_add_cancel])
  · intro hf p x hx
    rw [add_right_comm]
    exact hf _ x hx

end TauCeti
