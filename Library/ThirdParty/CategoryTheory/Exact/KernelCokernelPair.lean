/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/KernelCokernelPair.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] {S S₁ S₂ : ShortComplex C}

/-- A short complex `S : X₁ ⟶ X₂ ⟶ X₃` is a **kernel–cokernel pair** when `S.f` is a kernel of
`S.g` and `S.g` is a cokernel of `S.f`. This is Bühler's notion of a kernel–cokernel pair; the
conflations of a Quillen exact structure are an isomorphism-closed class of these. -/
structure IsKernelCokernelPair (S : ShortComplex C) : Prop where
  /-- `S.f` is a kernel of `S.g`. -/
  nonempty_fIsKernel : Nonempty (IsLimit (KernelFork.ofι S.f S.zero))
  /-- `S.g` is a cokernel of `S.f`. -/
  nonempty_gIsCokernel : Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))

namespace IsKernelCokernelPair

/-- The universal property exhibiting `S.f` as a kernel of `S.g`. -/
noncomputable def fIsKernel (h : IsKernelCokernelPair S) :
    IsLimit (KernelFork.ofι S.f S.zero) :=
  h.nonempty_fIsKernel.some

/-- The universal property exhibiting `S.g` as a cokernel of `S.f`. -/
noncomputable def gIsCokernel (h : IsKernelCokernelPair S) :
    IsColimit (CokernelCofork.ofπ S.g S.zero) :=
  h.nonempty_gIsCokernel.some

/-- The inflation of a kernel–cokernel pair is a monomorphism. -/
theorem mono_f (h : IsKernelCokernelPair S) : Mono S.f :=
  mono_of_isLimit_fork h.fIsKernel

/-- The deflation of a kernel–cokernel pair is an epimorphism. -/
theorem epi_g (h : IsKernelCokernelPair S) : Epi S.g :=
  epi_of_isColimit_cofork h.gIsCokernel

section Factorizations

variable {A : C}

/-- The factorization through the kernel `S.f` of a morphism into `S.X₂` killed by `S.g`. -/
noncomputable def lift (h : IsKernelCokernelPair S) (k : A ⟶ S.X₂) (hk : k ≫ S.g = 0) :
    A ⟶ S.X₁ :=
  (KernelFork.IsLimit.lift' h.fIsKernel k hk).1

/-- The kernel factorization `lift` satisfies `lift ≫ S.f = k`. -/
@[reassoc (attr := simp)]
theorem lift_f (h : IsKernelCokernelPair S) (k : A ⟶ S.X₂) (hk : k ≫ S.g = 0) :
    h.lift k hk ≫ S.f = k :=
  (KernelFork.IsLimit.lift' h.fIsKernel k hk).2

/-- The factorization through the cokernel `S.g` of a morphism out of `S.X₂` killed by `S.f`. -/
noncomputable def desc (h : IsKernelCokernelPair S) (k : S.X₂ ⟶ A) (hk : S.f ≫ k = 0) :
    S.X₃ ⟶ A :=
  (CokernelCofork.IsColimit.desc' h.gIsCokernel k hk).1

/-- The cokernel factorization `desc` satisfies `S.g ≫ desc = k`. -/
@[reassoc (attr := simp)]
theorem g_desc (h : IsKernelCokernelPair S) (k : S.X₂ ⟶ A) (hk : S.f ≫ k = 0) :
    S.g ≫ h.desc k hk = k :=
  (CokernelCofork.IsColimit.desc' h.gIsCokernel k hk).2

end Factorizations

/-- Being a kernel–cokernel pair is invariant under isomorphism of short complexes; this is the
closure property an exact structure demands of its class of conflations. -/
theorem of_iso (h : IsKernelCokernelPair S₁) (e : S₁ ≅ S₂) : IsKernelCokernelPair S₂ where
  nonempty_fIsKernel := ⟨IsKernel.ofIso _ h.fIsKernel _ (asIso e.hom.τ₂) (asIso e.hom.τ₃)
    (asIso e.hom.τ₁) e.hom.comm₂₃ (by simpa using e.hom.comm₁₂)⟩
  nonempty_gIsCokernel := ⟨IsCokernel.ofIso _ h.gIsCokernel _ (asIso e.hom.τ₁) (asIso e.hom.τ₂)
    (asIso e.hom.τ₃) e.hom.comm₁₂ (by simpa using e.hom.comm₂₃)⟩

/-- The opposite of a kernel–cokernel pair is a kernel–cokernel pair. -/
theorem op (h : IsKernelCokernelPair S) : IsKernelCokernelPair S.op :=
  ⟨⟨CokernelCofork.IsColimit.ofπOp S.g S.zero h.gIsCokernel⟩,
    ⟨KernelFork.IsLimit.ofιOp S.f S.zero h.fIsKernel⟩⟩

/-- The un-opposite of a kernel–cokernel pair is a kernel–cokernel pair. -/
theorem unop {S : ShortComplex Cᵒᵖ} (h : IsKernelCokernelPair S) :
    IsKernelCokernelPair S.unop :=
  ⟨⟨CokernelCofork.IsColimit.ofπUnop S.g S.zero h.gIsCokernel⟩,
    ⟨KernelFork.IsLimit.ofιUnop S.f S.zero h.fIsKernel⟩⟩

/-- The biproduct short complex `X₁ ⟶ X₁ ⊞ X₂ ⟶ X₂` is a kernel–cokernel pair. -/
theorem of_hasBinaryBiproduct (X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂] :
    IsKernelCokernelPair (ShortComplex.mk (biprod.inl : X₁ ⟶ _) (biprod.snd : _ ⟶ X₂) (by simp)) :=
  ⟨⟨biprod.isKernelSndKernelFork X₁ X₂⟩, ⟨biprod.isCokernelInlCokernelFork X₁ X₂⟩⟩

end IsKernelCokernelPair

/-- A short complex is a kernel–cokernel pair if and only if its opposite is; the notion is
self-dual. -/
@[simp]
theorem isKernelCokernelPair_op_iff : IsKernelCokernelPair S.op ↔ IsKernelCokernelPair S :=
  ⟨fun h => h.unop.of_iso S.opUnop, fun h => h.op⟩

/-- A short complex in `Cᵒᵖ` is a kernel–cokernel pair if and only if its un-opposite is; the
notion is self-dual. -/
@[simp]
theorem isKernelCokernelPair_unop_iff {S : ShortComplex Cᵒᵖ} :
    IsKernelCokernelPair S.unop ↔ IsKernelCokernelPair S :=
  ⟨fun h => h.op.of_iso S.unopOp, fun h => h.unop⟩

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] {S : ShortComplex C}

namespace IsKernelCokernelPair

/-- A split short complex is a kernel–cokernel pair. These are the conflations of the split
exact structure on an additive category. -/
theorem of_splitting (s : S.Splitting) : IsKernelCokernelPair S where
  nonempty_fIsKernel := ⟨KernelFork.IsLimit.ofι S.f S.zero
    (fun k _ => k ≫ s.r)
    (fun k hk => by simp only [Category.assoc, s.r_f, Preadditive.comp_sub, Category.comp_id,
      sub_eq_self, reassoc_of% hk, zero_comp])
    (fun k _ l hl => by simp only [← hl, Category.assoc, s.f_r, Category.comp_id])⟩
  nonempty_gIsCokernel := ⟨CokernelCofork.IsColimit.ofπ S.g S.zero
    (fun k _ => s.s ≫ k)
    (fun k hk => by simp only [s.g_s_assoc, Preadditive.sub_comp, Category.id_comp, sub_eq_self,
      Category.assoc, hk, comp_zero])
    (fun k _ l hl => by simp only [← hl, s.s_g_assoc])⟩

/-- **A kernel–cokernel pair whose deflation admits a section is split.** The retraction is the
factorization of `𝟙 - S.g ≫ s` through the kernel `S.f`.
Mathlib's `CategoryTheory.ShortComplex.Splitting.ofExactOfSection` proves this for an exact short
complex in a *balanced* category; here the kernel–cokernel hypothesis replaces balancedness, so
the statement applies inside an arbitrary additive category carrying an exact structure. -/
noncomputable def splittingOfSection (h : IsKernelCokernelPair S) (s : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 S.X₃) : S.Splitting where
  r := h.lift (𝟙 S.X₂ - S.g ≫ s)
    (by simp [hs])
  s := s
  f_r := by
    have := h.mono_f
    rw [← cancel_mono S.f]
    simp [h.lift_f]
  s_g := hs
  id := by rw [h.lift_f, sub_add_cancel]

@[simp] theorem splittingOfSection_s (h : IsKernelCokernelPair S) (s : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 S.X₃) : (h.splittingOfSection s hs).s = s := (rfl)

@[simp] theorem splittingOfSection_r (h : IsKernelCokernelPair S) (s : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 S.X₃) :
    (h.splittingOfSection s hs).r = h.lift (𝟙 S.X₂ - S.g ≫ s) (by simp [hs]) := (rfl)

/-- In a balanced preadditive category, a short exact short complex is a kernel–cokernel
pair. -/
theorem of_shortExact [Balanced C] (h : S.ShortExact) : IsKernelCokernelPair S :=
  ⟨⟨h.fIsKernel⟩, ⟨h.gIsCokernel⟩⟩

end IsKernelCokernelPair

end Preadditive

end TauCeti
