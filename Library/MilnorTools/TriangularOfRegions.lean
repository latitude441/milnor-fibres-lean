/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.MemStratumCons

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The dimension of the span of a face, and the flats below a flat

HAND PROOF. (1) `spanPF`: the points of the face `[f, u]` span the space that is spanned by the vectors `u λ(a)`, `a ∈ f`. (2) `finrankPF`: for a face `f` of the complex of the positive labels the vectors `λ(a)`, `a ∈ f`, are independent (`P1L44S`), and `u` is one to one. So the span has dimension `|f|`.
(3) `flatsBelow` is the finite set of the flats `X ≤ Y`; the membership statement is its definition.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P1BLC

open F1 F16 FUSS P1OF

open Classical in
/-- The span of the points of a parking face. -/
noncomputable def spanPts {B : Type} (S : Finset (FussVtx B)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ ((S.image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))

end P1BLC

namespace HXP1BLC2Aux

open F1 F16 F16.Glue FUSS P1OF P1BLK P1C53B P1BLC

open scoped BigOperators

set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

section Geometry

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ

local notation "Λ" => V × ℕ

local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem spanPF (f : Finset Λ) (u : W) :
    spanPts (pf χ f u) = Submodule.span ℝ (Set.range fun a : f => σ u (lamL χ a.1)) := by
  classical
  unfold spanPts
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hv
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨_, P1FCP.mem_image_any.2 ⟨a, a.property, rfl⟩, rfl⟩)

private theorem finrankPF (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset Λ} (hf : f ∈ gammaP χ m) (u : W) :
    Module.finrank ℝ (spanPts (pf χ f u)) = f.card := by
  have hf' := (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 f hf
  have h : LinearIndependent ℝ (fun a : f => σ u (lamL χ a.1)) :=
    hf'.map' (σ u) (LinearMap.ker_eq_bot.mpr (geometricRepresentation_apply_injective cs u))
  rw [spanPF, finrank_span_eq_card h]
  simp

end Geometry

end HXP1BLC2Aux

namespace HXP1BLCAAux

open F1 F16 F16.Glue FUSS P1OF P1BLK P1C53B P1BLC

open scoped BigOperators

set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

section Incidence

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

local notation "Λ" => (B →₀ ℝ) × ℕ

local notation "Face" => Finset (FussVtx B)

local notation "Block" => Finset Face

private noncomputable def flatsBelow (Y : Space) : Finset Space := by
  classical
  exact (HXP1FLMAux.flats_finite cs).toFinset.filter (fun X => X ≤ Y)

private theorem memFlatsBelow (X Y : Space) : X ∈ flatsBelow cs Y ↔ P2T1.IsFlat cs X ∧ X ≤ Y := by
  classical
  simp [flatsBelow]

end Incidence

end HXP1BLCAAux
