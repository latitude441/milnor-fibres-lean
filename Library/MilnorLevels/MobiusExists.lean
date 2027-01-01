/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CardWXNeZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The Möbius function of the flats exists

HAND PROOF. A finite reflection group has finitely many flats. Take the Möbius function of the incidence algebra of the poset of the flats with the opposite order, and extend it by `0` to all pairs of subspaces. The sums that define a Möbius
function are the identity `μ * ζ = 1` of the incidence algebra.

FIDELITY. This is a support file; it states no printed result.
-/

namespace HXP1K57BAux

open F1 F16 FUSS

variable {B W : Type} [Fintype B] [Group W] [Finite W]

variable {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ

local notation "Labels" => Finset (V × ℕ)

local notation "σ" => CoxeterSystem.geometricRepresentation cs

section FullComplex

variable [DecidableEq B]

variable (χ : Bicolouring cs) (m : ℕ)

variable [Fintype W] [DecidableEq W]

omit [Finite W] in
private theorem exists_mobius : ∃ μ, P2T1.IsMobius cs μ := by
  classical
  let flats : Set (Submodule ℝ V) := {X | P2T1.IsFlat cs X}
  let _ : Fintype flats := (HXP1FLMAux.flats_finite cs).fintype
  let _ : LocallyFiniteOrder flats := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let μ (X Y : Submodule ℝ V) := if hX : X ∈ flats then
    if hY : Y ∈ flats then IncidenceAlgebra.mu ℤ (⟨Y, hY⟩ : flats) (⟨X, hX⟩ : flats) else 0 else 0
  have eval (x y : flats) : μ x.val y.val = IncidenceAlgebra.mu ℤ y x := by
    simp [μ, x.property, y.property]
  refine ⟨μ, fun X hX => (eval ⟨X, hX⟩ ⟨X, hX⟩).trans (IncidenceAlgebra.mu_self _), ?_⟩
  intro X Y hX hY _ hne
  let x : flats := ⟨X, hX⟩
  let y : flats := ⟨Y, hY⟩
  have memInterval (Z : Submodule ℝ V) :
      P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X ↔ Z ∈ (Finset.Icc y x).image Subtype.val := by
    constructor
    · rintro ⟨hZ, hYZ, hZX⟩
      exact Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_Icc.mpr ⟨hYZ, hZX⟩, rfl⟩
    · intro h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      have hz' : y ≤ z ∧ z ≤ x := Finset.mem_Icc.mp hz
      exact ⟨z.property, hz'⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => memInterval Z), Finset.sum_image Subtype.val_injective.injOn]
  change (∑ z ∈ Finset.Icc y x, μ x.val z.val) = 0
  simp only [eval, IncidenceAlgebra.sum_Icc_mu_left,
    ite_eq_right (show y ≠ x from fun e => hne (congrArg Subtype.val e))]

end FullComplex

end HXP1K57BAux
