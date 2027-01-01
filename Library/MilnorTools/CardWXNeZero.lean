/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LayerPositivity

@[expose] public section

/-!
# Finitely many flats, and the region counts of a restricted arrangement

HAND PROOF. (1) `flats_finite`: a flat is the intersection of the fixed spaces of a finite set of reflections. The group `W` is finite, so it has finitely many subsets, and the flats are in the image of this finite set. (2) `cardWX_ne_zero`: the pointwise stabilizer of `X` in `W`
contains the identity, so it is a finite set that is not empty, and its number of elements is not 0. The definitions `CutsXY`, `regionSignsXY` and `rXY` count the regions of the arrangement in `Y` of the hyperplanes that contain `X` and not `Y`, one sign vector for each
region. `HKZ` is a definition of a statement. Nothing in this file proves it or uses it.

FIDELITY. This is a support file. It states no printed result of the paper. `HKZ` is the sum formula `(-1)^(dim Y) χ(A^Y, -t) = ∑_(X ⊆ Y) χ(A^X, t) r((A^Y)_X)` of Kung and Zaslavsky, written as a proposition that names its source.
-/

namespace P1FLM

/-- `β` cuts the localised restriction `(A^Y)_X`: a root whose hyperplane contains `X` and does not contain `Y`. -/
def CutsXY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ))
    (β : B →₀ ℝ) : Prop :=
  β ∈ F16.roots cs ∧ (∀ x ∈ X, F16.CoxeterMatrix.geometricForm M β x = 0) ∧
    ¬ ∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M β y = 0

open Classical in
/-- The regions of `(A^Y)_X`, each given by its sign vector: the sign functions realised by the points `y ∈ Y` on none of its
hyperplanes (`β ↦ sign B(β, y)` on the roots that cut, `0` elsewhere). -/
def regionSignsXY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ)) :
    Set ((B →₀ ℝ) → SignType) :=
  {f | ∃ y ∈ Y, (∀ β, CutsXY cs X Y β → F16.CoxeterMatrix.geometricForm M β y ≠ 0) ∧
    ∀ β, f β = if CutsXY cs X Y β then SignType.sign (F16.CoxeterMatrix.geometricForm M β y) else 0}

/-- `r((A^Y)_X)`: the number of regions of the arrangement in `Y` of the hyperplanes of `A^Y` that contain `X`. -/
noncomputable def rXY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ)) :
    ℕ :=
  (regionSignsXY cs X Y).ncard

/-- HKZ (named, cited hypothesis; Kung's characteristic-polynomial identity at `s = -1` with Zaslavsky's region formula, in the
form of Douvropoulos and Josuat-Vergès 2025, equations (33)-(34); Zaslavsky 1975): for every flat `Y` and every integer `t`,
`(-1)^(dim Y) χ(A^Y, -t) = ∑_{X ⊆ Y} χ(A^X, t) r((A^Y)_X)`. -/
def HKZ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (Y : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y → ∀ t : ℤ,
      (-1) ^ Module.finrank ℝ Y * P2T1.chiX cs μ Y (-t) =
        ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), P2T1.chiX cs μ X t * (rXY cs X Y : ℤ)

end P1FLM

namespace HXP1FLMAux

/-- The flats form a finite set: each is the intersection of the fixed spaces of a finite set of elements of the finite
group `W`. -/
theorem flats_finite {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : {Z : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs Z}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro Z ⟨A, -, rfl⟩
  exact ⟨A, rfl⟩

/-- `|W_X| ≠ 0`: the identity fixes every point of `X`. -/
theorem cardWX_ne_zero {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (X : Submodule ℝ (B →₀ ℝ)) : P2T1.cardWX cs X ≠ 0 := by
  unfold P2T1.cardWX
  have hne : ({u : W | ∀ x ∈ X, F16.CoxeterSystem.geometricRepresentation cs u x = x}).Nonempty := by
    refine ⟨1, ?_⟩
    intro x _
    show F16.CoxeterSystem.geometricRepresentation cs 1 x = x
    rw [map_one, Module.End.one_apply]
  have h := (Set.ncard_pos (Set.toFinite _)).mpr hne
  exact_mod_cast h.ne'

end HXP1FLMAux
