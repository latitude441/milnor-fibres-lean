/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Defs
public import Mathlib.GroupTheory.CosetCover

@[expose] public section

/-!
# A root orthogonal to the fixed space

HAND PROOF. For a finite group and `w ≠ 1` the theorem gives a root that is orthogonal to the fixed space `F` of `w`. (1) `exists_generic`: `F` has a
point `x_0` such that each root orthogonal to `x_0` is orthogonal to all of `F`. The other roots cut `F` in finitely many proper subspaces, and a real
vector space is not a finite union of proper subspaces. (2) Move `x_0` with some `z` into the closed chamber. The conjugate `z w z⁻¹ ≠ 1` fixes `z
x_0`, so it is in the parabolic subgroup of the simple reflections that fix `z x_0`. This subgroup is not trivial, so some `α_j` is orthogonal to `z
x_0`. Then the root `z⁻¹ α_j` is orthogonal to `x_0`, and by (1) to all of `F`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.CarterRoot

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` and any subspace `F` of `V`: a generic point `x₀ ∈ F`, i.e. every root `β` with
`B(β, x₀) = 0` is orthogonal to all of `F` (the roots are finitely many, and a vector space over the
infinite field `ℝ` is not a finite union of proper subspaces). -/
theorem exists_generic [Finite W] (cs : CoxeterSystem M W) (F : Submodule ℝ (B →₀ ℝ)) :
    ∃ x₀ : B →₀ ℝ, x₀ ∈ F ∧ ∀ β ∈ roots cs, CoxeterMatrix.geometricForm M β x₀ = 0 →
      ∀ x ∈ F, CoxeterMatrix.geometricForm M β x = 0 := by
  classical
  have : Finite B := Glue.finite_index cs
  have : Fintype W := Fintype.ofFinite W
  have : Fintype B := Fintype.ofFinite B
  let H : (B →₀ ℝ) → Submodule ℝ F := fun β =>
    LinearMap.ker ((CoxeterMatrix.geometricForm M β).domRestrict F)
  have hH : ∀ (β : B →₀ ℝ) (y : F), y ∈ H β ↔ CoxeterMatrix.geometricForm M β (y : B →₀ ℝ) = 0 := by
    intro β y
    simp only [H, LinearMap.mem_ker, LinearMap.domRestrict_apply]
  let s : Finset (Submodule ℝ F) :=
    ((Finset.univ : Finset (W × B)).image
      (fun p => H (CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2)))).filter
        (fun p => p ≠ ⊤)
  have hs : (⊤ : Submodule ℝ F) ∉ s := by
    intro h
    exact (Finset.mem_filter.mp h).2 rfl
  have hne := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := F) hs
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  refine ⟨x₀, x₀.2, ?_⟩
  rintro β ⟨v, i, rfl⟩ hβ x hx
  by_contra hβx
  have hmem : H (CoxeterSystem.geometricRepresentation cs v (simpleRoot i)) ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(v, i), Finset.mem_univ _, rfl⟩, ?_⟩
    intro htop
    apply hβx
    have hxH : (⟨x, hx⟩ : F) ∈ H (CoxeterSystem.geometricRepresentation cs v (simpleRoot i)) := by
      rw [htop]
      exact Submodule.mem_top
    exact (hH _ _).mp hxH
  apply hx₀
  exact Set.mem_iUnion₂.mpr ⟨_, hmem, (hH _ _).mpr hβ⟩

/-- For finite `W`: every `w ≠ 1` has a root orthogonal to its fixed space (a generic fixed point `x`, moved into
the closed chamber, has a nontrivial parabolic stabiliser by Steinberg; a simple reflection in it, conjugated back,
is a root reflection fixing `x`, hence the whole fixed space). -/
theorem exists_root_perp_fix' [Finite W] (cs : CoxeterSystem M W) : RootPerpFix cs := by
  intro w hw
  classical
  let F : Submodule ℝ (B →₀ ℝ) :=
    LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)
  have hF : ∀ x, x ∈ F ↔ CoxeterSystem.geometricRepresentation cs w x = x := by
    intro x
    simp only [F, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  obtain ⟨x₀, hx₀F, hG⟩ := exists_generic cs F
  obtain ⟨z, hz⟩ := Glue.exists_mem_closedChamber cs x₀
  have hfixq : CoxeterSystem.geometricRepresentation cs (z * w * z⁻¹)
      (CoxeterSystem.geometricRepresentation cs z x₀) =
      CoxeterSystem.geometricRepresentation cs z x₀ := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply, (hF x₀).mp hx₀F]
  have hpar := (Glue.fix_iff_mem_parabolic cs hz (z * w * z⁻¹)).mp hfixq
  obtain ⟨j, hj⟩ : (wallIndices M (CoxeterSystem.geometricRepresentation cs z x₀)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Glue.parabolic_empty, Subgroup.mem_bot] at hpar
    apply hw
    calc w = z⁻¹ * (z * w * z⁻¹) * z := by group
      _ = 1 := by rw [hpar]; group
  refine ⟨CoxeterSystem.geometricRepresentation cs z⁻¹ (simpleRoot j), ⟨z⁻¹, j, rfl⟩, ?_⟩
  have h0 : CoxeterMatrix.geometricForm M
      (CoxeterSystem.geometricRepresentation cs z⁻¹ (simpleRoot j)) x₀ = 0 := by
    have hx₀ : x₀ = CoxeterSystem.geometricRepresentation cs z⁻¹
        (CoxeterSystem.geometricRepresentation cs z x₀) := by
      rw [Glue.geometricRepresentation_inv_apply_apply]
    rw [hx₀, Glue.geometricForm_geometricRepresentation]
    exact hj
  intro x hx
  exact hG _ ⟨z⁻¹, j, rfl⟩ h0 x ((hF x).mpr hx)

end F9.CarterRoot
