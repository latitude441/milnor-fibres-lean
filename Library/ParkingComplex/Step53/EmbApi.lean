/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step53.Shared
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A parabolic subgroup as a Coxeter group

HAND PROOF. Let `C` be a set of nodes. The theorem `restrict_embed` gives a group with a Coxeter system for the Coxeter matrix restricted to `C` and
an injective homomorphism to `W` that sends the simple reflections to those with the same names. Take the group presented by the restricted matrix.
The simple reflections `s_c`, `c ∈ C`, of `W` satisfy its relations, so there is a homomorphism `ψ`. Extension by zero `ε` from the coordinates in `C`
to all coordinates keeps the canonical forms, so `ψ(g) ε = ε g` for simple reflections and, by induction on words, for all `g` (`psi_embed`). If `ψ(g)
= 1`, then `ε(g u) = ε(u)` for all `u`, so `g` acts trivially, and `g = 1` because the geometric representation is faithful.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace EmbApi

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The restricted Coxeter matrix `M|C` on the index type `C` (the entries of `M` on `C × C`). -/
private def restrictM (M : CoxeterMatrix B) (C : Finset B) : CoxeterMatrix C where
  M := M.M.submatrix (Subtype.val : C → B) Subtype.val
  isSymm := M.isSymm.submatrix _
  diagonal i := M.diagonal i
  off_diagonal i i' h := M.off_diagonal i i' (Subtype.val_injective.ne h)

private theorem restrictM_apply (M : CoxeterMatrix B) (C : Finset B) (i j : C) :
    restrictM M C i j = M i j := rfl

/-- The simple reflections `s_c` (`c ∈ C`) of `W` satisfy the relations of `M|C`. -/
private theorem isLiftable_restrict (cs : CoxeterSystem M W) (C : Finset B) :
    (restrictM M C).IsLiftable (fun i : C => cs.simple (i : B)) := by
  intro i i'
  exact cs.simple_mul_simple_pow i i'

/-- `ψ : W(M|C) →* W`, `s_c ↦ s_c`. -/
private noncomputable def psi (cs : CoxeterSystem M W) (C : Finset B) : (restrictM M C).Group →* W :=
  (restrictM M C).toCoxeterSystem.lift ⟨fun i : C => cs.simple (i : B), isLiftable_restrict cs C⟩

private theorem psi_simple (cs : CoxeterSystem M W) (C : Finset B) (i : C) :
    psi cs C ((restrictM M C).toCoxeterSystem.simple i) = cs.simple (i : B) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The embedding `ε : (C →₀ ℝ) → (B →₀ ℝ)` (extension by zero along `Subtype.val`). -/
private noncomputable def embed (C : Finset B) : (C →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (Subtype.val : C → B)

private theorem embed_single (C : Finset B) (i : C) (a : ℝ) :
    embed C (Finsupp.single i a) = Finsupp.single (i : B) a := by
  rw [embed, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem embed_injective (C : Finset B) : Function.Injective (embed C) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- `ε` is an isometry of the canonical forms of `M` and `M|C`. -/
private theorem form_embed (M : CoxeterMatrix B) (C : Finset B) (u v : C →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (embed C u) (embed C v) =
      F16.CoxeterMatrix.geometricForm (restrictM M C) u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add (embed C) u₁ u₂, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left, hu₁, hu₂]
  | single k a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ hv₁ hv₂ =>
      rw [map_add (embed C) v₁ v₂, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right, hv₁, hv₂]
    | single l b =>
      rw [embed_single, embed_single, F16.Glue.geometricForm_single_single,
        F16.Glue.geometricForm_single_single, restrictM_apply]

/-- `σ_M (s_c) ∘ ε = ε ∘ σ_{M|C} (s_c)`. -/
private theorem simple_embed (cs : CoxeterSystem M W) (C : Finset B) (i : C) (u : C →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple (i : B)) (embed C u) =
      embed C (F16.CoxeterSystem.geometricRepresentation (restrictM M C).toCoxeterSystem
        ((restrictM M C).toCoxeterSystem.simple i) u) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply,
    map_sub, map_smul]
  have hα : embed C (F16.simpleRoot i) = F16.simpleRoot (i : B) := embed_single C i 1
  have hB : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot (i : B)) (embed C u) =
      F16.CoxeterMatrix.geometricForm (restrictM M C) (F16.simpleRoot i) u := by
    rw [← hα, form_embed]
  rw [hα, hB]

/-- `σ_M (ψ g) ∘ ε = ε ∘ σ_{M|C} g` for every `g`. -/
private theorem psi_embed (cs : CoxeterSystem M W) (C : Finset B) (g : (restrictM M C).Group) :
    ∀ u : C →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (psi cs C g) (embed C u) =
      embed C (F16.CoxeterSystem.geometricRepresentation (restrictM M C).toCoxeterSystem g u) := by
  refine (restrictM M C).toCoxeterSystem.simple_induction
    (p := fun g => ∀ u : C →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (psi cs C g) (embed C u) =
      embed C (F16.CoxeterSystem.geometricRepresentation (restrictM M C).toCoxeterSystem g u)) g ?_ ?_ ?_
  · intro i u
    rw [psi_simple]
    exact simple_embed cs C i u
  · intro u
    rw [map_one, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · intro g₁ g₂ hg₁ hg₂ u
    rw [map_mul, F16.Glue.geometricRepresentation_mul_apply, hg₂, hg₁,
      F16.Glue.geometricRepresentation_mul_apply]

/-- `ψ` is injective (faithfulness of the geometric representation of `M|C`). -/
private theorem psi_injective (cs : CoxeterSystem M W) (C : Finset B) : Function.Injective (psi cs C) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply F16.Glue.geometricRepresentation_injective (restrictM M C).toCoxeterSystem
  rw [map_one]
  refine LinearMap.ext fun u => embed_injective C ?_
  rw [← psi_embed cs C g u, hg, F16.Glue.geometricRepresentation_one_apply, Module.End.one_apply]

end Helpers

theorem restrict_embed {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (C : Finset B) :
    ∃ (G : Type) (_ : Group G) (MC : CoxeterMatrix C) (csC : CoxeterSystem MC G) (ι : G →* W),
      (∀ i j : C, MC i j = M i j) ∧ (∀ i : C, ι (csC.simple i) = cs.simple i) ∧ Function.Injective ι := by
  exact ⟨(restrictM M C).Group, inferInstance, restrictM M C, (restrictM M C).toCoxeterSystem, psi cs C,
    restrictM_apply M C, psi_simple cs C, psi_injective cs C⟩

end EmbApi

end F53
