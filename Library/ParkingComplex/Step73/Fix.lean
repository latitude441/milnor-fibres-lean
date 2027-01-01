/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step49.MainOpt

@[expose] public section

/-!
# The pointwise stabiliser of a subspace

HAND PROOF. (1) `fixer_conj_parabolic`: the pointwise stabiliser of a subspace `U` is a conjugate of a parabolic subgroup, because `U` is spanned by a
finite set, and for finite sets this is an earlier theorem. The reflection of a root `b` is in it exactly when `b` is orthogonal to `U`. (2)
`fixer_rootspan`: let `U` be the fixed space of an element `a` and `P` the stabiliser of `U`. Then the vectors fixed by `P` are exactly those of `U`,
because `a ∈ P`. The span `S` of the roots of `P` is the orthogonal space of `U`. The roots of `P` are orthogonal to `U`. In the other direction, a
vector that is orthogonal to `S` is fixed by all reflections in `P`; these generate `P`, so it is fixed by `a` and lies in `U`. So the orthogonal
space of `S` is in `U`, and as the form is not degenerate, the orthogonal space of `U` is in `S`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73.Fix

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem fixer_conj_parabolic [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) :
    (∃ (x : W) (K : Set B), fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom) ∧
      ∀ b ∈ roots cs, (rootRefl cs b ∈ fixer cs U ↔
        ∀ y ∈ U, F16.CoxeterMatrix.geometricForm M b y = 0) := by
  refine ⟨?_, fun b hb => RootApi.rootRefl_mem_fixer_iff cs hb U⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian U
  obtain ⟨v, L, hvL⟩ := Bridge.stabFin cs s
  refine ⟨v⁻¹, L, ?_⟩
  ext w
  rw [RootApi.mem_map_conj, inv_inv, ← hvL, RootApi.mem_fixer_iff]
  constructor
  · intro h p hp
    exact h p (hs ▸ Submodule.subset_span hp)
  · intro h x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, hy]

theorem fixer_rootspan [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (a : W) :
    (∀ y, (∀ g ∈ fixer cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)),
        F16.CoxeterSystem.geometricRepresentation cs g y = y) ↔
      y ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)) ∧
    Submodule.span ℝ (rootsIn cs (fixer cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)))) =
      LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M)
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)) := by
  have hker : ∀ z, z ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1) ↔
      F16.CoxeterSystem.geometricRepresentation cs a z = z := by
    intro z
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have haU : a ∈ fixer cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)) :=
    (RootApi.mem_fixer_iff cs _ a).2 fun x hx => (hker x).1 hx
  refine ⟨fun y => ⟨fun h => (hker y).2 (h a haU),
    fun hy g hg => (RootApi.mem_fixer_iff cs _ g).1 hg y hy⟩, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro b ⟨hbr, hbP⟩
    have h1 := (RootApi.rootRefl_mem_fixer_iff cs hbr _).1 hbP
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    change F16.CoxeterMatrix.geometricForm M n b = 0
    rw [F16.Glue.geometricForm_comm]
    exact h1 n hn
  · have hSU : LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M)
        (Submodule.span ℝ (rootsIn cs (fixer cs (LinearMap.ker
          (F16.CoxeterSystem.geometricRepresentation cs a - 1))))) ≤
        LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1) := by
      intro z hz
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hz
      have hcl := (Bridge.fixer_subspace cs _ a).1 ((RootApi.mem_fixer_iff cs _ a).1 haU)
      have key : ∀ t ∈ Subgroup.closure {t : W | ∃ β ∈ roots cs, IsRootReflection cs β t ∧
          ∀ u ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1),
            F16.CoxeterMatrix.geometricForm M β u = 0},
          F16.CoxeterSystem.geometricRepresentation cs t z = z := by
        intro t ht
        induction ht using Subgroup.closure_induction with
        | mem t ht =>
          obtain ⟨β, hβ, hrefl, horth⟩ := ht
          rw [RootApi.rootRefl_eq_of_isRootReflection cs hrefl, RootApi.rootRefl_fix_iff cs hβ]
          exact hz β (Submodule.subset_span ⟨hβ, (RootApi.rootRefl_mem_fixer_iff cs hβ _).2 horth⟩)
        | one => rw [map_one, Module.End.one_apply]
        | mul x y _ _ hx hy => rw [map_mul, Module.End.mul_apply, hy, hx]
        | inv x _ hx =>
          conv_lhs => rw [← hx]
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      exact (hker z).2 (key a hcl)
    have h2 := LinearMap.BilinForm.orthogonal_le (B := F16.CoxeterMatrix.geometricForm M) hSU
    rwa [RootApi.orthogonal_orthogonal cs] at h2

end F73.Fix
