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
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section

/-!
# The elements that fix a set of vectors are a conjugate of a parabolic subgroup

HAND PROOF. Let `W` be a finite Coxeter group and `X` a finite set of vectors. (1) There is `x₀` in the span of `X` such that each root that is orthogonal to `x₀` is orthogonal to all of `X`. For each root `β` that is not orthogonal to all of `X`, the vectors of the span orthogonal to `β` are a proper subspace; there are finitely many of them, and they do not cover the span over an infinite field. (2) Some
`w₀` carries `x₀` into the closed chamber. Let `K` be the set of the nodes `i` with `B(α_i, w₀ x₀) = 0`. (3) If `w` fixes `X`, it fixes `x₀`, so `w₀ w w₀⁻¹` fixes `w₀ x₀`, and it is in `W_K`, because the stabilizer of a point of the closed chamber is the parabolic subgroup of its walls. (4) Let `j ∈ K`. The root `w₀⁻¹ α_j` is orthogonal to `x₀`, so by (1) it is orthogonal to `X`, and its reflection
`w₀⁻¹ s_j w₀` fixes `X`. So all of `w₀⁻¹ W_K w₀` fixes `X`. So the group that fixes `X` is `z W_K z⁻¹` with `z = w₀⁻¹`.

FIDELITY. This is a support file and it states no printed result. The theorem is Steinberg's theorem on fixed points for a finite real reflection group. The set `X` is finite, and the group `W` can be reducible.
-/

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace StabApi

/-- Generic point (S1): for a finite set `X` of vectors there is `x₀ ∈ span X` such that every root `σ(w) α_i`
orthogonal to `x₀` is orthogonal to every `x ∈ X`.  A finite union of proper subspaces (the kernels of the
functionals `B(σ(w) α_i, ·)` that do not vanish on `span X`) never covers `span X` over an infinite field. -/
theorem exists_generic_point {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (X : Finset (B →₀ ℝ)) :
    ∃ x0 ∈ Submodule.span ℝ (X : Set (B →₀ ℝ)), ∀ (w : W) (i : B),
      F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) x0 = 0 →
        ∀ x ∈ X, F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) x = 0 := by
  let bad : W × B → Prop := fun p => ∃ x ∈ X, F16.CoxeterMatrix.geometricForm M
    (F16.CoxeterSystem.geometricRepresentation cs p.1 (F16.simpleRoot p.2)) x ≠ 0
  have : Finite {p : W × B // bad p} := Subtype.finite
  obtain ⟨x0, hx0S, hx0⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (Submodule.span ℝ (X : Set (B →₀ ℝ)))
    (fun p : {p : W × B // bad p} => F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs p.1.1 (F16.simpleRoot p.1.2)))
    (fun p => by
      obtain ⟨x, hxX, hx⟩ := p.2
      exact ⟨x, Submodule.subset_span hxX, hx⟩)
  refine ⟨x0, hx0S, fun w i h0 x hx => ?_⟩
  by_contra hne
  exact hx0 ⟨(w, i), ⟨x, hx, hne⟩⟩ h0

theorem fix_iff_mem_parabolic_F16 {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {y : B →₀ ℝ}
    (hy : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y) (w : W) :
    F16.CoxeterSystem.geometricRepresentation cs w y = y ↔
      w ∈ F16.parabolic cs {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y = 0} :=
  F8.fix_iff_mem_parabolic (x := y) cs hy w

theorem conj_simple_fixes {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w0 : W)
    (j : B) (x : B →₀ ℝ)
    (h : F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs w0⁻¹ (F16.simpleRoot j)) x = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (w0⁻¹ * cs.simple j * w0) x = x := by
  have h1 := F16.Glue.geometricRepresentation_conj_apply cs w0⁻¹ j x
  rw [inv_inv, h, mul_zero, zero_smul, sub_zero] at h1
  exact h1

/-- The generators `w₀⁻¹ s_j w₀` (`j ∈ J`) fix `X` pointwise as soon as `x₀` is generic for `X` and the walls
`J` of `σ(w₀) x₀`; hence so does `w₀⁻¹ W_J w₀` (closure induction). -/
theorem fix_of_mem_parabolic {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (X : Finset (B →₀ ℝ)) (x0 : B →₀ ℝ)
    (hgen : ∀ (w : W) (i : B),
      F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) x0 = 0 →
        ∀ x ∈ X, F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) x = 0)
    (w0 : W) {J : Set B}
    (hJ : ∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j)
      (F16.CoxeterSystem.geometricRepresentation cs w0 x0) = 0)
    {u : W} (hu : u ∈ F16.parabolic cs J) :
    ∀ x ∈ X, F16.CoxeterSystem.geometricRepresentation cs (w0⁻¹ * u * w0) x = x := by
  have hu' : u ∈ Subgroup.closure (cs.simple '' J) := hu
  clear hu
  induction hu' using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨j, hj, rfl⟩ := hv
    intro x hx
    refine conj_simple_fixes cs w0 j x ?_
    refine hgen w0⁻¹ j ?_ x hx
    have h1 := F16.Glue.geometricForm_geometricRepresentation cs w0
      (F16.CoxeterSystem.geometricRepresentation cs w0⁻¹ (F16.simpleRoot j)) x0
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h1
    rw [← h1]
    exact hJ j hj
  | one =>
    intro x hx
    simp
  | mul a b _ _ iha ihb =>
    intro x hx
    have e : w0⁻¹ * (a * b) * w0 = (w0⁻¹ * a * w0) * (w0⁻¹ * b * w0) := by group
    rw [e, F16.Glue.geometricRepresentation_mul_apply, ihb x hx, iha x hx]
  | inv a _ iha =>
    intro x hx
    have e : w0⁻¹ * a⁻¹ * w0 = (w0⁻¹ * a * w0)⁻¹ := by group
    have h1 := iha x hx
    rw [e]
    calc F16.CoxeterSystem.geometricRepresentation cs (w0⁻¹ * a * w0)⁻¹ x
        = F16.CoxeterSystem.geometricRepresentation cs (w0⁻¹ * a * w0)⁻¹
            (F16.CoxeterSystem.geometricRepresentation cs (w0⁻¹ * a * w0) x) := by rw [h1]
      _ = x := F16.Glue.geometricRepresentation_inv_apply_apply cs _ x

/-- **STAB-sub, Steinberg's fixer theorem** (CLA 2.9 G1-G3): for every finite set `X` of vectors, the pointwise
fixer of `X` in a finite Coxeter system is `z W_K z⁻¹` for some `z` and some `K`. -/
theorem fix_parabolic {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (X : Finset (B →₀ ℝ)) :
    ∃ (z : W) (K : Finset B), ∀ w : W,
      (∀ x ∈ X, F16.CoxeterSystem.geometricRepresentation cs w x = x) ↔
        w ∈ (F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom := by
  classical
  obtain ⟨x0, hx0S, hgen⟩ := exists_generic_point cs X
  obtain ⟨w0, hw0⟩ := F8.exists_mem_closedChamber cs x0
  have hcham : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w0 x0) := hw0
  refine ⟨w0⁻¹, Finset.univ.filter (fun i => F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w0 x0) = 0), fun w => ?_⟩
  have hK : ((Finset.univ.filter (fun i => F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w0 x0) = 0) : Finset B) : Set B) =
      {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs w0 x0) = 0} := by
    ext i
    simp
  rw [Subgroup.mem_map_equiv, hK, MulAut.conj_symm_apply, inv_inv]
  constructor
  · intro hfix
    have hx0fix : F16.CoxeterSystem.geometricRepresentation cs w x0 = x0 := by
      have hsub : Submodule.span ℝ (X : Set (B →₀ ℝ)) ≤
          LinearMap.eqLocus (F16.CoxeterSystem.geometricRepresentation cs w) LinearMap.id :=
        Submodule.span_le.2 (fun x hx => LinearMap.mem_eqLocus.2 (hfix x hx))
      exact LinearMap.mem_eqLocus.1 (hsub hx0S)
    have hy : F16.CoxeterSystem.geometricRepresentation cs (w0 * w * w0⁻¹)
        (F16.CoxeterSystem.geometricRepresentation cs w0 x0) =
        F16.CoxeterSystem.geometricRepresentation cs w0 x0 := by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply, hx0fix]
    exact (fix_iff_mem_parabolic_F16 cs hcham _).1 hy
  · intro hmem x hx
    have key := fix_of_mem_parabolic cs X x0 hgen w0 (fun j hj => hj) hmem x hx
    have e : w0⁻¹ * (w0 * w * w0⁻¹) * w0 = w := by group
    rwa [e] at key

end StabApi

end F53
