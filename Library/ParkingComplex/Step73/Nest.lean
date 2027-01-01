/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step73.Fix
public import Library.ParkingComplex.Step49.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Stabilisers of nested subspaces

HAND PROOF. (1) `nested_fixer_conj`: let `H ⊆ E` be subspaces. An element that fixes `E` fixes `H`. The stabiliser of a subspace is the stabiliser of
one general point of it (`exists_generic_fixer`). Take such points `y ∈ H` and `z ∈ E`. Move `y` into the closed chamber with an element `w_1`; there
its stabiliser is a parabolic subgroup `W_K`. Then move `w_1 z` with an element `w_2` of `W_K` until its products with the `α_k`, `k ∈ K`, are `≥ 0`;
`w_2` does not move `w_1 y`. The elements of `W_K` that fix the new point are the parabolic subgroup `W_L` of the `k ∈ K` with product `0`. As the
stabiliser of `z` is in that of `y`, the element `(w_2 w_1)⁻¹` conjugates `W_L` and `W_K` to the two stabilisers. (2) `component_of_nested_fixer`:
each root for `E` is a root for `H`. So a component `C` of the roots for `H` whose elements are orthogonal to `E`, that is, are roots for `E`, is
closed and minimal also for the roots for `E`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73.Nest

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private theorem exists_generic_fixer [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) :
    ∃ y ∈ U, ∀ g : W, g ∈ F73.fixer cs U ↔ F16.CoxeterSystem.geometricRepresentation cs g y = y := by
  obtain ⟨y, hyU, hy⟩ := F49.OptStab.exists_generic cs U
  refine ⟨y, hyU, fun g => ⟨fun hg => (RootApi.mem_fixer_iff cs U g).1 hg y hyU, fun hg => ?_⟩⟩
  rw [RootApi.mem_fixer_iff]
  have h1 := F49.OptStab.fix_point cs y g hg
  exact F49.OptStab.closure_fix cs {t : W | cs.IsReflection t ∧
    F16.CoxeterSystem.geometricRepresentation cs t y = y} (U : Set (B →₀ ℝ)) (fun t ht => hy t ht.1 ht.2) g h1

/-- Fixing a translated point: `σ(a g a⁻¹)` fixes `σ(a) p` iff `σ(g)` fixes `p`. -/
private theorem conj_fix_iff (cs : CoxeterSystem M W) (a g : W) (p : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (a * g * a⁻¹)
        (F16.CoxeterSystem.geometricRepresentation cs a p) =
        F16.CoxeterSystem.geometricRepresentation cs a p ↔
      F16.CoxeterSystem.geometricRepresentation cs g p = p := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply]
  constructor
  · intro h
    have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs a⁻¹) h
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply] at h2
  · intro h
    rw [h]

private theorem parabolic_mono (cs : CoxeterSystem M W) {L K : Set B} (h : L ⊆ K) :
    parabolic cs L ≤ parabolic cs K :=
  Subgroup.closure_mono (Set.image_mono h)

theorem nested_fixer_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (H E : Submodule ℝ (B →₀ ℝ)) (hHE : H ≤ E) :
    fixer cs E ≤ fixer cs H ∧ ∃ (x : W) (L K : Set B), L ⊆ K ∧
      fixer cs E = (parabolic cs L).map (MulAut.conj x).toMonoidHom ∧
      fixer cs H = (parabolic cs K).map (MulAut.conj x).toMonoidHom := by
  classical
  have hEH : F73.fixer cs E ≤ F73.fixer cs H := by
    intro g hg
    rw [RootApi.mem_fixer_iff] at hg ⊢
    exact fun y hy => hg y (hHE hy)
  refine ⟨hEH, ?_⟩
  obtain ⟨h, -, hgenH⟩ := exists_generic_fixer cs H
  obtain ⟨e, -, hgenE⟩ := exists_generic_fixer cs E
  obtain ⟨u, hu⟩ := Bridge.exists_mem_closedChamber cs h
  obtain ⟨v, hvK, hv⟩ := Bridge.pfd_exists cs
    {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs u h) = 0}
    (F16.CoxeterSystem.geometricRepresentation cs u e)
  have hvfix := (Bridge.fix_iff_mem_parabolic cs hu v).2 hvK
  have hvuh : F16.CoxeterSystem.geometricRepresentation cs (v * u) h =
      F16.CoxeterSystem.geometricRepresentation cs u h := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hvfix]
  have hvue : F16.CoxeterSystem.geometricRepresentation cs (v * u) e =
      F16.CoxeterSystem.geometricRepresentation cs v (F16.CoxeterSystem.geometricRepresentation cs u e) :=
    F16.Glue.geometricRepresentation_mul_apply cs v u e
  have hWH : ∀ g, g ∈ F73.fixer cs H ↔ (v * u) * g * (v * u)⁻¹ ∈ parabolic cs
      {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs u h) = 0} := by
    intro g
    rw [hgenH, ← conj_fix_iff cs (v * u) g h, hvuh]
    exact Bridge.fix_iff_mem_parabolic cs hu _
  have hWE : ∀ g, g ∈ F73.fixer cs E ↔ (v * u) * g * (v * u)⁻¹ ∈ parabolic cs
      ({i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs u h) = 0} ∩
        {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i)
          (F16.CoxeterSystem.geometricRepresentation cs v (F16.CoxeterSystem.geometricRepresentation cs u e)) = 0}) := by
    intro g
    constructor
    · intro hg
      have h1 := (hWH g).1 (hEH hg)
      refine (Bridge.pfd_stab cs hv h1).1 ?_
      rw [← hvue, conj_fix_iff]
      exact (hgenE g).1 hg
    · intro hg
      have h1 := parabolic_mono cs Set.inter_subset_left hg
      have h2 := (Bridge.pfd_stab cs hv h1).2 hg
      rw [← hvue, conj_fix_iff] at h2
      exact (hgenE g).2 h2
  refine ⟨(v * u)⁻¹,
    {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs u h) = 0} ∩
      {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs v (F16.CoxeterSystem.geometricRepresentation cs u e)) = 0},
    {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs u h) = 0},
    Set.inter_subset_left, ?_, ?_⟩
  · ext g
    rw [RootApi.mem_map_conj, inv_inv, hWE]
  · ext g
    rw [RootApi.mem_map_conj, inv_inv, hWH]

theorem component_of_nested_fixer [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (H E : Submodule ℝ (B →₀ ℝ)) (hHE : H ≤ E) (C : Set (B →₀ ℝ)) (hC : IsRootComponent cs (fixer cs H) C)
    (hCE : ∀ b ∈ C, ∀ y ∈ E, F16.CoxeterMatrix.geometricForm M b y = 0) :
    IsRootComponent cs (fixer cs E) C := by
  obtain ⟨hne, hsub, hcl, hmin⟩ := hC
  have hEH : ∀ b ∈ F73.rootsIn cs (F73.fixer cs E), b ∈ F73.rootsIn cs (F73.fixer cs H) := by
    intro b hb
    obtain ⟨hbr, hbE⟩ := (RootApi.mem_rootsIn_iff cs _ b).1 hb
    refine (RootApi.mem_rootsIn_iff cs _ b).2 ⟨hbr, ?_⟩
    rw [RootApi.rootRefl_mem_fixer_iff cs hbr] at hbE ⊢
    exact fun y hy => hbE y (hHE hy)
  refine ⟨hne, fun b hb => ?_, fun b hb c hc hbc => hcl b hb c (hEH c hc) hbc, hmin⟩
  obtain ⟨hbr, -⟩ := (RootApi.mem_rootsIn_iff cs _ b).1 (hsub hb)
  refine (RootApi.mem_rootsIn_iff cs _ b).2 ⟨hbr, ?_⟩
  rw [RootApi.rootRefl_mem_fixer_iff cs hbr]
  exact hCE b hb

end F73.Nest
