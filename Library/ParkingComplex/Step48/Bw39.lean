/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.Ncc

@[expose] public section

/-!
# Products of reflections below the bipartite Coxeter element

HAND PROOF. Let `c` be the bipartite Coxeter element and `x_a` the vector with `x_a - σ(c) x_a = a`. Let `L = (a_1, ..., a_k)` be a list of roots with
`B(x_(a_i), a_j) = 0` for `i < j`, and `u = t_(a_1) ... t_(a_k)`. The theorem `bw39` says that `u ≤_T c` and `ℓ_T(u) = k`. (1) By induction on the
list, `σ(u) x_a = σ(c) x_a` for each `a` in `L`: the later reflections fix the `x` of the first root, the first reflection sends `x_r` to `x_r - r =
σ(c) x_r`, and `B(r, σ(c) x_a) = -B(x_r, a) = 0` lets the first reflection fix the others (`fix_xv`, `fix_of_pairwise`). (2) The `x_a` are linearly
independent: the linear form `B(r, σ(c) ·)` is zero on the later `x_a` and is `-1/2` on `x_r` (`linearIndependent_xv`). (3) So `σ(u⁻¹ c)` fixes a
space of dimension at least `k`, and by Carter's formula `ℓ_T(u⁻¹ c) ≤ n - k`. Also `ℓ_T(u) ≤ k` and `n = ℓ_T(c) ≤ ℓ_T(u) + ℓ_T(u⁻¹ c)`. So all are
equalities.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Bw39

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A product of root reflections fixes a vector orthogonal to all the roots. -/
theorem prod_fix_of_perp (cs : CoxeterSystem M W) (L' : List (B →₀ ℝ)) (hroot : ∀ b ∈ L', b ∈ roots cs)
    (x : B →₀ ℝ) (hx : ∀ b ∈ L', F16.CoxeterMatrix.geometricForm M b x = 0) :
    F16.CoxeterSystem.geometricRepresentation cs ((L'.map (rootRefl cs)).prod) x = x := by
  induction L' with
  | nil => simp only [List.map_nil, List.prod_nil]; exact F16.Glue.geometricRepresentation_one_apply cs x
  | cons r L' ih =>
    have hr : r ∈ roots cs := hroot r (by simp)
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      ih (fun b hb => hroot b (List.mem_cons_of_mem _ hb)) (fun b hb => hx b (List.mem_cons_of_mem _ hb)),
      F48.RootApi.rootRefl_apply cs hr, hx r (by simp)]
    simp

/-- (i) pointwise: `σ(u) x_a = σ(c) x_a` for `a ∈ L`. -/
theorem fix_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) :
    ∀ a ∈ L, F16.CoxeterSystem.geometricRepresentation cs ((L.map (rootRefl cs)).prod) (xv χ a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  induction L with
  | nil => intro a ha; simp at ha
  | cons r L' ih =>
    rw [List.pairwise_cons] at hpair
    obtain ⟨h1, h2⟩ := hpair
    have hr : r ∈ roots cs := hroot r (by simp)
    have hroot' : ∀ a ∈ L', a ∈ roots cs := fun a ha => hroot a (List.mem_cons_of_mem _ ha)
    intro a ha
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
    rcases List.mem_cons.mp ha with h | ha'
    · rw [h]
      rw [prod_fix_of_perp cs L' hroot' (xv χ r) (fun b hb => by
        rw [F16.Glue.geometricForm_comm (M := M) b (xv χ r)]; exact h1 b hb)]
      rw [F48.RootApi.rootRefl_apply cs hr, F16.Glue.geometricForm_comm (M := M) r (xv χ r),
        F48.XApi.geometricForm_xv_self cs χ hr]
      have hs := F48.XApi.xv_spec cs χ r
      calc xv χ r - (2 * (1 / 2 : ℝ)) • r
          = xv χ r - r := by norm_num
        _ = xv χ r - (xv χ r - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ r)) := by
            rw [hs]
        _ = _ := by abel
    · rw [ih hroot' h2 a ha', F48.RootApi.rootRefl_apply cs hr, F48.XApi.geometricForm_cox_xv cs χ r a,
        h1 a ha']
      simp

/-- (i): `σ(u) = σ(c)` on the span of the `x_a`, `a ∈ L`. -/
theorem fix_of_pairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) :
    ∀ y ∈ Submodule.span ℝ (Set.range fun i : Fin L.length => xv χ L[i]),
      F16.CoxeterSystem.geometricRepresentation cs ((L.map (rootRefl cs)).prod) y =
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y := by
  intro y hy
  have hle : Submodule.span ℝ (Set.range fun i : Fin L.length => xv χ L[i]) ≤
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs ((L.map (rootRefl cs)).prod) -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact fix_xv cs χ L hroot hpair _ (List.getElem_mem i.2)
  have := hle hy
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

/-- (ii): the `x_a` along `L` are linearly independent. -/
theorem linearIndependent_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) :
    LinearIndependent ℝ (fun i : Fin L.length => xv χ L[i]) := by
  induction L with
  | nil =>
    have : IsEmpty (Fin (([] : List (B →₀ ℝ)).length)) := ⟨fun i => i.elim0⟩
    exact linearIndependent_empty_type
  | cons r L' ih =>
    rw [List.pairwise_cons] at hpair
    obtain ⟨h1, h2⟩ := hpair
    have hr : r ∈ roots cs := hroot r (by simp)
    have hroot' : ∀ a ∈ L', a ∈ roots cs := fun a ha => hroot a (List.mem_cons_of_mem _ ha)
    have heq : (fun i : Fin (r :: L').length => xv χ (r :: L')[i]) =
        Fin.cons (xv χ r) (fun i : Fin L'.length => xv χ L'[i]) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    rw [heq]
    refine linearIndependent_finCons.2 ⟨ih hroot' h2, ?_⟩
    intro hmem
    let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ :=
      (F16.CoxeterMatrix.geometricForm M r).comp
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false))
    have hφ : ∀ y ∈ Submodule.span ℝ (Set.range fun i : Fin L'.length => xv χ L'[i]), φ y = 0 := by
      intro y hy
      have hle : Submodule.span ℝ (Set.range fun i : Fin L'.length => xv χ L'[i]) ≤ LinearMap.ker φ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        show F16.CoxeterMatrix.geometricForm M r
          (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ L'[i])) = 0
        have hm : L'[i] ∈ L' := List.getElem_mem _
        rw [F48.XApi.geometricForm_cox_xv cs χ r, h1 _ hm, neg_zero]
      exact hle hy
    have h0 := hφ _ hmem
    have h3 : φ (xv χ r) = -(1 / 2 : ℝ) := by
      show F16.CoxeterMatrix.geometricForm M r
          (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ r)) = _
      rw [F48.XApi.geometricForm_cox_xv cs χ r r, F48.XApi.geometricForm_xv_self cs χ hr]
    rw [h3] at h0
    norm_num at h0

/-- (iii) from (i), (ii): `L.length ≤ dim F(u⁻¹ c)`. -/
theorem length_le_finrank_ker [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) :
    L.length ≤ Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
      ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) - LinearMap.id)) := by
  have h1 := finrank_span_eq_card (linearIndependent_xv cs χ L hroot hpair)
  rw [Fintype.card_fin] at h1
  have hle : Submodule.span ℝ (Set.range fun i : Fin L.length => xv χ L[i]) ≤
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) - LinearMap.id) := by
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      F16.Glue.geometricRepresentation_mul_apply, ← fix_of_pairwise cs χ L hroot hpair y hy]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs _ y
  rw [← h1]
  exact Submodule.finrank_mono hle

theorem bw39 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (L : List (B →₀ ℝ))
    (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) :
    absLe cs ((L.map (rootRefl cs)).prod) (χ.prod true * χ.prod false) ∧
      reflLength cs ((L.map (rootRefl cs)).prod) = L.length := by
  have h1 := length_le_finrank_ker cs χ L hroot hpair
  have h2 := F48.RlApi.reflLength_add_finrank_ker cs ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false))
  have h3 : reflLength cs ((L.map (rootRefl cs)).prod) ≤ L.length := by
    have := F48.RlApi.reflLength_le_length cs (L.map (rootRefl cs)) (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      exact F48.RootApi.isReflection_rootRefl cs (hroot a ha))
    simpa using this
  have h4 := F48.Ncc.reflLength_cox cs χ
  have h5 := F48.RlApi.reflLength_mul_le cs ((L.map (rootRefl cs)).prod)
    ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false))
  rw [mul_inv_cancel_left] at h5
  refine ⟨(F48.RlApi.absLe_iff cs _ _).mpr ?_, ?_⟩
  · omega
  · omega

end F48.Bw39
