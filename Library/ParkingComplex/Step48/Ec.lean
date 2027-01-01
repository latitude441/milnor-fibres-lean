/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.Ao2

@[expose] public section

/-!
# Two reflections below the bipartite Coxeter element

HAND PROOF. For roots `σ ≠ ±τ` the theorem `ec` says that `t_τ t_σ ≤_T c` exactly when `B(x_τ, σ) = 0`, where `x_τ - c x_τ = τ`. (1) `c x_τ = x_τ -
τ`, `B(x_τ, τ) = 1/2` and `B(τ, τ) = 1`, so `t_τ c` fixes `x_τ` (`xv_mem_ker`). (2) `ℓ_T(t_τ c) = n - 1`, so by Carter's formula the fixed space of
`t_τ c` is a line; it is spanned by `x_τ ≠ 0` (`finrank_ker_eq_one`, `exists_smul_xv_of_mem_ker`). (3) `ℓ_T(t_τ t_σ) = 2`, because the product is `1`
only if `σ = ±τ` (`reflLength_two`). As `(t_τ t_σ)⁻¹ c = t_σ (t_τ c)`, a count of lengths gives: `t_τ t_σ ≤_T c` exactly when `t_σ ≤_T t_τ c`
(`absLe_cox_iff`). (4) The last relation holds exactly when `σ` is orthogonal to the fixed space of `t_τ c`, that is, to `x_τ`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Ec

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(c) x_a = x_a - a` (from `x_a - σ(c) x_a = a`). -/
theorem cox_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = xv χ a - a := by
  have h := F48.XApi.xv_spec cs χ a
  calc F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)
      = xv χ a - (xv χ a -
          F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)) :=
        (sub_sub_cancel _ _).symm
    _ = xv χ a - a := by rw [h]

/-- `x_τ` is fixed by `σ(t_τ c)`: `σ(t_τ)(x_τ - τ) = x_τ - τ - 2 B(τ, x_τ - τ) τ = x_τ - τ + τ`, as
`B(τ, x_τ) = B(x_τ, τ) = 1/2` and `B(τ, τ) = 1`. -/
theorem xv_mem_ker [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {τ : B →₀ ℝ}
    (hτ : τ ∈ roots cs) :
    xv χ τ ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
      (rootRefl cs τ * (χ.prod true * χ.prod false)) - LinearMap.id) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    F16.Glue.geometricRepresentation_mul_apply, cox_xv cs χ τ, F48.RootApi.rootRefl_apply cs hτ,
    map_sub, F16.Glue.geometricForm_comm (M := M) τ (xv χ τ), F48.XApi.geometricForm_xv_self cs χ hτ,
    F48.RootApi.geometricForm_root_self cs hτ]
  have h2 : (2 : ℝ) * (1 / 2 - 1) = -1 := by norm_num
  rw [h2, neg_one_smul, sub_neg_eq_add, sub_add_cancel]

theorem finrank_ker_eq_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {τ : B →₀ ℝ}
    (hτ : τ ∈ roots cs) :
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
      (rootRefl cs τ * (χ.prod true * χ.prod false)) - LinearMap.id)) = 1 := by
  have h1 := F48.RlApi.reflLength_add_finrank_ker cs (rootRefl cs τ * (χ.prod true * χ.prod false))
  have h2 := F48.Ncc.reflLength_reflection_mul_cox cs χ (F48.RootApi.isReflection_rootRefl cs hτ)
  omega

/-- `F(t_τ c) = ℝ x_τ`: every vector fixed by `σ(t_τ c)` is a multiple of `x_τ` (`x_τ ≠ 0`, dimension `1`). -/
theorem exists_smul_xv_of_mem_ker [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {τ : B →₀ ℝ} (hτ : τ ∈ roots cs) {x : B →₀ ℝ}
    (hx : x ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
      (rootRefl cs τ * (χ.prod true * χ.prod false)) - LinearMap.id)) :
    ∃ s : ℝ, s • xv χ τ = x := by
  let K : Submodule ℝ (B →₀ ℝ) := LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
      (rootRefl cs τ * (χ.prod true * χ.prod false)) - LinearMap.id)
  have h1 : Module.finrank ℝ K = 1 := finrank_ker_eq_one cs χ hτ
  have hne : (⟨xv χ τ, xv_mem_ker cs χ hτ⟩ : K) ≠ 0 := by
    rw [Ne, Submodule.mk_eq_zero]
    exact F48.XApi.xv_ne_zero cs χ (F16.Glue.root_ne_zero cs hτ)
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) (V := K) _ hne).mp h1 (⟨x, hx⟩ : K)
  refine ⟨s, ?_⟩
  have h := congrArg Subtype.val hs
  rw [Submodule.coe_smul] at h
  exact h

theorem reflLength_two [Fintype B] [Finite W] (cs : CoxeterSystem M W) {σ τ : B →₀ ℝ}
    (hσ : σ ∈ roots cs) (hτ : τ ∈ roots cs) (hne : σ ≠ τ) (hneg : σ ≠ -τ) :
    reflLength cs (rootRefl cs τ * rootRefl cs σ) = 2 := by
  rcases F48.RlApi.reflLength_reflection_mul cs (F48.RootApi.isReflection_rootRefl cs hτ) (rootRefl cs σ)
    with h | h
  · rw [F48.RlApi.reflLength_of_isReflection cs (F48.RootApi.isReflection_rootRefl cs hσ)] at h
    have h0 : rootRefl cs τ * rootRefl cs σ = 1 := (F48.RlApi.reflLength_eq_zero_iff cs _).mp (by omega)
    have h3 : rootRefl cs σ = rootRefl cs τ := by
      have := congrArg (rootRefl cs τ * ·) h0
      simp only [← mul_assoc, F48.RootApi.rootRefl_mul_self cs hτ, one_mul, mul_one] at this
      exact this
    rcases F48.RootApi.rootRefl_inj cs hσ hτ h3 with h4 | h4
    · exact absurd h4 hne
    · exact absurd h4 hneg
  · rw [F48.RlApi.reflLength_of_isReflection cs (F48.RootApi.isReflection_rootRefl cs hσ)] at h
    exact h

/-- `(t_τ t_σ)⁻¹ c = t_σ (t_τ c)`. -/
theorem inv_mul_cox [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {σ τ : B →₀ ℝ}
    (hσ : σ ∈ roots cs) (hτ : τ ∈ roots cs) :
    (rootRefl cs τ * rootRefl cs σ)⁻¹ * (χ.prod true * χ.prod false) =
      rootRefl cs σ * (rootRefl cs τ * (χ.prod true * χ.prod false)) := by
  rw [mul_inv_rev, F48.RootApi.rootRefl_inv cs hσ, F48.RootApi.rootRefl_inv cs hτ, mul_assoc]

/-- `t_τ t_σ ≤_T c` iff `t_σ ≤_T t_τ c` (for `σ ≠ ± τ`: `l(t_τ t_σ) = 2`, `l(c) = n`, `l(t_τ c) = n - 1`). -/
theorem absLe_cox_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {σ τ : B →₀ ℝ}
    (hσ : σ ∈ roots cs) (hτ : τ ∈ roots cs) (hne : σ ≠ τ) (hneg : σ ≠ -τ) :
    absLe cs (rootRefl cs τ * rootRefl cs σ) (χ.prod true * χ.prod false) ↔
      absLe cs (rootRefl cs σ) (rootRefl cs τ * (χ.prod true * χ.prod false)) := by
  have hT := F48.Ncc.reflLength_reflection_mul_cox cs χ (F48.RootApi.isReflection_rootRefl cs hτ)
  have hc := F48.Ncc.reflLength_cox cs χ
  rw [F48.RlApi.absLe_iff, inv_mul_cox cs χ hσ hτ, reflLength_two cs hσ hτ hne hneg, hc,
    F48.RlApi.absLe_reflection_iff cs (F48.RootApi.isReflection_rootRefl cs hσ)]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem ec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ τ : B →₀ ℝ)
    (hσ : σ ∈ roots cs) (hτ : τ ∈ roots cs) (hne : σ ≠ τ) (hneg : σ ≠ -τ) :
    absLe cs (rootRefl cs τ * rootRefl cs σ) (χ.prod true * χ.prod false) ↔
      F16.CoxeterMatrix.geometricForm M (xv χ τ) σ = 0 := by
  rw [absLe_cox_iff cs χ hσ hτ hne hneg, F48.Ao2.ao2 cs σ hσ, F48.Ao2.mem_range_iff_perp,
    F16.Glue.geometricForm_comm (M := M) (xv χ τ) σ]
  constructor
  · intro h
    have hx := xv_mem_ker cs χ hτ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    exact h _ hx
  · intro h x hx
    have hx' : x ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        (rootRefl cs τ * (χ.prod true * χ.prod false)) - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact hx
    obtain ⟨s, rfl⟩ := exists_smul_xv_of_mem_ker cs χ hτ hx'
    rw [map_smul, smul_eq_mul, h, mul_zero]

end F48.Ec
