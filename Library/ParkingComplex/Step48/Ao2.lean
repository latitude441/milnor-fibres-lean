/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step48.RootApi

@[expose] public section

/-!
# When a reflection lies below an element in the absolute order

HAND PROOF. Let `σ` be the geometric representation, `B` the invariant form, `F(w)` the fixed space of `σ(w)` and `M(w)` the image of `σ(w) - 1`. The
theorem `ao2` says: for a root `r`, `t_r ≤_T w` exactly when `r ∈ M(w)`. (1) `B` is invariant, so `B(σ(w) y - y, x) = 0` for `x ∈ F(w)`; with Carter's
converse, `M(w)` is the orthogonal of `F(w)` (`mem_range_iff_perp`). (2) If `r ⊥ F(w)`, then `σ(t_r)` fixes each `x ∈ F(w)`, so `F(w) ⊆ F(t_r w)`
(`ker_le_ker_of_perp`). (3) If some `x ∈ F(w)` has `B(r, x) ≠ 0`, take `y ∈ F(t_r w)`: then `σ(w) y - y = -2 B(r, y) r` is orthogonal to `x`, so `B(r,
y) = 0` and `y ∈ F(w)`; so `F(t_r w) ⊆ F(w)` (`ker_le_ker_of_not_perp`). (4) By Carter's formula `ℓ_T(w) + dim F(w) = n`, and `ℓ_T(t_r w) = ℓ_T(w) ±
1`. So the length goes down exactly when the fixed space grows, that is, exactly when `r ∈ M(w)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Ao2

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `M(w) ⊆ F(w)^⊥`: `B(σ(w) y - y, x) = 0` for every `x` fixed by `σ(w)` (`B` is `σ`-invariant). -/
theorem form_moved_fixed (cs : CoxeterSystem M W) (w : W) (y x : B →₀ ℝ)
    (hx : F16.CoxeterSystem.geometricRepresentation cs w x = x) :
    F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs w y - y) x = 0 := by
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs w y x
  rw [hx] at hinv
  rw [map_sub, LinearMap.sub_apply, hinv, sub_self]

/-- `F(w) ≤ F(t_r w)` when `r ⊥ F(w)`: on `F(w)`, `σ(t_r w) x = σ(t_r) x = x - 2 B(r, x) r = x`. -/
theorem ker_le_ker_of_perp (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) (w : W)
    (hperp : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w x = x →
        F16.CoxeterMatrix.geometricForm M r x = 0) :
    LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id) ≤
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r * w) - LinearMap.id) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
  rw [F16.Glue.geometricRepresentation_mul_apply, hx, F48.RootApi.rootRefl_apply cs hr,
    hperp x hx, mul_zero, zero_smul, sub_zero]

/-- `F(t_r w) ≤ F(w)` when some `x ∈ F(w)` has `B(r, x) ≠ 0`: for `y ∈ F(t_r w)`,
`σ(w) y - y = -2 B(r, y) r` lies in `M(w) ⊥ x`, so `B(r, y) B(r, x) = 0` and `B(r, y) = 0`. -/
theorem ker_le_ker_of_not_perp (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) (w : W)
    {x : B →₀ ℝ} (hx : F16.CoxeterSystem.geometricRepresentation cs w x = x)
    (hrx : F16.CoxeterMatrix.geometricForm M r x ≠ 0) :
    LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r * w) - LinearMap.id) ≤
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id) := by
  intro y hy
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hy ⊢
  rw [F16.Glue.geometricRepresentation_mul_apply] at hy
  have h1 : F16.CoxeterSystem.geometricRepresentation cs w y =
      F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) y := by
    have h := congrArg (F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r)) hy
    rw [← F16.Glue.geometricRepresentation_mul_apply, F48.RootApi.rootRefl_mul_self cs hr,
      F16.Glue.geometricRepresentation_one_apply] at h
    exact h
  rw [F48.RootApi.rootRefl_apply cs hr] at h1
  have h2 := form_moved_fixed cs w y x hx
  rw [h1, sub_sub_cancel_left] at h2
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, neg_eq_zero,
    mul_eq_zero] at h2
  have hry : F16.CoxeterMatrix.geometricForm M r y = 0 := by
    rcases h2 with (h | h) | h
    · norm_num at h
    · exact h
    · exact absurd h hrx
  rw [h1, hry, mul_zero, zero_smul, sub_zero]

/-- `M(w)` is the `B`-orthogonal of `F(w)`. -/
theorem mem_range_iff_perp [Finite W] (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    v ∈ LinearMap.range (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id) ↔
      ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w x = x →
        F16.CoxeterMatrix.geometricForm M v x = 0 := by
  constructor
  · intro hv x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hv
    rw [LinearMap.sub_apply, LinearMap.id_apply]
    exact form_moved_fixed cs w y x hx
  · intro hv
    exact F9.Carter.mem_range_of_perp cs w hv

theorem ao2 [Finite W] (cs : CoxeterSystem M W) (r : B →₀ ℝ) (hr : r ∈ roots cs) (w : W) :
    absLe cs (rootRefl cs r) w ↔
      r ∈ LinearMap.range (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id) := by
  have : Finite B := F16.Glue.finite_index cs
  let _ : Fintype B := Fintype.ofFinite B
  have ht := F48.RootApi.isReflection_rootRefl cs hr
  have hcar1 := F48.RlApi.reflLength_add_finrank_ker cs w
  have hcar2 := F48.RlApi.reflLength_add_finrank_ker cs (rootRefl cs r * w)
  have hpm := F48.RlApi.reflLength_reflection_mul cs ht w
  rw [F48.RlApi.absLe_reflection_iff cs ht w]
  constructor
  · intro hlen
    by_contra hmem
    rw [mem_range_iff_perp cs w r] at hmem
    simp only [not_forall, exists_prop] at hmem
    obtain ⟨x, hx, hrx⟩ := hmem
    have hfin : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
          (rootRefl cs r * w) - LinearMap.id)) ≤
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) :=
      Submodule.finrank_mono (ker_le_ker_of_not_perp cs hr w hx hrx)
    omega
  · intro hmem
    have hfin : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w -
          LinearMap.id)) ≤
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
          (rootRefl cs r * w) - LinearMap.id)) :=
      Submodule.finrank_mono (ker_le_ker_of_perp cs hr w ((mem_range_iff_perp cs w r).mp hmem))
    omega

end F48.Ao2
