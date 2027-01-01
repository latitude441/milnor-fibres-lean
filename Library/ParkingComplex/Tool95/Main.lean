/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# Vectors that are in a common chamber in pairs are all in one chamber

HAND PROOF. Let `ω_i` be the fundamental weights, and let `S` be a finite set of vectors such that
each two of them are positive multiples of `g ω_i` and `g ω_j` for one group element `g`, which can
depend on the pair.

(1) `form_weight`: `Q(v, ω_k)` is the coordinate `v_k`. So for a root `β` the numbers `Q(β, g ω_i)`
are the coordinates of the root `g⁻¹ β`. These all have one sign. So two vectors of `S` are not
strictly on opposite sides of the hyperplane of a root (`not_opposite_sides`).

(2) `exists_chamber_of_pairs`: choose `w` such that `w` moves the sum of `S` into the closed
chamber. If `Q(α_l, w y) < 0` for some `y ∈ S`, then `Q(α_l, w y') > 0` for some `y' ∈ S`, as the
sum is `≥ 0`. This contradicts (1) for the root `w⁻¹ α_l`. So `w` moves all of `S` into the closed
chamber.

(3) `coxFlag`: let `y = t g ω_i ∈ S`. Then `w g ω_i` and `ω_i` are in the closed chamber and in one
orbit, so they are equal. So `y = t w⁻¹ ω_i` for each `y ∈ S`, with the same `w⁻¹`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT95

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

def CoxFlag : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ S : Finset (B →₀ ℝ),
      (∀ y ∈ S, ∀ y' ∈ S, ∃ (g : W) (i j : B) (t t' : ℝ), 0 < t ∧ 0 < t' ∧
        y = t • CoxeterSystem.geometricRepresentation cs g (ω i) ∧
        y' = t' • CoxeterSystem.geometricRepresentation cs g (ω j)) →
      ∃ g : W, ∀ y ∈ S, ∃ (i : B) (t : ℝ), 0 < t ∧ y = t • CoxeterSystem.geometricRepresentation cs g (ω i)

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- STEP 1 (THE WEIGHTS ARE THE DUAL BASIS): `B(v, ω_k) = v_k`, the `α_k`-coefficient of `v`, for EVERY
`v : B →₀ ℝ` (`v = ∑_l v_l α_l`, `B` is linear in its first argument and `B(α_l, ω_k) = δ_lk` by `hω`). -/
theorem form_weight [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) (k : B) :
    CoxeterMatrix.geometricForm M v (ω k) = v k := by
  have hs (j : B) : CoxeterMatrix.geometricForm M (Finsupp.single j (v j)) (ω k) =
      v j * (if j = k then 1 else 0) := by
    rw [← Finsupp.smul_single_one j (v j), map_smul, LinearMap.smul_apply, smul_eq_mul]
    change v j * CoxeterMatrix.geometricForm M (simpleRoot j) (ω k) = _
    rw [hω k j]
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp_rw [hs]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hk
    simp only [Finsupp.mem_support_iff, not_not] at hk
    simp [hk]

/-- Helper: `B(β, t • σ(g) ω_i) = t (σ(g⁻¹) β)_i` (invariance of `B` and Step 1). -/
theorem form_ray [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (β : B →₀ ℝ) (g : W) (i : B) (t : ℝ) :
    CoxeterMatrix.geometricForm M β (t • CoxeterSystem.geometricRepresentation cs g (ω i)) =
      t * (CoxeterSystem.geometricRepresentation cs g⁻¹ β) i := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs g
    (CoxeterSystem.geometricRepresentation cs g⁻¹ β) (ω i)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  rw [map_smul, smul_eq_mul, h, form_weight hω]

theorem not_opposite_sides [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {β : B →₀ ℝ} (hβ : β ∈ roots cs) (g : W) (i j : B) {t t' : ℝ}
    (ht : 0 < t) (ht' : 0 < t') :
    ¬ (CoxeterMatrix.geometricForm M β (t • CoxeterSystem.geometricRepresentation cs g (ω i)) < 0 ∧
      0 < CoxeterMatrix.geometricForm M β (t' • CoxeterSystem.geometricRepresentation cs g (ω j))) := by
  rintro ⟨h1, h2⟩
  rw [form_ray cs hω] at h1
  rw [form_ray cs hω] at h2
  have hγ : CoxeterSystem.geometricRepresentation cs g⁻¹ β ∈ roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ hβ
  rcases (F9.Glue.root_nonneg_or_nonpos cs (CoxeterSystem.geometricRepresentation cs g⁻¹ β) hγ).1
    with hn | hn
  · have hi : 0 ≤ (CoxeterSystem.geometricRepresentation cs g⁻¹ β) i := hn i
    exact absurd h1 (not_lt.mpr (mul_nonneg ht.le hi))
  · have hj : (CoxeterSystem.geometricRepresentation cs g⁻¹ β) j ≤ 0 := hn j
    exact absurd h2 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht'.le hj))

theorem exists_mem_cc [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, ∀ l : B,
      0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l) (CoxeterSystem.geometricRepresentation cs w x) := by
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs x
  exact ⟨w, fun l => hw l⟩

theorem eq_of_mem_cc [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ l : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l) x)
    (hwx : ∀ l : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l)
      (CoxeterSystem.geometricRepresentation cs w x)) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F9.Glue.eq_of_mem_closedChamber cs hx hwx

theorem exists_chamber_of_pairs [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (S : Finset (B →₀ ℝ))
    (hS : ∀ y ∈ S, ∀ y' ∈ S, ∃ (g : W) (i j : B) (t t' : ℝ), 0 < t ∧ 0 < t' ∧
        y = t • CoxeterSystem.geometricRepresentation cs g (ω i) ∧
        y' = t' • CoxeterSystem.geometricRepresentation cs g (ω j)) :
    ∃ w : W, ∀ y ∈ S, ∀ l : B,
      0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l) (CoxeterSystem.geometricRepresentation cs w y) := by
  obtain ⟨w, hw⟩ := exists_mem_cc cs (∑ y ∈ S, y)
  refine ⟨w, fun y hy l => ?_⟩
  by_contra hneg0
  have hneg := not_le.mp hneg0
  have hsum : CoxeterMatrix.geometricForm M (simpleRoot l)
      (CoxeterSystem.geometricRepresentation cs w (∑ y ∈ S, y)) =
      ∑ y' ∈ S, CoxeterMatrix.geometricForm M (simpleRoot l)
        (CoxeterSystem.geometricRepresentation cs w y') := by
    rw [map_sum, map_sum]
  have hpos : ∃ y' ∈ S, 0 < CoxeterMatrix.geometricForm M (simpleRoot l)
      (CoxeterSystem.geometricRepresentation cs w y') := by
    by_contra hno
    have hle : ∀ y' ∈ S, CoxeterMatrix.geometricForm M (simpleRoot l)
        (CoxeterSystem.geometricRepresentation cs w y') ≤ 0 :=
      fun y' hy' => not_lt.mp (fun h => hno ⟨y', hy', h⟩)
    have hlt : ∑ y' ∈ S, CoxeterMatrix.geometricForm M (simpleRoot l)
        (CoxeterSystem.geometricRepresentation cs w y') < ∑ _y' ∈ S, (0 : ℝ) :=
      Finset.sum_lt_sum hle ⟨y, hy, hneg⟩
    rw [Finset.sum_const_zero, ← hsum] at hlt
    exact absurd (hw l) (not_le.mpr hlt)
  obtain ⟨y', hy', hpos⟩ := hpos
  have key : ∀ z : B →₀ ℝ, CoxeterMatrix.geometricForm M (simpleRoot l)
      (CoxeterSystem.geometricRepresentation cs w z) =
      CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot l)) z := by
    intro z
    have h := F16.Glue.geometricForm_geometricRepresentation cs w
      (CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot l)) z
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
    exact h
  rw [key] at hneg
  rw [key] at hpos
  obtain ⟨g, i, j, t, t', ht, ht', hy1, hy2⟩ := hS y hy y' hy'
  rw [hy1] at hneg
  rw [hy2] at hpos
  exact not_opposite_sides cs hω
    (F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ (F16.Glue.simpleRoot_mem_roots cs l))
    g i j ht ht' ⟨hneg, hpos⟩

theorem coxFlag : CoxFlag := by
  intro B W _ _ M _ _ cs ω hω S hS
  obtain ⟨w, hw⟩ := exists_chamber_of_pairs cs hω S hS
  refine ⟨w⁻¹, fun y hy => ?_⟩
  obtain ⟨g, i, _, t, _, ht, _, hy_eq, _⟩ := hS y hy y hy
  refine ⟨i, t, ht, ?_⟩
  have hmem : ∀ l : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l)
      (CoxeterSystem.geometricRepresentation cs (w * g) (ω i)) := by
    intro l
    have h := hw y hy l
    rw [hy_eq, map_smul, map_smul, smul_eq_mul] at h
    rw [F16.Glue.geometricRepresentation_mul_apply]
    by_contra hc
    exact absurd h (not_le.mpr (mul_neg_of_pos_of_neg ht (not_le.mp hc)))
  have hω0 : ∀ l : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l) (ω i) := by
    intro l
    rw [hω i l]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hfix := eq_of_mem_cc cs hω0 hmem
  have h2 : CoxeterSystem.geometricRepresentation cs g (ω i) =
      CoxeterSystem.geometricRepresentation cs w⁻¹ (ω i) := by
    conv_rhs => rw [← hfix]
    rw [F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [hy_eq, h2]

end Theorems

end HXT95
