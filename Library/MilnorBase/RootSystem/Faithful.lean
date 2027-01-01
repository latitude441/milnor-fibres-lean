/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Interfaces
public import Library.MilnorBase.RootSystem.Bridge
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership

@[expose] public section

/-!
# The geometric representation is faithful; roots and reflections

HAND PROOF. The file uses as a hypothesis that each root is `≥ 0` or `≤ 0` but not both, and that the sign of `σ(w) α_i` is the sign of `ℓ(w s_i) - ℓ(w)`. The file `Main.lean` of this folder supplies it.

(1) If `σ(w) = 1` and `w ≠ 1`, take a right descent `i`: then `α_i = σ(w) α_i ≤ 0`, a contradiction. So `σ` is injective. (2) `σ(w s_i w⁻¹)` is the reflection `v ↦ v - 2 B(β, v) β` with `β = σ(w) α_i`, because `σ(w)` preserves `B`. So by (1) the element `w s_i w⁻¹` depends on the root `β` only. (3) If a root is `c γ` with a root `γ`, then
`c² = 1`, because both have the norm `1`. If two positive roots have the same reflection, then the reflection sends the first one to its negative, so the first is a multiple of the second, and the factor is `1`, not `-1`, by the signs. Each reflection has a root `β` or `-β` that is positive, and `-σ(w) α_i = σ(w s_i) α_i` is a root. So the positive roots
and the reflections correspond one to one. (4) Let `W` be finite with the longest element `w₀`. The element `w₀⁻¹` has all descents too, so `w₀² = 1`. All `σ(w₀) α_k` are `≤ 0`, so `σ(w₀)` carries `≥ 0` vectors to `≤ 0` vectors, and the positive roots onto the negative roots. (5) Let `d = -σ(w₀) α_i ≥ 0`. Then `σ(w₀) d = -α_i`. For a node `k` with `d_k > 0`
each coordinate `l ≠ i` of `σ(w₀) d` is a sum of terms `≤ 0` with the sum `0`, so the coordinate `l` of `σ(w₀) α_k` is `0`. So `σ(w₀) α_k` is a multiple of `α_i`, and by (3) and the sign it is `-α_i`. So `σ(w₀) α_i = -α_k`.

FIDELITY. This is a support file and it states no printed result. The facts are standard facts on root systems of Coxeter groups. Only (4) and (5) need `W` finite.
-/

namespace F8.Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(w s_i w⁻¹) v = v - 2 B(σ w α_i, v) σ w α_i` (internal form of the export
`geometricRepresentation_conj_apply'`, placed here so that the earlier exports can use it). -/
theorem conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  have hB : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w⁻¹ v) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v := by
    rw [← Bridge.geometricForm_geometricRepresentation cs w (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w⁻¹ v), Bridge.geometricRepresentation_apply_inv_apply]
  rw [Bridge.geometricRepresentation_mul_apply, Bridge.geometricRepresentation_mul_apply,
    Bridge.geometricRepresentation_simple_apply, map_sub, map_smul,
    Bridge.geometricRepresentation_apply_inv_apply, hB]

/-- Faithfulness (internal copy of the export `geometricRepresentation_injective'`). -/
theorem injective (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have h1 := hT.2.1 w i hi
  rw [hw, Module.End.one_apply] at h1
  have h2 := h1 i
  rw [Bridge.simpleRoot_apply_self] at h2
  linarith

/-- Internal copy of the export `conj_eq_of_root_eq'`. -/
theorem conj_eq (cs : CoxeterSystem M W) (hT : TitsFacts cs) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ := by
  apply injective cs hT
  apply LinearMap.ext
  intro v
  rw [conj_apply, conj_apply, h]

/-- Every root `β` has `B(β, β) = 1`. -/
theorem form_self_of_mem_roots (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterMatrix.geometricForm M β β = 1 := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact Bridge.geometricForm_root_self cs w i

/-- A root that is a multiple `c • γ` of a root `γ` has `c = 1` or `c = -1`. -/
theorem eq_one_or_eq_neg_one_of_eq_smul (cs : CoxeterSystem M W) {β γ : B →₀ ℝ}
    (hβ : β ∈ roots cs) (hγ : γ ∈ roots cs) {c : ℝ} (h : β = c • γ) : c = 1 ∨ c = -1 := by
  have h1 := form_self_of_mem_roots cs hβ
  have hγ1 := form_self_of_mem_roots cs hγ
  rw [h] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hγ1, mul_one] at h1
  exact mul_self_eq_one_iff.mp h1

/-- `-σ(w) α_i` is a root: it is `σ(w s_i) α_i`. -/
theorem neg_mem_roots_of (cs : CoxeterSystem M W) (w : W) (i : B) :
    -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs :=
  ⟨w * cs.simple i, i, Bridge.geometricRepresentation_mul_simple_simpleRoot cs w i⟩

/-- `(w s_i) s_i (w s_i)⁻¹ = w s_i w⁻¹`. -/
theorem conj_mul_simple (cs : CoxeterSystem M W) (w : W) (i : B) :
    w * cs.simple i * cs.simple i * (w * cs.simple i)⁻¹ = w * cs.simple i * w⁻¹ := by
  simp only [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left]

/-- Two positive roots with the same root reflection are equal. -/
theorem eq_of_isRootReflection (cs : CoxeterSystem M W) (hT : TitsFacts cs) {β γ : B →₀ ℝ} {t : W}
    (hβ : β ∈ positiveRoots cs) (hγ : γ ∈ positiveRoots cs) (hβt : IsRootReflection cs β t)
    (hγt : IsRootReflection cs γ t) : γ = β := by
  obtain ⟨w₁, i₁, h₁, rfl⟩ := hβt
  obtain ⟨w₂, i₂, h₂, ht⟩ := hγt
  have e₁ : CoxeterSystem.geometricRepresentation cs (w₁ * cs.simple i₁ * w₁⁻¹) β = -β := by
    rw [conj_apply, h₁, form_self_of_mem_roots cs hβ.1]
    module
  have e₂ : CoxeterSystem.geometricRepresentation cs (w₁ * cs.simple i₁ * w₁⁻¹) β =
      β - (2 * CoxeterMatrix.geometricForm M γ β) • γ := by
    rw [ht, conj_apply, h₂]
  have hβc : β = CoxeterMatrix.geometricForm M γ β • γ := by
    calc β = (1 / 2 : ℝ) • (β -
          CoxeterSystem.geometricRepresentation cs (w₁ * cs.simple i₁ * w₁⁻¹) β) := by
            rw [e₁]; module
      _ = (1 / 2 : ℝ) • ((2 * CoxeterMatrix.geometricForm M γ β) • γ) := by
            rw [e₂]; module
      _ = CoxeterMatrix.geometricForm M γ β • γ := by module
  rcases eq_one_or_eq_neg_one_of_eq_smul cs hβ.1 hγ.1 hβc with hc | hc
  · rw [hc, one_smul] at hβc
    exact hβc.symm
  · exfalso
    rw [hc, neg_one_smul] at hβc
    apply (hT.2.2 β hβ.1).2
    refine ⟨hβ.2, fun k => ?_⟩
    have hk := hγ.2 k
    rw [hβc, Finsupp.neg_apply]
    linarith

/-- `α_i l = 0` for `l ≠ i`. -/
theorem simpleRoot_apply_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := by
  rw [simpleRoot, Finsupp.single_eq_of_ne h]

/-- Coordinates of `f v` through the expansion `v = Σ_k v_k α_k`. -/
theorem apply_coord_eq_sum (f : Module.End ℝ (B →₀ ℝ)) (v : B →₀ ℝ) (l : B) :
    f v l = ∑ k ∈ v.support, v k * f (simpleRoot k) l := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, simpleRoot]

/-- An endomorphism sending every simple root to a nonpositive vector sends every nonnegative vector
to a nonpositive vector. -/
theorem isNonpos_apply_of_isNonneg (f : Module.End ℝ (B →₀ ℝ))
    (hf : ∀ k, IsNonpos (f (simpleRoot k))) {v : B →₀ ℝ} (hv : IsNonneg v) : IsNonpos (f v) := by
  intro l
  rw [apply_coord_eq_sum]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hv k) (hf k l)

/-- `w₀ = w₀(B)` is an involution (for finite `W`). -/
theorem inv_eq_of_isLongest_univ [Finite W] (cs : CoxeterSystem M W) {w₀ : W}
    (hw₀ : IsLongest cs Set.univ w₀) : w₀⁻¹ = w₀ := by
  have hinvL : IsLongest cs Set.univ w₀⁻¹ := by
    refine ⟨by rw [Bridge.parabolic_univ]; exact Subgroup.mem_top _, fun s _ => ?_⟩
    have h1 := Bridge.length_le_of_isLongest_univ cs hw₀ (w₀⁻¹ * cs.simple s)
    have h2 := cs.length_mul_simple_ne w₀⁻¹ s
    rw [cs.length_inv] at h2 ⊢
    omega
  exact (Bridge.existsUnique_isLongest cs Set.univ).unique hinvL hw₀

theorem geometricRepresentation_injective' (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  exact injective cs hT

theorem conj_eq_of_root_eq' (cs : CoxeterSystem M W) (hT : TitsFacts cs) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ := by
  exact conj_eq cs hT h

theorem geometricRepresentation_conj_apply' (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  exact conj_apply cs w i v

theorem rootReflection_bijective' (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    (∀ β ∈ positiveRoots cs, ∃! t : W, IsRootReflection cs β t) ∧
      ∀ t : W, cs.IsReflection t → ∃! β : B →₀ ℝ, β ∈ positiveRoots cs ∧ IsRootReflection cs β t := by
  refine ⟨fun β hβ => ?_, fun t ht => ?_⟩
  · obtain ⟨⟨w, i, hwi⟩, -⟩ := hβ
    refine ⟨w * cs.simple i * w⁻¹, ⟨w, i, hwi, rfl⟩, ?_⟩
    rintro t ⟨w', i', h', rfl⟩
    exact conj_eq cs hT (h'.trans hwi.symm)
  · obtain ⟨w, i, rfl⟩ := ht
    have hroot : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs := ⟨w, i, rfl⟩
    have hex : ∃ β, β ∈ positiveRoots cs ∧ IsRootReflection cs β (w * cs.simple i * w⁻¹) := by
      rcases (hT.2.2 _ hroot).1 with hnn | hnp
      · exact ⟨_, ⟨hroot, hnn⟩, w, i, rfl, rfl⟩
      · refine ⟨-CoxeterSystem.geometricRepresentation cs w (simpleRoot i),
          ⟨neg_mem_roots_of cs w i, fun k => ?_⟩, w * cs.simple i, i,
          Bridge.geometricRepresentation_mul_simple_simpleRoot cs w i, (conj_mul_simple cs w i).symm⟩
        rw [Finsupp.neg_apply]
        have := hnp k
        linarith
    obtain ⟨β, hβ, hβt⟩ := hex
    exact ⟨β, ⟨hβ, hβt⟩, fun γ hγ => eq_of_isRootReflection cs hT hβ hγ.1 hβt hγ.2⟩

theorem longest_roots' [Finite W] (cs : CoxeterSystem M W) (hT : TitsFacts cs) (w₀ : W)
    (hw₀ : IsLongest cs Set.univ w₀) :
    (fun β => CoxeterSystem.geometricRepresentation cs w₀ β) '' positiveRoots cs = negativeRoots cs ∧
      ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j := by
  have hneg : ∀ k, IsNonpos (CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k)) :=
    fun k => hT.2.1 w₀ k (hw₀.2 k (Set.mem_univ k))
  have hsq : ∀ v, CoxeterSystem.geometricRepresentation cs w₀
      (CoxeterSystem.geometricRepresentation cs w₀ v) = v := by
    intro v
    have := Bridge.geometricRepresentation_inv_apply_apply cs w₀ v
    rwa [inv_eq_of_isLongest_univ cs hw₀] at this
  have hnp : ∀ v, IsNonneg v → IsNonpos (CoxeterSystem.geometricRepresentation cs w₀ v) :=
    fun v hv => isNonpos_apply_of_isNonneg _ hneg hv
  refine ⟨?_, fun i => ?_⟩
  · ext γ
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨Bridge.geometricRepresentation_mem_roots cs w₀ hβ.1, hnp β hβ.2⟩
    · intro hγ
      refine ⟨CoxeterSystem.geometricRepresentation cs w₀ γ,
        ⟨Bridge.geometricRepresentation_mem_roots cs w₀ hγ.1, fun l => ?_⟩, hsq γ⟩
      have h1 := hnp (-γ) (fun k => by rw [Finsupp.neg_apply]; linarith [hγ.2 k]) l
      rw [map_neg, Finsupp.neg_apply] at h1
      linarith
  ·
    set d : B →₀ ℝ := -CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) with hd
    have hd0 : d ≠ 0 := by
      rw [hd, neg_ne_zero]
      exact Bridge.root_ne_zero cs (Bridge.geometricRepresentation_mem_roots cs w₀
        (Bridge.simpleRoot_mem_roots cs i))
    have hdnn : ∀ k, 0 ≤ d k := fun k => by
      rw [hd, Finsupp.neg_apply]; linarith [hneg i k]
    have hσd : CoxeterSystem.geometricRepresentation cs w₀ d = -simpleRoot i := by
      rw [hd, map_neg, hsq]
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hdk : 0 < d k := lt_of_le_of_ne (hdnn k) (Ne.symm (Finsupp.mem_support_iff.mp hk))
    have hzero : ∀ l, l ≠ i →
        CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) l = 0 := by
      intro l hl
      have hsum := apply_coord_eq_sum (CoxeterSystem.geometricRepresentation cs w₀) d l
      rw [hσd, Finsupp.neg_apply, simpleRoot_apply_ne hl, neg_zero] at hsum
      have hterms : ∀ m ∈ d.support,
          0 ≤ -(d m * CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot m) l) := by
        intro m _
        have := mul_nonpos_of_nonneg_of_nonpos (hdnn m) (hneg m l)
        linarith
      have hsum' : ∑ m ∈ d.support,
          -(d m * CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot m) l) = 0 := by
        rw [Finset.sum_neg_distrib, ← hsum, neg_zero]
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum' k hk
      rw [neg_eq_zero, mul_eq_zero] at hk0
      exact hk0.resolve_left hdk.ne'
    have hsm : CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) =
        (CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) i) • simpleRoot i := by
      ext l
      by_cases hl : l = i
      · rw [hl, Finsupp.smul_apply, smul_eq_mul, Bridge.simpleRoot_apply_self, mul_one]
      · rw [Finsupp.smul_apply, smul_eq_mul, simpleRoot_apply_ne hl, mul_zero]
        exact hzero l hl
    have hc := eq_one_or_eq_neg_one_of_eq_smul cs
      (Bridge.geometricRepresentation_mem_roots cs w₀ (Bridge.simpleRoot_mem_roots cs k))
      (Bridge.simpleRoot_mem_roots cs i) hsm
    have hcle := hneg k i
    have hcm : CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) i = -1 := by
      rcases hc with hc | hc
      · rw [hc] at hcle; norm_num at hcle
      · exact hc
    rw [hcm, neg_one_smul] at hsm
    refine ⟨k, ?_⟩
    have := congrArg (CoxeterSystem.geometricRepresentation cs w₀) hsm
    rw [hsq, map_neg] at this
    rw [this, neg_neg]

end F8.Roots
