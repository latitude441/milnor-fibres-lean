/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# Reflections of roots

HAND PROOF. A root is `r = w α_i`, and its reflection is `t_r = w s_i w⁻¹`. The file proves the usual rules. `t_r v = v - 2 B(r, v) r`, by conjugation
of the formula for `s_i`; `B(r, r) = 1`; `t_r` is an involution. The element `w s_i w⁻¹` depends only on the root, so `t_(-r) = t_r` and `t_(wr) = w
t_r w⁻¹`, and each reflection is `t_r` for a root `r`. If `t_a = t_b`, then the formula at `v = a` gives `a = B(b, a) b`, and the norms give `B(b, a)²
= 1`; so `a = ±b`. If `B(a, b) = 0`, then `t_a b = b`, so `t_a t_b t_a = t_b`, and the two reflections commute. An almost positive root is a root.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.RootApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem isRootReflection_rootRefl (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    IsRootReflection cs r (rootRefl cs r) := by
  obtain ⟨w, i, hw⟩ := hr
  exact Classical.epsilon_spec (p := IsRootReflection cs r) ⟨w * cs.simple i * w⁻¹, w, i, hw, rfl⟩

theorem isReflection_rootRefl (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    cs.IsReflection (rootRefl cs r) := by
  obtain ⟨w, i, -, ht⟩ := isRootReflection_rootRefl cs hr
  exact ⟨w, i, ht⟩

theorem rootRefl_apply (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M r v) • r := by
  obtain ⟨w, i, hw, ht⟩ := isRootReflection_rootRefl cs hr
  rw [ht, F16.Glue.geometricRepresentation_conj_apply, hw]

theorem rootRefl_mul_self (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    rootRefl cs r * rootRefl cs r = 1 :=
  (isReflection_rootRefl cs hr).mul_self

theorem rootRefl_inv (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    (rootRefl cs r)⁻¹ = rootRefl cs r :=
  (isReflection_rootRefl cs hr).inv

theorem geometricForm_root_self (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    F16.CoxeterMatrix.geometricForm M r r = 1 := by
  obtain ⟨w, i, rfl⟩ := hr
  exact F16.Glue.geometricForm_root_self cs w i

theorem rootRefl_neg (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    rootRefl cs (-r) = rootRefl cs r := by
  obtain ⟨u, i, hu, ht⟩ := isRootReflection_rootRefl cs hr
  have hr' : -r ∈ roots cs := (F16.Glue.neg_mem_roots_iff cs r).2 hr
  obtain ⟨u', j, hu', ht'⟩ := isRootReflection_rootRefl cs hr'
  rw [ht', ht]
  have h : F16.CoxeterSystem.geometricRepresentation cs u' (simpleRoot j) =
      F16.CoxeterSystem.geometricRepresentation cs (u * cs.simple i) (simpleRoot i) := by
    rw [hu', F16.Glue.geometricRepresentation_mul_simple_simpleRoot, hu]
  rw [F16.Glue.conj_eq_of_root_eq cs h]
  simp [mul_assoc]

theorem rootRefl_conj (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ roots cs) (w : W) :
    rootRefl cs (F16.CoxeterSystem.geometricRepresentation cs w r) = w * rootRefl cs r * w⁻¹ := by
  obtain ⟨u, i, hu, ht⟩ := isRootReflection_rootRefl cs hr
  have hr' : F16.CoxeterSystem.geometricRepresentation cs w r ∈ roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs w hr
  obtain ⟨u', j, hu', ht'⟩ := isRootReflection_rootRefl cs hr'
  rw [ht', ht]
  have h : F16.CoxeterSystem.geometricRepresentation cs u' (simpleRoot j) =
      F16.CoxeterSystem.geometricRepresentation cs (w * u) (simpleRoot i) := by
    rw [hu', F16.Glue.geometricRepresentation_mul_apply, hu]
  rw [F16.Glue.conj_eq_of_root_eq cs h]
  group

/-- `t_a = t_b` forces `a = ± b`. -/
theorem rootRefl_inj (cs : CoxeterSystem M W) {a b : B →₀ ℝ} (ha : a ∈ roots cs) (hb : b ∈ roots cs)
    (h : rootRefl cs a = rootRefl cs b) : a = b ∨ a = -b := by
  have h1 : ∀ v : B →₀ ℝ, (2 * F16.CoxeterMatrix.geometricForm M a v) • a =
      (2 * F16.CoxeterMatrix.geometricForm M b v) • b := by
    intro v
    have := congrArg (fun t => F16.CoxeterSystem.geometricRepresentation cs t v) h
    simp only [rootRefl_apply cs ha, rootRefl_apply cs hb] at this
    exact sub_right_inj.1 this
  have h2 := h1 a
  rw [geometricForm_root_self cs ha] at h2
  have h3 : a = F16.CoxeterMatrix.geometricForm M b a • b := by
    have : (2 : ℝ) • a = (2 * F16.CoxeterMatrix.geometricForm M b a) • b := by
      simpa using h2
    rw [mul_smul] at this
    exact smul_right_injective _ (two_ne_zero) this
  set s := F16.CoxeterMatrix.geometricForm M b a with hs
  have h4 : (1 : ℝ) = s * s := by
    have := geometricForm_root_self cs ha
    rw [h3] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_root_self cs hb] at this
    rw [← this]
    ring
  rcases mul_self_eq_one_iff.1 h4.symm with h5 | h5
  · left; rw [h3, h5, one_smul]
  · right; rw [h3, h5, neg_one_smul]

theorem rootRefl_simpleRoot (cs : CoxeterSystem M W) (i : B) : rootRefl cs (simpleRoot i) = cs.simple i := by
  obtain ⟨w, j, hw, ht⟩ := isRootReflection_rootRefl cs (F16.Glue.simpleRoot_mem_roots cs i)
  rw [ht]
  have h : F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot j) =
      F16.CoxeterSystem.geometricRepresentation cs 1 (simpleRoot i) := by
    rw [hw, F16.Glue.geometricRepresentation_one_apply]
  rw [F16.Glue.conj_eq_of_root_eq cs h]
  simp

theorem exists_root_of_isReflection (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    ∃ r ∈ roots cs, rootRefl cs r = t := by
  obtain ⟨w, i, rfl⟩ := ht
  refine ⟨F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i), ⟨w, i, rfl⟩, ?_⟩
  rw [rootRefl_conj cs (F16.Glue.simpleRoot_mem_roots cs i) w, rootRefl_simpleRoot]

theorem commute_rootRefl_of_orthogonal (cs : CoxeterSystem M W) {a b : B →₀ ℝ} (ha : a ∈ roots cs)
    (hb : b ∈ roots cs) (h : F16.CoxeterMatrix.geometricForm M a b = 0) :
    Commute (rootRefl cs a) (rootRefl cs b) := by
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a) b = b := by
    rw [rootRefl_apply cs ha, h, mul_zero, zero_smul, sub_zero]
  have h2 := rootRefl_conj cs hb (rootRefl cs a)
  rw [h1, rootRefl_inv cs ha] at h2
  show rootRefl cs a * rootRefl cs b = rootRefl cs b * rootRefl cs a
  conv_rhs => rw [h2]
  simp only [mul_assoc, rootRefl_mul_self cs ha, mul_one]

theorem mem_roots_of_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : a ∈ roots cs := by
  rcases (F16.mem_aPos cs a).1 ha with h | ⟨i, rfl⟩
  · exact h.1
  · exact (F16.Glue.neg_mem_roots_iff cs _).2 (F16.Glue.simpleRoot_mem_roots cs i)

end F48.RootApi
