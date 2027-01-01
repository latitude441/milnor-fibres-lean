/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step60.Rot
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step48.MainOpt
public import Library.ParkingComplex.Step49.MainOpt

@[expose] public section

/-!
# Coxeter systems with a graph that is not connected

HAND PROOF. Let `K` be a set of nodes such that each label between `K` and its complement is `2`; the complement has the same property. (1) Vectors
with coordinates only in `K` are orthogonal to those with coordinates only in the complement, because `cos(π/2) = 0`. (2) So a simple reflection sends
vectors with coordinates in `K` to such vectors: for `k ∈ K` it adds a multiple of `α_k`, and for `k ∉ K` it does nothing. By induction on words, this
holds for each group element. (3) A root is an image of a simple root, so an almost positive root has all its coordinates in `K` or all in the
complement (`aPos_supp`). (4) If `a` has coordinates only in `K`, so has `x_a` (`xv_supp`): `1 - c` is injective and sends the finite-dimensional
space of the vectors with coordinates in `K` into itself, so it is surjective there, and the solution of `x - c x = a` lies in this space.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

namespace StabAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Supp

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The complement of a closed set is closed. -/
theorem cl_compl {K : Set B} (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2) :
    ∀ k j, k ∈ Kᶜ → j ∉ Kᶜ → M k j = 2 := by
  intro k j hk hj
  have hj' : j ∈ K := by simpa using hj
  rw [M.symmetric]
  exact hK j k hj' hk

/-- The form vanishes between a vector supported in `K` and one supported in the complement of a closed `K`. -/
theorem form_eq_zero_of_supp {K : Set B} (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2)
    {u v : B →₀ ℝ} (hu : ∀ j, j ∉ K → u j = 0) (hv : ∀ j, j ∈ K → v j = 0) :
    F16.CoxeterMatrix.geometricForm M u v = 0 := by
  classical
  have key : F16.CoxeterMatrix.geometricForm M u v =
      ∑ i ∈ u.support, ∑ j ∈ v.support, u i * v j * (-Real.cos (Real.pi / M i j)) := by
    unfold F16.CoxeterMatrix.geometricForm
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [key]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have hiK : i ∈ K := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hi) (hu i h)
  have hjK : j ∉ K := by
    intro h
    exact (Finsupp.mem_support_iff.1 hj) (hv j h)
  rw [hK i j hiK hjK]
  have : (Real.pi / ((2 : ℕ) : ℝ)) = Real.pi / 2 := by norm_num
  simp [Real.cos_pi_div_two]

/-- A simple reflection keeps the vectors supported in a closed `K` supported in `K`. -/
theorem supp_simple (cs : CoxeterSystem M W) {K : Set B} (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2)
    (k : B) {v : B →₀ ℝ} (hv : ∀ j, j ∉ K → v j = 0) :
    ∀ j, j ∉ K → (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) v) j = 0 := by
  intro j hj
  rw [F16.Glue.geometricRepresentation_simple_apply cs k v, Finsupp.coe_sub, Pi.sub_apply, hv j hj,
    Finsupp.smul_apply]
  by_cases hkK : k ∈ K
  · have : (simpleRoot k : B →₀ ℝ) j = 0 := by
      have hne : k ≠ j := fun h => hj (h ▸ hkK)
      simp [simpleRoot, hne]
    rw [this]; simp
  · have h0 : F16.CoxeterMatrix.geometricForm M (simpleRoot k) v = 0 := by
      refine form_eq_zero_of_supp (K := Kᶜ) (cl_compl hK) ?_ ?_
      · intro l hl
        have hlk : k ≠ l := by
          intro h; subst h; exact hl hkK
        simp [simpleRoot, hlk]
      · intro l hl
        exact hv l hl
    rw [h0]; simp

/-- Every group element keeps the vectors supported in a closed `K` supported in `K`. -/
theorem supp_sigma (cs : CoxeterSystem M W) {K : Set B} (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2)
    (w : W) {v : B →₀ ℝ} (hv : ∀ j, j ∉ K → v j = 0) :
    ∀ j, j ∉ K → (F16.CoxeterSystem.geometricRepresentation cs w v) j = 0 := by
  induction w using CoxeterSystem.simple_induction_left cs with
  | one =>
    rw [F16.Glue.geometricRepresentation_one_apply]; exact hv
  | mul_simple_left w k ih =>
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact supp_simple cs hK k ih

/-- An almost positive root lies in `K` or in its complement (`K` closed). -/
theorem aPos_supp [Fintype B] [Finite W] (cs : CoxeterSystem M W) {K : Set B}
    (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (∀ j, j ∉ K → a j = 0) ∨ (∀ j, j ∈ K → a j = 0) := by
  have hroot : ∃ (w : W) (i : B), a = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∨
      a = -F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
    rcases (F16.mem_aPos cs a).1 ha with h | ⟨i, rfl⟩
    · obtain ⟨w, i, hw⟩ := h.1
      exact ⟨w, i, Or.inl hw.symm⟩
    · exact ⟨1, i, Or.inr (by rw [F16.Glue.geometricRepresentation_one_apply])⟩
  obtain ⟨w, i, h | h⟩ := hroot
  · by_cases hi : i ∈ K
    · left
      have := supp_sigma cs hK w (v := simpleRoot i) (fun j hj => by
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [simpleRoot, hne])
      rw [h]; exact this
    · right
      have := supp_sigma cs (cl_compl hK) w (v := simpleRoot i) (fun j hj => by
        have hj' : j ∈ K := by simpa using hj
        have hne : i ≠ j := fun h => hi (h ▸ hj')
        simp [simpleRoot, hne])
      rw [h]; intro j hj; exact this j (by simpa using hj)
  · by_cases hi : i ∈ K
    · left
      have := supp_sigma cs hK w (v := simpleRoot i) (fun j hj => by
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [simpleRoot, hne])
      rw [h]; intro j hj; simp [this j hj]
    · right
      have := supp_sigma cs (cl_compl hK) w (v := simpleRoot i) (fun j hj => by
        have hj' : j ∈ K := by simpa using hj
        have hne : i ≠ j := fun h => hi (h ▸ hj')
        simp [simpleRoot, hne])
      rw [h]; intro j hj; simp [this j (by simpa using hj)]

/-- Injective endomorphisms of a space of supported vectors are surjective. -/
theorem restrict_surj {B : Type} [Fintype B] (K : Set B) (d : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hU : ∀ y ∈ Finsupp.supported ℝ ℝ K, d y ∈ Finsupp.supported ℝ ℝ K)
    (hinj : Function.Injective d) :
    ∀ a ∈ Finsupp.supported ℝ ℝ K, ∃ y ∈ Finsupp.supported ℝ ℝ K, d y = a := by
  have hle : (Finsupp.supported ℝ ℝ K).map d ≤ Finsupp.supported ℝ ℝ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact hU y hy
  have hfr : Module.finrank ℝ ↥((Finsupp.supported ℝ ℝ K).map d) = Module.finrank ℝ ↥(Finsupp.supported ℝ ℝ K) :=
    (Submodule.equivMapOfInjective d hinj (Finsupp.supported ℝ ℝ K)).finrank_eq.symm
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfr
  intro a ha
  rw [← heq] at ha
  obtain ⟨y, hy, hya⟩ := ha
  exact ⟨y, hy, hya⟩

/-- `x_a` is supported in `K` when `a` is (`K` closed): `1 - σ(c)` is injective on the finite-dimensional
space of vectors supported in `K`, which `σ(c)` preserves. -/
theorem xv_supp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {K : Set B}
    (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2) {a : B →₀ ℝ} (ha : ∀ j, j ∉ K → a j = 0) :
    ∀ j, j ∉ K → xv χ a j = 0 := by
  classical
  let U : Submodule ℝ (B →₀ ℝ) := Finsupp.supported ℝ ℝ K
  let c : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  let d : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - c
  have hmem : ∀ v, v ∈ U ↔ ∀ j, j ∉ K → v j = 0 := fun v => Finsupp.mem_supported' ℝ v
  have hU : ∀ y ∈ U, d y ∈ U := by
    intro y hy
    rw [hmem] at hy ⊢
    intro j hj
    show d y j = 0
    rw [LinearMap.sub_apply, LinearMap.id_apply, Finsupp.coe_sub, Pi.sub_apply, hy j hj]
    rw [show c y j = 0 from supp_sigma cs hK _ hy j hj]; simp
  have hinj : Function.Injective d := (F16.one_sub_cox_bijective cs χ).1.1
  obtain ⟨y, hyU, hy⟩ := restrict_surj K d hU hinj a ((hmem a).2 ha)
  have h1 : y - c y = a := by
    rw [← hy]
    show y - c y = d y
    show y - c y = (LinearMap.id - c : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) y
    rw [LinearMap.sub_apply, LinearMap.id_apply]
  have h2 : xv χ a = y := (F48.XApi.xv_eq_iff cs χ a y).2 h1
  rw [h2]
  exact (hmem _).1 hyU

end Supp

end StabAux

end F60
