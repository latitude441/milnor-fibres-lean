/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.CoxeterGroups.ParabolicCosets

@[expose] public section

/-!
# Simple reflections in a parabolic subgroup, and its longest element

HAND PROOF. (1) An element of `W_J` has a reduced word with letters in `J`. The element `s_i` has length `1`, so if it is in `W_J` it is one letter `s_j` with `j ∈ J`, and `j = i` because the simple reflections are different. (2) Let `η(v, t) ∈ ℤ/2` be `1` if the reflection `t` is a right inversion of `v`, that is
`ℓ(v t) < ℓ(v)`, and `0` if not. It has the cocycle law `η(x v, t) = η(x, v t v⁻¹) + η(v, t)`. So if `v t v⁻¹` is an inversion of `x`, then `t` is an inversion of `x v` if and only if it is not an inversion of `v`. (3) Let `W` be finite and let `x ∈ W_K` have the greatest length in `W_K`. Each reflection `t ∈ W_K` is
an inversion of `x`, because `x t ∈ W_K` and the lengths of `x t` and `x` differ. (4) Let `u ∈ W_K` have each `i ∈ K` as a right descent, and let `v = x⁻¹ u`. If `v ≠ 1`, then `v` has a right descent `i ∈ K`. The reflection `v s_i v⁻¹` is in `W_K`, so it is an inversion of `x`, and by (2) `s_i` is not an inversion of
`x v = u`. This is a contradiction, so `u = x`. By (3) `x` itself has all these descents, so there is exactly one such element.

FIDELITY. This is a support file and it states no printed result. The facts are standard facts on Coxeter groups. The set `K` is any set of nodes; only the statements on the longest element need `W` finite.
-/

namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple

local prefix:100 "π " => cs.wordProd

local prefix:100 "ℓ " => cs.length

/-- If the simple reflections are pairwise distinct, `s i` lies in `W_J` exactly when `i ∈ J`. -/
theorem simple_mem_parabolic_iff (hinj : Function.Injective cs.simple) {J : Set B} {i : B} :
    s i ∈ parabolic cs J ↔ i ∈ J := by
  refine ⟨fun h => ?_, simple_mem_parabolic cs⟩
  obtain ⟨ω, hred, hωJ, hω⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs h
  have hlen : ω.length = 1 := by
    have h1 : ℓ (π ω) = ω.length := hred.eq
    rw [hω, cs.length_simple] at h1
    omega
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hj : s j = s i := by rw [← cs.wordProd_singleton, hω]
  rw [← hinj hj]
  exact hωJ j (by simp)

/-- The reflection parity is `1` exactly at the right inversions. -/
theorem reflectionParity_eq_one_iff [DecidableEq W] (v t : W) :
    reflectionParity cs v t = 1 ↔ cs.IsRightInversion v t :=
  ⟨isRightInversion_of_reflectionParity cs, reflectionParity_of_isRightInversion cs⟩

/-- If `v t v⁻¹` is a right inversion of `x`, then `t` is a right inversion of `x * v` exactly when it is not a
right inversion of `v` (the cocycle `η (x v, t) = η (x, v t v⁻¹) + η (v, t)` with `η (x, v t v⁻¹) = 1`). -/
theorem isRightInversion_mul_iff_not (x v t : W) (h : cs.IsRightInversion x (v * t * v⁻¹)) :
    cs.IsRightInversion (x * v) t ↔ ¬ cs.IsRightInversion v t := by
  classical
  rw [← reflectionParity_eq_one_iff, ← reflectionParity_eq_one_iff, reflectionParity_mul,
    (reflectionParity_eq_one_iff cs _ _).mpr h]
  generalize reflectionParity cs v t = a
  revert a
  decide

/-- In a finite Coxeter group every standard parabolic subgroup has an element of maximal length. -/
theorem exists_maxLength [Finite W] (K : Set B) :
    ∃ x ∈ parabolic cs K, ∀ y ∈ parabolic cs K, ℓ y ≤ ℓ x := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ parabolic cs K)) cs.length
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2,
    fun y hy => hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩

/-- Every reflection of `W_K` is a right inversion of an element of maximal length in `W_K`. -/
theorem isRightInversion_of_maxLength {K : Set B} {x : W} (hx : x ∈ parabolic cs K)
    (hmax : ∀ y ∈ parabolic cs K, ℓ y ≤ ℓ x) {t : W} (ht : cs.IsReflection t)
    (htK : t ∈ parabolic cs K) : cs.IsRightInversion x t :=
  ⟨ht, lt_of_le_of_ne (hmax _ (mul_mem hx htK)) (ht.length_mul_left_ne x)⟩

/-- An element of `W_K` with every `i ∈ K` as a right descent is the element of maximal length. -/
theorem eq_of_maxLength_of_forall_isRightDescent {K : Set B} {x u : W} (hx : x ∈ parabolic cs K)
    (hmax : ∀ y ∈ parabolic cs K, ℓ y ≤ ℓ x) (hu : u ∈ parabolic cs K)
    (hdesc : ∀ i ∈ K, cs.IsRightDescent u i) : u = x := by
  have hvK : x⁻¹ * u ∈ parabolic cs K := mul_mem (inv_mem hx) hu
  have hxv : x * (x⁻¹ * u) = u := mul_inv_cancel_left x u
  by_contra hne
  have hv1 : x⁻¹ * u ≠ 1 := by
    intro h
    apply hne
    rw [← hxv, h, mul_one]
  obtain ⟨i, hiK, hvi⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hvK hv1
  have hconj : cs.IsRightInversion x ((x⁻¹ * u) * s i * (x⁻¹ * u)⁻¹) :=
    isRightInversion_of_maxLength cs hx hmax ((cs.isReflection_simple i).conj (x⁻¹ * u))
      (mul_mem (mul_mem hvK (simple_mem_parabolic cs hiK)) (inv_mem hvK))
  have h1 := (isRightInversion_mul_iff_not cs x (x⁻¹ * u) (s i) hconj).mp
  rw [hxv] at h1
  exact h1 ((cs.isRightInversion_simple_iff_isRightDescent u i).mpr (hdesc i hiK))
    ((cs.isRightInversion_simple_iff_isRightDescent (x⁻¹ * u) i).mpr hvi)

/-- **The longest element of `W_K`**: for finite `W` and any `K : Set B`, exactly one element of `W_K` has every
`i ∈ K` as a right descent. -/
theorem existsUnique_isRightDescent_of_finite [Finite W] (K : Set B) :
    ∃! u : W, u ∈ parabolic cs K ∧ ∀ i ∈ K, ℓ (u * s i) < ℓ u := by
  obtain ⟨x, hx, hmax⟩ := exists_maxLength cs K
  refine ⟨x, ⟨hx, fun i hi => ?_⟩, fun u hu => eq_of_maxLength_of_forall_isRightDescent cs hx hmax hu.1 hu.2⟩
  exact (cs.isRightInversion_simple_iff_isRightDescent x i).mp
    (isRightInversion_of_maxLength cs hx hmax (cs.isReflection_simple i) (simple_mem_parabolic cs hi))

end F2.CoxParabolic
