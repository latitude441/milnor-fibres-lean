/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Library.ThirdParty.Algebra.Category.ModuleCat.Finrank
public import Library.ThirdParty.Algebra.Homology.ShortComplex.ModuleCat

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/EulerCharacteristic/ChainComplex.lean). -/

public section

open CategoryTheory Limits Module

universe u v

namespace ChainComplex

variable {k : Type u} [DivisionRing k] (K : ChainComplex (ModuleCat.{v} k) ℕ)

/-- In degree `0`, every element is a cycle, so `dim K₀ = dim H₀(K) + dim im (K₁ ⟶ K₀)`. -/
theorem finrank_X_zero [Module.Finite k (K.X 0)] :
    finrank k (K.X 0) = finrank k (K.homology 0) + finrank k (LinearMap.range (K.d 1 0).hom) := by
  have : Module.Finite k (K.sc' 1 0 0).X₂ := ‹Module.Finite k (K.X 0)›
  have h : finrank k (K.sc' 1 0 0).homology + finrank k (LinearMap.range (K.d 1 0).hom) =
      finrank k (LinearMap.ker (K.d 0 0).hom) :=
    (K.sc' 1 0 0).finrank_homology_add_finrank_range_f
  have e : K.homology 0 ≅ (K.sc' 1 0 0).homology :=
    ShortComplex.homologyMapIso (K.isoSc' 1 0 0 (by simp) (by simp))
  rw [K.shape 0 0 (by simp), ModuleCat.hom_zero, LinearMap.ker_zero, finrank_top,
    ← e.toLinearEquiv.finrank_eq] at h
  exact h.symm

/-- In degree `n + 1`, rank--nullity for `Kₙ₊₁ ⟶ Kₙ` gives
`dim Kₙ₊₁ = dim Hₙ₊₁(K) + dim im (Kₙ₊₂ ⟶ Kₙ₊₁) + dim im (Kₙ₊₁ ⟶ Kₙ)`. -/
theorem finrank_X_succ (n : ℕ) [Module.Finite k (K.X (n + 1))] :
    finrank k (K.X (n + 1)) = finrank k (K.homology (n + 1)) +
      finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
        finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  have : Module.Finite k (K.sc' (n + 2) (n + 1) n).X₂ := ‹Module.Finite k (K.X (n + 1))›
  have h : finrank k (K.sc' (n + 2) (n + 1) n).homology +
      finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) =
        finrank k (LinearMap.ker (K.d (n + 1) n).hom) :=
    (K.sc' (n + 2) (n + 1) n).finrank_homology_add_finrank_range_f
  have e : K.homology (n + 1) ≅ (K.sc' (n + 2) (n + 1) n).homology :=
    ShortComplex.homologyMapIso (K.isoSc' (n + 2) (n + 1) n (by simp) (by simp))
  rw [← e.toLinearEquiv.finrank_eq] at h
  rw [← LinearMap.finrank_range_add_finrank_ker (K.d (n + 1) n).hom, ← h]
  ring

/-- If the terms of `K` through degree `n` are finite-dimensional, the alternating sums up to
degree `n` of the dimensions of the terms and of the homology of `K` differ by the dimension of
the boundaries `im (Kₙ₊₁ ⟶ Kₙ)` in degree `n`, with sign `(-1)ⁿ`. -/
theorem sum_range_finrank_X_eq_sum_range_finrank_homology_add (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.X i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.homology i) +
        (-1 : ℤ) ^ n * finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  induction n with
  | zero =>
    let _ := hfinite 0 le_rfl
    simp [K.finrank_X_zero]
  | succ n ih =>
    let _ := hfinite (n + 1) le_rfl
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hfinite i (hi.trans n.le_succ)),
      Finset.sum_range_succ _ (n + 1), K.finrank_X_succ n]
    push_cast
    ring

/-- **Euler--Poincaré for a chain complex of vector spaces indexed by `ℕ`.**  If the terms of
`K` through degree `n` are finite-dimensional and the differential `Kₙ₊₁ ⟶ Kₙ` vanishes, then
the alternating sums up to degree `n` of the dimensions of the terms and of the homology of `K`
agree. -/
theorem sum_range_finrank_X_eq_sum_range_finrank_homology {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) (hn : K.d (n + 1) n = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.X i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.homology i) := by
  rw [K.sum_range_finrank_X_eq_sum_range_finrank_homology_add n hfinite, hn, ModuleCat.hom_zero,
    LinearMap.range_zero, finrank_bot]
  simp

/-- **Euler--Poincaré for a bounded chain complex of vector spaces.**  For a chain complex of
finite-dimensional vector spaces indexed by `ℕ` whose terms vanish in all large degrees, Mathlib's
Euler characteristic of the terms equals that of the homology. -/
theorem eulerChar_eq_homologyEulerChar [∀ n, Module.Finite k (K.X n)]
    (hK : ∀ᶠ n in Filter.atTop, IsZero (K.X n)) :
    K.eulerChar = K.homologyEulerChar := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hK
  have hX : ∀ i ∉ Finset.range (n + 1), IsZero (K.X i) := fun i hi ↦
    hn i (by simp at hi; omega)
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset K (Finset.range (n + 1))
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦
        ModuleCat.finrank_eq_zero_of_isZero (hX i hi)),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset K
      (Finset.range (n + 1))
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦
        ModuleCat.finrank_eq_zero_of_isZero
          (((K.exactAt_iff i).2 (ShortComplex.exact_of_isZero_X₂ _ (hX i hi))).isZero_homology))]
  simpa using K.sum_range_finrank_X_eq_sum_range_finrank_homology
    (fun _ _ ↦ inferInstance) ((hX (n + 1) (by simp)).eq_of_src _ 0)

end ChainComplex
