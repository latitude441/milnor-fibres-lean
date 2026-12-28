/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Library.ThirdParty.LinearAlgebra.AffineSpace.Centroid

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Analysis/Normed/Affine/Centroid.lean). -/

public section

open Finset Metric

namespace Finset

variable {ι : Type*} {s t : Finset ι}

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P]
  [NormedAddTorsor V P] {p : ι → P}

/-- Distance to the centroid is at most the average distance to the points. -/
theorem dist_centroid_le_sum_dist (hs : s.Nonempty) (q : P) :
    dist (s.centroid ℝ p) q ≤ (#s : ℝ)⁻¹ * ∑ i ∈ s, dist (p i) q := by
  rw [dist_eq_norm_vsub V, centroid_vsub_eq_smul_sum_vsub ℝ hs, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (norm_sum_le _ _).trans_eq (by simp [dist_eq_norm_vsub V])

/-- The centroid of a nonempty family of points lies in every closed ball containing all of
them. -/
theorem dist_centroid_le (hs : s.Nonempty) {q : P} {r : ℝ} (h : ∀ i ∈ s, dist (p i) q ≤ r) :
    dist (s.centroid ℝ p) q ≤ r := by
  refine (dist_centroid_le_sum_dist hs q).trans ?_
  rw [inv_mul_le_iff₀ (by simpa using hs.card_pos)]
  simpa using sum_le_card_nsmul s _ r h

/-- If the distances from points outside a nonempty subfamily to points inside it are at most `d`,
the centroids are at distance at most `(1 - #t / #s) * d`. In particular, the bound is zero when
the two index sets agree. -/
theorem dist_centroid_centroid_le_of_subset [DecidableEq ι] {d : ℝ}
    (hd : ∀ i ∈ s \ t, ∀ j ∈ t, dist (p i) (p j) ≤ d) (hts : t ⊆ s) (ht : t.Nonempty) :
    dist (t.centroid ℝ p) (s.centroid ℝ p) ≤ (1 - (#t : ℝ) / #s) * d := by
  have hs := ht.mono hts
  have hcard : (#s : ℝ) ≠ 0 := by simpa using hs.ne_empty
  have htzero : ∑ i ∈ t, (p i -ᵥ t.centroid ℝ p) = 0 := by
    simpa [eq_comm (a := (0 : V)), ht.ne_empty] using
      centroid_vsub_eq_smul_sum_vsub ℝ (p := p) ht (t.centroid ℝ p)
  calc
    dist (t.centroid ℝ p) (s.centroid ℝ p)
        = ‖(#s : ℝ)⁻¹ • ∑ i ∈ s \ t, (p i -ᵥ t.centroid ℝ p)‖ := by
      rw [dist_comm, dist_eq_norm_vsub V, centroid_vsub_eq_smul_sum_vsub ℝ hs, ← sum_sdiff hts,
        htzero, add_zero]
    _ ≤ (#s : ℝ)⁻¹ * (#(s \ t) * d) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      have hle (i) (hi : i ∈ s \ t) : ‖p i -ᵥ t.centroid ℝ p‖ ≤ d := by
        rw [← dist_eq_norm_vsub V, dist_comm]
        exact dist_centroid_le ht fun j hj => by simpa [dist_comm] using hd i hi j hj
      simpa using norm_sum_le_of_le _ hle
    _ = (1 - (#t : ℝ) / #s) * d := by
      rw [card_sdiff_of_subset hts, Nat.cast_sub (card_le_card hts)]
      field_simp

end Finset
