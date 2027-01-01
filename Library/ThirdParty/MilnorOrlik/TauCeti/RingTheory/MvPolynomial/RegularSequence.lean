/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/MvPolynomial/RegularSequence.lean.
module

public import Mathlib

@[expose] public section

section

namespace MvPolynomial

open RingTheory.Sequence

variable {R σ : Type*} [CommRing R]

/-- A variable outside a set of variables is regular modulo the ideal they generate. -/
theorem isSMulRegular_quotient_span_X_image (s : Set σ) {i : σ} (hi : i ∉ s) :
    IsSMulRegular (MvPolynomial σ R ⧸ Ideal.span ((X : σ → MvPolynomial σ R) '' s))
      (X i : MvPolynomial σ R) := by
  classical
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  rw [span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at hp ⊢
  simp only [map_mul, aeval_X, Set.mem_compl_iff, hi, not_false_eq_true, ↓reduceIte,
    smul_eq_mul] at hp
  exact isRegular_X.left.mul_left_eq_zero_iff.mp hp

/-- Distinct polynomial variables form a weakly regular sequence, without a
nontriviality hypothesis on the coefficient ring. -/
theorem isWeaklyRegular_map_X (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ R) (l.map (X (R := R))) := by
  constructor
  intro j hj
  have hj' : j < l.length := by simpa using hj
  have hnot : l[j] ∉ l.take j := by
    have h := hl.take (i := j + 1)
    rw [List.take_succ_eq_append_getElem hj', List.pairwise_append] at h
    exact fun hm ↦ h.2.2 _ hm _ (by simp) rfl
  have hI : Ideal.ofList ((l.map (X : σ → MvPolynomial σ R)).take j) =
      Ideal.span (X '' {i | i ∈ l.take j}) := by
    rw [Ideal.ofList, ← List.map_take]
    congr 1
    ext p
    simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  rw [hI, Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_map]
  exact isSMulRegular_quotient_span_X_image (R := R) {i | i ∈ l.take j} hnot

end MvPolynomial
