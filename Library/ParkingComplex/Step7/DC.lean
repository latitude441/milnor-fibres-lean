/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step7.Bridge
public import Library.MilnorBase.CoxeterGroups.ParabolicCosets
public import Library.MilnorBase.CoxeterGroups.ExchangeCondition

@[expose] public section

/-!
# Minimal coset representatives and the lemma of Deodhar

HAND PROOF. (1) An element is of least length in `W_J u` exactly when it has no left descent in `J`, and of least length in `u W_K` exactly when it
has no right descent in `K`. (2) `deodhar`: let `e` be of least length in `e W_K` and `s` a simple reflection. Then `s e` is of least length in its
coset, or `s e = e s_t` for some `t ∈ K`. If `s e` is not of least length, some `t ∈ K` has `ℓ(s e s_t) < ℓ(s e)`, but `ℓ(e s_t) > ℓ(e)`. So `ℓ(s e) =
ℓ(e) + 1`, and `s e` has a reduced word that starts with `s`. By the exchange condition `s e s_t` comes from this word by the removal of one letter.
If the letter is `s`, then `s e s_t = e`, that is, `s e = e s_t`. If not, `e s_t` has a word with fewer letters than `e`, a contradiction. (3) Each
`x` is `a x'` with `a ∈ W_J`, `x'` of least length in `W_J x`, and the lengths add up; this is from an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F7.DC

open DoubleCoset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem isMinRepLeft_iff (cs : CoxeterSystem M W) (J : Set B) (u : W) :
    IsMinRepLeft cs J u ↔ ∀ i ∈ J, ¬ cs.IsLeftDescent u i := by
  rw [F7.Bridge.isMinRepLeft_iff_inv, F7.Bridge.isMinRep_iff_port,
    F2.CoxParabolic.isMinimalCosetRep_iff]
  constructor
  · intro h i hi hd
    apply h i hi
    rw [← cs.isLeftDescent_inv_iff, inv_inv]
    exact hd
  · intro h i hi hd
    apply h i hi
    rw [← inv_inv u, cs.isLeftDescent_inv_iff]
    exact hd

theorem isMinRep_iff (cs : CoxeterSystem M W) (K : Set B) (u : W) :
    IsMinRep cs K u ↔ ∀ i ∈ K, ¬ cs.IsRightDescent u i :=
  F2.CoxParabolic.isMinimalCosetRep_iff cs

/-- Internal: DEODHAR'S LEMMA (Geck-Pfeiffer Lemma 2.1.2): if `e` is minimal in `e W_K` and `s` is
simple, then `s e` is minimal in `s e W_K`, or `s e = e s_t` for some `t ∈ K`. -/
theorem deodhar (cs : CoxeterSystem M W) (K : Set B) (e : W) (he : IsMinRep cs K e) (i : B) :
    IsMinRep cs K (cs.simple i * e) ∨ ∃ t ∈ K, cs.simple i * e = e * cs.simple t := by
  by_cases hmin : IsMinRep cs K (cs.simple i * e)
  · exact Or.inl hmin
  right
  rw [isMinRep_iff] at hmin he
  push Not at hmin
  obtain ⟨t, htK, htd⟩ := hmin
  have het : ¬ cs.IsRightDescent e t := he t htK
  rw [cs.not_isRightDescent_iff] at het
  have hset : cs.length (cs.simple i * e * cs.simple t) + 1 = cs.length (cs.simple i * e) :=
    cs.isRightDescent_iff.mp htd
  have hle : cs.length (e * cs.simple t) ≤ cs.length (cs.simple i * e * cs.simple t) + 1 := by
    have h1 : e * cs.simple t = cs.simple i * (cs.simple i * e * cs.simple t) := by
      rw [mul_assoc, cs.simple_mul_simple_cancel_left]
    rw [h1]
    calc cs.length (cs.simple i * (cs.simple i * e * cs.simple t))
        ≤ cs.length (cs.simple i) + cs.length (cs.simple i * e * cs.simple t) := cs.length_mul_le _ _
      _ = cs.length (cs.simple i * e * cs.simple t) + 1 := by rw [cs.length_simple]; ring
  rcases cs.length_simple_mul e i with hup | hdown
  ·
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced e
    have hred : cs.IsReduced (i :: ω) := by
      show cs.length (cs.wordProd (i :: ω)) = (i :: ω).length
      rw [cs.wordProd_cons, hup, hω.eq, List.length_cons]
    have hd : cs.IsRightDescent (cs.wordProd (i :: ω)) t := by
      rw [cs.wordProd_cons]; exact htd
    obtain ⟨j, hj, hje, -⟩ := F2.CoxParabolic.exchangeCondition_right cs hred hd
    rw [cs.wordProd_cons] at hje
    cases j with
    | zero =>
      rw [List.eraseIdx_cons_zero] at hje
      refine ⟨t, htK, ?_⟩
      rw [← cs.simple_mul_simple_cancel_right (w := cs.simple i * cs.wordProd ω) t, hje]
    | succ j' =>
      exfalso
      rw [List.eraseIdx_cons_succ, cs.wordProd_cons] at hje
      have hj' : j' < ω.length := by simp only [List.length_cons] at hj; omega
      have h2 : cs.wordProd ω * cs.simple t = cs.wordProd (ω.eraseIdx j') := by
        have h3 := congrArg (fun w => cs.simple i * w) hje
        simp only [← mul_assoc, cs.simple_mul_simple_self, one_mul] at h3
        exact h3
      have h4 : cs.length (cs.wordProd (ω.eraseIdx j')) ≤ ω.length - 1 := by
        have := cs.length_wordProd_le (ω.eraseIdx j')
        rw [List.length_eraseIdx_of_lt hj'] at this
        exact this
      rw [← h2] at h4
      rw [hω.eq] at het
      omega
  ·
    exfalso
    omega

theorem exists_mul_minRepLeft' (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    ∃ a ∈ parabolic cs J, ∃ x' : W, x = a * x' ∧ IsMinRepLeft cs J x' ∧
      cs.length x = cs.length a + cs.length x' := by
  obtain ⟨⟨a, x'⟩, ⟨ha, hx', hx⟩, -⟩ := F2.CoxParabolic.existsUnique_mem_parabolic_mul cs J x
  refine ⟨a, ha, x', hx, (isMinRepLeft_iff cs J x').mpr hx', ?_⟩
  rw [hx]
  exact F2.CoxParabolic.length_mul_of_forall_not_isLeftDescent cs ha hx'

end F7.DC
