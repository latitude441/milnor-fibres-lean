/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Main
public import Mathlib.LinearAlgebra.Basis.SMul

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Subwords and dominant vectors

HAND PROOF. Let each prefix of the word U send the next simple root to a nonnegative vector. Let V be a subword of U, and let (ν, α_i) ≥ 0 for all i. Then Vν − Uν has nonnegative coordinates in the simple roots (`subword_from`, `subword_normalized`).
(1) If g α_i ≥ 0 and s_j g α_i ≤ 0, then g α_i = α_j, because s_j changes only the coordinate j and a root on the line of α_j is ±α_j. So g s_i g⁻¹ = s_j (`conjugate_of_sign_change`).
(2) If a word sends a simple root to a negative vector, go through the word to the first change of sign. By (1) one letter can be deleted, and the simple reflection is absorbed (`exchange_on_sign_change`).
(3) For g⁻¹ α_i ≥ 0 and p α_i ≥ 0 the identity p g ν − p s_i g ν = 2 (α_i, g ν) · p α_i shows that this difference is nonnegative (`omitted_step`).
(4) Use induction on the word U = i U'. If V has a representation that starts with i and continues with a subword of U', replace the prefix p by p s_i and use the induction hypothesis. If not, V is a subword of U', and V⁻¹ α_i ≥ 0 by (2). Then Vν − Uν is the sum of the nonnegative difference of (3) and the difference of the induction hypothesis.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

noncomputable section

namespace SubwordCut

open F8 (simpleRoot IsNonneg IsNonpos)

open F8.Bridge

open Module (Basis)

universe u v w

variable {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}

variable (cs : CoxeterSystem M W)

local notation "σ" => F8.CoxeterSystem.geometricRepresentation cs

local notation "β" => F8.CoxeterMatrix.geometricForm M

private theorem pair_nonneg {ν x : I →₀ ℝ}
    (hν : ∀ i, 0 ≤ β ν (simpleRoot i)) (hx : IsNonneg x) : 0 ≤ β ν x := by
  classical
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
  exact mul_nonneg (hx i) (hν i)

/-- A first sign change under a simple reflection puts the root on that simple line. -/
private theorem conjugate_of_sign_change (g : W) (i j : I)
    (hp : IsNonneg (σ g (simpleRoot i)))
    (hn : IsNonpos (σ (cs.simple j * g) (simpleRoot i))) :
    g * cs.simple i * g⁻¹ = cs.simple j := by
  classical
  let x := σ g (simpleRoot i)
  have hx : x ∈ F8.roots cs := ⟨g, i, rfl⟩
  have hline : x = x j • simpleRoot j := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [simpleRoot]
    · have he := hn k
      rw [geometricRepresentation_mul_apply, geometricRepresentation_simple_apply,
        Finsupp.sub_apply, Finsupp.smul_apply, F8.Roots.simpleRoot_apply_ne hk, smul_zero,
        sub_zero] at he
      have hz : x k = 0 := le_antisymm he (hp k)
      simp [hz, Finsupp.smul_apply, F8.Roots.simpleRoot_apply_ne hk]
  have hj : x j = 1 := by
    rcases F8.Roots.eq_one_or_eq_neg_one_of_eq_smul cs hx
        (simpleRoot_mem_roots cs j) hline with h | h
    · exact h
    · have hpos : 0 ≤ x j := hp j
      linarith
  have heq : σ g (simpleRoot i) = σ 1 (simpleRoot j) := by
    change x = _
    rw [geometricRepresentation_one_apply, hline, hj, one_smul]
  simpa using F8.conj_eq_of_root_eq cs heq

/-- Scan a selected suffix until the first sign change, and delete its letter.
The conjugated simple reflection is the original reflection transported to
the beginning of the suffix. -/
private theorem exchange_on_sign_change (i : I) (Q : List I) (g : W)
    (hp : IsNonneg (σ g (simpleRoot i)))
    (hn : IsNonpos (σ ((cs.wordProd Q)⁻¹ * g) (simpleRoot i))) :
    ∃ Q' : List I, Q'.Sublist Q ∧
      cs.wordProd Q' = (g * cs.simple i * g⁻¹) * cs.wordProd Q := by
  induction Q generalizing g with
  | nil =>
      exfalso
      have hm : σ g (simpleRoot i) ∈ F8.roots cs := ⟨g, i, rfl⟩
      exact (F8.root_nonneg_or_nonpos cs _ hm).2 ⟨hp, by simpa using hn⟩
  | cons j Q ih =>
      have hm : σ (cs.simple j * g) (simpleRoot i) ∈ F8.roots cs := ⟨_, i, rfl⟩
      rcases (F8.root_nonneg_or_nonpos cs _ hm).1 with hstay | hchange
      · have hfinal : IsNonpos (σ ((cs.wordProd Q)⁻¹ * (cs.simple j * g)) (simpleRoot i)) := by
          simpa only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, mul_assoc] using hn
        obtain ⟨Q', hsub, heq⟩ := ih (cs.simple j * g) hstay hfinal
        refine ⟨j :: Q', List.Sublist.cons_cons j hsub, ?_⟩
        simp only [cs.wordProd_cons, heq, mul_inv_rev, cs.inv_simple, mul_assoc,
          cs.simple_mul_simple_cancel_left]
      · have heq := conjugate_of_sign_change cs g i j hp hchange
        exact ⟨Q, List.Sublist.cons j (List.Sublist.refl Q),
          by simp [heq, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]⟩

/-- The prefix condition, with the already retained initial product on the left. -/
def PrefixFrom (p : W) (U : List I) : Prop :=
  ∀ P i Q, U = P ++ i :: Q → IsNonneg (σ (p * cs.wordProd P) (simpleRoot i))

private theorem omitted_step (p g : W) (i : I) (ν : I →₀ ℝ)
    (hν : ∀ j, 0 ≤ β ν (simpleRoot j))
    (hp : IsNonneg (σ p (simpleRoot i)))
    (hg : IsNonneg (σ g⁻¹ (simpleRoot i))) :
    IsNonneg (σ (p * g) ν - σ (p * cs.simple i * g) ν) := by
  have hadeq : β (simpleRoot i) (σ g ν) = β ν (σ g⁻¹ (simpleRoot i)) := by
    rw [geometricForm_comm (M := M) (simpleRoot i),
      ← geometricForm_geometricRepresentation cs g ν (σ g⁻¹ (simpleRoot i)),
      geometricRepresentation_apply_inv_apply]
  have hpair : 0 ≤ β (simpleRoot i) (σ g ν) :=
    hadeq.symm ▸ pair_nonneg hν hg
  have hdiff :
      σ (p * g) ν - σ (p * cs.simple i * g) ν =
        (2 * β (simpleRoot i) (σ g ν)) • σ p (simpleRoot i) := by
    rw [mul_assoc, geometricRepresentation_mul_apply cs p g,
      geometricRepresentation_mul_apply cs p (cs.simple i * g),
      geometricRepresentation_mul_apply cs (cs.simple i) g,
      geometricRepresentation_simple_apply, map_sub, map_smul, sub_sub_cancel]
  intro j
  rw [hdiff, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (by norm_num) hpair) (hp j)

/-- Greedily retain a slot whenever the selected element still has a
representation as a subword using that slot. This is lexicographic maximization. -/
theorem subword_from (U V : List I) (p : W) (ν : I →₀ ℝ)
    (hν : ∀ i, 0 ≤ β ν (simpleRoot i))
    (hU : PrefixFrom cs p U) (hV : V.Sublist U) :
    IsNonneg (σ (p * cs.wordProd V) ν - σ (p * cs.wordProd U) ν) := by
  classical
  induction U generalizing p V with
  | nil =>
      have hv : V = [] := List.sublist_nil.mp hV
      subst V
      intro k
      simp
  | cons i U ih =>
      have hp : IsNonneg (σ p (simpleRoot i)) := by
        simpa using hU [] i U rfl
      have htail : PrefixFrom cs (p * cs.simple i) U := by
        intro P j Q he
        have hh : i :: U = (i :: P) ++ j :: Q := by simpa using congrArg (i :: ·) he
        simpa only [cs.wordProd_cons, mul_assoc] using hU (i :: P) j Q hh
      by_cases keep : ∃ Q : List I, Q.Sublist U ∧
          cs.wordProd V = cs.simple i * cs.wordProd Q
      · obtain ⟨Q, hQ, he⟩ := keep
        simpa only [cs.wordProd_cons, he, mul_assoc] using ih Q (p * cs.simple i) htail hQ
      · have hsub : V.Sublist U := by
          cases hV with
          | cons _ h => exact h
          | cons_cons _ h => exact (keep ⟨_, h, cs.wordProd_cons _ _⟩).elim
        have hm : σ (cs.wordProd V)⁻¹ (simpleRoot i) ∈ F8.roots cs := ⟨_, i, rfl⟩
        have hpos : IsNonneg (σ (cs.wordProd V)⁻¹ (simpleRoot i)) := by
          apply (F8.root_nonneg_or_nonpos cs _ hm).1.resolve_right
          intro hneg
          have hi : IsNonneg (σ 1 (simpleRoot i)) := by
            intro k
            rw [geometricRepresentation_one_apply, simpleRoot, Finsupp.single_apply]
            split_ifs <;> norm_num
          obtain ⟨Q, hQ, he⟩ := exchange_on_sign_change cs i V 1 hi (by simpa using hneg)
          have he' : cs.wordProd Q = cs.simple i * cs.wordProd V := by simpa using he
          exact keep ⟨Q, hQ.trans hsub, by simp [he', cs.simple_mul_simple_cancel_left]⟩
        have hfirst := omitted_step cs p (cs.wordProd V) i ν hν hp hpos
        have hlast := ih V (p * cs.simple i) htail hsub
        intro k
        simp only [cs.wordProd_cons, ← mul_assoc, Finsupp.sub_apply] at hfirst hlast ⊢
        exact sub_nonneg.mpr ((sub_nonneg.mp (hlast k)).trans (sub_nonneg.mp (hfirst k)))

/-- Step A in the canonical simple-root coordinates. -/
theorem subword_normalized (U V : List I) (ν : I →₀ ℝ)
    (hU : PrefixFrom cs 1 U) (hV : V.Sublist U)
    (hν : ∀ i, 0 ≤ β ν (simpleRoot i)) :
    IsNonneg (σ (cs.wordProd V) ν - σ (cs.wordProd U) ν) := by
  simpa only [one_mul] using subword_from cs U V 1 ν hν hU hV

end SubwordCut
