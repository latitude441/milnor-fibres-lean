/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorTools.NoncommProdEqProdToList

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Two orders of the same simple reflections give conjugate products

HAND PROOF. (1) `commuting_leaf`: in each nonempty set `s` of nodes there is a node that fails to commute with at most one other node of `s`. The form of the
sum of the simple roots of `s` with itself is positive, so for some `i` in `s` the row sum `∑_j (α_i, α_j)` is positive. The diagonal term is `1`, all other
terms are at most `0`, and the term of a node that does not commute with `i` is at most `-1/2`. Two such nodes would make the row sum at most `0`. (2)
`move_leaf_to_back`: in a word of distinct letters such a letter can be moved to the end by commutations and one cyclic rotation, and both operations keep the
conjugacy class of the product. (3) `distinct_words_conjugate`: induction on the number of letters. Move the same leaf to the end of both words, and compare the
words that remain.

FIDELITY. Support file. It states no printed result of the paper.
-/

namespace HXP2L7WAux

open F1 F16 PRINTBR HXPRINTBR

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem commuting_leaf [Finite W] (s : Finset B) (hs : s.Nonempty) :
    ∃ i ∈ s, Set.Subsingleton {j | j ∈ s ∧ ¬ Commute (cs.simple i) (cs.simple j)} := by
  classical
  let A (i j : B) := F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j)
  have hentry {i j : B} (hij : i ≠ j) :
      A i j ≤ 0 ∧ (¬ Commute (cs.simple i) (cs.simple j) → A i j ≤ -(1 / 2)) := by
    have h2 : 2 ≤ M i j := by
      have h0 := F16.Glue.coxeterMatrix_ne_zero cs i j
      have h1 := M.off_diagonal i j hij
      omega
    have hcos (n : ℝ) (hn : 1 ≤ n) (hnM : n ≤ (M i j : ℝ)) :
        Real.cos (Real.pi / n) ≤ Real.cos (Real.pi / (M i j : ℝ)) := by
      have hn0 : 0 < n := by linarith
      exact Real.cos_le_cos_of_nonneg_of_le_pi
        (div_nonneg Real.pi_pos.le (hn0.trans_le hnM).le)
        (div_le_self Real.pi_pos.le hn)
        (div_le_div_of_nonneg_left Real.pi_pos.le hn0 hnM)
    dsimp only [A]
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    constructor
    · have h := hcos 2 (by norm_num) (by exact_mod_cast h2)
      rw [Real.cos_pi_div_two] at h
      exact neg_nonpos.mpr h
    · intro hn
      have hne : M i j ≠ 2 := by
        intro he
        apply hn
        have h := cs.simple_mul_simple_pow i j
        rw [he, pow_two] at h
        change cs.simple i * cs.simple j = cs.simple j * cs.simple i
        simpa only [mul_inv_rev, cs.inv_simple] using eq_inv_of_mul_eq_one_right h
      have h3 : 3 ≤ M i j := by omega
      have h := hcos 3 (by norm_num) (by exact_mod_cast h3)
      rw [Real.cos_pi_div_three] at h
      exact neg_le_neg h
  let z : B →₀ ℝ := ∑ i ∈ s, F16.simpleRoot i
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    have hzi : z i = 1 := by
      simp [z, Finset.sum_apply', F16.simpleRoot, Finsupp.single_apply, hi]
    intro hzero
    simp [hzero] at hzi
  have hsum : 0 < ∑ i ∈ s, ∑ j ∈ s, A i j := by
    rw [Finset.sum_comm]
    simpa only [z, A, map_sum, LinearMap.sum_apply] using F16.Glue.geometricForm_pos cs z hz
  obtain ⟨i, hi, hrow⟩ : ∃ i ∈ s, 0 < ∑ j ∈ s, A i j := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos h)) hsum
  refine ⟨i, hi, ?_⟩
  intro j hj k hk
  by_contra hjk
  have hij : i ≠ j := by
    rintro rfl
    exact hj.2 (Commute.refl _)
  have hik : i ≠ k := by
    rintro rfl
    exact hk.2 (Commute.refl _)
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj.1⟩
  have hk' : k ∈ (s.erase i).erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨hik.symm, hk.1⟩⟩
  have hrest : ∑ b ∈ ((s.erase i).erase j).erase k, A i b ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    have hbi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
    exact (hentry hbi.symm).1
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj',
    ← Finset.sum_erase_add _ _ hk'] at hrow
  have hdiag : A i i = 1 := F16.Glue.geometricForm_simpleRoot_self i
  linarith [(hentry hij).2 hj.2, (hentry hik).2 hk.2]

private theorem move_leaf_to_back {A : Type*} [DecidableEq B] (C : B → B → Prop)
    (f : List B → A) {s : Finset B}
    (swap : ∀ (p q : List B) (a b : B), C a b →
      f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
    (rotate : ∀ p q : List B, (p ++ q).Nodup → (∀ b ∈ p ++ q, b ∈ s) →
      f (p ++ q) = f (q ++ p))
    {a : B} (ha : a ∈ s) (hleaf : Set.Subsingleton {b | b ∈ s ∧ ¬ C a b})
    (p q : List B) (hnd : (p ++ q).Nodup) (hsub : ∀ b ∈ p ++ q, b ∈ s.erase a) :
    f (p ++ a :: q) = f ((p ++ q) ++ [a]) := by
  have slide (l : List B) (hl : ∀ b ∈ l, C a b) (pre post : List B) :
      f (pre ++ [a] ++ l ++ post) = f (pre ++ l ++ [a] ++ post) := by
    induction l generalizing pre with
    | nil => simp
    | cons b l ih =>
      calc
        f (pre ++ [a] ++ (b :: l) ++ post) = f (pre ++ [b] ++ [a] ++ l ++ post) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            swap pre (l ++ post) a b (hl b List.mem_cons_self)
        _ = f (pre ++ (b :: l) ++ [a] ++ post) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (pre ++ [b])
  classical
  by_cases hq : ∀ b ∈ q, C a b
  · simpa only [List.append_assoc, List.singleton_append, List.append_nil] using
      slide q hq p []
  · push Not at hq
    obtain ⟨c, hcq, hcn⟩ := hq
    have hp : ∀ b ∈ p, C a b := by
      intro b hbp
      by_contra hbn
      have hbs := Finset.mem_of_mem_erase (hsub b (List.mem_append_left q hbp))
      have hcs := Finset.mem_of_mem_erase (hsub c (List.mem_append_right p hcq))
      exact (List.nodup_append.mp hnd).2.2 b hbp c hcq (hleaf ⟨hbs, hbn⟩ ⟨hcs, hcn⟩)
    have han : a ∉ p ++ q := fun h => Finset.ne_of_mem_erase (hsub a h) rfl
    have hsub' : ∀ b ∈ [a] ++ (p ++ q), b ∈ s := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact Finset.mem_of_mem_erase (hsub b hb)
    calc
      f (p ++ a :: q) = f ([a] ++ (p ++ q)) := by
        simpa only [List.nil_append, List.append_assoc, List.singleton_append, List.cons_append] using
          (slide p hp [] q).symm
      _ = f ((p ++ q) ++ [a]) :=
        rotate [a] (p ++ q) (List.nodup_cons.mpr ⟨han, hnd⟩) hsub'

/-- Two orders of a common support give conjugate products of simple reflections. -/
private theorem distinct_words_conjugate [Finite W] {l m : List B} {J : Set B}
    (hl : l.Nodup) (hm : m.Nodup) (hlJ : ∀ i, i ∈ l ↔ i ∈ J) (hmJ : ∀ i, i ∈ m ↔ i ∈ J) :
    IsConj (cs.wordProd l) (cs.wordProd m) := by
  classical
  let C (i j : B) := Commute (cs.simple i) (cs.simple j)
  let F (l : List B) := ConjClasses.mk (cs.wordProd l)
  have compare (s : Finset B) :
      ∀ (f : List B → ConjClasses W)
        (_ : ∀ (p q : List B) (a b : B), C a b →
          f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
        (_ : ∀ p q : List B, (p ++ q).Nodup → (∀ b ∈ p ++ q, b ∈ s) →
          f (p ++ q) = f (q ++ p))
        (r t : List B), r.Nodup → t.Nodup →
        (∀ b, b ∈ r ↔ b ∈ s) → (∀ b, b ∈ t ↔ b ∈ s) → f r = f t := by
    refine Finset.strongInductionOn s ?_
    intro s ih f swap rotate r t hr ht hrS htS
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hleaf⟩ := commuting_leaf cs s hs
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hrS a).mpr ha)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem ((htS a).mpr ha)
      have erase (x y : List B) (hn : (x ++ a :: y).Nodup)
          (hxy : ∀ b, b ∈ x ++ a :: y ↔ b ∈ s) :
          (x ++ y).Nodup ∧ (∀ b, b ∈ x ++ y ↔ b ∈ s.erase a) := by
        have hp : List.Perm (x ++ a :: y) (a :: (x ++ y)) := List.perm_middle
        obtain ⟨han, hn'⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hn)
        refine ⟨hn', fun b => ?_⟩
        have hh : b = a ∨ b ∈ x ++ y ↔ b ∈ s :=
          List.mem_cons.symm.trans (hp.mem_iff.symm.trans (hxy b))
        exact ⟨fun hb => Finset.mem_erase.mpr ⟨fun he => han (he ▸ hb), hh.mp (Or.inr hb)⟩,
          fun hb => (hh.mpr (Finset.mem_of_mem_erase hb)).resolve_left (Finset.ne_of_mem_erase hb)⟩
      obtain ⟨hr', hsr⟩ := erase p q hr hrS
      obtain ⟨ht', hst⟩ := erase u v ht htS
      have swap' (x y : List B) (b c : B) (hc : C b c) :
          f ((x ++ [b, c] ++ y) ++ [a]) = f ((x ++ [c, b] ++ y) ++ [a]) := by
        simpa only [List.append_assoc] using swap x (y ++ [a]) b c hc
      have rotate' (x y : List B) (hn : (x ++ y).Nodup) (hsub : ∀ b ∈ x ++ y, b ∈ s.erase a) :
          f ((x ++ y) ++ [a]) = f ((y ++ x) ++ [a]) := by
        have han : a ∉ x ++ y := fun h => Finset.ne_of_mem_erase (hsub a h) rfl
        have hn' : (x ++ (y ++ [a])).Nodup := by
          rw [← List.append_assoc]
          exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨han, hn⟩)
        have hsub' : ∀ b ∈ x ++ (y ++ [a]), b ∈ s := by
          intro b hb
          rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact Finset.mem_of_mem_erase (hsub b hb)
          · exact ha
        calc
          f ((x ++ y) ++ [a]) = f ((y ++ [a]) ++ x) := by
            simpa only [List.append_assoc] using rotate x (y ++ [a]) hn' hsub'
          _ = f ((y ++ x) ++ [a]) := by
            simpa only [List.append_assoc, List.singleton_append] using
              move_leaf_to_back C f swap rotate ha hleaf y x (List.nodup_append_comm.mp hn)
                (fun b hb => hsub b (List.perm_append_comm.mem_iff.mp hb))
      calc
        f (p ++ a :: q) = f ((p ++ q) ++ [a]) :=
          move_leaf_to_back C f swap rotate ha hleaf p q hr' (fun b hb => (hsr b).mp hb)
        _ = f ((u ++ v) ++ [a]) := ih (s.erase a) (Finset.erase_ssubset ha)
          (fun x => f (x ++ [a])) swap' rotate' (p ++ q) (u ++ v) hr' ht' hsr hst
        _ = f (u ++ a :: v) :=
          (move_leaf_to_back C f swap rotate ha hleaf u v ht' (fun b hb => (hst b).mp hb)).symm
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      have hn : ∀ r : List B, (∀ b, b ∈ r ↔ b ∈ s) → r = [] := by
        intro r hr
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        have hbs := (hr b).mp hb
        simp [he] at hbs
      rw [hn r hrS, hn t htS]
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  refine compare l.toFinset F ?_ ?_ l m hl hm (fun _ => List.mem_toFinset.symm)
    (fun i => (hmJ i).trans ((hlJ i).symm.trans List.mem_toFinset.symm))
  · intro p q i j hij
    have he : cs.wordProd [i, j] = cs.wordProd [j, i] := by
      simpa only [cs.wordProd_cons, cs.wordProd_nil, mul_one] using hij.eq
    simp only [F, cs.wordProd_append, he]
  · intro p q _ _
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    rw [cs.wordProd_append, cs.wordProd_append]
    refine isConj_iff.mpr ⟨(cs.wordProd p)⁻¹, ?_⟩
    group

end HXP2L7WAux
