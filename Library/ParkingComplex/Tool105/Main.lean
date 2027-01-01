/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic

@[expose] public section

/-!
# A subword of a reduced word is below it in the Bruhat order

HAND PROOF. The Bruhat order is taken here as the transitive closure of the steps `x = y t` with a reflection `t` and `ℓ(x) < ℓ(y)`. `subwordToChain`:
the product of a subword of a reduced word is below the product of the word.
(1) Lifting for one step (`lift_step`): if `x < y` is a step and `s` is simple, then `x s ≤ y` or `x s ≤ y s`. If `x s` is shorter than `x`, the first
case holds. Else `x s = (y s) t'` with the reflection `t' = s t s`; if `x s` is shorter than `y s` this is a step, and in the other case the strong
exchange condition forces `x s = y`. (2) Induction on a chain of steps gives the same for `x ≤ y` (`lift_chain`). (3) Induction on the word, from its
last letter `s`: a subword that does not use the last letter is below the shorter word, which is one step below the full word. If the subword uses it,
apply (2) to the shorter words; both cases are below the full word.

FIDELITY. This is a support file. It states no printed result of the paper. The fact is one half of the subword property of Björner and Brenti,
*Combinatorics of Coxeter Groups*, Theorem 2.2.2, and step (2) is their lifting lemma. The Coxeter group is arbitrary.
-/

namespace HXT105

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section BruhatLib

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (Bjorner-Brenti Def 2.1.1, one step of the Bruhat order): `x = y t` for a reflection `t` with
`ℓ(x) < ℓ(y)`. -/
def bruhatStep (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ x = y * t ∧ cs.length x < cs.length y

/-- the Bruhat order as the reflexive-transitive closure of `bruhatStep` (Bjorner-Brenti's `u ≤ w`). -/
def bruhatT (cs : CoxeterSystem M W) : W → W → Prop :=
  Relation.ReflTransGen (bruhatStep cs)

def SubwordToChain (cs : CoxeterSystem M W) : Prop :=
  ∀ ws ws' : List B, cs.IsReduced ws → ws'.Sublist ws → bruhatT cs (cs.wordProd ws') (cs.wordProd ws)

end BruhatLib

section Lib1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A SIMPLE STEP: a right descent `i` of `w` gives `w s_i <_1 w`.  Hand proof: `t = s_i`
(`CoxeterSystem.isReflection_simple`), `w s_i = w s_i`. -/
theorem bruhatStep_mul_simple (cs : CoxeterSystem M W) {w : W} (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) : bruhatStep cs (w * cs.simple i) w := by
  exact ⟨cs.simple i, cs.isReflection_simple i, rfl, h⟩

theorem lift_step (cs : CoxeterSystem M W) {x y : W} (h : bruhatStep cs x y) (s : B) :
    bruhatT cs (x * cs.simple s) y ∨ bruhatT cs (x * cs.simple s) (y * cs.simple s) := by
  classical
  by_cases heq : x * cs.simple s = y
  · exact Or.inl (heq ▸ Relation.ReflTransGen.refl)
  by_cases hdown : cs.length (x * cs.simple s) < cs.length x
  · exact Or.inl ((Relation.ReflTransGen.single (bruhatStep_mul_simple cs s hdown)).tail h)
  obtain ⟨t, ht, hxy, hlen⟩ := h
  let t' := cs.simple s * t * cs.simple s
  have ht' : cs.IsReflection t' := by
    simpa only [cs.inv_simple] using ht.conj (cs.simple s)
  have he : x * cs.simple s = (y * cs.simple s) * t' := by
    rw [hxy]
    simp only [t', mul_assoc, cs.simple_mul_simple_cancel_left]
  by_cases hlt : cs.length (x * cs.simple s) < cs.length (y * cs.simple s)
  · exact Or.inr (Relation.ReflTransGen.single ⟨t', ht', he, hlt⟩)
  exfalso
  have hne : cs.length (x * cs.simple s) ≠ cs.length (y * cs.simple s) := by
    rw [he]
    exact ht'.length_mul_left_ne _
  have hxlen := cs.length_mul_simple x s
  have hylen := cs.length_mul_simple y s
  have hxeq : cs.length (x * cs.simple s) = cs.length y := by omega
  have hydec : cs.length (y * cs.simple s) + 1 = cs.length y := by omega
  obtain ⟨z, hz, hyz⟩ := cs.exists_isReduced (y * cs.simple s)
  have hw : cs.wordProd (z ++ [s]) = y := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hyz, cs.simple_mul_simple_cancel_right]
  have hinv : cs.IsRightInversion (cs.wordProd (z ++ [s])) t := by
    refine ⟨ht, ?_⟩
    rw [hw, ← hxy]
    exact hlen
  obtain ⟨j, hj, hdelete⟩ := F2.CoxParabolic.strongExchange_right cs hinv
  rw [hw, ← hxy] at hdelete
  have hjle : j ≤ z.length := by
    simp only [List.length_append, List.length_singleton] at hj
    omega
  by_cases hjend : j = z.length
  · apply heq
    rw [hdelete, hjend, List.eraseIdx_append_of_length_le le_rfl]
    simp only [Nat.sub_self, List.eraseIdx_zero, List.tail_cons, List.append_nil, ← hyz,
      cs.simple_mul_simple_cancel_right]
  · have hjlt : j < z.length := by omega
    have hprod : x * cs.simple s = cs.wordProd (z.eraseIdx j) := by
      rw [hdelete, List.eraseIdx_append_of_lt_length hjlt, cs.wordProd_append,
        cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
    have hb := cs.length_wordProd_le (z.eraseIdx j)
    rw [← hprod, List.length_eraseIdx_of_lt hjlt] at hb
    have hzlen := hz.eq
    rw [← hyz] at hzlen
    omega

/-- THE LIFTING LEMMA (BB Lemma 2.2.1): if `x ≤_T y` then `x s ≤_T y` or `x s ≤_T y s`.  Hand proof: induction
on the chain (`Relation.ReflTransGen.rec`, steps added at the top).  `x = y`: the right side (`refl`).  `x ≤_T z`,
`z <_1 y`, and by induction `x s ≤_T z` or `x s ≤_T z s`; `lift_step` at `z <_1 y` gives `z s ≤_T y` or
`z s ≤_T y s`.  If `x s ≤_T z`: `x s ≤_T z <_1 y`, the left side.  If `x s ≤_T z s`: compose with the
alternative for `z s` (`Relation.ReflTransGen.trans`). -/
theorem lift_chain (cs : CoxeterSystem M W) {x y : W} (h : bruhatT cs x y) (s : B) :
    bruhatT cs (x * cs.simple s) y ∨ bruhatT cs (x * cs.simple s) (y * cs.simple s) := by
  induction h with
  | refl => exact Or.inr Relation.ReflTransGen.refl
  | @tail y z hxy hyz ih =>
    rcases ih with ih | ih
    · exact Or.inl (ih.tail hyz)
    · rcases lift_step cs hyz s with hy | hy
      · exact Or.inl (ih.trans hy)
      · exact Or.inr (ih.trans hy)

theorem subwordToChain (cs : CoxeterSystem M W) : SubwordToChain cs := by
  intro ws
  induction ws using List.reverseRecOn with
  | nil =>
    intro ws' hred hsub
    have he : ws' = [] := List.sublist_nil.mp hsub
    subst ws'
    exact Relation.ReflTransGen.refl
  | append_singleton ws s ih =>
    intro ws' hred hsub
    have hred0 : cs.IsReduced ws := by
      simpa only [List.take_left] using hred.take ws.length
    have hlen0 := hred0.eq
    have hlen := hred.eq
    simp only [List.length_append, List.length_singleton] at hlen
    have hstep : bruhatStep cs (cs.wordProd ws) (cs.wordProd (ws ++ [s])) := by
      have he : cs.wordProd (ws ++ [s]) * cs.simple s = cs.wordProd ws := by
        rw [cs.wordProd_append, cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
      have hlt : cs.length (cs.wordProd (ws ++ [s]) * cs.simple s) <
          cs.length (cs.wordProd (ws ++ [s])) := by rw [he]; omega
      simpa only [he] using bruhatStep_mul_simple cs s hlt
    obtain ⟨r1, r2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
    rcases List.sublist_singleton.mp h2 with rfl | rfl
    · rw [List.append_nil]
      exact (ih r1 hred0 h1).tail hstep
    · rw [cs.wordProd_append, cs.wordProd_singleton]
      rcases lift_chain cs (ih r1 hred0 h1) s with h | h
      · exact h.tail hstep
      · simpa only [cs.wordProd_append, cs.wordProd_singleton] using h

end Lib1

end HXT105
