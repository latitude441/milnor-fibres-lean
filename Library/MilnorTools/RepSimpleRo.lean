/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsolNotRel

@[expose] public section

/-!
# Weight coordinates for `E₆`

HAND PROOF.
1. (`form_ss`) The numbers `2(α_i, α_j)` for `E₆` are the Cartan integers: `2` for `i = j`, `-1` if the label is `3`, and `0` if the label is `2`. This is a check of the 36 pairs with `cos(π/3) = 1/2` and `cos(π/2) = 0`.
2. (`p_rep_simple`) Let `p_i(v) = 2(α_i, v)`. From `s_i v = v - p_i(v) α_i` it follows that `p_j(s_i v) = p_j(v) - p_i(v) C_ji`.
3. (`p_rep_word`) By induction on the length of a word, the coordinates of `s_(i_1) ⋯ s_(i_k) v` come from those of `v` by the integral maps `wr`. So they are integers if those of `v` are integers, and they can be computed.
4. (`irr`) The graph of `E₆` is connected: each node has a path to the node `3`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace FLATFALSE

open F1 F16

section Num

/-- The Cartan integers `2 B(α_i, α_j)` of `E₆`. -/
def Ct (i j : Fin 6) : ℤ := if i = j then 2 else if CoxeterMatrix.E₆ i j = 3 then -1 else 0

/-- The coordinates `2 B(α_i, v)` of `v` in the fundamental weights. -/
noncomputable def p (v : Fin 6 →₀ ℝ) (i : Fin 6) : ℝ := 2 * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) v

/-- The reflection `s_i` on weight coordinates. -/
def wr (i : Fin 6) (y : Fin 6 → ℤ) : Fin 6 → ℤ := fun j => y j - y i * Ct j i

theorem form_ss (i j : Fin 6) : 2 * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot j) = (Ct i j : ℝ) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h : (i = j ∧ CoxeterMatrix.E₆.M i j = 1) ∨ (i ≠ j ∧ CoxeterMatrix.E₆.M i j = 2) ∨ (i ≠ j ∧ CoxeterMatrix.E₆.M i j = 3) := by
    fin_cases i <;> fin_cases j <;> decide
  unfold Ct
  change _ = (((if i = j then 2 else if CoxeterMatrix.E₆.M i j = 3 then -1 else 0 : ℤ)) : ℝ)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; simp [h1]
  · rw [h2]; simp [h1]
  · rw [h2]; simp only [h1, if_false, if_true]
    push_cast
    rw [Real.cos_pi_div_three]; norm_num

theorem p_sub (u v : Fin 6 →₀ ℝ) (i : Fin 6) : p (u - v) i = p u i - p v i := by unfold p; rw [map_sub]; ring

theorem p_smul (c : ℝ) (v : Fin 6 →₀ ℝ) (i : Fin 6) : p (c • v) i = c * p v i := by unfold p; rw [map_smul, smul_eq_mul]; ring

theorem p_simple (i j : Fin 6) : p (simpleRoot j) i = (Ct i j : ℝ) := form_ss i j

end Num

section Sys

variable {W : Type} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₆ W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem rep_simple (i : Fin 6) (v : Fin 6 →₀ ℝ) : σ (cs.simple i) v = v - p v i • simpleRoot i := F16.Glue.geometricRepresentation_simple_apply cs i v

theorem p_rep_simple (i j : Fin 6) (v : Fin 6 →₀ ℝ) : p (σ (cs.simple i) v) j = p v j - p v i * (Ct j i : ℝ) := by
  rw [rep_simple, p_sub, p_smul, p_simple]

theorem p_rep_word (l : List (Fin 6)) (v : Fin 6 →₀ ℝ) (y : Fin 6 → ℤ) (h : ∀ i, p v i = (y i : ℝ)) (i : Fin 6) :
    p (σ (cs.wordProd l) v) i = ((l.foldr wr y) i : ℝ) := by
  induction l generalizing i with
  | nil => rw [cs.wordProd_nil, map_one]; exact h i
  | cons k l ih =>
    rw [cs.wordProd_cons, map_mul, Module.End.mul_apply, p_rep_simple, ih, ih, List.foldr_cons]
    unfold wr
    push_cast
    ring

end Sys

theorem irr : IsIrreducible CoxeterMatrix.E₆ := by
  have ad (i j : Fin 6) (h1 : i ≠ j) (h2 : CoxeterMatrix.E₆ i j ≠ 2) : (coxeterGraph CoxeterMatrix.E₆).Reachable i j :=
    SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h1, Or.inl h2⟩)
  have h23 := ad 2 3 (by decide) (by decide)
  have h02 := ad 0 2 (by decide) (by decide)
  have h13 := ad 1 3 (by decide) (by decide)
  have h43 := ad 4 3 (by decide) (by decide)
  have h54 := ad 5 4 (by decide) (by decide)
  refine ⟨⟨3⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨3, fun i => SimpleGraph.Reachable.symm ?_⟩⟩
  fin_cases i
  · exact h02.trans h23
  · exact h13
  · exact h23
  · exact SimpleGraph.Reachable.refl _
  · exact h43
  · exact h54.trans h43

end FLATFALSE

namespace FLATFALSE

open F1 F16 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section E6

variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem CoxeterMatrix.E₆ W}

@[reducible] def Qe (χ : Bicolouring cs) : CoxFactor := ⟨Fin 6, CoxeterMatrix.E₆, W, cs, P1MKB.swapC χ, irr⟩

variable {χ : Bicolouring cs} (hc : ∀ i, χ.colour i = decide (i = 0 ∨ i = 3 ∨ i = 5))

variable {k : ℕ}

end E6

end FLATFALSE
