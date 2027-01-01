/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CJCoordOther

@[expose] public section

/-!
# The identity `c_w x_a = λ(a)`

HAND PROOF. Let `ω_i` be the fundamental weights and `λ(a) = ∑_i ± a_i ω_i`, with `+` for the black nodes and `-` for the white nodes. So `λ` is linear, with `λ(α_i) = ± ω_i` (`lamP_eq_linearCombination`, `lamP_simpleRoot`). Let `c_b`, `c_w` be the products of the black and
of the white simple reflections. The product of the reflections of one colour subtracts from a vector its coroot coordinates at the nodes of this colour. So the product of the colour of `i` sends `ω_i` to `ω_i - α_i`, and the product of the
other colour fixes `ω_i` (`prod_colour_fundW`, `prod_other_colour_fundW`). So `c_w λ(α_i) - c_b λ(α_i) = α_i` for each node `i`, in both cases of the colour, and by linearity `c_w λ(a) - c_b λ(a) = a` for all `a` (`colour_difference_lamP`). As
`c_w² = 1`, the vector `y = c_w λ(a)` solves `y - c_b c_w y = a`. The vector `x_a` is the only solution of this equation (`xv_unique`), so `x_a = c_w λ(a)`, and `c_w x_a = λ(a)`.

FIDELITY. This is a support file. It states no printed result. `W` is any finite Coxeter group with a two-colouring, also a reducible one.
-/

namespace P6I3

open F16

/-- (I3) identification: `c_w x_a = λ(a)` for every finite Coxeter system with a bicolouring and every `a`. -/
def UNIT_P6I3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a : B →₀ ℝ),
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) = E1.lamP χ true a

end P6I3

namespace HXP6I3Aux

open F16

open F16.CoxeterSystem (geometricRepresentation)

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- The signed fundamental weights are the columns of the linear map `lamP χ e`. -/
theorem lamP_eq_linearCombination (e : Bool) (a : B →₀ ℝ) :
    E1.lamP χ e a = Finsupp.linearCombination ℝ
      (fun i => if χ.colour i = e then TWM.fundW M i else -TWM.fundW M i) a := by
  classical
  rw [E1.lamP, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : χ.colour i = e <;> simp [hi]

theorem lamP_simpleRoot (e : Bool) (i : B) :
    E1.lamP χ e (simpleRoot i) =
      if χ.colour i = e then TWM.fundW M i else -TWM.fundW M i := by
  rw [lamP_eq_linearCombination, simpleRoot, Finsupp.linearCombination_single, one_smul]

variable [Finite W]

/-- The product of the reflections of the node's colour subtracts its simple root. -/
theorem prod_colour_fundW (i : B) :
    geometricRepresentation cs (χ.prod (χ.colour i)) (TWM.fundW M i) =
      TWM.fundW M i - simpleRoot i := by
  classical
  ext k
  rw [LD1Aux.colour_action_coord, LD1Aux.weight_spec cs]
  by_cases hk : k = i
  · subst k
    simp [simpleRoot]
  · simp [hk, simpleRoot]

/-- The product of the reflections of the opposite colour fixes the fundamental weight. -/
theorem prod_other_colour_fundW (i : B) :
    geometricRepresentation cs (χ.prod (!χ.colour i)) (TWM.fundW M i) = TWM.fundW M i := by
  classical
  ext k
  rw [LD1Aux.colour_action_coord, LD1Aux.weight_spec cs]
  by_cases hk : k = i
  · subst k
    cases χ.colour i <;> simp
  · simp [hk]

theorem colour_difference_simpleRoot (e : Bool) (i : B) :
    geometricRepresentation cs (χ.prod (!e)) (E1.lamP χ e (simpleRoot i)) -
      geometricRepresentation cs (χ.prod e) (E1.lamP χ e (simpleRoot i)) = simpleRoot i := by
  rw [lamP_simpleRoot]
  have hsame := prod_colour_fundW χ i
  have hother := prod_other_colour_fundW χ i
  cases hi : χ.colour i <;> cases e <;> simp_all

/-- Extend the colour difference identity from the simple-root basis to the whole space. -/
theorem colour_difference_lamP (e : Bool) (a : B →₀ ℝ) :
    geometricRepresentation cs (χ.prod (!e)) (E1.lamP χ e a) -
      geometricRepresentation cs (χ.prod e) (E1.lamP χ e a) = a := by
  let L := Finsupp.linearCombination ℝ
    (fun i : B => if χ.colour i = e then TWM.fundW M i else -TWM.fundW M i)
  have h : (geometricRepresentation cs (χ.prod (!e)) -
      geometricRepresentation cs (χ.prod e)).comp L = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change geometricRepresentation cs (χ.prod (!e)) (L (simpleRoot i)) -
      geometricRepresentation cs (χ.prod e) (L (simpleRoot i)) = simpleRoot i
    simpa only [L, lamP_eq_linearCombination] using colour_difference_simpleRoot χ e i
  rw [lamP_eq_linearCombination]
  exact LinearMap.congr_fun h a

theorem white_lamP_solves (a : B →₀ ℝ) :
    geometricRepresentation cs (χ.prod false) (E1.lamP χ true a) -
      geometricRepresentation cs (χ.prod true * χ.prod false)
        (geometricRepresentation cs (χ.prod false) (E1.lamP χ true a)) = a := by
  rw [F16.Glue.geometricRepresentation_mul_apply, LD1Aux.colour_twice]
  exact colour_difference_lamP χ true a

theorem xv_eq_white_lamP (a : B →₀ ℝ) :
    xv χ a = geometricRepresentation cs (χ.prod false) (E1.lamP χ true a) :=
  (F39.SxSign.xv_unique cs χ (white_lamP_solves χ a)).symm

end HXP6I3Aux

theorem P6I3.unitProof_P6I3 : P6I3.UNIT_P6I3 := by
  intro B W _ _ M _ _ cs χ a
  rw [HXP6I3Aux.xv_eq_white_lamP]
  exact LD1Aux.colour_twice cs χ false _
