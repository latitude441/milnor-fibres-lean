/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOne

@[expose] public section

/-!
# Coordinates of a vector as pairings with the fundamental weights

HAND PROOF. `formP M x y` is twice the invariant form. (1) `expandL`, `expandR`: the form is linear in each place, so it is the sum of the coordinates times the pairings with the simple roots; the first one is an induction on the finite sum, the second one follows with the
symmetry `fsymm`. (2) `weight_pair`: by (1), `formP(ω_k, y) = ∑_l y_l formP(ω_k, α_l)`. The term `l = k` is `y_k` and all other terms are 0, because the weights are dual to the simple roots (`weight_spec`). So the sum is `y_k`. The vector `lamP` is a definition only:
`∑_i ε_i x_i ω_i` with the sign `+` on one colour class and `-` on the other.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace E1

open F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def formP (M : CoxeterMatrix B) (x y : B →₀ ℝ) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M x y

/-- The vector of `x` for the ordered pair `(J, J')` in which `J` is the colour class `e` of `χ` and `J'` the other
class: `λ_x = Σ_{j ∈ J} x_j ω_j - Σ_{i ∈ J'} x_i ω_i`, where `ω_i = TWM.fundW M i`. -/
noncomputable def lamP [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) :
    B →₀ ℝ :=
  ∑ i : B, (if χ.colour i = e then x i else -x i) • TWM.fundW M i

end Defs

end E1

namespace HXE1Aux

open F16

section Form

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem expandL (u p : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u p =
      ∑ i, u i * F16.CoxeterMatrix.geometricForm M (simpleRoot i) p := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [LinearMap.BilinForm.add_left, hf, hg, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  | single a b =>
    rw [Finset.sum_eq_single a]
    · have hs : Finsupp.single a b = b • simpleRoot a := by
        unfold F16.simpleRoot
        rw [Finsupp.smul_single_one]
      rw [Finsupp.single_eq_same, hs, LinearMap.BilinForm.smul_left]
    · intro k _ hk
      simp only [Finsupp.single_apply, Ne.symm hk, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h

theorem fsymm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_comm]

theorem expandR (u p : B →₀ ℝ) : E1.formP M u p = ∑ l, p l * E1.formP M u (simpleRoot l) := by
  rw [fsymm]
  unfold E1.formP
  rw [expandL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [F16.Glue.geometricForm_comm]
  ring

end Form

section Main

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem weight_pair (cs : CoxeterSystem M W) (k : B) (y : B →₀ ℝ) : E1.formP M (TWM.fundW M k) y = y k := by
  classical
  rw [expandR]
  rw [Finset.sum_eq_single k]
  · rw [fsymm]
    unfold E1.formP
    rw [LD1Aux.weight_spec cs k k]
    simp
  · intro l _ hlk
    rw [fsymm]
    unfold E1.formP
    rw [LD1Aux.weight_spec cs k l, if_neg hlk]
    ring
  · intro h
    exact absurd (Finset.mem_univ k) h

end Main

end HXE1Aux
