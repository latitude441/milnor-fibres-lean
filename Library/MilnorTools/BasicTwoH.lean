/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FixStcMap
public import Library.MilnorTools.ExistsCoprimeAdd
public import Library.MilnorTools.FreeOfReduction
public import Mathlib
public import Library.MilnorTools.MemFilterAny
public import Library.MilnorTools.SingCMul

@[expose] public section

/-!
# The basic degrees 2 and h, and an invariant form without a critical point

HAND PROOF. `ρ` is a real reflection representation of rank `n` and `h₀ n = 2 (number of reflections)`. (1) `d_one`: the invariant quadratic form is the sum of the terms `c x_s x_s` with a constant `c`, so it is homogeneous of degree 2. It is not zero, because a basic
system is algebraically independent. So its degree is 2. (2) `basic_two_h`: take a basic system (`exists_basic`) and the data that `x2_setup` makes from it. Its first member has the degree 2 by (1). Its last member has the degree `h`, and `x2_setup` gives `h = h₀`.
(3) `fsdeg_all`: `fs_all` gives, for each basic degree `e` and each `m ≥ 0`, an invariant polynomial that is not constant and whose partial derivatives are singular for the Dunkl operators with the parameter `(e - 1)/h₀ + m`. By (2) this applies to `e = 2` and `e = h₀`.
(4) `form_20_1_all`: let `t = m h₀ + 1` or `t = m h₀ - 1`, with `m ≥ 1`. The theorem `theorem_20_1_sentence_1` makes a real invariant form of degree `t + 1` whose gradient is zero only at 0, from the polynomials of (3). So here that theorem has no
hypothesis left.

FIDELITY. This is a support file. It states no printed result of the paper. The theorem of Feigin and Silantyev (Singular polynomials from orbit spaces, Theorem 4.8 and Proposition 2.11) is not assumed here: `fs_all` proves the form of it that is used.
-/

noncomputable section

open MvPolynomial Matrix

set_option linter.unusedSectionVars false

namespace N3LAST

namespace FEX

open FLATMAP.X2 FLATMAP

section

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- the invariant quadratic form of a data has the degree 2 -/
theorem d_one {W : Type} [Group W] [Fintype W] (D : NCL.Dat (Fin n) W) : D.d D.one = 2 := by
  refine (D.hom D.one).inj_right ?_ fun h0 => ?_
  · rw [D.p_one_eq]
    refine IsHomogeneous.sum _ _ _ fun s _ => ?_
    exact ((isHomogeneous_C _ _).mul ((isHomogeneous_X ℂ s).mul (isHomogeneous_X ℂ s)))
  · refine X_ne_zero (R := ℂ) D.one (D.aeval_inj ?_)
    rw [aeval_X, h0, map_zero]

/-- `2` and `h₀` are basic degrees -/
theorem basic_two_h (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) : IsBasicDegree ρ 2 ∧ IsBasicDegree ρ h₀ := by
  obtain ⟨θ, dg, hθ, hal, hgen⟩ := exists_basic hr
  obtain ⟨W, _, _, D, β, Γ, Cm, hd, hDh, -⟩ := x2_setup hr hh hθ hal hgen
  exact ⟨⟨θ, dg, hθ, hal, hgen, D.one, by rw [← hd]; exact d_one D⟩, ⟨θ, dg, hθ, hal, hgen, D.last, by rw [← hd, D.d_last, hDh]⟩⟩

theorem fsdeg_all (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) : N3RECB.FSdeg ρ h₀ 2 ∧ N3RECB.FSdeg ρ h₀ h₀ :=
  N3RECB.fsdeg_of (fs_all hr hh) (basic_two_h hr hh).1 (basic_two_h hr hh).2

/-- **Theorem 20.1 of N3, the first sentence, no hypothesis**: `t = m h₀ ± 1`. -/
theorem form_20_1_all (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {m t : ℕ} (hm : 1 ≤ m) (ht : t = m * h₀ + 1 ∨ t = m * h₀ - 1) :
    ∃ f : Po n, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧ OnlyZero (grad f) :=
  N3RECB.theorem_20_1_sentence_1 G n h₀ m t ρ hr hh hm ht fun _ => fsdeg_all hr hh

end

end FEX

end N3LAST

end
