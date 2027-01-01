/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Noncrossing.RotationNumbers
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

open MvPolynomial Matrix NCCount

open NCL (EV)

open scoped RealInnerProductSpace

namespace PARKSTRONG

section defs

variable {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ)

structure Choice : Prop where
  hom : ∀ i, (θ i).IsHomogeneous ((m + 1) * orderOf c + 1)
  zero : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0
  fin : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range θ))
  equiv : ∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (C86.cM W w *ᵥ x) (θ i) = ∑ j, C86.cM W w i j * eval x (θ j)

def Conclusion : Prop :=
  (C86.VT θ).ncard = ((m + 1) * orderOf c + 1) ^ n ∧
  (∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) ∧
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (C86.VT θ) (C86.RPark W c (m + 1)) ∧
    (∀ (w : W), ∀ x ∈ C86.VT θ, C86.cM W w *ᵥ x ∈ C86.VT θ ∧ Φ (C86.cM W w *ᵥ x) = C86.Ract W w (Φ x)) ∧
    (∀ x ∈ C86.VT θ, Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • x ∈ C86.VT θ ∧
      Φ (Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • x) = C86.Rgen W c (Φ x))

/-- **the strong version** for `W`, `c`, `k = m + 1`: for ALL choices of `Θ` -/
def Strong : Prop := ∀ θ, Choice W c m θ → Conclusion W c m θ

/-- the ideal `(Θ - x)` -/
noncomputable def pideal : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range fun i => θ i - X i)

end defs

end PARKSTRONG
