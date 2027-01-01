/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MonicDegreeOfUniqueTop

@[expose] public section

namespace P2PF

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- The numbers `b_i^X`: the roots of `χ(X, t)`, with multiplicity (so that `χ(X, t) = ∏_i (t - b_i^X)`). -/
noncomputable def bX (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (X : Submodule ℝ (B →₀ ℝ)) : Multiset ℂ :=
  (chiPoly cs μ X).roots

end Defs

/-- For every finite irreducible Coxeter group, every bipartition, `μ` the Möbius
function of its lattice of flats, every flat `X` (`k = dim X`) and every `m ≥ 1`: `χ(X, t) = ∏_i (t - b_i^X)` with `k` numbers
`b_i^X` (the roots of `χ(X, t)` with multiplicity; the polynomial takes the values `χ(X, t)` at the integers), and
`F(X; m) [N(X) : W_X] = (-1)^k χ(X, -m h - 1) = ∏_i (m h + 1 + b_i^X)`,
`F⁺(X; m) [N(X) : W_X] = (-1)^k χ(X, 1 - m h) = ∏_i (m h - 1 + b_i^X)` (the index cleared: `· |N(X)| = · |W_X|`). -/
def THM1PF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X →
      (∀ t : ℤ, (chiPoly cs μ X).eval (t : ℂ) = ((P2T1.chiX cs μ X t : ℤ) : ℂ)) ∧
      Multiset.card (bX cs μ X) = Module.finrank ℝ X ∧
      chiPoly cs μ X = ((bX cs μ X).map (fun b => Polynomial.X - Polynomial.C b)).prod ∧
      ∀ (m : ℕ), 1 ≤ m →
        (-1 : ℂ) ^ Module.finrank ℝ X * ((P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ)) - 1) : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) + 1 + b)).prod ∧
        ((P2L3.Fall cs χ X m : ℕ) : ℂ) * ((P2T1.cardN cs X : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) + 1 + b)).prod * ((P2T1.cardWX cs X : ℤ) : ℂ) ∧
        (-1 : ℂ) ^ Module.finrank ℝ X * ((P2T1.chiX cs μ X (1 - (m : ℤ) * (P2L2.hC χ : ℤ)) : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) - 1 + b)).prod ∧
        ((P2L2.Fpos cs χ X m : ℕ) : ℂ) * ((P2T1.cardN cs X : ℤ) : ℂ) =
            ((bX cs μ X).map (fun b => (m : ℂ) * (P2L2.hC χ : ℂ) - 1 + b)).prod * ((P2T1.cardWX cs X : ℤ) : ℂ)

def UNIT_P2T1PF : Prop := THM1PF

end P2PF
