/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.SharpRealOfOne

@[expose] public section

namespace N3LAST

namespace FEX

open MvPolynomial FCKOSZ

section

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- a statement that this file only defines: the operators `v ↦ u ⋆ v` commute (associativity of `⋆`). -/
def StarAssoc (ρ : G →* Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x u v w : Fin n → ℂ, (∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) →
    sprod ρ x u (sprod ρ x v w) = sprod ρ x v (sprod ρ x u w)

end

end FEX

end N3LAST
