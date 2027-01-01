/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HopfGeTwo
public import Library.MilnorTools.ExistsSplitTop

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DegM

open MvPolynomial F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the fixed space of `H` in `V_ℂ` -/
def FE (D : ℕ) (H : Subgroup (MILROT.GG cs D)) : Submodule ℂ (B → ℂ) where
  carrier := {x | ∀ g ∈ H, g • x = x}
  add_mem' := fun {x y} hx hy g hg => by rw [smul_add, hx g hg, hy g hg]
  zero_mem' := fun g _ => smul_zero g
  smul_mem' := fun c x hx g hg => by rw [smul_comm, hx g hg]

/-- `p` is a system of basic invariants of the degrees `d` -/
def BI (p : Fin (Fintype.card B) → MvPolynomial B ℂ) (d : Fin (Fintype.card B) → ℕ) : Prop :=
  (∀ i, 0 < d i ∧ (p i).IsHomogeneous (d i) ∧ SIGROWS.IsInv cs (p i)) ∧ AlgebraicIndependent ℂ p ∧ ∀ f, SIGROWS.IsInv cs f → f ∈ Algebra.adjoin ℂ (Set.range p)

open Classical in
/-- the set of the `i` for which `p i` is not identically 0 on `E` -/
def Iset (E : Submodule ℂ (B → ℂ)) (p : Fin (Fintype.card B) → MvPolynomial B ℂ) : Finset (Fin (Fintype.card B)) := Finset.univ.filter fun i => ∃ x ∈ E, eval x (p i) ≠ 0

/-- the order of the image of `H` in `μ_D` -/
def eH (D : ℕ) (H : Subgroup (MILROT.GG cs D)) : ℕ := Nat.card (H.map (MonoidHom.snd W (rootsOfUnity D ℂ) : W × rootsOfUnity D ℂ →* rootsOfUnity D ℂ))

end Defs

/-- **the degree sentence**: `d₁` is the least and `g` the greatest common divisor of the degrees of the basic invariants that do not vanish on `E`. Then `d₁ = g` or `d₁ = 2g`. If `d₁ = 2g`, then either `g = e` is odd and divides
`m - 1`, or `n = 8`, `h = 30`, `e = g = 4`. If moreover `m = 3`, then `g` divides `h + 2` and `(3h + 2)/g` is odd. -/
def DEGREES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  ∀ H : Subgroup (MILROT.GG cs (m * χ.order + 2)), 3 ≤ Module.finrank ℂ (FE cs _ H) → (∃ x ∈ FE cs _ H, MILROT.cjv x ∉ FE cs _ H) →
  ∀ (p : Fin (Fintype.card B) → MvPolynomial B ℂ) (d : Fin (Fintype.card B) → ℕ), BI cs p d →
  3 ≤ eH cs _ H ∧ 3 ≤ (Iset (FE cs _ H) p).card ∧ eH cs _ H ∣ (Iset (FE cs _ H) p).gcd d ∧
  ∃ i₁ ∈ Iset (FE cs _ H) p, (∀ i ∈ Iset (FE cs _ H) p, d i₁ ≤ d i) ∧ (d i₁ = (Iset (FE cs _ H) p).gcd d ∨ d i₁ = 2 * (Iset (FE cs _ H) p).gcd d) ∧
    (d i₁ = 2 * (Iset (FE cs _ H) p).gcd d →
      (((Iset (FE cs _ H) p).gcd d = eH cs _ H ∧ Odd (eH cs _ H) ∧ eH cs _ H ∣ m - 1) ∨ (Fintype.card B = 8 ∧ χ.order = 30 ∧ eH cs _ H = 4 ∧ (Iset (FE cs _ H) p).gcd d = 4)) ∧
      (m = 3 → (Iset (FE cs _ H) p).gcd d ∣ χ.order + 2 ∧ Odd ((3 * χ.order + 2) / (Iset (FE cs _ H) p).gcd d)))

end DegM

end
