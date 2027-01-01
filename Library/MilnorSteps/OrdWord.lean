/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RaySub
public import Library.MilnorSteps.FoldStep
public import Library.MilnorTools.PolyEqOfDeriv

@[expose] public section

namespace PLZ1S

open FOLDU SETCMP REDS THMRED

open F16 F18

open Z3Flat (Sig IsRl)

open scoped RealInnerProductSpace

open Module

/-- the clauses of prop:fold on the sets `Σ`, with the sets of def:Sig -/
def UNIT_FOLDSIG : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (Φ : Set E) (a : I → E) (π : I → J) (d : I → ℝ) (M : J → J → ℝ),
    IsRootSystem Φ → IsSimpleSystem Φ a → Irred (reflGroup Φ) →
    Function.Surjective π → (∀ i, 0 < d i) → (∀ i k, i ≠ k → π i = π k → ⟪a i, a k⟫ = 0) →
    (∀ J' L, J' ≠ L → ∀ j, π j = J' → ∑ i with π i = L, -⟪a i, a j⟫ * d i = M L J' * d j) →
    ∀ (MI : CoxeterMatrix I) (W' : Type) [Group W'] [Finite W'] (cs' : CoxeterSystem MI W'), IsIrreducible MI → IsGram MI a →
    ∀ (MJ : CoxeterMatrix J) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem MJ W), IsIrreducible MJ → IsGram MJ (foldSimple a π d) →
    ∀ (χ' : Bicolouring cs') (χ : Bicolouring cs), (∀ i, χ'.colour i = χ.colour (π i)) → ∀ m : ℕ, 1 ≤ m →
    ∀ R' R, IsRl cs' χ' m R' → IsRl cs χ m R →
      (∀ (x : J → ℂ) (y : I → ℂ), TC a y = incl (TC (foldSimple a π d) x) → x ∈ Sig cs χ m R → y ∈ Sig cs' χ' m R') ∧
      ∀ P : E × E → ℂ, (∀ y ∈ Sig cs' χ' m R', y ≠ 0 → 0 < (P (TC a y)).re) →
        ∀ x ∈ Sig cs χ m R, x ≠ 0 → 0 < (P (incl (TC (foldSimple a π d) x))).re

end PLZ1S
