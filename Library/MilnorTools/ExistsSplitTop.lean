/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.SparseWindow
public import Library.MilnorTools.EvalZeroOfHom
public import Library.MilnorTools.RankMapField
public import Library.MilnorTools.ImageCones
public import Library.MilnorTools.MemFacFalse

@[expose] public section

namespace SIGROWS

open F1 F16 P6V Classical Module Matrix

attribute [local instance] F16.CPFVtx.linearOrder

attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder

end SIGROWS

namespace SIGROWS

open F1 F16 F74 Module Filter Topology

attribute [local instance] F16.CPFVtx.linearOrder

section Largest

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {dk : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {o : Finset (B →₀ ℝ) → ℤ}

/-- `f` is an invariant polynomial of `W` on `V_ℂ` -/
def IsInv (cs : CoxeterSystem M W) (f : MvPolynomial B ℂ) : Prop := ∀ (w : W) (x : B → ℂ), MvPolynomial.eval ((C86.mC cs w).mulVec x) f = MvPolynomial.eval x f

/-- `d_1, …, d_n` are the degrees of `W`: the degrees of homogeneous, algebraically independent generators of the invariants -/
def DegreesOf (cs : CoxeterSystem M W) (d : Fin (Fintype.card B) → ℕ) : Prop :=
  ∃ p : Fin (Fintype.card B) → MvPolynomial B ℂ, (∀ i, 0 < d i ∧ (p i).IsHomogeneous (d i) ∧ IsInv cs (p i)) ∧ AlgebraicIndependent ℂ p ∧
    ∀ f, IsInv cs f → f ∈ Algebra.adjoin ℂ (Set.range p)

/-- CITED: the duality of the degrees, `d ↦ h + 2 - d` permutes them (J. E. Humphreys, Reflection Groups and Coxeter Groups, Section 3.16) -/
def DegreeDuality (χ : Bicolouring cs) : Prop := ∀ d, DegreesOf cs d → ∃ σ : Equiv.Perm (Fin (Fintype.card B)), ∀ i, d i + d (σ i) = χ.order + 2

end Largest

end SIGROWS
