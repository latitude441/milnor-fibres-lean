/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsCoord
public import Library.MilnorTools.SumNonposZero

@[expose] public section

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace SKEL

open Topology Filter

open VIII10C.DG (DQ IsSimpleAt Stab StabBr)

open SMCD

open CLCHART (TropAtlas)

open BRCHART (sig Sig U IsVarpi)

open STABZ (cl Fcell)

section Quiv

variable (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

variable {B} in
/-- the cone `τ` of G9: the face of `σ^s` on which the coordinates with the names of the `Y i` of real charge are 0 -/
def face (A : TropAtlas) (s : A.V) (o : B ≃ A.I s) (Y : B → DQ B) (σ : Stab B) : Set A.X := {x | x ∈ sig A s ∧ ∀ i, (σ.Z (Y i)).im = 0 → x.1 s (o i) = 0}

/-- **G9, steps 1 to 5, the cell and the local formula**: let `Ω` have the central charges as its coordinates, `U_σ = Up Y 0` with `Y` reachable, and let `s`, `o` be a vertex and names for which `q Y` is the chart at `s` and `vM Y` is the matrix at `s` (they exist by G6). Let `τ = face A s o Y σ`.
Then `τ` is a cone of the fan `Σ`, `Ω[σ]` is in the cell `F(σ^s, τ)`, and for `σ'` near `σ` the point `Ω[σ']` is in `U(σ^s, τ)` and the chart `ϖ(σ^s, τ)` of `𝒮` has there the value `(Z_σ'(Y i))_i`. -/
def G9a : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
  ∀ q, IsCoord S A s₀ e₀ q → ∀ Ω : StabBr B ≃ A.S, IsOm S A q Ω →
    ∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → ∀ (s : A.V) (o : B ≃ A.I s), (∀ x i, q Y x i = x.1 s (o i)) → (∀ i j, vR Y i j = A.v s (o i) (o j)) →
      face A s o Y σ ∈ Sig A ∧ (Ω (cl σ)).1 ∈ Fcell A (sig A s) (face A s o Y σ) ∧
        ∀ w, IsVarpi A s (face A s o Y σ) w → ∀ᶠ σ' in 𝓝 σ, (Ω (cl σ')).1 ∈ U A (sig A s) (face A s o Y σ) ∧ ∀ i, w (Ω (cl σ')).1 (o i) = σ'.Z (Y i)

/-- **G9, step 6**: the bijection `Ω` is a homeomorphism. -/
def G9b : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
  ∀ q, IsCoord S A s₀ e₀ q → ∀ Ω : StabBr B ≃ A.S, IsOm S A q Ω → IsHomeomorph Ω

end Quiv

end SKEL
