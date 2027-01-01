/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOne
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

namespace RELSH

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {V : Type*} [LinearOrder V]

/-- `(Fc i, τ i)`, `i < N`, is a RELATIVE SHELLING of the pair `(U, O)` in dimension `d`: `U` is a complex, `O` a subcomplex; every `Fc i`
has `d + 1` vertices; `τ i` is a nonempty subset of `Fc i`; the faces of `Fc i` that are neither in `O` nor in an earlier `Fc j` are exactly
the sets `S` with `τ i ⊆ S ⊆ Fc i`; and `U` is `O` together with all faces of the `Fc i`. -/
def IsRelShelling (U O : Finset (Finset V)) (d : ℤ) (N : ℕ) (Fc τ : ℕ → Finset V) : Prop :=
  IsComplex U ∧ IsComplex O ∧ O ⊆ U ∧
    (∀ i < N, ((Fc i).card : ℤ) = d + 1 ∧ (τ i).Nonempty ∧ τ i ⊆ Fc i ∧
      ∀ S, S ⊆ Fc i → ((S ∉ O ∧ ∀ j < i, ¬ S ⊆ Fc j) ↔ τ i ⊆ S)) ∧
    ∀ S, S ∈ U ↔ (S ∈ O ∨ ∃ i < N, S ⊆ Fc i)

/-- `(U, O)` is RELATIVELY SHELLABLE in dimension `d`. -/
def RelShellable (U O : Finset (Finset V)) (d : ℤ) : Prop :=
  ∃ (N : ℕ) (Fc τ : ℕ → Finset V), IsRelShelling U O d N Fc τ

end Defs

/-- The premise at one factor `Q`: for every untwisted mixed member in normal form, every block order and every non-first CORE block with a new
face, `(U_β, O_β)` is relatively shellable in dimension `d = dim K`. -/
def ShellAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 → NewFace Q F u 1 L tb b →
      RelShellable (Ublk Q F u 1 L b) (Oblk Q F u 1 L tb b) (dim (piece Q (some F) u 1))

end RELSH
