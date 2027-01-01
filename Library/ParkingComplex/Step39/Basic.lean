/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic

@[expose] public section

namespace F39

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

inductive Kind
  | A
  | B
  | C
  deriving DecidableEq

section Orbit

variable {V : Type*} [LinearOrder V]

def HasKind (T : V → V) (E : V → ℝ → Prop) (α : Finset V) : Kind → Prop
  | Kind.A => ∃ v, α = {v} ∧ E v 1
  | Kind.B => ∃ v, α = {v} ∧ E v (-1)
  | Kind.C => ∃ v, T v ≠ v ∧ T (T v) = v ∧ α = {v, T v}

open Classical in
noncomputable def kindSel (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (X : Set Kind) :
    Finset (Finset (AtomOf V)) :=
  induced K ((verts K).filter fun a => ∃ k ∈ X, HasKind T E a.val k)

noncomputable def Phi (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (α : Finset (AtomOf V)) :
    Finset (Finset (AtomOf V)) :=
  kindSel (link K α) T E {Kind.B, Kind.C}

end Orbit

section Inst

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def eigW (cs : CoxeterSystem M W) (w : W) : CPFVtx B → ℝ → Prop :=
  fun v ε => F16.CoxeterSystem.geometricRepresentation cs w v.pt = ε • v.pt

end Inst

noncomputable def eigH (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) : CPFVtx Q.B → ℝ → Prop :=
  fun v ε => F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ v.pt) = ε • v.pt

def reflColour : Refl → Bool
  | Refl.S => true
  | Refl.SR => false

section Lab

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def flab [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Refl → (B →₀ ℝ) → B →₀ ℝ
  | Refl.S => fun a => Sphi χ a
  | Refl.SR => fun a => Sphi χ (Rphi χ a)

end Lab

end F39
