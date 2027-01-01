/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

namespace F73

open F1 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def fixer (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) : Subgroup W where
  carrier := {g | ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs g x = x}
  mul_mem' := by
    intro a b ha hb
    change ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs a x = x at ha
    change ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs b x = x at hb
    change ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs (a * b) x = x
    intro x hx
    rw [map_mul, Module.End.mul_apply, hb x hx, ha x hx]
  one_mem' := by
    change ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs 1 x = x
    intro x _
    rw [map_one, Module.End.one_apply]
  inv_mem' := by
    intro a ha
    change ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs a x = x at ha
    change ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs a⁻¹ x = x
    intro x hx
    conv_lhs => rw [← ha x hx]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

def rootsIn (cs : CoxeterSystem M W) (P : Subgroup W) : Set (B →₀ ℝ) :=
  {b | b ∈ roots cs ∧ rootRefl cs b ∈ P}

def IsRootComponent (cs : CoxeterSystem M W) (P : Subgroup W) (C : Set (B →₀ ℝ)) : Prop :=
  C.Nonempty ∧ C ⊆ rootsIn cs P ∧
    (∀ b ∈ C, ∀ c ∈ rootsIn cs P, F16.CoxeterMatrix.geometricForm M b c ≠ 0 → c ∈ C) ∧
    (∀ D ⊆ C, D.Nonempty →
      (∀ b ∈ D, ∀ c ∈ C, F16.CoxeterMatrix.geometricForm M b c ≠ 0 → c ∈ D) → D = C)

def canonSimple (cs : CoxeterSystem M W) (P : Subgroup W) : Set (B →₀ ℝ) :=
  {b | b ∈ rootsIn cs P ∧ b ∈ positiveRoots cs ∧
    ¬ ∃ c d, c ∈ rootsIn cs P ∧ d ∈ rootsIn cs P ∧ c ∈ positiveRoots cs ∧ d ∈ positiveRoots cs ∧
      c ≠ b ∧ d ≠ b ∧ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ b = x • c + y • d}

end Defs

end F73
