/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Basic

@[expose] public section

namespace F8

section Interfaces

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def DihFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (i j : B), i ≠ j → ∀ (ω : List B), cs.IsReduced ω → cs.wordProd ω ∈ parabolic cs {i, j} →
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length) ∧
  (∀ (i j : B), i ≠ j → ∀ (k : ℕ),
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j))

def TitsFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β))

def PDFacts (M : CoxeterMatrix B) : Prop :=
  ∀ v : B →₀ ℝ, v ≠ 0 → 0 < CoxeterMatrix.geometricForm M v v

def LongestSimpleFacts (cs : CoxeterSystem M W) (w₀ : W) : Prop :=
  ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j

end Interfaces

end F8
