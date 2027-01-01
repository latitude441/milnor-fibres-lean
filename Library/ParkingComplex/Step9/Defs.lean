/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormABridge

@[expose] public section

namespace F9

section Interfaces

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def planeSeq (μ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * μ * planeSeq μ (k + 1) - planeSeq μ k

structure IsPlane [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) (μ : ℝ) :
    Prop where
  /-- `0 < μ`. -/
  mu_pos : 0 < μ
  /-- `μ < 1`. -/
  mu_lt_one : μ < 1
  /-- `a`, `b` are linearly independent. -/
  indep : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0
  /-- `B(a, a) = 1`. -/
  form_aa : CoxeterMatrix.geometricForm M a a = 1
  /-- `B(b, b) = 1`. -/
  form_bb : CoxeterMatrix.geometricForm M b b = 1
  /-- `B(a, b) = -μ`. -/
  form_ab : CoxeterMatrix.geometricForm M a b = -μ
  /-- `c_b a = -a`. -/
  black_a : CoxeterSystem.geometricRepresentation cs (χ.prod true) a = -a
  /-- `c_b b = b + 2 μ a`. -/
  black_b : CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b + (2 * μ) • a
  /-- `c_w b = -b`. -/
  white_b : CoxeterSystem.geometricRepresentation cs (χ.prod false) b = -b
  /-- `c_w a = a + 2 μ b`. -/
  white_a : CoxeterSystem.geometricRepresentation cs (χ.prod false) a = a + (2 * μ) • b
  /-- `s a + t b` lies in the open chamber iff `μ t < s` and `μ s < t` (i.e. `B(a, x) > 0` and `B(b, x) > 0`). -/
  chamber : ∀ s t : ℝ, s • a + t • b ∈ openChamber M ↔ (μ * t < s ∧ μ * s < t)

/-- Every `w ≠ 1` has a root `β` orthogonal (for `B`) to the fixed space of `σ(w)`. -/
def RootPerpFix (cs : CoxeterSystem M W) : Prop :=
  ∀ w : W, w ≠ 1 → ∃ β ∈ roots cs, ∀ x : B →₀ ℝ,
    CoxeterSystem.geometricRepresentation cs w x = x → CoxeterMatrix.geometricForm M β x = 0

def CarterRank (cs : CoxeterSystem M W) : Prop :=
  ∀ w : W, reflLength cs w =
    Module.finrank ℝ (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))

end Interfaces

end F9
