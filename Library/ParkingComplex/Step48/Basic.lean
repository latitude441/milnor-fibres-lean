/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic

@[expose] public section

namespace F48

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The reflection length of `w`: the least `k` such that `w` is a product of `k` reflections of `cs`
(Mathlib's `IsReflection`: the conjugates `u s_i u⁻¹` of the simple reflections). The empty product
gives `reflLength cs 1 = 0`. -/
noncomputable def reflLength (cs : CoxeterSystem M W) (w : W) : ℕ :=
  sInf {k : ℕ | ∃ ts : List W, ts.length = k ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w}

end NewDefs

section L1Def

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def LevelsL1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  (∀ i, i ≤ χ.order + 1 → lev χ i ⊆ (↑(aPos cs) : Set (B →₀ ℝ))) ∧
    (∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i) ∧
    ∀ i, i ≤ χ.order + 1 → Rphi χ '' lev χ i = lev χ ((i + 2) % (χ.order + 2))

end L1Def

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def absLe (cs : CoxeterSystem M W) (u w : W) : Prop :=
  reflLength cs u + reflLength cs (u⁻¹ * w) = reflLength cs w

open Classical in
noncomputable def levProd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (i : ℕ) : W :=
  (((f.filter (fun a => a ∈ lev χ i)).toList).map (rootRefl cs)).prod

noncomputable def jvProd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) : W :=
  (((List.range (χ.order + 2)).reverse).map (levProd χ f)).prod

open Classical in
noncomputable def gammaJV [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Finset (Finset (B →₀ ℝ)) :=
  (aPos cs).powerset.filter (fun f =>
    absLe cs (jvProd χ f) (χ.prod true * χ.prod false) ∧ reflLength cs (jvProd χ f) = f.card)

def exLt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : Prop :=
  a ≠ -b ∧ ∃ p q : ℕ, p ≤ q ∧ q ≤ χ.order + 1 ∧ a ∈ lev χ p ∧ b ∈ lev χ q ∧
    absLe cs (rootRefl cs a * rootRefl cs b) (χ.prod true * χ.prod false)⁻¹

/-- **D-EX, the edges of BW's `EX(γ)`** (BW Def. 8.1; the flag complex of these edges is `EX(γ)`): `exLt` in one of
the two orders. -/
def exEdge [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : Prop :=
  exLt χ a b ∨ exLt χ b a

def CompatC1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a) ∧
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ (k : ℕ) (i : B),
      (Rphi χ)^[k] a = -simpleRoot i → (Compat χ a b ↔ ((Rphi χ)^[k] b) i = 0)

end Defs

end F48
