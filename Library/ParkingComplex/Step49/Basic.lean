/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic

@[expose] public section

namespace F49

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section NewF20

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i then a
  else CoxeterSystem.geometricRepresentation cs (χ.prod e) a

noncomputable def tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Set (B →₀ ℝ) :=
  {b | ∃ l : List Bool, l.foldr (tauC χ) a = b}

end NewF20

section C5Def

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
def LinkNegC5 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (i : B) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B), Function.Injective e →
    (∀ k, k ≠ i ↔ ∃ k', e k' = k) → (∀ k l, M' k l = M (e k) (e l)) → (∀ k, χ'.colour k = χ.colour (e k)) →
    ∀ f : Finset (B →₀ ℝ), (f ∈ gammaC χ ∧ -simpleRoot i ∈ f) ↔
      ∃ g ∈ gammaC χ', f = insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))

end C5Def

end F49
