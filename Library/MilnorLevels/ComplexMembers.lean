/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FixedIff

@[expose] public section

/-!
# The faces of the complex are the translates of the faces of the cluster complex

HAND PROOF. The complex is defined as the image of the pairs (face `f` of the `m`-cluster complex, element `z` of `W`) under the map that applies `z` to the vectors of `f`. The one theorem, `mem_cpfL`, unfolds this definition: `t` is a face if and only if
`t` is the image of some `f` under some `z`. The other sections of the file hold notation only.

FIDELITY. This is a support file; it states no printed result.
-/


section

namespace FUSSFACES

open Finset F16 F18 F48 RT Matrix

open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

namespace Eng

attribute [instance] Eng.ft

variable {Q : F18.CoxFactor} {D : ℕ} (E : Eng Q D)

variable {E}

open FCKOSZ

end Eng

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 F48 RT FUSS P1OF R3EVEN ROTCM FUSSRAY

open scoped Classical

attribute [local instance] FUSS.FussVtx.linearOrder

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

section Raw

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

theorem mem_cpfL {t : Finset (FussVtx B)} : t ∈ cpfL cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ z : W, t = pf χ f z := by
  unfold cpfL
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, z, h1, h2⟩; exact ⟨f, h1, z, h2.symm⟩
  · rintro ⟨f, h1, z, h2⟩; exact ⟨f, z, h1, h2.symm⟩

variable {cs}

include hI hm

end Raw

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 F48 Conj86 RT

open scoped Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder

variable {Q : F18.CoxFactor} {D : ℕ} {E : Eng Q D}

open FUSS P1OF FUSSRAY

variable (χ : Bicolouring Q.cs) {m : ℕ} (hm : 1 ≤ m)

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder

end FUSSFACES

end
