/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EGamGam
public import Mathlib

@[expose] public section

/-!
# The geometric representation is multiplicative, and rank two

HAND PROOF. `Two` is the definition of a colouring in rank two: `i0 d` is the one simple root of the colour `d`. `grp_mul` says that `(u v) x = u (v x)` in the geometric representation; this is the statement that the representation is a homomorphism
(`geometricRepresentation_mul_apply`), written for the action `grp` of a Coxeter factor.

FIDELITY. A support file. It states no printed result.
-/

section ModW2

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section RankTwo

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- One simple root of each colour, and no other. -/
def Two (i0 : Bool → Q.B) : Prop := ∀ d j, Q.chi.colour j = d ↔ j = i0 d

variable {Q m} {i0 : Bool → Q.B} (h2 : Two Q i0)

include h2

omit h2 in
theorem grp_mul (u v : Q.G) (x : Q.B →₀ ℝ) : grp Q (u * v) x = grp Q u (grp Q v x) := F16.Glue.geometricRepresentation_mul_apply Q.cs u v x

end RankTwo

end QGFlats

end ModW2
