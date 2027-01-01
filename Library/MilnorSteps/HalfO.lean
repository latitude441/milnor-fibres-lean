/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RpCont
public import Library.MilnorSteps.LoopsExist

@[expose] public section


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open Set (Icc)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

/-- the number of the last facet -/
def nQ (m : ℕ) (σ : Bool) : ℕ := if σ = true then (m + 1) / 2 else m / 2

/-- the end of the path: a point of `C` (`σ = false`) or of `ζ^(-m) C` (`σ = true`) -/
noncomputable def chE (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (y : B → ℝ) : V × V := if σ = true then chZ χ m y else chP M y

end A

end PLZ5
