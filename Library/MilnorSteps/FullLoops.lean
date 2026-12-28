/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.LoopsHtpy

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.all false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open CLHREAL (wC)

open ODDPLAN (uS)

open Set (Icc)

local notation "I" => unitInterval

/-- the factor of the end point of the path: `1` for the first line of (eq:QC), `ζ^(-m)` for the second -/
noncomputable def zq {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (σ : Bool) : ℂ := if σ = true then Complex.exp ((-(Real.pi * m / ((m : ℝ) * χ.order + 2)) : ℝ) * Complex.I) else 1

end PLZ5
