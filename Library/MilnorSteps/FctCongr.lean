/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RegRg
public import Library.MilnorSteps.TurnSmul

@[expose] public section


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open SOLM (IsSolm)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

open ODDPLAN (uS)

open Z3Wall (Tq)

open Set (Icc)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

/-- the loop `T_j` based at `C`: the path `κ` back to `int St(O)`, the turn `γ` with the join in `int St(s_j O)`, and `s_j κ` -/
noncomputable def lpC (cs : CoxeterSystem M W) (m : ℕ) (j : B) (κ γ : ℝ → V × V) (s : ℝ) : V × V :=
  if s ≤ 1 then κ (1 - s) else if s ≤ 2 then γ ((s - 1) * ((m + 1) * Real.pi + 1)) else FUSSRAY.wL cs (cs.simple j) (κ (s - 2))

end A

end PLZ5
