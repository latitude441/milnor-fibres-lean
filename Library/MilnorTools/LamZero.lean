/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CAContI
public import Library.MilnorTools.RegOff

@[expose] public section

/-!
# The chart of a facet as a complex vector

HAND PROOF. `QT A z` is the vector of the coordinates of the point `z`, a pair (real part, imaginary part), at the vertices of the facet `A`. `QT_eq`: the general formula `QU_eq` gives each coordinate as (real part) + i (imaginary part), and only the order of the factors in
`i y` is changed. `QT_re`: so the real part of the coordinate at the vertex `a` is the value at `z` of the piecewise linear function `psiV` of `a`; this is the definition of the real part of the chart.

FIDELITY. A support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

open Topology Filter

namespace COVERTUBEM

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open COVERM (IsFlatm)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

noncomputable def QT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)) : A → ℂ := fun a => QU χ st m A z a

end Def

end COVERTUBEM

namespace COVERTUBEM

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP COVA COVERM

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open CLMAXI (rv rv_emb ev_iff real_mat)

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ : (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) → (A → ℂ) → Orb cs}

/-- the chart as a pair of real vectors -/
theorem QT_eq (A : Finset Cl) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : A) : QT cs χ st m A z a = (((Q (MP hM χ hm2 hst) A z).1 a : ℝ) : ℂ) + (((Q (MP hM χ hm2 hst) A z).2 a : ℝ) : ℂ) * Complex.I := by
  unfold QT; rw [QU_eq hM χ hm2 hst]; show _ + Complex.I * _ = _ + _ * Complex.I; rw [mul_comm Complex.I]; rfl

include hM hm2 hst in
theorem QT_re (A : Finset Cl) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : A) : (QT cs χ st m A z a).re = psiV χ st m z a := by
  rw [QT_eq hM χ hm2 hst]; simp [Q]; rfl

end Prf

end COVERTUBEM
