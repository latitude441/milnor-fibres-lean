/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexParts

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open Topology Filter

namespace MOVEU
open _root_.MOVEU hiding unitProof_MOVE
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP TIMES
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.PERC (Joint)
open _root_.TUBE (Lab)
open _root_.LINKM (va vt)
open _root_.ODDPLAN (vray)

section Mv
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
end Mv

/-- **MOVE.** -/
theorem unitProof_MOVE : VTX.UNIT_MOVE := fun B W _ _ M _ _ cs hM χ m hm st hst R Hb hR i Θ s hV hS =>
  ⟨cu cs Θ (Fw χ (va χ i).1), pre_u χ hM hst hR _ (vray_va χ i) hV, seed_u χ hM hst _ (vray_va χ i) (by
    have h3 : (va χ i).2 = i := by unfold LINKM.va; split_ifs <;> rfl
    unfold lv; rw [h3]) hS⟩
end MOVEU
end K1
