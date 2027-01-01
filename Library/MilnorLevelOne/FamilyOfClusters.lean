/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FullTubes

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace ODDPLAN
open _root_.ODDPLAN hiding family_of_clusters
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M (IsCl Fcs Fct Enu cl rv)
open _root_.PERC (Joint)
open _root_.TUBE (Vx Lab FamC FamF InvF Same RotM)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.HREALM (IsRealFormm)
open _root_.HOLM (FlatCo HolFormm)
open _root_.SOLM (IsSolm)

section Base
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
end Base

section Letters
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
end Letters

section Close
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- tubes on all clusters give tubes on all facets that do not see the group element (`TUBE`, the part DESC) -/
theorem family_of_clusters (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B} (hst : IsSt cs χ st) {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb H : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
    (a1 : FamC χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} H) (a2 : ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅)) :
    ∃ T, FamF χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) (Fcs χ st m) T ∧ InvF cs (Fcs χ st m) T ∧ Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T := by
  obtain ⟨hda, -, hD, -⟩ := TUBE.unitProof_TUBE cs hM χ m hm st hst
  obtain ⟨hD1, -⟩ := hD (Orb cs) (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} fun C hC => hC
  obtain ⟨G, c1, c2, c3⟩ := hD1 H a1
  have hUp : TUBE.Up χ st m {C | IsCl χ st m C} = Fcs χ st m := by
    ext A
    have := hda.2.2.2.2.2.1 A
    rw [← this]
    exact ⟨fun ⟨C, _, h⟩ => ⟨C, h⟩, fun ⟨C, h⟩ => ⟨C, h.1, h⟩⟩
  rw [hUp] at c1 c2
  refine ⟨G, c1, c2, ?_⟩
  rintro D ⟨s, rfl⟩ A y f hA p q hp hq
  rw [← a2 s]
  exact c3 _ (PERC.joint_cl hM χ hm hst s ∅) A y f hA p q hp hq
end Close
end ODDPLAN
end K1
