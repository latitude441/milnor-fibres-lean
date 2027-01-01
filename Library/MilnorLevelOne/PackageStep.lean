/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.GermsOnMirrors
public import Library.MilnorLevelOne.LiftedMap
public import Library.MilnorLevelOne.VertexStars

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace ODDPLAN
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M (IsCl Fcs Fct Enu cl rv)
open _root_.PERC (Joint)
open _root_.TUBE (Vx Lab FamC FamF InvF Same RotM)
open _root_.HOLM (FlatCo HolFormm)

/-- **The induction on the rank.** For the levels in `E` (all at least 2) and any property `X`: UNIT_PAIR gives the package in every rank `≥ 2` and the period theorem in every rank. COVER, GERM and EXTEND are theorems; STAR, LIFT and the package in rank one are hypotheses here and are filled in below. -/
theorem plan_pkg (X : BProp) (E : ℕ → Prop) (hE : ∀ m, E m → 1 ≤ m) (h1 : UNIT_ONE X E) (h5 : UNIT_STAR E) (h8 : UNIT_LIFT E) (hP : UNIT_PAIR X E) : ∀ (n m : ℕ), E m → PTP X m n := by
  intro n
  induction n with
  | zero => intro m _ B W _ _ M _ _ cs _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro m hm B W _ _ M _ _ cs hM hn χ st hst
    have IH : PTP X m (Fintype.card B) := fun B' W' _ _ M' _ _ cs' hM' h' χ' st' hst' => ih m hm B' W' M' cs' hM' (by omega) χ' st' hst'
    have hm2 := hE m hm
    have hm1 : 1 ≤ m := by omega
    rcases (show Fintype.card B = 0 ∨ Fintype.card B = 1 ∨ 2 ≤ Fintype.card B by omega) with h | h | h
    · exact absurd h (haveI := hM.1; Fintype.card_ne_zero)
    · exact h1 B W M cs h χ m hm st hst
    · obtain ⟨R, Hb, hB, hX, hV, h6⟩ := hP B W M cs hM h χ m hm st hst IH
      have hfam : ∃ H, FamC χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} H ∧ ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅) := by
        rcases (show Fintype.card B = 2 ∨ 3 ≤ Fintype.card B by omega) with h' | h'
        · exact h6 h'
        · obtain ⟨d, Γ, hS, hs⟩ := h5 B W M cs hM h' χ m hm st hst IH.lt R Hb hB hV
          obtain ⟨ω, p, c, x, hω, hp, -, hR, -⟩ := hB.anch
          have hu : ∀ j, uS χ m j ≠ 0 := fun j => by unfold uS; split_ifs <;> simp
          obtain ⟨⟨H, G, a1, a2, -⟩, -⟩ := ODDEND.unitProof_ODDEND B W M cs hM h' χ m hm1 st hst ω hω p hp (uS χ m) hu R hB.real hR d Γ Hb hS ⟨hB.tube, hB.fit, hs⟩
          exact ⟨H, a1, a2⟩
      obtain ⟨H, a1, a2⟩ := hfam
      obtain ⟨T, t1, t2, t3⟩ := family_of_clusters cs hM χ hm1 hst a1 a2
      obtain ⟨G, hG⟩ := cover_ge_two B W M cs hM h χ m hm2 st hst R hB.real T t1 t2
      obtain ⟨Φ, f1, f3, f2⟩ := h8 B W M cs hM h χ m hm st hst R Hb hB hV T G hG t3
      obtain ⟨Φ', ⟨k1, k2⟩, -⟩ := EXTENDM.unitProof_EXTENDM B W M cs hM χ m hm2 st hst Φ ⟨f1.winv, f1.per⟩ (fun e he => (f1.cham e).1 he) (germ_ge_two B W M cs hM h χ m hm2 st hst R Hb hB hV Φ f1 f2)
      refine ⟨R, Hb, Φ, hB, hX, hV, f1, fun e C y f A x hA hx hw => ?_, f2, Φ', k1, k2⟩
      obtain ⟨g, g1, g2, g3⟩ := hG.flat (Φ e) e (f3 e) C y f A x hA hx hw
      have hc : Tendsto (fun e' : Reg cs => (Φ e', e')) (𝓝 e) (𝓝 (Φ e, e)) := (Φ.continuous.prodMk continuous_id).continuousAt
      exact ⟨g, g1, g2, (hc.eventually g3).mono fun e' h' w hw' => h' (f3 e') w hw'⟩

/-- **The induction from the hypothesis `UNIT_PAIR` alone** -/
theorem goal_pkg (X : BProp) (E : ℕ → Prop) (hE : ∀ m, E m → 1 ≤ m) (h1 : UNIT_ONE X E) (h5 : UNIT_STAR E) (h8 : UNIT_LIFT E) (hP : UNIT_PAIR X E) : GOAL E := fun B W _ _ M _ _ cs hM χ m hm st hst => by
  obtain ⟨R, Hb, Φ, h⟩ := plan_pkg X E hE h1 h5 h8 hP (Fintype.card B + 1) m hm B W M cs hM (Nat.lt_succ_self _) χ st hst
  exact h.hol

/-- BELTS for the constructed pair, `m` odd -/
theorem beltsP_std : UNIT_BELTSP IsStd fun m => Odd m ∧ 1 ≤ m := fun B W _ _ M _ _ cs hM h2 χ m hm st hst => by
  obtain ⟨R, Hb, h1, h⟩ := BELTM.belts_std (cs := cs) (χ := χ) (st := st) hM h2 hm.1 hst
  exact ⟨R, Hb, h1, fun _ => h⟩

/-- the weak form, for the goal -/
theorem goal_odd_pair (h1 : UNIT_ONE IsStd fun m => Odd m ∧ 1 ≤ m) (h4 : UNIT_VERTEXP IsStd fun m => Odd m ∧ 1 ≤ m) (h6 : UNIT_RANK2P IsStd fun m => Odd m ∧ 1 ≤ m) : GOAL fun m => Odd m ∧ 1 ≤ m :=
  goal_pkg IsStd _ (fun m h => h.2) h1 star_odd LIFTM.unitProof_LIFTM_odd (pair_of beltsP_std h4 h6)
end ODDPLAN
end K1
