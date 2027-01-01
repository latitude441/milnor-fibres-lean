/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.RankTwoStep
public import Library.MilnorLevelOne.EulerCoordinate

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000
open Topology Filter

namespace VSEC
open _root_.VSEC
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSOL (RR mem_RR simple_RR)
open _root_.CLHREAL (wa wa_eq wC wC_cv pr_wC)
open _root_.FUSSLINK (pcs pchi Comps em)
attribute [local instance] FUSSLINK.setFin
attribute [local instance high] Finset.decidableDforallFinset

section A
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}
local notation "gf" => F16.CoxeterMatrix.geometricForm
local notation "σ" => F16.CoxeterSystem.geometricRepresentation
end A
end VSEC

namespace VTX
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Loc
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h ub
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.TUBE (WallF Vx Lab)
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **THE JOIN**: the section, REGK, EXT, ASM and MOVE give a chart at every place, for the constructed belts, from the package of the smaller ranks -/
theorem vertexP_of_units (h0 : UNIT_SEC) (h1 : UNIT_REGK) (h2 : UNIT_EXT) (h6 : UNIT_ASM) (h7 : UNIT_MOVE) : UNIT_VERTEXP IsStd fun m => Odd m ∧ 1 ≤ m := fun B W _ _ M _ _ cs hM hB χ m hm st hst IH R Hb hH hX => by
  have hm2 : 1 ≤ m := hm.2
  have hm1 : 1 ≤ m := by omega
  have key : ∀ i, ∃ Θ, VChart cs χ st m R Hb (va χ i) Θ := fun i => by
    obtain ⟨r, P, hP⟩ := FUSSLINK.comps_exist M {i}
    have hs0 : ∀ c, ∃ s' : P c → P c, IsSt (pcs cs (P c)) (pchi χ (P c)) s' := fun c => (FLATCHARTS.unitProof_FLATCH3 (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) 2 (by norm_num)).1.exists
    choose s' hs using hs0
    obtain ⟨κ, τ, hLa, hC, hF, hW⟩ := (LINKM.unit_linkm B W M cs hM χ m hm1 st hst).2 i r P hP s' hs
    obtain ⟨R', Φ, z, t, p, hS, hL, hk⟩ := h1 B W M cs hM hB χ m hm.1 hm2 st hst IH R Hb hH hX i r P hP s' hs κ τ hLa hC hF hW
    obtain ⟨ξ, hξ⟩ := h0 B W M cs χ m R i r P hP R' z t p hL
    obtain ⟨k, hR, hN, s, hsv, hse⟩ := hk ξ hξ
    have hE := h2 B W M cs hM χ m hm2 st hst R hH.real i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hR hN
    obtain ⟨Θ, hΘ, hsd⟩ := h6 B W M cs hM χ m hm2 st hst R Hb hH.real i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hR hE
    obtain ⟨Θ', hΘ', hse'⟩ := h7 B W M cs hM χ m hm2 st hst R Hb hH.real i Θ s hΘ (hsd s hse)
    obtain ⟨-, -, -, -, hpl⟩ := LINKM.va_rep hM χ hm1 hst i
    obtain ⟨Θ'', h, -⟩ := VBELT.vchart_of_seed hM χ hm2 hst hH hpl hΘ' hsv hse'
    exact ⟨Θ'', h⟩
  have hbs := TIMES.unitProof_STDSHIFT B W M cs hM hB χ m hm1 st hst R Hb hX
  refine TIMES.unitProof_TIMES B W M cs hM χ m hm1 st hst R Hb hH hbs fun v hv h => ?_
  obtain ⟨Θ, hΘ⟩ := key v.2
  rcases place_va χ hv h with e | e
  · rw [e]; exact ⟨Θ, hΘ⟩
  · rw [e]; exact ⟨_, TIMES.chart_mv χ hM hm1 hst hH (TIMES.bs_one hbs) hΘ⟩

/-- **THE ODD LEVELS FROM FOUR UNITS**: REGK, EXT, ASM and MOVE give the period theorem at all odd levels `m ≥ 3` -/
theorem goal_odd_of_units (h1 : UNIT_REGK) (h2 : UNIT_EXT) (h6 : UNIT_ASM) (h7 : UNIT_MOVE) : GOAL fun m => Odd m ∧ 1 ≤ m := goal_odd_of_vertexP (vertexP_of_units unitProof_SEC h1 h2 h6 h7)
end VTX
end K1
