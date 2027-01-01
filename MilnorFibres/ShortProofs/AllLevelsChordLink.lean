/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.ConjZp
import all Library.MilnorTools.HopfGeTwo
import all Library.MilnorTools.PcSwOne
import all Library.MilnorTools.RhoSimple
public import MilnorFibres.ShortProofs.AllLevelsPaths
public import Library.MilnorLevels.LevelOneReduction

@[expose] public section

/-!
# The link of a vertex and the rows of the rotation, for every level `m ≥ 1`

The proofs below are those of the theorems for `m ≥ 2` with the same names (without `LV1.`), with the changes that `m = 1` needs. They are steps for `AppendixAllLevels.lean` and `RetractAllLevels.lean`, which have the statements and the words. The complete fan is `LEVONE.kx_fan`.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
namespace LV1
/-- the complete fan of the doubled cluster complex, for every level `m ≥ 1`: the library theorem `LEVONE.kx_fan` -/
theorem MILROT.kx_fan {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) :
    ∃ Φ, FUSSRED.IsFussFan cs χ m Φ := LEVONE.kx_fan hM χ hm2
end LV1

port_deps MilnorFibres.LoopProjection.chordLink

port_deps FUSSFAN.p_rot
open _root_.FUSSFAN in
/-- the rotation rows for every `m ≥ 1`, with the fan of `LEVONE.kx_fan` -/
theorem LV1.FUSSFAN.p_rot : LV1.FUSSFAN.ROT := by
  intro B W _ _ M _ _ cs hM χ m hm D H
  obtain ⟨Φ, h1⟩ := LEVONE.kx_fan hM χ hm
  exact FUSSRED.unitProof_FUSSRED.1 B W M cs hM χ m (by omega) Φ h1 D H

port_deps MILROT.real_rowsM
namespace LV1.MILROT
open _root_.MILROT
open Module F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY ROTHTY
open scoped ContinuousMap
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
section
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}
include hχ in
theorem real_rowsM (hm : 1 ≤ m) (D : Set Q.G) (H : Set (ℕ × Q.G)) {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (L : eigS χ m (fixSet Q.cs D) H ≃ₗ[ℝ] N) :
    Nonempty (P7C55S.Realization (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) ≃ₕ
      ↥{x : N | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL Q.cs χ m, ((L.symm x : eigS χ m (fixSet Q.cs D) H) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) ∈ coneOf (fun v => ray χ m false v) s}) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Φ, hF⟩ := LEVONE.kx_fan Q.irr χ hm
  let H' : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H
  have hD : (fun g => R3EVEN.fuAct Q.cs g) '' D ∪ rotT χ m '' H = rotT χ m '' H' := by
    rw [Set.image_union, Set.image_image]; rfl
  have hK : orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H) = orbitS (P1OF.cpfL Q.cs χ m) (rotT χ m '' H') := by
    rw [FUSSRED.orbitS_part (FUSSRED.mem_on Q hχ hm1 D), hD]
  let ℋ : Set ((FUSSRED.Cop Bool (FussVtx Q.B) → FUSSRED.Cop Bool (FussVtx Q.B)) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) :=
    (fun p => (FUSSRED.lft fun _ => rotT χ m p, FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2)) '' H'
  have hT := traceS hF.1 ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact FUSSRED.ray_row' Q hχ hm1 b p (FUSSRED.fan_vert Q hχ hm1 hF hc ha))
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact FUSSRED.fan_rot Q hF p hc)
  have e1 : Prod.fst '' ℋ = FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = eigS χ m (fixSet Q.cs D) H := by
    ext z
    rw [fix_iff, mem_eigS, FUSSRED.mem_YC]
    constructor
    · intro h
      have h' : ∀ p ∈ H', FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2 z = z := fun p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun g hg => ?_, fun p hp => (FUSSRED.lin_fix Q _ _ z).1 (h' p (Or.inr hp))⟩
      have := (FUSSRED.lin_fix Q _ _ z).1 (h' (0, g) (Or.inl ⟨g, hg, rfl⟩))
      rw [this]; unfold FUSSRED.ang; rw [rotL_apply]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine (FUSSRED.lin_fix Q _ _ z).2 ?_
      rcases hp with ⟨g, hg, rfl⟩ | hp
      · rw [h1 g hg]; unfold FUSSRED.ang; rw [rotL_apply]; simp
      · exact h2 p hp
  rw [e1, e2] at hT
  have hcx := cpf_cx Q hχ hm1
  have i0 := half_eqM (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 false
  rw [FUSSRED.at_const, ← hK] at i0
  have hKc : IsComplex (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) := hK ▸ orbitS_isComplex hcx
  obtain ⟨e⟩ := half_real hT hKc (FUSSRED.atomEmb false) i0 L
  have e3 : Kc (orbitSum fun a : FUSSRED.Cop Bool (FussVtx Q.B) => ray χ m a.cp a.vx) (orbitS Φ (FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H'))))
      (FUSSRED.hf Φ ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) false) L =
      {x : N | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL Q.cs χ m, ((L.symm x : eigS χ m (fixSet Q.cs D) H) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) ∈ coneOf (fun v => ray χ m false v) s} := by
    ext x
    refine and_congr Iff.rfl ?_
    refine (orb_cone hF.1 _ hT (L.symm x).2).trans (exists_congr fun s => and_congr (hF.2.1 false s) ?_)
    exact cone_image (fun a : FUSSRED.Cop Bool (FussVtx Q.B) => ray χ m a.cp a.vx) false s _
  rw [e3] at e
  exact ⟨e⟩
end
end LV1.MILROT
namespace LV1.MilnorFibres.LoopProjection
open Topology Filter
open _root_.F1
open _root_.F16 hiding Compat
open _root_.F18
open _root_.F74
open _root_.CLJUMP hiding c0_c0 ep normal
open _root_.CLSTAB
open _root_.CLCHART hiding Reach
open _root_.VIII10A hiding exch win_ex
open _root_.CLHALF hiding PP lab
open _root_.CLFOLDOPP
open _root_.FUSSPL
open _root_.VIII11M hiding Cp GK_one K_row fcs_vtx fct_ex fct_uniq g1 p114 sq_eq two_h win_ex
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 WF cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FANVM hiding WF_F WF_V at_of_lnk co_iff fib fibre flat_all flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n pz_ray reg_fan tA_n wallF_lk wall_mem y_n
open K1.FANVM
open _root_.EXTENDM hiding QL_lin UNIT_EXTENDM aff_tr aff_ze al ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero pv ray_good real_id rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow
open K1.EXTENDM
open _root_.HOMEON hiding at_W lab off_open psi_W pt_ex symW
open K1.HOMEON
open _root_.CONFN hiding Gp
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open K1.ENDN

open _root_.MilnorFibres.LoopProjection
open _root_.PLZ5
open TUBE (WallF Vx)
open LINKM (Star ph FACETS LABELS WALLS Pts lv0 lv1 lv_it up_it sh_m1 cl_up)
open Set (Icc)

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance  high] cdec
local notation "PP" => MP hM χ hm2 hst
theorem chordLink {n₀ n₁ k₀ k₁ : ℕ} {A C : Finset Cl}
    (hA : A ∈ (PP).F) (hC : C ∈ (PP).F)
    (ha : STARM.Lst A (Vp χ st m n₀ n₁)) (hc : STARM.Lst C (Vp χ st m k₀ k₁))
    (hsame : (n₀ = k₀ ∧ (k₁ = n₁ ∨ k₁ = n₁ + 1)) ∨
      (n₁ = k₁ ∧ (k₀ = n₀ ∨ k₀ = n₀ + 1))) :
    (PP).lk A C := by
  have aa : LK χ st m A A := (PP).self hA
  have cc : LK χ st m C C := (PP).self hC
  refine ⟨aa.1, cc.1, fun v hv w hw => ?_⟩
  obtain ⟨l, rfl⟩ := (ha.2 v).1 hv
  obtain ⟨j, rfl⟩ := (hc.2 w).1 hw
  by_cases h : Vp χ st m n₀ n₁ l = Vp χ st m k₀ k₁ l
  · rw [h]
    exact cc.2.2 _ (hc.mem l) _ (hc.mem j)
  by_cases h' : Vp χ st m n₀ n₁ j = Vp χ st m k₀ k₁ j
  · rw [← h']
    exact aa.2.2 _ (ha.mem l) _ (ha.mem j)
  have step : (Xp χ st k₀ k₁ j).1 - (Xp χ st n₀ n₁ l).1 = χ.order := by
    rw [placeTime hM χ hst, placeTime hM χ hst]
    rcases hsame with (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact absurd rfl h
    · have h₁ : χ.colour l = true := by
        by_contra hn
        exact h (by simp only [Vp, Xp, hn, Bool.false_eq_true, ite_false])
      have h₂ : χ.colour j = true := by
        by_contra hn
        exact h' (by simp only [Vp, Xp, hn, Bool.false_eq_true, ite_false])
      rw [ite_eq_left h₂, ite_eq_left h₁]
      push_cast
      ring
    · exact absurd rfl h
    · have h₁ : χ.colour l ≠ true := fun e => h (by simp only [Vp, Xp, e, ite_true])
      have h₂ : χ.colour j ≠ true := fun e => h' (by simp only [Vp, Xp, e, ite_true])
      rw [ite_eq_right h₂, ite_eq_right h₁]
      push_cast
      ring
  have hlen := K1.VIII11M.two_h hM χ hm2
  refine ⟨_, _, (1 : W), placeValid hM χ hst n₀ n₁ l, placeValid hM χ hst k₀ k₁ j,
    by rw [step]; positivity, by omega, ?_, ?_, Or.inl step.le⟩
  · rw [map_one] <;> rfl
  · rw [map_one] <;> rfl

/- Interpolating the two lists of ray coefficients commutes with projection.
This formulation allows arbitrary nonnegative coefficients. In particular
it applies with the two weights 1 - t and t on the moving colour. -/
end
end LV1.MilnorFibres.LoopProjection
