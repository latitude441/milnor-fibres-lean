/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.FlatSpan
import all Library.MilnorSteps.InnConst
import all Library.MilnorSteps.LoopsExist
import all Library.MilnorSteps.PlFct
import all Library.MilnorSteps.QuoHty
import all Library.MilnorSteps.RpCont
import all Library.MilnorSteps.RpUniq
import all Library.MilnorSteps.WallVal
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.FlatHomeo
import all Library.MilnorTools.FlatOfCoord
import all Library.MilnorTools.FrameSymm
import all Library.MilnorTools.PerRegOfHolFormm
import all Library.MilnorTools.ReDual
import all MilnorFibres.ShortProofs.BaseLoops
public import MilnorFibres.ShortProofs.AllLevelsRings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The joining paths of formula (A.17) for every level `m ≥ 1`

The proofs below are those of the theorems for `m ≥ 2` with the same names (without `LV1.`), with the changes that `m = 1` needs. They are steps for `AppendixAllLevels.lean` and `RetractAllLevels.lean`, which have the statements and the words.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

port_deps MilnorFibres.BaseLoops.path_sector MilnorFibres.BaseLoops.ray_value
namespace LV1.PLZ5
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
open _root_.HOMEON hiding at_W lab off_open psi_W pt_ex symW
open K1.HOMEON
open _root_.CONFN hiding Gp
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open K1.ENDN
open _root_.EXTENDM hiding QL_lin UNIT_EXTENDM aff_tr aff_ze al ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero pv ray_good real_id rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow
open K1.EXTENDM

open _root_.PLZ5 hiding norm_one
open _root_.MilnorFibres.BaseLoops LV1.MilnorFibres.BaseLoops
open STARM (Lst)
open SOLM (IsSolm)
open Set (Icc)
open ODDPLAN (uS)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
local notation "PP" => MP hM χ hm2 hst
private theorem moving (σ : Bool) (l : B) : l ∈ mvF χ σ ↔ χ.colour l = !σ := by
  simp [mvF]

private theorem path_target (σ : Bool) (y : B → ℝ) : ZQ χ m σ y m = chE χ m σ y := by
  unfold ZQ chE aQ
  cases σ <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [chP_pC]; congr 1; funext l; split_ifs <;> simp
  · rw [chZ_pC]; congr 1; funext l; split_ifs <;> rfl

include hM hst hm2 in
/-- the facets on the way, up to the last one -/
theorem _root_.LV1.MilnorFibres.BaseLoops.path_facet (σ : Bool) {p : ℕ} (hp : p ≤ m) : vs (bQ χ st m σ p) ∈ (PP).F ∧ Lst (vs (bQ χ st m σ p)) (bQ χ st m σ p) := by
  rcases Nat.lt_or_ge p m with h | h
  · obtain ⟨⟨f1, f2, -⟩, -⟩ := b_step hM χ hm2 hst σ (p := p) h; exact ⟨f1, f2⟩
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    obtain ⟨⟨-, -, f3, f4⟩, -⟩ := b_step hM χ hm2 hst σ (p := q) hp; exact ⟨f3, f4⟩

include hM hst hm2 in
theorem _root_.LV1.MilnorFibres.BaseLoops.path_sector (σ : Bool) {x : B → ℝ} (hx : ∀ l, 0 ≤ x l) {p : ℕ} (hp : p ≤ nQ m σ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) m) (h1 : 2 * p - 1 ≤ s) (h2 : s ≤ 2 * p + 1) : ZQ χ m σ x s ∈ Stc χ st m (vs (bQ χ st m σ p)) := by
  have hpm : p ≤ m := by unfold nQ at hp; split_ifs at hp <;> omega
  obtain ⟨f1, f2⟩ := path_facet hM χ hm2 hst σ hpm
  have b0 : FUSSRAY.bt false = 0 := rfl
  have b1 : FUSSRAY.bt true = 1 := rfl
  unfold ZQ
  cases σ
  · by_cases h : 2 * (p : ℝ) ≤ s
    · obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-(m : ℤ) + 2 * p) (t := s - 2 * p) (by linarith) (by linarith)
      refine (diagonal_chart hM χ hm2 hst f1 f2 hx (c := fun l => if χ.colour l = true then c else 1) (d := fun l => if χ.colour l = true then d else 0) (fun l => by split_ifs; exacts [c0, zero_le_one]) (fun l => by split_ifs; exacts [d0, le_rfl]) fun l => ?_).1
      rw [ray_b hM χ hm2 hst false (by omega), ray_b hM χ hm2 hst false (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [rp_phv]; simp
      · rw [add_zero, ← hcd]; congr 2; push_cast; ring
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := by
        rcases Nat.eq_zero_or_pos p with rfl | h0
        · exact absurd (by simpa using hs.1) h
        · exact ⟨p - 1, by omega⟩
      push_cast at h h1 h2
      obtain ⟨⟨k1, k2, k3, k4⟩, k5, -⟩ := b_step hM χ hm2 hst false (p := q) (by omega)
      obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-(m : ℤ) + 2 * q + 1) (t := s - (2 * q + 1)) (by linarith) (by linarith)
      refine linked_chart hM χ hm2 hst (by simpa using k5) k4 k2 hx (c := fun l => if χ.colour l = true then d else 1) (d := fun l => if χ.colour l = true then c else 0) (fun l => by split_ifs; exacts [d0, zero_le_one]) (fun l => by split_ifs; exacts [c0, le_rfl]) fun l => ?_
      rw [ray_b hM χ hm2 hst false (by omega), ray_b hM χ hm2 hst false (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [rp_phv]; simp
      · rw [add_comm (d • _)]
        have := hcd (ω l)
        rw [show -(m : ℤ) + 2 * ((q + 1 : ℕ) : ℤ) + 0 = -(m : ℤ) + 2 * q + 1 + 1 by push_cast; ring, ← this]; congr 2; push_cast; ring
  · by_cases h : s ≤ 2 * (p : ℝ)
    · obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-2 * (p : ℤ)) (t := 2 * p - s) (by linarith) (by linarith)
      refine (diagonal_chart hM χ hm2 hst f1 f2 hx (c := fun l => if χ.colour l = true then 1 else c) (d := fun l => if χ.colour l = true then 0 else d) (fun l => by split_ifs; exacts [zero_le_one, c0]) (fun l => by split_ifs; exacts [le_rfl, d0]) fun l => ?_).1
      rw [ray_b hM χ hm2 hst true (by omega), ray_b hM χ hm2 hst true (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [add_zero, ← hcd]; congr 2; push_cast; ring
      · rw [rp_phv]; simp
    · have hp1 : p + 1 ≤ m := by
        have h3 : 2 * (p : ℝ) < m := lt_of_lt_of_le (not_le.1 h) hs.2
        have h4 : 2 * p < m := by exact_mod_cast h3
        omega
      obtain ⟨⟨-, -, f3, f4⟩, f5, -⟩ := b_step hM χ hm2 hst true hp1
      obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-2 * (p : ℤ) - 1) (t := 2 * p + 1 - s) (by linarith) (by linarith)
      refine linked_chart hM χ hm2 hst (by simpa using f5) f2 f4 hx (c := fun l => if χ.colour l = true then 1 else d) (d := fun l => if χ.colour l = true then 0 else c) (fun l => by split_ifs; exacts [zero_le_one, d0]) (fun l => by split_ifs; exacts [le_rfl, c0]) fun l => ?_
      rw [ray_b hM χ hm2 hst true (by omega), ray_b hM χ hm2 hst true (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [add_comm (d • _)]
        have := hcd (ω l)
        rw [show -2 * ((p + 1 : ℕ) : ℤ) + 1 = -2 * (p : ℤ) - 1 by push_cast; ring, show -2 * (p : ℤ) + 0 = -2 * (p : ℤ) - 1 + 1 by ring, ← this]; congr 2; push_cast; ring
      · rw [rp_phv]; simp

include hM hst hm2 in
theorem _root_.LV1.MilnorFibres.BaseLoops.ray_value' (σ : Bool) {x : B → ℝ} (hx : ∀ l, 0 ≤ x l)
    {p : ℕ} (hp : p ≤ m) {s : ℝ} (d : ℕ) (hd : d ≤ 1)
    (hs : s = if σ = true then 2 * (p : ℝ) - d else 2 * (p : ℝ) + d) :
    AtC χ st m (vs (bQ χ st m σ p)) (bQ χ st m σ p) (ZQ χ m σ x s)
      fun l => x l * (if l ∈ mvF χ σ ∧ d = 1 then Complex.I else 1) := by
  obtain ⟨hF, hL⟩ := path_facet hM χ hm2 hst σ hp
  have r := diagonal_chart hM χ hm2 hst hF hL hx
    (θ := fun l => al χ m * aQ χ m σ s l)
    (c := fun l => if l ∈ mvF χ σ ∧ d = 1 then 0 else 1)
    (d := fun l => if l ∈ mvF χ σ ∧ d = 1 then 1 else 0)
    (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) fun l => by
      rw [ray_b hM χ hm2 hst σ (by omega), ray_b hM χ hm2 hst σ (by omega),
          show FUSSRAY.bt false = 0 from rfl, show FUSSRAY.bt true = 1 from rfl, hs]
      unfold aQ
      simp only [moving]
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
        cases σ <;> cases hcol : χ.colour l <;>
        simp [rp_phv] <;> congr 2 <;> push_cast <;> ring
  refine ⟨r.1, fun l => (r.2 l).trans ?_⟩
  dsimp only; split_ifs <;> simp

include hM hst hm2 in
theorem _root_.LV1.MilnorFibres.BaseLoops.end_chart (σ : Bool) {y : B → ℝ} (hy : ∀ l, 0 < y l) :
    AtC χ st m (vs (bQ χ st m σ (nQ m σ))) (bQ χ st m σ (nQ m σ)) (chE χ m σ y)
      fun l => y l * (if l ∈ mvF χ σ ∧ m % 2 = 1 then Complex.I else 1) := by
  rw [← path_target]
  refine ray_value' hM χ hm2 hst σ (fun l => (hy l).le) (p := nQ m σ) (s := m)
    (by unfold nQ; split_ifs <;> omega) (m % 2) (by omega) ?_
  split_ifs with h
  · have e : m + m % 2 = 2 * nQ m σ := by unfold nQ; rw [if_pos h]; omega
    have : (m : ℝ) + ((m % 2 : ℕ) : ℝ) = 2 * nQ m σ := by exact_mod_cast e
    linarith
  · exact_mod_cast (show m = 2 * nQ m σ + m % 2 by unfold nQ; rw [if_neg h]; omega)
end
end LV1.PLZ5

port_deps MilnorFibres.BaseLoops.qc_path_new
namespace LV1.PLZ5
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
open _root_.HOMEON hiding at_W lab off_open psi_W pt_ex symW
open K1.HOMEON
open _root_.CONFN hiding Gp
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open K1.ENDN
open _root_.EXTENDM hiding QL_lin UNIT_EXTENDM aff_tr aff_ze al ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero pv ray_good real_id rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow
open K1.EXTENDM

open _root_.PLZ5 hiding norm_one
open _root_.MilnorFibres.BaseLoops LV1.MilnorFibres.BaseLoops
open STARM (Lst)
open SOLM (IsSolm)
open Set (Icc)
open ODDPLAN (uS)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
local notation "PP" => MP hM χ hm2 hst
private theorem basis_eval (l : B) (y : B → ℂ) :
    ∑ i, ((Pi.single l 1 : B → ℝ) i : ℂ) * y i = y l := by
  rw [Finset.sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
    (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same]
  simp

private theorem interval_mul {E t : ℝ} (h : 0 ≤ E) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * E ∈ Icc 0 E :=
  ⟨mul_nonneg ht.1 h, (mul_le_of_le_one_left h ht.2)⟩

private theorem base_labels (st : B → B) (m : ℕ) :
    OF cs χ st m = vs (vO cs χ st m) := by
  ext v
  unfold OF
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l, -, rfl⟩; exact mem_vs _ l
  · intro h; obtain ⟨l, rfl⟩ := vs_mem h; exact ⟨l, Finset.mem_univ l, rfl⟩

private theorem pair_sign (F : Finset B) (N : ℕ) (l : B) :
    (sgF F)^[N] (Pi.single l 1) = Pi.single l (if l ∈ F then (-1 : ℝ) ^ N else 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    unfold sgF
    by_cases hi : i = l
    · subst i
      simp only [Pi.single_eq_same]
      split_ifs <;> ring
    · simp [Pi.single_eq_of_ne hi]

private theorem chamber_phase (σ : Bool) (l : B) : (((if l ∈ mvF χ σ then (-1) ^ nQ m σ else 1 : ℝ) : ℂ)) * (if l ∈ mvF χ σ ∧ m % 2 = 1 then Complex.I else 1) = QCc χ m σ l := by
  unfold QCc nQ
  simp only [moving]
  have rem : (if m % 2 = 1 then Complex.I else 1) = Complex.I ^ (m % 2) := by
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with e | e <;> simp [e]
  have pairs (p : ℕ) : Complex.I ^ (2 * p) = (-1) ^ p := by rw [pow_mul, Complex.I_sq]
  cases σ <;> cases hc : χ.colour l <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, reduceCtorEq, true_and, false_and, ite_true, ite_false] <;> push_cast <;> try simp
  · have g (a : ℂ) : (if m % 2 = 1 then a * Complex.I else a) = a * (if m % 2 = 1 then Complex.I else 1) := by split_ifs <;> simp
    rw [g, rem, ← pairs, ← pow_add, Nat.div_add_mod]
  · have g (a : ℂ) : (if m % 2 = 1 then a * Complex.I else a) = a * (if m % 2 = 1 then Complex.I else 1) := by split_ifs <;> simp
    rw [g, rem]
    have e : Complex.I ^ m * Complex.I ^ (m % 2) = (-1) ^ ((m + 1) / 2) := by
      rw [← pow_add, show m + m % 2 = 2 * ((m + 1) / 2) by omega, pairs]
    rw [eq_comm]
    apply inv_eq_of_mul_eq_one_left
    calc
      _ = (-1 : ℂ) ^ ((m + 1) / 2) * (Complex.I ^ m * Complex.I ^ (m % 2)) := by ring
      _ = 1 := by rw [e, ← mul_pow]; norm_num

private theorem phase_value (hM : F16.IsIrreducible M) (σ : Bool) (y : B → ℝ) (l : B) : QC χ m σ (chE χ m σ y) l = QCc χ m σ l * y l := by
  unfold QC chE
  have e : ip M (simpleRoot l) (chP M y).1 = y l := Xc_chP hM χ l y
  cases σ <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [e]
  · unfold chZ; rw [← ROTCM.rotL_add, add_neg_cancel]
    have : ROTCM.rotL B 0 (chP M y) = chP M y := by rw [ROTCM.rotL_apply]; simp
    rw [this, e]

include hM hst hm2 in
theorem _root_.LV1.MilnorFibres.BaseLoops.qc_path_new (σ : Bool) {x : B → ℝ} (hx : ∀ l, 0 < x l) :
    Continuous (fun t : ℝ => ZQ χ m σ x (t * m)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ZQ χ m σ x (t * m) ∈ CC χ m ∧ ¬ OnMir cs (ZQ χ m σ x (t * m))) ∧
    ZQ χ m σ x (0 * m) = ∑ l, x l • rv χ m false (vO cs χ st m l) ∧ Inn χ st m (OF cs χ st m) (ZQ χ m σ x (0 * m)) ∧ (∀ l, QU χ st m (OF cs χ st m) (ZQ χ m σ x (0 * m)) (vO cs χ st m l) = x l) ∧
    ZQ χ m σ x (1 * m) = chE χ m σ x ∧
    ∀ l, (∃ G, FCt χ st m (fun t => ZQ χ m σ x (t * m)) G ∧ G 0 =ᶠ[𝓝 (ZQ χ m σ x (0 * m))] fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m l)) ∧
      ∀ G, FCt χ st m (fun t => ZQ χ m σ x (t * m)) G → (G 0 =ᶠ[𝓝 (ZQ χ m σ x (0 * m))] fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m l)) →
        G 1 (chE χ m σ x) = QCc χ m σ l * x l ∧ ∀ᶠ z in 𝓝 (chE χ m σ x), ∀ y : B → ℝ, (∀ i, 0 < y i) → z = chE χ m σ y → G 1 z = QC χ m σ z l := by
  classical
  have hx' := fun l => (hx l).le
  have hal := al_pos χ m
  have hin := fun t (ht : t ∈ Icc (0 : ℝ) 1) => interval_mul (Nat.cast_nonneg m) ht
  have hZ : Continuous (ZQ χ m σ x) := pC_cont x fun l => by
    unfold aQ; split_ifs <;> fun_prop
  have hCC : ∀ s ∈ Icc (0 : ℝ) m, ZQ χ m σ x s ∈ CC χ m := fun s hs => by
    refine ⟨x, _, hx, fun l => ?_, rfl⟩
    have h1 : -m ≤ aQ χ m σ s l ∧ aQ χ m σ s l ≤ 0 := by unfold aQ; split_ifs <;> constructor <;> linarith [hs.1, hs.2]
    have h2 : -(Real.pi * m / ((m : ℝ) * χ.order + 2)) = PLZ5.al χ m * (-m) := by unfold PLZ5.al; ring
    rw [h2]
    exact ⟨mul_le_mul_of_nonneg_left h1.1 hal.le, mul_nonpos_of_nonneg_of_nonpos hal.le h1.2⟩
  have hr : ∀ s ∈ Icc (0 : ℝ) m, ¬ OnMir cs (ZQ χ m σ x s) :=
    fun s hs => cc_reg hM χ (by omega) (hCC s hs)
  have b00 := start_label hM χ hm2 hst σ
  have hN1 : nQ m σ ≤ m := by unfold nQ; split_ifs <;> omega
  have hFL : ∀ p ≤ nQ m σ, vs (bQ χ st m σ p) ∈ (PP).F ∧ Lst (vs (bQ χ st m σ p)) (bQ χ st m σ p) := fun p hp =>
    path_facet hM χ hm2 hst σ (hp.trans hN1)
  have a := start_chart hM χ hm2 hst σ hx'
  have eO := base_labels χ st m
  have hInn : Inn χ st m (OF cs χ st m) (ZQ χ m σ x 0) :=
    inn_of hM χ hm2 hst fun l => by
      rw [← QU_re' χ st m (vs (vO cs χ st m)), a.2 l, Complex.ofReal_re]
      exact hx l
  have h00 : (0 : ℝ) * m = 0 := zero_mul _
  have h11 : (1 : ℝ) * m = m := one_mul _
  rw [h00, h11, path_target]
  refine ⟨hZ.comp (by fun_prop), fun t ht => ⟨hCC _ (hin t ht), hr _ (hin t ht)⟩,
    ?_, hInn, by rw [eO]; exact a.2, rfl, fun l => ⟨?_, fun G hG hG0 => ?_⟩⟩
  · unfold ZQ pC
    refine Finset.sum_congr rfl fun l _ => ?_
    refine congrArg (fun v : V × V => x l • v) ?_
    rw [← b00, ray_b hM χ hm2 hst σ (Nat.zero_le _), rp_phv,
        show FUSSRAY.bt false = 0 from rfl]
    unfold aQ
    congr 2 <;> split_ifs <;> first | (push_cast; ring1) | (simp_all; done) | (simp_all; ring1)
  · have hfl := inn_fl hM χ hm2 hst hInn (mem_OF χ l)
    obtain ⟨G, hG, e⟩ := fct_ex hM χ hm2 hst (γ := fun t => ZQ χ m σ x (t * m))
      (hZ.comp (by fun_prop)).continuousOn (fun t ht => hr _ (hin t ht)) (by rw [h00]; exact hfl)
    exact ⟨G, hG, by rw [e]⟩
  · have hT0 : RpC χ st m (vs (bQ χ st m σ 0)) (bQ χ st m σ 0) (Pi.single l 1)
        (ZQ χ m σ x 0) (G 0) := by
      rw [b00]
      unfold RpC
      filter_upwards [hG0] with z hz _
      rw [hz, eO, basis_eval l (fun i => QU χ st m (vs (vO cs χ st m)) z (vO cs χ st m i))]
    have key := trk hM χ hm2 hst (N := nQ m σ) (F := mvF χ σ)
      (by unfold nQ; split_ifs <;> omega) hFL hZ hr
      (fun p hp s hs h1 h2 => path_sector hM χ hm2 hst σ hx' hp hs h1 h2)
      (fun p hp g hg T hT => by
        have hs : 2 * (p : ℝ) + 1 ≤ m := by
          exact_mod_cast (show 2 * p + 1 ≤ m by unfold nQ at hp; split_ifs at hp <;> omega)
        refine (b_step hM χ hm2 hst σ (p := p) (by omega)).2.2 _
          (hr _ ⟨by positivity, hs⟩) (fun c hc => ?_) g hg T hT
        have hc' : c ≤ nQ m σ := by rw [hc]; split_ifs <;> omega
        have hwall := ray_value' hM χ hm2 hst σ hx' (p := c) (by omega)
          (s := 2 * p + 1) 1 le_rfl (by rw [hc]; split_ifs <;> push_cast <;> ring)
        refine ⟨hwall.1, fun k hk => ⟨?_, ?_⟩⟩
        · rw [← QU_re' χ st m (vs (bQ χ st m σ c)), hwall.2 k]; simp [hk]
        · rw [hwall.2 k]; simpa [hk] using hx k)
      hG hT0 (nQ m σ) le_rfl 1 (Set.right_mem_Icc.2 zero_le_one)
      (by rw [h11]
          have e : 2 * (nQ m σ : ℝ) ≤ m + 1 := by
            exact_mod_cast (show 2 * nQ m σ ≤ m + 1 by unfold nQ; split_ifs <;> omega)
          linarith)
      (by rw [h11]
          exact_mod_cast (show m ≤ 2 * nQ m σ + 1 by unfold nQ; split_ifs <;> omega))
    rw [h11, path_target, pair_sign] at key
    have fin : ∀ᶠ z in 𝓝 (chE χ m σ x), ∀ y : B → ℝ, (∀ i, 0 < y i) →
        z = chE χ m σ y → G 1 z = QC χ m σ z l := by
      unfold RpC at key
      filter_upwards [key] with z hz y hy e
      subst e
      obtain ⟨c1, c2⟩ := end_chart hM χ hm2 hst σ hy
      rw [hz c1, phase_value χ hM, Finset.sum_eq_single l
        (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
        (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same, c2 l, ← chamber_phase]
      ring
    exact ⟨(fin.self_of_nhds x hx rfl).trans (phase_value χ hM σ x l), fin⟩
end
end LV1.PLZ5
