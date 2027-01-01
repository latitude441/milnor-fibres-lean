/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.AllLevelsCharts

@[expose] public section

/-!
# The vertex on a mirror, for every level `m ≥ 1`

The proofs below are those of the theorems for `m ≥ 2` with the same names (without `LV1.`), with the changes that `m = 1` needs. They are steps for `AppendixAllLevels.lean` and `RetractAllLevels.lean`, which have the statements and the words.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

port_deps PLZ5.sum_G PLZ5.sum_H PLZ5.ex_uniq PLZ5.vt_vp MilnorFibres.LoopProjection.fixedVertex PLZ5.kap_mir
namespace LV1.PLZ5
open Topology Filter
open _root_.F1
open _root_.F16 hiding Compat
open _root_.FUSSPL
open _root_.VIII11M hiding Cp GK_one K_row fcs_vtx fct_ex fct_uniq g1 p114 sq_eq two_h win_ex
open K1.VIII11M
open _root_.FIVEFLIPS hiding UNIT_FIVEFLIPS1 UNIT_FIVEFLIPS2 flip1 flip2 next_ex next_link unitProof_FIVEFLIPS1 unitProof_FIVEFLIPS2
open K1.FIVEFLIPS
open _root_.PLZ5

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))
variable {C D N : Set (ℤ × B)} {y y' y₁ : ℤ × B → (B →₀ ℝ)} {f f' f₁ : ℤ → W} {A A' E : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G H : ℤ × B → ℤ × B → ℝ} {b b₀ b₁ b₂ q : ℤ × B} {c : ℝ} {g g' : (ℤ × B) →₀ ℝ}
include hM hm2 in
theorem sum_G (hz : ∀ b ∈ D, ∀ a ∈ C, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → G a b = 0) (hb : b ∈ D) (F : ℤ × B → (B →₀ ℝ)) :
    ∑ a ∈ Hw χ C (b.1 - χ.order), G a b • F a = ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • F a := by
  have hL := K1.VIII11M.two_h hM χ hm2
  have ho := ord_pos hM χ
  refine Finset.sum_subset (fun a ha => ?_) fun a ha hn => ?_
  · obtain ⟨a1, a2, a3⟩ := (mem_Hw χ).1 ha
    exact (mem_Wn χ).2 ⟨a1, by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    have : a.1 < b.1 - χ.order := by by_contra h; exact hn ((mem_Hw χ).2 ⟨a1, by omega, by omega⟩)
    rw [hz b hb a a1 (by omega) (by omega), zero_smul]

include hM hm2 in
theorem sum_H {a : ℤ × B} (hz : ∀ a ∈ C, ∀ b ∈ D, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → H b a = 0) (ha : a ∈ C) (F : ℤ × B → (B →₀ ℝ)) :
    ∑ b ∈ Hw χ D a.1, H b a • F b = ∑ b ∈ Wn χ m D a.1, H b a • F b := by
  have hL := K1.VIII11M.two_h hM χ hm2
  have ho := ord_pos hM χ
  refine Finset.sum_subset (fun b hb => ?_) fun b hb hn => ?_
  · obtain ⟨a1, a2, a3⟩ := (mem_Hw χ).1 hb
    exact (mem_Wn χ).2 ⟨a1, by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 hb
    have : a.1 + χ.order < b.1 := by by_contra h; exact hn ((mem_Hw χ).2 ⟨a1, by omega, by omega⟩)
    rw [hz a ha b a1 (by omega) (by omega), zero_smul]

include hM hm2 in
theorem ex_uniq (hC : IsPC χ st m C) (hN : N ⊆ C) (hh : b₁.1 ≤ b.1 + χ.order) (h : ExRel χ N b b₁ g) (h' : ExRel χ N b b₁ g') : g' = g := by
  have hL := K1.VIII11M.two_h hM χ hm2
  have ho := ord_pos hM χ
  have key : ∀ u : (ℤ × B) →₀ ℝ, ExRel χ N b b₁ u → ∀ x ∈ u.support, x ∈ Wn χ m C b.1 := fun u hu x hx => by
    obtain ⟨x1, x2, x3⟩ := hu.sup x hx; exact (mem_Wn χ).2 ⟨hN x1, by omega, by omega⟩
  have e : ∀ u : (ℤ × B) →₀ ℝ, ExRel χ N b b₁ u → ∑ x ∈ Wn χ m C b.1, u x • dv χ x = dv χ b + dv χ b₁ := fun u hu => by
    rw [hu.rel, Finsupp.sum]
    exact (Finset.sum_subset (key u hu) fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]).symm
  have hu := uniq_exp hM χ hC ((e g' h').trans (e g h).symm)
  ext x
  by_cases hx : x ∈ Wn χ m C b.1
  · exact hu x hx
  · rw [Finsupp.notMem_support_iff.1 fun h1 => hx (key g' h' x h1), Finsupp.notMem_support_iff.1 fun h1 => hx (key g h x h1)]
end
end LV1.PLZ5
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
open _root_.FANVM hiding WF_F WF_V at_of_lnk co_iff fib fibre flat_all flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n pz_ray reg_fan tA_n wallF_lk wall_mem y_n
open K1.FANVM

open _root_.PLZ5 hiding norm_one
open LINKM (Star ph FACETS LABELS WALLS Pts lv0 lv1 lv_it up_it sh_m1 cl_up)

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))
variable {i : B}
include hM hm2 hst in
theorem vt_vp {n₀ n₁ : ℕ} (h : if χ.colour i = true then n₁ = m else n₀ = 0) : LINKM.vt χ st m i (1 : W) = Vp χ st m n₀ n₁ i := by
  have hm : 1 ≤ m := by omega
  have e := xp_lv hM χ hm hst n₀ n₁ i
  unfold LINKM.vt Vp LINKM.va
  rw [e, map_one]
  unfold Xp
  split_ifs at h ⊢ with hc
  · subst h
    rw [← sh_m1 hM χ hm hst hc]
    ext q
    have k1 : ∀ k : ℤ, shk χ st n₁ (k + 1) (-1, i) = shk χ st n₁ k (shk χ st n₁ 1 (-1, i)) := fun k => by rw [sh_sh' hM χ hst]
    have k2 : ∀ k : ℤ, sgv ((n₁ : ℤ) * (k + 1)) (TWM.fundW M i) = sgv ((n₁ : ℤ) * k) (sgv (n₁ : ℕ) (TWM.fundW M i)) := fun k => by
      rw [mul_add, mul_one, sgv_sg, sgv_sg, sgv_sg, smul_smul, sg_add]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k - 1, ?_⟩
      have a := k1 (k - 1); have b := k2 (k - 1)
      rw [sub_add_cancel] at a b
      exact Prod.ext a b
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, Prod.ext (k1 k).symm (k2 k).symm⟩
  · subst h; simp [sgv]
end
end LV1.PLZ5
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

open _root_.PLZ5 _root_.MilnorFibres.LoopProjection
open LINKM (Star ph FACETS LABELS WALLS Pts lv0 lv1 lv_it up_it sh_m1 cl_up)

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))
variable {i : B}
include hM hm2 hst in
theorem fixedVertex {n₀ n₁ : ℕ} (h : if χ.colour i = true then n₁ = m else n₀ = 0) : LINKM.vt χ st m i (1 : W) = Vp χ st m n₀ n₁ i := by
  have hm : 1 ≤ m := by omega
  have e := placeWeight hM χ hm hst n₀ n₁ i
  unfold LINKM.vt Vp LINKM.va
  rw [e, map_one]
  unfold Xp
  split_ifs at h ⊢ with hc
  · subst h
    rw [← sh_m1 hM χ hm hst hc]
    ext q
    have k1 : ∀ k : ℤ, shk χ st n₁ (k + 1) (-1, i) = shk χ st n₁ k (shk χ st n₁ 1 (-1, i)) := fun k => by rw [sh_sh' hM χ hst]
    have k2 : ∀ k : ℤ, sgv ((n₁ : ℤ) * (k + 1)) (TWM.fundW M i) = sgv ((n₁ : ℤ) * k) (sgv (n₁ : ℕ) (TWM.fundW M i)) := fun k => by
      rw [mul_add, mul_one, sgv_sg, sgv_sg, sgv_sg, smul_smul, sg_add]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k - 1, ?_⟩
      have a := k1 (k - 1); have b := k2 (k - 1)
      rw [sub_add_cancel] at a b
      exact Prod.ext a b
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, Prod.ext (k1 k).symm (k2 k).symm⟩
  · subst h; simp [sgv]
end
end LV1.MilnorFibres.LoopProjection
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
open CLSOL (RR mem_RR)
open Set (Icc)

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
variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')
include hM hm2 hH in
theorem kap_mir (σ : Bool) {j : B} {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) m) {b : V} (hb : b ∈ RR cs) :
    pr M b (uM Φ' (ZQ χ m σ (Function.update x j 0) s)) = 0 ↔ ∀ i ∈ Finset.univ.erase j, b i = 0 := by
  have hbr := (mem_RR cs).1 hb
  have hbR : IsRoot cs b := isRoot_of hbr
  rw [mir_uM χ hH hbR]
  set x0 := Function.update x j 0 with hx0
  have x0j : x0 j = 0 := by rw [hx0]; simp
  have x0l : ∀ l, l ≠ j → 0 < x0 l := fun l hl => by rw [hx0, Function.update_of_ne hl]; exact hx l hl
  have x0n : ∀ l, 0 ≤ x0 l := fun l => by by_cases h : l = j; · rw [h, x0j]
                                          · exact (x0l l h).le
  have hal := al_pos χ m
  let θ : B → ℝ := fun l => _root_.PLZ5.al χ m * aQ χ m σ s l
  have hθ : ∀ l, -(Real.pi * m / ((m : ℝ) * χ.order + 2)) ≤ θ l ∧ θ l ≤ 0 := fun l => by
    have h1 : -m ≤ aQ χ m σ s l ∧ aQ χ m σ s l ≤ 0 := by unfold aQ; split_ifs <;> constructor <;> linarith [hs.1, hs.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : -(Real.pi * m / ((m : ℝ) * χ.order + 2)) = _root_.PLZ5.al χ m * (-m) := by unfold _root_.PLZ5.al; ring
    rw [h2]
    exact ⟨mul_le_mul_of_nonneg_left h1.1 hal.le, mul_nonpos_of_nonneg_of_nonpos hal.le h1.2⟩
  show ip M b (pC M x0 θ).1 = 0 ∧ ip M b (pC M x0 θ).2 = 0 ↔ _
  constructor
  · intro h i hi
    have hp := CLHREAL.pb_mem cs hbr
    set b' := CLHREAL.pb b with hb'
    have h6 : ip M b' (pC M x0 θ).1 = 0 ∧ ip M b' (pC M x0 θ).2 = 0 := by
      rcases CLHREAL.pb_or b with h' | h' <;> rw [hb', h']
      · exact h
      · rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, h.1, h.2, neg_zero]; exact ⟨rfl, rfl⟩
    have hbn := ((CLHREAL.mem_PR cs).1 hp).2
    obtain ⟨e1, e2⟩ := pC_ip hM χ b' x0 θ
    set μ : ℝ := Real.pi * m / ((m : ℝ) * χ.order + 2) with hμ
    have hh : (2 : ℝ) ≤ χ.order := by exact_mod_cast PERC.two_h hM χ
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm2
    have hμ1 : μ < Real.pi := by
      rw [hμ, div_lt_iff₀ (by positivity)]
      have : (m : ℝ) < (m : ℝ) * χ.order + 2 := by nlinarith
      exact mul_lt_mul_of_pos_left this Real.pi_pos
    have h7 : ∑ l, x0 l * b' l * Real.cos (θ l + μ / 2) = 0 := by
      have : ∑ l, x0 l * b' l * Real.cos (θ l + μ / 2) = Real.cos (μ / 2) * ip M b' (pC M x0 θ).1 - Real.sin (μ / 2) * ip M b' (pC M x0 θ).2 := by
        rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [Real.cos_add]; ring
      rw [this, h6.1, h6.2, mul_zero, mul_zero, sub_zero]
    have h8 : ∀ l, 0 < Real.cos (θ l + μ / 2) := fun l => Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ l).1], by linarith [(hθ l).2]⟩
    have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (mul_nonneg (x0n l) (hbn l)) (h8 l).le).1 h7 i (Finset.mem_univ i)
    have hij := (Finset.mem_erase.1 hi).1
    have h10 : b' i = 0 := by
      rcases mul_eq_zero.1 h9 with h | h
      · exact (mul_eq_zero.1 h).resolve_left (x0l i hij).ne'
      · exact absurd h (h8 i).ne'
    rcases CLHREAL.pb_or b with h' | h'
    · rw [hb', h'] at h10; exact h10
    · rw [hb', h'] at h10; simpa using h10
  · intro h
    obtain ⟨e1, e2⟩ := pC_ip hM χ b x0 θ
    have h0 : ∀ l, x0 l * b l = 0 := fun l => by
      by_cases hl : l = j
      · rw [hl, x0j, zero_mul]
      · rw [h l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩), mul_zero]
    rw [e1, e2]
    exact ⟨Finset.sum_eq_zero fun l _ => by linear_combination Real.cos (θ l) * h0 l, Finset.sum_eq_zero fun l _ => by linear_combination Real.sin (θ l) * h0 l⟩
end
end LV1.PLZ5
