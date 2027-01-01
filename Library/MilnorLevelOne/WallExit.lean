/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.WallParts

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000
open Topology Filter

namespace MPO
open _root_.MPO hiding unitProof_XIT
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.CLSOL (RR)
open _root_.OBEDGE (tube)
open _root_.VEDGE (Dat Sec)
open _root_.VROT (lam turn)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open K1.REGKSEAM
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open K1.RSTART
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem unitProof_XIT : WALLN.UNIT_XIT := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ a l
  have p0 := Real.pi_pos
  have hCi : C.im = if χ.colour i then -(Real.pi * m / 2) else 0 := by
    rw [D.hC, Complex.add_im, Complex.ofReal_im, zero_add]; exact ctr_im' _
  have hCa : |C.im| ≤ Real.pi * m / 2 := by
    rw [hCi]; split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have hang : ∀ b, ang χ m i (P b) = C.im / kap χ m - C.im / kap (pchi χ (P b)) m := fun b => by
    unfold ang; rw [hCi]; split_ifs <;> ring
  have ht : ∀ b, 0 < t₀ b := fun b => (D.dat.loc b).pos
  have htc : ∀ b, (t₀ b : ℂ) ≠ 0 := fun b => Complex.ofReal_ne_zero.2 (ht b).ne'
  have hli : lam χ m C * lam χ m (-C) = 1 := by unfold VROT.lam; rw [← Complex.exp_add]; ring_nf; simp
  let ρ : Fin r → ℂ := fun b => lam χ m C * (lam (pchi χ (P b)) m C)⁻¹ * (t₀ b : ℂ)⁻¹
  let k : Fin r → ℝ := fun b => Real.exp (C.re / kap χ m - C.re / kap (pchi χ (P b)) m) / t₀ b
  have k0 : ∀ b, 0 < k b := fun b => div_pos (Real.exp_pos _) (ht b)
  have hρk : ∀ b, ρ b = (k b : ℂ) * Complex.exp ((ang χ m i (P b) : ℂ) * Complex.I) := fun b => by
    simp only [ρ, k]
    rw [lam_polar (χ := χ), lam_polar (χ := pchi χ (P b)), hang, Real.exp_sub]
    have key : ∀ (A1 A2 E1 E2 T : ℂ), A2 ≠ 0 → E2 ≠ 0 → T ≠ 0 → A1 * E1 * (A2 * E2)⁻¹ * T⁻¹ = A1 / A2 / T * (E1 / E2) := fun A1 A2 E1 E2 T h1 h2 h3 => by field_simp
    rw [Complex.ofReal_sub (C.im / kap χ m), sub_mul, Complex.exp_sub, Complex.ofReal_div (Real.exp (C.re / kap χ m) / Real.exp (C.re / kap (pchi χ (P b)) m)),
      Complex.ofReal_div (Real.exp (C.re / kap χ m))]
    exact key _ _ _ _ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Complex.exp_ne_zero _) (htc b)
  have hρ0 : ∀ b, ρ b ≠ 0 := fun b => by
    rw [hρk]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 (k0 b).ne') (Complex.exp_ne_zero _)
  refine ⟨ρ a, hρ0 a, fun V δ hV hδ hδV ε hε => ?_⟩
  obtain ⟨R0, hR0⟩ := hV.exists_norm_le
  set R1 : ℝ := |R0| + 1 with hR1
  have R10 : 0 < R1 := by positivity
  set S : ℝ := ∑ b, ∑ β ∈ RR (pcs cs (P b)), ‖pr (F13.restrictMatrix M (P b)) β‖ * R1 with hSd
  have S0 : 0 ≤ S := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun β _ => mul_nonneg (norm_nonneg _) R10.le
  have hSb : ∀ u ∈ V, ∀ b, ∀ β ∈ RR (pcs cs (P b)), ‖pr (F13.restrictMatrix M (P b)) β (u b)‖ ≤ S := fun u hu b β hβ => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 : ‖u b‖ ≤ R1 := (norm_le_pi_norm u b).trans ((hR0 u hu).trans (by rw [hR1]; linarith [le_abs_self R0]))
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ β ∈ RR (pcs cs (P b)), ‖pr (F13.restrictMatrix M (P b)) β‖ * R1) (fun b _ => Finset.sum_nonneg fun β _ => mul_nonneg (norm_nonneg _) R10.le) (Finset.mem_univ b))
    exact Finset.single_le_sum (f := fun β => ‖pr (F13.restrictMatrix M (P b)) β‖ * R1) (fun β _ => mul_nonneg (norm_nonneg _) R10.le) hβ
  obtain ⟨μ, m0, m1, m2, m3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ μ ≤ ε ∧ μ * S < δ := by
    refine ⟨min (min (1 / 2) ε) (δ / (2 * (S + 1))), lt_min (lt_min (by norm_num) hε) (by positivity), ?_, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) S0).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have c0 : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have w0 : Tendsto (fun u => lam χ m (-C) • ξ u) (𝓝 0) (𝓝 (cv (ω i))) := by
    have := c0.const_smul (lam χ m (-C))
    rwa [D.hz, smul_smul, mul_comm, hli, one_smul] at this
  have e1 := w0.eventually (eventually_all.2 fun b => (D.dat.loc b).ratio (ε := t₀ b * μ / 2) (by have := ht b; positivity))
  have hpos : ∀ᶠ u in 𝓝 (0 : US P), ∀ b ∈ RR cs, (∀ j, 0 ≤ b j) → b i ≠ 0 → 0 < (pr M b (ξ u)).re := by
    refine (Filter.eventually_all_finset _).2 fun b _ => ?_
    by_cases h : (∀ j, 0 ≤ b j) ∧ b i ≠ 0
    · have bi : 0 < b i := lt_of_le_of_ne (h.1 i) (Ne.symm h.2)
      have h1 : F16.CoxeterMatrix.geometricForm M b (ω i) = b i := by
        rw [CLHREAL.gf_sum, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
        · have : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω i) = if i = i then 1 else 0 := D.bd.wt i i
          rw [this, ite_eq_left rfl, mul_one]
        · have : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := D.bd.wt i j
          rw [this, ite_eq_right hj, mul_zero]
      have h2 : 0 < (pr M b z).re := by
        rw [D.hz, map_smul, smul_eq_mul, CLHREAL.pr_cv, h1, lam_polar, Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        exact mul_pos (mul_pos (Real.exp_pos _) (KK_ang (ang_le hM χ hCa)).1) bi
      have h3 := ((Complex.continuous_re.comp (pr M b).continuous).continuousAt.tendsto.comp c0).eventually (lt_mem_nhds h2)
      filter_upwards [h3] with u hu _ _
      exact hu
    · exact Eventually.of_forall fun u h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (hξ.sec.and hpos))
  refine ⟨η / R1, div_pos η0 R10, fun t' t0 t1 u hu => ?_⟩
  set v : US P := (t' : ℂ) • u with hv
  have hvb : v ∈ Metric.ball (0 : US P) η := by
    rw [mem_ball_zero_iff, hv, norm_smul, Complex.norm_real, Real.norm_of_nonneg t0.le]
    have h1 : ‖u‖ ≤ R1 := (hR0 u hu).trans (by rw [hR1]; linarith [le_abs_self R0])
    exact (mul_le_mul_of_nonneg_left h1 t0.le).trans_lt ((lt_div_iff₀ R10).1 t1)
  obtain ⟨g1, g2, g3⟩ := hη v hvb
  have key : ∀ b, ∀ β ∈ RR (pcs cs (P b)), ‖pr M (em (P b) β) (ξ v) - ρ b * ((t' : ℂ) * pr (F13.restrictMatrix M (P b)) β (u b))‖ ≤ μ * ‖ρ b * ((t' : ℂ) * pr (F13.restrictMatrix M (P b)) β (u b))‖ := fun b β hβ => by
    have h1 := g1 b β hβ
    have h6 := g2 b
    rw [D.hp] at h6
    set A := pr M (em (P b) β) (lam χ m (-C) • ξ v) with hA
    set Bb := pr (F13.restrictMatrix M (P b)) β (p₀ b (lam χ m (-C) • ξ v)) with hBb
    have h7 : (t' : ℂ) * pr (F13.restrictMatrix M (P b)) β (u b) = lam (pchi χ (P b)) m C * Bb := by
      have h8 : v b = (t' : ℂ) • u b := rfl
      rw [← smul_eq_mul, ← map_smul, ← h8, ← h6]; unfold VROT.turn; rw [map_smul, smul_eq_mul]
    have h9 := pert (ht b) m0 m1 h1
    have eA : pr M (em (P b) β) (ξ v) = lam χ m C / (t₀ b : ℂ) * ((t₀ b : ℂ) * A) := by
      rw [hA, map_smul, smul_eq_mul]
      have := htc b
      field_simp
      linear_combination (-(pr M (em (P b) β) (ξ v))) * hli
    have eB : ρ b * ((t' : ℂ) * pr (F13.restrictMatrix M (P b)) β (u b)) = lam χ m C / (t₀ b : ℂ) * Bb := by
      rw [h7]; simp only [ρ]
      have := htc b
      have : lam (pchi χ (P b)) m C ≠ 0 := VROT.lam_ne _
      field_simp
    rw [eA, eB, ← mul_sub, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h9 (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · intro b hb hne
    by_cases h0 : b i = 0
    · obtain ⟨j, hj⟩ := hP.one_comp hb.1 (fun n hn => by rw [Finset.mem_singleton.1 hn]; exact h0)
      obtain ⟨β, hβ, e⟩ := FUSSLINK.pos_descend (cs := cs) (P j) b hb hj
      have hne' : ∀ h : j = a, β ≠ simpleRoot (h ▸ l) := by
        intro h h'
        subst h
        exact hne (by rw [← e, h', FUSSLINK.em_simple])
      have hd := hδV u hu j β hβ hne'
      have hβR : β ∈ RR (pcs cs (P j)) := (CLSOL.mem_RR _).2 hβ.1
      have h1 := key j β hβR
      rw [e] at h1
      set x₁ := pr (F13.restrictMatrix M (P j)) β (u j) with hx₁
      set E := Complex.exp ((ang χ m i (P j) : ℂ) * Complex.I) with hE
      have h2 : ρ j * ((t' : ℂ) * x₁) = ((k j * t' : ℝ) : ℂ) * (E * x₁) := by rw [hρk, ← hE]; push_cast; ring
      have h3 : ‖ρ j * ((t' : ℂ) * x₁)‖ ≤ k j * t' * S := by
        rw [h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos (k0 j) t0).le, hE, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact mul_le_mul_of_nonneg_left (hSb u hu j β hβR) (mul_pos (k0 j) t0).le
      have h4 : k j * t' * δ ≤ (ρ j * ((t' : ℂ) * x₁)).re := by
        rw [h2, Complex.re_ofReal_mul]; exact mul_le_mul_of_nonneg_left hd (mul_pos (k0 j) t0).le
      have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (h1.trans (mul_le_mul_of_nonneg_left h3 m0.le)))).1
      rw [Complex.sub_re] at h5
      have h6 : 0 < k j * t' * (δ - μ * S) := mul_pos (mul_pos (k0 j) t0) (sub_pos.2 m3)
      nlinarith
    · exact g3 b ((CLSOL.mem_RR _).2 hb.1) hb.2 h0
  · have h1 := key a (simpleRoot l) ((CLSOL.mem_RR _).2 (F20.TauApi.TauInt.simpleRoot_mem_positiveRoots _ _).1)
    rw [FUSSLINK.em_simple] at h1
    have h2 : (t' : ℂ) * ρ a * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a) = ρ a * ((t' : ℂ) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)) := by ring
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_right m2 (norm_nonneg _))
end MPO
end K1
