/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FamilyOfClusters

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

section
open Topology Filter
open scoped ContDiff

namespace GERMM
open _root_.GERMM hiding an_loc good_ray good_weight near_ray seed0 star_in

section An
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {J : Type*} [Finite J]
end An
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL CONFN
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HOMEON hiding at_W psi_W symW
open K1.HOMEON
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open K1.ENDN
open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex glr good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow
open K1.EXTENDM
open _root_.CLMAXI (rv_emb ev_iff)

section Rg
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "crv" => CLMAXI.rv
end Rg

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "crv" => CLMAXI.rv
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- a point with all `ψ_a > 0`, `a ∈ A`, is in `St(A)` -/
theorem star_in {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {z : V × V} (h : ∀ a ∈ A, 0 < psiV χ st m z a) : z ∈ Stc χ st m A := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A1, B1, h1⟩ := (MP hM χ hm2 hst).at_ex z
  have h2 : A ⊆ A1 := fun a ha => by_contra fun h3 => (h a ha).ne' (h1.2.1 a h3)
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have h3 : A = A1 := Finset.eq_of_subset_of_card_le h2 (by rw [(MP hM χ hm2 hst).cd hAF, (MP hM χ hm2 hst).cd ((MP hM χ hm2 hst).lkF h1.1).1])
  rw [Stc_eq hM χ hm2 hst]
  rw [← h3] at h1
  exact ⟨B1, h1⟩

include hM hst hm2 in
/-- the points `ρ_1(v) + ε ∑ ρ_1(a)`, `a ∈ A`, are in the open star of a facet `A` with the vertex `v` -/
theorem near_ray {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {v : Cl} (hv : v ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ a ∈ A, 0 < psiV χ st m (VIII11M.rv χ m false v + ε • ∑ b ∈ A, VIII11M.rv χ m false b) a := by
  classical
  have hm : 1 ≤ m := by omega
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have hl := (MP hM χ hm2 hst).self hAF
  obtain ⟨u1, -⟩ := (MP hM χ hm2 hst).uni hl (fun b => if b ∈ A then (if b = v then 1 + ε else ε) else 0) (fun _ => 0) (fun b => by split_ifs <;> positivity) (fun _ => le_rfl) (fun _ hb => ite_eq_right hb) (fun _ _ => rfl)
    (VIII11M.rv χ m false v + ε • ∑ b ∈ A, VIII11M.rv χ m false b) (by
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      rw [Finset.smul_sum]
      have h1 : ∀ b ∈ A, (if b ∈ A then (if b = v then 1 + ε else ε) else 0 : ℝ) • (MP hM χ hm2 hst).r1 b = (if b = v then VIII11M.rv χ m false v else 0) + ε • VIII11M.rv χ m false b := fun b hb => by
        rw [ite_eq_left hb]
        by_cases h : b = v
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; exact (add_smul (1 : ℝ) ε (VIII11M.rv χ m false b)).trans (congrArg (fun z : V × V => z + ε • VIII11M.rv χ m false b) (one_smul ℝ _))
        · rw [ite_eq_right h, ite_eq_right h, zero_add]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' A v, ite_eq_left hv])
  intro a ha
  have h2 := congrFun u1 a
  have h3 : psiV χ st m (VIII11M.rv χ m false v + ε • ∑ b ∈ A, VIII11M.rv χ m false b) a = if a = v then 1 + ε else ε := by
    refine Eq.trans h2 ?_
    exact ite_eq_left ha
  rw [h3]
  split_ifs <;> positivity
open _root_.ODDPLAN (VChart SeesBelts vray)
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)}
variable {Φ : Reg cs ≃ₜ Reg cs}

include hM hst hm2 in
/-- **the vertex chart after the period map is holomorphic** -/
theorem an_loc (hP : EXTENDM.IsPerReg cs χ st m Φ) (hΘ : VChart cs χ st m R Hb v Θ) {e : Reg cs} (he : (Φ e).1 ∈ Θ.source) : ∃ g : (B → ℂ) → B → ℂ, AnalyticAt ℂ g (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, vc cs (Θ (Φ e').1) = g (vc cs e'.1) := by
  classical
  have hm : 1 ≤ m := by omega
  have hz := TT_off (cs := cs) Φ e
  have hreg : Θ (Φ e).1 ∈ Reg cs := (hΘ.reg _ he).2 (Φ e).2
  have hsrc : ∀ᶠ e' in 𝓝 e, (Φ e').1 ∈ Θ.source := ph_cont.continuousAt.eventually (Θ.open_source.mem_nhds he)
  -- one facet
  have key : ∀ A : Finset Cl, ∃ h : (B → ℂ) → B → ℂ, AnalyticAt ℂ h (vc cs e.1) ∧ (TT Φ 1 e ∈ Stc χ st m A → ∀ᶠ e' in 𝓝 e, TT Φ 1 e' ∈ Stc χ st m A → vc cs (Θ (Φ e').1) = h (vc cs e'.1)) := fun A => by
    by_cases hA : TT Φ 1 e ∈ Stc χ st m A
    · obtain ⟨C, y, f, hF⟩ := VIII11M.fcs_ex hM χ hm hst (stc_fac hM χ hm2 hst hA)
      obtain ⟨x, hx⟩ := VIII11M.enu_ex hM χ hm hst hF.clu
      have fl : ∀ e', TT Φ 1 e' ∈ Stc χ st m A → HOLM.FlatCo cs χ st m C y A x (Φ e').1 fun i => QU χ st m A (TT Φ 1 e') (VIII11M.cl χ st m (x i) (y (x i))) := fun e' h => by
        have := ENDC.flatCo hM χ hm2 hst hF hx h
        rwa [tv_TT] at this
      obtain ⟨G, g1, g2⟩ := hP.2 e C y f A x hF hx ⟨_, fl e hA⟩
      obtain ⟨g, k1, -, k2⟩ := hΘ.flat _ he hreg C y f A x hF hx ⟨_, fl e hA⟩
      have aG : AnalyticAt ℂ G (vc cs e.1) := frame_an g2
      have ag : AnalyticAt ℂ g (vc cs (Θ (Φ e).1)) := AnalyticAt.pi fun i => (k1.1 i).1
      obtain ⟨H, h1, h2, h3⟩ := loc_inv ag k1.2
      have k3 : ∀ᶠ e' in 𝓝 e, ∀ w, HOLM.FlatCo cs χ st m C y A x (Φ e').1 w → w = g (vc cs (Θ (Φ e').1)) := ph_cont.continuousAt.eventually k2
      have e0 : g (vc cs (Θ (Φ e).1)) = G (vc cs e.1) := (k3.self_of_nhds _ (fl e hA)).symm.trans (g1.self_of_nhds _ (fl e hA))
      refine ⟨fun v => H.symm (G v), ?_, fun _ => ?_⟩
      · exact AnalyticAt.comp (g := H.symm) (f := G) (by rw [← e0]; exact h3) aG
      · have h4 : ∀ᶠ e' in 𝓝 e, vc cs (Θ (Φ e').1) ∈ H.source := (th_cont he).eventually (H.open_source.mem_nhds h1)
        filter_upwards [g1, k3, h4] with e' i1 i2 i3 i4
        rw [← i1 _ (fl e' i4), i2 _ (fl e' i4), ← h2, H.left_inv i3]
    · exact ⟨fun _ => 0, analyticAt_const, fun h => absurd h hA⟩
  choose h h1 h2 using key
  -- all facets near the point
  obtain ⟨A₀, hA₀⟩ := stc_ex hM χ hm2 hst (TT Φ 1 e)
  obtain ⟨T, hT, c, c0, c1, -⟩ := (flat4 hM χ hm2 hst hz).2 _ hA₀
  have n1 : ∀ᶠ e' in 𝓝 e, TT Φ 1 e' ∈ c.source := (TT_emb (cs := cs) Φ 1).continuous.continuousAt.eventually (c.open_source.mem_nhds c0)
  have n2 : ∀ᶠ e' in 𝓝 e, ∀ A : Fs χ st m, TT Φ 1 e ∈ Stc χ st m A.1 → TT Φ 1 e' ∈ Stc χ st m A.1 → vc cs (Θ (Φ e').1) = h A.1 (vc cs e'.1) := by
    rw [eventually_all]; intro A
    by_cases hA : TT Φ 1 e ∈ Stc χ st m A.1
    · exact (h2 A.1 hA).mono fun e' h _ => h
    · exact Eventually.of_forall fun e' h => absurd h hA
  refine glr (ι := Fs χ st m) (F := fun e' => vc cs (Θ (Φ e').1)) (hsrc.mono fun e' h => th_cont h) (f := fun A => h A.1) (fun A => h1 A.1) ?_
  filter_upwards [n1, n2] with e' i1 i2
  obtain ⟨⟨A, hA⟩, i3⟩ := c1 _ i1
  exact ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, i2 _ (i3 A hA) hA⟩

include hM hst hm2 in
/-- in the open star of the facet `[J_(t_v), 1]` the vertex chart after the period map is one element of `W`, near one point `e₀` with `Φ(e₀)` near the ray of `v` -/
theorem seed0 (hΘ : VChart cs χ st m R Hb v Θ) (hv : IsPl χ v) (hS : SeesBelts cs χ st m Hb Φ) {N : Set (VC cs)} (hN : IsOpen N) (hvN : vray cs χ st m v ∈ N) (hNs : N ⊆ Θ.source) :
    ∃ (e₀ : Reg cs) (γ : W), (Φ e₀).1 ∈ N ∧ ∀ᶠ e in 𝓝 e₀, Θ (Φ e).1 = γ • e.1 := by
  classical
  have hm : 1 ≤ m := by omega
  -- the facet
  have hC := PERC.joint_cl hM χ hm hst v.1 ∅
  obtain ⟨y, f, hA', hf⟩ := fct_ex hM χ hm hst hC 1 v.1
  obtain ⟨A, hAA⟩ : ∃ A : Finset Cl, (A : Set Cl) = fac χ st m (PERC.Joint χ st m v.1 ∅) 1 v.1 := ⟨(A_fin hM χ hst hA').toFinset, Set.Finite.coe_toFinset _⟩
  rw [← hAA] at hA'
  obtain ⟨x, hx⟩ := VIII11M.enu_ex hM χ hm hst hC
  have hvC : v ∈ PERC.Joint χ st m v.1 ∅ := ⟨v, hv, Or.inr (Or.inl ⟨rfl, Set.notMem_empty _⟩), ODDEND.sl_rfl hM χ hst _⟩
  have hvW : v ∈ Wn χ m (PERC.Joint χ st m v.1 ∅) v.1 := (mem_Wn χ).2 ⟨hvC, le_rfl, by have := PERC.LL_ge hM χ hm; omega⟩
  have hyv : y v = lv χ v := by rw [hA'.el v.1 v hvW, hf, map_one]; rfl
  have hvA : VIII11M.cl χ st m v (lv χ v) ∈ A := Finset.mem_coe.1 ((hA'.vec _).2 ⟨v, hvC, by rw [hyv]⟩)
  have hAF : (A : Set Cl) ∈ Fcs χ st m := fct_mem χ hM hm hst hA'
  -- the open star
  have hO : IsOpen {z : V × V | ∀ a ∈ A, 0 < psiV χ st m z a} := by
    have : {z : V × V | ∀ a ∈ A, 0 < psiV χ st m z a} = ⋂ a ∈ A, {z | 0 < psiV χ st m z a} := by ext z; simp
    rw [this]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const ((flat2 hM χ hm2 hst).2.1 a).1
  -- one element of `W` at each point
  have one : ∀ e : Reg cs, (∀ a ∈ A, 0 < psiV χ st m (TT Φ 1 e) a) → (Φ e).1 ∈ Θ.source → ∃ g : W, g • e.1 = Θ (Φ e).1 := fun e h he => by
    have hreg : Θ (Φ e).1 ∈ Reg cs := (hΘ.reg _ he).2 (Φ e).2
    have h1 := ENDC.flatCo hM χ hm2 hst hA' hx (star_in hM χ hm2 hst hAF h)
    rw [tv_TT] at h1
    have h2 : ∀ i, 0 < (QU χ st m A (TT Φ 1 e) (VIII11M.cl χ st m (x i) (y (x i)))).re := fun i => by
      have h3 : VIII11M.cl χ st m (x i) (y (x i)) ∈ A := Finset.mem_coe.1 ((hA'.vec _).2 ⟨x i, hx.1 i, rfl⟩)
      have h4 : (QU χ st m A (TT Φ 1 e) (VIII11M.cl χ st m (x i) (y (x i)))).re = psiV χ st m (TT Φ 1 e) (VIII11M.cl χ st m (x i) (y (x i))) := by unfold QU; simp
      rw [h4]; exact h _ h3
    have h5 : TUBE.Lab χ st m (PERC.Joint χ st m v.1 ∅) fun a => QU χ st m A (TT Φ 1 e) (VIII11M.cl χ st m a (y a)) := fun a ha => by
      show QU χ st m A (TT Φ 1 e) _ = QU χ st m A (TT Φ 1 e) _
      congr 1
      have h6 := cl_sh hM χ hst (m := m) 1 a (y a)
      rw [mul_one] at h6
      rw [hA'.tw a ha]; exact h6
    have b1 := hΘ.belt v.1 (Or.inl rfl) y f A x hA' hx hyv _ he hreg _ h1 h2 _ h5 fun i => rfl
    have b2 := hS v.1 y f A x hA' hx e _ h1 h2 _ h5 fun i => rfl
    exact (oc_eq cs).1 (b1.symm.trans b2)
  -- a point
  have hTT := (TT_emb (cs := cs) Φ 1).continuous
  have hN' : IsOpen ((tv cs) ⁻¹' N) := hN.preimage (tv cs).continuous
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) + ε • ∑ b ∈ A, VIII11M.rv χ m false b ∈ (tv cs) ⁻¹' N := by
    have h2 : Continuous fun ε : ℝ => VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) + ε • ∑ b ∈ A, VIII11M.rv χ m false b := continuous_const.add (continuous_id.smul continuous_const)
    refine (h2.continuousAt.eventually (hN'.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) + (0 : ℝ) • ∑ b ∈ A, VIII11M.rv χ m false b ∈ (tv cs) ⁻¹' N
    rw [zero_smul, add_zero]; exact hvN
  obtain ⟨ε, h2, hε⟩ := (h1.and self_mem_nhdsWithin).exists
  have h3 := near_ray hM χ hm2 hst hAF hvA hε
  obtain ⟨e₀, h4⟩ := TT_surj (Φ := Φ) (off_int hM χ hm2 hst hAF h3)
  rw [← h4] at h2 h3
  have h5 : (Φ e₀).1 ∈ N := by rw [← tv_TT]; exact h2
  obtain ⟨γ, hγ⟩ := one e₀ h3 (hNs h5)
  refine ⟨e₀, γ, h5, ?_⟩
  -- the element does not change near the point
  have n1 : ∀ᶠ e in 𝓝 e₀, ∀ a ∈ A, 0 < psiV χ st m (TT Φ 1 e) a := hTT.continuousAt.eventually (hO.mem_nhds h3)
  have n2 : ∀ᶠ e in 𝓝 e₀, (Φ e).1 ∈ Θ.source := ph_cont.continuousAt.eventually (Θ.open_source.mem_nhds (hNs h5))
  have n3 : ∀ᶠ e in 𝓝 e₀, ∀ g : W, g ≠ γ → vc cs (g • e.1) ≠ vc cs (Θ (Φ e).1) := by
    rw [eventually_all]; intro g
    by_cases hg : g = γ
    · exact Eventually.of_forall fun e h => absurd hg h
    · have c1 : ContinuousAt (fun e : Reg cs => vc cs (g • e.1)) e₀ := ((vcH cs).continuous.comp ((cont_smul cs g).comp continuous_subtype_val)).continuousAt
      have h6 : vc cs (g • e₀.1) ≠ vc cs (Θ (Φ e₀).1) := fun h => hg (by
        have h7 : g • e₀.1 = γ • e₀.1 := (vc_inj cs h).trans hγ.symm
        have h8 : (γ⁻¹ * g) • e₀ = e₀ := Subtype.ext (by show (γ⁻¹ * g) • e₀.1 = e₀.1; rw [mul_smul, h7, inv_smul_smul])
        have h9 := CLMFD.reg_free cs h8
        rw [inv_mul_eq_one] at h9; exact h9.symm)
      exact ((c1.sub (th_cont (hNs h5))).eventually_ne (sub_ne_zero.2 h6)).mono fun e h _ => sub_ne_zero.1 h
  filter_upwards [n1, n2, n3] with e i1 i2 i3
  obtain ⟨g, hg⟩ := one e i1 i2
  by_cases h : g = γ
  · rw [← h, hg]
  · exact absurd (congrArg (vc cs) hg) (i3 g h)

include hM hst hm2 in
/-- near the ray of the place `v` the vertex chart after the period map is one element of `W`: the inverse of `Φ` has a germ at this ray, mirrors included -/
theorem good_ray (hP : EXTENDM.IsPerReg cs χ st m Φ) (hΘ : VChart cs χ st m R Hb v Θ) (hv : IsPl χ v) (hS : SeesBelts cs χ st m Hb Φ) : Good Φ (VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v))) := by
  classical
  -- a ball round the ray point
  have h0 : (vcH cs).symm ⁻¹' Θ.source ∈ 𝓝 (vc cs (vray cs χ st m v)) := by
    refine (Θ.open_source.preimage (vcH cs).symm.continuous).mem_nhds ?_
    show (vcH cs).symm (vcH cs (vray cs χ st m v)) ∈ Θ.source
    rw [Homeomorph.symm_apply_apply]; exact hΘ.src
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h0
  set N : Set (VC cs) := vcH cs ⁻¹' Metric.ball (vc cs (vray cs χ st m v)) r with hNdef
  have hN : IsOpen N := Metric.isOpen_ball.preimage (vcH cs).continuous
  have hvN : vray cs χ st m v ∈ N := Metric.mem_ball_self hr
  have hNs : N ⊆ Θ.source := fun z hz => by
    have h1 := hb hz
    have h2 : (vcH cs).symm (vcH cs z) ∈ Θ.source := h1
    rwa [Homeomorph.symm_apply_apply] at h2
  obtain ⟨e₀, γ, s1, s2⟩ := seed0 hM χ hm2 hst hΘ hv hS hN hvN hNs
  -- the points where the two maps are equal
  let j : Reg cs → B → ℂ := fun e => vc cs (Φ e).1
  have hj : IsOpenEmbedding j := (rv_emb (cs := cs)).comp Φ.isOpenEmbedding
  let S₀ : Set (Reg cs) := {e | (Φ e).1 ∈ N ∧ ∀ᶠ e' in 𝓝 e, Θ (Φ e').1 = γ • e'.1}
  have hS₀ : IsOpen S₀ := (hN.preimage ph_cont).inter isOpen_setOfPred_eventually_nhds
  have all : ∀ w ∈ Metric.ball (vc cs (vray cs χ st m v)) r ∩ Rr (al cs), w ∈ j '' S₀ := by
    refine rr_clopen (al cs) Metric.isOpen_ball (convex_ball _ _) (hj.isOpenMap _ hS₀) ?_ ⟨_, e₀, ⟨s1, s2⟩, rfl⟩ ?_
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨he.1, reg_Rr.2 ⟨Φ e, rfl⟩⟩
    · rintro w ⟨hw, hw'⟩ hcl
      obtain ⟨e1, rfl⟩ := reg_Rr.1 hw'
      obtain ⟨e, rfl⟩ := Φ.surjective e1
      refine ⟨e, ⟨hw, ?_⟩, rfl⟩
      have h1 : e ∈ closure S₀ := by
        rw [hj.isInducing.closure_eq_preimage_closure_image]; exact hcl
      obtain ⟨g, g1, g2⟩ := an_loc hM χ hm2 hst hP hΘ (hNs hw)
      have g3 : AnalyticAt ℂ (fun z => CLHREAL.wC cs γ z) (vc cs e.1) := (CLHREAL.wC cs γ).analyticAt _
      have h2 : ∃ᶠ e1 in 𝓝 e, ∀ᶠ e' in 𝓝 e1, g (vc cs e'.1) = CLHREAL.wC cs γ (vc cs e'.1) := by
        refine ((mem_closure_iff_frequently.1 h1).and_eventually g2.eventually_nhds).mono fun e1 h => ?_
        filter_upwards [h.1.2, h.2] with e' i1 i2
        rw [← i2, i1, CLHREAL.wC_vc]
      filter_upwards [g2, loc_id g1 g3 h2] with e' i1 i2
      exact vc_inj cs (by rw [i1, i2, CLHREAL.wC_vc])
  -- the germ
  refine ⟨(tv cs).toOpenPartialHomeomorph.trans ((Θ.restrOpen N hN).trans (Homeomorph.smul γ⁻¹).toOpenPartialHomeomorph), ?_, fun e he => ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.preimage_univ, Set.inter_univ, Set.mem_preimage, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hΘ.src, hvN⟩
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.preimage_univ, Set.inter_univ, Set.mem_preimage, OpenPartialHomeomorph.restrOpen_source] at he
    have h1 : tv cs (TT Φ 1 e) = (Φ e).1 := tv_TT e
    rw [h1] at he
    obtain ⟨e', h2, h3⟩ := all (vc cs (Φ e).1) ⟨he.2, reg_Rr.2 ⟨Φ e, rfl⟩⟩
    obtain rfl := hj.injective h3
    show γ⁻¹ • Θ (tv cs (TT Φ 1 e')) = e'.1
    rw [h1, h2.2.self_of_nhds, inv_smul_smul]

include hM hst hm2 in
/-- from the ray of the place `v` to the fundamental weight of its node: `ζ^(-m t_v)`, then `F_(t_v)⁻¹ ∈ W` -/
theorem good_weight (hP : EXTENDM.IsPerReg cs χ st m Φ) (v : ℤ × B) (h : Good Φ (VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)))) : Good Φ (TWM.fundW M v.2, 0) := by
  have h4 : VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) = ROTCM.rotL B (((m : ℤ) * v.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0)) := by
    have h3 := ((p114 χ hM hm2 hst).2.2.2.2.1 v (lv χ v)).1
    rw [h3]
    have h5 : ((lv χ v, 0) : V × V) = FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0) := by
      refine Prod.ext rfl ?_
      show (0 : V) = ρ cs (Fw χ v.1) 0
      rw [map_zero]
    rw [h5]
    congr 2
    push_cast; ring
  rw [h4] at h
  -- the rotation back
  have h2 := h.tr (roH B ((-((m : ℤ) * v.1) : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (mvH cs (((-((m : ℤ) * v.1) : ℤ) : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))) (ex _) (ex_surj _) (fun _ => rfl) fun e => ze_pow hM χ hm2 hst hP _ e
  have h6 : roH B ((-((m : ℤ) * v.1) : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (ROTCM.rotL B (((m : ℤ) * v.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0))) = FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0) := by
    show ROTCM.rotL B _ (ROTCM.rotL B _ _) = _
    rw [← ROTCM.rotL_add, ← add_mul, ← Int.cast_add, neg_add_cancel, Int.cast_zero, zero_mul, rotL_zero]
  rw [h6] at h2
  -- the group element back
  have h7 := h2.tr (wLH cs (Fw χ v.1)⁻¹) (Homeomorph.smul (Fw χ v.1)⁻¹) (fun e => (Fw χ v.1)⁻¹ • e) (MulAction.surjective _) (fun _ => rfl) fun e => by rw [TT_W χ hP, wLH_apply]
  have h8 : wLH cs (Fw χ v.1)⁻¹ (FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0)) = (TWM.fundW M v.2, 0) := by
    rw [← wLH_apply]
    show (tv cs).symm ((Fw χ v.1)⁻¹ • tv cs ((tv cs).symm (Fw χ v.1 • tv cs (TWM.fundW M v.2, 0)))) = _
    rw [Homeomorph.apply_symm_apply, inv_smul_smul, Homeomorph.symm_apply_apply]
  rw [h8] at h7; exact h7
end Fan
end GERMM

namespace ODDPLAN
open _root_.ODDPLAN hiding family_of_clusters germ_ge_two
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

/-- **GERM.** For each `m ≥ 1`, both parities. -/
theorem germ_ge_two : UNIT_GERM fun m => 1 ≤ m := by
  intro B W _ _ M _ _ cs hM hB χ m hm2 st hst R Hb hbelts hΘ Φ hP hS j
  have hP' : EXTENDM.IsPerReg cs χ st m Φ := ⟨hP.winv, fun e C y f A x hA hx hw => by
    obtain ⟨G, h1, h2, h3, h4⟩ := hP.per e C y f A x hA hx hw
    exact ⟨G, h1, h2, h3, h4⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, FUSSPL.IsPl χ (t, j) := by
    unfold FUSSPL.IsPl
    cases h : χ.colour j
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨Θ, hv⟩ := hΘ _ ht
  exact GERMM.germ_of_good (GERMM.good_weight hM χ hm2 hst hP' (t, j) (GERMM.good_ray hM χ hm2 hst hP' hv ht hS))
end ODDPLAN
end
end K1
