/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexStars

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open Topology Filter

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open _root_.RAY (FlatSys ActSys Tb rp ip)
open _root_.ODDEND (LinSys flS KS Fit hat roA RP UP hat_fl hat_eq flS_up flS_flS ident)

section Abs
variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}
end Abs
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.HOLM (FlatCo)
open _root_.ODDEND (RP)

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {x : B → ℤ × B}

include hM hst hm2 in
/-- the flat coordinates of a point of the star (the proof of `ENDC.flatCo`) -/
theorem flatCo {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {z : V × V} (hz : z ∈ Stc χ st m A) :
    FlatCo cs χ st m C y (A : Set Cl) x (toVC cs z) fun i => QU χ st m A z (VIII11M.cl χ st m (x i) (y (x i))) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A', hl, hzt⟩ := hz
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst hl.2.1
  obtain ⟨x', hx'⟩ := enu_ex hM χ hm hst hB.clu
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  have h2 := flat2 hM χ hm2 hst
  obtain ⟨-, -, p3, p4, -⟩ := h2.2.2.1 A A' hl z hzt
  obtain ⟨A1, A1', -, q1, q2, -⟩ := (h2.1 z).1
  refine ⟨D, y', f', A', x', G, fun i => psiV χ st m z (VIII11M.cl χ st m (x i) (y (x i))), fun j => phiV χ st m z (VIII11M.cl χ st m (x' j) (y' (x' j))), hB, hl.2.2, hx', hG, fun _ => q1 _, fun _ => q2 _, ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    refine p3.trans ?_
    rw [sum_A hM χ hst hA hx, sum_A hM χ hst hB hx']
    rfl
  · funext i
    have hi : VIII11M.cl χ st m (x i) (y (x i)) ∈ A := by
      have h3 := vert_rng hM χ hst hA hx
      exact Finset.mem_coe.1 (h3 ▸ Set.mem_range_self i)
    have hD : ∀ b ∈ D, FUSSPL.IsPl χ b := hB.clu.1.pl
    refine (p4 _ hi).trans ?_
    rw [sum_A hM χ hst hB hx']
    show _ = ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I
    rw [mul_comm Complex.I, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gV_lif hM χ hm hst hA hG hD (hx.1 i) (hx'.1 j) (y' (x' j)), Complex.ofReal_mul]
    rfl

/-- **the point of the star of the facet `A` with the flat coordinates `w`** (used for `Re w ≥ 0`) -/
noncomputable def pA {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → (B →₀ ℝ)) (x : B → ℤ × B) (w : B → ℂ) : V × V :=
  GLUEM.ch hA (sp χ st m y x fun i => (w i).re) (sp χ st m y x fun i => (w i).im)

theorem pA_cont {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → (B →₀ ℝ)) (x : B → ℤ × B) : Continuous (pA hM χ hm2 hst hA y x) := by
  have h1 := GLUEM.ch_cont (P := MP hM χ hm2 hst) hA
  have h2 : Continuous fun w : B → ℂ => (sp χ st m y x (fun i => (w i).re), sp χ st m y x fun i => (w i).im) :=
    (Continuous.comp (g := sp χ st m y x) (f := fun w : B → ℂ => fun i => (w i).re) (sp_cont χ) (by fun_prop)).prodMk (Continuous.comp (g := sp χ st m y x) (f := fun w : B → ℂ => fun i => (w i).im) (sp_cont χ) (by fun_prop))
  exact Continuous.comp (g := fun p : (Cl → ℝ) × (Cl → ℝ) => GLUEM.ch (P := MP hM χ hm2 hst) hA p.1 p.2) (f := fun w : B → ℂ => (sp χ st m y x (fun i => (w i).re), sp χ st m y x fun i => (w i).im)) h1 h2

/-- the point `pA w` -/
theorem pA_at {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {w : B → ℂ} (hw : ∀ i, 0 ≤ (w i).re) :
    ∃ D, (MP hM χ hm2 hst).At (pA hM χ hm2 hst hF y x w) A D ∧ (∀ i, (MP hM χ hm2 hst).psi (pA hM χ hm2 hst hF y x w) (vt χ st m y x i) = (w i).re) ∧
      ∀ i, (MP hM χ hm2 hst).im A (pA hM χ hm2 hst hF y x w) (vt χ st m y x i) = (w i).im := by
  obtain ⟨D, h1, h2, -, h4⟩ := GLUEM.ch_at hF (u := sp χ st m y x fun i => (w i).re) (sp χ st m y x fun i => (w i).im) fun a ha => by
    obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [sp_vt hM χ hst hA hx]; exact hw i
  refine ⟨D, h1, fun i => ?_, fun i => ?_⟩
  · refine (congrFun h2 _).trans ?_
    show (if _ then _ else _) = _
    rw [ite_eq_left (vt_mem χ hA hx i), sp_vt hM χ hst hA hx]
  · refine (h4 _ (vt_mem χ hA hx i)).trans ?_
    rw [sp_vt hM χ hst hA hx]

/-- the coordinate as a complex number -/
theorem QU_at (A : Finset Cl) (z : V × V) (a : Cl) : QU χ st m A z a = (((MP hM χ hm2 hst).psi z a : ℝ) : ℂ) + (((MP hM χ hm2 hst).im A z a : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · unfold QU; simp; rfl
  · rw [QU_im hM χ hm2 hst]; simp

/-- a point of the star is given by its coordinates -/
theorem at_flat {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {z : V × V} {D : Finset Cl} (h : (MP hM χ hm2 hst).At z A D) {w : B → ℂ}
    (h1 : ∀ i, (MP hM χ hm2 hst).psi z (vt χ st m y x i) = (w i).re) (h2 : ∀ i, (MP hM χ hm2 hst).im A z (vt χ st m y x i) = (w i).im) : FlatCo cs χ st m C y (A : Set Cl) x (toVC cs z) w := by
  have h3 : z ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨D, h⟩
  have h4 := flatCo hM χ hm2 hst hA hx h3
  have : w = fun i => QU χ st m A z (VIII11M.cl χ st m (x i) (y (x i))) := funext fun i => by
    rw [QU_at hM χ hm2 hst]
    apply Complex.ext <;> simp
    · exact (h1 i).symm
    · exact (h2 i).symm
  rw [this]; exact h4

theorem pA_flat {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {w : B → ℂ} (hw : ∀ i, 0 ≤ (w i).re) :
    FlatCo cs χ st m C y (A : Set Cl) x (toVC cs (pA hM χ hm2 hst hF y x w)) w := by
  obtain ⟨D, h1, h2, h3⟩ := pA_at hM χ hm2 hst hF hA hx hw
  exact at_flat hM χ hm2 hst hA hx h1 h2 h3

/-- a point with the flat coordinates `w` is `pA w` -/
theorem pA_of {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {e : VC cs} {w : B → ℂ} (h : FlatCo cs χ st m C y (A : Set Cl) x e w) :
    toVC cs (pA hM χ hm2 hst hF y x w) = e ∧ ∃ D, (MP hM χ hm2 hst).At ((toVC cs).symm e) A D ∧ (∀ i, (MP hM χ hm2 hst).psi ((toVC cs).symm e) (vt χ st m y x i) = (w i).re) ∧
      ∀ i, (MP hM χ hm2 hst).im A ((toVC cs).symm e) (vt χ st m y x i) = (w i).im := by
  obtain ⟨D, h1, h2⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx h
  have h3 : ∀ i, w i = (((MP hM χ hm2 hst).psi ((toVC cs).symm e) (vt χ st m y x i) : ℝ) : ℂ) + (((MP hM χ hm2 hst).im A ((toVC cs).symm e) (vt χ st m y x i) : ℝ) : ℂ) * Complex.I := fun i => (h2 i).trans (QU_at hM χ hm2 hst _ _ _)
  have h4 : ∀ i, (w i).re = (MP hM χ hm2 hst).psi ((toVC cs).symm e) (vt χ st m y x i) := fun i => by rw [h3 i]; simp
  have h5 : ∀ i, (w i).im = (MP hM χ hm2 hst).im A ((toVC cs).symm e) (vt χ st m y x i) := fun i => by rw [h3 i]; simp
  refine ⟨?_, D, h1, fun i => (h4 i).symm, fun i => (h5 i).symm⟩
  rw [← (toVC cs).apply_symm_apply e]
  congr 1
  refine GLUEM.ch_of hF h1 (fun a ha => ?_) fun a ha => ?_
  · obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [sp_vt hM χ hst hA hx]; exact h4 i
  · obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [sp_vt hM χ hst hA hx]; exact h5 i
end Fan
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.ODDEND (RP)

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C C' : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {x : B → ℤ × B} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

/-- the coordinates after one flip at the label of `b`, at the points of the wall with `Im < 0` -/
def FlipAt (S S' : Finset Cl) (C : Set (ℤ × B)) (y y' : ℤ × B → V) (b b' : ℤ × B) (c₀ : ℤ × B → ℝ) : Prop :=
  ∀ z D, (MP hM χ hm2 hst).At z S D → (MP hM χ hm2 hst).psi z (cl χ st m b (y b)) = 0 → (MP hM χ hm2 hst).im S z (cl χ st m b (y b)) < 0 →
    (MP hM χ hm2 hst).At z S' D ∧ (MP hM χ hm2 hst).psi z (cl χ st m b' (y' b')) = 0 ∧ (MP hM χ hm2 hst).im S' z (cl χ st m b' (y' b')) = -(MP hM χ hm2 hst).im S z (cl χ st m b (y b)) ∧
      ∀ e ∈ FIVEFLIPS.Rem χ st m C b, (MP hM χ hm2 hst).im S' z (cl χ st m e (y e)) = (MP hM χ hm2 hst).im S z (cl χ st m e (y e)) + c₀ e * (MP hM χ hm2 hst).im S z (cl χ st m b (y b))

/-- **ONE FLIP** of a facet (the proof of the first part is that of `GLUEM.wall_stp`) -/
theorem flip1 {S : Finset Cl} (hA : Fct χ st m C y f (S : Set Cl)) (h : TUBE.WallC χ st m C C' b b' c₀) :
    ∃ (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl), Fct χ st m C' y' f' (S' : Set Cl) ∧ (∀ e ∈ FIVEFLIPS.Rem χ st m C b, y' e = y e) ∧ FlipAt hM χ hm2 hst S S' C y y' b b' c₀ := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hlo := h.nx.lo
  have hhi := h.nx.hi
  let g : (ℤ × B) →₀ ℝ := Finsupp.onFinset (Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1) (fun e => if e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 then c₀ e else 0) fun e he => by
    by_contra hn; exact he (if_neg hn)
  have g1 : ∀ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, g e = c₀ e := fun e he => if_pos he
  have g2 : g.support ⊆ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := Finsupp.support_onFinset_subset
  have gs : ∀ F : ℤ × B → V, (g.sum fun e r => r • F e) = ∑ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c₀ e • F e := fun F => by
    refine (Finsupp.sum_of_support_subset g g2 (fun e r => r • F e) fun i _ => zero_smul ℝ _).trans ?_
    exact Finset.sum_congr rfl fun e he => by rw [g1 e he]
  have hn : FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C b) b b' 1 g := by
    refine ⟨(FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl, h.nx.cl⟩, (FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl', h.nx.cl'⟩, hlo, hhi, one_pos, fun e he => ?_, ?_, by rw [h.nx.brk]; norm_num⟩
    · have h1 := g2 he
      refine ⟨((mem_Wn χ).1 h1).1, h.bt e h1 ?_⟩
      rw [← g1 e h1]; exact Finsupp.mem_support_iff.1 he
    · rw [gs, ← h.dr, one_smul]; abel
  obtain ⟨y₁, f₁, S₁, k1, k2, k3, k4⟩ := stp hM χ hm2 hst S hA h.mem hn
  rw [← h.eq] at k1
  have hce : ∀ a ∈ FIVEFLIPS.Rem χ st m C b, cfe χ st m y g (cl χ st m a (y a)) = c₀ a := fun a x3 => by
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) b.1 a
    have x4 : shk χ st m k a ∈ FIVEFLIPS.Rem χ st m C b := (FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b).sh a x3 k
    have x5 : shk χ st m k a ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := (mem_Wn χ).2 ⟨x4, hk⟩
    rw [← FIVEFLIPS.vtx_lift hM χ hst hA x3.1 k, cfe_win hM χ hst hA x4.1 hk.1 (by omega) fun x hx => ?_, g1 _ x5]
    · exact TUBE.lab_all hM χ hst (FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b) h.sh x3 k
    · have x6 := (mem_Wn χ).1 (g2 hx)
      exact ⟨x6.1.1, x6.2.1, by omega⟩
  obtain ⟨t1, t2, t3, t4⟩ := k3
  refine ⟨y₁, f₁, S₁, k1, k2, fun z D hz h0 hi => ?_⟩
  have hr : ∀ d ∈ D, (MP hM χ hm2 hst).g S (cl χ st m b (y b)) d ≤ 0 := fun d hd => by
    have := row_sgn hz t1 (s := false) (by simp only [bsg]; simpa using hi) d hd
    simp only [bsg] at this; simpa using this
  obtain ⟨r1, r2⟩ := t4 D hz.1 hr
  rw [t3] at r1
  obtain ⟨q1, q2, q3, q4⟩ := PM.change hz t1 h0 t2 r1 r2
  rw [← t3] at q1 q3 q4
  refine ⟨q1, q2, q3, fun e he => ?_⟩
  have e1 : cl χ st m e (y e) ∈ S.erase (cl χ st m b (y b)) :=
    Finset.mem_erase.2 ⟨fun h9 => he.2 ((vx_iff hM χ hst hA h.mem).1 h9.symm), Finset.mem_coe.1 ((hA.vec _).2 ⟨e, he.1, rfl⟩)⟩
  rw [q4 _ e1, hce e he]
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis)
open _root_.FIVEFLIPS (Rem Add)

include hM hm2 hst in
/-- the next flip of a joint at a place of the time `s` -/
theorem wall_jt {s : ℤ} {S : Set B} {i : B} (hp : IsPl χ (s, i)) (hi : i ∉ S) : ∃ c₀, TUBE.WallC χ st m (Joint χ st m s S) (Joint χ st m s (insert i S)) (s, i) (s + 2, i) c₀ := by
  have hm : 1 ≤ m := by omega
  have hx := jp_enu hM χ hm hst (m := m) s S
  have e0 : jp χ s S i = (s, i) := jp_lo χ hp hi
  have hC := PERC.joint_cl hM χ hm hst (m := m) s S
  have hb : ((s, i) : ℤ × B) ∈ Joint χ st m s S := e0 ▸ hx.1 i
  have key : Add χ st m (Rem χ st m (Joint χ st m s S) (s, i)) (s + 2, i) = Joint χ st m s (insert i S) := by
    ext e
    rw [mem_jt]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · obtain ⟨j, hj, -⟩ := hx.2 e h1
        have hj' : SL χ st m (jp χ s S j) e := hj
        have hji : j ≠ i := fun h => h2 (by rw [h, e0] at hj'; exact hj')
        exact ⟨j, by rw [jp_ne χ hji]; exact hj'⟩
      · exact ⟨i, by rw [jp_hi χ hp (Set.mem_insert _ _)]; exact h⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · right; rw [hji, jp_hi χ hp (Set.mem_insert _ _)] at hj; exact hj
      · left
        rw [jp_ne χ hji] at hj
        have h1 : e ∈ Joint χ st m s S := (mem_jt χ s S e).2 ⟨j, hj⟩
        exact ⟨h1, fun h2 => hji ((hx.2 e h1).unique hj (by show SL χ st m (jp χ s S i) e; rw [e0]; exact h2))⟩
  obtain ⟨⟨b', hb', -⟩, -⟩ := PERC.flips hM χ hm hst hC hb
  have h1 := hb'.gap (s + 2, i) ((pl_two χ s i).2 hp) (by rw [key]; exact PERC.joint_cl hM χ hm hst s _) (by show s ≤ s + 2; omega) (by have := hb'.lo; exact this)
  rcases h1 with h1 | h1
  · have := congrArg Prod.fst h1; simp at this
  · rw [← h1] at hb'
    obtain ⟨c, hc⟩ := TUBE.wallC_ex hM χ hm hst hC hb hb'
    rw [key] at hc
    exact ⟨c, hc⟩
end Fan
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.ODDEND (RP)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis)
open _root_.FIVEFLIPS (Rem Add)

section Fan2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm2 hst in
/-- the numbers of the flip of one place of a joint are those of the belt -/
theorem wall_num {s : ℤ} {S : Set B} {i : B} (hp : IsPl χ (s, i)) (hi : i ∉ S) {κ : B → B → ℝ} (hκ : BC χ s κ) {c₀ : ℤ × B → ℝ} (h : TUBE.WallC χ st m (Joint χ st m s S) (Joint χ st m s (insert i S)) (s, i) (s + 2, i) c₀) :
    ∀ j, j ≠ i → jp χ s S j ∈ Rem χ st m (Joint χ st m s S) (s, i) ∧ c₀ (jp χ s S j) = κ j i := by
  have hm : 1 ≤ m := by omega
  have hL := PERC.LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hx := jp_enu hM χ hm hst (m := m) s S
  have e0 : jp χ s S i = (s, i) := jp_lo χ hp hi
  have hrem : ∀ j, j ≠ i → jp χ s S j ∈ Rem χ st m (Joint χ st m s S) (s, i) := fun j hj => ⟨hx.1 j, fun h2 => hj ((hx.2 _ (hx.1 j)).unique (ODDEND.sl_rfl hM χ hst _) (by show SL χ st m (jp χ s S i) _; rw [e0]; exact h2))⟩
  have hwn : ∀ j, j ≠ i → jp χ s S j ∈ Wn χ m (Rem χ st m (Joint χ st m s S) (s, i)) s := fun j hj => by
    obtain ⟨-, h1, h2⟩ := PERC.jp_cases χ s S j
    exact (mem_Wn χ).2 ⟨hrem j hj, h1, by omega⟩
  -- the window
  have hset : Wn χ m (Rem χ st m (Joint χ st m s S) (s, i)) s = (Finset.univ.erase i).image (jp χ s S) := by
    ext e
    rw [Finset.mem_image]
    constructor
    · intro he
      have h1 := (mem_Wn χ).1 he
      obtain ⟨j, hj, -⟩ := hx.2 e h1.1.1
      have hj : SL χ st m (jp χ s S j) e := hj
      obtain ⟨-, a1, a2⟩ := PERC.jp_cases χ s S j
      have h2 := win_ne hM χ (s := s) (m := m) ⟨a1, by omega⟩ h1.2 hj
      refine ⟨j, Finset.mem_erase.2 ⟨fun h3 => h1.1.2 ?_, Finset.mem_univ _⟩, h2⟩
      rw [h3, e0] at hj; exact hj
    · rintro ⟨j, hj, rfl⟩; exact hwn j (Finset.mem_erase.1 hj).1
  have hinj : Function.Injective (jp χ s S) := fun a b h => by have := congrArg Prod.snd h; rwa [jp_snd, jp_snd] at this
  have hz : ∀ j, j ≠ i → ¬ IsPl χ (s + 1, j) → c₀ (jp χ s S j) = 0 := fun j hj hn => by
    by_contra h0
    obtain ⟨h1, h2⟩ := h.bt _ (hwn j hj) h0
    rcases jp_time χ (s := s) (S := S) j with h3 | h3 | h3
    · exact hn h3.2
    · rw [h3.1] at h1; exact lt_irrefl _ h1
    · rw [h3.1] at h2; exact lt_irrefl _ h2
  have hdr := h.dr
  have hdr : dv χ (s, i) + dv χ (s + 2, i) = ∑ j ∈ Finset.univ.erase i, c₀ (jp χ s S j) • dv χ (jp χ s S j) := by
    refine hdr.trans ?_
    show ∑ e ∈ Wn χ m (Rem χ st m (Joint χ st m s S) (s, i)) s, _ = _
    rw [hset, Finset.sum_image fun a _ b _ h => hinj h]
  -- patch the column
  classical
  let κ' : B → B → ℝ := fun e k => if k = i then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k
  have hκ' : BC χ s κ' := by
    refine ⟨fun e k he => ?_, fun k hk => ?_⟩
    · show (if k = i then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k) = 0
      split_ifs
      · rfl
      · exact hκ.1 e k he
    · by_cases hki : k = i
      · subst hki
        rw [hdr]
        have : ∀ e, κ' e k • dv χ (s + 1, e) = if e ∈ Finset.univ.erase k then c₀ (jp χ s S e) • dv χ (jp χ s S e) else 0 := fun e => by
          show (if k = k then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k) • _ = _
          rw [if_pos rfl]
          by_cases he : IsPl χ (s + 1, e)
          · have hek : e ≠ k := fun h9 => pl_dis χ (h9 ▸ hk) he
            rw [if_pos he, if_pos (Finset.mem_erase.2 ⟨hek, Finset.mem_univ _⟩), jp_mi χ he]
          · rw [if_neg he, zero_smul]
            by_cases hek : e = k
            · rw [if_neg (by simp [hek])]
            · rw [if_pos (Finset.mem_erase.2 ⟨hek, Finset.mem_univ _⟩), hz e hek he, zero_smul]
        rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_ite_mem, Finset.univ_inter]
      · refine (hκ.2 k hk).trans (Finset.sum_congr rfl fun e _ => ?_)
        show _ = (if k = i then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k) • _
        rw [if_neg hki]
  intro j hj
  refine ⟨hrem j hj, ?_⟩
  by_cases hpj : IsPl χ (s + 1, j)
  · have h1 := (BELTM.bc_num hκ' hpj hp).trans (BELTM.bc_num hκ hpj hp).symm
    have h2 : κ' j i = c₀ (s + 1, j) := by
      show (if i = i then (if IsPl χ (s + 1, j) then c₀ (s + 1, j) else 0) else κ j i) = _
      rw [if_pos rfl, if_pos hpj]
    rw [jp_mi χ hpj, ← h2, h1]
  · rw [hz j hj hpj, hκ.1 j i hpj]
end Fan2
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.ODDEND (RP)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis)
open _root_.FIVEFLIPS (Rem Add)

section Fan2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm2 hst in
theorem flips_T {s : ℤ} {κ : B → B → ℝ} (hκ : BC χ s κ) {y : ℤ × B → V} {f : ℤ → W} {S : Finset Cl} (hA : Fct χ st m (Joint χ st m s ∅) y f (S : Set Cl)) (T : Finset B) :
    T ⊆ Zs χ s → ∃ (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl), Fct χ st m (Joint χ st m s T) y' f' (S' : Set Cl) ∧ (∀ e, IsPl χ (s + 1, e) → y' (s + 1, e) = y (s + 1, e)) ∧
      ∀ z D (w : B → ℂ), (MP hM χ hm2 hst).At z S D → (∀ j, (MP hM χ hm2 hst).psi z (vt χ st m y (jp χ s ∅) j) = (w j).re) → (∀ j, (MP hM χ hm2 hst).im S z (vt χ st m y (jp χ s ∅) j) = (w j).im) →
        (∀ k ∈ Zs χ s, (w k).re = 0 ∧ (w k).im < 0) → (MP hM χ hm2 hst).At z S' D ∧
          ∀ j, (MP hM χ hm2 hst).psi z (vt χ st m y' (jp χ s T) j) = (flS T κ w j).re ∧ (MP hM χ hm2 hst).im S' z (vt χ st m y' (jp χ s T) j) = (flS T κ w j).im := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨y, f, S, by rw [Finset.coe_empty]; exact hA, fun e _ => rfl, fun z D w h1 h2 h3 _ => ⟨h1, fun j => ?_⟩⟩
    have : flS ∅ κ w j = w j := by simp [flS]
    rw [this, Finset.coe_empty]; exact ⟨h2 j, h3 j⟩
  | @insert i T hiT ih =>
    intro hT
    have hi : i ∈ Zs χ s := hT (Finset.mem_insert_self _ _)
    have hT' : T ⊆ Zs χ s := fun k hk => hT (Finset.mem_insert_of_mem hk)
    have hp := (zs_mem χ).1 hi
    have hiT' : i ∉ (T : Set B) := fun h => hiT (Finset.mem_coe.1 h)
    obtain ⟨y', f', S', a1, a2, a3⟩ := ih hT'
    obtain ⟨c₀, hW⟩ := wall_jt hM χ hm2 hst (st := st) (m := m) hp hiT'
    have hnum := wall_num hM χ hm2 hst hp hiT' hκ hW
    obtain ⟨y'', f'', S'', b1, b2, b3⟩ := flip1 hM χ hm2 hst a1 hW
    have v1 : vt χ st m y' (jp χ s T) i = cl χ st m (s, i) (y' (s, i)) := by unfold vt; rw [jp_lo χ hp hiT']
    have v2 : vt χ st m y'' (jp χ s (insert i (T : Set B))) i = cl χ st m (s + 2, i) (y'' (s + 2, i)) := by unfold vt; rw [jp_hi χ hp (Set.mem_insert _ _)]
    have v3 : ∀ j, j ≠ i → vt χ st m y'' (jp χ s (insert i (T : Set B))) j = vt χ st m y' (jp χ s T) j := fun j hj => by
      unfold vt; rw [jp_ne χ hj, b2 _ (hnum j hj).1]
    refine ⟨y'', f'', S'', by rw [Finset.coe_insert]; exact b1, fun e he => ?_, fun z D w h1 h2 h3 h4 => ?_⟩
    · have hei : e ≠ i := fun h => pl_dis χ (h ▸ hp) he
      have := (hnum e hei).1
      rw [jp_mi χ he] at this
      rw [b2 _ this, a2 e he]
    · obtain ⟨c1, c2⟩ := a3 z D w h1 h2 h3 h4
      obtain ⟨d1, d2, d3⟩ := flS_ins χ hκ hT' hi hiT w
      have e1 := c2 i
      rw [v1, d1] at e1
      obtain ⟨g1, g2, g3, g4⟩ := b3 z D c1 (by rw [e1.1]; exact (h4 i hi).1) (by rw [e1.2]; exact (h4 i hi).2)
      refine ⟨g1, fun j => ?_⟩
      rw [Finset.coe_insert]
      by_cases hj : j = i
      · subst hj
        rw [v2, d2, g2, g3, e1.2]
        exact ⟨by rw [Complex.neg_re, (h4 j hi).1, neg_zero], by rw [Complex.neg_im]⟩
      · rw [v3 j hj, d3 j hj, (c2 j).1]
        refine ⟨by rw [Complex.add_re, Complex.re_ofReal_mul, (h4 i hi).1, mul_zero, add_zero], ?_⟩
        have := g4 _ (hnum j hj).1
        rw [(hnum j hj).2, e1.2] at this
        refine this.trans ?_
        rw [Complex.add_im, Complex.im_ofReal_mul]
        exact congrArg (· + _) (c2 j).2

include hM hm2 hst in
/-- **THE NEXT BELT.** For each facet over `J_s` there is a facet over `J_(s+1)` with the same vectors at the places of the time `s + 1`, such that each point of the first facet with the coordinates `w`, `Re w_k = 0` and `Im w_k < 0` at the places `(s, k)`, is in the second facet with the coordinates `flS w`. -/
theorem belt_next {s : ℤ} {κ : B → B → ℝ} (hκ : BC χ s κ) {y : ℤ × B → V} {f : ℤ → W} {S : Finset Cl} (hA : Fct χ st m (Joint χ st m s ∅) y f (S : Set Cl)) :
    ∃ (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl), Fct χ st m (Joint χ st m (s + 1) ∅) y' f' (S' : Set Cl) ∧ Enu χ st m (Joint χ st m (s + 1) ∅) (jp χ s Set.univ) ∧ (∀ e, IsPl χ (s + 1, e) → y' (s + 1, e) = y (s + 1, e)) ∧
      ∀ (e : VC cs) (w : B → ℂ), FlatCo cs χ st m (Joint χ st m s ∅) y (S : Set Cl) (jp χ s ∅) e w → (∀ k ∈ Zs χ s, (w k).re = 0 ∧ (w k).im < 0) →
        FlatCo cs χ st m (Joint χ st m (s + 1) ∅) y' (S' : Set Cl) (jp χ s Set.univ) e (flS (Zs χ s) κ w) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨y', f', S', a1, a2, a3⟩ := flips_T hM χ hm2 hst hκ hA (Zs χ s) (Finset.Subset.refl _)
  rw [jt_zs] at a1
  rw [jp_zs] at a3
  have hx := jp_enu hM χ hm hst (m := m) s Set.univ
  rw [ODDEND.joint_next] at hx
  refine ⟨y', f', S', a1, hx, a2, fun e w h h4 => ?_⟩
  have hF : S ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA)
  obtain ⟨-, D, b1, b2, b3⟩ := pA_of hM χ hm2 hst hF hA (jp_enu hM χ hm hst (m := m) s ∅) h
  obtain ⟨c1, c2⟩ := a3 _ D w b1 b2 b3 h4
  have := at_flat hM χ hm2 hst a1 hx c1 (fun i => (c2 i).1) fun i => (c2 i).2
  rwa [LinearEquiv.apply_symm_apply] at this
end Fan2
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem frame_an)
open _root_.RAYM (Flm)

section Germ
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}
end Germ
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem frame_an)
open _root_.RAYM (Flm)
open _root_.RAY (FlatSys ActSys)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.TUBE (Lab RotM)
open _root_.ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis LinSys Fit hat roA RP roA_q flS_up ex ex_x ex_lab re_all tube_all joint_next)
open _root_.ODDPLAN (IsBelts)

section Belts
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
end Belts
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem)
open _root_.RAYM (Flm)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA)
open _root_.RAY (ActSys ip)
open K1.COVERM (reg_off)
open _root_.COVERM (sm_TV)
open _root_.STARM (Th Th_of ek flm_of)
open _root_.ODDPLAN (vray)

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

/-- **near each point of a closed star there is a regular point with the same real parts** -/
theorem reg_near {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {w₀ : B → ℂ} (hw : ∀ i, 0 ≤ (w₀ i).re) {U : Set (B → ℂ)} (hU : U ∈ 𝓝 w₀) : ∃ w ∈ U, (∀ i, (w i).re = (w₀ i).re) ∧ toVC cs (pA hM χ hm2 hst hF y x w) ∈ Reg cs := by
  set P := MP hM χ hm2 hst with hP
  obtain ⟨D, h1, h2, h3⟩ := pA_at hM χ hm2 hst hF hA hx hw
  set z := pA hM χ hm2 hst hF y x w₀ with hz
  obtain ⟨-, -, -, q1, q2, -, -, -⟩ := P.cov z
  set c : B → ℝ := fun i => ∑ b ∈ D, P.g A (vt χ st m y x i) b with hc
  have ht : Tendsto (fun ε : ℝ => fun i => w₀ i + ((ε * c i : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 w₀) := by
    have : Continuous fun ε : ℝ => fun i => w₀ i + ((ε * c i : ℝ) : ℂ) * Complex.I := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, Complex.ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hp⟩ := ((ht.eventually hU).and self_mem_nhdsWithin).exists
  have hp : 0 < ε := hp
  set q : Cl → ℝ := fun b => P.phi z b + if b ∈ D then ε else 0 with hq
  have hq0 : ∀ b, 0 ≤ q b := fun b => add_nonneg (q2 b) (by split_ifs <;> linarith)
  have hq1 : ∀ b, b ∉ D → q b = 0 := fun b hb => by show P.phi z b + ite _ _ _ = 0; rw [h1.2.2 b hb, ite_eq_right hb, add_zero]
  obtain ⟨u1, u2⟩ := P.uni h1.1 (P.psi z) q q1 hq0 h1.2.1 hq1 _ rfl
  set z' := ∑ a ∈ A, P.psi z a • P.r1 a + ∑ b ∈ D, q b • P.r2 b with hz'
  have hat : P.At z' A D := ⟨h1.1, fun i hi => by rw [u1]; exact h1.2.1 i hi, fun i hi => by rw [u2]; exact hq1 i hi⟩
  have him : ∀ i, P.im A z' (vt χ st m y x i) = (w₀ i).im + ε * c i := fun i => by
    rw [PM.im_eq hat, u2, ← h3 i, PM.im_eq h1, hc]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    show _ * (P.phi z b + ite _ _ _) = _
    rw [ite_eq_left hb]; ring
  have hfl := at_flat hM χ hm2 hst hA hx hat (w := fun i => w₀ i + ((ε * c i : ℝ) : ℂ) * Complex.I) (fun i => by rw [u1, h2 i]; simp) fun i => by rw [him i]; simp
  refine ⟨_, hε, fun i => by simp, ?_⟩
  rw [(pA_of hM χ hm2 hst hF hA hx hfl).1, reg_off hM χ hm2 hst]
  refine off_dfull (offA_MP hM χ hm2 hst) hat fun b hb => ?_
  rw [u2]; show 0 < P.phi z b + ite _ _ _
  rw [ite_eq_left hb]; linarith [q2 b]
end Two
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem)
open _root_.RAYM (Flm)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA)
open _root_.RAY (ActSys ip)
open K1.COVERM (reg_off)
open _root_.COVERM (sm_TV)
open _root_.STARM (Th Th_of ek flm_of)
open _root_.ODDPLAN (vray)

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

theorem tpA_cont {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → V) (x : B → ℤ × B) : Continuous fun w => toVC cs (pA hM χ hm2 hst hF y x w) :=
  Continuous.comp (g := toVC cs) (f := pA hM χ hm2 hst hF y x) (COVERM.TV cs).continuous (pA_cont hM χ hm2 hst hF y x)

theorem two_loc (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {C₁ C₀ : Set (ℤ × B)} {y₁ y₀ : ℤ × B → V} {f₁ f₀ : ℤ → W} {x₁ x₀ : B → ℤ × B} {A₁ A₀ : Finset Cl}
    (hF₁ : A₁ ∈ (MP hM χ hm2 hst).F) (hA₁ : Fct χ st m C₁ y₁ f₁ (A₁ : Set Cl)) (hx₁ : Enu χ st m C₁ x₁) (hF₀ : A₀ ∈ (MP hM χ hm2 hst).F) (hA₀ : Fct χ st m C₀ y₀ f₀ (A₀ : Set Cl)) (hx₀ : Enu χ st m C₀ x₀)
    {Z : Finset B} {κ : B → B → ℝ} (hlk : ∀ (e : VC cs) (w : B → ℂ), FlatCo cs χ st m C₁ y₁ (A₁ : Set Cl) x₁ e w → (∀ k ∈ Z, (w k).re = 0 ∧ (w k).im < 0) → FlatCo cs χ st m C₀ y₀ (A₀ : Set Cl) x₀ e (flS Z κ w))
    {w₀ : B → ℂ} (a1 : ∀ k ∈ Z, (w₀ k).re = 0) (a2 : ∀ e, e ∉ Z → 0 < (w₀ e).re) (a3 : ip w₀ ∈ KS 1 Z κ)
    (s1 : toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) ∈ Θ.source) (r1 : toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) ∈ Reg cs) :
    ∃ Γ, Flm cs χ m R Γ w₀ ∧ (∀ᶠ w in 𝓝 w₀, w ∈ RP B → Th Θ u₀ (pA hM χ hm2 hst hF₁ y₁ x₁ w) = Γ w) ∧
      ∀ᶠ w in 𝓝 w₀, flS Z κ w ∈ RP B → Th Θ u₀ (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w)) = Γ w := by
  have hi : ∀ k ∈ Z, (w₀ k).im < 0 := fun k hk => by have := a3.1 k hk; rw [one_mul] at this; exact this
  have hre : ∀ i, 0 ≤ (w₀ i).re := fun i => by
    by_cases h : i ∈ Z
    · rw [a1 i h]
    · exact (a2 i h).le
  have p1 := tpA_cont hM χ hm2 hst hF₁ y₁ x₁
  have p0 := tpA_cont hM χ hm2 hst hF₀ y₀ x₀
  set e₀ := toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) with he₀
  have h : Θ e₀ ∈ Reg cs := (hV.reg _ s1).2 r1
  have F1 : FlatCo cs χ st m C₁ y₁ (A₁ : Set Cl) x₁ e₀ w₀ := pA_flat hM χ hm2 hst hF₁ hA₁ hx₁ hre
  have F0 := hlk _ _ F1 fun k hk => ⟨a1 k hk, hi k hk⟩
  have e0 : toVC cs (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w₀)) = e₀ := (pA_of hM χ hm2 hst hF₀ hA₀ hx₀ F0).1
  obtain ⟨g, g1, g2, g3⟩ := hV.flat _ s1 h _ _ _ _ _ hA₁ hx₁ ⟨_, F1⟩
  obtain ⟨g', g1', g2', g3'⟩ := hV.flat _ s1 h _ _ _ _ _ hA₀ hx₀ ⟨_, F0⟩
  obtain ⟨l1, Γ, l2, l3, l4⟩ := loc hM hR s1 h F1 g1 g2 g3
  obtain ⟨l1', Γ', l2', l3', l4'⟩ := loc hM hR s1 h F0 g1' g2' g3'
  have cS : Continuous (flS Z κ) := flS_cont Z κ
  -- the matrix
  have hmat := mat hR g1 g2 g1' g2' (flM Z κ) w₀ fun U hU => by
    have t1 : Tendsto (fun δ : B → ℝ => fun i => w₀ i + Complex.I * (δ i : ℂ)) (𝓝 0) (𝓝 w₀) := by
      have : Continuous fun δ : B → ℝ => fun i => w₀ i + Complex.I * (δ i : ℂ) := by fun_prop
      have h := this.tendsto 0
      simpa using h
    have c0 : ContinuousAt (fun w => vc cs (Θ (toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w)))) w₀ := by
      have c2 : ContinuousAt (fun w => Θ (toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w))) w₀ := ContinuousAt.comp (g := Θ) (f := fun w => toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w)) (Θ.continuousAt s1) p1.continuousAt
      exact ContinuousAt.comp (g := vc cs) (f := fun w => Θ (toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w))) STARM.vcC.continuousAt c2
    have im : ∀ᶠ w : B → ℂ in 𝓝 w₀, ∀ k, k ∈ Z → (w k).im < 0 := eventually_all.2 fun k => by
      by_cases hk : k ∈ Z
      · have hn : {w : B → ℂ | (w k).im < 0} ∈ 𝓝 w₀ := (isOpen_lt (by fun_prop : Continuous fun w : B → ℂ => (w k).im) continuous_const).mem_nhds (hi k hk)
        filter_upwards [hn] with w a _ using a
      · exact Eventually.of_forall fun w a => absurd a hk
    filter_upwards [t1.eventually (c0.eventually hU), t1.eventually (p1.continuousAt.eventually g3), t1.eventually (p1.continuousAt.eventually g3'), t1.eventually im] with δ b1 b2 b3 b4
    set w : B → ℂ := fun i => w₀ i + Complex.I * (δ i : ℂ) with hw
    have wr : ∀ i, (w i).re = (w₀ i).re := fun i => by simp [hw]
    have G1 := pA_flat hM χ hm2 hst hF₁ hA₁ hx₁ (w := w) fun i => by rw [wr]; exact hre i
    have G0 := hlk _ _ G1 fun k hk => ⟨by rw [wr]; exact a1 k hk, b4 k hk⟩
    refine ⟨_, b1, (b2 _ G1).symm, (b3 _ G0).symm.trans ?_⟩
    rw [← flM_ap]; rfl
  -- the germs
  have hΓ : ∀ᶠ w in 𝓝 w₀, Γ' (flS Z κ w) = Γ w := by
    have k1 : ∀ᶠ e' in 𝓝 (⟨Θ e₀, h⟩ : Reg cs), g' (vc cs e'.1) = flS Z κ (g (vc cs e'.1)) := by
      refine (CLMAXI.ev_iff (p := fun z => g' z = flS Z κ (g z))).2 (hmat.mono fun z hz => hz.trans ?_)
      rw [← flM_ap]; rfl
    have k2 := open_at (p := fun w => Γ' (flS Z κ w) = Γ w) g1 (by
      filter_upwards [k1, l3, l3'] with e' c1 c2 c3
      rw [← c1, c2, c3])
    rwa [← l1] at k2
  refine ⟨Γ, l2, ?_, ?_⟩
  · filter_upwards [p1.continuousAt.eventually l4, th_ev (u₀ := u₀) p1 s1 h] with w c1 ⟨c2, c3⟩ hw
    rw [c3]
    exact (c1 w (pA_flat hM χ hm2 hst hF₁ hA₁ hx₁ fun i => (hw i).le) c2).symm
  · have q0 : ContinuousAt (fun w => toVC cs (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w))) w₀ := (p0.comp cS).continuousAt
    have q1 : Tendsto (fun w => toVC cs (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w))) (𝓝 w₀) (𝓝 e₀) := by have := q0.tendsto; rwa [e0] at this
    filter_upwards [q1.eventually l4', th_ev (u₀ := u₀) (J := fun w => pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w)) (p0.comp cS) (by rw [e0]; exact s1) (by rw [e0]; exact h), hΓ] with w c1 ⟨c2, c3⟩ c4 hw
    rw [c3, ← c4]
    exact (c1 _ (pA_flat hM χ hm2 hst hF₀ hA₀ hx₀ fun i => (hw i).le) c2).symm
end Two
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem)
open _root_.RAYM (Flm)
open _root_.TUBE (Lab)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA)
open _root_.RAY (ActSys ip)
open K1.COVERM (reg_off)
open _root_.COVERM (sm_TV)
open K1.STARM (FA_ind SU_tr RelA ek_pt)
open _root_.STARM (Th Th_of ek flm_of FA SU SU_re SU_uniq Lst Lst_W rad_abs)
open _root_.ODDPLAN (vray)

section Star
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}
local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- one radius for the source (the proof of `STARM.radA`) -/
theorem rad (hV : PreChart cs χ st m R v Θ) : ∃ r > 0, ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r, r0, hr⟩ := rad_abs (P := PP) c1 c2 (U := toVC cs ⁻¹' Θ.source) (Θ.open_source.preimage (COVERM.TV cs).continuous) (z₀ := STARM.zv χ st m v) hV.src (T := id) continuous_id
    (fun A a k => ∃ D x, FA χ st m v D x A a ∧ SL χ st m (x k) v) fun A a k ⟨D, x, h1, h2⟩ => ⟨h1.memF_k1 hM χ hm2 hst, h1.lst hM χ hst, ek_pt hM χ hm2 hst h1 h2⟩
  exact ⟨r, r0, fun D x A a k h1 h2 z w h3 h4 => hr A a k ⟨D, x, h1, h2⟩ z w h3 h4⟩

include hM hst hm2 in
/-- near the vertex the coordinates are near the vertex, for all facets at once -/
theorem near {r : ℝ} (hr : 0 < r) : ∀ᶠ z in 𝓝 (STARM.zv χ st m v), ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ w, SU PP A a z w → ‖w - ek k‖ < r := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  set z₀ := STARM.zv χ st m v with hz₀
  have ci : ∀ (A : Finset Cl) (u : Cl), Continuous fun z => (PP).im A z u := fun A u => by
    unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ A ∈ (PP).F, ∀ u ∈ (PP).V, |(PP).psi z u - (PP).psi z₀ u| + |(PP).im A z u - (PP).im A z₀ u| < r := by
    refine (Finset.eventually_all _).2 fun A _ => (Finset.eventually_all _).2 fun u _ => ?_
    have hc : Continuous fun z => |(PP).psi z u - (PP).psi z₀ u| + |(PP).im A z u - (PP).im A z₀ u| := (((c1 u).sub continuous_const).abs).add (((ci A u).sub continuous_const).abs)
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [h1] with z hz D x A a k h h2 w hw
  have hA := h.memF_k1 hM χ hm2 hst
  have ha := h.lst hM χ hst
  have h3 := ek_pt hM χ hm2 hst h h2
  refine (pi_norm_lt_iff hr).2 fun i => ?_
  have h4 := hz A hA (a i) (PM.sub_V hA (ha.mem i))
  rw [(hw.2 i).1, (hw.2 i).2, (h3.2 i).1, (h3.2 i).2] at h4
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt h4

include hM hst hm2 in
/-- the value of the chart at given coordinates does not depend on the facet with the vertex (the proof of `STARM.RelA_ind`) -/
theorem ind (hV : PreChart cs χ st m R v Θ) {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z z' : V × V}
    (h : RelA hM χ hm2 hst v D p z) (h' : RelA hM χ hm2 hst v D p z') : Th Θ u₀ z' = Th Θ u₀ z := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨x, A, a, h1, h2⟩ := h
  obtain ⟨x', A', a', h1', h2'⟩ := h'
  obtain ⟨w, w1, rfl, w3⟩ := FA_ind hM χ hm2 hst hv h1 h1'
  have ha := h1.lst hM χ hst
  have e : z' = FUSSRAY.wL cs w z := by
    refine SU_uniq (P := PP) c1 c2 (h1'.memF_k1 hM χ hm2 hst) (Lst_W w ha) (SU_re h2' fun i => ?_) (SU_tr hM χ hm2 hst w ha h2)
    obtain ⟨j, j1, j2⟩ := w3 i
    obtain ⟨y, f, u1, u2, -, -⟩ := h1
    exact ⟨j, j2, TUBE.lab_SL hM χ hst hD.1 hp (u2.1 i) j1⟩
  rw [e, Th_invP χ hV w1]

theorem su_pA {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) {w : B → ℂ} (hw : ∀ i, 0 ≤ (w i).re) : SU PP A (STARM.vt χ st m x y) (pA hM χ hm2 hst hF y x w) w := by
  obtain ⟨D, h1, h2, h3⟩ := pA_at hM χ hm2 hst hF hA hx hw
  exact ⟨⟨D, h1⟩, fun i => ⟨h2 i, h3 i⟩⟩

include hM hst hm2 in
/-- the chart in the coordinates of a star is flat -/
theorem flG {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source)
    (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v) :
    ∀ w ∈ Om k r, toVC cs (pA hM χ hm2 hst hF y x w) ∈ Θ.source ∧ Θ (toVC cs (pA hM χ hm2 hst hF y x w)) ∈ Reg cs ∧ Flm cs χ m R (fun w => Th Θ u₀ (pA hM χ hm2 hst hF y x w)) w := by
  have p1 := tpA_cont hM χ hm2 hst hF y x
  have h1 : ∀ w ∈ Om k r, toVC cs (pA hM χ hm2 hst hF y x w) ∈ Θ.source := fun w hw =>
    hr C x A _ k ⟨y, f, hA, hx, hy, rfl⟩ hk _ w (by rw [← dist_eq_norm]; exact hw.2) (su_pA hM χ hm2 hst hF hA hx fun i => (hw.1 i).le)
  have h2 : ∀ w ∈ Om k r, Θ (toVC cs (pA hM χ hm2 hst hF y x w)) ∈ Reg cs := fun w hw => by
    refine (hV.reg _ (h1 w hw)).2 ((reg_off hM χ hm2 hst _).2 (COVA.off_pos hF fun a ha => ?_))
    obtain ⟨D, -, h2, -⟩ := pA_at hM χ hm2 hst hF hA hx (w := w) fun i => (hw.1 i).le
    obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [h2]; exact hw.1 i
  intro w hw
  refine ⟨h1 w hw, h2 w hw, flm_of (Θ := Θ) (J := fun w => toVC cs (pA hM χ hm2 hst hF y x w)) hM hR (Om_open k r) p1 (fun w hw => ⟨h1 w hw, h2 w hw, ?_⟩) (fun w hw h => Th_of (h1 w hw) h) w hw⟩
  obtain ⟨g, g1, g2, g3⟩ := hV.flat _ (h1 w hw) (h2 w hw) _ _ _ _ _ hA hx ⟨w, pA_flat hM χ hm2 hst hF hA hx fun i => (hw.1 i).le⟩
  refine ⟨g, g1, g2, ?_⟩
  filter_upwards [p1.continuousAt.eventually g3, (Om_open k r).mem_nhds hw] with w' a b
  exact (a w' (pA_flat hM χ hm2 hst hF hA hx fun i => (b.1 i).le)).symm

/-- the tube `f` is the chart in the star of `A` near the vertex -/
noncomputable def On {A : Finset Cl} (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u₀ : Orb cs) (hF : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → V) (x : B → ℤ × B) (k : B) (r : ℝ) (φ : (B → ℂ) → Orb cs) : Prop :=
  ∀ w ∈ Om k r, φ w = Th Θ u₀ (pA hM χ hm2 hst hF y x w)

include hM hst hm2 in
/-- **from one point to the star** -/
theorem spread {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source)
    (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v) {φ : (B → ℂ) → Orb cs} (hφ : ∀ w ∈ RP B, Flm cs χ m R φ w)
    {w₁ : B → ℂ} (h1 : w₁ ∈ Om k r) (h : ∀ᶠ w in 𝓝 w₁, φ w = Th Θ u₀ (pA hM χ hm2 hst hF y x w)) : On hM χ hm2 hst Θ u₀ hF y x k r φ := by
  obtain ⟨U, hU, hU2, hU3⟩ := eventually_nhds_iff.1 h
  exact ODDEND.ident (RAYM.flat_sys hM hR) (Om_conv k r) (fun w hw => hφ w hw.1) (fun w hw => (flG hM χ hm2 hst hR hV hr hF hA hx hy hk w hw).2.2) hU2 h1 hU3 hU
end Star
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem)
open _root_.RAYM (Flm)
open _root_.TUBE (Lab)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA ex ex_x ex_at ex_lab re_all)
open _root_.RAY (ActSys ip)
open K1.COVERM (reg_off)
open _root_.COVERM (sm_TV)
open K1.STARM (FA_ind SU_tr RelA ek_pt)
open _root_.STARM (Th Th_of ek flm_of FA SU SU_re SU_uniq Lst Lst_W rad_abs)
open _root_.ODDPLAN (vray)

section Belt
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}
local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- **from the star of one facet to the clause `belt`** -/
theorem on_belt (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source) (hr0 : 0 < r)
    {D : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hD : IsCl χ st m D) (hv : v ∈ D) (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m D y f (A : Set Cl)) (hx : Enu χ st m D x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v)
    {φ : (B → ℂ) → Orb cs} {H : (ℤ × B → ℂ) → Orb cs} (hH : ∀ p, Lab χ st m D p → (∀ a ∈ D, 0 < (p a).re) → H p = φ fun i => p (x i)) (hO : On hM χ hm2 hst Θ u₀ hF y x k r φ)
    {x' : B → ℤ × B} {A' : Finset Cl} {a' : B → Cl} (h' : FA χ st m v D x' A' a') {k' : B} (hk' : SL χ st m (x' k') v) {z : V × V} {w : B → ℂ} (hw : SU PP A' a' z w) (hn : ‖w - ek k'‖ < r) (hw0 : ∀ i, 0 < (w i).re)
    {p : ℤ × B → ℂ} (hp : Lab χ st m D p) (hpw : ∀ i, p (x' i) = w i) (h : Θ (toVC cs z) ∈ Reg cs) : H p = oc cs ⟨Θ (toVC cs z), h⟩ := by
  have hx' : Enu χ st m D x' := by obtain ⟨y', f', -, h2, -⟩ := h'; exact h2
  have e : w = fun i => p (x' i) := (funext hpw).symm
  have hpos := (re_all hM χ hst hD.1 hx' hp).2 (by rw [← e]; exact fun i => hw0 i)
  have hpos' := (re_all hM χ hst hD.1 hx hp).1 hpos
  have n1 : ‖(fun i => p (x i)) - ek k‖ < r := near_lab hM χ hst hD hv hx hx' hk hk' hp hr0 (by rw [← e]; exact hn)
  rw [hH p hp hpos, hO _ ⟨hpos', by rw [Metric.mem_ball, dist_eq_norm]; exact n1⟩, ← Th_of (u₀ := u₀) (hr _ _ _ _ _ h' hk' _ _ hn hw) h]
  refine ind hM χ hm2 hst hV hD hv hp ⟨x', A', a', h', ?_⟩ ⟨x, A, _, ⟨y, f, hA, hx, hy, rfl⟩, su_pA hM χ hm2 hst hF hA hx fun i => (hpos' i).le⟩
  rw [← e]; exact hw

include hM hst hm2 in
/-- **from the seed to the star of one facet** -/
theorem seed_on (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source) (hr0 : 0 < r) {s : ℤ}
    {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hD : IsCl χ st m (Joint χ st m s ∅)) (hv : v ∈ Joint χ st m s ∅) (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m (Joint χ st m s ∅) y f (A : Set Cl)) (hx : Enu χ st m (Joint χ st m s ∅) x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v)
    {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {φ : (B → ℂ) → Orb cs} (hφ : ∀ w ∈ RP B, Flm cs χ m R φ w) (hH : ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → Hb (Joint χ st m s ∅) p = φ fun i => p (x i))
    (hS : Seed cs χ st m Hb v Θ s) : On hM χ hm2 hst Θ u₀ hF y x k r φ := by
  have hm : 1 ≤ m := by omega
  have csy : Continuous (toVC cs).symm := (COVERM.TV cs).symm.continuous
  obtain ⟨y', f', A0, x', hA0, hx', hy', e, ⟨he, hes⟩, ⟨w, hw, hw0⟩, hev⟩ := hS _ (csy.continuousAt.eventually (by rw [vray_symm χ]; exact near hM χ hm2 hst hr0))
  obtain ⟨A', rfl⟩ : ∃ A' : Finset Cl, (A' : Set Cl) = A0 := ⟨(A_fin hM χ hst hA0).toFinset, by simp⟩
  have hF' : A' ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA0)
  obtain ⟨k', hk', -⟩ := hx'.2 v hv
  obtain ⟨u1, D, u2, u3, u4⟩ := pA_of hM χ hm2 hst hF' hA0 hx' hw
  have hn : ‖w - ek k'‖ < r := he _ x' A' _ k' ⟨y', f', hA0, hx', hy', rfl⟩ hk' w ⟨⟨D, u2⟩, fun i => ⟨u3 i, u4 i⟩⟩
  -- the change of the list
  choose σ hσ hσ' using fun j => hx.2 _ (hx'.1 j)
  set p := ex χ st m x' w with hp
  have p1 : Lab χ st m (Joint χ st m s ∅) p := ex_lab hM χ hst hD.1 hx' w
  have p2 : (fun i => p (x' i)) = w := ex_x hM χ hst hx' w
  set w₁ : B → ℂ := fun i => p (x i) with hw₁
  have p3 : w₁ ∈ RP B := (re_all hM χ hst hD.1 hx p1).1 ((re_all hM χ hst hD.1 hx' p1).2 (by rw [p2]; exact fun i => hw0 i))
  have p4 : w₁ ∈ Om k r := ⟨p3, by rw [Metric.mem_ball, dist_eq_norm]; exact near_lab hM χ hst hD hv hx hx' hk hk' p1 hr0 (by rw [p2]; exact hn)⟩
  have c0 : Continuous fun (w : B → ℂ) (j : B) => w (σ j) := by fun_prop
  have c1 : (fun j => w₁ (σ j)) = w := by
    rw [← p2]; funext j; exact (TUBE.lab_SL hM χ hst hD.1 p1 (hx.1 _) (hσ j)).symm
  have hJ : Continuous fun w : B → ℂ => toVC cs (pA hM χ hm2 hst hF' y' x' fun j => w (σ j)) := (tpA_cont hM χ hm2 hst hF' y' x').comp c0
  have e1 : toVC cs (pA hM χ hm2 hst hF' y' x' fun j => w₁ (σ j)) = e := by rw [c1]; exact u1
  have q1 := flG (u₀ := u₀) hM χ hm2 hst hR hV hr hF' hA0 hx' hy' hk' w ⟨fun i => hw0 i, by rw [Metric.mem_ball, dist_eq_norm]; exact hn⟩
  have q2 : Tendsto (fun w : B → ℂ => toVC cs (pA hM χ hm2 hst hF' y' x' fun j => w (σ j))) (𝓝 w₁) (𝓝 e) := by have := hJ.tendsto w₁; rwa [e1] at this
  refine spread hM χ hm2 hst hR hV hr hF hA hx hy hk hφ p4 ?_
  filter_upwards [q2.eventually hev, th_ev (u₀ := u₀) hJ (by rw [e1]; exact hes) (by rw [e1, ← u1]; exact q1.2.1), (Om_open k r).mem_nhds p4] with w' b1 ⟨b2, b3⟩ b4
  set p' := ex χ st m x w' with hp'
  have r1 : Lab χ st m (Joint χ st m s ∅) p' := ex_lab hM χ hst hD.1 hx w'
  have r2 : (fun i => p' (x i)) = w' := ex_x hM χ hst hx w'
  have r3 : ∀ j, p' (x' j) = w' (σ j) := fun j => ex_at χ hx w' (hx'.1 j) (hσ j)
  have r4 := hH p' r1 ((re_all hM χ hst hD.1 hx r1).2 (by rw [r2]; exact b4.1))
  rw [r2] at r4
  have r5 : ∀ j, 0 < (w' (σ j)).re := fun j => b4.1 _
  rw [← r4, b1 b2 _ (pA_flat hM χ hm2 hst hF' hA0 hx' fun i => (r5 i).le) r5 p' r1 r3, ← b3]
  refine ind hM χ hm2 hst hV hD hv r1 ⟨x, A, _, ⟨y, f, hA, hx, hy, rfl⟩, ?_⟩ ⟨x', A', _, ⟨y', f', hA0, hx', hy', rfl⟩, ?_⟩
  · rw [r2]; exact su_pA hM χ hm2 hst hF hA hx fun i => (b4.1 i).le
  · rw [funext r3]; exact su_pA hM χ hm2 hst hF' hA0 hx' fun i => (r5 i).le

include hM hst hm2 in
/-- **ONE BELT GIVES THE OTHER, in the chart** -/
theorem on_iff (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source) (hr0 : 0 < r)
    {C₁ C₀ : Set (ℤ × B)} {y₁ y₀ : ℤ × B → V} {f₁ f₀ : ℤ → W} {x₁ x₀ : B → ℤ × B} {A₁ A₀ : Finset Cl}
    (hF₁ : A₁ ∈ (MP hM χ hm2 hst).F) (hA₁ : Fct χ st m C₁ y₁ f₁ (A₁ : Set Cl)) (hx₁ : Enu χ st m C₁ x₁) (hF₀ : A₀ ∈ (MP hM χ hm2 hst).F) (hA₀ : Fct χ st m C₀ y₀ f₀ (A₀ : Set Cl)) (hx₀ : Enu χ st m C₀ x₀)
    (hy₁ : y₁ v = lv χ v) (hy₀ : y₀ v = lv χ v) {k : B} (hk₁ : SL χ st m (x₁ k) v) (hk₀ : SL χ st m (x₀ k) v)
    {Z : Finset B} (hkZ : k ∉ Z) {κ : B → B → ℝ} (hlk : ∀ (e : VC cs) (w : B → ℂ), FlatCo cs χ st m C₁ y₁ (A₁ : Set Cl) x₁ e w → (∀ k ∈ Z, (w k).re = 0 ∧ (w k).im < 0) → FlatCo cs χ st m C₀ y₀ (A₀ : Set Cl) x₀ e (flS Z κ w))
    {Q : ℝ → Orb cs → Orb cs} (hQ : ActSys (Flm cs χ m R) roA Q) {φ₁ φ₀ : (B → ℂ) → Orb cs} (h₁ : ∀ w ∈ RP B, Flm cs χ m R φ₁ w) (h₀ : ∀ w ∈ RP B, Flm cs χ m R φ₀ w) (hfit : Fit Q 1 Z κ φ₁ φ₀) :
    On hM χ hm2 hst Θ u₀ hF₁ y₁ x₁ k r φ₁ ↔ On hM χ hm2 hst Θ u₀ hF₀ y₀ x₀ k r φ₀ := by
  have cS : Continuous (flS Z κ) := flS_cont Z κ
  have ce : flS Z κ (ek k) = ek k := by
    funext j; unfold flS ek
    by_cases hj : j ∈ Z
    · have : j ≠ k := fun e => hkZ (e ▸ hj)
      simp [hj, this]
    · rw [ite_eq_right hj, Finset.sum_eq_zero fun k' hk' => ?_, add_zero]
      rw [ite_eq_right (fun e : k' = k => hkZ (e ▸ hk')), mul_zero]
  have hU : Metric.ball (ek k) r ∩ flS Z κ ⁻¹' Metric.ball (ek k) r ∈ 𝓝 (ek k : B → ℂ) := (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage cS)).mem_nhds ⟨Metric.mem_ball_self hr0, by rw [Set.mem_preimage, ce]; exact Metric.mem_ball_self hr0⟩
  obtain ⟨w', b1, b2, b3, b4⟩ := wp_ev Z hkZ κ (interior_mem_nhds.2 hU)
  have cip : Continuous (RAY.ip : (B → ℂ) → B → ℝ) := by unfold RAY.ip; fun_prop
  obtain ⟨w₀, ⟨d1, d2⟩, d3, d4⟩ := reg_near hM χ hm2 hst hF₁ hA₁ hx₁ (w₀ := w') (fun i => by by_cases h : i ∈ Z; exacts [(b2 i h).ge, (b3 i h).le])
    (Filter.inter_mem (isOpen_interior.mem_nhds b1) (((ODDEND.KS_open 1 Z κ).preimage cip).mem_nhds b4))
  have a1 : ∀ k ∈ Z, (w₀ k).re = 0 := fun k hk => by rw [d3, b2 k hk]
  have a2 : ∀ e, e ∉ Z → 0 < (w₀ e).re := fun e he => by rw [d3]; exact b3 e he
  have hre : ∀ i, 0 ≤ (w₀ i).re := fun i => by by_cases h : i ∈ Z; exacts [(a1 i h).ge, (a2 i h).le]
  have d1' := interior_subset d1
  have s1 : toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) ∈ Θ.source := hr C₁ x₁ A₁ _ k ⟨y₁, f₁, hA₁, hx₁, hy₁, rfl⟩ hk₁ _ w₀ (by rw [← dist_eq_norm]; exact d1'.1) (su_pA hM χ hm2 hst hF₁ hA₁ hx₁ hre)
  obtain ⟨Γ, g1, g2, g3⟩ := two_loc (u₀ := u₀) hM χ hm2 hst hR hV hF₁ hA₁ hx₁ hF₀ hA₀ hx₀ hlk a1 a2 d2 s1 d4
  have key := second (RAYM.flat_sys hM hR) (ODDEND.lin_sys hR) hQ h₁ h₀ hfit a1 a2 d2 g1
  obtain ⟨n1, n2⟩ := wall_near (c := κ) a1 a2
  have m1 : ∀ᶠ w in 𝓝 w₀, w ∈ Metric.ball (ek k) r ∧ flS Z κ w ∈ Metric.ball (ek k) r := by
    filter_upwards [isOpen_interior.mem_nhds d1] with w hw using interior_subset hw
  have oR : IsOpen (RP B) := by
    have : RP B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext w; exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
  constructor
  · intro h
    have h3 := key.1 (by filter_upwards [g2, m1] with w c1 c2 c3; rw [h w ⟨c3, c2.1⟩, c1 c3])
    have h4 : ∀ᶠ w in 𝓝 w₀, flS Z κ w ∈ RP B → φ₀ (flS Z κ w) = Th Θ u₀ (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w)) := by filter_upwards [h3, g3] with w c1 c2 c3; rw [c1 c3, c2 c3]
    obtain ⟨w₁, l1, l2, l3⟩ := (n2.and_eventually (h4.eventually_nhds.and m1)).exists
    refine spread hM χ hm2 hst hR hV hr hF₀ hA₀ hx₀ hy₀ hk₀ h₀ (w₁ := flS Z κ w₁) ⟨l1, l3.2⟩ ?_
    have t : Tendsto (flS Z κ) (𝓝 (flS Z κ w₁)) (𝓝 w₁) := by have := cS.tendsto (flS Z κ w₁); rwa [flS_flS] at this
    filter_upwards [t.eventually l2, oR.mem_nhds l1] with w c1 c2
    rw [flS_flS] at c1; exact c1 c2
  · intro h
    have h3 := key.2 (by filter_upwards [g3, m1] with w c1 c2 c3; rw [h _ ⟨c3, c2.2⟩, c1 c3])
    have h4 : ∀ᶠ w in 𝓝 w₀, w ∈ RP B → φ₁ w = Th Θ u₀ (pA hM χ hm2 hst hF₁ y₁ x₁ w) := by filter_upwards [h3, g2] with w c1 c2 c3; rw [c1 c3, c2 c3]
    obtain ⟨w₁, l1, l2, l3⟩ := (n1.and_eventually (h4.eventually_nhds.and m1)).exists
    refine spread hM χ hm2 hst hR hV hr hF₁ hA₁ hx₁ hy₁ hk₁ h₁ (w₁ := w₁) ⟨l1, l3.1⟩ ?_
    filter_upwards [l2, oR.mem_nhds l1] with w c1 c2 using c1 c2
end Belt
end VBELT

namespace VBELT
open _root_.VBELT hiding FlipAt On QU_at at_flat belt_next flG flatCo flip1 flips_T ind near on_belt on_iff pA pA_at pA_cont pA_flat pA_of rad reg_near seed_on spread su_pA tpA_cont two_loc vchart_of_seed wall_jt wall_num
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM hiding near
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open K1.GLUEM
open _root_.HOLM (FlatCo)
open _root_.RAYM (Flm)
open _root_.TUBE (Lab)
open _root_.PERC (Joint jp jp_snd jp_iff)
open _root_.ODDEND (BC flS RP Fit roA)
open _root_.STARM (ek FA SU)
open _root_.ODDPLAN (vray VChart IsBelts IsSt)

section Fin
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem vchart_of_seed (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} (H : IsBelts cs χ st m R Hb) {v : ℤ × B} (hv : IsPl χ v) {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (hV : PreChart cs χ st m R v Θ)
    {s : ℤ} (hs : s = v.1 ∨ s = v.1 - 1) (hS : Seed cs χ st m Hb v Θ s) :
    ∃ Θ' : OpenPartialHomeomorph (VC cs) (VC cs), VChart cs χ st m R Hb v Θ' ∧ Θ'.source ⊆ Θ.source ∧ ∀ e, Θ' e = Θ e := by
  have hm : 1 ≤ m := by omega
  have hR := H.real
  let u₀ : Orb cs := Hb ∅ fun _ => 0
  obtain ⟨t, k⟩ := v
  obtain ⟨s₀, rfl⟩ : ∃ s₀, t = s₀ + 1 := ⟨t - 1, by ring⟩
  obtain ⟨κ, hκ⟩ := ODDEND.bc_ex hM χ hm s₀
  obtain ⟨Q, f₁, f₀, hQ, t1, t0, T1, T0, hfit⟩ := belts_fit hM χ hm hst H hκ
  have cl := PERC.joint_cl hM χ hm hst (m := m)
  have hx₁ : Enu χ st m (Joint χ st m s₀ ∅) (jp χ s₀ ∅) := ODDEND.jp_enu hM χ hm hst (m := m) s₀ ∅
  have j1 : jp χ s₀ ∅ k = (s₀ + 1, k) := jp_mi χ hv
  have j0 : jp χ s₀ Set.univ k = (s₀ + 1, k) := jp_mi χ hv
  have v1 : (s₀ + 1, k) ∈ Joint χ st m s₀ ∅ := j1 ▸ hx₁.1 k
  obtain ⟨-, y₁, -, g₁, -, A₁, -, hA₁, -, hy₁, -, -, -⟩ := STARM.two_ex hM χ hm2 hst (cl s₀ ∅) (cl s₀ ∅) v1 v1 0
  obtain ⟨y₀, g₀, A₀, hA₀, hx₀, hy₀, hlk⟩ := belt_next hM χ hm2 hst hκ hA₁
  have hy₀ : y₀ (s₀ + 1, k) = lv χ (s₀ + 1, k) := (hy₀ k hv).trans hy₁
  have v0 : (s₀ + 1, k) ∈ Joint χ st m (s₀ + 1) ∅ := j0 ▸ hx₀.1 k
  have hF : ∀ {C y f} {A : Finset Cl}, Fct χ st m C y f (A : Set Cl) → A ∈ (MP hM χ hm2 hst).F := fun h => (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h)
  have k1 : SL χ st m (jp χ s₀ ∅ k) (s₀ + 1, k) := by rw [j1]; exact ODDEND.sl_rfl hM χ hst _
  have k0 : SL χ st m (jp χ s₀ Set.univ k) (s₀ + 1, k) := by rw [j0]; exact ODDEND.sl_rfl hM χ hst _
  have hkZ : k ∉ Zs χ s₀ := fun h => ODDEND.pl_dis χ ((zs_mem χ).1 h) hv
  obtain ⟨r, hr0, hr⟩ := rad hM χ hm2 hst hV
  have iff := on_iff (u₀ := u₀) hM χ hm2 hst hR hV hr hr0 (hF hA₁) hA₁ hx₁ (hF hA₀) hA₀ hx₀ hy₁ hy₀ k1 k0 hkZ hlk hQ t1 t0 hfit
  have both : On hM χ hm2 hst Θ u₀ (hF hA₁) y₁ (jp χ s₀ ∅) k r f₁ ∧ On hM χ hm2 hst Θ u₀ (hF hA₀) y₀ (jp χ s₀ Set.univ) k r f₀ := by
    rcases hs with rfl | hs
    · have := seed_on (u₀ := u₀) hM χ hm2 hst hR hV hr hr0 (cl (s₀ + 1) ∅) v0 (hF hA₀) hA₀ hx₀ hy₀ k0 t0 T0 hS
      exact ⟨iff.2 this, this⟩
    · have hs : s = s₀ := by rw [hs]; exact add_sub_cancel_right _ _
      subst hs
      have := seed_on (u₀ := u₀) hM χ hm2 hst hR hV hr hr0 (cl s ∅) v1 (hF hA₁) hA₁ hx₁ hy₁ k1 t1 T1 hS
      exact ⟨this, iff.1 this⟩
  -- the smaller source
  set v : ℤ × B := (s₀ + 1, k) with hvd
  have csy : Continuous (toVC cs).symm := (COVERM.TV cs).symm.continuous
  set N : Set (VC cs) := {e | ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ w, SU (MP hM χ hm2 hst) A a ((toVC cs).symm e) w → ‖w - ek k‖ < r} with hN
  have hN1 : N ∈ 𝓝 (vray cs χ st m v) := by
    have h0 : Tendsto (toVC cs).symm (𝓝 (vray cs χ st m v)) (𝓝 (STARM.zv χ st m v)) := by have := csy.tendsto (vray cs χ st m v); rwa [vray_symm χ] at this
    exact h0.eventually (near hM χ hm2 hst hr0)
  set O : Set (VC cs) := ⋂ g : {g : W // g • vray cs χ st m v = vray cs χ st m v}, (fun e => g.1 • e) ⁻¹' (interior N ∩ Θ.source) with hO
  have hOo : IsOpen O := isOpen_iInter_of_finite fun g => (isOpen_interior.inter Θ.open_source).preimage (cont_smul cs g.1)
  have hO1 : vray cs χ st m v ∈ O := Set.mem_iInter.2 fun g => by
    show g.1 • vray cs χ st m v ∈ interior N ∩ Θ.source
    rw [g.2]; exact ⟨mem_interior_iff_mem_nhds.2 hN1, hV.src⟩
  have hO2 : ∀ e ∈ O, e ∈ N := fun e he => by
    have := Set.mem_iInter.1 he ⟨1, one_smul _ _⟩
    have h2 : (1 : W) • e ∈ interior N ∩ Θ.source := this
    rw [one_smul] at h2; exact interior_subset h2.1
  have hO3 : ∀ g : W, g • vray cs χ st m v = vray cs χ st m v → ∀ e ∈ O, g • e ∈ O := fun g hg e he => Set.mem_iInter.2 fun g' => by
    have := Set.mem_iInter.1 he ⟨g'.1 * g, by rw [mul_smul, hg, g'.2]⟩
    have h2 : (g'.1 * g) • e ∈ interior N ∩ Θ.source := this
    rw [mul_smul] at h2; exact h2
  refine ⟨Θ.restrOpen O hOo, ⟨⟨hV.src, hO1⟩, fun g hg e he => ⟨⟨(hV.inv g hg e he.1).1, hO3 g hg e he.2⟩, (hV.inv g hg e he.1).2⟩, fun e he => hV.reg e he.1, fun e he h => hV.flat e he.1 h, ?_⟩, fun e he => he.1, fun e => rfl⟩
  intro s hs y f A0 x hA hx hy e he h w hw hw0 p hp hpw
  obtain ⟨z, rfl⟩ := (toVC cs).surjective e
  obtain ⟨A, rfl⟩ : ∃ A : Finset Cl, (A : Set Cl) = A0 := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  obtain ⟨-, D, u2, u3, u4⟩ := pA_of hM χ hm2 hst (hF hA) hA hx hw
  have hfa : FA χ st m v (Joint χ st m s ∅) x A (STARM.vt χ st m x y) := ⟨y, f, hA, hx, hy, rfl⟩
  have hsu : SU (MP hM χ hm2 hst) A (STARM.vt χ st m x y) ((toVC cs).symm (toVC cs z)) w := ⟨⟨D, u2⟩, fun i => ⟨u3 i, u4 i⟩⟩
  have hvs : v ∈ Joint χ st m s ∅ := by
    rcases hs with rfl | hs
    · exact v0
    · have hs : s = s₀ := by rw [hs]; exact add_sub_cancel_right _ _
      rw [hs]; exact v1
  obtain ⟨k', hk', -⟩ := hx.2 v hvs
  have hn := hO2 _ he.2 _ _ _ _ _ hfa hk' w hsu
  rw [LinearEquiv.symm_apply_apply] at hsu
  rcases hs with rfl | hs
  · exact on_belt hM χ hm2 hst hV hr hr0 (cl (s₀ + 1) ∅) v0 (hF hA₀) hA₀ hx₀ hy₀ k0 T0 both.2 hfa hk' hsu hn hw0 hp hpw h
  · have hs : s = s₀ := by rw [hs]; exact add_sub_cancel_right _ _
    subst hs
    exact on_belt hM χ hm2 hst hV hr hr0 (cl s ∅) v1 (hF hA₁) hA₁ hx₁ hy₁ k1 T1 both.1 hfa hk' hsu hn hw0 hp hpw h
end Fin
end VBELT
end K1
