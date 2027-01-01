/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FlatGluing
public import Library.MilnorLevelOne.FamilyOfClusters
public import Library.MilnorLevelOne.FlatOnStars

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

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Abs
variable {X E I : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [Fintype I] [DecidableEq I]
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
end Abs
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Th p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ORTHM (IsFramem TFramem)
open _root_.HREALM (IsRealFormm)
open _root_.CLMAXI (rv_emb ev_iff)
open K1.COVERM (reg_off)
open _root_.COVERM (TV TV_ap sm_TV)
open _root_.ODDPLAN (VChart vray)

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable (hM : IsIrreducible M) (χ) (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- a point of the star of `A` has the flat coordinates of `A` (the converse of `HOLREGM.flat_qt`) -/
theorem flatCo {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ∈ Stc χ st m A) : FlatCo cs χ st m C y (A : Set Cl) x (toVC cs z) fun i => QU χ st m A z (cl χ st m (x i) (y (x i))) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A', hl, hzt⟩ := hz
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst hl.2.1
  obtain ⟨x', hx'⟩ := enu_ex hM χ hm hst hB.clu
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  have h2 := flat2 hM χ hm2 hst
  obtain ⟨-, -, p3, p4, -⟩ := h2.2.2.1 A A' hl z hzt
  obtain ⟨A1, A1', -, q1, q2, -⟩ := (h2.1 z).1
  refine ⟨D, y', f', A', x', G, fun i => psiV χ st m z (cl χ st m (x i) (y (x i))), fun j => phiV χ st m z (cl χ st m (x' j) (y' (x' j))), hB, hl.2.2, hx', hG, fun _ => q1 _, fun _ => q2 _, ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    refine p3.trans ?_
    rw [sum_A hM χ hst hA hx, sum_A hM χ hst hB hx']
    rfl
  · funext i
    have hi : cl χ st m (x i) (y (x i)) ∈ A := by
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
variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)}

include hM hst hm2 in
/-- the coordinates of a facet near a point of its star are a frame at the image -/
theorem fr_star (hV : VChart cs χ st m R Hb v Θ) {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : toVC cs z₀ ∈ Θ.source) (h : Θ (toVC cs z₀) ∈ Reg cs) {A' : Finset Cl} (hat : (PP).At z₀ A A') :
    ∃ g, IsFramem cs χ m g ⟨_, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨_, h⟩) ∧ ∀ᶠ z in 𝓝 z₀, ∀ A'', (PP).At z A A'' → ∀ i, (((PP).psi z (vt χ st m x y i) : ℝ) : ℂ) + Complex.I * ((PP).im A z (vt χ st m x y i) : ℝ) = g (vc cs (Θ (toVC cs z))) i := by
  have hS : ∀ z A'', (PP).At z A A'' → z ∈ Stc χ st m A := fun z A'' h => by rw [Stc_eq hM χ hm2 hst]; exact ⟨A'', h⟩
  obtain ⟨g, g1, g2, g3⟩ := hV.flat _ hz h C y f A x hA hx ⟨_, flatCo χ hM hm2 hst hA hx (hS _ _ hat)⟩
  refine ⟨g, g1, g2, ?_⟩
  have ht : Tendsto (toVC cs) (𝓝 z₀) (𝓝 (toVC cs z₀)) := (TV cs).continuous.tendsto z₀
  filter_upwards [ht.eventually g3] with z h3 A'' h4 i
  have := congrFun (h3 _ (flatCo χ hM hm2 hst hA hx (hS _ _ h4))) i
  rw [← this]
  show _ = QU χ st m A z (vt χ st m x y i)
  rw [QU_eq hM χ hm2 hst]; rfl
end Conc
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Th p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ORTHM (IsFramem TFramem)
open _root_.HREALM (IsRealFormm)
open _root_.CLMAXI (rv_emb ev_iff)
open K1.COVERM (reg_off)
open _root_.COVERM (TV TV_ap sm_TV)
open _root_.ODDPLAN (VChart vray)

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable (hM : IsIrreducible M) (χ) (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)}

include hM hst hm2 in
/-- the coordinates of the turned star of `B₀` near an interior point are a frame at the image -/
theorem fr_dual (hR : IsRealFormm cs χ m R) (hV : VChart cs χ st m R Hb v Θ) {B₀ : Finset Cl} (hB : B₀ ∈ (PP).F) {b : B → Cl} (hb : Lst B₀ b)
    {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : toVC cs z₀ ∈ Θ.source) (h : Θ (toVC cs z₀) ∈ Reg cs) (hp : ∀ i, 0 < (PP).phi z₀ (b i)) :
    ∃ k, IsFramem cs χ m k ⟨_, h⟩ ∧ (∀ i, (fun z => k z i) ∈ R ⟨_, h⟩) ∧ ∀ᶠ z in 𝓝 z₀, ∀ i, (((PP).re B₀ z (b i) : ℝ) : ℂ) + Complex.I * ((PP).phi z (b i) : ℝ) = k (vc cs (Θ (toVC cs z))) i := by
  have hm : 1 ≤ m := by omega
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  have hO : (PP).Off z₀ := (reg_off hM χ hm2 hst z₀).1 ((hV.reg _ hz).1 h)
  have posB : ∀ z, (∀ i, 0 < (PP).phi z (b i)) → ∃ A, (PP).At z A B₀ := fun z hz => by
    obtain ⟨A, hA⟩ := COVA.at_pos (P := (PP).dual) hB (z := z) fun a ha => by obtain ⟨i, rfl⟩ := (hb.2 a).1 ha; exact hz i
    exact ⟨A, (PM.At_dual _).1 hA⟩
  obtain ⟨A₀, hA₀⟩ := posB z₀ hp
  have facet : ∀ A, A ∈ (PP).F → ∃ C y f x, Fct χ st m C y f (A : Set Cl) ∧ Enu χ st m C x := fun A hA => by
    obtain ⟨C, y, f, h1⟩ := fcs_ex hM χ hm hst ((mem_Fs hM χ hm hst).1 hA)
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h1.clu
    exact ⟨C, y, f, x, h1, hx⟩
  obtain ⟨C, y, f, x, fA, ex⟩ := facet A₀ ((PP).lkF hA₀.1).1
  set a := vt χ st m x y with ha'
  have ha : Lst A₀ a := lst_vt χ hM hst fA ex
  obtain ⟨g, g1, g2, g3⟩ := fr_star χ hM hm2 hst hV fA ex hz h hA₀
  have ct : ContinuousAt (fun z => vc cs (Θ (toVC cs z))) z₀ := by
    have h1 : ContinuousAt Θ (toVC cs z₀) := Θ.continuousAt hz
    have h2 : ContinuousAt (fun z => toVC cs z) z₀ := (TV cs).continuous.continuousAt
    exact ((vcC (cs := cs)).continuousAt.comp (f := fun z => Θ (toVC cs z)) (h1.comp h2))
  have main : ∀ A₁, (PP).At z₀ A₁ B₀ → ∀ᶠ z in 𝓝 z₀, (PP).At z A₁ B₀ → ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i := by
    intro A₁ hA₁
    obtain ⟨C1, y1, f1, x1, fA1, ex1⟩ := facet A₁ ((PP).lkF hA₁.1).1
    set a1 := vt χ st m x1 y1 with ha1'
    have ha1 : Lst A₁ a1 := lst_vt χ hM hst fA1 ex1
    obtain ⟨q, q1, q2, q3⟩ := fr_star χ hM hm2 hst hV fA1 ex1 hz h hA₁
    let T : B → B → ℝ := fun i j => ∑ b' ∈ B₀, (PP).g A₀ (a i) b' * (PP).h B₀ b' (a1 j)
    have gl : ∀ z, (PP).At z A₁ B₀ → ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) =
        ∑ j, (T i j : ℂ) * ((((PP).psi z (a1 j) : ℝ) : ℂ) + Complex.I * ((PP).im A₁ z (a1 j) : ℝ)) := fun z hz i => by
      have h1 := PM.glue hO hA₀ hA₁ hz ⟨a i, ha.mem i⟩
      rw [← hb.sum (fun b' => (PP).g A₀ (a i) b' * (PP).re B₀ z b')]
      refine h1.trans ?_
      show ∑ v : A₁, ((∑ b' ∈ B₀, (PP).g A₀ (a i) b' * (PP).h B₀ b' v : ℝ) : ℂ) * (PP).QA A₁ z v = _
      rw [Finset.sum_coe_sort A₁ (fun v => ((∑ b' ∈ B₀, (PP).g A₀ (a i) b' * (PP).h B₀ b' v : ℝ) : ℂ) * (PP).QA A₁ z v), ha1.sum]
      rfl
    have hφ : ∀ i, (fun z => ∑ j, (T i j : ℂ) * q z j) ∈ R ⟨_, h⟩ := fun i => ODDEND.real_sum hR (g := fun j z => q z j) q2 (T i)
    choose c hc using fun i => span_R hR g1 g2 (hφ i)
    have ev : ∀ᶠ z in 𝓝 z₀, (∀ A'', (PP).At z A₀ A'' → ∀ i, (((PP).psi z (a i) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i) ∧
        (∀ A'', (PP).At z A₁ A'' → ∀ i, (((PP).psi z (a1 i) : ℝ) : ℂ) + Complex.I * ((PP).im A₁ z (a1 i) : ℝ) = q (vc cs (Θ (toVC cs z))) i) ∧
        ∀ i, ∑ j, (T i j : ℂ) * q (vc cs (Θ (toVC cs z))) j = ∑ k, (c i k : ℂ) * g (vc cs (Θ (toVC cs z))) k :=
      g3.and (q3.and (ct.eventually (eventually_all.2 hc)))
    have e1 : ∀ z, ((∀ A'', (PP).At z A₀ A'' → ∀ i, (((PP).psi z (a i) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i) ∧
        (∀ A'', (PP).At z A₁ A'' → ∀ i, (((PP).psi z (a1 i) : ℝ) : ℂ) + Complex.I * ((PP).im A₁ z (a1 i) : ℝ) = q (vc cs (Θ (toVC cs z))) i) ∧
        ∀ i, ∑ j, (T i j : ℂ) * q (vc cs (Θ (toVC cs z))) j = ∑ k, (c i k : ℂ) * g (vc cs (Θ (toVC cs z))) k) → (PP).At z A₁ B₀ → (PP).At z A₀ B₀ →
        ∀ i, (PP).im A₀ z (a i) = ∑ k, c i k * (PP).im A₀ z (a k) := by
      rintro z ⟨u1, u2, u3⟩ h1 h0 i
      have h2 := gl z h1 i
      simp only [u2 _ h1] at h2
      rw [u3 i] at h2
      simp only [← u1 _ h0] at h2
      have h3 := congrArg Complex.im h2
      simpa using h3
    have cI : ∀ i k, c i k = if i = k then 1 else 0 := by
      have e2 : ∀ i l, (PP).g A₀ (a i) (b l) = ∑ k, c i k * (PP).g A₀ (a k) (b l) := fun i l => by
        have ht : Tendsto (fun t : ℝ => z₀ + t • (PP).r2 (b l)) (𝓝[>] 0) (𝓝 z₀) := by
          have : Continuous fun t : ℝ => z₀ + t • (PP).r2 (b l) := by fun_prop
          have h1 := this.tendsto 0
          rw [zero_smul, add_zero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        obtain ⟨t, h1, h2⟩ := ((ht.eventually ev).and self_mem_nhdsWithin).exists
        have h2 : (0 : ℝ) < t := h2
        obtain ⟨r1, -, r2⟩ := ray2 hA₀ (hb.mem l) h2.le
        obtain ⟨r3, -, -⟩ := ray2 hA₁ (hb.mem l) h2.le
        have s1 := e1 _ h1 r3 r1 i
        have s0 := e1 _ ev.self_of_nhds hA₁ hA₀ i
        simp only [r2, mul_add, Finset.sum_add_distrib] at s1
        rw [← s0, add_right_inj] at s1
        have s2 : t * (PP).g A₀ (a i) (b l) = t * ∑ k, c i k * (PP).g A₀ (a k) (b l) := by
          rw [s1, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        exact mul_left_cancel₀ h2.ne' s2
      intro i k
      rw [← lkg hA₀.1 ha hb i k]
      simp only [e2 i, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e3 : ∀ j, ∑ l, c i j * (PP).g A₀ (a j) (b l) * (PP).h B₀ (b l) (a k) = c i j * if j = k then 1 else 0 := fun j => by
        rw [← lkg hA₀.1 ha hb j k, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl fun j _ => e3 j]; simp
    filter_upwards [ev] with z ⟨u1, u2, u3⟩ hz1 i
    rw [gl z hz1 i]
    simp only [u2 _ hz1]
    rw [u3 i]
    simp [cI, apply_ite Complex.ofReal, ite_mul]
  have all : ∀ᶠ z in 𝓝 z₀, ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i ∧ (PP).im A₀ z (a i) = ∑ l, (PP).g A₀ (a i) (b l) * (PP).phi z (b l) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, ∀ A₁ ∈ (PP).F, (PP).At z₀ A₁ B₀ → (PP).At z A₁ B₀ → ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i := by
      refine (Filter.eventually_all_finset _).2 fun A₁ _ => ?_
      by_cases h2 : (PP).At z₀ A₁ B₀
      · filter_upwards [main A₁ h2] with z hz _ h3 using hz h3
      · exact Eventually.of_forall fun z h3 => absurd h3 h2
    have h2 : ∀ᶠ z in 𝓝 z₀, ∀ i, 0 < (PP).phi z (b i) := eventually_all.2 fun i => ((c2 (b i)).tendsto z₀).eventually (lt_mem_nhds (hp i))
    filter_upwards [h1, h2, PM.near (P := PP) c1 c2 z₀] with z u1 u2 u3 i
    obtain ⟨A₁, hA₁⟩ := posB z u2
    exact ⟨u1 A₁ ((PP).lkF hA₁.1).1 (u3 _ _ hA₁) hA₁ i, by rw [PM.im_eq hA₁, hb.sum]⟩
  let k : (B → ℂ) → B → ℂ := fun z j => ∑ i, (((PP).h B₀ (b j) (a i) : ℝ) : ℂ) * g z i
  have hk : ∀ j, (fun z => k z j) ∈ R ⟨_, h⟩ := fun j => ODDEND.real_sum hR (g := fun i z => g z i) g2 fun i => (PP).h B₀ (b j) (a i)
  refine ⟨k, FLOW1M.frame_of_indep hR hk fun c hc => ?_, hk, ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 (vc cs (Θ (toVC cs z₀))), ∑ i, ((∑ j, c j * (PP).h B₀ (b j) (a i) : ℝ) : ℂ) * g z i = 0 := by
      filter_upwards [hc] with z hz
      rw [← hz]
      simp only [k, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by push_cast; ring
    have h2 := FLOW1M.frame_uniq g1 h1
    funext l
    have h3 : ∑ i, (∑ j, c j * (PP).h B₀ (b j) (a i)) * (PP).g A₀ (a i) (b l) = 0 := Finset.sum_eq_zero fun i _ => by
      have := congrFun h2 i
      rw [show (∑ j, c j * (PP).h B₀ (b j) (a i)) = 0 from Complex.ofReal_eq_zero.1 this, zero_mul]
    simp only [Finset.sum_mul] at h3
    rw [Finset.sum_comm] at h3
    have e3 : ∀ j, ∑ i, c j * (PP).h B₀ (b j) (a i) * (PP).g A₀ (a i) (b l) = c j * if j = l then 1 else 0 := fun j => by
      rw [← lkh hA₀.1 ha hb j l, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun j _ => e3 j] at h3
    simpa using h3
  · filter_upwards [all] with z hz j
    show _ = ∑ i, (((PP).h B₀ (b j) (a i) : ℝ) : ℂ) * g (vc cs (Θ (toVC cs z))) i
    simp only [← (hz _).1]
    have e1 : ∀ i, (((PP).h B₀ (b j) (a i) : ℝ) : ℂ) * (((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ)) =
        ∑ l, (((PP).h B₀ (b j) (a i) * (PP).g A₀ (a i) (b l) : ℝ) : ℂ) * (((PP).re B₀ z (b l) : ℝ) + Complex.I * ((PP).phi z (b l) : ℝ)) := fun i => by
      rw [(hz i).2, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_comm]
    have e2 : ∀ l, ∑ i, (((PP).h B₀ (b j) (a i) * (PP).g A₀ (a i) (b l) : ℝ) : ℂ) * (((PP).re B₀ z (b l) : ℝ) + Complex.I * ((PP).phi z (b l) : ℝ)) =
        if j = l then (((PP).re B₀ z (b l) : ℝ) + Complex.I * ((PP).phi z (b l) : ℝ) : ℂ) else 0 := fun l => by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, lkh hA₀.1 ha hb j l]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun l _ => e2 l]; simp
end Conc
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Th p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ORTHM (IsFramem TFramem)
open _root_.HREALM (IsRealFormm)
open _root_.CLMAXI (rv_emb ev_iff)
open K1.COVERM (reg_off)
open _root_.COVERM (TV TV_ap sm_TV)
open _root_.ODDPLAN (VChart vray)

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {st : B → B} {u₀ : Orb cs}
variable (hM : IsIrreducible M) (χ) (hm2 : 1 ≤ m)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- **the chart is flat in the coordinates of a star** -/
theorem flm_star (hR : IsRealFormm cs χ m R) (hV : VChart cs χ st m R Hb v Θ) {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {J : (B → ℂ) → (B →₀ ℝ) × (B →₀ ℝ)} (hJ : Continuous J) (hJ2 : ∀ w, (∀ i, 0 ≤ (w i).re) → SU PP A (vt χ st m x y) (J w) w)
    {N : Set (B → ℂ)} (hN : IsOpen N) (h1 : ∀ w ∈ N, ∀ i, 0 < (w i).re) (h2 : ∀ w ∈ N, toVC cs (J w) ∈ Θ.source) : ∀ w ∈ N, RAYM.Flm cs χ m R (fun w => Th Θ u₀ (J w)) w := by
  have hm : 1 ≤ m := by omega
  have ha := lst_vt χ hM hst hA hx
  have hF : A ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA)
  refine flm_of (Θ := Θ) (J := fun w => toVC cs (J w)) hM hR hN ((TV cs).continuous.comp hJ) (fun w hw => ⟨h2 w hw, ?_⟩) fun w hw h => Th_of (h2 w hw) h
  have hw0 := hJ2 w fun i => (h1 w hw i).le
  have hO : (PP).Off (J w) := COVA.off_pos hF fun a ha' => by obtain ⟨i, rfl⟩ := (ha.2 a).1 ha'; rw [(hw0.2 i).1]; exact h1 w hw i
  have h : Θ (toVC cs (J w)) ∈ Reg cs := (hV.reg _ (h2 w hw)).2 ((reg_off hM χ hm2 hst _).2 hO)
  obtain ⟨⟨A', hA'⟩, -⟩ := hw0
  obtain ⟨g, g1, g2, g3⟩ := fr_star χ hM hm2 hst hV hA hx (h2 w hw) h hA'
  refine ⟨h, g, g1, g2, ?_⟩
  filter_upwards [(hJ.tendsto w).eventually g3, hN.mem_nhds hw] with w' h3 h4
  obtain ⟨⟨A'', hA''⟩, h5⟩ := hJ2 w' fun i => (h1 w' h4 i).le
  funext i
  rw [← h3 A'' hA'' i, (h5 i).1, (h5 i).2]
  apply Complex.ext <;> simp

include hM hst hm2 in
/-- **the chart is flat in the coordinates of a turned star** -/
theorem flm_dual (hR : IsRealFormm cs χ m R) (hV : VChart cs χ st m R Hb v Θ) {B₀ : Finset Cl} (hB : B₀ ∈ (PP).F) {b : B → Cl} (hb : Lst B₀ b)
    {J : (B → ℂ) → (B →₀ ℝ) × (B →₀ ℝ)} (hJ : Continuous J) (hJ2 : ∀ w, (∀ i, 0 ≤ (w i).re) → SU (PP).dual B₀ b (J w) w) {σ : ℝ} (hσ : σ * σ = 1)
    {N : Set (B → ℂ)} (hN : IsOpen N) (h1 : ∀ w ∈ N, ∀ i, 0 < σ * (w i).im) (h2 : ∀ w ∈ N, toVC cs (J (tn σ w)) ∈ Θ.source) : ∀ w ∈ N, RAYM.Flm cs χ m R (fun w => Th Θ u₀ (J (tn σ w))) w := by
  have hm : 1 ≤ m := by omega
  let N' : Set (B → ℂ) := (fun w : B → ℂ => fun i => (σ : ℂ) * w i) ⁻¹' N
  have hss : ∀ w : B → ℂ, (fun i => (σ : ℂ) * ((σ : ℂ) * w i)) = w := fun w => by
    funext i; rw [← mul_assoc, ← Complex.ofReal_mul, hσ]; simp
  have htn : ∀ w : B → ℂ, tn 1 w = tn σ fun i => (σ : ℂ) * w i := fun w => by
    funext i
    apply Complex.ext
    · simp only [tn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rw [← mul_assoc, hσ]
    · simp only [tn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rw [← mul_assoc, hσ]
  have hN' : IsOpen N' := hN.preimage (by fun_prop)
  have pos : ∀ w ∈ N', ∀ i, 0 < (w i).im := fun w hw i => by
    have := h1 _ hw i
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc, hσ, one_mul] at this; exact this
  have src : ∀ w ∈ N', toVC cs (J (tn 1 w)) ∈ Θ.source := fun w hw => by rw [htn]; exact h2 _ hw
  have hJt : Continuous fun w => J (tn 1 w) := hJ.comp (tn_cont 1)
  have hS : ∀ w ∈ N', SU (PP).dual B₀ b (J (tn 1 w)) (tn 1 w) := fun w hw => hJ2 _ fun i => by simp only [tn, one_mul]; exact (pos w hw i).le
  have main : ∀ w ∈ N', RAYM.Flm cs χ m R (fun w => Th Θ u₀ (J (tn 1 w))) w := by
    refine flm_of (Θ := Θ) (J := fun w => toVC cs (J (tn 1 w))) hM hR hN' ((TV cs).continuous.comp hJt) (fun w hw => ⟨src w hw, ?_⟩) fun w hw h => Th_of (src w hw) h
    have hw0 := hS w hw
    have hp : ∀ i, 0 < (PP).phi (J (tn 1 w)) (b i) := fun i => by
      have : (PP).phi (J (tn 1 w)) (b i) = 1 * (w i).im := (hw0.2 i).1
      rw [this, one_mul]; exact pos w hw i
    have hO : (PP).Off (J (tn 1 w)) := COVA.off_dual (P := (PP).dual) (COVA.off_pos (P := (PP).dual) hB fun a ha' => by obtain ⟨i, rfl⟩ := (hb.2 a).1 ha'; exact hp i)
    have h : Θ (toVC cs (J (tn 1 w))) ∈ Reg cs := (hV.reg _ (src w hw)).2 ((reg_off hM χ hm2 hst _).2 hO)
    obtain ⟨g, g1, g2, g3⟩ := fr_dual χ hM hm2 hst hR hV hB hb (src w hw) h hp
    refine ⟨h, g, g1, g2, ?_⟩
    filter_upwards [(hJt.tendsto w).eventually g3, hN'.mem_nhds hw] with w' h3 h4
    have h5 := hS w' h4
    funext i
    rw [← h3 i]
    have e1 : (PP).phi (J (tn 1 w')) (b i) = 1 * (w' i).im := (h5.2 i).1
    have e2 : (PP).re B₀ (J (tn 1 w')) (b i) = 1 * (w' i).re := (h5.2 i).2
    rw [e1, e2]
    apply Complex.ext <;> simp
  intro w hw
  have hT : (Matrix.diagonal fun _ : B => σ) * (Matrix.diagonal fun _ : B => σ) = 1 := by rw [Matrix.diagonal_mul_diagonal, hσ]; exact Matrix.diagonal_one
  have ed : ∀ w : B → ℂ, (fun i => ∑ j, ((Matrix.diagonal (fun _ : B => σ) i j : ℝ) : ℂ) * w j) = fun i => (σ : ℂ) * w i := fun w => by
    funext i; simp [Matrix.diagonal_apply, apply_ite Complex.ofReal, ite_mul]
  have h5 := ODDEND.lin_sys hR _ _ hT (fun w => Th Θ u₀ (J (tn 1 w))) w (by rw [ed]; exact main _ (by show (fun i => (σ : ℂ) * ((σ : ℂ) * w i)) ∈ N; rw [hss]; exact hw))
  refine h5.congr (Eventually.of_forall fun w' => ?_)
  show Th Θ u₀ (J (tn 1 fun i => ∑ j, ((Matrix.diagonal (fun _ : B => σ) i j : ℝ) : ℂ) * w' j)) = Th Θ u₀ (J (tn σ w'))
  rw [ed, htn, hss]
end Conc
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Th p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ODDEND (flS flM)
open _root_.ODDPLAN (VChart vray)

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
theorem _root_.STARM.FA.memF_k1 {v : ℤ × B} {D : Set (ℤ × B)} {x : B → ℤ × B} {A : Finset Cl} {a : B → Cl} (h : FA χ st m v D x A a) : A ∈ (PP).F := by
  obtain ⟨y, f, h1, -, -, -⟩ := h; exact (mem_Fs hM χ (by omega) hst).2 (fct_mem χ hM (by omega) hst h1)

include hM hst hm2 in
/-- two clusters with the common label `v` have facets with the vertex `[v; l_v]` that come from one element of `W` at the time `s` -/
theorem two_ex {D D' : Set (ℤ × B)} (hD : IsCl χ st m D) (hD' : IsCl χ st m D') {v : ℤ × B} (hv : v ∈ D) (hv' : v ∈ D') (s : ℤ) :
    ∃ (g : W) (y y' : ℤ × B → B →₀ ℝ) (f f' : ℤ → W) (A A' : Finset Cl), Fct χ st m D y f (A : Set Cl) ∧ Fct χ st m D' y' f' (A' : Set Cl) ∧ y v = lv χ v ∧ y' v = lv χ v ∧
      (∀ e ∈ Wn χ m D s, y e = ρ cs g (lv χ e)) ∧ ∀ e ∈ Wn χ m D' s, y' e = ρ cs g (lv χ e) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst hD 1 s
  obtain ⟨y', f', h1', h2'⟩ := fct_ex hM χ hm hst hD' 1 s
  have e1 : ∀ e ∈ Wn χ m D s, y e = lv χ e := fun e he => by rw [h1.el s e he, h2]; simp
  have e1' : ∀ e ∈ Wn χ m D' s, y' e = lv χ e := fun e he => by rw [h1'.el s e he, h2']; simp
  have hvv : y v = y' v := by
    obtain ⟨k, hk1, hk2⟩ := win_ex hM χ (m := m) (st := st) s v
    have h3 := e1 _ ((mem_Wn χ).2 ⟨hD.1.sh v hv k, hk1, hk2⟩)
    have h3' := e1' _ ((mem_Wn χ).2 ⟨hD'.1.sh v hv' k, hk1, hk2⟩)
    rw [tw_all hM χ hst hD.1 h1.tw hv k] at h3
    rw [tw_all hM χ hst hD'.1 h1'.tw hv' k, ← h3] at h3'
    have := congrArg (sgv (↑m * k : ℤ)) h3'
    rw [sgv_sgv, sgv_sgv] at this; exact this.symm
  have hv0 : y v = ρ cs (f v.1) (lv χ v) := h1.el v.1 v ((mem_Wn χ).2 ⟨hv, le_rfl, by have := two_h hM χ hm2; omega⟩)
  have fA := fct_W χ (f v.1)⁻¹ h1
  have fA' := fct_W χ (f v.1)⁻¹ h1'
  refine ⟨(f v.1)⁻¹, _, _, _, _, (A_fin hM χ hst fA).toFinset, (A_fin hM χ hst fA').toFinset, by rw [Set.Finite.coe_toFinset]; exact fA, by rw [Set.Finite.coe_toFinset]; exact fA', ?_, ?_, fun e he => ?_, fun e he => ?_⟩
  · show ρ cs (f v.1)⁻¹ (y v) = _
    rw [hv0, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · show ρ cs (f v.1)⁻¹ (y' v) = _
    rw [← hvv, hv0, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · show ρ cs (f v.1)⁻¹ (y e) = _; rw [e1 e he]
  · show ρ cs (f v.1)⁻¹ (y' e) = _; rw [e1' e he]

include hM hst hm2 in
/-- a facet over `D`, linked with itself -/
theorem FL_self {D : Set (ℤ × B)} (hD : IsCl χ st m D) {v : ℤ × B} (hv : v ∈ D) {x : B → ℤ × B} (hx : Enu χ st m D x) : FL χ st m v D D x x fun i k => if i = k then 1 else 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨g, y, -, f, -, A, -, h1, -, h2, -⟩ := two_ex hM χ hm2 hst hD hD hv hv 0
  have ha := lst_vt χ hM hst h1 hx
  have hF : A ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1)
  refine ⟨A, A, _, _, ⟨y, f, h1, hx, h2, rfl⟩, ⟨y, f, h1, hx, h2, rfl⟩, (PP).self hF, fun i k => ?_⟩
  refine ((PP).gs hF _ (ha.mem i) _ (ha.mem k)).trans ?_
  show _ = if i = k then (1 : ℝ) else 0
  by_cases h : i = k
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun e => h (ha.1 e)]

include hM hst hm2 in
/-- **THE LINKED PAIR OF A FLIP**: the labels `x k`, `k ∈ F`, all at the time `s`, are replaced by later labels `x' k`, at most `h` later, with `d(x' k) = - d(x k) + ∑ c_ik d(x i)`: the facets are linked, with the matrix of the flip -/
theorem FL_flip {D D' : Set (ℤ × B)} (hD : IsCl χ st m D) (hD' : IsCl χ st m D') {v : ℤ × B} (hv : v ∈ D) (hv' : v ∈ D') {x x' : B → ℤ × B} (hx : Enu χ st m D x) (hx' : Enu χ st m D' x')
    (F : Finset B) (c : B → B → ℝ) (s : ℤ) (w1 : ∀ i, x i ∈ Wn χ m D s) (w1' : ∀ i, x' i ∈ Wn χ m D' s) (e : ∀ i, i ∉ F → x' i = x i) (t : ∀ i ∈ F, (x i).1 = s ∧ (x' i).1 ≤ s + χ.order)
    (r : ∀ k ∈ F, dv χ (x' k) = -dv χ (x k) + ∑ i ∈ Finset.univ.filter (· ∉ F), c i k • dv χ (x i)) (r' : ∀ k ∈ F, ∀ i, i ∉ F → c i k ≠ 0 → (x i).1 ≤ (x' k).1) :
    FL χ st m v D D' x x' (flM F c) := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  obtain ⟨g, y, y', f, f', A, A', h1, h1', h2, h2', h3, h3'⟩ := two_ex hM χ hm2 hst hD hD' hv hv' s
  have ha := lst_vt χ hM hst h1 hx
  have ha' := lst_vt χ hM hst h1' hx'
  have hF : A ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1)
  have hF' : A' ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1')
  have em : ∀ i, i ∉ F → vt χ st m x' y' i = vt χ st m x y i := fun i hi => by
    unfold vt; rw [h3' _ (w1' i), h3 _ (w1 i), e i hi]
  have lk : LK χ st m A A' := by
    refine ⟨fct_mem χ hM hm hst h1, fct_mem χ hM hm hst h1', fun u hu u' hu' => ?_⟩
    obtain ⟨i, rfl⟩ := (ha.2 u).1 hu
    obtain ⟨j, rfl⟩ := (ha'.2 u').1 hu'
    by_cases hi : i ∈ F
    · by_cases hj : j ∈ F
      · refine ⟨x i, x' j, g, hD.1.pl _ (hx.1 i), hD'.1.pl _ (hx'.1 j), ?_, ?_, ?_, ?_, Or.inl ?_⟩
        · have := ((mem_Wn χ).1 (w1' j)).2.1; have := (t i hi).1; omega
        · have := ((mem_Wn χ).1 (w1' j)).2.2; have := (t i hi).1; omega
        · unfold vt; rw [h3 _ (w1 i)]
        · unfold vt; rw [h3' _ (w1' j)]
        · have := (t j hj).2; have := (t i hi).1; omega
      · exact lk_self hM χ hm hst h1 _ (ha.mem i) _ (by rw [em j hj]; exact ha.mem j)
    · exact lk_self hM χ hm hst h1' _ (by rw [← em i hi]; exact ha'.mem i) _ (ha'.mem j)
  refine ⟨A, A', _, _, ⟨y, f, h1, hx, h2, rfl⟩, ⟨y', f', h1', hx', h2', rfl⟩, lk, fun i k => ?_⟩
  by_cases hk : k ∈ F
  · set z := x' k with hz
    have hz1 : s ≤ z.1 := ((mem_Wn χ).1 (w1' k)).2.1
    have hz2 : z.1 ≤ s + χ.order := (t k hk).2
    have hz3 : (x k).1 = s := (t k hk).1
    have hz4 : ∀ i, s ≤ (x i).1 := fun i => ((mem_Wn χ).1 (w1 i)).2.1
    set X : B → ℤ × B := fun i => lif χ st m (z.1 + (1 - Lp χ m)) (x i) with hX
    have hXe : Enu χ st m D X := enu_lif hM χ hst hD.1 hx _
    have hXi : Function.Injective X := enu_inj hM χ hst hD.1 hx _
    have ek : ∀ i, z.1 + (1 - Lp χ m) ≤ (x i).1 → (x i).1 ≤ z.1 → X i = x i := fun i h4 h5 => lif_eq hM χ hst (SL_refl χ _) ⟨h4, by omega⟩
    have hXk : X k = x k := ek k (by omega) (by omega)
    have hXc : ∀ i, i ∉ F → c i k ≠ 0 → X i = x i := fun i hi hc => ek i (by have := hz4 i; omega) (r' k hk i hi hc)
    let G : ℤ × B → ℝ := fun u => ∑ j, if X j = u then flM F c j k else 0
    have hG : ∀ j, G (X j) = flM F c j k := fun j => by
      show ∑ l, (if X l = X j then flM F c l k else 0) = _
      rw [Finset.sum_eq_single j (fun l _ hl => ite_eq_right fun h => hl (hXi h)) (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]
    have hsum : dv χ z = ∑ u ∈ Wn χ m D (z.1 + (1 - Lp χ m)), G u • dv χ u := by
      rw [sum_Wn hM χ hst hD.1 hx, r k hk]
      show _ = ∑ j, G (X j) • dv χ (X j)
      simp only [hG]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)]
      congr 1
      · rw [Finset.sum_eq_single k (fun j hj hjk => ?_) (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) h)]
        · rw [hXk]; simp [flM, hk]
        · have : j ∈ F := (Finset.mem_filter.1 hj).2
          have h' : ¬ k = j := fun h => hjk h.symm
          simp [flM, this, h']
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj : j ∉ F := (Finset.mem_filter.1 hj).2
        have hkj : k ≠ j := fun h => hj (h ▸ hk)
        have : flM F c j k = c j k := by simp [flM, hj, hk, hkj]
        rw [this]
        by_cases hc : c j k = 0
        · simp [hc]
        · rw [hXc j hj hc]
    have hw := lif_win hM χ (m := m) (st := st) (z.1 + (1 - Lp χ m)) (x i)
    have h5 := cf_eq hM χ hm hst (δ := 1 - Lp χ m) h1 (x := X i) (z := z) (hXe.1 i) (hD'.1.pl _ (hx'.1 k)) hw.1 hw.2 hsum (y' z)
    rw [hG] at h5
    refine Eq.trans ?_ h5
    show cf χ st m (1 - Lp χ m) _ _ _ = _
    congr 1
    exact (FIVEFLIPS.vtx_lift hM χ hst h1 (hx.1 i) _).symm
  · rw [em k hk]
    refine ((PP).gs hF _ (ha.mem i) _ (ha.mem k)).trans ?_
    by_cases h : i = k
    · subst h; simp [flM, hk]
    · rw [ite_eq_right fun e => h (ha.1 e)]
      have h' : ¬ k = i := fun e => h e.symm
      by_cases hi : i ∈ F
      · simp [flM, hi, h']
      · simp [flM, hi, hk, h']
end Conc
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Th p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ODDEND (flS flM Fl0 BC)
open _root_.ODDPLAN (VChart vray)
open _root_.PERC (Joint jp)
open _root_.TUBE (WallC Lab)
open _root_.FIVEFLIPS (Rem)
open _root_.COVERM (sm_TV)

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- the linked pair of a wall -/
theorem wall_FL {D D' : Set (ℤ × B)} {b b' : ℤ × B} {c : ℤ × B → ℝ} (h : WallC χ st m D D' b b' c) {v : ℤ × B} (hv : v ∈ D) (hv' : v ∈ D') :
    ∃ x i, Enu χ st m D x ∧ x i = b ∧ Enu χ st m D' (Function.update x i b') ∧ FL χ st m v D D' x (Function.update x i b') (flM {i} fun j _ => c (x j)) := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  obtain ⟨x0, hx0⟩ := enu_ex hM χ hm hst h.clu
  set x : B → ℤ × B := fun i => lif χ st m b.1 (x0 i) with hxd
  have hx : Enu χ st m D x := enu_lif hM χ hst h.clu.1 hx0 _
  have hw : ∀ i, x i ∈ Wn χ m D b.1 := fun i => lif_mem hM χ h.clu.1 _ (hx0.1 i)
  obtain ⟨i, hi, -⟩ := hx.2 b h.mem
  have hwi := (mem_Wn χ).1 (hw i)
  have hib : x i = b := SL_win hM χ hi (by omega) (by omega)
  have hx' := ODDEND.enu_flip hM χ hm hst h hx hib
  have hD' := (TUBE.wc_facts hM χ hm hst h).1
  have hrem : ∀ j, j ≠ i → x j ∈ Rem χ st m D b := fun j hj => ⟨hx.1 j, fun h6 => hj ((hx.2 _ (hx.1 j)).unique (SL_refl χ _) (hib ▸ h6))⟩
  have hinj : ∀ j l, x j = x l → j = l := fun j l e => (hx.2 _ (hx.1 l)).unique (e ▸ SL_refl χ _) (SL_refl χ _)
  have hwn : Wn χ m (Rem χ st m D b) b.1 = (Finset.univ.filter (· ∉ ({i} : Finset B))).image x := by
    ext u
    rw [mem_Wn χ, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨j, hj, -⟩ := hx.2 u h1.1
      have hwj := (mem_Wn χ).1 (hw j)
      have hju : x j = u := SL_win hM χ hj (by omega) (by omega)
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h4 => h1.2 ?_⟩, hju⟩
      rw [Finset.mem_singleton] at h4; subst h4; rw [← hju, hib]; exact SL_refl χ _
    · rintro ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h4 => (Finset.mem_filter.1 hj).2 (Finset.mem_singleton.2 h4)
      exact ⟨hrem j hji, ((mem_Wn χ).1 (hw j)).2⟩
  have upd : ∀ j, j ≠ i → Function.update x i b' j = x j := fun j hj => Function.update_of_ne hj _ _
  have lo := h.nx.lo
  have hi2 := h.nx.hi
  refine ⟨x, i, hx, hib, hx', FL_flip hM χ hm2 hst h.clu hD' hv hv' hx hx' {i} _ b.1 hw (fun j => (mem_Wn χ).2 ⟨hx'.1 j, ?_⟩) (fun j hj => upd j fun h4 => hj (Finset.mem_singleton.2 h4)) (fun j hj => ?_) (fun k hk => ?_) fun k hk j hj hc => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; omega
    · rw [upd j hj]; exact ((mem_Wn χ).1 (hw j)).2
  · rw [Finset.mem_singleton] at hj; subst hj; rw [Function.update_self, hib]; exact ⟨rfl, hi2⟩
  · rw [Finset.mem_singleton] at hk; subst hk
    rw [Function.update_self, hib]
    have := h.dr
    rw [hwn, Finset.sum_image fun j _ l _ e => hinj j l e] at this
    rw [← this]; abel
  · rw [Finset.mem_singleton] at hk; subst hk
    rw [Function.update_self]
    have hjk : j ≠ k := fun h4 => hj (Finset.mem_singleton.2 h4)
    exact (h.bt _ ((mem_Wn χ).2 ⟨hrem j hjk, ((mem_Wn χ).1 (hw j)).2⟩) hc).2.le

include hM hst hm2 in
/-- the linked pair of two joints -/
theorem joint_FL (h2 : 2 ≤ χ.order) {s : ℤ} {S S' : Set B} {c : B → B → ℝ} (hS : S ⊆ S') (hc : BC χ s c) {v : ℤ × B} (hv : v ∈ Joint χ st m s S) (hv' : v ∈ Joint χ st m s S') :
    FL χ st m v (Joint χ st m s S) (Joint χ st m s S') (jp χ s S) (jp χ s S') (flM (Fl0 χ s S S') c) := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have win : ∀ (T : Set B) i, jp χ s T i ∈ Wn χ m (Joint χ st m s T) s := fun T i => by
    refine (mem_Wn χ).2 ⟨(ODDEND.jp_enu hM χ hm hst s T).1 i, ?_⟩
    rcases ODDEND.jp_time χ (s := s) (S := T) i with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> constructor <;> simp only <;> omega
  have hF : ∀ k ∈ Fl0 χ s S S', jp χ s S k = (s, k) ∧ jp χ s S' k = (s + 2, k) := fun k hk => by
    obtain ⟨k1, k2, k3⟩ := (ODDEND.fl0_mem χ).1 hk
    constructor
    · rcases ODDEND.jp_time χ (s := s) (S := S) k with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
      · exact (pl_two χ k1 e).elim
      · exact e
      · exact absurd e k3
    · rcases ODDEND.jp_time χ (s := s) (S := S') k with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨e, -⟩
      · exact (pl_two χ k1 e).elim
      · exact absurd k2 e
      · exact e
  have h1 : ∀ e, IsPl χ (s + 1, e) → jp χ s S e = (s + 1, e) := fun e he => by
    rcases ODDEND.jp_time χ (s := s) (S := S) e with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h
    · exact (pl_two χ h he).elim
    · exact (pl_two χ h he).elim
  refine FL_flip hM χ hm2 hst (PERC.joint_cl hM χ hm hst s S) (PERC.joint_cl hM χ hm hst s S') hv hv' (ODDEND.jp_enu hM χ hm hst s S) (ODDEND.jp_enu hM χ hm hst s S') _ c s (win S) (win S')
    (fun i hi => ODDEND.jp_off χ hS hi) (fun i hi => ?_) (fun k hk => ?_) fun k hk i hi hci => ?_
  · rw [(hF i hi).1, (hF i hi).2]; exact ⟨rfl, by simp only; omega⟩
  · rw [(hF k hk).1, (hF k hk).2]
    have e1 := hc.2 k ((ODDEND.fl0_mem χ).1 hk).1
    have e2 : ∑ i ∈ Finset.univ.filter (· ∉ Fl0 χ s S S'), c i k • dv χ (jp χ s S i) = ∑ e, c e k • dv χ (s + 1, e) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : IsPl χ (s + 1, e)
      · rw [h1 e he, ite_eq_left fun h => pl_two χ ((ODDEND.fl0_mem χ).1 h).1 he]
      · rw [hc.1 e k he]; simp
    rw [e2, ← e1]; abel
  · have he : IsPl χ (s + 1, i) := by by_contra he; exact hci (hc.1 i k he)
    rw [h1 i he, (hF k hk).2]; simp only; omega

include hM hst hm2 in
/-- the coordinates do not see `W` -/
theorem tr_W (w : W) {z : (B →₀ ℝ) × (B →₀ ℝ)} {A C : Finset Cl} (h : (PP).At z A C) : (PP).At (FUSSRAY.wL cs w z) (WF cs w A) (WF cs w C) ∧
    (∀ a ∈ A, (PP).psi (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).psi z a ∧ (PP).im (WF cs w A) (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).im A z a) ∧
    ∀ b ∈ C, (PP).phi (FUSSRAY.wL cs w z) (Wa cs w b) = (PP).phi z b ∧ (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b) = (PP).re C z b := by
  have hl : LK χ st m (A.image (Wa cs w)) (C.image (Wa cs w)) := lk_WF hM χ hm2 hst w h.1
  obtain ⟨u1, u2⟩ := push1 hM χ hm2 hst h hl (φ := FUSSRAY.wL cs w) (fun a ha => W_rv χ w false (fcs_vtx χ h.1.1 ha)) (fun a ha => W_rv χ w true (fcs_vtx χ h.1.2.1 ha))
  have inj : ∀ D : Finset Cl, ∀ a ∈ D, ∀ b ∈ D, Wa cs w a = Wa cs w b → a = b := fun D a _ b _ e => Wa_inj w e
  have p1 : ∀ a ∈ A, (PP).psi (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).psi z a := fun a ha => (congrFun u1 _).trans (pf_at _ _ _ (inj A) ha)
  have p2 : ∀ a ∈ C, (PP).phi (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).phi z a := fun a ha => (congrFun u2 _).trans (pf_at _ _ _ (inj C) ha)
  have hat : (PP).At (FUSSRAY.wL cs w z) (WF cs w A) (WF cs w C) := ⟨hl, fun i hi => (congrFun u1 _).trans (pf_off _ _ _ _ hi), fun i hi => (congrFun u2 _).trans (pf_off _ _ _ _ hi)⟩
  have hg : ∀ a ∈ A, ∀ b ∈ C, (PP).g (WF cs w A) (Wa cs w a) (Wa cs w b) = (PP).g A a b := fun a ha b hb => by
    have := gV_W hM χ hm2 hst w h.1 ha hb
    refine Eq.trans ?_ this; show gV χ st m ((A.image (Wa cs w) : Finset Cl) : Set Cl) _ _ = _; rw [Finset.coe_image]
  refine ⟨hat, fun a ha => ⟨p1 a ha, ?_⟩, fun b hb => ⟨p2 b hb, ?_⟩⟩
  · rw [PM.im_eq hat, PM.im_eq h]
    refine (Finset.sum_image (inj C)).trans (Finset.sum_congr rfl fun b hb => ?_)
    rw [hg a ha b hb, p2 b hb]
  · have e1 : ∀ a ∈ A, (PP).psi z a = ∑ b' ∈ C, (PP).g A a b' * (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b') := fun a ha => by
      rw [← p1 a ha, PM.psi_re hat (Finset.mem_image_of_mem _ ha)]
      refine (Finset.sum_image (inj C)).trans (Finset.sum_congr rfl fun b hb => ?_)
      rw [hg a ha b hb]
    rw [PM.re_eq h C b, Finset.sum_congr rfl fun a ha => by rw [e1 a ha, Finset.mul_sum]]
    rw [Finset.sum_comm]
    have e2 : ∀ b' ∈ C, ∑ a ∈ A, (PP).h C b a * ((PP).g A a b' * (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b')) = if b = b' then (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b') else 0 := fun b' hb' => by
      simp only [← mul_assoc]; rw [← Finset.sum_mul, (PP).HG h.1 b hb b' hb']; split_ifs <;> simp
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq, ite_eq_left hb]
end Conc
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Th p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ODDEND (flS flM Fl0 BC flS_flS flM_ap flM_sq)
open _root_.ODDPLAN (VChart vray)
open _root_.TUBE (WallC Lab)
open _root_.COVERM (sm_TV)

section Abs2
variable {X E I : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [Fintype I] [DecidableEq I]
end Abs2

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
theorem SU_tr (w : W) {A : Finset Cl} {a : B → Cl} (ha : Lst A a) {z : (B →₀ ℝ) × (B →₀ ℝ)} {q : B → ℂ} (h : SU PP A a z q) : SU PP (WF cs w A) (fun i => Wa cs w (a i)) (FUSSRAY.wL cs w z) q := by
  obtain ⟨⟨C, hC⟩, h1⟩ := h
  obtain ⟨t1, t2, -⟩ := tr_W hM χ hm2 hst w hC
  exact ⟨⟨_, t1⟩, fun i => by rw [(t2 _ (ha.mem i)).1, (t2 _ (ha.mem i)).2]; exact h1 i⟩

include hM hst hm2 in
theorem SU_trd (w : W) {A : Finset Cl} {a : B → Cl} (ha : Lst A a) {z : (B →₀ ℝ) × (B →₀ ℝ)} {q : B → ℂ} (h : SU (PP).dual A a z q) : SU (PP).dual (WF cs w A) (fun i => Wa cs w (a i)) (FUSSRAY.wL cs w z) q := by
  obtain ⟨⟨C, hC⟩, h1⟩ := h
  obtain ⟨t1, -, t2⟩ := tr_W hM χ hm2 hst w ((PM.At_dual _).1 hC)
  refine ⟨⟨_, (PM.At_dual _).2 t1⟩, fun i => ⟨(t2 _ (ha.mem i)).1.trans (h1 i).1, (t2 _ (ha.mem i)).2.trans (h1 i).2⟩⟩

include hM hst hm2 in
/-- two facets over `D` with the vertex `[v; l_v]` differ by an element of `W` that fixes the vertex ray -/
theorem FA_ind {v : ℤ × B} {D : Set (ℤ × B)} (hv : v ∈ D) {x x' : B → ℤ × B} {A A' : Finset Cl} {a a' : B → Cl} (h : FA χ st m v D x A a) (h' : FA χ st m v D x' A' a') :
    ∃ w : W, w • vray cs χ st m v = vray cs χ st m v ∧ A' = WF cs w A ∧ ∀ i, ∃ j, SL χ st m (x i) (x' j) ∧ a' j = Wa cs w (a i) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨y, f, h1, h2, h3, rfl⟩ := h
  obtain ⟨y', f', h1', h2', h3', rfl⟩ := h'
  obtain ⟨w, e1, e2⟩ := TUBE.two_fct hM χ hm hst h1 h1'
  refine ⟨w, ?_, Finset.coe_injective (e1.trans (Finset.coe_image).symm), fun i => ?_⟩
  · unfold vray
    have hmem : cl χ st m v (lv χ v) ∈ Vtx χ st m := fcs_vtx χ (fct_mem χ hM hm hst h1) ((h1.vec _).2 ⟨v, hv, by rw [h3]⟩)
    rw [sm_TV, W_rv χ w false hmem, Wa_cl]
    rw [show ρ cs w (lv χ v) = lv χ v by rw [← h3, ← e2 v hv, h3', h3]]
  · obtain ⟨j, hj, -⟩ := h2'.2 _ (h2.1 i)
    refine ⟨j, SL_symm hM χ hst hj, ?_⟩
    obtain ⟨k, hk⟩ := hj
    have := FIVEFLIPS.vtx_lift hM χ hst h1' (h2'.1 j) k
    unfold vt
    rw [← this, ← hk, Wa_cl, e2 _ (h2.1 i)]

include hM hst hm2 in
theorem _root_.STARM.Tu.memF_k1 {σ : ℝ} {A C : Finset Cl} {a b : B → Cl} (h : Tu χ st m σ A a C b) (hA : A ∈ (PP).F) : C ∈ (PP).F := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, h1, -, -⟩
  · exact hA
  · exact (mem_Fs hM χ (by omega) hst).2 h1

include hM hst hm2 in
theorem Tu_ex {A : Finset Cl} {a : B → Cl} (hA : A ∈ (PP).F) (ha : Lst A a) : ∃ C b, Tu χ st m (-1) A a C b := by
  classical
  have hm : 1 ≤ m := by omega
  have hmem : ∀ C : Finset Cl, C ∈ Fs χ st m ↔ (C : Set Cl) ∈ Fcs χ st m := fun C => mem_Fs hM χ hm hst
  have h1 : Set.MapsTo (RF χ st) (Fs χ st m : Set (Finset Cl)) (Fs χ st m : Set (Finset Cl)) := fun C hC => by
    have h2 := (hmem C).1 (Finset.mem_coe.1 hC)
    refine Finset.mem_coe.2 ((hmem _).2 ?_)
    unfold RF; rw [Finset.coe_image]; exact fcs_R hM χ hm hst h2
  have h2 : Set.InjOn (RF χ st) (Fs χ st m : Set (Finset Cl)) := by
    have aux : ∀ C C' : Finset Cl, (C : Set Cl) ∈ Fcs χ st m → (C' : Set Cl) ∈ Fcs χ st m → RF χ st C = RF χ st C' → C ⊆ C' := fun C C' hC hC' e u hu => by
      have h3 : Rm χ st u ∈ RF χ st C' := by rw [← e]; exact Finset.mem_image_of_mem _ hu
      obtain ⟨u', hu', e'⟩ := Finset.mem_image.1 h3
      rw [← Rm_inj hM χ hst (fcs_vtx χ hC' hu') (fcs_vtx χ hC hu) e']; exact hu'
    intro C hC C' hC' e
    have h3 := (hmem C).1 (Finset.mem_coe.1 hC); have h4 := (hmem C').1 (Finset.mem_coe.1 hC')
    exact Finset.Subset.antisymm (aux C C' h3 h4 e) (aux C' C h4 h3 e.symm)
  obtain ⟨C, hC, hCA⟩ := Finset.surjOn_of_injOn_of_card_le _ h1 h2 le_rfl (Finset.mem_coe.2 hA)
  have h3 : ∀ i, ∃ b, b ∈ C ∧ Rm χ st b = a i := fun i => by
    have := ha.mem i; rw [← hCA] at this
    exact Finset.mem_image.1 this
  choose b hb using h3
  exact ⟨C, b, Or.inr ⟨rfl, (hmem C).1 (Finset.mem_coe.1 hC), hCA, hb⟩⟩

include hM hst hm2 in
theorem Tu_ind {σ : ℝ} {w : W} {A A' C C' : Finset Cl} {a a' b b' : B → Cl} (ha : Lst A a) (ha' : Lst A' a') (hA' : A' = WF cs w A) (hl : ∀ i, ∃ j, a' j = Wa cs w (a i))
    (h : Tu χ st m σ A a C b) (h' : Tu χ st m σ A' a' C' b') : C' = WF cs w C ∧ ∀ i j, a' j = Wa cs w (a i) → b' j = Wa cs w (b i) := by
  have hbl := h.lst hM χ hst ha
  have hbl' := h'.lst hM χ hst ha'
  rcases h with ⟨s1, rfl, rfl⟩ | ⟨s1, h1, h2, h3⟩
  · rcases h' with ⟨-, rfl, rfl⟩ | ⟨s2, -⟩
    · exact ⟨hA', fun i j e => e⟩
    · rw [s1] at s2; norm_num at s2
  · rcases h' with ⟨s2, -⟩ | ⟨-, h1', h2', h3'⟩
    · rw [s1] at s2; norm_num at s2
    · have hWC : ((WF cs w C : Finset Cl) : Set Cl) ∈ Fcs χ st m := (lk_WF hM χ hm2 hst w ((PP).self ((mem_Fs hM χ (by omega) hst).2 h1))).1
      have key : ∀ i j, a' j = Wa cs w (a i) → b' j = Wa cs w (b i) := fun i j e =>
        Rm_inj hM χ hst (fcs_vtx χ h1' (h3' j).1) (fcs_vtx χ hWC (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h3 i).1))) (by rw [(h3' j).2, ← Wa_Rm, (h3 i).2, e])
      refine ⟨?_, key⟩
      ext u
      rw [hbl'.2, (Lst_W w hbl).2]
      constructor
      · rintro ⟨j, rfl⟩
        have := ha'.mem j; rw [hA', (Lst_W w ha).2] at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, (key i j hi.symm).symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hl i
        exact ⟨j, key i j hj⟩

/-- `z` is in the star of a facet over `D` with the vertex `[v; l_v]`, with the coordinates `p` -/
def RelA (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop := ∃ x A a, FA χ st m v D x A a ∧ SU PP A a z fun i => p (x i)

/-- `z` is in the turned star of a facet over `D` with the vertex `[v; l_v]`, with the coordinates `p` -/
def RelB (σ : ℝ) (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop := ∃ x A a C b, FA χ st m v D x A a ∧ Tu χ st m σ A a C b ∧ SU (PP).dual C b z (tn σ fun i => p (x i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

include hM hst hm2 in
theorem RelA_ind (hV : VChart cs χ st m R Hb v Θ) {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z z' : (B →₀ ℝ) × (B →₀ ℝ)}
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
  rw [e, Th_inv hV w1]

include hM hst hm2 in
theorem RelB_ind (hV : VChart cs χ st m R Hb v Θ) {σ : ℝ} {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z z' : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : RelB hM χ hm2 hst σ v D p z) (h' : RelB hM χ hm2 hst σ v D p z') : Th Θ u₀ z' = Th Θ u₀ z := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨x, A, a, C, b, h1, t1, h2⟩ := h
  obtain ⟨x', A', a', C', b', h1', t1', h2'⟩ := h'
  obtain ⟨w, w1, w2, w3⟩ := FA_ind hM χ hm2 hst hv h1 h1'
  have ha := h1.lst hM χ hst
  have hb := t1.lst hM χ hst ha
  obtain ⟨rfl, k2⟩ := Tu_ind hM χ hm2 hst ha (h1'.lst hM χ hst) w2 (fun i => (w3 i).imp fun _ h => h.2) t1 t1'
  have e : z' = FUSSRAY.wL cs w z := by
    refine SU_uniq (P := (PP).dual) c2 c1 (t1'.memF_k1 hM χ hm2 hst (h1'.memF_k1 hM χ hm2 hst)) (Lst_W w hb) (SU_re h2' fun i => ?_) (SU_trd hM χ hm2 hst w hb h2)
    obtain ⟨j, j1, j2⟩ := w3 i
    obtain ⟨y, f, u1, u2, -, -⟩ := h1
    refine ⟨j, k2 i j j2, ?_⟩
    show tn σ (fun i => p (x' i)) j = tn σ (fun i => p (x i)) i
    unfold tn; simp only [TUBE.lab_SL hM χ hst hD.1 hp (u2.1 i) j1]
  rw [e, Th_inv hV w1]

include hM hst hm2 in
/-- **THE OVERLAP BEFORE A FLIP** -/
theorem rel_next {D D' : Set (ℤ × B)} {x x' : B → ℤ × B} {F : Finset B} {c : B → B → ℝ} (h : FL χ st m v D D' x x' (flM F c)) {p p' : ℤ × B → ℂ}
    (hq : (fun i => p' (x' i)) = flS F c fun i => p (x i)) (h1 : ∀ i, 0 ≤ (p (x i)).re) (h2 : ∀ i, 0 ≤ (p' (x' i)).im) : ∃ z, RelA hM χ hm2 hst v D p z ∧ RelB hM χ hm2 hst 1 v D' p' z := by
  obtain ⟨A, A', a, a', f1, f2, lk, hN⟩ := h
  have hw : (fun i => p (x i)) = flS F c fun i => p' (x' i) := by rw [hq, flS_flS]
  obtain ⟨z, -, z1, z2⟩ := key0 (P := PP) (w := fun i => p (x i)) (u := fun i => p' (x' i)) lk (f1.lst hM χ hst) (f2.lst hM χ hst) (σ := 1) (one_mul 1) (N := flM F c) (fun i j => (hN i j).trans (one_mul _).symm)
    (fun i => by rw [← flM_ap] at hw; exact congrFun hw i) h1 (fun i => by rw [one_mul]; exact h2 i)
  exact ⟨z, ⟨x, A, a, f1, z1⟩, ⟨x', A', a', A', a', f2, Or.inl ⟨rfl, rfl, rfl⟩, z2⟩⟩

include hM hst hm2 in
/-- **THE OVERLAP AFTER A FLIP** -/
theorem rel_prev {D D' : Set (ℤ × B)} {x x' : B → ℤ × B} {F : Finset B} {c : B → B → ℝ} (h : FL χ st m v D D' x x' (flM F c)) {p p' : ℤ × B → ℂ}
    (hq : (fun i => p' (x' i)) = flS F c fun i => p (x i)) (h1 : ∀ i, 0 ≤ (p' (x' i)).re) (h2 : ∀ i, 0 ≤ -(p (x i)).im) : ∃ z, RelA hM χ hm2 hst v D' p' z ∧ RelB hM χ hm2 hst (-1) v D p z := by
  obtain ⟨A, A', a, a', f1, f2, lk, hN⟩ := h
  have ha := f1.lst hM χ hst
  have ha' := f2.lst hM χ hst
  obtain ⟨C, b, t⟩ := Tu_ex hM χ hm2 hst (f1.memF_k1 hM χ hm2 hst) ha
  have hb := t.lst hM χ hst ha
  have t0 := t
  rcases t with ⟨s, -⟩ | ⟨-, t1, t2, t3⟩
  · norm_num at s
  have lk2 : LK χ st m A' C := (lk_RF hM χ hm2 hst lk.2.1 t1).1 (by rw [t2]; exact lk)
  have hH : ∀ i k, hV χ st m (A' : Set Cl) (a' i) (a k) = flM F c i k := fun i k => by
    let H : Matrix B B ℝ := fun i k => hV χ st m (A' : Set Cl) (a' i) (a k)
    have e1 : flM F c * H = 1 := by
      ext i k
      rw [Matrix.mul_apply, Matrix.one_apply, ← lkg (P := PP) lk ha ha' i k]
      exact Finset.sum_congr rfl fun j _ => by rw [← hN]; rfl
    have e2 : H = flM F c := by
      calc H = (flM F c * flM F c) * H := by rw [flM_sq, one_mul]
        _ = flM F c := by rw [mul_assoc, e1, mul_one]
    exact congrFun (congrFun e2 i) k
  have hg : ∀ i k, gV χ st m (A' : Set Cl) (a' i) (b k) = -1 * flM F c i k := fun i k => by
    have h3 := (rot12 hM χ hm2 hst lk2 (ha'.mem i) (t3 k).1).2
    rw [(t3 k).2, hH] at h3
    linarith
  obtain ⟨z, -, z1, z2⟩ := key0 (P := PP) (w := fun i => p' (x' i)) (u := fun i => p (x i)) lk2 ha' hb (σ := -1) (by norm_num) (N := flM F c) hg
    (fun i => by have := hq; rw [← flM_ap] at this; exact congrFun this i) h1 (fun i => by rw [neg_one_mul]; exact h2 i)
  exact ⟨z, ⟨x', A', a', f2, z1⟩, ⟨x, A, a, C, b, f1, t0, z2⟩⟩
end Conc
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open _root_.FLATCHARTS (PM)
open _root_.ODDEND (roA NA NB)

section Rad
variable {X E I : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [Fintype I] [DecidableEq I]
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
end Rad

section Rot
variable {I : Type} [Fintype I] [DecidableEq I]
end Rot
end STARM
end

section

namespace STARM
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Th p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HREALM (IsRealFormm)
open _root_.ODDEND (flS flM Fl0 BC flS_flS flM_ap flM_sq roA NA NB NrA NrB)
open _root_.ODDPLAN (VChart vray)
open _root_.TUBE (WallC Lab)
open _root_.COVERM (sm_TV TV)
open _root_.PERC (Joint jp)

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

include hM hst hm2 in
theorem ek_pt {D : Set (ℤ × B)} {x : B → ℤ × B} {A : Finset Cl} {a : B → Cl} {k : B} (h : FA χ st m v D x A a) (hk : SL χ st m (x k) v) : SU PP A a (zv χ st m v) (ek k) := by
  have ha := h.lst hM χ hst
  have hF := h.memF_k1 hM χ hm2 hst
  obtain ⟨z, h1, h2, h3⟩ := pt_ex (P := PP) ((PP).self hF) ha ha (p := fun i => if i = k then 1 else 0) (q := fun _ => 0) (fun i => by split_ifs <;> norm_num) fun _ => le_rfl
  have e : z = zv χ st m v := by
    have e1 := h1.eq
    rw [ha.sum, ha.sum] at e1
    simp only [h2, h3, zero_smul, Finset.sum_const_zero, add_zero, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e1
    rw [e1]
    obtain ⟨y, f, u1, u2, u3, rfl⟩ := h
    obtain ⟨κ, hκ⟩ := hk
    have := FIVEFLIPS.vtx_lift hM χ hst u1 (u2.1 k) κ
    rw [← hκ, u3] at this
    show rv χ m false (vt χ st m x y k) = _
    unfold zv vt; rw [this]
  rw [← e]
  refine ⟨⟨A, h1⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [h2]; unfold ek; split_ifs <;> simp
  · rw [PM.im_eq h1, ha.sum]
    simp only [h3, mul_zero, Finset.sum_const_zero]; unfold ek; split_ifs <;> simp

include hM hst hm2 in
theorem tu_mat {σ : ℝ} {A C : Finset Cl} {a b : B → Cl} (hA : A ∈ (PP).F) (ha : Lst A a) (t : Tu χ st m σ A a C b) : (PP).lk A C ∧ ∀ i k, (PP).g A (a i) (b k) = σ * if i = k then 1 else 0 := by
  have e : ∀ i k, (a i = a k) = (i = k) := fun i k => propext ⟨fun h => ha.1 h, fun h => by rw [h]⟩
  rcases t with ⟨rfl, rfl, rfl⟩ | ⟨rfl, t1, t2, t3⟩
  · refine ⟨(PP).self hA, fun i k => ((PP).gs hA _ (ha.mem i) _ (ha.mem k)).trans ?_⟩
    simp only [e, one_mul]
  · have lk : LK χ st m A A := (PP).self hA
    have lk2 : LK χ st m A C := (lk_RF hM χ hm2 hst lk.1 t1).1 (by rw [t2]; exact lk)
    refine ⟨lk2, fun i k => ?_⟩
    have h3 := (rot12 hM χ hm2 hst lk2 (ha.mem i) (t3 k).1).2
    have h4 : hV χ st m (A : Set Cl) (a i) (a k) = if a i = a k then 1 else 0 := (PP).hs hA _ (ha.mem i) _ (ha.mem k)
    rw [(t3 k).2, h4] at h3
    show gV χ st m (A : Set Cl) (a i) (b k) = _
    simp only [e] at h3
    linarith

include hM hst hm2 in
theorem radA (hV : VChart cs χ st m R Hb v Θ) : ∃ r > 0, ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r, r0, hr⟩ := rad_abs (P := PP) c1 c2 (U := toVC cs ⁻¹' Θ.source) (Θ.open_source.preimage (TV cs).continuous) (z₀ := zv χ st m v) hV.src (T := id) continuous_id
    (fun A a k => ∃ D x, FA χ st m v D x A a ∧ SL χ st m (x k) v) fun A a k ⟨D, x, h1, h2⟩ => ⟨h1.memF_k1 hM χ hm2 hst, h1.lst hM χ hst, ek_pt hM χ hm2 hst h1 h2⟩
  exact ⟨r, r0, fun D x A a k h1 h2 z w h3 h4 => hr A a k ⟨D, x, h1, h2⟩ z w h3 h4⟩

include hM hst hm2 in
theorem radB (hV : VChart cs χ st m R Hb v Θ) {σ : ℝ} (hσ : σ * σ = 1) :
    ∃ r > 0, ∀ D x A a C b k, FA χ st m v D x A a → Tu χ st m σ A a C b → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU (PP).dual C b z (tn σ w) → toVC cs z ∈ Θ.source := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r, r0, hr⟩ := rad_abs (P := (PP).dual) c2 c1 (U := toVC cs ⁻¹' Θ.source) (Θ.open_source.preimage (TV cs).continuous) (z₀ := zv χ st m v) hV.src (T := tn σ) (tn_cont σ)
    (fun C b k => ∃ D x A a, FA χ st m v D x A a ∧ Tu χ st m σ A a C b ∧ SL χ st m (x k) v) fun C b k ⟨D, x, A, a, h1, t, h2⟩ => by
      have hA := h1.memF_k1 hM χ hm2 hst
      have ha := h1.lst hM χ hst
      obtain ⟨u1, u2⟩ := tu_mat hM χ hm2 hst hA ha t
      refine ⟨t.memF_k1 hM χ hm2 hst hA, t.lst hM χ hst ha, ?_⟩
      refine key (P := PP) c1 c2 u1 ha (t.lst hM χ hst ha) hσ (N := fun i k => if i = k then 1 else 0) u2 (w := ek k) (fun i => ?_) (fun i => ?_) (ek_pt hM χ hm2 hst h1 h2)
      · simp [apply_ite Complex.ofReal, ite_mul]
      · unfold ek; split_ifs <;> simp
  exact ⟨r, r0, fun D x A a C b k h1 t h2 z w h3 h4 => hr C b k ⟨D, x, A, a, h1, t, h2⟩ z w h3 h4⟩

/-- the value of the chart in the coordinates of the cluster `D`, on the closed star -/
noncomputable def Va (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u₀ : Orb cs) (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) : Orb cs := by
  classical exact if h : ∃ z, RelA hM χ hm2 hst v D p z then Th Θ u₀ h.choose else u₀

/-- the same on the closed turned star -/
noncomputable def Vb (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u₀ : Orb cs) (σ : ℝ) (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) : Orb cs := by
  classical exact if h : ∃ z, RelB hM χ hm2 hst σ v D p z then Th Θ u₀ h.choose else u₀

theorem Va_eq (hV : VChart cs χ st m R Hb v Θ) {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : RelA hM χ hm2 hst v D p z) : Va hM χ hm2 hst Θ u₀ v D p = Th Θ u₀ z := by
  have h' : ∃ z, RelA hM χ hm2 hst v D p z := ⟨z, h⟩
  unfold Va; rw [dite_eq_left h']; exact RelA_ind hM χ hm2 hst hV hD hv hp h h'.choose_spec

theorem Vb_eq (hV : VChart cs χ st m R Hb v Θ) {σ : ℝ} {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : RelB hM χ hm2 hst σ v D p z) : Vb hM χ hm2 hst Θ u₀ σ v D p = Th Θ u₀ z := by
  have h' : ∃ z, RelB hM χ hm2 hst σ v D p z := ⟨z, h⟩
  unfold Vb; rw [dite_eq_left h']; exact RelB_ind hM χ hm2 hst hV hD hv hp h h'.choose_spec

include hM hst hm2 in
/-- **THE STAR AT `v`** from a vertex chart -/
theorem star_v (hB : 2 ≤ Fintype.card B) (hR : IsRealFormm cs χ m R) (hv : IsPl χ v) (hV : VChart cs χ st m R Hb v Θ) {Q : ℝ → Orb cs → Orb cs} (hQ : RAY.ActSys (RAYM.Flm cs χ m R) roA Q) (u₀ : Orb cs) :
    ∃ (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs), ODDEND.Star χ st m (RAYM.Flm cs χ m R) v d Γ ∧ ODDEND.StarJ χ st m v d Γ ∧
      ∀ p, Lab χ st m (Joint χ st m v.1 ∅) p → NrA χ st m v d (Joint χ st m v.1 ∅) p → Hb (Joint χ st m v.1 ∅) p = Γ (Joint χ st m v.1 ∅) p := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r1, r10, hr1⟩ := radA hM χ hm2 hst hV
  obtain ⟨r2, r20, hr2⟩ := radB hM χ hm2 hst hV (σ := 1) (by norm_num)
  obtain ⟨r3, r30, hr3⟩ := radB hM χ hm2 hst hV (σ := -1) (by norm_num)
  obtain ⟨e, e0, e1, e2, e3, e4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 4 ∧ 2 * e + e / 4 ≤ r1 ∧ 2 * e + e / 4 ≤ r2 ∧ 2 * e + e / 4 ≤ r3 := by
    refine ⟨min (1 / 4) (min (r1 / 4) (min (r2 / 4) (r3 / 4))), by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · have := (min_le_right (1 / 4 : ℝ) (min (r1 / 4) (min (r2 / 4) (r3 / 4)))).trans (min_le_left _ _); linarith
    · have := ((min_le_right (1 / 4 : ℝ) (min (r1 / 4) (min (r2 / 4) (r3 / 4)))).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
    · have := ((min_le_right (1 / 4 : ℝ) (min (r1 / 4) (min (r2 / 4) (r3 / 4)))).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
  set d : ℝ := e / 4 with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / 4 := by linarith
  have ae : |e| ≤ 1 / 4 := by rw [abs_of_pos e0]; exact e1
  -- the two flat maps of a cluster
  have fa : ∀ D, IsCl χ st m D → v ∈ D → ∀ x, Enu χ st m D x → ∀ k, SL χ st m (x k) v → ∃ Fa : (B → ℂ) → Orb cs,
      (∀ w, (∀ i, 0 < (w i).re) → ‖w - ek k‖ < r1 → RAYM.Flm cs χ m R Fa w) ∧ ∀ p, Lab χ st m D p → (∀ i, 0 ≤ (p (x i)).re) → Va hM χ hm2 hst Θ u₀ v D p = Fa fun i => p (x i) := by
    intro D hD hvD x hx k hk
    obtain ⟨A, -, a, -, h1, -⟩ := FL_self hM χ hm2 hst hD hvD hx
    obtain ⟨J, j1, j2, -⟩ := J_ex (P := PP) c1 c2 (h1.memF_k1 hM χ hm2 hst) (h1.lst hM χ hst)
    refine ⟨fun w => Th Θ u₀ (J w), fun w hw hwr => ?_, fun p hp hp0 => Va_eq hM χ hm2 hst hV hD hvD hp ⟨x, A, a, h1, j2 _ hp0⟩⟩
    have h1' := h1
    obtain ⟨y, f, u1, u2, u3, rfl⟩ := h1
    have hN : IsOpen {w : B → ℂ | (∀ i, 0 < (w i).re) ∧ ‖w - ek k‖ < r1} := by
      have o1 : IsOpen {w : B → ℂ | ‖w - ek k‖ < r1} := isOpen_lt (by fun_prop) continuous_const
      have o2 : IsOpen {w : B → ℂ | ∀ i, 0 < (w i).re} := by
        rw [show {w : B → ℂ | ∀ i, 0 < (w i).re} = ⋂ i, {w | 0 < (w i).re} by ext; simp]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
      exact o2.inter o1
    exact flm_star χ hM hm2 hst hR hV u1 u2 j1 j2 hN (fun w hw => hw.1) (fun w hw => hr1 D x A _ k h1' hk _ w hw.2 (j2 w fun i => (hw.1 i).le)) w ⟨hw, hwr⟩
  have fb : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ D, IsCl χ st m D → v ∈ D → ∀ x, Enu χ st m D x → ∀ k, SL χ st m (x k) v → ∃ Fb : (B → ℂ) → Orb cs,
      (∀ w, (∀ i, 0 < σ * (w i).im) → ‖w - ek k‖ < 2 * e + d → RAYM.Flm cs χ m R Fb w) ∧ ∀ p, Lab χ st m D p → (∀ i, 0 ≤ σ * (p (x i)).im) → Vb hM χ hm2 hst Θ u₀ σ v D p = Fb fun i => p (x i) := by
    intro σ hσ D hD hvD x hx k hk
    have hss : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨A, -, a, -, h1, -⟩ := FL_self hM χ hm2 hst hD hvD hx
    have hF := h1.memF_k1 hM χ hm2 hst
    have ha := h1.lst hM χ hst
    obtain ⟨C, b, t⟩ : ∃ C b, Tu χ st m σ A a C b := by
      rcases hσ with rfl | rfl
      · exact ⟨A, a, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact Tu_ex hM χ hm2 hst hF ha
    obtain ⟨J, j1, j2, -⟩ := J_ex (P := (PP).dual) c2 c1 (t.memF_k1 hM χ hm2 hst hF) (t.lst hM χ hst ha)
    refine ⟨fun w => Th Θ u₀ (J (tn σ w)), fun w hw hwr => ?_, fun p hp hp0 => Vb_eq hM χ hm2 hst hV hD hvD hp ⟨x, A, a, C, b, h1, t, j2 _ hp0⟩⟩
    have hN : IsOpen {w : B → ℂ | (∀ i, 0 < σ * (w i).im) ∧ ‖w - ek k‖ < 2 * e + d} := by
      have o1 : IsOpen {w : B → ℂ | ‖w - ek k‖ < 2 * e + d} := isOpen_lt (by fun_prop) continuous_const
      have o2 : IsOpen {w : B → ℂ | ∀ i, 0 < σ * (w i).im} := by
        rw [show {w : B → ℂ | ∀ i, 0 < σ * (w i).im} = ⋂ i, {w | 0 < σ * (w i).im} by ext; simp]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
      exact o2.inter o1
    refine flm_dual χ hM hm2 hst hR hV (t.memF_k1 hM χ hm2 hst hF) (t.lst hM χ hst ha) j1 j2 hss hN (fun w hw => hw.1) (fun w hw => ?_) w ⟨hw, hwr⟩
    have h5 := j2 (tn σ w) fun i => (hw.1 i).le
    rcases hσ with rfl | rfl
    · exact hr2 D x A a C b k h1 t hk _ w (hw.2.trans_le e3) h5
    · exact hr3 D x A a C b k h1 t hk _ w (hw.2.trans_le e4) h5
  have ex_k : ∀ D, v ∈ D → ∀ x, Enu χ st m D x → ∃ k, SL χ st m (x k) v := fun D hvD x hx => (hx.2 v hvD).exists
  have nv : ∀ {k : B} {w : B → ℂ}, (‖w k - 1‖ < d ∧ ∀ j, j ≠ k → ‖w j‖ < d) → ∀ t : ℝ, |t| ≤ e → ‖roA t w - ek k‖ < 2 * e + d := fun h t ht => near_v h.1 h.2 (by linarith) ht
  -- the rotation in the star
  have rotA : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrA χ st m v d D p → ∀ t : ℝ, |t| ≤ e → Va hM χ hm2 hst Θ u₀ v D p = Q (-t) (Va hM χ hm2 hst Θ u₀ v D (ro t p)) := by
    intro D hD hvD p hp hn t ht
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hD
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    obtain ⟨Fa, a1, a2⟩ := fa D hD hvD x hx k hk
    have hw := (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn
    have pos : ∀ s : ℝ, |s| ≤ e → ∀ i, 0 < (roA s (fun i => p (x i)) i).re := fun s hs i => re_ro hw d1 (hs.trans e1) i
    have p0 : ∀ i, 0 ≤ (p (x i)).re := fun i => by
      have := pos 0 (by simpa using e0.le) i
      rw [hQ.A0] at this; exact this.le
    rw [a2 p hp p0, a2 (ro t p) (ro_lab χ hp t) fun i => (pos t ht i).le, ro_x]
    have h5 := hQ.along (f := Fa) (w := fun i => p (x i)) (t := -t) fun s hs => by
      have hs' : |-s| ≤ e := by
        rw [abs_neg]
        have := Set.abs_sub_left_of_mem_uIcc hs
        rw [sub_zero, sub_zero, abs_neg] at this; exact this.trans ht
      exact a1 _ (pos _ hs') ((nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ _ hs').trans_le e2)
    rw [neg_neg] at h5
    exact h5.symm
  have posB : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrB χ st m σ v d D p → ∀ x, Enu χ st m D x → ∀ i, 0 < σ * (ro (σ * e) p (x i)).im := by
    intro σ hσ D hD hvD p hp hn x hx i
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    have hw := (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 hn
    exact im_ro hσ hw e0 e1 le_rfl i
  have posA : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrA χ st m v d D p → ∀ t : ℝ, |t| ≤ e → ∀ x, Enu χ st m D x → ∀ i, 0 < (ro t p (x i)).re := by
    intro D hD hvD p hp hn t ht x hx i
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    exact re_ro ((ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn) d1 (ht.trans e1) i
  have ae1 : |e| ≤ e := (abs_of_pos e0).le
  have ae2 : |(-e)| ≤ e := by rw [abs_neg]; exact ae1
  have fro : ∀ (F : Finset B) (c : B → B → ℝ) (x x' : B → ℤ × B) (p p' : ℤ × B → ℂ), ((fun i => p' (x' i)) = flS F c fun i => p (x i)) → ∀ t : ℝ, (fun i => ro t p' (x' i)) = flS F c fun i => ro t p (x i) := fun F c x x' p p' h t => by
    rw [ro_x, ro_x, h]; exact (ODDEND.flS_smul F c _ _).symm
  -- the two overlaps
  have over1 : ∀ D D', IsCl χ st m D → IsCl χ st m D' → v ∈ D → v ∈ D' → ∀ x x' F c, Enu χ st m D x → Enu χ st m D' x' → FL χ st m v D D' x x' (flM F c) → ∀ p p', Lab χ st m D p → Lab χ st m D' p' →
      ((fun i => p' (x' i)) = flS F c fun i => p (x i)) → NrA χ st m v d D p → NrB χ st m 1 v d D' p' → Va hM χ hm2 hst Θ u₀ v D p = Q (-e) (Vb hM χ hm2 hst Θ u₀ 1 v D' (ro e p')) := by
    intro D D' hD hD' hvD hvD' x x' F c hx hx' hFL p p' hp hp' hq hn hn'
    have hb := posB 1 (Or.inl rfl) D' hD' hvD' p' hp' hn' x' hx'
    simp only [one_mul] at hb
    obtain ⟨z, z1, z2⟩ := rel_next hM χ hm2 hst hFL (fro F c x x' p p' hq e) (fun i => (posA D hD hvD p hp hn e ae1 x hx i).le) fun i => (hb i).le
    rw [rotA D hD hvD p hp hn e ae1, Va_eq hM χ hm2 hst hV hD hvD (ro_lab χ hp e) z1, Vb_eq hM χ hm2 hst hV hD' hvD' (ro_lab χ hp' e) z2]
  have over2 : ∀ D D', IsCl χ st m D → IsCl χ st m D' → v ∈ D → v ∈ D' → ∀ x x' F c, Enu χ st m D x → Enu χ st m D' x' → FL χ st m v D D' x x' (flM F c) → ∀ p p', Lab χ st m D p → Lab χ st m D' p' →
      ((fun i => p' (x' i)) = flS F c fun i => p (x i)) → NrB χ st m (-1) v d D p → NrA χ st m v d D' p' → Va hM χ hm2 hst Θ u₀ v D' p' = Q e (Vb hM χ hm2 hst Θ u₀ (-1) v D (ro (-e) p)) := by
    intro D D' hD hD' hvD hvD' x x' F c hx hx' hFL p p' hp hp' hq hn hn'
    have hb := posB (-1) (Or.inr rfl) D hD hvD p hp hn x hx
    simp only [neg_one_mul] at hb
    obtain ⟨z, z1, z2⟩ := rel_prev hM χ hm2 hst hFL (fro F c x x' p p' hq (-e)) (fun i => (posA D' hD' hvD' p' hp' hn' (-e) ae2 x' hx' i).le) fun i => (hb i).le
    rw [rotA D' hD' hvD' p' hp' hn' (-e) ae2, Va_eq hM χ hm2 hst hV hD' hvD' (ro_lab χ hp' (-e)) z1, Vb_eq hM χ hm2 hst hV hD hvD (ro_lab χ hp (-e)) z2, neg_neg]
  have triv : ∀ D, IsCl χ st m D → v ∈ D → ∀ x, Enu χ st m D x → FL χ st m v D D x x (flM ∅ fun _ _ => 0) := fun D hD hvD x hx => by
    have := FL_self hM χ hm2 hst hD hvD hx
    rwa [show (fun i k : B => if i = k then (1 : ℝ) else 0) = flM ∅ (fun _ _ => 0) by funext i k; simp [flM, eq_comm]] at this
  have triv2 : ∀ w : B → ℂ, w = flS ∅ (fun _ _ => 0) w := fun w => by funext i; simp [flS]
  let Γ : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs := fun D p => if NrA χ st m v d D p then Va hM χ hm2 hst Θ u₀ v D p else
    if NrB χ st m 1 v d D p then Q (-e) (Vb hM χ hm2 hst Θ u₀ 1 v D (ro e p)) else Q e (Vb hM χ hm2 hst Θ u₀ (-1) v D (ro (-e) p))
  have g1 : ∀ D p, NrA χ st m v d D p → Γ D p = Va hM χ hm2 hst Θ u₀ v D p := fun D p h => ite_eq_left h
  have g2 : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrB χ st m 1 v d D p → Γ D p = Q (-e) (Vb hM χ hm2 hst Θ u₀ 1 v D (ro e p)) := fun D hD hvD p hp h => by
    by_cases h1 : NrA χ st m v d D p
    · obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hD
      rw [g1 D p h1]; exact over1 D D hD hD hvD hvD x x _ _ hx hx (triv D hD hvD x hx) p p hp hp (triv2 _) h1 h
    · exact (ite_eq_right h1).trans (ite_eq_left h)
  have g3 : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrB χ st m (-1) v d D p → Γ D p = Q e (Vb hM χ hm2 hst Θ u₀ (-1) v D (ro (-e) p)) := fun D hD hvD p hp h => by
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hD
    by_cases h1 : NrA χ st m v d D p
    · rw [g1 D p h1]; exact over2 D D hD hD hvD hvD x x _ _ hx hx (triv D hD hvD x hx) p p hp hp (triv2 _) h h1
    · refine (ite_eq_right h1).trans (ite_eq_right fun h2 => ?_)
      obtain ⟨k, hk⟩ := ex_k D hvD x hx
      obtain ⟨j, hj⟩ := two_le_of hB k
      have h3 := (((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 h).2 j hj).2
      have h4 := (((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 h2).2 j hj).2
      have h5 := abs_nonneg (p (x j)).re
      simp only at h3 h4
      linarith
  refine ⟨d, Γ, ⟨d0, by linarith, fun D hD hvD x hx => ?_, fun D D' b b' c hW hvD hvD' p p' hp hp' q1 q2 hn hn' => ?_, fun D D' b b' c hW hvD hvD' p p' hp hp' q1 q2 hn hn' => ?_⟩,
    fun s S S' c hS hc hvD hvD' p p' hp hp' hq => ⟨fun hn hn' => ?_, fun hn hn' => ?_⟩, fun p hp hn => ?_⟩
  · -- flat
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    obtain ⟨Fa, a1, a2⟩ := fa D hD hvD x hx k hk
    obtain ⟨F1, b1, b2⟩ := fb 1 (Or.inl rfl) D hD hvD x hx k hk
    obtain ⟨F2, k1, k2⟩ := fb (-1) (Or.inr rfl) D hD hvD x hx k hk
    let G : (B → ℂ) → Orb cs := fun w => Γ D (ODDEND.ex χ st m x w)
    have exl : ∀ w, Lab χ st m D (ODDEND.ex χ st m x w) := fun w => ODDEND.ex_lab hM χ hst hD.1 hx w
    have exx : ∀ w, (fun i => ODDEND.ex χ st m x w (x i)) = w := fun w => ODDEND.ex_x hM χ hst hx w
    have G1 : ∀ w ∈ NA k d, G w = Fa w := fun w hw => by
      have hn : NrA χ st m v d D (ODDEND.ex χ st m x w) := (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk (exl w)).2 (by rw [exx]; exact hw)
      show Γ D _ = _
      rw [g1 D _ hn, a2 _ (exl w) fun i => ?_, exx]
      have := posA D hD hvD _ (exl w) hn 0 (by simpa using e0.le) x hx i
      have h0 : ro 0 (ODDEND.ex χ st m x w) (x i) = ODDEND.ex χ st m x w (x i) := by simp [ro]
      rw [h0] at this; exact this.le
    have G2 : ∀ w ∈ NB 1 k d, G w = Q (-e) (F1 (roA e w)) := fun w hw => by
      have hn : NrB χ st m 1 v d D (ODDEND.ex χ st m x w) := (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk (exl w)).2 (by rw [exx]; exact hw)
      show Γ D _ = _
      have hb := posB 1 (Or.inl rfl) D hD hvD _ (exl w) hn x hx
      rw [one_mul] at hb
      rw [g2 D hD hvD _ (exl w) hn, b2 _ (ro_lab χ (exl w) e) fun i => (hb i).le, ro_x, exx]
    have G3 : ∀ w ∈ NB (-1) k d, G w = Q e (F2 (roA (-e) w)) := fun w hw => by
      have hn : NrB χ st m (-1) v d D (ODDEND.ex χ st m x w) := (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk (exl w)).2 (by rw [exx]; exact hw)
      show Γ D _ = _
      have hb := posB (-1) (Or.inr rfl) D hD hvD _ (exl w) hn x hx
      rw [neg_one_mul] at hb
      rw [g3 D hD hvD _ (exl w) hn, k2 _ (ro_lab χ (exl w) (-e)) fun i => (hb i).le, ro_x, exx]
    have GF : ∀ w, w ∈ NA k d ∨ w ∈ NB 1 k d ∨ w ∈ NB (-1) k d → RAYM.Flm cs χ m R G w := by
      rintro w (hw | hw | hw)
      · have h1 : RAYM.Flm cs χ m R Fa w := by
          have h2 := re_ro hw d1 (t := 0) (by norm_num)
          have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ 0 (by simpa using e0.le)
          rw [hQ.A0] at h2 h3
          exact a1 w h2 (h3.trans_le e2)
        exact h1.congr (by filter_upwards [(ODDEND.NA_open k d).mem_nhds hw] with w' hw' using (G1 w' hw').symm)
      · have h2 := im_ro (Or.inl rfl) hw e0 e1 le_rfl
        have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ e ae1
        rw [one_mul] at h2
        have h1 := hQ.move F1 w (-e) (by rw [neg_neg]; exact b1 _ h2 h3)
        rw [neg_neg] at h1
        exact h1.congr (by filter_upwards [(ODDEND.NB_open 1 k d).mem_nhds hw] with w' hw' using (G2 w' hw').symm)
      · have h2 := im_ro (Or.inr rfl) hw e0 e1 le_rfl
        have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ (-e) ae2
        rw [neg_one_mul] at h2
        have h1 := hQ.move F2 w e (k1 _ h2 h3)
        exact h1.congr (by filter_upwards [(ODDEND.NB_open (-1) k d).mem_nhds hw] with w' hw' using (G3 w' hw').symm)
    refine ⟨G, fun p hp hn => ⟨GF _ ?_, ?_⟩⟩
    · exact hn.imp (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 (Or.imp (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1)
    · rcases hn with hn | hn | hn
      · have h0 : ∀ i, 0 ≤ (p (x i)).re := fun i => by
          have := posA D hD hvD p hp hn 0 (by simpa using e0.le) x hx i
          have h0 : ro 0 p (x i) = p (x i) := by simp [ro]
          rw [h0] at this; exact this.le
        rw [g1 D p hn, a2 p hp h0, G1 _ ((ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn)]
      · have hb := posB 1 (Or.inl rfl) D hD hvD p hp hn x hx
        rw [one_mul] at hb
        rw [g2 D hD hvD p hp hn, b2 _ (ro_lab χ hp e) fun i => (hb i).le, ro_x, G2 _ ((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 hn)]
      · have hb := posB (-1) (Or.inr rfl) D hD hvD p hp hn x hx
        rw [neg_one_mul] at hb
        rw [g3 D hD hvD p hp hn, k2 _ (ro_lab χ hp (-e)) fun i => (hb i).le, ro_x, G3 _ ((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 hn)]
  · -- next
    obtain ⟨x, i, hx, hi, hx', hFL⟩ := wall_FL hM χ hm2 hst hW hvD hvD'
    have hD' := (TUBE.wc_facts hM χ hm hst hW).1
    rw [g1 D p hn, g2 D' hD' hvD' p' hp' hn']
    exact over1 D D' hW.clu hD' hvD hvD' _ _ _ _ hx hx' hFL p p' hp hp' ((ODDEND.flp_iff hM χ hm hst hW hx hi hp hp').1 ⟨q1, q2⟩) hn hn'
  · -- prev
    obtain ⟨x, i, hx, hi, hx', hFL⟩ := wall_FL hM χ hm2 hst hW hvD hvD'
    have hD' := (TUBE.wc_facts hM χ hm hst hW).1
    rw [g1 D' p' hn', g3 D hW.clu hvD p hp hn]
    exact (over2 D D' hW.clu hD' hvD hvD' _ _ _ _ hx hx' hFL p p' hp hp' ((ODDEND.flp_iff hM χ hm hst hW hx hi hp hp').1 ⟨q1, q2⟩) hn hn').symm
  · -- the joints, before
    have h3 := CLSLICE.three_le cs χ hM hB
    rw [g1 _ p hn, g2 _ (PERC.joint_cl hM χ hm hst s S') hvD' p' hp' hn']
    exact over1 _ _ (PERC.joint_cl hM χ hm hst s S) (PERC.joint_cl hM χ hm hst s S') hvD hvD' _ _ _ _ (ODDEND.jp_enu hM χ hm hst s S) (ODDEND.jp_enu hM χ hm hst s S') (joint_FL hM χ hm2 hst (by omega) hS hc hvD hvD') p p' hp hp' hq hn hn'
  · -- the joints, after
    have h3 := CLSLICE.three_le cs χ hM hB
    rw [g1 _ p' hn', g3 _ (PERC.joint_cl hM χ hm hst s S) hvD p hp hn]
    exact (over2 _ _ (PERC.joint_cl hM χ hm hst s S) (PERC.joint_cl hM χ hm hst s S') hvD hvD' _ _ _ _ (ODDEND.jp_enu hM χ hm hst s S) (ODDEND.jp_enu hM χ hm hst s S') (joint_FL hM χ hm2 hst (by omega) hS hc hvD hvD') p p' hp hp' hq hn hn').symm
  · -- the belt
    have hD := PERC.joint_cl hM χ hm hst v.1 ∅
    have hx := ODDEND.jp_enu hM χ hm hst v.1 ∅
    have hvD : v ∈ Joint χ st m v.1 ∅ := by
      have h1 := (PERC.jp_iff χ v.1 ∅ v).1 ⟨hv, Or.inr (Or.inl ⟨rfl, id⟩)⟩
      have h2 := hx.1 v.2
      rwa [← h1] at h2
    obtain ⟨k, hk⟩ := ex_k _ hvD _ hx
    obtain ⟨A, -, a, -, h1, -⟩ := FL_self hM χ hm2 hst hD hvD hx
    have hw := (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn
    have pos : ∀ i, 0 < (p (jp χ v.1 ∅ i)).re := fun i => by
      have := posA _ hD hvD p hp hn 0 (by simpa using e0.le) _ hx i
      have h0 : ro 0 p (jp χ v.1 ∅ i) = p (jp χ v.1 ∅ i) := by simp [ro]
      rw [h0] at this; exact this
    have ha := h1.lst hM χ hst
    have hF := h1.memF_k1 hM χ hm2 hst
    obtain ⟨J, -, j2, -⟩ := J_ex (P := PP) c1 c2 hF ha
    have hz := j2 (fun i => p (jp χ v.1 ∅ i)) fun i => (pos i).le
    set z := J fun i => p (jp χ v.1 ∅ i)
    have hsrc : toVC cs z ∈ Θ.source := by
      refine hr1 _ _ A a k h1 hk z _ ?_ hz
      have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ 0 (by simpa using e0.le)
      rw [hQ.A0] at h3; exact h3.trans_le e2
    have hO : (PP).Off z := COVA.off_pos hF fun u hu => by obtain ⟨i, rfl⟩ := (ha.2 u).1 hu; rw [(hz.2 i).1]; exact pos i
    have hreg : Θ (toVC cs z) ∈ Reg cs := (hV.reg _ hsrc).2 ((COVERM.reg_off hM χ hm2 hst _).2 hO)
    rw [g1 _ p hn, Va_eq hM χ hm2 hst hV hD hvD hp ⟨_, A, a, h1, hz⟩, Th_of hsrc hreg]
    obtain ⟨y, f, u1, u2, u3, rfl⟩ := h1
    have hS : z ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact hz.1
    have hco : ∀ i, p (jp χ v.1 ∅ i) = QU χ st m A z (cl χ st m (jp χ v.1 ∅ i) (y (jp χ v.1 ∅ i))) := fun i => by
      rw [QU_eq hM χ hm2 hst]
      show _ = (((PP).psi z (vt χ st m (jp χ v.1 ∅) y i) : ℝ) : ℂ) + Complex.I * ((PP).im A z (vt χ st m (jp χ v.1 ∅) y i) : ℝ)
      rw [(hz.2 i).1, (hz.2 i).2]
      apply Complex.ext <;> simp
    exact hV.belt v.1 (Or.inl rfl) y f A _ u1 hx u3 _ hsrc hreg _ (flatCo χ hM hm2 hst u1 hx hS) (fun i => by rw [← hco]; exact pos i) p hp hco
end Conc

open _root_.ODDPLAN hiding family_of_clusters in
open K1.ODDPLAN in
/-- **UNIT_STAR** at all levels `m ≥ 1`, uniform in `W`, from the vertex charts and the fan alone -/
theorem unitProof_STAR (E : ℕ → Prop) (hE : ∀ m, E m → 1 ≤ m) : UNIT_STAR E := by
  classical
  intro B W _ _ M _ _ cs hM h3 χ m hm st hst _ R Hb hb hv
  have hm2 := hE m hm
  have hR := hb.real
  obtain ⟨ω, p, c, x, hω, hp, -, hS, -, -, -⟩ := hb.anch
  obtain ⟨X, Φ, -, -, hΦ, hmv⟩ := FLOWM.unitProof_FLOWM B W M cs hM χ m (by omega) ω hω p hp (uS χ m) (fun j => by unfold uS; split_ifs <;> simp) R hR hS
  obtain ⟨Q, hQ, -⟩ := ODDEND.act_rot hR hΦ hmv
  obtain ⟨-, -, ⟨e⟩⟩ := COVERM.orb_top hM χ
  have h : ∀ v, ∃ (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs), IsPl χ v → ODDEND.Star χ st m (RAYM.Flm cs χ m R) v d Γ ∧ ODDEND.StarJ χ st m v d Γ ∧
      ∀ p, Lab χ st m (Joint χ st m v.1 ∅) p → NrA χ st m v d (Joint χ st m v.1 ∅) p → Hb (Joint χ st m v.1 ∅) p = Γ (Joint χ st m v.1 ∅) p := fun v => by
    by_cases hpv : IsPl χ v
    · obtain ⟨Θ, hΘ⟩ := hv v hpv
      obtain ⟨d, Γ, h⟩ := star_v hM χ hm2 hst (by omega) hR hpv hΘ hQ (oc cs e)
      exact ⟨d, Γ, fun _ => h⟩
    · exact ⟨0, fun _ _ => oc cs e, fun h => absurd h hpv⟩
  choose d Γ h using h
  exact ⟨d, Γ, fun v hv => ⟨(h v hv).1, (h v hv).2.1⟩, fun v hv p h1 h2 => (h v hv).2.2 p h1 h2⟩
end STARM
end

section

/-- **STAR FOR ALL LEVELS `m ≥ 1`**: the statement of the plan, for each set of levels without `m = 0` -/
def UNIT_STARGE2 : Prop := ∀ E : ℕ → Prop, (∀ m, E m → 1 ≤ m) → ODDPLAN.UNIT_STAR E

theorem unitProof_STARGE2 : UNIT_STARGE2 := STARM.unitProof_STAR

/-- the form that `ODDPLAN.plan_odd_of_one` needs -/
theorem star_odd : ODDPLAN.UNIT_STAR fun m => Odd m ∧ 1 ≤ m := unitProof_STARGE2 _ fun _ h => h.2
end
end K1
