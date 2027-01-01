/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexStep
public import Library.MilnorLevelOne.SeamParts

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000

section Part1

namespace REGKSEAM
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLHALF CLFOLDOPP
open _root_.VIII10A hiding lift_ex
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.TUBE (Vx)
open _root_.COVERM (TV TV_ap)
open K1.FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok co_iff reg_fan ptm)
open _root_.FANVM (qf_u)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section RF
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}
end RF

section Sec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}
local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

/-- the facets at the points near `u` are at `u` -/
theorem near_at (u : US P) : ∀ᶠ u' in 𝓝 u, ∀ A, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → AtL χ hm2 hP hs κ τ A (fp cs Φ u) := by
  have : ∀ c, ∀ᶠ u' in 𝓝 u, ∀ A B, (QQ c).At (fp cs Φ u' c) A B → (QQ c).At (fp cs Φ u c) A B := fun c =>
    (((continuous_apply c).comp (fp_cont hP (Φ := Φ))).tendsto u).eventually (PM.near (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 _)
  filter_upwards [eventually_all.2 this] with u' h A hA c
  obtain ⟨B', hB⟩ := hA c; exact ⟨B', h c _ _ hB⟩

include hF hW in
/-- the lift of the points of `U` to the star of `v_i`, at the height `1` of the fibre -/
theorem lift_ex : ∃ ζ : US P → (B →₀ ℝ) × (B →₀ ℝ), Continuous ζ ∧ ∀ u, 0 < psiV χ st m (ζ u) (vt χ st m i 1) ∧ (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c (ζ u) = fp cs Φ u c) ∧
    ∀ A A', (PP).At (ζ u) A A' → (PP).QA A (ζ u) (vt χ st m i 1) = 1 + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) := by
  obtain ⟨y, s, hy, hy2, ht, hs1, hs2, hs3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  have h1 : ∀ u : US P, 0 < ((fp cs Φ u, (1 : ℂ)) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ).2.re := fun u => by simp
  refine ⟨fun u => s (fp cs Φ u, 1), hs1.comp_continuous ((fp_cont hP).prodMk continuous_const) h1, fun u => ⟨(hs2 _ (h1 u)).1, (hs2 _ (h1 u)).2.1, fun A A' h => ?_⟩⟩
  have := (hy2 _ (hs2 _ (h1 u)).1).2 A A' h
  rw [this, (hs2 _ (h1 u)).2.2, funext (hs2 _ (h1 u)).2.1]; rfl

include hF hW in
/-- each point is in the closed star of a facet -/
theorem cov (u : US P) : ∃ A ∈ (PP).F, vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u) := by
  obtain ⟨ζ, -, h⟩ := lift_ex hM χ hm2 hst hP hs hF hW (Φ := Φ)
  obtain ⟨A, A', hA⟩ := (PP).at_ex (ζ u)
  obtain ⟨h1, h2, -⟩ := h u
  have hv : vt χ st m i 1 ∈ A := by by_contra hn; exact h1.ne' (hA.2.1 _ hn)
  refine ⟨A, ((PP).lkF hA.1).1, hv, fun c => ?_⟩
  have := (pz_at hM χ hm2 hst hP hs hF hW 1 c h1 hA).2.1
  rwa [h2 c] at this

include hF hW in
/-- **ONE COORDINATE**: near a regular point `u` the flat coordinate at each vertex `a ≠ v_i` of a facet `A` of the star is, in the coordinates of the system, an element of `R` -/
theorem crd (hm : 1 ≤ m) (hS : Small cs χ m st s' R' Φ) {u : US P} (G : Gd cs R R' p ξ u) {x : Reg cs} (hx : vc cs x.1 = ξ u) {A : Finset Cl} (hA : A ∈ (PP).F) (hv : vt χ st m i 1 ∈ A) (hAu : AtL χ hm2 hP hs κ τ A (fp cs Φ u)) {a : Cl} (ha : a ∈ A) (hav : a ≠ vt χ st m i 1) :
    ∃ g ∈ R x, ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → ∀ w, 0 < psiV χ st m w (vt χ st m i 1) → (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c w = fp cs Φ u' c) → (∃ A', (PP).At w A A') → (PP).QA A w a = g (ξ u') := by
  obtain ⟨c, x', hx', ek⟩ := lnk_sur hM χ hm2 hst hP hs hF hA hv ha hav
  have hA'F := (lnk_ok hM χ hm2 hst hP hs hF hW 1 c).fac A hA hv
  obtain ⟨C', y', f', hA'⟩ := fcs_ex (hP.irr c) (pchi χ (P c)) hm (hs c) ((mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).1 hA'F)
  obtain ⟨xl, hxl⟩ := enu_ex (hP.irr c) (pchi χ (P c)) hm (hs c) hA'.clu
  have hl' := STARM.lst_vt (pchi χ (P c)) (hP.irr c) (hs c) hA' hxl
  obtain ⟨j, hj⟩ := (hl'.2 x').1 hx'
  obtain ⟨e, he⟩ := TAUG.reg_ex (cs := pcs cs (P c)) (z := u c) (G.reg c)
  have hfl : ∀ u' : US P, ∀ e' : Reg (pcs cs (P c)), vc (pcs cs (P c)) e'.1 = u' c → AtL χ hm2 hP hs κ τ A (fp cs Φ u') →
      FlatCo (pcs cs (P c)) (pchi χ (P c)) (s' c) m C' y' (lnk χ hm2 hP hs i κ τ 1 c A : Set (Vx (P c))) xl (Φ c e'.1) fun l => (QQ c).QA (lnk χ hm2 hP hs i κ τ 1 c A) (fp cs Φ u' c) (STARM.vt (pchi χ (P c)) (s' c) m xl y' l) := fun u' e' he' h => by
    have e1 : (toVC (pcs cs (P c))).symm (Φ c e'.1) = fp cs Φ u' c := by
      unfold fp; rw [← he']; congr 2; exact ((vcH (pcs cs (P c))).symm_apply_apply e'.1).symm
    exact (co_iff (hP.irr c) (pchi χ (P c)) hm2 (hs c) hA' hxl _ _).2 ⟨by rw [e1]; exact h c, fun l => by rw [e1]⟩
  obtain ⟨g, -, g2, g3⟩ := hS.perR c e C' y' f' _ xl hA' hxl ⟨_, hfl u e he hAu⟩
  refine ⟨_, G.pull x hx c e he _ (g2 j), ?_⟩
  have h4 := CLRFUNIQ.vc_nhds (pcs cs (P c)) e g3
  rw [he] at h4
  filter_upwards [((continuous_apply c).tendsto u).eventually h4, urg_open.mem_nhds G.reg, G.sec] with u' k1 k2 k3 k4 w w1 w2 w3
  obtain ⟨A', w3⟩ := w3
  obtain ⟨e', he'⟩ := TAUG.reg_ex (cs := pcs cs (P c)) (z := u' c) (k2 c)
  have k5 := congrFun (k1 e' he' _ (hfl u' e' he' k4)) j
  have k6 := (pz_at hM χ hm2 hst hP hs hF hW 1 c w1 w3).2.2 x' hx'
  show _ = g (p c (ξ u')) j
  rw [k3 c, ← he', ← k5, hj, ← ek, ← k6, w2 c]

include hF hW in
/-- **(LS) A SECTION EXISTS AT EACH REGULAR POINT NEAR `0`** -/
theorem ls (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {u : US P} (G : Gd cs R R' p ξ u) : ∃ h, SC u h := by
  classical
  obtain ⟨ζ, hζ, hζ2⟩ := lift_ex hM χ hm2 hst hP hs hF hW (Φ := Φ)
  obtain ⟨x, hx⟩ := G.x
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  have hreg : toVC cs (ζ u) ∈ Reg cs := by
    refine (reg_fan hM χ hm2 hst hP hs hF hW 1 (by rw [LinearEquiv.symm_apply_apply]; exact (hζ2 u).1)).2 fun c => ?_
    rw [LinearEquiv.symm_apply_apply, (hζ2 u).2.1 c]
    obtain ⟨e, he⟩ := TAUG.reg_ex (cs := pcs cs (P c)) (z := u c) (G.reg c)
    unfold fp
    rw [LinearEquiv.apply_symm_apply, ← he, show (vcH (pcs cs (P c))).symm (vc (pcs cs (P c)) e.1) = e.1 from (vcH (pcs cs (P c))).symm_apply_apply e.1]
    exact fun w hw h => e.2 w hw ((Φ c).injective (by rw [(hS.hol c).2.1]; exact h))
  have hO : (PP).Off (ζ u) := (COVERM.reg_off hM χ hm2 hst _).1 hreg
  obtain ⟨As, Bs, hsAt⟩ := (PP).at_ex (ζ u)
  have hvs : vt χ st m i 1 ∈ As := by by_contra hn; exact (hζ2 u).1.ne' (hsAt.2.1 _ hn)
  have hcont : Continuous fun u' => 1 - (PP).QF As Bs (ζ u') ⟨_, hvs⟩ := continuous_const.sub ((continuous_apply _).comp ((PM.QF_cont c1 c2 As Bs).comp hζ))
  refine ⟨fun u' => 1 - (PP).QF As Bs (ζ u') ⟨_, hvs⟩, Eventually.of_forall fun u' => hcont.continuousAt, x, hx, fun A hA hv hAu => ?_⟩
  have hat : ∀ u', AtL χ hm2 hP hs κ τ A (fp cs Φ u') → ∃ A', (PP).At (ζ u') A A' := fun u' h => at_of_lnk hM χ hm2 hst hP hs hF hW 1 (hζ2 u').1 hA hv fun c => by rw [(hζ2 u').2.1 c]; exact h c
  obtain ⟨A₁, hat1⟩ := hat u hAu
  obtain ⟨T, hT⟩ := qf_u hO hsAt hat1 hvs hv
  have : ∀ a : Cl, ∃ g : (B → ℂ) → ℂ, a ∈ A.erase (vt χ st m i 1) → g ∈ R x ∧ ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → (PP).QA A (ζ u') a = g (ξ u') := fun a => by
    by_cases ha : a ∈ A.erase (vt χ st m i 1)
    · obtain ⟨g, g1, g2⟩ := crd hM χ hm2 hst hP hs hF hW hm hS G hx hA hv hAu (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
      exact ⟨g, fun _ => ⟨g1, g2.mono fun u' h h' => h h' _ (hζ2 u').1 (hζ2 u').2.1 (hat u' h')⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using this
  refine ⟨_, rsum hR (A.erase (vt χ st m i 1)) (fun a ha => (hg a ha).1) fun a => -T a, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 fun a ha => (hg a ha).2, (hζ.tendsto u).eventually (PM.near (P := PP) c1 c2 (ζ u))] with u' k1 k2 k3
  obtain ⟨A₂, hat2⟩ := hat u' k3
  rw [hT _ A₂ (k2 _ _ hat2) hat2, (hζ2 u').2.2 A A₂ hat2, Finset.sum_congr rfl fun a ha => by rw [k1 a ha k3]]
  simp only [Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  ring
end Sec
end REGKSEAM
end Part1

section Part2

namespace REGKSEAM
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLHALF CLFOLDOPP
open _root_.VIII10A hiding lift_ex
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.TUBE (Vx)
open _root_.COVERM (TV TV_ap)
open K1.FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok co_iff reg_fan ptm)
open _root_.FANVM (qf_u)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Sec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}
local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

theorem sc_germ {u : US P} {h h' : US P → ℂ} (e : h =ᶠ[𝓝 u] h') (H : SC u h) : SC u h' := by
  obtain ⟨h1, x, hx, h2⟩ := H
  refine ⟨?_, x, hx, fun A hA hv hAu => ?_⟩
  · filter_upwards [h1, e.eventuallyEq_nhds] with u' k1 k2
    exact k1.congr k2
  · obtain ⟨g, hg, k⟩ := h2 A hA hv hAu
    exact ⟨g, hg, by filter_upwards [k, e] with u' k1 k2 k3; rw [← k2]; exact k1 k3⟩

theorem sc_add (hR : IsRealFormm cs χ m R) {u : US P} (G : Gd cs R R' p ξ u) {h : US P → ℂ} (H : SC u h) {x : Reg cs} (hx : vc cs x.1 = ξ u) {f : (B → ℂ) → ℂ} (hf : f ∈ R x) : SC u fun u' => h u' + f (ξ u') := by
  obtain ⟨h1, x', hx', h2⟩ := H
  obtain rfl : x' = x := TAUG.vc_inj (hx'.trans hx.symm)
  have hfa : AnalyticAt ℂ (fun u' => f (ξ u')) u := acomp (by rw [← hx]; exact ran hR hf) G.an
  refine ⟨?_, x', hx, fun A hA hv hAu => ?_⟩
  · filter_upwards [h1, hfa.eventually_analyticAt] with u' k1 k2
    exact k1.add k2.continuousAt
  · obtain ⟨g, hg, k⟩ := h2 A hA hv hAu
    refine ⟨_, radd hR hg hf, by filter_upwards [k] with u' k1 k2; rw [← k1 k2]; ring⟩

include hF hW in
/-- **(AFF)** two sections at `u` differ by an element of `R` -/
theorem sc_diff (hR : IsRealFormm cs χ m R) {u : US P} (G : Gd cs R R' p ξ u) {h h' : US P → ℂ} (H : SC u h) (H' : SC u h') {x : Reg cs} (hx : vc cs x.1 = ξ u) : ∃ f ∈ R x, ∀ᶠ u' in 𝓝 u, h u' = h' u' + f (ξ u') := by
  classical
  obtain ⟨h1, x', hx', h2⟩ := H
  obtain rfl : x' = x := TAUG.vc_inj (hx'.trans hx.symm)
  obtain ⟨h1', x'', hx'', h2'⟩ := H'
  obtain rfl : x'' = x' := TAUG.vc_inj (hx''.trans hx'.symm)
  let I := {A : Finset Cl // A ∈ (PP).F ∧ vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u)}
  haveI : Finite I := Finite.of_injective (fun A : I => (⟨A.1, A.2.1⟩ : (PP).F)) fun A A' h => Subtype.ext (Subtype.mk.inj h)
  choose g hg k using fun A : I => h2 A.1 A.2.1 A.2.2.1 A.2.2.2
  choose g' hg' k' using fun A : I => h2' A.1 A.2.1 A.2.2.1 A.2.2.2
  have key := ONEG.unitProof_ONEGERM (US P) I u (fun u' => h u' - h' u') (fun A u' => g A (ξ u') - g' A (ξ u')) (by filter_upwards [h1, h1'] with u' a b; exact a.sub b)
    (fun A => (acomp (by rw [← hx]; exact ran hR (hg A)) G.an).sub (acomp (by rw [← hx]; exact ran hR (hg' A)) G.an)) (by
      filter_upwards [near_at χ hm2 hP hs (κ := κ) (τ := τ) (Φ := Φ) u, eventually_all.2 k, eventually_all.2 k'] with u' a b c
      obtain ⟨A, hA, hv, hA'⟩ := cov hM χ hm2 hst hP hs hF hW (Φ := Φ) u'
      let A' : I := ⟨A, hA, hv, a A hA'⟩
      exact ⟨A', by rw [← b A' hA', ← c A' hA']; ring⟩)
  obtain ⟨A, hA⟩ := key
  exact ⟨_, rsub hR (hg A) (hg' A), by filter_upwards [hA] with u' a; have a : h u' - h' u' = _ := a; rw [← a]; ring⟩
variable {D : Set (US P)} (hDo : IsOpen D) (hD : ∀ u ∈ D, URg cs u → Gd cs R R' p ξ u)

include hDo hD in
theorem sc_opn (hR : IsRealFormm cs χ m R) {u : US P} (hu : u ∈ D) (hur : URg cs u) {h : US P → ℂ} (H : SC u h) : ∀ᶠ u' in 𝓝 u, SC u' h := by
  obtain ⟨h1, x, hx, h2⟩ := H
  have G := hD u hu hur
  let I := {A : Finset Cl // A ∈ (PP).F ∧ vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u)}
  haveI : Finite I := Finite.of_injective (fun A : I => (⟨A.1, A.2.1⟩ : (PP).F)) fun A A' h => Subtype.ext (Subtype.mk.inj h)
  choose g hg k using fun A : I => h2 A.1 A.2.1 A.2.2.1 A.2.2.2
  have hro : ∀ A : I, ∀ᶠ u' in 𝓝 u, ∀ e' : Reg cs, vc cs e'.1 = ξ u' → g A ∈ R e' := fun A => by
    have := ropn hR (hg A); rw [hx] at this; exact G.an.continuousAt.eventually this
  filter_upwards [h1.eventually_nhds, near_at χ hm2 hP hs (κ := κ) (τ := τ) (Φ := Φ) u, eventually_all.2 fun A => (k A).eventually_nhds, eventually_all.2 hro, hDo.mem_nhds hu, urg_open.mem_nhds hur] with u' a b c d a1 a2
  obtain ⟨x', hx'⟩ := (hD u' a1 a2).x
  exact ⟨a, x', hx', fun A hA hv hAu => ⟨g ⟨A, hA, hv, b A hAu⟩, d _ x' hx', c ⟨A, hA, hv, b A hAu⟩⟩⟩

include hF hW hDo hD in
/-- (uniq) -/
theorem sc_uniq (hR : IsRealFormm cs χ m R) {u : US P} (hu : u ∈ D) (hur : URg cs u) {h h' : US P → ℂ} (H : SC u h) (H' : SC u h') (hf : ∃ᶠ y in 𝓝 u, h =ᶠ[𝓝 y] h') : h =ᶠ[𝓝 u] h' := by
  have G := hD u hu hur
  obtain ⟨x, hx⟩ := G.x
  obtain ⟨f, f1, f2⟩ := sc_diff hM χ hm2 hst hP hs hF hW hR G H H' hx
  have hfa : AnalyticAt ℂ (fun u' => f (ξ u')) u := acomp (by rw [← hx]; exact ran hR f1) G.an
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hfa.eventually_analyticAt
  obtain ⟨y, y1, y2, y3⟩ := (hf.and_eventually (f2.eventually_nhds.and (Metric.ball_mem_nhds u hε))).exists
  have hz : (fun u' => f (ξ u')) =ᶠ[𝓝 y] 0 := by
    filter_upwards [y1, y2] with u' a b
    rw [a] at b; simpa using b
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w hw => hb w hw) (convex_ball u ε).isPreconnected y3 hz
  filter_upwards [f2, Metric.ball_mem_nhds u hε] with u' a b
  have b : f (ξ u') = 0 := this b
  rw [a, b, add_zero]

include hF hW hDo hD in
/-- (ball) -/
theorem sc_ball (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {u : US P} (hu : u ∈ D) (hur : URg cs u) :
    ∃ V ∈ 𝓝 u, ∀ u₁ ∈ V, u₁ ∈ D → URg cs u₁ → ∀ h, SC u₁ h → ∃ h', (∀ u₂ ∈ V, u₂ ∈ D → URg cs u₂ → SC u₂ h') ∧ h' =ᶠ[𝓝 u₁] h := by
  have G := hD u hu hur
  obtain ⟨x, hx⟩ := G.x
  obtain ⟨s, hsS⟩ := ls hM χ hm2 hst hP hs hF hW hm hR hS G
  obtain ⟨q, -, hq⟩ := hR.1 x
  have h1 := CLRFUNIQ.vc_nhds cs x hq
  rw [hx] at h1
  refine ⟨_, (sc_opn hM χ hm2 hst hP hs hDo hD hR hu hur hsS).and (G.an.continuousAt.eventually h1), fun u₁ hu₁ h1D h1r h H => ?_⟩
  have G1 := hD u₁ h1D h1r
  obtain ⟨x₁, hx₁⟩ := G1.x
  obtain ⟨f, f1, f2⟩ := sc_diff hM χ hm2 hst hP hs hF hW hR G1 H hu₁.1 hx₁
  obtain ⟨c, hc⟩ := (hu₁.2 x₁ hx₁ f).1 f1
  refine ⟨fun u' => s u' + (fun w => ∑ k, (c k : ℂ) * q w k) (ξ u'), fun u₂ hu₂ h2D h2r => ?_, ?_⟩
  · have G2 := hD u₂ h2D h2r
    obtain ⟨x₂, hx₂⟩ := G2.x
    exact sc_add hM χ hm2 hst hP hs hR G2 hu₂.1 hx₂ ((hu₂.2 x₂ hx₂ _).2 ⟨c, Eventually.of_forall fun _ => rfl⟩)
  · rw [hx₁] at hc
    filter_upwards [f2, G1.an.continuousAt.eventually hc] with u' a b
    rw [a, b]
end Sec
end REGKSEAM
end Part2

section Part3

namespace REGKSEAM
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLHALF CLFOLDOPP
open _root_.VIII10A hiding lift_ex
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.TUBE (Vx)
open _root_.COVERM (TV TV_ap)
open K1.FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok co_iff reg_fan ptm)
open _root_.FANVM (qf_u)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Sec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}
local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

/-- the closed stars under the stabilizer of `v_i` -/
theorem atl_W (hS : Small cs χ m st s' R' Φ) {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hfix : ρ cs w (TWM.fundW M i) = TWM.fundW M i) (hu : LINKM.Pts cs w u) (v : US P) {A : Finset Cl} (h : AtL χ hm2 hP hs κ τ A (fp cs Φ v)) :
    AtL χ hm2 hP hs κ τ (FLATCHARTS.WF cs w A) (fp cs Φ (gU u v)) := fun c => by
  obtain ⟨B', hB⟩ := h c
  have e := FANVM.lnk_n χ hm2 hP hs hfix hu (κ := κ) (τ := τ) 1 c A
  rw [show (1 : W) * w * 1⁻¹ = w by group] at e
  exact ⟨_, by rw [e, fp_gU χ hS]; exact (STARM.tr_W (hP.irr c) (pchi χ (P c)) hm2 (hs c) (u c) hB).1⟩

/-- **INVARIANCE OF THE SHEAF**: if `h` is a section at `g v`, then `h ∘ g` is a section at `v` -/
theorem sc_equi (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hfix : ρ cs w (TWM.fundW M i) = TWM.fundW M i) (hu : LINKM.Pts cs w u) {v : US P} (hx : ∃ x : Reg cs, vc cs x.1 = ξ v) (hc : ContinuousAt ξ v)
    (he : ∀ᶠ v' in 𝓝 v, ξ (gU u v') = ac cs w (ξ v')) {h : US P → ℂ} (H : SC (gU u v) h) : SC v fun v' => h (gU u v') := by
  classical
  obtain ⟨x, hx⟩ := hx
  obtain ⟨h1, x₁, hx₁, h2⟩ := H
  have e1 : x₁ = w • x := TAUG.vc_inj (by rw [hx₁, he.self_of_nhds, ← hx]; exact VTX.ac_vc w x.1)
  subst e1
  have hct := (gU_cont u).tendsto v
  have hw : (1 : W) * w * 1⁻¹ = w := by group
  refine ⟨?_, x, hx, fun A hA hv hAu => ?_⟩
  · filter_upwards [hct.eventually h1] with v' k
    exact ContinuousAt.comp (g := h) (f := gU u) k (gU_cont u).continuousAt
  · have hv' : vt χ st m i 1 ∈ FLATCHARTS.WF cs w A := by
      have := FANVM.vt_n χ (st := st) (m := m) hfix 1
      rw [hw] at this; rw [← this]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨g, hg, k⟩ := h2 _ (FANVM.WF_F hm2 hM χ hst w hA) hv' (atl_W χ hm2 hP hs hS hfix hu v hAu)
    refine ⟨fun y => g (ac cs w y), hR.2 w x g _ hg (Eventually.of_forall fun e' => congrArg g (VTX.ac_vc w e')), ?_⟩
    filter_upwards [hct.eventually k, he] with v' k1 k2 k3
    have k4 := k1 (atl_W χ hm2 hP hs hS hfix hu v' k3)
    have k5 := FANVM.tA_n hM χ hm2 hst hP hs hfix hu (κ := κ) (τ := τ) 1 A (fp cs Φ v')
    rw [hw, ← funext (fp_gU χ hS u v')] at k5
    rw [← k2, ← k4]
    unfold tt
    rw [k5]
end Sec
end REGKSEAM
end Part3

section Part4

namespace REGKSEAM
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLHALF CLFOLDOPP
open _root_.VIII10A hiding lift_ex
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.TUBE (Vx)
open _root_.COVERM (TV TV_ap)
open K1.FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok co_iff reg_fan ptm)
open _root_.FANVM (qf_u)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
open _root_.CLSHEET (ro io CT Om)
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
end Geo
end REGKSEAM
end Part4

section Part5

namespace REGKSEAM
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLHALF CLFOLDOPP
open _root_.VIII10A hiding lift_ex
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.TUBE (Vx)
open _root_.COVERM (TV TV_ap)
open K1.FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok co_iff reg_fan ptm)
open _root_.FANVM (qf_u)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
open _root_.CLSHEET (ro io CT Om)
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Sec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}
local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

include hF hW in
/-- **(EXT)** `D` open, all regular points of `D` are good (`gd_near`); `S` an open star-shaped set of regular points of `D`: the germ of a section at one point of `S` extends to a section on `S`, and to one only -/
theorem sc_ext (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {D : Set (US P)} (hDo : IsOpen D) (hD : ∀ u ∈ D, URg cs u → Gd cs R R' p ξ u) {S : Set (US P)} (hSo : IsOpen S) (hSD : ∀ u ∈ S, u ∈ D ∧ URg cs u) {c : US P} (hc : StarConvex ℝ c S)
    {y : US P} (hy : y ∈ S) {h : US P → ℂ} (H : SC y h) : ∃ h', (∀ u ∈ S, SC u h') ∧ h' =ᶠ[𝓝 y] h ∧ ∀ h'', (∀ u ∈ S, SC u h'') → h'' =ᶠ[𝓝 y] h → Set.EqOn h'' h' S := by
  have un : ∀ u ∈ S, ∀ h h' : US P → ℂ, SC u h → SC u h' → (∃ᶠ y in 𝓝 u, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 u] h' := fun u hu h h' a b f => sc_uniq hM χ hm2 hst hP hs hF hW hDo hD hR (hSD u hu).1 (hSD u hu).2 a b f
  obtain ⟨h', a1, a2⟩ := GEN.tors (G := fun u h => SC u h) hSo (fun u hu h h' e H => sc_germ hM χ hm2 hst hP hs e H) (fun u hu h H => sc_opn hM χ hm2 hst hP hs hDo hD hR (hSD u hu).1 (hSD u hu).2 H)
    (fun u hu => by
      obtain ⟨V, hV, k⟩ := sc_ball hM χ hm2 hst hP hs hF hW hDo hD hm hR hS (hSD u hu).1 (hSD u hu).2
      refine ⟨V, hV, fun u₁ h1 h1S h H => ?_⟩
      obtain ⟨h', b1, b2⟩ := k u₁ h1 (hSD _ h1S).1 (hSD _ h1S).2 h H
      exact ⟨h', fun u₂ h2 h2S => b1 u₂ h2 (hSD _ h2S).1 (hSD _ h2S).2, b2⟩) un hc hy H
  have hcS : c ∈ S := by simpa using hc hy zero_le_one le_rfl (by norm_num : (1 : ℝ) + 0 = 1)
  exact ⟨h', a1, a2, fun h'' b1 b2 u hu => (GEN.eqon (G := fun u h => SC u h) un (hc.isPathConnected hcS).isConnected.isPreconnected subset_rfl b1 a1 hy (b2.trans a2.symm) u hu).self_of_nhds⟩
end Sec

theorem unitProof_GENI : UNIT_GENI := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p hS L ξ hξ h₀ hh hwall
  have hm : 1 ≤ m := by omega
  -- the good open neighbourhood `D` of `0` in `U`
  have hDn : ∀ᶠ v in 𝓝 (0 : US P), (URg cs v → Gd cs R R' p ξ v) ∧ (v ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ v h₀) ∧
      ∀ (w : W) (u : ∀ c, F13.parabolic cs (P c)), w ∈ F16.parabolic cs {j | j ≠ i} → LINKM.Pts cs w u → (fun c => p c (ac cs w (ξ v))) = gU u v ∧ ξ (gU u v) = ac cs w (ξ v) :=
    (gd_near χ hm L hξ hP).and (hh.and (eventually_all.2 fun w => eventually_all.2 fun u => by
      by_cases h1 : w ∈ F16.parabolic cs {j | j ≠ i}
      · by_cases h2 : LINKM.Pts cs w u
        · exact (equi_near hM χ hm L hξ h1 h2).mono fun v h _ _ => h
        · exact Eventually.of_forall fun v _ h => absurd h h2
      · exact Eventually.of_forall fun v h => absurd h h1))
  obtain ⟨D, hD, hDo, hD0⟩ := eventually_nhds_iff.1 hDn
  have hD1 := fun u hu => (hD u hu).1
  let π := pU cs hP
  have π0 : π 0 = 0 := pU_zero hP
  obtain ⟨O, hOD, hOo, hOc, hO0, hOW⟩ := inv_nbd (cJ cs i) (N := π ⁻¹' D) (π.continuous.continuousAt.preimage_mem_nhds (by rw [π0]; exact hDo.mem_nhds hD0))
  let G : VC (cJ cs i) → (VC (cJ cs i) → ℂ) → Prop := fun x h => Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => h (π.symm v)
  have tr : ∀ {x : VC (cJ cs i)} {h h' : VC (cJ cs i) → ℂ}, h =ᶠ[𝓝 x] h' → (fun v => h (π.symm v)) =ᶠ[𝓝 (π x)] fun v => h' (π.symm v) := fun {x h h'} e => by
    have : Tendsto π.symm (𝓝 (π x)) (𝓝 x) := by have := π.symm.continuous.tendsto (π x); rwa [π.symm_apply_apply] at this
    exact this.eventually e
  have rt : ∀ {x : VC (cJ cs i)} {h h' : VC (cJ cs i) → ℂ}, (fun v => h (π.symm v)) =ᶠ[𝓝 (π x)] (fun v => h' (π.symm v)) → h =ᶠ[𝓝 x] h' := fun {x h h'} e => by
    filter_upwards [(π.continuous.tendsto x).eventually e] with y hy
    simpa only [π.symm_apply_apply] using hy
  have hx : ∀ x ∈ O ∩ Reg (cJ cs i), π x ∈ D ∧ URg cs (π x) := fun x h => ⟨hOD h.1, (regU hP x).1 h.2⟩
  have hwJ : ∀ w : F13.parabolic cs (Jn i), w.1 ∈ F16.parabolic cs {j | j ≠ i} := fun w => w.2
  have hloc : GEN.IsLoc (cJ cs i) O G :=
    { germ := fun x hx' h h' e H => sc_germ hM χ hm2 hst hP hs (tr e) H
      opn := fun x hx' h H => (π.continuous.tendsto x).eventually (sc_opn hM χ hm2 hst hP hs hDo hD1 hR (hx x hx').1 (hx x hx').2 H)
      ball := fun x hx' => by
        obtain ⟨V, hV, k⟩ := sc_ball hM χ hm2 hst hP hs hF hW hDo hD1 hm hR hS (hx x hx').1 (hx x hx').2
        refine ⟨π ⁻¹' V, π.continuous.continuousAt.preimage_mem_nhds hV, fun y hy hy' h H => ?_⟩
        obtain ⟨h', b1, b2⟩ := k (π y) hy (hx y hy').1 (hx y hy').2 _ H
        have e : (fun v => (fun q => h' (π q)) (π.symm v)) = h' := funext fun v => by show h' (π (π.symm v)) = h' v; rw [π.apply_symm_apply]
        refine ⟨fun q => h' (π q), fun q hq hq' => ?_, rt (by rw [e]; exact b2)⟩
        show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π q) fun v => (fun q => h' (π q)) (π.symm v)
        rw [e]; exact b1 (π q) hq (hx q hq').1 (hx q hq').2
      uniq := fun x hx' h h' H H' hf => rt (sc_uniq hM χ hm2 hst hP hs hF hW hDo hD1 hR (hx x hx').1 (hx x hx').2 H H' (by
        refine (π.continuous.tendsto x).frequently (hf.mono fun y hy => tr hy))) }
  have hinv : GEN.IsInv (cJ cs i) O G := fun w x hx' h H => by
    obtain ⟨u, hu⟩ := LINKM.split_ex' hP (hwJ w)
    obtain ⟨k1, k2⟩ := hx x hx'
    have H' : Sc hM χ hm2 hst hP hs κ τ R Φ ξ (gU u (π x)) fun v => h (π.symm v) := by rw [← act_pU hP w hu]; exact H
    have := sc_equi hM χ hm2 hst hP hs hR hS ((LINKM.fix_om hM χ i w.1).2 (hwJ w)) hu (hD1 _ k1 k2).x (hD1 _ k1 k2).an.continuousAt
      (by filter_upwards [hDo.mem_nhds k1] with v hv; exact ((hD v hv).2.2 w.1 u (hwJ w) hu).2) H'
    have e : (fun v => h (π.symm (gU u v))) = fun v => h (w • π.symm v) := funext fun v => by
      congr 1
      rw [π.symm_apply_eq]
      show _ = pU cs hP (w • π.symm v)
      rw [act_pU hP w hu]; show _ = gU u (π (π.symm v)); rw [π.apply_symm_apply]
    show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => h (w • π.symm v)
    rw [← e]; exact this
  have e₀ : (fun v => (fun x => h₀ (π x)) (π.symm v)) = h₀ := funext fun v => by show h₀ (π (π.symm v)) = h₀ v; rw [π.apply_symm_apply]
  have hW' : ∀ j, GEN.IsWall (cJ cs i) O G (fun x => h₀ (π x)) j := fun j => by
    obtain ⟨c, hc⟩ := (hP.cover j.1).1 fun h => j.2 (Finset.mem_singleton.1 h)
    obtain ⟨N, θ, n1, n2, n3, n4, ⟨y₁, m1, m2, m3⟩, y₂, m4, m5, m6⟩ := hwall c ⟨j.1, hc⟩ (π '' O) (by
      rw [← π0]; exact (π.isOpenMap O hOo).mem_nhds ⟨0, hO0, rfl⟩)
    have hπN : ∀ x, π x ∈ N → x ∈ Om (cJ cs i) j ∩ O := fun x hxN => by
      obtain ⟨⟨x', hx', e⟩, k⟩ := n3 hxN
      rw [π.injective e] at hx'
      exact ⟨omU hP c ⟨j.1, hc⟩ x k, hx'⟩
    have eθ : (fun v => (fun x => θ (π x)) (π.symm v)) = θ := funext fun v => by show θ (π (π.symm v)) = θ v; rw [π.apply_symm_apply]
    have hsm : ∀ x, π ((cJ cs i).simple j • x) = sU cs c ⟨j.1, hc⟩ (π x) := fun x => smul_simple hP c ⟨j.1, hc⟩ x
    refine ⟨π ⁻¹' N, fun x => θ (π x), n1.preimage π.continuous, ?_, hπN, fun x hx => ?_, ⟨π.symm y₁, ?_, ?_, rt ?_⟩, π.symm y₂, ?_, ?_, rt ?_⟩
    · rw [← π.image_symm]; exact n2.image _ π.symm.continuous.continuousOn
    · show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => (fun x => θ (π x)) (π.symm v)
      rw [eθ]; exact n4 _ hx
    · show π (π.symm y₁) ∈ N; rw [π.apply_symm_apply]; exact m1
    · refine (ctU hP _).2 ?_; show π (π.symm y₁) ∈ _; rw [π.apply_symm_apply]; exact m2
    · rw [π.apply_symm_apply, eθ, e₀]; exact m3
    · show π (π.symm y₂) ∈ N; rw [π.apply_symm_apply]; exact m4
    · refine (ctU hP _).2 ?_; show π _ ∈ _; rw [hsm, π.apply_symm_apply]; exact m5
    · rw [π.apply_symm_apply, eθ]
      refine m6.trans (Eventually.of_forall fun v => ?_)
      show h₀ _ = h₀ (π ((cJ cs i).simple j • π.symm v)); rw [hsm, π.apply_symm_apply]
  obtain ⟨H, H1, H2, H3, -⟩ := GEN.unitProof_GEN _ _ ℂ _ (cJ cs i) O G hloc hinv hOo hOc hOW (fun x => h₀ (π x)) (fun x hx' => by
    show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => (fun x => h₀ (π x)) (π.symm v)
    rw [e₀]; exact (hD _ (hOD hx'.2)).2.1 ((ctU hP x).1 hx'.1)) hW'
  have hOU : ∀ᶠ v in 𝓝 (0 : US P), π.symm v ∈ O := by
    refine π.symm.continuous.continuousAt.eventually (hOo.mem_nhds ?_)
    rw [show π.symm 0 = 0 from (π.symm_apply_eq).2 π0.symm]; exact hO0
  refine ⟨fun v => H (π.symm v), ⟨?_, fun w hw => ?_⟩, ?_⟩
  · filter_upwards [hOU] with v hv hvr
    have hr : π.symm v ∈ Reg (cJ cs i) := (regU hP _).2 (by show URg cs (π (π.symm v)); rw [π.apply_symm_apply]; exact hvr)
    have k : Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π (π.symm v)) fun v => H (π.symm v) := H1 _ ⟨hv, hr⟩
    rw [π.apply_symm_apply] at k
    exact ⟨k.1.self_of_nhds, k.2⟩
  · have hw' : w ∈ F16.parabolic cs {j | j ≠ i} := (SEQU.stab hM χ L.mir w).1 (by rw [← SEQU.ac_eq]; exact hw)
    obtain ⟨u, hu⟩ := LINKM.split_ex' hP hw'
    filter_upwards [hOU, hDo.mem_nhds hD0] with v hv hvD hvr
    have hr : π.symm v ∈ Reg (cJ cs i) := (regU hP _).2 (by show URg cs (π (π.symm v)); rw [π.apply_symm_apply]; exact hvr)
    rw [((hD v hvD).2.2 w u hw' hu).1, ← H3 ⟨w, hw'⟩ _ ⟨hv, hr⟩]
    congr 1
    rw [π.symm_apply_eq]
    show _ = pU cs hP ((⟨w, hw'⟩ : F13.parabolic cs (Jn i)) • π.symm v)
    rw [act_pU hP ⟨w, hw'⟩ hu]; show _ = gU u (π (π.symm v)); rw [π.apply_symm_apply]
  · filter_upwards [hOU] with v hv hvT
    have := H2 (π.symm v) ⟨(ctU hP _).2 (by show π (π.symm v) ∈ _; rw [π.apply_symm_apply]; exact hvT), hv⟩
    rw [this, π.apply_symm_apply]
end REGKSEAM
end Part5
end K1
