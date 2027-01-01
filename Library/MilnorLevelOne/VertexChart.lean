/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.RegularCone
public import Library.MilnorLevelOne.VertexParts

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 4000000

section PartV45
open Topology Filter

namespace VTX
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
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
open _root_.ORTHM (IsFramem)
open _root_.HREALM (IsRealFormm)
open _root_.SOLM (IsSolm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.PERC (Joint)
open K1.FANVM (lnk)
open _root_.FANVM (tA)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Aux
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
end Aux

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hF : FACETS cs χ st m i P s' κ τ)

include hP hs hF in
theorem star_ne (g : W) : ∃ A ∈ (MP hM χ hm2 hst).F, vt χ st m i g ∈ A := by
  classical
  obtain ⟨F, hFF⟩ : ∃ F : ∀ c, Set (Vx (P c)), ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m := by
    have : ∀ c, ∃ F, F ∈ Fcs (pchi χ (P c)) (s' c) m := fun c => by
      obtain ⟨A, B', h⟩ := (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).at_ex 0
      exact ⟨_, (mem_Fs (hP.irr c) (pchi χ (P c)) (by omega) (hs c)).1 ((MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).lkF h.1).1⟩
    choose F hF' using this; exact ⟨F, hF'⟩
  obtain ⟨h1, h2⟩ := (hF g).1.mapsTo hFF
  obtain ⟨A, hA⟩ := FANVM.fin_of hM χ hst h1 (by omega)
  exact ⟨A, (mem_Fs hM χ (by omega) hst).2 (hA ▸ h1), by rw [← Finset.mem_coe, hA]; exact h2⟩

include hM hst hm2 hP hs hF in
/-- the stabilizer of the ray point -/
theorem stab_iff (g : W) : g • e0 cs χ st m i = e0 cs χ st m i ↔ g ∈ F16.parabolic cs {j | j ≠ i} := by
  obtain ⟨A, hA, hv⟩ := star_ne hM χ hm2 hst hP hs hF 1
  have hV := fcs_vtx χ ((mem_Fs hM χ (by omega) hst).1 hA) hv
  have h1 : g • e0 cs χ st m i = e0 cs χ st m i ↔ FUSSRAY.wL cs g (VIII11M.rv χ m false (vt χ st m i 1)) = VIII11M.rv χ m false (vt χ st m i 1) := by
    unfold e0; rw [COVERM.sm_TV]; exact (toVC cs).injective.eq_iff
  have h2 : Wa cs g (vt χ st m i 1) = vt χ st m i 1 ↔ g ∈ F16.parabolic cs {j | j ≠ i} := by
    rw [← LINKM.fix_om hM χ i g]
    unfold vt
    rw [Wa_fix hM χ hst, map_one]; rfl
  rw [h1, ← h2]
  constructor
  · intro h
    refine (fix_iff' hM χ hm2 hst g _).1 h _ (Or.inl ?_)
    have := ray_one (P := MP hM χ hm2 hst) hA hv
    exact fun e => one_ne_zero (this.symm.trans e)
  · intro h; rw [W_rv χ g false hV, h]
end Main

theorem unitProof_FEQ : UNIT_FEQ := by
  intro B W _ _ M _ _ cs hM χ m hm2 st hst i r P hP s' hs κ τ hF hW g
  refine ⟨stab_iff hM χ hm2 hst hP hs hF g, fun hg u hu e he => ?_⟩
  have hfix := (LINKM.fix_om hM χ i g).2 hg
  have e1 : (1 : W) * g * 1⁻¹ = g := by group
  obtain ⟨k1, k2⟩ := FANVM.pz_n hM χ hm2 hst hP hs hF hW hfix hu 1 he
  rw [e1] at k1 k2
  have hge : 0 < psiV χ st m ((toVC cs).symm (g • e)) (vt χ st m i 1) := by rw [sm_symm, k1]; exact he
  refine ⟨hge, fun c => ?_, fun A A' A1 A1' h h1 => ?_⟩
  · rw [sm_symm, k2 c, ← COVERM.sm_TV]
  · obtain ⟨y, s, -, hy, -⟩ := FANVM.fibre hM χ hm2 hst hP hs hF hW 1
    have q1 := (hy _ he).2 A A' h
    have q2 := (hy _ hge).2 A1 A1' h1
    have q3 := FANVM.y_n hM χ hm2 hst hP hs hF hW hfix hu 1 (y := y) (fun z hz => (hy z hz).2) he
    rw [e1, ← sm_symm] at q3
    unfold tt
    rw [q1, q2, q3]; ring

theorem unitProof_DATM : UNIT_DATM := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm2 st hst i r P hP s' hs κ τ EE F
  let PP := MP hM χ hm2 hst
  let Q := fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
  let e : EE ≃ₗ[ℝ] ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := LinearEquiv.piCongrRight fun c => ((Finsupp.linearEquivFunOnFinite ℝ ℝ (P c)).prodCongr (Finsupp.linearEquivFunOnFinite ℝ ℝ (P c))).symm
  have he : ∀ q c, e q c = F q c := fun q c => rfl
  let Rg : ∀ c, Set ((P c →₀ ℝ) × (P c →₀ ℝ)) := fun c => {z | toVC (pcs cs (P c)) z ∈ Reg (pcs cs (P c))}
  have hcone : FANDAT.Cone Q Rg := fun c z z' h1 h2 h => by
    have k : ∀ z, z ∈ Rg c ↔ ¬ OnMir (pcs cs (P c)) z := fun z => (COVERM.reg_off (hP.irr c) (pchi χ (P c)) hm2 (hs c) z).trans (GLUEM.off_iff (hP.irr c) (pchi χ (P c)) hm2 (hs c) z)
    rw [k] at h ⊢
    rwa [← FANDAT.unitProof_REGCONE (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) m hm2 (s' c) (hs c) z z' h1 h2]
  have hec : ∀ c, Continuous fun q : EE => e q c := fun c => (LinearMap.continuous_of_finiteDimensional ((LinearMap.proj c).comp e.toLinearMap))
  obtain ⟨d1, d2, d3, -⟩ := FANDAT.unitProof_FANDAT Q e Rg (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 a).comp (hec c)) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 a).comp (hec c)) hcone
  -- `t_A` in the coordinates
  have ht : ∀ A q, tt hM χ hm2 hst hP hs κ τ A (F q) = ∑ c, ∑ b : (Q c).V, PP.g A (vt χ st m i 1) (ph cs i κ τ 1 c b) * FANDAT.co Q e q ⟨c, true, b⟩ := fun A q => by
    unfold tt tA
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (Finset.sum_coe_sort (Q c).V fun b => PP.g A (vt χ st m i 1) (ph cs i κ τ 1 c b) * (Q c).phi (F q c) b).symm
  have hR : FANDAT.RR e Rg = {q : EE | ∀ c, (q c : VC (pcs cs (P c))) ∈ Reg (pcs cs (P c))} := by
    ext q
    refine forall_congr' fun c => ?_
    exact iff_of_eq (congrArg (· ∈ Reg (pcs cs (P c))) (LinearEquiv.apply_symm_apply (toVC (pcs cs (P c))) (show VC (pcs cs (P c)) from q c)))
  refine ⟨FANDAT.Ix Q, inferInstance, FANDAT.ray Q e, FANDAT.co Q e, hR ▸ d1, fun A q l hl s h0 h1 => ⟨?_, fun _ => ?_⟩, fun A q l hl => ⟨?_, fun _ => ?_⟩⟩
  · have e1 : q - s • FANDAT.ray Q e l = q + (-s) • FANDAT.ray Q e l := by rw [neg_smul, sub_eq_add_neg]
    obtain ⟨a1, -, a3, -⟩ := d3 q l (-s) hl (by linarith)
    have hl' : 0 < FANDAT.co Q e (q + (-s) • FANDAT.ray Q e l) l := by rw [a1 l, ite_eq_left rfl]; linarith
    obtain ⟨-, -, b3, -⟩ := d3 _ l s hl' (by linarith)
    have e2 : q + (-s) • FANDAT.ray Q e l + s • FANDAT.ray Q e l = q := by rw [neg_smul]; abel
    rw [e2] at b3
    rw [e1]
    exact ⟨fun h c => by obtain ⟨B', hB⟩ := h c; exact ⟨B', b3 c _ _ hB⟩, fun h c => by obtain ⟨B', hB⟩ := h c; exact ⟨B', a3 c _ _ hB⟩⟩
  · have e1 : q - s • FANDAT.ray Q e l = q + (-s) • FANDAT.ray Q e l := by rw [neg_smul, sub_eq_add_neg]
    obtain ⟨a1, -⟩ := d3 q l (-s) hl (by linarith)
    rw [ht, ht, ht, e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [a1, (FANDAT.co_ray (P := Q) (e := e) l).1]; split_ifs <;> ring
  · have e1 : ∀ (l : ℝ) q c, F (l • q) c = l • F q c := fun l q c => by rw [← he, ← he, map_smul]; rfl
    have key : ∀ (l : ℝ) q, 0 ≤ l → AtL χ hm2 hP hs κ τ A (F q) → AtL χ hm2 hP hs κ τ A (F (l • q)) := fun l q h0 h c => by
      obtain ⟨B', hB⟩ := h c; exact ⟨B', by rw [e1]; exact (FANVM.at_smul hB h0).2.2⟩
    refine ⟨fun h => ?_, key l q hl.le⟩
    have := key l⁻¹ _ (inv_pos.2 hl).le h
    rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at this
  · rw [ht, ht, d2 q l hl.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- **DATM for the rays and coordinates of FANDAT BY NAME** (`FANDAT.ray`, `FANDAT.co` with `e = eE P`), for steps of both signs: the facets stay, and `t_A` is linear along the ray -/
theorem tt_ray {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B} (hst : IsSt cs χ st)
    {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c} (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (q : ∀ c, (P c → ℝ) × (P c → ℝ)) (l : FANDAT.Ix (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (hl : 0 < FANDAT.co (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (eE P) q l)
    (s : ℝ) (h1 : -FANDAT.co (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (eE P) q l < s) :
    (AtL χ hm2 hP hs κ τ A (eE P (q + s • FANDAT.ray (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (eE P) l)) ↔ AtL χ hm2 hP hs κ τ A (eE P q)) ∧
      tt hM χ hm2 hst hP hs κ τ A (eE P (q + s • FANDAT.ray (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (eE P) l)) =
        tt hM χ hm2 hst hP hs κ τ A (eE P q) + s * tt hM χ hm2 hst hP hs κ τ A (eE P (FANDAT.ray (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (eE P) l)) := by
  classical
  let PP := MP hM χ hm2 hst
  let Q := fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
  let e := eE P
  have hcone : FANDAT.Cone Q fun _ => Set.univ := fun c z z' _ _ _ => trivial
  have hec : ∀ c, Continuous fun q : (∀ c, (P c → ℝ) × (P c → ℝ)) => e q c := fun c => (LinearMap.continuous_of_finiteDimensional ((LinearMap.proj c).comp e.toLinearMap))
  obtain ⟨d1, d2, d3, -⟩ := FANDAT.unitProof_FANDAT Q e (fun _ => Set.univ) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 a).comp (hec c)) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 a).comp (hec c)) hcone
  have ht : ∀ A q, tt hM χ hm2 hst hP hs κ τ A (e q) = ∑ c, ∑ b : (Q c).V, PP.g A (vt χ st m i 1) (ph cs i κ τ 1 c b) * FANDAT.co Q e q ⟨c, true, b⟩ := fun A q => by
    unfold tt tA
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (Finset.sum_coe_sort (Q c).V fun b => PP.g A (vt χ st m i 1) (ph cs i κ τ 1 c b) * (Q c).phi (e q c) b).symm
  obtain ⟨a1, -, a3, -⟩ := d3 q l s hl h1
  constructor
  · have hl' : 0 < FANDAT.co Q e (q + s • FANDAT.ray Q e l) l := by rw [a1 l, ite_eq_left rfl]; linarith
    obtain ⟨-, -, b3, -⟩ := d3 _ l (-s) hl' (by rw [a1 l, ite_eq_left rfl]; linarith)
    have e2 : q + s • FANDAT.ray Q e l + (-s) • FANDAT.ray Q e l = q := by rw [neg_smul]; abel
    rw [e2] at b3
    exact ⟨fun h c => by obtain ⟨B', hB⟩ := h c; exact ⟨B', b3 c _ _ hB⟩, fun h c => by obtain ⟨B', hB⟩ := h c; exact ⟨B', a3 c _ _ hB⟩⟩
  · show tt hM χ hm2 hst hP hs κ τ A (e (q + s • FANDAT.ray Q e l)) = tt hM χ hm2 hst hP hs κ τ A (e q) + s * tt hM χ hm2 hst hP hs κ τ A (e (FANDAT.ray Q e l))
    rw [ht, ht, ht, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [a1, (FANDAT.co_ray (P := Q) (e := e) l).1]; split_ifs <;> ring
end VTX
end PartV45

section PartW1

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V at_of_lnk co_iff fibre flat_all flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n pz_ray reg_fan tA_n wallF_lk wall_mem y_n
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open K1.STARM
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.TUBE (WallF Vx)
open _root_.LINKM (Star ph FACETS)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.ORTHM (IsFramem)
open _root_.HREALM (IsRealFormm)
open _root_.SOLM (IsSolm)
open _root_.COVERM (TV TV_ap)
open _root_.ODDEND (real_sum)
attribute [local instance] FUSSLINK.setFin

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hM hst hF hW in
theorem flat_all (hR : IsRealFormm cs χ m R) (g : W) {Θ : VC cs → VC cs} {e : VC cs} (hc : ContinuousAt Θ e) (h : Θ e ∈ Reg cs) (he : e ∈ Reg cs) (hu : 0 < psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i g))
    {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {Pc : ∀ c, VC cs → VC (pcs cs (P c))}
    (h1 : ∀ c, ∀ᶠ e' in 𝓝 e, Φ c (Pc c (Θ e')) = toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e')))
    (h3 : ∀ c C y f A x, Fct (pchi χ (P c)) (s' c) m C y f A → Enu (pchi χ (P c)) (s' c) m C x → (∃ w, FlatCo (pcs cs (P c)) (pchi χ (P c)) (s' c) m C y A x (Φ c (Pc c (Θ e))) w) →
      ∃ G : (P c → ℂ) → P c → ℂ, (∀ᶠ e' in 𝓝 (Pc c (Θ e)), ∀ w, FlatCo (pcs cs (P c)) (pchi χ (P c)) (s' c) m C y A x (Φ c e') w → w = G (vc (pcs cs (P c)) e')) ∧
        ∀ i, ∃ ψ ∈ R ⟨Θ e, h⟩, ∀ᶠ z in 𝓝 (Θ e), ψ (vc cs z) = G (vc (pcs cs (P c)) (Pc c z)) i)
    (h4 : ∀ A A' : Finset Cl, (PP).At ((toVC cs).symm e) A A' → ∃ φ ∈ R ⟨Θ e, h⟩, ∀ᶠ e' in 𝓝 e, ∀ A'', (PP).At ((toVC cs).symm e') A A'' → (PP).QA A ((toVC cs).symm e') (LINKM.vt χ st m i g) = φ (vc cs (Θ e'))) :
    ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x e w) →
      ∃ G, IsFramem cs χ m G ⟨Θ e, h⟩ ∧ (∀ i, (fun z => G z i) ∈ R ⟨Θ e, h⟩) ∧ ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w = G (vc cs (Θ e')) := by
  classical
  intro C y f A x hA hx hw
  have hm : 1 ≤ m := by omega
  obtain ⟨A, rfl⟩ : ∃ A' : Finset Cl, (A' : Set Cl) = A := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  have hsy : Continuous fun e : VC cs => (toVC cs).symm e := (TV cs).symm.continuous
  set u := LINKM.vt χ st m i g with hudef
  set z₀ := (toVC cs).symm e with hz₀
  obtain ⟨w₀, hw₀⟩ := id hw
  obtain ⟨⟨A₁, hat⟩, -⟩ := (co_iff hM χ hm2 hst hA hx e w₀).1 hw₀
  have huA : u ∈ A := by by_contra hn; exact absurd (hat.2.1 u hn) hu.ne'
  have hAF := ((PP).lkF hat.1).1
  have hl := lst_vt χ hM hst hA hx
  have hU : ∀ᶠ e' in 𝓝 e, 0 < psiV χ st m ((toVC cs).symm e') u := (((c1 u).comp hsy).tendsto e).eventually (lt_mem_nhds hu)
  -- the coordinates at the vertices that are not `u`
  have oth : ∀ k, vt χ st m x y k ≠ u → ∃ φ ∈ R ⟨Θ e, h⟩, ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y (A : Set Cl) x e' w → w k = φ (vc cs (Θ e')) := fun k hk => by
    obtain ⟨c, x', hx', ek⟩ := lnk_sur hM χ hm2 hst hP hs hF hAF huA (hl.mem k) hk
    have hA'F := (lnk_ok hM χ hm2 hst hP hs hF hW g c).fac A hAF huA
    obtain ⟨C', y', f', hA'⟩ := fcs_ex (hP.irr c) (pchi χ (P c)) hm (hs c) ((mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).1 hA'F)
    obtain ⟨xl, hxl⟩ := enu_ex (hP.irr c) (pchi χ (P c)) hm (hs c) hA'.clu
    have hl' := lst_vt (pchi χ (P c)) (hP.irr c) (hs c) hA' hxl
    obtain ⟨j, hj⟩ := (hl'.2 x').1 hx'
    have cof : ∀ e', 0 < psiV χ st m ((toVC cs).symm e') u → ∀ w, FlatCo cs χ st m C y (A : Set Cl) x e' w →
        ∃ w', FlatCo (pcs cs (P c)) (pchi χ (P c)) (s' c) m C' y' (lnk χ hm2 hP hs i κ τ g c A : Set (Vx (P c))) xl (toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e'))) w' ∧ w' j = w k := fun e' hu' w hw' => by
      obtain ⟨⟨A₂, hat'⟩, hwi⟩ := (co_iff hM χ hm2 hst hA hx e' w).1 hw'
      obtain ⟨-, b1, b2⟩ := pz_at hM χ hm2 hst hP hs hF hW g c hu' hat'
      refine ⟨_, (co_iff (hP.irr c) (pchi χ (P c)) hm2 (hs c) hA' hxl _ _).2 ⟨by rw [LinearEquiv.symm_apply_apply]; exact b1, fun _ => rfl⟩, ?_⟩
      show (QQ c).QA _ _ (vt (pchi χ (P c)) (s' c) m xl y' j) = _
      rw [LinearEquiv.symm_apply_apply, hj, b2 x' hx', ek, hwi k]
    have e1 := (h1 c).self_of_nhds
    obtain ⟨G, G1, G2⟩ := h3 c C' y' f' _ xl hA' hxl (by rw [e1]; obtain ⟨w', hw', -⟩ := cof e hu w₀ hw₀; exact ⟨w', hw'⟩)
    obtain ⟨ψ, hψ, hψ2⟩ := G2 j
    refine ⟨ψ, hψ, ?_⟩
    -- `P_c (Θ e')` tends to `P_c (Θ e)`
    have ht : Tendsto (fun e' => Pc c (Θ e')) (𝓝 e) (𝓝 (Pc c (Θ e))) := by
      have hUo : IsOpen {z | 0 < psiV χ st m z u} := isOpen_lt continuous_const (c1 u)
      have k1 : ContinuousAt (fun e' => TV (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e'))) e :=
        (TV (pcs cs (P c))).continuous.continuousAt.comp (((pz_cont hM χ hm2 hst hP hs hF hW g c).continuousAt (hUo.mem_nhds hu)).comp (f := fun e' : VC cs => (toVC cs).symm e') hsy.continuousAt)
      have k2 : Tendsto (fun e' => (Φ c).symm (toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e')))) (𝓝 e) (𝓝 ((Φ c).symm (toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c z₀)))) := ((Φ c).symm.continuous.tendsto _).comp k1
      rw [← e1, Homeomorph.symm_apply_apply] at k2
      exact k2.congr' ((h1 c).mono fun e' h' => by rw [← h', Homeomorph.symm_apply_apply])
    filter_upwards [hU, h1 c, ht.eventually G1, hc.eventually hψ2] with e' a1 a2 a3 a4 w hw'
    obtain ⟨w', b1, b2⟩ := cof e' a1 w hw'
    rw [a4, ← b2, a3 w' (by rw [a2]; exact b1)]
  -- the coordinate at `u`
  refine flat_of_coord hM χ hm2 hst hR hc h hA hx hw fun k => ?_
  by_cases hk : vt χ st m x y k = u
  swap
  · exact oth k hk
  obtain ⟨φ, hφ, hφ2⟩ := h4 A A₁ hat
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφ2] with e' a1 w hw'
  obtain ⟨⟨A₂, hat'⟩, hwi⟩ := (co_iff hM χ hm2 hst hA hx e' w).1 hw'
  rw [← a1 A₂ hat', ← hk, hwi k]

include hM hst hF hW in
/-- the ray point of `g v_i`: the base point is `0` -/
theorem pz_ray (g : W) {A : Finset Cl} (hA : A ∈ (PP).F) (hv : LINKM.vt χ st m i g ∈ A) (c : Fin r) : pz hM χ hm2 hst hP hs hF hW g c ((PP).r1 (LINKM.vt χ st m i g)) = 0 := by
  classical
  obtain ⟨r1, r2⟩ := FANDAT.ray1 (P := PP) (PM.sub_V hA hv)
  have hat : (PP).At ((PP).r1 (LINKM.vt χ st m i g)) A A := ⟨(PP).self hA, fun a ha => by rw [r1]; exact ite_eq_right fun e : a = _ => ha (e ▸ hv), fun a _ => by rw [r2]⟩
  have h0 : 0 < (PP).psi ((PP).r1 (LINKM.vt χ st m i g)) (LINKM.vt χ st m i g) := by rw [r1]; simp
  refine (((ptm hM χ hm2 hst hP hs hF hW g).rl c _ h0 A A hat).2.2 0 ⟨⟨_, (QQ c).self ((lnk_ok hM χ hm2 hst hP hs hF hW g c).fac A hA hv), fun a _ => (zero_co (QQ c) a).1, fun a _ => (zero_co (QQ c) a).2⟩, fun x hx => ?_⟩).symm
  have hne := ((lnk_ok hM χ hm2 hst hP hs hF hW g c).mem A hA hv x hx).2
  refine ⟨by rw [(zero_co (QQ c) x).1, r1]; exact (ite_eq_right hne).symm, ?_⟩
  unfold PM.im
  rw [Finset.sum_eq_zero fun b _ => by rw [(zero_co (QQ c) b).2, mul_zero], Finset.sum_eq_zero fun b _ => by rw [r2, mul_zero]]

include hF hW in
/-- a facet of the star of `g v_i` whose images belong to the base points of `z` is at `z` -/
theorem at_of_lnk (g : W) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i g)) {A : Finset Cl} (hA : A ∈ (PP).F) (hv : LINKM.vt χ st m i g ∈ A)
    (h : ∀ c, ∃ B', (QQ c).At (pz hM χ hm2 hst hP hs hF hW g c z) (lnk χ hm2 hP hs i κ τ g c A) B') : ∃ A', (PP).At z A A' := by
  classical
  have L := lnkF_ok hM χ hm2 hst hP hs hF hW g
  have hp := ptm hM χ hm2 hst hP hs hF hW g
  obtain ⟨A0, B0, h0⟩ := (PP).at_ex z
  have hv0 := (pz_at hM χ hm2 hst hP hs hF hW g · hz h0)
  have hv0' : LINKM.vt χ st m i g ∈ A0 := by by_contra hn; exact hz.ne' (h0.2.1 _ hn)
  obtain ⟨A₂, a1, a2, a3, a4⟩ := L.move ((PP).lkF h0.1).1 hv0' (fun c => pz hM χ hm2 hst hP hs hF hW g c z) (fun c => lnk χ hm2 hP hs i κ τ g c A) (fun c => (hv0 c).2.1) h
  obtain rfl := L.ext a1 a2 hA hv a3
  exact a4 z B0 hz h0 fun c => (hp.rl c z hz A0 B0 h0).2.1

include hF hW in
/-- **REGULAR POINTS**: `e` in the star of `g v_i` is regular if and only if all its base points are -/
theorem reg_fan (g : W) {e : VC cs} (he : 0 < psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i g)) :
    e ∈ Reg cs ↔ ∀ c, toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e)) ∈ Reg (pcs cs (P c)) := by
  classical
  have sm : ∀ (w : W) (e : VC cs), (toVC cs).symm (w • e) = FUSSRAY.wL cs w ((toVC cs).symm e) := fun w e => by
    have := COVERM.sm_TV (cs := cs) w ((toVC cs).symm e)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, LinearEquiv.symm_apply_apply]
  -- an element that fixes `g v_i` and all base points fixes the point
  have key : ∀ (w : W) (u : ∀ c, F13.parabolic cs (P c)), ρ cs w (TWM.fundW M i) = TWM.fundW M i → LINKM.Pts cs w u → ∀ e : VC cs, 0 < psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i g) →
      ((g * w * g⁻¹) • e = e ↔ ∀ c, u c • toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e)) = toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e))) := fun w u hfix hu e he => by
    obtain ⟨k1, k2⟩ := pz_n hM χ hm2 hst hP hs hF hW hfix hu g he
    constructor
    · intro h c
      rw [COVERM.sm_TV, ← k2 c, ← sm, h]
    · intro h
      obtain ⟨y, s, -, hy, -, -, -, hs3⟩ := fibre hM χ hm2 hst hP hs hF hW g
      have q3 := y_n hM χ hm2 hst hP hs hF hW hfix hu g (y := y) (fun z hz => (hy z hz).2) he
      have e1 := hs3 _ he
      have e2 := hs3 (FUSSRAY.wL cs (g * w * g⁻¹) ((toVC cs).symm e)) (by rw [k1]; exact he)
      have e3 : (fun c => pz hM χ hm2 hst hP hs hF hW g c (FUSSRAY.wL cs (g * w * g⁻¹) ((toVC cs).symm e))) = fun c => pz hM χ hm2 hst hP hs hF hW g c ((toVC cs).symm e) := funext fun c => by
        have := h c; rw [COVERM.sm_TV, ← k2 c] at this; exact (toVC _).injective this
      rw [q3, e3, e1] at e2
      apply (toVC cs).symm.injective; rw [sm, ← e2]
  have hrf : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (t : W'), cs'.IsReflection t → t ≠ 1 := fun cs' t ht h => by
    have := ht.odd_length; rw [h, cs'.length_one] at this; exact absurd this (by decide)
  have psi_open : IsOpen {e : VC cs | 0 < psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i g)} :=
    isOpen_lt continuous_const (((crd_all hM χ hm2 hst).1 _).comp (COVERM.TV cs).symm.continuous)
  constructor
  · intro h c t ht hfx
    obtain ⟨w, hw, hu⟩ := FUSSLINK.glue_ex hP (cs := cs) (Function.update (fun d => (1 : F13.parabolic cs (P d))) c t)
    have hw' : ρ cs w (TWM.fundW M i) = TWM.fundW M i := (LINKM.fix_om hM χ i w).2 (by rwa [show {j : B | j ∉ ({i} : Finset B)} = {j | j ≠ i} by ext j; simp] at hw)
    have h1 := (key w _ hw' hu e he).2 fun d => by
      by_cases hd : d = c
      · subst hd; rw [Function.update_self]; exact hfx
      · rw [Function.update_of_ne hd, one_smul]
    have h2 : g * w * g⁻¹ = 1 := LIFTM.reg_free hM χ (e := ⟨e, h⟩) (Subtype.ext h1)
    have h3 : w = 1 := by have := congrArg (fun x => g⁻¹ * x * g) h2; simpa [mul_assoc] using this
    refine hrf _ t ht ?_
    obtain ⟨e₀, he0⟩ := (EXTENDM.reg_dense (cs := pcs cs (P c)) (hP.irr c) (pchi χ (P c))).nonempty
    refine LIFTM.reg_free (hP.irr c) (pchi χ (P c)) (e := ⟨e₀, he0⟩) (Subtype.ext ?_)
    show t • e₀ = e₀
    have h4 : ∀ x, ρ (pcs cs (P c)) t x = x := fun x => by
      have := hu c x; rw [h3, map_one, Function.update_self] at this
      exact (FUSSLINK.em_inj (P c) this).symm
    have := COVERM.sm_TV (cs := pcs cs (P c)) t ((toVC _).symm e₀)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this]
    have h5 : FUSSRAY.wL (pcs cs (P c)) t ((toVC _).symm e₀) = (toVC _).symm e₀ := Prod.ext (h4 _) (h4 _)
    rw [h5, LinearEquiv.apply_symm_apply]
  · intro h t ht hfx
    have h1 : Wa cs t (LINKM.vt χ st m i g) = LINKM.vt χ st m i g := (fix_iff' hM χ hm2 hst t _).1 (by rw [← sm, hfx]) _ (Or.inl he.ne')
    have h2 : ρ cs (g⁻¹ * t * g) (TWM.fundW M i) = TWM.fundW M i := by
      unfold LINKM.vt at h1
      have := (Wa_fix hM χ hst).1 h1
      rw [← rho_mul] at this
      rw [mul_assoc, rho_mul, this, ← rho_mul, inv_mul_cancel, map_one]; rfl
    have h3 := (LINKM.fix_om hM χ i _).1 h2
    obtain ⟨u, hu⟩ := FUSSLINK.split_ex hP (cs := cs) (v := g⁻¹ * t * g) (by rwa [show {j : B | j ∉ ({i} : Finset B)} = {j | j ≠ i} by ext j; simp])
    have e1 : g * (g⁻¹ * t * g) * g⁻¹ = t := by group
    have h4 := (key _ u h2 hu e he).1 (by rw [e1]; exact hfx)
    have h5 : ∀ c, u c = 1 := fun c => LIFTM.reg_free (hP.irr c) (pchi χ (P c)) (e := ⟨_, h c⟩) (Subtype.ext (h4 c))
    -- so `t` fixes a regular point
    obtain ⟨e₁, he1, he1'⟩ := (EXTENDM.reg_dense (cs := cs) hM χ).inter_open_nonempty _ psi_open ⟨e, he⟩
    have h6 := (key _ u h2 hu e₁ he1).2 fun c => by rw [h5 c, one_smul]
    rw [e1] at h6
    exact he1' t ht h6
end Conc
end FANVM
end
end PartW1

section PartW2
open Topology Filter

namespace VTX
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Loc
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h ub
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.CLSOL (RR)
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Top
end Top

section Sys
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {i : B} {r : ℕ} {P : Fin r → Set B}
end Sys
end VTX
end PartW2

section PartW3
open Topology Filter

namespace VTX
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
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
open _root_.ORTHM (IsFramem)
open _root_.HREALM (IsRealFormm)
open _root_.SOLM (IsSolm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.PERC (Joint)
open K1.FANVM (lnk pz)
open _root_.FANVM (tA)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **TAUK: THE FIBRE COORDINATE WITH ONE NUMBER `K`.** `T` is `0` on the section, invariant, `(p, T)` is a chart at `z`, and for each facet germ `g = k + i t_A` of `RegK`: `g = K T + g ∘ ξ ∘ p` near `ξ(u)`, and the right side is in the real form along the whole fibre in `O` -/
def UNIT_TAUK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)), IsRealFormm cs χ m R →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p →
    ∀ ξ, IsSec cs z p ξ → ∀ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k → (∃ N ∈ 𝓝 (0 : US P), ∃ k' : US P → ℂ, ContinuousOn k' N ∧ (∀ u ∈ N, URg cs u → k' u = k u) ∧ k' 0 = 1) →
    ∃ (T : (B → ℂ) → ℂ) (K : ℂ), K ≠ 0 ∧ (∀ᶠ u in 𝓝 (0 : US P), T (ξ u) = 0) ∧ (∃ L : (B → ℂ) ≃L[ℂ] US P × ℂ, HasStrictFDerivAt (fun x => ((fun c => p c x : US P), T x)) (L : (B → ℂ) →L[ℂ] US P × ℂ) z) ∧
      (∀ g : W, ac cs g z = z → ∀ᶠ x in 𝓝 z, T (ac cs g x) = T x) ∧
      ∃ O ∈ 𝓝 z, ∀ᶠ u in 𝓝 (0 : US P), URg cs u → ∀ x : Reg cs, vc cs x.1 = ξ u → ∀ A ∈ (MP hM χ hm2 hst).F, vt χ st m i 1 ∈ A → AtL χ hm2 hP hs κ τ A (fp cs Φ u) → ∀ g ∈ R x,
        (∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → k u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g (ξ u')) →
          (∀ᶠ y in 𝓝 (ξ u), g y = K * T y + g (ξ fun c => p c y)) ∧ ∀ y ∈ O, (fun c => p c y) = u → ∀ e' : Reg cs, vc cs e'.1 = y → (fun y => K * T y + g (ξ fun c => p c y)) ∈ R e'

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

/-- the point of `U` below a point of the star of `v_i` -/
noncomputable def ub (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (e : VC cs) : US P := fun c => vc (pcs cs (P c)) ((Φ c).symm (toVC (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e))))

theorem fp_ub (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (e : VC cs) : fp cs Φ (ub hM χ hm2 hst hP hs hF hW Φ e) = fun c => pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e) := funext fun c => by
  unfold fp ub; rw [symm_vc, Homeomorph.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- **THE FAN SIDE AS A CHART**: `e ↦ (u(e), y(e))` from the open star `{ψ_v > 0}` onto `U × {Re > 0}` -/
theorem fan_chart (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) : ∃ (y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) (α : OpenPartialHomeomorph (VC cs) (US P × ℂ)),
    α.source = {e | 0 < psiV χ st m ((toVC cs).symm e) (vt χ st m i 1)} ∧ (∀ e, α e = (ub hM χ hm2 hst hP hs hF hW Φ e, y ((toVC cs).symm e))) ∧
    ∀ z, 0 < psiV χ st m z (vt χ st m i 1) → (y z).re = psiV χ st m z (vt χ st m i 1) ∧
      ∀ A A', (PP).At z A A' → (PP).QA A z (vt χ st m i 1) = y z + Complex.I * tt hM χ hm2 hst hP hs κ τ A fun c => pz hM χ hm2 hst hP hs hF hW 1 c z := by
  obtain ⟨y, s, y1, y2, -, s1, s2, s3⟩ := FANVM.fibre hM χ hm2 hst hP hs hF hW 1
  have hsy : Continuous fun e : VC cs => (toVC cs).symm e := (COVERM.TV cs).symm.continuous
  let q : US P × ℂ → (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ := fun a => (fp cs Φ a.1, a.2)
  have hq : Continuous q := by
    refine Continuous.prodMk (continuous_pi fun c => ?_) continuous_snd
    exact (COVERM.TV (pcs cs (P c))).symm.continuous.comp ((Φ c).continuous.comp ((vcH (pcs cs (P c))).symm.continuous.comp ((continuous_apply c).comp continuous_fst)))
  have hub : ∀ (a : US P) (e : VC cs), (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e) = fp cs Φ a c) → ub hM χ hm2 hst hP hs hF hW Φ e = a := fun a e h => funext fun c => by
    unfold ub; rw [h c]; unfold fp; rw [LinearEquiv.apply_symm_apply, Homeomorph.symm_apply_apply, vc_symm]
  have ho : IsOpen {e : VC cs | 0 < psiV χ st m ((toVC cs).symm e) (vt χ st m i 1)} := isOpen_lt continuous_const (((crd_all hM χ hm2 hst).1 _).comp hsy)
  have ht : IsOpen {a : US P × ℂ | 0 < a.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  let F : VC cs → US P × ℂ := fun e => (ub hM χ hm2 hst hP hs hF hW Φ e, y ((toVC cs).symm e))
  let G : US P × ℂ → VC cs := fun a => toVC cs (s (q a))
  have t1 : ∀ e ∈ {e : VC cs | 0 < psiV χ st m ((toVC cs).symm e) (vt χ st m i 1)}, F e ∈ {a : US P × ℂ | 0 < a.2.re} := fun e he => by
    show 0 < (y _).re
    rw [(y2 _ he).1]; exact he
  have t2 : ∀ a ∈ {a : US P × ℂ | 0 < a.2.re}, G a ∈ {e : VC cs | 0 < psiV χ st m ((toVC cs).symm e) (vt χ st m i 1)} := fun a ha => by
    show 0 < psiV χ st m ((toVC cs).symm (toVC cs (s (q a)))) _
    rw [LinearEquiv.symm_apply_apply]; exact (s2 (q a) ha).1
  have t3 : ∀ e ∈ {e : VC cs | 0 < psiV χ st m ((toVC cs).symm e) (vt χ st m i 1)}, G (F e) = e := fun e he => by
    show toVC cs (s (fp cs Φ (ub hM χ hm2 hst hP hs hF hW Φ e), y ((toVC cs).symm e))) = e
    rw [fp_ub, s3 _ he, LinearEquiv.apply_symm_apply]
  have t4 : ∀ a ∈ {a : US P × ℂ | 0 < a.2.re}, F (G a) = a := fun a ha => by
    obtain ⟨-, b2, b3⟩ := s2 (q a) ha
    refine Prod.ext (hub _ _ fun c => ?_) ?_
    · rw [LinearEquiv.symm_apply_apply]; exact b2 c
    · show y ((toVC cs).symm (toVC cs (s (q a)))) = a.2
      rw [LinearEquiv.symm_apply_apply]; exact b3
  have t5 : ContinuousOn F {e : VC cs | 0 < psiV χ st m ((toVC cs).symm e) (vt χ st m i 1)} := by
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun c => ?_) (y1.comp hsy.continuousOn fun e he => he)
    exact ((STARM.vcC.comp (Φ c).symm.continuous).comp (COVERM.TV (pcs cs (P c))).continuous).comp_continuousOn ((FANVM.pz_cont hM χ hm2 hst hP hs hF hW 1 c).comp hsy.continuousOn fun e he => he)
  have t6 : ContinuousOn G {a : US P × ℂ | 0 < a.2.re} := by
    exact (COVERM.TV cs).continuous.comp_continuousOn (s1.comp hq.continuousOn fun a ha => ha)
  exact ⟨y, ⟨⟨⟨F, G, _, _, t1, t2, t3, t4⟩, t5, t6⟩, ho, ht⟩, rfl, fun e => rfl, fun z hz => y2 z hz⟩
end Main
end VTX
end PartW3

section PartW4
open Topology Filter

namespace VTX
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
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
open _root_.ORTHM (IsFramem)
open _root_.HREALM (IsRealFormm)
open _root_.SOLM (IsSolm)
open _root_.CLSOL (RR)
open _root_.HOLM (FlatCo)
open _root_.PERC (Joint)
open K1.FANVM (lnk pz)
open _root_.FANVM (tA)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem unitProof_ASM (hTK : UNIT_TAUK) (hSEQ : UNIT_SEQ) : UNIT_ASM := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm2 st hst R Hb hR i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hk hext
  obtain ⟨T, K, hK, hT0, ⟨L, hLd⟩, hTinv, O, hO, hTK⟩ := hTK B W M cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hk hext
  obtain ⟨N₁, hN₁, k', hk'1, hkk1, hk'0⟩ := hext
  obtain ⟨N, hNN, hNo, hN0⟩ := mem_nhds_iff.1 hN₁
  have hN : N ∈ 𝓝 (0 : US P) := hNo.mem_nhds hN0
  have hk' : ContinuousOn k' N := hk'1.mono hNN
  have hkk : ∀ u ∈ N, URg cs u → k' u = k u := fun u hu => hkk1 u (hNN hu)
  set v : Set ((ℤ × B) × (B →₀ ℝ)) := vt χ st m i 1 with hv
  -- values at `z`
  let pp : (B → ℂ) → US P := fun x c => p c x
  have hpz : pp z = 0 := funext fun c => (hL.loc c).zero
  have hTz : T z = 0 := by have := hT0.self_of_nhds; rwa [hξ.zero] at this
  obtain ⟨β, hβz, hβ⟩ := sys_chart hLd hK hNo hk' (by show pp z ∈ N; rw [hpz]; exact hN0)
  have hβ' : ∀ x ∈ β.source, β x = (pp x, K * T x + k' (pp x)) ∧ pp x ∈ N := hβ
  have hppc : ContinuousAt pp z := continuousAt_pi.2 fun c => (hL.loc c).an.continuousAt
  -- the fan side
  obtain ⟨y, α, hαs, hα, hy⟩ := fan_chart hM χ hm2 hst hP hs hF hW Φ
  let ub' := ub hM χ hm2 hst hP hs hF hW Φ
  obtain ⟨A₀, hA₀, hvA₀⟩ := star_ne hM χ hm2 hst hP hs hF 1
  let e₀ := e0 cs χ st m i
  have hray : (toVC cs).symm e₀ = (MP hM χ hm2 hst).r1 v := (toVC cs).symm_apply_apply _
  have hψ0 : psiV χ st m ((toVC cs).symm e₀) v = 1 := by rw [hray]; exact ray_one (P := MP hM χ hm2 hst) hA₀ hvA₀
  have he₀s : e₀ ∈ α.source := by rw [hαs]; show 0 < psiV χ st m ((toVC cs).symm e₀) v; rw [hψ0]; exact one_pos
  have hpz0 : ∀ c, pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e₀) = 0 := fun c => by rw [hray]; exact FANVM.pz_ray hM χ hm2 hst hP hs hF hW 1 hA₀ hvA₀ c
  have hub0 : ub' e₀ = 0 := funext fun c => by
    show vc _ ((Φ c).symm (toVC _ (pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e₀)))) = 0
    rw [hpz0 c, ← (hS.hol c).1, Homeomorph.symm_apply_apply, vc0]
  have hy0 : y ((toVC cs).symm e₀) = 1 := by
    have hpos : 0 < psiV χ st m ((toVC cs).symm e₀) v := by rw [hψ0]; exact one_pos
    obtain ⟨a1, a2⟩ := hy _ hpos
    obtain ⟨A, A', hat⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm e₀)
    have h3 := a2 A A' hat
    have h4 : tt hM χ hm2 hst hP hs κ τ A (fun c => pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e₀)) = 0 := by
      obtain ⟨-, -, -, -, h5, -⟩ := FANVM.fibre hM χ hm2 hst hP hs hF hW 1
      rw [show (fun c => pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e₀)) = 0 from funext hpz0]; exact (h5 A).2
    rw [h4] at h3
    have h6 : ((MP hM χ hm2 hst).QA A ((toVC cs).symm e₀) v).im = 0 := by
      have h9 : ((MP hM χ hm2 hst).QA A ((toVC cs).symm e₀) v).im = (MP hM χ hm2 hst).im A ((toVC cs).symm e₀) v := by unfold PM.QA; simp
      rw [h9]
      unfold PM.im
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hray, (FANDAT.ray1 (P := MP hM χ hm2 hst) (PM.sub_V hA₀ hvA₀)).2, mul_zero]
    refine Complex.ext (by rw [a1, hψ0]; rfl) ?_
    have h7 := congrArg Complex.im h3
    rw [h6] at h7
    simpa using h7.symm
  have hβz' : β z = α e₀ := by rw [(hβ' z hβz).1, hα, hpz, hTz, hk'0, mul_zero, zero_add]; exact Prod.ext hub0.symm hy0.symm
  -- the chart
  let Θ := (α.trans β.symm).trans (vcH cs).symm.toOpenPartialHomeomorph
  have hΘs : ∀ e, e ∈ Θ.source ↔ e ∈ α.source ∧ α e ∈ β.target := fun e => by
    show e ∈ ((α.trans β.symm).trans (vcH cs).symm.toOpenPartialHomeomorph).source ↔ _
    simp [OpenPartialHomeomorph.trans_source]
  have hΘ : ∀ e, vc cs (Θ e) = β.symm (α e) := fun e => vc_symm _
  have he₀ : e₀ ∈ Θ.source := (hΘs _).2 ⟨he₀s, by rw [← hβz']; exact β.map_source hβz⟩
  have hΘ0 : vc cs (Θ e₀) = z := by rw [hΘ, ← hβz', β.left_inv hβz]
  have hsrc : ∀ᶠ e in 𝓝 e₀, e ∈ Θ.source := Θ.open_source.mem_nhds he₀
  -- the two equations of the chart
  have heq : ∀ e ∈ Θ.source, vc cs (Θ e) ∈ β.source ∧ pp (vc cs (Θ e)) = ub' e ∧ K * T (vc cs (Θ e)) + k' (ub' e) = y ((toVC cs).symm e) ∧ ub' e ∈ N ∧ 0 < psiV χ st m ((toVC cs).symm e) v := fun e he => by
    obtain ⟨h1, h2⟩ := (hΘs e).1 he
    have h3 : vc cs (Θ e) ∈ β.source := by rw [hΘ]; exact β.map_target h2
    have h4 : β (vc cs (Θ e)) = α e := by rw [hΘ]; exact β.right_inv h2
    obtain ⟨h5, h6⟩ := hβ' _ h3
    rw [h5, hα] at h4
    have h7 : pp (vc cs (Θ e)) = ub' e := congrArg Prod.fst h4
    have h8 := congrArg Prod.snd h4
    simp only at h8
    rw [h7] at h8 h6
    exact ⟨h3, h7, h8, h6, by rw [hαs] at h1; exact h1⟩
  have hvc : ContinuousAt (fun e => vc cs (Θ e)) e₀ := STARM.vcC.continuousAt.comp (Θ.continuousAt he₀)
  have near : ∀ {S : (B → ℂ) → Prop}, (∀ᶠ x in 𝓝 z, S x) → ∀ᶠ e in 𝓝 e₀, S (vc cs (Θ e)) := fun h => hvc.eventually (show ∀ᶠ y in 𝓝 (vc cs (Θ e₀)), _ by rw [hΘ0]; exact h)
  have nearu : ∀ {S : US P → Prop}, (∀ᶠ u in 𝓝 0, S u) → ∀ᶠ e in 𝓝 e₀, S (ub' e) := fun h => by
    have h1 := near (hppc.eventually (by rw [hpz]; exact h))
    filter_upwards [h1, hsrc] with e a1 a2
    rw [← (heq e a2).2.1]; exact a1
  have fpub : ∀ e, fp cs Φ (ub' e) = fun c => pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e) := fp_ub hM χ hm2 hst hP hs hF hW Φ
  have phs : ∀ {c} (g : F13.parabolic cs (P c)) x, (Φ c).symm (g • x) = g • (Φ c).symm x := fun {c} g x => by
    apply (Φ c).injective
    have h1 := (hS.hol c).2.1 g ((Φ c).symm x)
    rw [Homeomorph.apply_symm_apply] at h1
    rw [h1, Homeomorph.apply_symm_apply]
  -- (reg)
  have hregf : ∀ e ∈ Θ.source, (e ∈ Reg cs ↔ URg cs (ub' e)) := fun e he => by
    rw [FANVM.reg_fan hM χ hm2 hst hP hs hF hW 1 (heq e he).2.2.2.2, urg_iff]
    refine forall_congr' fun c => ?_
    show _ ↔ (vcH (pcs cs (P c))).symm (vc _ ((Φ c).symm _)) ∈ _
    rw [symm_vc]
    refine forall_congr' fun g => imp_congr_right fun _ => not_congr ?_
    rw [← phs g, (Φ c).symm.injective.eq_iff]
  have hreg : ∀ᶠ e in 𝓝 e₀, (Θ e ∈ Reg cs ↔ e ∈ Reg cs) := by
    filter_upwards [near (reg_sys hP hL), hsrc] with e a1 a2
    rw [symm_vc] at a1
    rw [a1, hregf e a2]
    exact iff_of_eq (congrArg (URg cs) (heq e a2).2.1)
  -- (inv)
  have hinv : ∀ g : W, g • e₀ = e₀ → ∀ᶠ e in 𝓝 e₀, Θ (g • e) = g • Θ e := fun g hg => by
    have hgp := (stab_iff hM χ hm2 hst hP hs hF g).1 hg
    obtain ⟨hz1, hz2⟩ := hSEQ B W M cs hM χ m (by omega) R i r P hP R' z t p hL g
    obtain ⟨g', hpts, hseq⟩ := hz2 hgp
    have hgz : ac cs g z = z := hz1.2 hgp
    have hfix := (LINKM.fix_om hM χ i g).2 hgp
    have hkinv := k_inv hP χ hN hk' hkk g' (by
      have h1 := hk.inv g hgz
      have h2 := hξ.an.continuousAt.eventually (show ∀ᶠ x in 𝓝 (ξ 0), _ by rw [hξ.zero]; exact hseq)
      filter_upwards [h1, h2, hξ.sec] with u a1 a2 a3 hu
      rw [← a1 hu]; congr 1; funext c; rw [a2 c, a3 c])
    have hge : Tendsto (fun e : VC cs => g • e) (𝓝 e₀) (𝓝 e₀) := by have := (cont_smul cs g).tendsto e₀; rwa [hg] at this
    have hacc : Continuous (ac cs g) := (vcH cs).continuous.comp ((cont_smul cs g).comp (vcH cs).symm.continuous)
    have hacs : ∀ᶠ x in 𝓝 z, ac cs g x ∈ β.source := hacc.continuousAt.eventually (show ∀ᶠ y in 𝓝 (ac cs g z), _ by rw [hgz]; exact β.open_source.mem_nhds hβz)
    filter_upwards [hsrc, hge.eventually hsrc, near hacs, near hseq, near (hTinv g hgz), nearu hkinv] with e a1 a2 a3 a4 a5 a6
    obtain ⟨b1, b2, b3, b4, b5⟩ := heq e a1
    obtain ⟨c1, c2, c3, c4, c5⟩ := heq _ a2
    have hub : ub' (g • e) = fun c => ac (pcs cs (P c)) (g' c) (ub' e c) := funext fun c => by
      have h1 := ((unitProof_FEQ B W M cs hM χ m hm2 st hst i r P hP s' hs κ τ hF hW g).2 hgp g' hpts e b5).2.1 c
      show vc _ ((Φ c).symm (toVC _ (pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm (g • e))))) = _
      rw [h1, phs, ← ac_vc]; rfl
    have hyg : y ((toVC cs).symm (g • e)) = y ((toVC cs).symm e) := by
      have h1 := FANVM.y_n hM χ hm2 hst hP hs hF hW hfix hpts 1 (y := y) (fun z hz => (hy z hz).2) b5
      rwa [show (1 : W) * g * 1⁻¹ = g by group, ← sm_symm] at h1
    have q1 : pp (ac cs g (vc cs (Θ e))) = ub' (g • e) := by
      rw [hub, ← b2]; exact funext a4
    have q2 : vc cs (Θ (g • e)) = ac cs g (vc cs (Θ e)) := by
      apply β.injOn c1 a3
      rw [(hβ' _ c1).1, (hβ' _ a3).1, q1, c2, c3, hyg, ← b3, a5, hub, a6]
    rw [ac_vc] at q2
    exact (vcH cs).injective q2
  -- the value of the coordinate at `v` on the facets
  have hval : ∀ e ∈ Θ.source, e ∈ Reg cs → ∀ A A', (MP hM χ hm2 hst).At ((toVC cs).symm e) A A' → v ∈ A ∧ A ∈ (MP hM χ hm2 hst).F ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ (ub' e)) ∧
      (MP hM χ hm2 hst).QA A ((toVC cs).symm e) v = K * T (vc cs (Θ e)) + (k (ub' e) + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ (ub' e))) := fun e he her A A' hat => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := heq e he
    refine ⟨by by_contra hn; exact b5.ne' (hat.2.1 _ hn), ((MP hM χ hm2 hst).lkF hat.1).1, fun c => ?_, ?_⟩
    · rw [fpub]; exact (FANVM.pz_at hM χ hm2 hst hP hs hF hW 1 c b5 hat).2.1
    · rw [fpub, (hy _ b5).2 A A' hat, ← b3, hkk _ b4 ((hregf e he).1 her), add_assoc]
  have hubc : ∀ e ∈ Θ.source, ContinuousAt ub' e := fun e he => by
    have h1 : ContinuousAt (fun e' => (α e').1) e := continuousAt_fst.comp (α.continuousAt ((hΘs e).1 he).1)
    exact h1.congr (Eventually.of_forall fun e' => by show (α e').1 = ub' e'; rw [hα])
  -- (flat)
  have hflat : ∀ᶠ e in 𝓝 e₀, ∀ h : Θ e ∈ Reg cs, ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x e w) →
      ∃ g, IsFramem cs χ m g ⟨Θ e, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨Θ e, h⟩) ∧ ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w = g (vc cs (Θ e')) := by
    filter_upwards [hreg, hsrc, near hL.pull, nearu hk.ev, nearu hTK, near hO] with e a1 a2 a3 a4 a5 a6 h
    have he := a1.1 h
    have hU := (hregf e a2).1 he
    obtain ⟨b1, b2, b3, b4, b5⟩ := heq e a2
    have hsn : ∀ᶠ e' in 𝓝 e, e' ∈ Θ.source := Θ.open_source.mem_nhds a2
    have hrc : ∀ c, (vcH (pcs cs (P c))).symm (p c (vc cs (Θ e))) ∈ Reg (pcs cs (P c)) := (urg_iff _).1 (show URg cs (pp (vc cs (Θ e))) by rw [b2]; exact hU)
    refine FANVM.flat_all hM χ hm2 hst hP hs hF hW hR 1 (Θ := Θ) (Θ.continuousAt a2) h he b5 (Φ := Φ) (Pc := fun c e => (vcH (pcs cs (P c))).symm (p c (vc cs e))) (fun c => ?_) (fun c C y f A x hA hx hw => ?_) fun A A' hat => ?_
    · filter_upwards [hsn] with e' he'
      have h1 : p c (vc cs (Θ e')) = ub' e' c := congrFun (heq e' he').2.1 c
      rw [h1]
      show Φ c ((vcH _).symm (vc _ ((Φ c).symm _))) = _
      rw [symm_vc, Homeomorph.apply_symm_apply]
    · obtain ⟨g, -, g2, g3⟩ := hS.perR c ⟨_, hrc c⟩ C y f A x hA hx hw
      refine ⟨g, ?_, fun j => ⟨fun y => g (p c y) j, a3 ⟨Θ e, h⟩ rfl c ⟨_, hrc c⟩ (vc_symm _) (fun z => g z j) (g2 j), Eventually.of_forall fun z => ?_⟩⟩
      · have h1 := (isOpen_reg (pcs cs (P c))).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨_, hrc c⟩
        rw [← h1, eventually_map]; exact g3
      · show g (p c (vc cs z)) j = g (vc _ ((vcH _).symm (p c (vc cs z)))) j
        rw [vc_symm]
    · obtain ⟨hvA, hAF, hAt, -⟩ := hval e a2 he A A' hat
      obtain ⟨-, x0, hx0, hg⟩ := a4 hU
      obtain ⟨g, gR, gE⟩ := hg A hAF hvA hAt
      obtain ⟨-, hb⟩ := a5 hU x0 hx0 A hAF hvA hAt g gR gE
      refine ⟨fun y => K * T y + g (ξ fun c => p c y), hb _ a6 b2 ⟨Θ e, h⟩ rfl, ?_⟩
      filter_upwards [hsn, (isOpen_reg cs).mem_nhds he, (hubc e a2).eventually gE] with e' c1 c2 c3 A'' hat'
      obtain ⟨-, -, d1, d2⟩ := hval e' c1 c2 A A'' hat'
      have h1 : (fun c => p c (vc cs (Θ e'))) = ub' e' := (heq e' c1).2.1
      rw [show LINKM.vt χ st m i 1 = v from rfl, d2, c3 d1]
      show _ = K * T (vc cs (Θ e')) + g (ξ fun c => p c (vc cs (Θ e')))
      rw [h1]
  -- one invariant source
  obtain ⟨Θ', f1, f2, f3, f4, f5⟩ := inv_src (cont_smul cs) Θ he₀ hinv (hreg.and hflat)
  have f1' : (Θ' : VC cs → VC cs) = Θ := funext f1
  refine ⟨Θ', ⟨f3, f5, fun e he => by rw [f1]; exact (f4 e he).1, fun e he => by rw [f1']; exact (f4 e he).2⟩, fun s hsd N3 hN3 => ?_⟩
  -- (seed)
  let b : US P → VC cs := fun u => Θ.symm ((vcH cs).symm (ξ u))
  have hξc : ContinuousAt (fun u => (vcH cs).symm (ξ u)) 0 := (vcH cs).symm.continuous.continuousAt.comp hξ.an.continuousAt
  have hξ0 : (vcH cs).symm (ξ 0) = Θ e₀ := by rw [hξ.zero, ← hΘ0, symm_vc]
  have hb1 : ∀ᶠ u in 𝓝 (0 : US P), (vcH cs).symm (ξ u) ∈ Θ.target := hξc.eventually (show ∀ᶠ y in 𝓝 ((vcH cs).symm (ξ 0)), _ by rw [hξ0]; exact Θ.open_target.mem_nhds (Θ.map_source he₀))
  have hb2 : Tendsto b (𝓝 0) (𝓝 e₀) := by
    have h1 : ContinuousAt Θ.symm ((vcH cs).symm (ξ 0)) := by rw [hξ0]; exact Θ.symm.continuousAt (Θ.map_source he₀)
    have h2 : ContinuousAt b 0 := ContinuousAt.comp (f := fun u => (vcH cs).symm (ξ u)) h1 hξc
    have h3 : b 0 = e₀ := by show Θ.symm ((vcH cs).symm (ξ 0)) = e₀; rw [hξ0, Θ.left_inv he₀]
    have := h2.tendsto; rwa [h3] at this
  obtain ⟨u, ⟨u1, u2, u3, u4, u5⟩, x, hx, y1, f, A, xl, j, hA, hxl, hy1, hxj, hAt, g, gR, gE, hlast⟩ :=
    hsd _ (hb1.and ((hb2.eventually hN3).and ((hb2.eventually (Θ'.open_source.mem_nhds f3)).and (hξ.sec.and hTK))))
  set e := b u with hedef
  have he2 : e ∈ Θ.source := f2 u3
  have hΘe : Θ e = (vcH cs).symm (ξ u) := Θ.right_inv u1
  have hvΘ : vc cs (Θ e) = ξ u := by rw [hΘe, vc_symm]
  have hxe : x.1 = Θ e := (vcH cs).injective (hx.trans hvΘ.symm)
  have her : e ∈ Reg cs := (f4 e u3).1.1 (hxe ▸ x.2)
  obtain ⟨b1, b2, b3, b4, b5⟩ := heq e he2
  have hue : ub' e = u := by rw [← b2, hvΘ]; exact funext u4
  have hU : URg cs u := by have := (hregf e he2).1 her; rwa [hue] at this
  have hl := STARM.lst_vt χ hM hst hA hxl
  have hvj : STARM.vt χ st m xl y1 j = v := by
    show cl χ st m (xl j) (y1 (xl j)) = cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i))
    rw [hxj, hy1]; simp
  have hvA : v ∈ A := hvj ▸ hl.mem j
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 (fct_mem χ hM (by omega) hst hA)
  have hat : ∃ A', (MP hM χ hm2 hst).At ((toVC cs).symm e) A A' := FANVM.at_of_lnk hM χ hm2 hst hP hs hF hW 1 b5 hAF hvA (by
    have h1 := hAt; rw [← hue, fpub] at h1; exact h1)
  obtain ⟨hga, -⟩ := u5 hU x hx A hAF hvA hAt g gR (gE.mono fun _ h _ => h)
  have hsn : ∀ᶠ e' in 𝓝 e, e' ∈ Θ.source := Θ.open_source.mem_nhds he2
  have hvce : ContinuousAt (fun e' => vc cs (Θ e')) e := STARM.vcC.continuousAt.comp (Θ.continuousAt he2)
  have hcl : ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m (Joint χ st m s ∅) y1 (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) xl e' w → w j = g (vc cs (Θ e')) := by
    filter_upwards [hsn, (isOpen_reg cs).mem_nhds her, (hubc e he2).eventually (show ∀ᶠ u' in 𝓝 (ub' e), _ by rw [hue]; exact gE), hvce.eventually (show ∀ᶠ y in 𝓝 (vc cs (Θ e)), _ by rw [hvΘ]; exact hga)] with e' c1 c2 c3 c4 w hw
    obtain ⟨⟨A'', hat'⟩, hwi⟩ := (FANVM.co_iff hM χ hm2 hst hA hxl e' w).1 hw
    obtain ⟨-, -, d1, d2⟩ := hval e' c1 c2 A A'' hat'
    have h1 : (fun c => p c (vc cs (Θ e'))) = ub' e' := (heq e' c1).2.1
    rw [hwi j, hvj, d2, c3, c4, h1]
  have hpzz : ∀ e' ∈ Θ.source, ∀ c, pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e') = fp cs Φ (fun c => p c (vc cs (Θ e'))) c := fun e' he' c => by
    rw [show (fun c => p c (vc cs (Θ e'))) = ub' e' from (heq e' he').2.1, fpub]
  have hla : ∀ᶠ e' in 𝓝 e, _ := hvce.eventually (show ∀ᶠ y in 𝓝 (vc cs (Θ e)), _ by rw [hvΘ]; exact hlast)
  refine ⟨y1, f, (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))), xl, hA, hxl, hy1, e, ⟨u2, u3⟩, ?_, ?_⟩
  · have hw := (FANVM.co_iff hM χ hm2 hst hA hxl e (fun l => (MP hM χ hm2 hst).QA A ((toVC cs).symm e) (STARM.vt χ st m xl y1 l))).2 ⟨hat, fun _ => rfl⟩
    exact ⟨_, hw, (hla.self_of_nhds e _ (hpzz e he2) hw (hcl.self_of_nhds _ hw)).1⟩
  · filter_upwards [hcl, hla, hsn] with e' c1 c2 c3
    rw [f1']
    intro h w hw hpos q hq1 hq2
    have h1 := (c2 e' w (hpzz e' c3) hw (c1 w hw)).2 q hq1 hq2 (by rw [symm_vc]; exact h)
    exact h1.trans (congrArg (oc cs) (Subtype.ext (symm_vc _)))
end VTX
end PartW4
end K1
