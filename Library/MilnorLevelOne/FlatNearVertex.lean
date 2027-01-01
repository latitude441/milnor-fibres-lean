/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexLinks
public import Library.MilnorLevelOne.VertexStars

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

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.STARM (Lst SU J_ex SU_uniq)

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable {X' E' : Type} [LinearOrder X'] [AddCommGroup E'] [Module ℝ E'] {P' : PM X' E'}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [TopologicalSpace E'] [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E'] [T2Space E']
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open K1.STARM
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ODDEND (flS flM Fl0 BC)
open _root_.ODDPLAN (VChart vray)
open _root_.PERC (Joint jp)
open _root_.TUBE (WallC WallF WD)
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
/-- the linked pair of a flip, for two given facets with one group element in the window: the labels `x k`, `k ∈ F`, all at the time `s`, are replaced by later labels `x' k`, at most `h` later, with `d(x' k) = - d(x k) + ∑ c_ik d(x i)`: the facets are linked, with the matrix of the flip -/
theorem lk_flip {D D' : Set (ℤ × B)} (hD : IsCl χ st m D) (hD' : IsCl χ st m D') {x x' : B → ℤ × B} (hx : Enu χ st m D x) (hx' : Enu χ st m D' x')
    (F : Finset B) (c : B → B → ℝ) (s : ℤ) {g : W} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Finset Cl} (h1 : Fct χ st m D y f (A : Set Cl)) (h1' : Fct χ st m D' y' f' (A' : Set Cl))
    (h3 : ∀ e ∈ Wn χ m D s, y e = ρ cs g (lv χ e)) (h3' : ∀ e ∈ Wn χ m D' s, y' e = ρ cs g (lv χ e)) (w1 : ∀ i, x i ∈ Wn χ m D s) (w1' : ∀ i, x' i ∈ Wn χ m D' s) (e : ∀ i, i ∉ F → x' i = x i) (t : ∀ i ∈ F, (x i).1 = s ∧ (x' i).1 ≤ s + χ.order)
    (r : ∀ k ∈ F, dv χ (x' k) = -dv χ (x k) + ∑ i ∈ Finset.univ.filter (· ∉ F), c i k • dv χ (x i)) (r' : ∀ k ∈ F, ∀ i, i ∉ F → c i k ≠ 0 → (x i).1 ≤ (x' k).1) :
    LK χ st m A A' ∧ ∀ i k, gV χ st m (A : Set Cl) (vt χ st m x y i) (vt χ st m x' y' k) = flM F c i k := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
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
  refine ⟨lk, fun i k => ?_⟩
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

include hM hst hm2 in
/-- **A WALL IS A LINKED PAIR** with the matrix of the flip -/
theorem wallF_lk {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A : Set Cl) (A' : Set Cl) v q c) :
    LK χ st m A A' ∧ v ∈ A ∧ q ∉ A ∧ A' = insert q (A.erase v) ∧ gV χ st m (A : Set Cl) v q = -1 ∧ ∀ e ∈ A.erase v, gV χ st m (A : Set Cl) e q = c e := by
  obtain ⟨D, D', b, b', c₀, y, y', f, f', d⟩ := TUBE.wd_of hM χ (by omega) hst H
  have h := d.wc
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
  have K : LK χ st m A A' ∧ ∀ j k, gV χ st m (A : Set Cl) (vt χ st m x y j) (vt χ st m (Function.update x i b') y' k) = flM {i} (fun j _ => c₀ (x j)) j k := by
    refine lk_flip hM χ hm2 hst h.clu hD' hx hx' {i} (fun j _ => c₀ (x j)) b.1 d.fa d.fa' (fun e he => d.fa.el b.1 e he) (fun e he => by rw [d.fa'.el b.1 e he, d.el]) hw (fun j => (mem_Wn χ).2 ⟨hx'.1 j, ?_⟩) (fun j hj => upd j fun h4 => hj (Finset.mem_singleton.2 h4)) (fun j hj => ?_) (fun k hk => ?_) (fun k hk j hj hc => ?_)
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
  obtain ⟨k1, k2⟩ := K
  obtain ⟨w1, w2, w3, w4, w5⟩ := TUBE.wall1 hM χ hm hst H
  have hvi : vt χ st m x y i = v := by rw [d.hv]; unfold vt; rw [hib]
  have hqi : vt χ st m (Function.update x i b') y' i = q := by rw [d.hv']; unfold vt; rw [Function.update_self]
  have hA' : A' = insert q (A.erase v) := by
    ext e
    rw [Finset.mem_insert, Finset.mem_erase]
    have := w5 e
    constructor
    · intro he
      by_cases h : e = q
      · exact Or.inl h
      · obtain ⟨a1, a2⟩ := this.2 ⟨he, h⟩; exact Or.inr ⟨a2, a1⟩
    · rintro (rfl | ⟨a1, a2⟩)
      · exact w2
      · exact (this.1 ⟨a2, a1⟩).1
  refine ⟨k1, w1, w4, hA', ?_, fun e he => ?_⟩
  · have := k2 i i; rw [hvi, hqi] at this; rw [this]; simp [flM]
  · obtain ⟨hev, heA⟩ := Finset.mem_erase.1 he
    obtain ⟨j, hj⟩ := ((lst_vt χ hM hst d.fa hx).2 e).1 heA
    have hji : j ≠ i := fun h4 => hev (by rw [← hj, h4, hvi])
    have h5 := k2 j i
    rw [hj, hqi] at h5
    rw [h5, ← hj]
    have h6 := d.hc (x j) (hrem j hji)
    have h7 : c (vt χ st m x y j) = c₀ (x j) := h6
    rw [h7]; simp [flM, hji, Ne.symm hji]

include hM hst hm2 in
theorem flp_of_next {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A : Set Cl) (A' : Set Cl) v q c) : Flp PP false A v q A' c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  exact flp_next (P := PP) h1 h2 h3 h4 h5 h6

include hM hst hm2 in
theorem flp_of_prev {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A' : Set Cl) (A : Set Cl) q v c) : Flp PP true A v q A' c := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  have hv : v ∉ A'.erase q := fun h => h3 (Finset.mem_of_mem_erase h)
  have e1 : A.erase v = A'.erase q := by rw [h4, Finset.erase_insert hv]
  refine flp_prev (P := PP) h1 (h4 ▸ Finset.mem_insert_self _ _) (fun h => ?_) ?_ h5 fun e he => h6 e (e1 ▸ he)
  · rw [h4, Finset.mem_insert] at h
    rcases h with h | h
    · exact h3 (h ▸ h2)
    · exact Finset.notMem_erase _ _ h
  · rw [e1, Finset.insert_erase h2]
end Conc
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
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
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

/-- the facet `A'_c` of the fan of `W_c`: the vertices whose image is in `A` -/
noncomputable def lnk (i : B) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (g : W) (c : Fin r) (A : Finset Cl) : Finset (Vx (P c)) := by
  classical exact (QQ c).V.filter fun v => ph cs i κ τ g c v ∈ A

include hM hst hm2 in
theorem wall_mem {A A' : Set Cl} {v q : Cl} {c : Cl → ℝ} (h : WallF χ st m A A' v q c) : A ∈ Fcs χ st m ∧ A' ∈ Fcs χ st m := by
  obtain ⟨D, D', b, b', c₀, y, y', f, f', d⟩ := TUBE.wd_of hM χ (by omega) hst h
  exact ⟨fct_mem χ hM (by omega) hst d.fa, fct_mem χ hM (by omega) hst d.fa'⟩
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF in
theorem lnk_star {A : Finset Cl} {g : W} {F : ∀ c, Set (Vx (P c))} (h1 : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (h2 : Star χ st m i κ τ g F = A) (c : Fin r) :
    (lnk χ hm2 hP hs i κ τ g c A : Set (Vx (P c))) = F c := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨F', hF'⟩ := fin_of (hP.irr c) (pchi χ (P c)) (hs c) (h1 c) hm
  have hF1 : F' ∈ (QQ c).F := (mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).2 (hF' ▸ h1 c)
  have k := ((hF g).2.1 F h1).1 c
  ext v
  unfold lnk
  rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe (s := A), ← h2]
  constructor
  · rintro ⟨hv, hv2⟩
    obtain ⟨A1, hA1, hv1⟩ := Finset.mem_biUnion.1 hv
    exact (k v (LINKM.fcs_vtx _ ((mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).1 hA1) hv1)).1 hv2
  · intro hv
    exact ⟨PM.sub_V hF1 (by rw [← Finset.mem_coe, hF']; exact hv), (k v (LINKM.fcs_vtx _ (h1 c) hv)).2 hv⟩

include hF hW hm2 hP hs in
/-- the vertex map is one to one on a facet of the smaller fan -/
theorem ph_inj {g : W} {F : ∀ c, Set (Vx (P c))} (h1 : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (c : Fin r) {e e' : Vx (P c)} (he : e ∈ F c) (he' : e' ∈ F c) (h : ph cs i κ τ g c e = ph cs i κ τ g c e') : e = e' := by
  classical
  have hm : 1 ≤ m := by omega
  by_contra hne
  obtain ⟨⟨G, ⟨v', q, hw⟩, -⟩, -⟩ := (TUBE.walls (hP.irr c) (pchi χ (P c)) hm (hs c)).2.1 (F c) (h1 c) e' he'
  obtain ⟨w1, w2, w3, w4, w5⟩ := TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) hw
  have h1' : ∀ d, Function.update F c G d ∈ Fcs (pchi χ (P d)) (s' d) m := fun d => by
    by_cases hd : d = c
    · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d) (pchi χ (P d)) hm2 (hs d) hw).2
    · rw [Function.update_of_ne hd]; exact h1 d
  have k := ((hF g).2.1 _ h1').1 c
  have a1 := (k e (LINKM.fcs_vtx _ (h1 c) he)).2 (by rw [Function.update_self]; exact ((w5 e).1 ⟨he, hne⟩).1)
  have a2 := (k e' (LINKM.fcs_vtx _ (h1 c) he')).1 (h ▸ a1)
  rw [Function.update_self] at a2
  exact w3 a2

include hF hW in
/-- **THE LINK OF `g v_i`** has the property of Part 1 -/
theorem lnk_ok (g : W) (c : Fin r) : Lnk PP (QQ c) (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g c) (ph cs i κ τ g c) := by
  classical
  have hm : 1 ≤ m := by omega
  have fcs : ∀ {A : Finset Cl}, A ∈ (PP).F → (A : Set Cl) ∈ Fcs χ st m := fun h => (mem_Fs hM χ hm hst).1 h
  have sur : ∀ {A : Set Cl}, A ∈ Fcs χ st m → LINKM.vt χ st m i g ∈ A → ∃ F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) ∧ Star χ st m i κ τ g F = A := fun h1 h2 => (hF g).1.surjOn ⟨h1, h2⟩
  refine ⟨fun A hA hu => ?_, fun A hA hu x hx => ?_, fun A hA hu x hx y hy h => ?_, fun A hA hu a ha hau s => ?_⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    exact (mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).2 (by rw [lnk_star χ hm2 hP hs hF h1 h2 c]; exact h1 c)
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have hx' : x ∈ F c := by rw [← lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx
    exact ⟨(Finset.mem_filter.1 hx).2, ((hF g).2.1 F h1).2 c x hx'⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    exact ph_inj χ hm2 hP hs hF hW h1 c (by rw [← e]; exact hx) (by rw [← e]; exact hy) h
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    obtain ⟨⟨A1, ⟨q1, c1, w1⟩, -⟩, ⟨A0, ⟨q0, c0, w0⟩, -⟩⟩ := (TUBE.walls hM χ hm hst).2.1 A (fcs hA) a ha
    cases s with
    | false =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w1).2 hm
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F h1).2 A' a q1 c1 (h2 ▸ w1) hau
      have h1' : ∀ d', Function.update F d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h1 d'
      have e' := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q1, A', c1, flp_of_next hM χ hm2 hst w1, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e'
        left
        refine ⟨v, v', ?_, k3.symm, k4.symm, ?_⟩
        · rw [← Finset.mem_coe, e]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).1
        · exact flp_of_next (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e, e']; exact k1)
      · rw [Function.update_of_ne hd] at e'
        right
        refine ⟨Finset.coe_injective (e'.trans e.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e]; exact hx
        exact (TUBE.wall1 hM χ hm hst w1).2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)
    | true =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w0).1 hm
      have W1 := TUBE.wall1 hM χ hm hst w0
      have hu' := (W1.2.2.2.2 (LINKM.vt χ st m i g)).2 ⟨hu, fun h => hau h.symm⟩
      obtain ⟨F0, h01, h02⟩ := sur (wall_mem hM χ hm2 hst w0).1 hu'.1
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F0 h01).2 A q0 a c0 (h02 ▸ w0) (fun h => hu'.2 h.symm)
      have h1' : ∀ d', Function.update F0 d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h01 d'
      have e' := lnk_star χ hm2 hP hs hF h01 h02 c
      have e2 := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q0, A', c0, flp_of_prev hM χ hm2 hst w0, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e2
        left
        refine ⟨v', v, ?_, k4.symm, k3.symm, ?_⟩
        · rw [← Finset.mem_coe, e2]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).2.1
        · exact flp_of_prev (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e2, e']; exact k1)
      · rw [Function.update_of_ne hd] at e2
        right
        refine ⟨Finset.coe_injective (e'.trans e2.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e2]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e2]; exact hx
        exact W1.2.2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)
end Conc
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open _root_.STARM hiding FA.memF FA_ind FL_flip FL_self RelA RelA_ind RelB RelB_ind SU_tr SU_trd Tu.memF Tu_ex Tu_ind Va Va_eq Vb Vb_eq ek_pt flatCo flm_dual flm_star fr_dual fr_star joint_FL radA radB rel_next rel_prev star_v tr_W tu_mat two_ex unitProof_STAR wall_FL
open K1.STARM
open Topology Filter
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP HOLM
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.CLMAXI (rv_emb ev_iff)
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

include hM hst hm2 in
/-- the flat coordinates of `e` at a facet, in the model: both directions -/
theorem co_iff {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) (e : VC cs) (w : B → ℂ) :
    FlatCo cs χ st m C y (A : Set Cl) x e w ↔ (∃ A', (PP).At ((toVC cs).symm e) A A') ∧ ∀ i, w i = (PP).QA A ((toVC cs).symm e) (vt χ st m x y i) := by
  constructor
  · intro h
    obtain ⟨A', h1, h2⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx h
    exact ⟨⟨A', h1⟩, fun i => by rw [h2, QU_eq hM χ hm2 hst]; rfl⟩
  · rintro ⟨⟨A', h1⟩, h2⟩
    have h3 : (toVC cs).symm e ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h1⟩
    have h4 := flatCo χ hM hm2 hst hA hx h3
    rw [LinearEquiv.apply_symm_apply] at h4
    convert h4 using 1
    funext i; rw [h2, QU_eq hM χ hm2 hst]; rfl

include hM hst hm2 in
/-- **THE CLAUSE `flat` AT ONE POINT AND ONE FACET FOLLOWS FROM THE COORDINATES ONE BY ONE**: if near `e` each flat coordinate is an element of the real form at the image, then the coordinates together are a frame -/
theorem flat_of_coord (hR : IsRealFormm cs χ m R) {Θ : VC cs → VC cs} {e : VC cs} (hc : ContinuousAt Θ e) (h : Θ e ∈ Reg cs) {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set Cl} {x : B → ℤ × B}
    (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) (hw : ∃ w, FlatCo cs χ st m C y A x e w)
    (H : ∀ i, ∃ φ ∈ R ⟨Θ e, h⟩, ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w i = φ (vc cs (Θ e'))) :
    ∃ g, IsFramem cs χ m g ⟨Θ e, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨Θ e, h⟩) ∧ ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w = g (vc cs (Θ e')) := by
  classical
  obtain ⟨A, rfl⟩ : ∃ A' : Finset Cl, (A' : Set Cl) = A := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  choose φ hφ H using H
  refine ⟨fun z i => φ i z, FLOW1M.frame_of_indep hR hφ fun c hc0 => ?_, hφ, ?_⟩
  · funext k
    obtain ⟨w, hw⟩ := hw
    obtain ⟨⟨A', hat⟩, hwi⟩ := (co_iff hM χ hm2 hst hA hx e w).1 hw
    have hl := lst_vt χ hM hst hA hx
    set z₀ := (toVC cs).symm e with hz₀
    have hv : ∀ᶠ e' in 𝓝 e, ∑ i, (c i : ℂ) * φ i (vc cs (Θ e')) = 0 := (STARM.vcC.continuousAt.comp hc).eventually hc0
    have hall : ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y (A : Set Cl) x e' w → ∑ i, (c i : ℂ) * w i = 0 := by
      filter_upwards [hv, eventually_all.2 H] with e' h1 h2 w hw
      rw [← h1]; exact Finset.sum_congr rfl fun i _ => by rw [h2 i w hw]
    -- the ray of the vertex `k`
    have hray : Tendsto (fun t : ℝ => toVC cs (z₀ + t • (PP).r1 (vt χ st m x y k))) (𝓝[>] 0) (𝓝 e) := by
      have h1 : Continuous fun t : ℝ => TV cs (z₀ + t • (PP).r1 (vt χ st m x y k)) := (TV cs).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have h3 : TV cs (z₀ + (0:ℝ) • (PP).r1 (vt χ st m x y k)) = e := by rw [zero_smul, add_zero, TV_ap, hz₀, LinearEquiv.apply_symm_apply]
      rw [h3] at h2; exact h2
    obtain ⟨t, h1, ht⟩ := ((hray.eventually hall).and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    obtain ⟨r1, r2, r3⟩ := ray1 hat (hl.mem k) ht.le
    have h2 := h1 _ ((co_iff hM χ hm2 hst hA hx _ fun i => (PP).QA A (z₀ + t • (PP).r1 (vt χ st m x y k)) (vt χ st m x y i)).2 ⟨⟨A', by rw [LinearEquiv.symm_apply_apply]; exact r1⟩, fun i => by rw [LinearEquiv.symm_apply_apply]⟩)
    have h3 := hall.self_of_nhds w hw
    have h4 : ∀ i, (PP).QA A (z₀ + t • (PP).r1 (vt χ st m x y k)) (vt χ st m x y i) = w i + if i = k then (t : ℂ) else 0 := fun i => by
      rw [hwi i]; unfold PM.QA; rw [r2, r3]
      by_cases hik : i = k
      · subst hik; simp; ring
      · rw [ite_eq_right fun h => hik (hl.1 h), ite_eq_right hik]; simp
    simp only [h4, mul_add, Finset.sum_add_distrib, h3, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    have h5 : ((c k * t : ℝ) : ℂ) = 0 := by push_cast; exact h2
    exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 h5)).resolve_right ht.ne'
  · filter_upwards [eventually_all.2 H] with e' h2 w hw
    funext i; exact h2 i w hw
end Conc
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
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

/-- **THE POINT MAP** `p_c : {ψ_u > 0} → V'_c` of Lemma FANV -/
noncomputable def pz (g : W) (c : Fin r) : (B →₀ ℝ) × (B →₀ ℝ) → (P c →₀ ℝ) × (P c →₀ ℝ) :=
  Classical.choose (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)

theorem pz_cont (g : W) (c : Fin r) : ContinuousOn (pz hM χ hm2 hst hP hs hF hW g c) {z | 0 < psiV χ st m z (LINKM.vt χ st m i g)} :=
  (Classical.choose_spec (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)).1

theorem pz_at (g : W) (c : Fin r) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i g)) {A A' : Finset Cl} (h : (PP).At z A A') :
    LINKM.vt χ st m i g ∈ A ∧ (∃ B', (QQ c).At (pz hM χ hm2 hst hP hs hF hW g c z) (lnk χ hm2 hP hs i κ τ g c A) B') ∧
      ∀ x ∈ lnk χ hm2 hP hs i κ τ g c A, (QQ c).QA (lnk χ hm2 hP hs i κ τ g c A) (pz hM χ hm2 hst hP hs hF hW g c z) x = (PP).QA A z (ph cs i κ τ g c x) := by
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := (Classical.choose_spec (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)).2 z hz A A' h
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨a1, a2⟩ := h3 x hx
  unfold PM.QA; rw [← a1, ← a2]; rfl

include hM hst hF in
/-- each vertex of a facet `A ∋ u`, not `u`, comes from one of the components -/
theorem lnk_sur {g : W} {A : Finset Cl} (hA : A ∈ (PP).F) (hu : LINKM.vt χ st m i g ∈ A) {a : Cl} (ha : a ∈ A) (hau : a ≠ LINKM.vt χ st m i g) : ∃ c, ∃ x ∈ lnk χ hm2 hP hs i κ τ g c A, ph cs i κ τ g c x = a := by
  obtain ⟨F, h1, h2⟩ := (hF g).1.surjOn ⟨(mem_Fs hM χ (by omega) hst).1 hA, hu⟩
  have ha' : a ∈ Star χ st m i κ τ g F := by rw [h2]; exact ha
  rcases ha' with e | ⟨c, x, hx, e⟩
  · exact absurd e hau
  · exact ⟨c, x, by rw [← Finset.mem_coe, lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx, e.symm⟩
end Conc
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable {X' E' : Type} [LinearOrder X'] [AddCommGroup E'] [Module ℝ E'] {P' : PM X' E'}
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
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
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

include hM hst hm2 in
theorem flpd_of_next {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A : Set Cl) (A' : Set Cl) v q c) : Flp (PP).dual true A v q A' c := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  obtain ⟨k1, k2⟩ := hcol (P := PP) h1 h2 h3 h4 h5 h6
  exact flp_prev (P := (PP).dual) h1 h2 h3 h4 k1 k2

include hM hst hm2 in
theorem flpd_of_prev {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A' : Set Cl) (A : Set Cl) q v c) : Flp (PP).dual false A v q A' c := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  obtain ⟨k1, k2⟩ := hcol (P := PP) h1 h2 h3 h4 h5 h6
  have hv : v ∉ A'.erase q := fun h => h3 (Finset.mem_of_mem_erase h)
  have e1 : A.erase v = A'.erase q := by rw [h4, Finset.erase_insert hv]
  refine flp_next (P := (PP).dual) h1 (h4 ▸ Finset.mem_insert_self _ _) (fun h => ?_) ?_ k1 fun e he => k2 e (e1 ▸ he)
  · rw [h4, Finset.mem_insert] at h
    rcases h with h | h
    · exact h3 (h ▸ h2)
    · exact Finset.notMem_erase _ _ h
  · rw [e1, Finset.insert_erase h2]
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF hW in
/-- the same for the second copy of the vertices -/
theorem lnk_ok_dual (g : W) (c : Fin r) : Lnk (PP).dual (QQ c).dual (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g c) (ph cs i κ τ g c) := by
  classical
  have hm : 1 ≤ m := by omega
  have fcs : ∀ {A : Finset Cl}, A ∈ (PP).F → (A : Set Cl) ∈ Fcs χ st m := fun h => (mem_Fs hM χ hm hst).1 h
  have sur : ∀ {A : Set Cl}, A ∈ Fcs χ st m → LINKM.vt χ st m i g ∈ A → ∃ F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) ∧ Star χ st m i κ τ g F = A := fun h1 h2 => (hF g).1.surjOn ⟨h1, h2⟩
  refine ⟨fun A hA hu => ?_, fun A hA hu x hx => ?_, fun A hA hu x hx y hy h => ?_, fun A hA hu a ha hau s => ?_⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    exact (mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).2 (by rw [lnk_star χ hm2 hP hs hF h1 h2 c]; exact h1 c)
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have hx' : x ∈ F c := by rw [← lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx
    exact ⟨(Finset.mem_filter.1 hx).2, ((hF g).2.1 F h1).2 c x hx'⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    exact ph_inj χ hm2 hP hs hF hW h1 c (by rw [← e]; exact hx) (by rw [← e]; exact hy) h
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    obtain ⟨⟨A1, ⟨q1, c1, w1⟩, -⟩, ⟨A0, ⟨q0, c0, w0⟩, -⟩⟩ := (TUBE.walls hM χ hm hst).2.1 A (fcs hA) a ha
    cases s with
    | true =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w1).2 hm
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F h1).2 A' a q1 c1 (h2 ▸ w1) hau
      have h1' : ∀ d', Function.update F d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h1 d'
      have e' := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q1, A', c1, flpd_of_next hM χ hm2 hst w1, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e'
        left
        refine ⟨v, v', ?_, k3.symm, k4.symm, ?_⟩
        · rw [← Finset.mem_coe, e]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).1
        · exact flpd_of_next (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e, e']; exact k1)
      · rw [Function.update_of_ne hd] at e'
        right
        refine ⟨Finset.coe_injective (e'.trans e.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e]; exact hx
        exact (TUBE.wall1 hM χ hm hst w1).2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)
    | false =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w0).1 hm
      have W1 := TUBE.wall1 hM χ hm hst w0
      have hu' := (W1.2.2.2.2 (LINKM.vt χ st m i g)).2 ⟨hu, fun h => hau h.symm⟩
      obtain ⟨F0, h01, h02⟩ := sur (wall_mem hM χ hm2 hst w0).1 hu'.1
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F0 h01).2 A q0 a c0 (h02 ▸ w0) (fun h => hu'.2 h.symm)
      have h1' : ∀ d', Function.update F0 d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h01 d'
      have e' := lnk_star χ hm2 hP hs hF h01 h02 c
      have e2 := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q0, A', c0, flpd_of_prev hM χ hm2 hst w0, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e2
        left
        refine ⟨v', v, ?_, k4.symm, k3.symm, ?_⟩
        · rw [← Finset.mem_coe, e2]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).2.1
        · exact flpd_of_prev (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e2, e']; exact k1)
      · rw [Function.update_of_ne hd] at e2
        right
        refine ⟨Finset.coe_injective (e'.trans e2.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e2]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e2]; exact hx
        exact W1.2.2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)

include hF hW hm2 hP hs hM hst in
/-- vertices of two components have different images in a facet -/
theorem ph_dis {g : W} {F : ∀ c, Set (Vx (P c))} (h1 : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) {c d : Fin r} (hcd : c ≠ d) {e : Vx (P c)} {e' : Vx (P d)} (he : e ∈ F c) (he' : e' ∈ F d) : ph cs i κ τ g c e ≠ ph cs i κ τ g d e' := by
  classical
  have hm : 1 ≤ m := by omega
  intro h
  obtain ⟨⟨G, ⟨v', q, hw⟩, -⟩, -⟩ := (TUBE.walls (hP.irr c) (pchi χ (P c)) hm (hs c)).2.1 (F c) (h1 c) e he
  obtain ⟨q', hw', -⟩ := (hW g F h1).1 c G e v' q hw
  refine (TUBE.wall1 hM χ hm hst hw').2.2.1 (Or.inr ⟨d, e', ?_, h⟩)
  rw [Function.update_of_ne hcd.symm]; exact he'
end Conc
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.STARM (Lst SU J_ex SU_uniq)

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X' E' : ι → Type} [∀ c, LinearOrder (X' c)] [∀ c, AddCommGroup (E' c)] [∀ c, Module ℝ (E' c)]
variable {P' : ∀ c, PM (X' c) (E' c)} {u : X} {φ : ∀ c, Finset X → Finset (X' c)} {κ : ∀ c, X' c → X}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.STARM (Lst SU J_ex SU_uniq)

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X' E' : ι → Type} [∀ c, LinearOrder (X' c)] [∀ c, AddCommGroup (E' c)] [∀ c, Module ℝ (E' c)]
variable {P' : ∀ c, PM (X' c) (E' c)} {u : X} {φ : ∀ c, Finset X → Finset (X' c)} {κ : ∀ c, X' c → X}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable [∀ c, TopologicalSpace (E' c)] [∀ c, IsTopologicalAddGroup (E' c)] [∀ c, ContinuousSMul ℝ (E' c)] [∀ c, T2Space (E' c)]
variable (L : LnkF P P' u φ κ) {p : ∀ c, E → E' c} (hp : PtM P P' u φ κ p)
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) (c1' : ∀ c i, Continuous fun z => (P' c).psi z i) (c2' : ∀ c i, Continuous fun z => (P' c).phi z i)
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.STARM (Lst SU J_ex SU_uniq)

section Fan
variable {X I : Type} [LinearOrder X] [Fintype I] {N : ℕ} {F : Finset X → Prop} {ρ : X → I → ℝ} {t : Finset X → X → (I → ℝ) →ₗ[ℝ] ℝ} {ψ : (I → ℝ) → X → ℝ}
end Fan

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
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

include hF hW in
/-- the link of `g v_i` with all components -/
theorem lnkF_ok (g : W) : LnkF (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g) (ph cs i κ τ g) := by
  classical
  have hm : 1 ≤ m := by omega
  refine ⟨lnk_ok hM χ hm2 hst hP hs hF hW g, lnk_ok_dual hM χ hm2 hst hP hs hF hW g, fun A hA hu c d hcd x hx y hy => ?_, fun A hA hu a ha hau => lnk_sur hM χ hm2 hst hP hs hF hA hu ha hau⟩
  obtain ⟨F, h1, h2⟩ := (hF g).1.surjOn ⟨(mem_Fs hM χ hm hst).1 hA, hu⟩
  exact ph_dis hM χ hm2 hst hP hs hF hW h1 hcd (by rw [← lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx) (by rw [← lnk_star χ hm2 hP hs hF h1 h2 d]; exact hy)

theorem ptm (g : W) : PtM (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g) (ph cs i κ τ g) (pz hM χ hm2 hst hP hs hF hW g) :=
  ⟨pz_cont hM χ hm2 hst hP hs hF hW g, fun c => (Classical.choose_spec (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)).2⟩

/-- **F2 IN THE FAN OF LEVEL `m`: THE STAR OF `u = g v_i`.** One continuous function `y` on `{ψ_u > 0}` with `Re y = ψ_u` and `Q^A_u = y + T_A(p)` for EACH facet `A` at the point, `T_A = i t_A` explicit, continuous everywhere, `0` at `0`;
`(p, y)` is a homeomorphism from ALL of `{ψ_u > 0}` onto the product of the smaller fans and `{Re y > 0}` (`s` is the inverse) -/
theorem fibre (g : W) : ∃ (y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) (s : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ → (B →₀ ℝ) × (B →₀ ℝ)),
    ContinuousOn y {z | 0 < psiV χ st m z (LINKM.vt χ st m i g)} ∧
    (∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i g) → (y z).re = psiV χ st m z (LINKM.vt χ st m i g) ∧
      ∀ A A', (PP).At z A A' → (PP).QA A z (LINKM.vt χ st m i g) = y z + Complex.I * tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A fun c => pz hM χ hm2 hst hP hs hF hW g c z) ∧
    (∀ A, Continuous (tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A) ∧ tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A 0 = 0) ∧
    ContinuousOn s {q | 0 < q.2.re} ∧
    (∀ q, 0 < q.2.re → 0 < psiV χ st m (s q) (LINKM.vt χ st m i g) ∧ (∀ c, pz hM χ hm2 hst hP hs hF hW g c (s q) = q.1 c) ∧ y (s q) = q.2) ∧
    ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i g) → s (fun c => pz hM χ hm2 hst hP hs hF hW g c z, y z) = z := by
  classical
  have L := lnkF_ok hM χ hm2 hst hP hs hF hW g
  have hp := ptm hM χ hm2 hst hP hs hF hW g
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  have c1' := fun c => (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1
  have c2' := fun c => (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1
  obtain ⟨Y, hY1, hY2⟩ := fib L hp c1 c2 c2'
  -- a facet that contains `u`
  have hne : ∃ A ∈ (PP).F, LINKM.vt χ st m i g ∈ A := by
    obtain ⟨F, hFF⟩ : ∃ F : ∀ c, Set (Vx (P c)), ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m := by
      have : ∀ c, ∃ F, F ∈ Fcs (pchi χ (P c)) (s' c) m := fun c => by
        obtain ⟨A, B', h⟩ := (QQ c).at_ex 0
        exact ⟨_, (mem_Fs (hP.irr c) (pchi χ (P c)) (by omega) (hs c)).1 ((QQ c).lkF h.1).1⟩
      choose F hF' using this; exact ⟨F, hF'⟩
    obtain ⟨h1, h2⟩ := (hF g).1.mapsTo hFF
    obtain ⟨A, hA⟩ := fin_of hM χ hst h1 (by omega)
    exact ⟨A, (mem_Fs hM χ (by omega) hst).2 (hA ▸ h1), by rw [← Finset.mem_coe, hA]; exact h2⟩
  obtain ⟨s, s1, s2, s3⟩ := prod_chart L hp c1 c2 c1' c2' hY1 hY2 hne
  refine ⟨fun z => ((psiV χ st m z (LINKM.vt χ st m i g) : ℝ) : ℂ) + ((Y z : ℝ) : ℂ) * Complex.I, s, ?_, fun z hz => ⟨by simp, fun A A' h => ?_⟩, fun A => ⟨tA_cont c2' A, tA_zero A⟩, s1, fun q hq => ?_, fun z hz => ?_⟩
  · exact (Complex.continuous_ofReal.comp (c1 _)).continuousOn.add ((Complex.continuous_ofReal.comp_continuousOn hY1).mul continuousOn_const)
  · unfold PM.QA; rw [hY2 z hz A A' h]
    show ((psiV χ st m z (LINKM.vt χ st m i g) : ℝ) : ℂ) + _ = _
    push_cast; ring
  · obtain ⟨k1, k2, k3, k4⟩ := s2 q hq
    refine ⟨k1, k2, ?_⟩
    have k3 : psiV χ st m (s q) (LINKM.vt χ st m i g) = q.2.re := k3
    simp only [k3, k4, Complex.re_add_im]
  · have e : ((psiV χ st m z (LINKM.vt χ st m i g) : ℝ) : ℂ) + ((Y z : ℝ) : ℂ) * Complex.I = ⟨psiV χ st m z (LINKM.vt χ st m i g), Y z⟩ := by apply Complex.ext <;> simp
    simp only [e]; exact s3 z hz
end Conc
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
open Topology Filter
open _root_.FLATCHARTS hiding GH_one IsCrd LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X' E' : ι → Type} [∀ c, LinearOrder (X' c)] [∀ c, AddCommGroup (E' c)] [∀ c, Module ℝ (E' c)]
variable {P' : ∀ c, PM (X' c) (E' c)} {u : X} {κ : ∀ c, X' c → X}
end Abs
end FANVM
end

section

namespace FANVM
open _root_.FANVM hiding WF_F WF_V co_iff fibre flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n tA_n wallF_lk wall_mem y_n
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

section Act
variable {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'}
variable (hM' : IsIrreducible M') (χ' : Bicolouring cs') {st' : B' → B'} (hst' : ∀ i, F16.CoxeterSystem.geometricRepresentation cs' (Fw χ' χ'.order) (simpleRoot i) = -simpleRoot (st' i))

theorem WF_F (w : W') {A : Finset (Set ((ℤ × B') × (B' →₀ ℝ)))} (hA : A ∈ (MP hM' χ' hm2 hst').F) : WF cs' w A ∈ (MP hM' χ' hm2 hst').F := by
  refine (mem_Fs hM' χ' (by omega) hst').2 ?_
  unfold WF; rw [Finset.coe_image]; exact fcs_W χ' w ((mem_Fs hM' χ' (by omega) hst').1 hA)

theorem WF_V (w : W') {b : Set ((ℤ × B') × (B' →₀ ℝ))} (hb : b ∈ (MP hM' χ' hm2 hst').V) : Wa cs' w b ∈ (MP hM' χ' hm2 hst').V := by
  obtain ⟨A, h1, h2⟩ := Finset.mem_biUnion.1 hb
  exact PM.sub_V (WF_F hm2 hM' χ' hst' w h1) (Finset.mem_image_of_mem _ h2)

include hM' hm2 hst' in
/-- the coordinate functions of the second copy under `W` -/
theorem phi_W (w : W') (z : (B' →₀ ℝ) × (B' →₀ ℝ)) (b : Set ((ℤ × B') × (B' →₀ ℝ))) : phiV χ' st' m (FUSSRAY.wL cs' w z) (Wa cs' w b) = phiV χ' st' m z b := by
  obtain ⟨A, C, h⟩ := (MP hM' χ' hm2 hst').at_ex z
  obtain ⟨t1, -, t2⟩ := tr_W hM' χ' hm2 hst' w h
  by_cases hb : b ∈ C
  · exact (t2 b hb).1
  · refine (t1.2.2 _ fun h' => hb ?_).trans (h.2.2 _ hb).symm
    obtain ⟨b', h1, h2⟩ := Finset.mem_image.1 h'
    exact Wa_inj w h2 ▸ h1
end Act

section Stab
variable {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hfix : ρ cs w (TWM.fundW M i) = TWM.fundW M i) (hu : LINKM.Pts cs w u)

include hfix hu in
theorem lnk_n (g : W) (c : Fin r) (A : Finset Cl) : lnk χ hm2 hP hs i κ τ g c (WF cs (g * w * g⁻¹) A) = WF (pcs cs (P c)) (u c) (lnk χ hm2 hP hs i κ τ g c A) := by
  classical
  ext v
  unfold lnk WF
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h1, a, ha, h2⟩
    have hv : Wa (pcs cs (P c)) (u c) (Wa (pcs cs (P c)) (u c)⁻¹ v) = v := Wa_inv _ _
    refine ⟨Wa (pcs cs (P c)) (u c)⁻¹ v, ⟨WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ h1, ?_⟩, hv⟩
    have : Wa cs (g * w * g⁻¹) (ph cs i κ τ g c (Wa (pcs cs (P c)) (u c)⁻¹ v)) = Wa cs (g * w * g⁻¹) a := by rw [ph_n hfix hu, hv, h2]
    rw [Wa_inj _ this]; exact ha
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ h1, _, h2, ph_n hfix hu g c x⟩

include hfix hu in
/-- **INVARIANCE OF THE POINT MAPS**: `w' = g w g⁻¹` fixes `g v_i`, `u_c` are the parts of `w`; then `ψ_v(w' z) = ψ_v(z)` and `p_c(w' z) = u_c p_c(z)` -/
theorem pz_n (g : W) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i g)) :
    psiV χ st m (FUSSRAY.wL cs (g * w * g⁻¹) z) (LINKM.vt χ st m i g) = psiV χ st m z (LINKM.vt χ st m i g) ∧
      ∀ c, pz hM χ hm2 hst hP hs hF hW g c (FUSSRAY.wL cs (g * w * g⁻¹) z) = FUSSRAY.wL (pcs cs (P c)) (u c) (pz hM χ hm2 hst hP hs hF hW g c z) := by
  obtain ⟨A, C, h⟩ := (PP).at_ex z
  obtain ⟨t1, t2, -⟩ := tr_W hM χ hm2 hst (g * w * g⁻¹) h
  have huA : LINKM.vt χ st m i g ∈ A := by by_contra hn; exact hz.ne' (h.2.1 _ hn)
  have e1 := (t2 _ huA).1
  rw [vt_n χ hfix g] at e1
  have e1 : psiV χ st m (FUSSRAY.wL cs (g * w * g⁻¹) z) (LINKM.vt χ st m i g) = psiV χ st m z (LINKM.vt χ st m i g) := e1
  refine ⟨e1, fun c => ?_⟩
  obtain ⟨-, ⟨⟨B', b1⟩, b2⟩, -⟩ := (ptm hM χ hm2 hst hP hs hF hW g).rl c z hz A C h
  obtain ⟨r1, r2, -⟩ := tr_W (hP.irr c) (pchi χ (P c)) hm2 (hs c) (u c) b1
  refine (((ptm hM χ hm2 hst hP hs hF hW g).rl c _ (by rw [show (PP).psi _ _ = _ from e1]; exact hz) _ _ t1).2.2 _ ⟨⟨WF (pcs cs (P c)) (u c) B', ?_⟩, fun x hx => ?_⟩).symm
  · rw [lnk_n χ hm2 hP hs hfix hu]; exact r1
  · rw [lnk_n χ hm2 hP hs hfix hu] at hx ⊢
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    have hA : ph cs i κ τ g c x0 ∈ A := (Finset.mem_filter.1 hx0).2
    rw [(r2 x0 hx0).1, (r2 x0 hx0).2, ← ph_n hfix hu, (t2 _ hA).1, (t2 _ hA).2]
    exact b2 x0 hx0

include hfix hu in
/-- **INVARIANCE OF `t_A`**, at every point of the product of the smaller fans -/
theorem tA_n (g : W) (A : Finset Cl) (q : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) :
    tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) (WF cs (g * w * g⁻¹) A) (fun c => FUSSRAY.wL (pcs cs (P c)) (u c) (q c)) =
      tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A q := by
  classical
  unfold tA
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  refine Finset.sum_bij (fun b _ => Wa (pcs cs (P c)) (u c) b) (fun b hb => WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ hb) (fun b _ b' _ e => Wa_inj _ e) (fun b hb => ?_) fun b hb => ?_
  · exact ⟨Wa (pcs cs (P c)) (u c)⁻¹ b, WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ hb, Wa_inv _ _⟩
  · congr 1
    · have := gV_all (m := m) χ (st' := st) (g * w * g⁻¹) (A : Set Cl) (LINKM.vt χ st m i g) (ph cs i κ τ g c b)
      rw [vt_n χ hfix g, ph_n hfix hu] at this
      refine Eq.trans this.symm ?_
      show gV χ st m _ _ _ = gV χ st m ((A.image (Wa cs (g * w * g⁻¹)) : Finset Cl) : Set Cl) _ _
      rw [Finset.coe_image]
    · exact (phi_W hm2 (hP.irr c) (pchi χ (P c)) (hs c) (u c) (q c) b).symm

include hfix hu in
/-- **INVARIANCE OF THE FIBRE COORDINATE**: each `y` with `Q^A_v = y + i t_A(p)` for all facets has `y(w' z) = y(z)` -/
theorem y_n (g : W) {y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ}
    (hy : ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i g) → ∀ A A', (PP).At z A A' → (PP).QA A z (LINKM.vt χ st m i g) =
      y z + Complex.I * tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A fun c => pz hM χ hm2 hst hP hs hF hW g c z)
    {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i g)) : y (FUSSRAY.wL cs (g * w * g⁻¹) z) = y z := by
  obtain ⟨A, C, h⟩ := (PP).at_ex z
  obtain ⟨t1, t2, -⟩ := tr_W hM χ hm2 hst (g * w * g⁻¹) h
  have huA : LINKM.vt χ st m i g ∈ A := by by_contra hn; exact hz.ne' (h.2.1 _ hn)
  obtain ⟨e1, e2⟩ := pz_n hM χ hm2 hst hP hs hF hW hfix hu g hz
  have k1 := hy z hz A C h
  have k2 := hy _ (by rw [e1]; exact hz) _ _ t1
  simp only [e2] at k2
  rw [tA_n hM χ hm2 hst hP hs hfix hu g A fun c => pz hM χ hm2 hst hP hs hF hW g c z] at k2
  have k3 : (PP).QA (WF cs (g * w * g⁻¹) A) (FUSSRAY.wL cs (g * w * g⁻¹) z) (LINKM.vt χ st m i g) = (PP).QA A z (LINKM.vt χ st m i g) := by
    obtain ⟨a1, a2⟩ := t2 _ huA
    rw [vt_n χ hfix g] at a1 a2
    unfold PM.QA; rw [a1, a2]
  rw [k3, k1] at k2
  exact (add_right_cancel k2).symm
end Stab
end Conc
end FANVM
end
end K1
