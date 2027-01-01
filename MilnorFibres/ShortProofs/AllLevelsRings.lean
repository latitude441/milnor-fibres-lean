/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.ChainPath
import all Library.MilnorSteps.InnConst
import all Library.MilnorSteps.PlFct
import all Library.MilnorSteps.ProdInvOm
import all Library.MilnorSteps.QuoHty
import all Library.MilnorSteps.WallVal
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.FlatOfCoord
import all Library.MilnorTools.PerRegOfHolFormm
import all Library.MilnorTools.ReDual
public import MilnorFibres.ShortProofs.AllLevelsFixedVertex

@[expose] public section

/-!
# The ring of facets round a cone of codimension two, and the walk from a facet to its image, for every level `m ≥ 1`

The proofs below are those of the theorems for `m ≥ 2` with the same names (without `LV1.`), with the changes that `m = 1` needs. They are steps for `AppendixAllLevels.lean` and `RetractAllLevels.lean`, which have the statements and the words. At `m = 1` the ring and the walk stay in the first window and end with the last step.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

port_deps PLZ5.ringC PLZ5.ring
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
open _root_.FIVEFLIPS hiding UNIT_FIVEFLIPS1 UNIT_FIVEFLIPS2 flip1 flip2 next_ex next_link unitProof_FIVEFLIPS1 unitProof_FIVEFLIPS2
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.FNUM hiding num_hi num_lo step_dn step_up unitProof_F5
open K1.FNUM

open _root_.PLZ5 hiding norm_one
open TUBE (WallC WallF)
open STARM (Lst SU J_ex SU_uniq)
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
local notation "PP" => MP hM χ hm2 hst
include hM hst hm2 in
theorem ringC {k : B} (hk : χ.colour k = true) :
    aC cs χ st m k 0 = lC cs χ st m ∧ (∀ l, aC cs χ st m k (m + 1) l = Wa cs (cs.simple k) (lC cs χ st m l)) ∧
    ∀ p ≤ m, ∃ c : Cl → ℝ, (∀ l, l ≠ k → c (lC cs χ st m l) = if m / 2 + p = m then Gam M l k else 0) ∧
      vs (aC cs χ st m k p) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k p)) (aC cs χ st m k p) ∧ vs (aC cs χ st m k (p + 1)) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k (p + 1))) (aC cs χ st m k (p + 1)) ∧
      FANVM.Flp PP true (vs (aC cs χ st m k p)) (aC cs χ st m k p k) (aC cs χ st m k (p + 1) k) (vs (aC cs χ st m k (p + 1))) c := by
  classical
  have hm : 1 ≤ m := by omega
  have hh := PERC.two_h hM χ
  have hL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have csh : ∀ x y, cl χ st m (shk χ st m 1 x) (sgv (m : ℤ) y) = cl χ st m x y := fun x y => by have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  have dnsh : ∀ p x, shk χ st m 1 ((dn χ st)^[p] x) = (dn χ st)^[p] (shk χ st m 1 x) := fun p => by
    induction p with
    | zero => intro x; rfl
    | succ p ih => intro x; rw [Function.iterate_succ_apply', sh_dn hM χ hst, ih, Function.iterate_succ_apply']
  have dnup : ∀ p q x, p ≤ q → (dn χ st)^[p] ((up χ st)^[q] x) = (up χ st)^[q - p] x := fun p q x h => by
    rw [show (up χ st)^[q] x = (up χ st)^[p] ((up χ st)^[q - p] x) by rw [← Function.iterate_add_apply]; congr 2; omega]
    exact (Function.LeftInverse.iterate (dn_up hM χ hst) p) _
  have ssq : ∀ x, ρ cs (cs.simple k) (ρ cs (cs.simple k) x) = x := fun x => by rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one]; rfl
  have sfix : ∀ l, l ≠ k → ρ cs (cs.simple k) (ω l) = ω l := fun l hl => by rw [om_si hM χ, ite_eq_right hl.symm]
  have hdm : m / 2 < m := by omega
  have v0 : ∀ l, lv χ (0, l) = ω l := fun l => LINKM.lv0 χ l
  have vm : ∀ l, χ.colour l = true → lv χ (-1, l) = ρ cs (cs.simple l) (ω l) := fun l hl => by
    rw [lvd]
    have : Fw χ (-1) = (χ.prod true)⁻¹ := by unfold Fw; norm_num
    rw [this, prod_inv_om hM χ true l hl]
  have vp : ∀ l, χ.colour l = true → lv χ (1, l) = ω l := fun l hl => by rw [LINKM.lv1, prod_om hM χ, ite_eq_right (by rw [hl]; decide)]
  have g1w : ∀ l, ρ cs (g1 χ) (ω l) = if χ.colour l = true then ρ cs (cs.simple l) (ω l) else ω l := fun l => by unfold g1; rw [prod_om hM χ]
  have g1m : ∀ l, χ.colour l = true → ρ cs (g1 χ) (lv χ (-1, l)) = ω l := fun l hl => g_lv χ (Or.inr ⟨rfl, hl⟩) hM
  have vO0 : ∀ l, χ.colour l = false → vO cs χ st m l = cl χ st m (0, l) (ω l) := fun l hl => by rw [vO_eq]; unfold LINKM.va; rw [hl]; rfl
  have lCf : ∀ l, χ.colour l = false → lC cs χ st m l = cl χ st m (0, l) (ω l) := fun l hl => by unfold lC; rw [hl, ← vO0 l hl]; rfl
  have lCt : ∀ l, χ.colour l = true → lC cs χ st m l = cl χ st m ((dn χ st)^[m / 2] (-1, l)) (sgv (m / 2 : ℕ) (ω l)) := fun l hl => by unfold lC; rw [ite_eq_left hl]
  have lCt' : ∀ l, χ.colour l = true → lC cs χ st m l = cl χ st m ((up χ st)^[m - m / 2] (1, l)) (sgv (m - m / 2 : ℕ) (ω l)) := fun l hl => by
    rw [lCt l hl, ← csh ((dn χ st)^[m / 2] (-1, l)), dnsh, LINKM.sh_m1 hM χ hm hst hl, dnup _ _ _ hdm.le]
    congr 1
    rw [sgv_sg, sgv_sg, sgv_sg, smul_smul]; congr 1
    have h2 : sg ((m / 2 : ℕ) : ℤ) * sg ((m / 2 : ℕ) : ℤ) = 1 := sg_sq _
    rw [show sg (m : ℤ) = sg (((m / 2 : ℕ) : ℤ) + ((m - m / 2 : ℕ) : ℤ)) by congr 1; omega, sg_add]
    linear_combination (sg ((m - m / 2 : ℕ) : ℤ)) * h2
  have hkl : ∀ l, χ.colour l = false → l ≠ k := fun l hl e => by rw [e, hk] at hl; exact Bool.noConfusion hl
  have tE : ∀ (a : ℕ) l, ((dn χ st)^[a] (-1, l)).1 = -1 - (a : ℤ) * χ.order := fun a l => by rw [(TUBE.dn_it hM χ hst a (-1, l)).1]
  have tU : ∀ (a : ℕ) l, ((up χ st)^[a] (1, l)).1 = 1 + (a : ℤ) * χ.order := fun a l => by rw [(LINKM.up_it hM χ hst a (1, l)).1]
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · funext l; unfold aC; split_ifs with h
    · subst h; rw [lCt l hk]; unfold wC'; rw [ite_eq_left (by omega)]; rfl
    · rfl
  · intro l; unfold aC; split_ifs with h
    · subst h; rw [lCt l hk, Wa_cl]; unfold wC'
      rw [ite_eq_right (by omega), show m / 2 + (m + 1) - (m + 1) = m / 2 by omega, sgv_sg, sgv_sg, map_smul]
    · cases hc : χ.colour l
      · rw [lCf l hc, Wa_cl, sfix l h]
      · rw [lCt l hc, Wa_cl, sgv_sg, map_smul, sfix l h]
  have key : ∀ (s : ℤ) (x x' : B → ℤ × B) (g : W) (c : B → ℝ), IsP χ st x → IsP χ st x' → (∀ l, s ≤ (x l).1 ∧ (x l).1 ≤ s + Lp χ m - 1) → (∀ l, s ≤ (x' l).1 ∧ (x' l).1 ≤ s + Lp χ m - 1) → (∀ l, l ≠ k → x' l = x l) → (x k).1 = s → (x' k).1 ≤ s + χ.order →
      dv χ (x' k) = -dv χ (x k) + ∑ i ∈ Finset.univ.filter (· ∉ ({k} : Finset B)), c i • dv χ (x i) → (∀ i, i ≠ k → c i ≠ 0 → (x i).1 ≤ (x' k).1) → pv cs χ st m g x = aC cs χ st m k (p + 1) → pv cs χ st m g x' = aC cs χ st m k p →
      (∀ l, l ≠ k → c l = if m / 2 + p = m then Gam M l k else 0) → ∃ c : Cl → ℝ, (∀ l, l ≠ k → c (lC cs χ st m l) = if m / 2 + p = m then Gam M l k else 0) ∧
      vs (aC cs χ st m k p) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k p)) (aC cs χ st m k p) ∧ vs (aC cs χ st m k (p + 1)) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k (p + 1))) (aC cs χ st m k (p + 1)) ∧
      FANVM.Flp PP true (vs (aC cs χ st m k p)) (aC cs χ st m k p k) (aC cs χ st m k (p + 1) k) (vs (aC cs χ st m k (p + 1))) c := by
    intro s x x' g c h1 h2 h3 h4 h5 h6 h7 h8 h9 e1 e2 h10
    obtain ⟨z1, z2⟩ := pl_cmp hM χ hst h1 h3
    obtain ⟨z3, z4⟩ := pl_cmp hM χ hst h2 h4
    let c' : Cl → ℝ := fun v => ∑ l, if lC cs χ st m l = v then c l else 0
    have hc' : ∀ l, c' (lC cs χ st m l) = c l := fun l => by
      show ∑ l', (if lC cs χ st m l' = lC cs χ st m l then c l' else 0) = c l
      rw [Finset.sum_eq_single l (fun i _ hi => ite_eq_right fun e => hi ((lC_inj hM χ hm2 hst).1 e)) fun h => absurd (Finset.mem_univ l) h, ite_eq_left rfl]
    have hal : ∀ l, l ≠ k → pv cs χ st m g x l = lC cs χ st m l := fun l hl => by rw [e1]; unfold aC; rw [ite_eq_right hl]
    obtain ⟨f1, f2, f3, f4, f5⟩ := pl_flp hM χ hm2 hst z1 z2 z3 z4 g h5 h6 h7 h8 h9 (c' := c') fun l hl => by rw [hal l hl, hc']
    rw [e1] at f1 f2 f5; rw [e2] at f3 f4 f5
    exact ⟨c', fun l hl => by rw [hc', h10 l hl], f3, f4, f1, f2, f5⟩
  have rel0 : ∀ (q : ℕ) (x : B → ℤ × B), dv χ ((dn χ st)^[q] (-1, k)) = -dv χ ((dn χ st)^[q + 1] (-1, k)) + ∑ i ∈ Finset.univ.filter (· ∉ ({k} : Finset B)), (0 : ℝ) • dv χ (x i) := fun q x => by
    simp only [zero_smul, Finset.sum_const_zero, add_zero]; rw [Function.iterate_succ_apply', dv_dn hM χ hst, neg_neg]
  let xE : ℤ × B → B → ℤ × B := fun b l => if l = k then b else if χ.colour l = true then (dn χ st)^[m / 2] (-1, l) else (0, l)
  let xL : ℤ × B → B → ℤ × B := fun b l => if l = k then b else if χ.colour l = true then (up χ st)^[m - m / 2] (1, l) else (0, l)
  have bk0 : ∀ q : ℕ, (∃ a : ℕ, (dn χ st)^[q] (-1, k) = (dn χ st)^[a] (-1, k)) ∨ ∃ b : ℕ, (dn χ st)^[q] (-1, k) = (up χ st)^[b] (1, k) := fun q => Or.inl ⟨q, rfl⟩
  have pE : ∀ b, ((∃ a : ℕ, b = (dn χ st)^[a] (-1, k)) ∨ ∃ a : ℕ, b = (up χ st)^[a] (1, k)) → IsP χ st (xE b) := fun b hb l => by
    have e0 : xE b l = if l = k then b else if χ.colour l = true then (dn χ st)^[m / 2] (-1, l) else (0, l) := rfl
    rw [e0]
    by_cases h : l = k
    · subst h; right; simp only [ite_true]; exact ⟨hk, hb⟩
    · cases hc : χ.colour l
      · left; simp [h]
      · right; simp only [h, ite_false, ite_true, true_and]; exact Or.inl ⟨_, rfl⟩
  have pL : ∀ b, ((∃ a : ℕ, b = (dn χ st)^[a] (-1, k)) ∨ ∃ a : ℕ, b = (up χ st)^[a] (1, k)) → IsP χ st (xL b) := fun b hb l => by
    have e0 : xL b l = if l = k then b else if χ.colour l = true then (up χ st)^[m - m / 2] (1, l) else (0, l) := rfl
    rw [e0]
    by_cases h : l = k
    · subst h; right; simp only [ite_true]; exact ⟨hk, hb⟩
    · cases hc : χ.colour l
      · left; simp [h]
      · right; simp only [h, ite_false, ite_true, true_and]; exact Or.inr ⟨_, rfl⟩
  have wE : ∀ (b : ℤ × B) (s : ℤ), s ≤ b.1 ∧ b.1 ≤ s + Lp χ m - 1 → s ≤ -1 - ((m / 2 : ℕ) : ℤ) * χ.order → 0 ≤ s + Lp χ m - 1 → ∀ l, s ≤ (xE b l).1 ∧ (xE b l).1 ≤ s + Lp χ m - 1 := fun b s h1 h2 h3 l => by
    have h4 : (0 : ℤ) ≤ ((m / 2 : ℕ) : ℤ) * χ.order := by positivity
    show s ≤ (if _ then _ else _ : ℤ × B).1 ∧ (if _ then _ else _ : ℤ × B).1 ≤ _
    split_ifs
    · exact h1
    · rw [tE]; omega
    · dsimp only; omega
  have wL : ∀ (b : ℤ × B) (s : ℤ), s ≤ b.1 ∧ b.1 ≤ s + Lp χ m - 1 → s ≤ 0 → 1 + ((m - m / 2 : ℕ) : ℤ) * χ.order ≤ s + Lp χ m - 1 → ∀ l, s ≤ (xL b l).1 ∧ (xL b l).1 ≤ s + Lp χ m - 1 := fun b s h1 h2 h3 l => by
    have h4 : (0 : ℤ) ≤ ((m - m / 2 : ℕ) : ℤ) * χ.order := by positivity
    show s ≤ (if _ then _ else _ : ℤ × B).1 ∧ (if _ then _ else _ : ℤ × B).1 ≤ _
    split_ifs
    · exact h1
    · rw [tU]; omega
    · dsimp only; omega
  have oE : ∀ (g : W) (b : ℤ × B) (q : ℕ), (∀ l, l ≠ k → χ.colour l = true → ρ cs g (lv χ (-1, l)) = ω l) → (∀ l, χ.colour l = false → ρ cs g (ω l) = ω l) → cl χ st m b (ρ cs g (lv χ b)) = wC' cs χ st m k q → pv cs χ st m g (xE b) = aC cs χ st m k q := fun g b q h1 h2 h3 => by
    funext l; unfold pv aC; show cl χ st m (if _ then _ else _) (ρ cs g (lv χ (if _ then _ else _))) = _
    split_ifs with h h'
    · exact h3
    · rw [lCt l h', lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, h1 l h h']
    · rw [lCf l (by simpa using h'), v0, h2 l (by simpa using h')]
  have oL : ∀ (b : ℤ × B) (q : ℕ), cl χ st m b (lv χ b) = wC' cs χ st m k q → pv cs χ st m (1 : W) (xL b) = aC cs χ st m k q := fun b q h3 => by
    have h1 : ∀ x, ρ cs (1 : W) x = x := fun x => by rw [map_one]; rfl
    funext l; unfold pv aC; rw [h1]; show cl χ st m (if _ then _ else _) (lv χ (if _ then _ else _)) = _
    split_ifs with h h'
    · exact h3
    · rw [lCt' l h', LINKM.lv_it hM χ hst, vp l h']
    · rw [lCf l (by simpa using h'), v0]
  have sE : ∀ b b' l, l ≠ k → xE b' l = xE b l := fun b b' l h => by show (if _ then _ else _) = (if _ then _ else _); rw [ite_eq_right h, ite_eq_right h]
  have sL : ∀ b b' l, l ≠ k → xL b' l = xL b l := fun b b' l h => by show (if _ then _ else _) = (if _ then _ else _); rw [ite_eq_right h, ite_eq_right h]
  have kE : ∀ b, xE b k = b := fun b => ite_eq_left rfl
  have kL : ∀ b, xL b k = b := fun b => ite_eq_left rfl
  have hmh : ∀ a b : ℕ, a ≤ b → (a : ℤ) * χ.order ≤ b * χ.order := fun a b h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have j0 : (0 : ℤ) ≤ m * χ.order := by positivity
  have hnn : ∀ a : ℕ, (0 : ℤ) ≤ (a : ℤ) * χ.order := fun a => by positivity
  have hsu : ∀ a : ℕ, ((a + 1 : ℕ) : ℤ) * χ.order = a * χ.order + χ.order := fun a => by push_cast; ring
  rcases Nat.lt_trichotomy (m / 2 + p) m with hn | hn | hn
  ·
    set n := m / 2 + p with hnd
    have j1 := hmh (m / 2) (n + 1) (by omega)
    have j2 := hmh (n + 1) m (by omega)
    have j3 := hsu n
    have j4 := hnn n
    refine key (-1 - ((n + 1 : ℕ) : ℤ) * χ.order) (xE ((dn χ st)^[n + 1] (-1, k))) (xE ((dn χ st)^[n] (-1, k))) (g1 χ) (fun _ => 0) (pE _ (bk0 _)) (pE _ (bk0 _)) (wE _ _ (by rw [tE]; omega) (by omega) (by omega)) (wE _ _ (by rw [tE]; omega) (by omega) (by omega))
      (sE _ _) (by rw [kE, tE]) (by rw [kE, tE]; omega) (by rw [kE, kE]; exact rel0 n _) (fun i _ h => absurd rfl h) (oE _ _ _ (fun l _ h => g1m l h) (fun l h => by rw [g1w, ite_eq_right (by rw [h]; decide)]) ?_) (oE _ _ _ (fun l _ h => g1m l h) (fun l h => by rw [g1w, ite_eq_right (by rw [h]; decide)]) ?_) (fun l _ => by rw [ite_eq_right (by omega)])
    · unfold wC'; rw [← add_assoc, ← hnd, ite_eq_left (by omega), lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g1m k hk]
    · unfold wC'; rw [← hnd, ite_eq_left (by omega), lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g1m k hk]
  ·
    rcases (show m = 1 ∨ 2 ≤ m by omega) with h1m | h2m
    · -- level one: the labels stay in the first window, and the element of `W` is `g₁ s_k`
      have e2 : m / 2 = 0 := by omega
      have e3 : (m : ℤ) * χ.order = χ.order := by rw [h1m]; simp
      have e4 : ((m / 2 : ℕ) : ℤ) * χ.order = 0 := by rw [e2]; simp
      have gk : ∀ x, ρ cs (g1 χ * cs.simple k) x = ρ cs (g1 χ) (ρ cs (cs.simple k) x) := fun x => by rw [map_mul]; rfl
      have sl : ∀ l, l ≠ k → χ.colour l = true → ρ cs (cs.simple k) (ρ cs (cs.simple l) (ω l)) = ρ cs (cs.simple l) (ω l) := fun l hl hc => by
        have hcc : cs.simple k * cs.simple l = cs.simple l * cs.simple k := by
          have h2 : (cs.simple k * cs.simple l) ^ 2 = 1 := by
            have := cs.simple_mul_simple_pow k l
            rwa [F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hl.symm (hk.trans hc.symm)] at this
          have h4 : (cs.simple k * cs.simple l) * (cs.simple k * cs.simple l) = 1 := by rw [← pow_two]; exact h2
          have h3 := eq_inv_of_mul_eq_one_left h4
          rwa [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h3
        rw [← Module.End.mul_apply, ← map_mul, hcc, map_mul, Module.End.mul_apply, sfix l hl]
      have f1 : ∀ l, l ≠ k → χ.colour l = true → ρ cs (g1 χ * cs.simple k) (lv χ (-1, l)) = ω l := fun l hl hc => by
        rw [gk, vm l hc, sl l hl hc, ← vm l hc, g1m l hc]
      have f2 : ∀ l, χ.colour l = false → ρ cs (g1 χ * cs.simple k) (ω l) = ω l := fun l hc => by
        rw [gk, sfix l (hkl l hc), g1w, ite_eq_right (by rw [hc]; decide)]
      have f3 : ρ cs (g1 χ * cs.simple k) (lv χ (-1, k)) = ρ cs (cs.simple k) (ω k) := by
        rw [gk, vm k hk, ssq, g1w, ite_eq_left hk]
      have f4 : ρ cs (g1 χ * cs.simple k) (lv χ (1, k)) = ω k := by
        rw [gk, vp k hk, ← vm k hk, g1m k hk]
      refine key (-1) (xE (-1, k)) (xE (1, k)) (g1 χ * cs.simple k) (fun i => if χ.colour i = false then Gam M i k else 0) (pE _ (Or.inl ⟨0, rfl⟩)) (pE _ (Or.inr ⟨0, rfl⟩)) (wE _ _ (by dsimp only; omega) (by omega) (by omega)) (wE _ _ (by dsimp only; omega) (by omega) (by omega))
        (sE _ _) (by rw [kE]) (by rw [kE]; dsimp only; omega) ?_ (fun i hi h => ?_) (oE _ _ _ f1 f2 ?_) (oE _ _ _ f1 f2 ?_) (fun l hl => ?_)
      · rw [kE, kE, rel_G hM χ hm2 hst hk]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≠ k := by simpa using hi
        by_cases hc : χ.colour i = false
        · have : xE (-1, k) i = (0, i) := by show (if _ then _ else _) = _; rw [ite_eq_right hi', ite_eq_right (by rw [hc]; decide)]
          rw [this]
        · rw [ite_eq_right hc, zero_smul, zero_smul]
      · have hc : χ.colour i = false := by by_contra hc; exact h (ite_eq_right hc)
        have : xE (-1, k) i = (0, i) := by show (if _ then _ else _) = _; rw [ite_eq_right hi, ite_eq_right (by rw [hc]; decide)]
        rw [this, kE]; norm_num
      · rw [f3]; unfold wC'; rw [ite_eq_right (by omega), show m / 2 + (p + 1) - (m + 1) = 0 by omega]; simp [sgv]
      · rw [f4]; unfold wC'; rw [ite_eq_left (by omega), hn, ← csh ((dn χ st)^[m] (-1, k)), dnsh, LINKM.sh_m1 hM χ hm hst hk, dnup _ _ _ le_rfl, Nat.sub_self]
        rw [sgv_sg, sgv_sg, smul_smul, sg_sq, one_smul]; rfl
      · rw [ite_eq_left hn]
        cases hc : χ.colour l
        · rfl
        · rw [gam_col χ l k hl (hc.trans hk.symm)]; rfl
    ·
      have j1 := hmh (m - m / 2 + 1) m (by omega)
      have j2 := hsu (m - m / 2)
      have j3 := hnn (m - m / 2)
      refine key (-1) (xL (-1, k)) (xL (1, k)) 1 (fun i => if χ.colour i = false then Gam M i k else 0) (pL _ (Or.inl ⟨0, rfl⟩)) (pL _ (Or.inr ⟨0, rfl⟩)) (wL _ _ (by dsimp only; omega) (by norm_num) (by omega)) (wL _ _ (by dsimp only; omega) (by norm_num) (by omega))
        (sL _ _) (by rw [kL]) (by rw [kL]; dsimp only; omega) ?_ (fun i hi h => ?_) (oL _ _ ?_) (oL _ _ ?_) (fun l hl => ?_)
      · rw [kL, kL, rel_G hM χ hm2 hst hk]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≠ k := by simpa using hi
        by_cases hc : χ.colour i = false
        · have : xL (-1, k) i = (0, i) := by show (if _ then _ else _) = _; rw [ite_eq_right hi', ite_eq_right (by rw [hc]; decide)]
          rw [this]
        · rw [ite_eq_right hc, zero_smul, zero_smul]
      · have hc : χ.colour i = false := by by_contra hc; exact h (ite_eq_right hc)
        have : xL (-1, k) i = (0, i) := by show (if _ then _ else _) = _; rw [ite_eq_right hi, ite_eq_right (by rw [hc]; decide)]
        rw [this, kL]; norm_num
      · unfold wC'; rw [ite_eq_right (by omega), show m / 2 + (p + 1) - (m + 1) = 0 by omega, vm k hk]; simp [sgv]
      · unfold wC'; rw [ite_eq_left (by omega), hn, vp k hk, ← csh ((dn χ st)^[m] (-1, k)), dnsh, LINKM.sh_m1 hM χ hm hst hk, dnup _ _ _ le_rfl, Nat.sub_self]
        rw [sgv_sg, sgv_sg, smul_smul, sg_sq, one_smul]; rfl
      · rw [ite_eq_left hn]
        cases hc : χ.colour l
        · rfl
        · rw [gam_col χ l k hl (hc.trans hk.symm)]; rfl
  ·
    obtain ⟨r, hr⟩ : ∃ r, m / 2 + p = m + 1 + r := ⟨_, (Nat.add_sub_cancel' hn).symm⟩
    have hr1 : m / 2 + p - (m + 1) = r := by omega
    have hr2 : m / 2 + (p + 1) - (m + 1) = r + 1 := by omega
    have j2 := hmh (r + 1) (m / 2) (by omega)
    have j3 := hsu r
    have j9 := hnn r
    have j10 := hnn (m - m / 2)
    have j4 := hmh (m / 2) m (by omega)
    have w1 : wC' cs χ st m k (p + 1) = cl χ st m ((dn χ st)^[r + 1] (-1, k)) (sgv (r + 1 : ℕ) (ρ cs (cs.simple k) (ω k))) := by unfold wC'; rw [ite_eq_right (by omega), hr2]
    have w0 : wC' cs χ st m k p = cl χ st m ((dn χ st)^[r] (-1, k)) (sgv (r : ℕ) (ρ cs (cs.simple k) (ω k))) := by unfold wC'; rw [ite_eq_right (by omega), hr1]
    rcases Nat.lt_or_ge (r + 1) (m / 2) with hr3 | hr3
    · have j5 := hmh (m - m / 2 + 1) (m - (r + 1)) (by omega)
      have j6 := hsu (m - m / 2)
      have j7 : ((m - (r + 1) : ℕ) : ℤ) * χ.order = m * χ.order - ((r + 1 : ℕ) : ℤ) * χ.order := by rw [Nat.cast_sub (by omega)]; ring
      have j8 : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) * χ.order := by positivity
      refine key (-1 - ((r + 1 : ℕ) : ℤ) * χ.order) (xL ((dn χ st)^[r + 1] (-1, k))) (xL ((dn χ st)^[r] (-1, k))) 1 (fun _ => 0) (pL _ (bk0 _)) (pL _ (bk0 _)) (wL _ _ (by rw [tE]; omega) (by omega) (by omega)) (wL _ _ (by rw [tE]; omega) (by omega) (by omega))
        (sL _ _) (by rw [kL, tE]) (by rw [kL, tE]; omega) (by rw [kL, kL]; exact rel0 r _) (fun i _ h => absurd rfl h) (oL _ _ ?_) (oL _ _ ?_) (fun l _ => by rw [ite_eq_right (by omega)])
      · rw [w1, lv_dnit hM χ hst, vm k hk]
      · rw [w0, lv_dnit hM χ hst, vm k hk]
    · have hr4 : m / 2 = r + 1 := by omega
      have g3 : ∀ l, l ≠ k → χ.colour l = true → ρ cs (cs.simple k * g1 χ) (lv χ (-1, l)) = ω l := fun l hl h => by rw [map_mul, Module.End.mul_apply, g1m l h, sfix l hl]
      have g4 : ∀ l, χ.colour l = false → ρ cs (cs.simple k * g1 χ) (ω l) = ω l := fun l h => by rw [map_mul, Module.End.mul_apply, g1w, ite_eq_right (by rw [h]; decide), sfix l (hkl l h)]
      have g5 : ρ cs (cs.simple k * g1 χ) (lv χ (-1, k)) = ρ cs (cs.simple k) (ω k) := by rw [map_mul, Module.End.mul_apply, g1m k hk]
      refine key (-1 - ((r + 1 : ℕ) : ℤ) * χ.order) (xE ((dn χ st)^[r + 1] (-1, k))) (xE ((dn χ st)^[r] (-1, k))) (cs.simple k * g1 χ) (fun _ => 0) (pE _ (bk0 _)) (pE _ (bk0 _)) (wE _ _ (by rw [tE]; omega) (by rw [hr4]) (by omega)) (wE _ _ (by rw [tE]; omega) (by rw [hr4]) (by omega))
        (sE _ _) (by rw [kE, tE]) (by rw [kE, tE]; omega) (by rw [kE, kE]; exact rel0 r _) (fun i _ h => absurd rfl h) (oE _ _ _ g3 g4 ?_) (oE _ _ _ g3 g4 ?_) (fun l _ => by rw [ite_eq_right (by omega)])
      · rw [w1, lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g5]
      · rw [w0, lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g5]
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
open _root_.HOMEON hiding at_W lab off_open psi_W pt_ex symW
open K1.HOMEON
open _root_.CONFN hiding Gp
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open K1.ENDN
open _root_.EXTENDM hiding QL_lin UNIT_EXTENDM aff_tr aff_ze al ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero pv ray_good real_id rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow
open K1.EXTENDM
open _root_.FIVEFLIPS hiding UNIT_FIVEFLIPS1 UNIT_FIVEFLIPS2 flip1 flip2 next_ex next_link unitProof_FIVEFLIPS1 unitProof_FIVEFLIPS2
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.FNUM hiding num_hi num_lo step_dn step_up unitProof_F5
open K1.FNUM

open _root_.PLZ5 hiding norm_one
open TUBE (WallC WallF)

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))
include hM hst hm2 in
theorem ring (j : B) :
    (∀ p ≤ m, WallF χ st m (Set.range (lR cs χ st m j (p + 1))) (Set.range (lR cs χ st m j p)) (wR cs χ st m j (p + 1)) (wR cs χ st m j p) (cR cs χ st m j p)) ∧
    wR cs χ st m j 0 = vO cs χ st m j ∧ wR cs χ st m j (m + 1) = Wa cs (cs.simple j) (vO cs χ st m j) ∧ ∀ l, l ≠ j → Wa cs (cs.simple j) (vO cs χ st m l) = vO cs χ st m l := by
  classical
  have hm : 1 ≤ m := by omega
  have hh := PERC.two_h hM χ
  have hL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have hmh : (2 : ℤ) ≤ m * χ.order := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have va1 : ∀ l, LINKM.va χ l = if χ.colour l = true then (-1, l) else (0, l) := fun l => by unfold LINKM.va; rfl
  have vat : ∀ l, (LINKM.va χ l).1 = -1 ∨ (LINKM.va χ l).1 = 0 := fun l => by rw [va1]; split_ifs <;> simp
  have va2 : ∀ l, (LINKM.va χ l).2 = l := fun l => by rw [va1]; split_ifs <;> rfl
  have glv : ∀ l, ρ cs (g1 χ) (lv χ (LINKM.va χ l)) = ω l := fun l => by
    rw [va1]; split_ifs with h
    · exact g_lv χ (Or.inr ⟨rfl, h⟩) hM
    · exact g_lv χ (Or.inl ⟨rfl, by simpa using h⟩) hM
  have sfix : ∀ l, l ≠ j → ρ cs (cs.simple j) (ω l) = ω l := fun l hl => by rw [om_si hM χ, ite_eq_right hl.symm]
  have ssq : ∀ x, ρ cs (cs.simple j) (ρ cs (cs.simple j) x) = x := fun x => by rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one]; rfl
  have sgm : ∀ x : V, sgv (m : ℤ) (sgv (m : ℤ) x) = x := fun x => by rw [sgv_sg, sgv_sg, smul_smul, sg_sq, one_smul]
  have csh : ∀ x y, cl χ st m (shk χ st m 1 x) (sgv (m : ℤ) y) = cl χ st m x y := fun x y => by have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  have dnsh : ∀ p x, shk χ st m 1 ((dn χ st)^[p] x) = (dn χ st)^[p] (shk χ st m 1 x) := fun p => by
    induction p with
    | zero => intro x; rfl
    | succ p ih => intro x; rw [Function.iterate_succ_apply', sh_dn hM χ hst, ih, Function.iterate_succ_apply']
  have dnup : ∀ p q x, p ≤ q → (dn χ st)^[p] ((up χ st)^[q] x) = (up χ st)^[q - p] x := fun p q x h => by
    rw [show (up χ st)^[q] x = (up χ st)^[p] ((up χ st)^[q - p] x) by rw [← Function.iterate_add_apply]; congr 2; omega]
    exact (Function.LeftInverse.iterate (dn_up hM χ hst) p) _
  have wsj : ∀ l, l ≠ j → Wa cs (cs.simple j) (vO cs χ st m l) = vO cs χ st m l := fun l hl => by rw [vO_eq, Wa_cl, sfix l hl]
  let J : Set (ℤ × B) := Joint χ st m (-1) ∅
  have hJ : IsCl χ st m J := joint_cl hM χ hm hst (-1) ∅
  have vaP : ∀ l, IsPl χ (LINKM.va χ l) := fun l => by rw [va1]; unfold IsPl; split_ifs with h <;> simp [h]
  have vaJ : ∀ l, LINKM.va χ l ∈ J := fun l => ⟨_, vaP l, by rcases vat l with h | h <;> rw [h]; exacts [Or.inr (Or.inl ⟨rfl, fun h => h⟩), Or.inl rfl], SL_refl χ _⟩
  have vaN : ∀ l, l ≠ j → ¬ SL χ st m (LINKM.va χ j) (LINKM.va χ l) := fun l hl h => by
    have := SL_win hM χ h (by rcases vat l with h1 | h1 <;> rcases vat j with h2 | h2 <;> rw [h1, h2] <;> omega) (by rcases vat l with h1 | h1 <;> rcases vat j with h2 | h2 <;> rw [h1, h2] <;> omega)
    exact hl (by rw [← va2 l, ← this, va2])
  have vaR : ∀ q l, l ≠ j → LINKM.va χ l ∈ Rpl χ st m J (LINKM.va χ j) q := fun q l hl => Or.inl ⟨vaJ l, vaN l hl⟩
  have injl : ∀ (f : B → ℤ × B) (x : ℤ × B), Function.Injective f → (∀ l, l ≠ j → f l ≠ x) → Function.Injective fun l => if l = j then x else f l := fun f x hf h l l' e => by
    dsimp only at e
    split_ifs at e with h1 h2 h2
    · rw [h1, h2]
    · exact absurd e.symm (h _ h2)
    · exact absurd e (h _ h1)
    · exact hf e
  have vai : Function.Injective (LINKM.va χ) := fun l l' e => by rw [← va2 l, ← va2 l', e]
  have rg : ∀ {f f' : B → Cl}, (∀ l, f l = f' l) → Set.range f = Set.range f' := fun h => congrArg Set.range (funext h)
  cases hj : χ.colour j
  ·
    have hvj : LINKM.va χ j = (0, j) := by rw [va1, hj]; rfl
    obtain ⟨-, h1, h2, c, h3, h4, h5⟩ := (FNUM.unitProof_F5 B W M cs hM χ m hm st hst (-1) j).2 (by unfold IsPl; simp [hj])
    norm_num only at h1 h2 h3 h4 h5
    rw [← hvj] at h2 h3
    have hw0 : wR cs χ st m j 0 = vO cs χ st m j := by unfold wR; rw [hj, vO_eq, hvj]; simp
    have hwp : ∀ p, 1 ≤ p → wR cs χ st m j p = cl χ st m ((dn χ st)^[p - 1] (-2, j)) (sgv (p - 1 : ℕ) (ρ cs (cs.simple j) (ω j))) := fun p hp => by
      unfold wR; rw [hj, ite_eq_right (by decide), ite_eq_right (by omega)]
    have hsj : shk χ st m 1 (-2, j) = (up χ st)^[m] (0, j) := by
      have e0 : (-2, j) = shk χ st m (-1) ((up χ st)^[m] (0, j)) := by rw [sh_up_m hM χ hst]; exact Prod.ext (by norm_num) rfl
      rw [e0, sh_sh' hM χ hst, add_neg_cancel, sh_zero']
    have hdn : ∀ p ≤ m, shk χ st m 1 ((dn χ st)^[p] (-2, j)) = (up χ st)^[m - p] (0, j) := fun p hp => by rw [dnsh, hsj, dnup p m _ hp]
    have hwm : wR cs χ st m j (m + 1) = Wa cs (cs.simple j) (vO cs χ st m j) := by
      rw [hwp _ (by omega), Nat.add_sub_cancel, ← csh, hdn m le_rfl, Nat.sub_self, sgm, vO_eq, Wa_cl, hvj]; rfl
    refine ⟨fun p hp => ?_, hw0, hwm, wsj⟩
    have cr : ∀ l, l ≠ j → cR cs χ st m j p (vO cs χ st m l) = if p = 0 then Gam M l j else 0 := fun l _ => by rw [cR_at hM χ hm2 hst, hj]; rfl
    have lRe : ∀ q l, lR cs χ st m j q l = if l = j then wR cs χ st m j q else vO cs χ st m l := fun q l => rfl
    have hvO : ∀ l, cl χ st m (LINKM.va χ l) (ρ cs (g1 χ) (lv χ (LINKM.va χ l))) = vO cs χ st m l := fun l => by rw [glv, vO_eq]
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    ·
      have hJ2 : (-2, j) ∈ Rpl χ st m J (LINKM.va χ j) ((up χ st)^[m] (LINKM.va χ j)) := Or.inr (by rw [hvj]; exact h1)
      have := mk_wall hM χ hm2 hst h3 (g1 χ) (a := fun l => if l = j then (-2, j) else LINKM.va χ l) (a' := LINKM.va χ) j (ite_eq_left rfl) rfl (fun l hl => (ite_eq_right hl).symm)
        (fun l => by
          (try dsimp only); split_ifs with h
          · exact (mem_Wn χ).2 ⟨hJ2, le_rfl, by dsimp only; omega⟩
          · exact (mem_Wn χ).2 ⟨vaR _ l h, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        (fun l => (mem_Wn χ).2 ⟨vaJ l, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        (injl _ _ vai fun l _ e => by have := congrArg Prod.fst e; dsimp only at this; rcases vat l with h | h <;> omega) vai (c := cR cs χ st m j 0) (fun l hl => by
          rw [ite_eq_right hl, hvO, cr l hl, ite_eq_left rfl]
          cases hc : χ.colour l
          · rw [gam_col χ l j hl (hc.trans hj.symm), va1, hc]; exact (h5 l (by unfold IsPl; simp [hc]) hl).symm
          · rw [gam_cos, va1, hc]; exact (h4 l (by unfold IsPl; simp [hc])).symm)
      rw [g_m2 χ hM hj, hvO] at this
      have e1 : wR cs χ st m j (0 + 1) = cl χ st m (-2, j) (ρ cs (cs.simple j) (ω j)) := by rw [hwp _ (by omega)]; simp [sgv]
      rw [e1, hw0]
      convert this using 1
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · rw [e1, g_m2 χ hM hj]
        · exact (hvO l).symm
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · rw [hw0, h, hvO]
        · exact (hvO l).symm
    ·
      have c0 : ∀ l, l ≠ j → cR cs χ st m j p (vO cs χ st m l) = 0 := fun l hl => by rw [cr l hl, ite_eq_right (by omega)]
      have hW := h2 (m - p) (by omega)
      rw [hvj] at hW
      have upt : ∀ q, ((up χ st)^[q] (0, j)).1 = (q : ℤ) * χ.order := fun q => by rw [(LINKM.up_it hM χ hst q _).1]; simp
      rcases Nat.lt_or_ge p m with hpm | hpm
      ·
        let γ : W := Bicolouring.prod χ false * Bicolouring.prod χ true
        have key : ∀ x, cl χ st m (shk χ st m 1 x) (ρ cs (g1 χ * γ⁻¹) (lv χ (shk χ st m 1 x))) = cl χ st m x (ρ cs (g1 χ) (lv χ x)) := fun x => by
          have e1 : lv χ (shk χ st m 1 x) = sgv (m : ℤ) (ρ cs γ (lv χ x)) := by have := lv_sh hM χ hm hst 1 x; rwa [mul_one, zpow_one] at this
          rw [e1, sgv_sg, map_smul, ← sgv_sg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, csh]
        have hq : (2 : ℤ) ≤ ((m - p : ℕ) : ℤ) * χ.order := by
          have : (1 : ℤ) ≤ ((m - p : ℕ) : ℤ) := by omega
          nlinarith
        have hqm : ((m - p : ℕ) : ℤ) * χ.order + χ.order ≤ m * χ.order := by
          have : ((m - p : ℕ) : ℤ) + 1 ≤ m := by omega
          nlinarith
        have shJ : ∀ q l, l ≠ j → shk χ st m 1 (LINKM.va χ l) ∈ Rpl χ st m J (0, j) q := fun q l hl => Or.inl ⟨hJ.1.sh _ (vaJ l) 1, fun ⟨k, hk⟩ => vaN l hl (by
          refine ⟨k - 1, ?_⟩
          rw [hvj]
          have := congrArg (shk χ st m (-1)) hk
          rw [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
          rw [this]; congr 1; ring)⟩
        have shi : Function.Injective fun l => shk χ st m 1 (LINKM.va χ l) := fun l l' e => vai (by
          have := congrArg (shk χ st m (-1)) e
          dsimp only at this
          rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this)
        have sht : ∀ l, (shk χ st m 1 (LINKM.va χ l)).1 = m * χ.order + 1 ∨ (shk χ st m 1 (LINKM.va χ l)).1 = m * χ.order + 2 := fun l => by
          have : (shk χ st m 1 (LINKM.va χ l)).1 = (LINKM.va χ l).1 + 1 * (m * χ.order + 2) := rfl
          rcases vat l with h | h <;> rw [this, h] <;> [left; right] <;> ring
        have upt' : ((up χ st)^[m - p + 1] (0, j)).1 = ((m - p : ℕ) : ℤ) * χ.order + χ.order := by rw [upt]; push_cast; ring
        have := mk_wall hM χ hm2 hst hW (g1 χ * γ⁻¹) (a := fun l => if l = j then (up χ st)^[m - p] (0, j) else shk χ st m 1 (LINKM.va χ l)) (a' := fun l => if l = j then (up χ st)^[m - p + 1] (0, j) else shk χ st m 1 (LINKM.va χ l)) j (ite_eq_left rfl) (ite_eq_left rfl) (fun l hl => by rw [ite_eq_right hl, ite_eq_right hl])
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), le_rfl, by omega⟩
            · exact (mem_Wn χ).2 ⟨shJ _ l h, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega⟩)
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), by rw [upt', upt]; omega, by rw [upt', upt]; omega⟩
            · exact (mem_Wn χ).2 ⟨shJ _ l h, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega⟩)
          (injl _ _ shi fun l _ e => by have := congrArg Prod.fst e; rw [upt] at this; rcases sht l with h | h <;> omega)
          (injl _ _ shi fun l _ e => by have := congrArg Prod.fst e; rw [upt'] at this; rcases sht l with h | h <;> omega) (c := cR cs χ st m j p) (fun l hl => by
            rw [ite_eq_right hl, key, hvO, c0 l hl])
        have kw : ∀ q, 1 ≤ q → q ≤ m + 1 → cl χ st m ((up χ st)^[m - (q - 1)] (0, j)) (ρ cs (g1 χ * γ⁻¹) (lv χ ((up χ st)^[m - (q - 1)] (0, j)))) = wR cs χ st m j q := fun q h1 h2 => by
          rw [← hdn (q - 1) (by omega), key, hwp q h1, lv_dnit hM χ hst, sgv_sg, map_smul, g_m2 χ hM hj, ← sgv_sg]
        have k1 := kw (p + 1) (by omega) (by omega)
        have k2 := kw p hp0 (by omega)
        rw [show m - (p + 1 - 1) = m - p by omega] at k1
        rw [show m - (p - 1) = m - p + 1 by omega] at k2
        rw [k1, k2] at this
        convert this using 1
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k1.symm
          · rw [key, hvO]
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k2.symm
          · rw [key, hvO]
      ·
        obtain rfl : p = m := le_antisymm hp hpm
        have e0 : (up χ st)^[p - p] (0, j) = (0, j) := by rw [Nat.sub_self]; rfl
        have e1 : (up χ st)^[p - p + 1] (0, j) = up χ st (0, j) := by rw [Nat.sub_self]; rfl
        have t1 : (up χ st (0, j)).1 = χ.order := by show (0 : ℤ) + χ.order = _; ring
        let f : B → ℤ × B := fun l => if χ.colour l = true then shk χ st p 1 (LINKM.va χ l) else LINKM.va χ l
        have hhm : (χ.order : ℤ) ≤ p * χ.order := by
          have : (1 : ℤ) ≤ p := by exact_mod_cast hm
          nlinarith
        have ft : ∀ l, (χ.colour l = true ∧ (f l).1 = p * χ.order + 1 ∧ f l = (up χ st)^[p] (1, l)) ∨ (χ.colour l = false ∧ f l = (0, l)) := fun l => by
          cases hc : χ.colour l
          · right; refine ⟨rfl, ?_⟩; show (if _ then _ else _) = _; rw [hc, va1, hc]; rfl
          · left
            have e2 : f l = shk χ st p 1 (-1, l) := by show (if _ then _ else _) = _; rw [hc, va1, hc]; rfl
            refine ⟨rfl, ?_, by rw [e2, LINKM.sh_m1 hM χ hm hst hc]⟩
            rw [e2]; show (-1 : ℤ) + 1 * (p * χ.order + 2) = _; ring
        have ff : ∀ l, l ≠ j → cl χ st p (f l) (ρ cs (cs.simple j) (lv χ (f l))) = vO cs χ st p l := fun l hl => by
          rcases ft l with ⟨hc, -, e⟩ | ⟨hc, e⟩
          · have e3 : lv χ (f l) = sgv (p : ℤ) (ω l) := by rw [e, LINKM.lv_it hM χ hst, LINKM.lv1, prod_om hM χ, ite_eq_right (by rw [hc]; decide)]
            rw [e3, sgv_sg, map_smul, ← sgv_sg, sfix l hl, e, ← LINKM.sh_m1 hM χ hm hst hc, csh, vO_eq, va1, hc]; rfl
          · rw [e, LINKM.lv0, sfix l hl, vO_eq, va1, hc]; rfl
        have fi : Function.Injective f := fun l l' e => by
          rcases ft l with ⟨hc, h7, e3⟩ | ⟨hc, e3⟩ <;> rcases ft l' with ⟨hc', h7', e3'⟩ | ⟨hc', e3'⟩
          · rw [e3, e3'] at e
            exact congrArg Prod.snd ((Function.LeftInverse.injective (dn_up hM χ hst)).iterate _ e)
          · have := congrArg Prod.fst e; rw [h7, e3'] at this; dsimp only at this; omega
          · have := congrArg Prod.fst e; rw [h7', e3] at this; dsimp only at this; omega
          · rw [e3, e3'] at e; exact congrArg Prod.snd e
        have fJ : ∀ q l, l ≠ j → f l ∈ Rpl χ st p J (0, j) q := fun q l hl => by
          have h8 := vaR q l hl
          rw [hvj] at h8
          show (if _ then _ else _) ∈ _
          split_ifs with hc
          · refine Or.inl ⟨hJ.1.sh _ (vaJ l) 1, fun ⟨k, hk⟩ => vaN l hl ⟨k - 1, ?_⟩⟩
            rw [hvj]
            have := congrArg (shk χ st p (-1)) hk
            rw [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
            rw [this]; congr 1; ring
          · exact h8
        have ftt : ∀ l, 0 ≤ (f l).1 ∧ (f l).1 ≤ p * χ.order + 1 := fun l => by
          rcases ft l with ⟨-, h7, -⟩ | ⟨-, h7⟩
          · omega
          · rw [h7]; dsimp only; omega
        rw [e0, e1] at hW
        have t0 : f j ≠ up χ st (0, j) := fun e => by
          rcases ft j with ⟨h8, -⟩ | ⟨-, h7⟩
          · rw [hj] at h8; exact Bool.noConfusion h8
          · rw [h7] at e; have := congrArg Prod.fst e; rw [t1] at this; dsimp only at this; omega
        have fne : ∀ l, l ≠ j → f l ≠ up χ st (0, j) := fun l hl e => by
          have h9 : (up χ st (0, j)) ∈ Rpl χ st p J (0, j) (up χ st (0, j)) := Or.inr (SL_refl χ _)
          rcases ft l with ⟨-, h7, -⟩ | ⟨-, h7⟩
          · have := congrArg Prod.fst e; rw [t1, h7] at this; omega
          · rw [h7] at e; have := congrArg Prod.fst e; rw [t1] at this; dsimp only at this; omega
        have := mk_wall hM χ hm2 hst hW (cs.simple j) (a := fun l => if l = j then (0, j) else f l) (a' := fun l => if l = j then up χ st (0, j) else f l) j (ite_eq_left rfl) (ite_eq_left rfl) (fun l hl => by rw [ite_eq_right hl, ite_eq_right hl])
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), le_rfl, by dsimp only; omega⟩
            · exact (mem_Wn χ).2 ⟨fJ _ l h, (ftt l).1, by dsimp only; have := (ftt l).2; omega⟩)
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), by rw [t1]; dsimp only; omega, by rw [t1]; dsimp only; omega⟩
            · exact (mem_Wn χ).2 ⟨fJ _ l h, (ftt l).1, by dsimp only; have := (ftt l).2; omega⟩)
          (injl _ _ fi fun l hl e => by
            have h9 : f l = f j := by rw [e]; rcases ft j with ⟨h8, -⟩ | ⟨-, h7⟩; exacts [absurd h8 (by rw [hj]; decide), h7.symm]
            exact hl (fi h9))
          (injl _ _ fi fne) (c := cR cs χ st p j p) (fun l hl => by
            rw [ite_eq_right hl, ff l hl, c0 l hl])
        have k1 : cl χ st p (0, j) (ρ cs (cs.simple j) (lv χ (0, j))) = wR cs χ st p j (p + 1) := by rw [hwm, vO_eq, Wa_cl, LINKM.lv0, hvj]
        have k2 : cl χ st p (up χ st (0, j)) (ρ cs (cs.simple j) (lv χ (up χ st (0, j)))) = wR cs χ st p j p := by
          rw [hwp p hp0, ← csh ((dn χ st)^[p - 1] (-2, j)), hdn (p - 1) (by omega), show p - (p - 1) = 1 by omega, lv_up hM χ hst, LINKM.lv0, map_neg]
          congr 1
          have : ∀ x : V, sgv (p : ℤ) (sgv ((p - 1 : ℕ) : ℤ) x) = -x := fun x => by
            rw [sgv_sg, sgv_sg, smul_smul, ← sg_add]; unfold sg; rw [ite_eq_right (by rw [Int.not_even_iff_odd]; exact ⟨p - 1, by push_cast [Nat.cast_sub hm]; ring⟩)]; simp
          exact (this _).symm
        rw [k1, k2] at this
        convert this using 1
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k1.symm
          · exact (ff l h).symm
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k2.symm
          · exact (ff l h).symm
  ·
    have hvj : LINKM.va χ j = (-1, j) := by rw [va1, hj]; rfl
    obtain ⟨-, -, h2, c, h3, h4, h5⟩ := (FNUM.unitProof_F5 B W M cs hM χ m hm st hst (-1) j).1 (by unfold IsPl; simp [hj])
    norm_num only at h2 h3 h4 h5
    have hwp : ∀ p, p ≤ m → wR cs χ st m j p = cl χ st m ((dn χ st)^[p] (-1, j)) (sgv p (ω j)) := fun p hp => by
      unfold wR; rw [hj, ite_eq_left rfl, ite_eq_right (by omega)]
    have hw0 : wR cs χ st m j 0 = vO cs χ st m j := by rw [hwp 0 (by omega), vO_eq, hvj]; simp [sgv]
    have hwm : wR cs χ st m j (m + 1) = Wa cs (cs.simple j) (vO cs χ st m j) := by unfold wR; rw [hj, ite_eq_left rfl, ite_eq_left rfl, vO_eq, Wa_cl, hvj]
    refine ⟨fun p hp => ?_, hw0, hwm, wsj⟩
    have cr : ∀ l, l ≠ j → cR cs χ st m j p (vO cs χ st m l) = if p = m then Gam M l j else 0 := fun l _ => by rw [cR_at hM χ hm2 hst, hj]; rfl
    have lRe : ∀ q l, lR cs χ st m j q l = if l = j then wR cs χ st m j q else vO cs χ st m l := fun q l => rfl
    have hvO : ∀ l, cl χ st m (LINKM.va χ l) (ρ cs (g1 χ) (lv χ (LINKM.va χ l))) = vO cs χ st m l := fun l => by rw [glv, vO_eq]
    have g1j : ρ cs (g1 χ) (lv χ (-1, j)) = ω j := by rw [← hvj]; exact glv j
    rcases Nat.lt_or_ge p m with hpm | hpm
    · have hW := h2 p hpm
      have dnt : ∀ q, ((dn χ st)^[q] (-1, j)).1 = -1 - (q : ℤ) * χ.order := fun q => by rw [(TUBE.dn_it hM χ hst q _).1]
      have hq : ((p : ℤ) + 1) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hq0 : (2 : ℤ) ≤ ((p : ℤ) + 1) * χ.order := by nlinarith [Int.natCast_nonneg p]
      have hq1 : (0 : ℤ) ≤ (p : ℤ) * χ.order := by positivity
      have d1 := dnt (p + 1)
      have d0 := dnt p
      push_cast at d1
      have hq2 : ((p : ℤ) + 1) * χ.order = p * χ.order + χ.order := by ring
      have := mk_wall hM χ hm2 hst hW (g1 χ) (a := fun l => if l = j then (dn χ st)^[p + 1] (-1, j) else LINKM.va χ l) (a' := fun l => if l = j then (dn χ st)^[p] (-1, j) else LINKM.va χ l) j (ite_eq_left rfl) (ite_eq_left rfl) (fun l hl => by rw [ite_eq_right hl, ite_eq_right hl])
        (fun l => by
          split_ifs with h
          · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), le_rfl, by omega⟩
          · have := vaR ((dn χ st)^[p + 1] (-1, j)) l h; rw [hvj] at this
            exact (mem_Wn χ).2 ⟨this, by rcases vat l with h | h <;> omega, by rcases vat l with h | h <;> omega⟩)
        (fun l => by
          split_ifs with h
          · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), by omega, by omega⟩
          · have := vaR ((dn χ st)^[p] (-1, j)) l h; rw [hvj] at this
            exact (mem_Wn χ).2 ⟨this, by rcases vat l with h | h <;> omega, by rcases vat l with h | h <;> omega⟩)
        (injl _ _ vai fun l _ e => by have := congrArg Prod.fst e; rcases vat l with h | h <;> omega)
        (injl _ _ vai fun l hl e => by
          have := congrArg Prod.fst e
          rcases Nat.eq_zero_or_pos p with rfl | h9
          · exact hl (by rw [← va2 l, e]; rfl)
          · have : (0 : ℤ) < (p : ℤ) * χ.order := by positivity
            rcases vat l with h | h <;> omega) (c := cR cs χ st m j p) (fun l hl => by
          rw [ite_eq_right hl, hvO, cr l hl, ite_eq_right (by omega)])
      have kw : ∀ q, q ≤ m → cl χ st m ((dn χ st)^[q] (-1, j)) (ρ cs (g1 χ) (lv χ ((dn χ st)^[q] (-1, j)))) = wR cs χ st m j q := fun q hq => by
        rw [hwp q hq, lv_dnit hM χ hst, sgv_sg, map_smul, g1j, ← sgv_sg]
      rw [kw _ (by omega), kw _ hp] at this
      convert this using 1
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · exact (kw _ (by omega)).symm
        · exact (hvO l).symm
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · exact (kw _ hp).symm
        · exact (hvO l).symm
    · obtain rfl : p = m := le_antisymm hp hpm
      have hvO' : ∀ l, l ≠ j → cl χ st p (LINKM.va χ l) (ρ cs (cs.simple j * g1 χ) (lv χ (LINKM.va χ l))) = vO cs χ st p l := fun l hl => by rw [map_mul, Module.End.mul_apply, glv, sfix l hl, vO_eq]
      have hJ1 : ∀ l, l ≠ j → LINKM.va χ l ∈ Joint χ st p (-1) {j} := fun l hl => ⟨_, vaP l, by rcases vat l with h | h <;> rw [h]; exacts [Or.inr (Or.inl ⟨rfl, by rw [va2]; exact hl⟩), Or.inl rfl], SL_refl χ _⟩
      have hJ2 : (1, j) ∈ Joint χ st p (-1) {j} := ⟨(1, j), by unfold IsPl; simp [hj], Or.inr (Or.inr ⟨rfl, rfl⟩), SL_refl χ _⟩
      have := mk_wall hM χ hm2 hst h3 (cs.simple j * g1 χ) (a := LINKM.va χ) (a' := fun l => if l = j then (1, j) else LINKM.va χ l) j hvj (ite_eq_left rfl) (fun l hl => ite_eq_right hl)
        (fun l => (mem_Wn χ).2 ⟨vaJ l, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        (fun l => by
          split_ifs with h
          · exact (mem_Wn χ).2 ⟨hJ2, by norm_num, by dsimp only; omega⟩
          · exact (mem_Wn χ).2 ⟨hJ1 l h, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        vai (injl _ _ vai fun l _ e => by have := congrArg Prod.fst e; dsimp only at this; rcases vat l with h | h <;> omega) (c := cR cs χ st p j p) (fun l hl => by
          rw [hvO' l hl, cr l hl, ite_eq_left rfl]
          cases hc : χ.colour l
          · rw [gam_cos, va1, hc]; exact (h5 l (by unfold IsPl; simp [hc])).symm
          · rw [gam_col χ l j hl (hc.trans hj.symm), va1, hc]; exact (h4 l (by unfold IsPl; simp [hc]) hl).symm)
      have k1 : cl χ st p (-1, j) (ρ cs (cs.simple j * g1 χ) (lv χ (-1, j))) = wR cs χ st p j (p + 1) := by rw [hwm, map_mul, Module.End.mul_apply, g1j, vO_eq, Wa_cl, hvj]
      have k2 : cl χ st p (1, j) (ρ cs (cs.simple j * g1 χ) (lv χ (1, j))) = wR cs χ st p j p := by
        have e1 : lv χ (1, j) = ω j := by rw [LINKM.lv1, prod_om hM χ, ite_eq_right (by rw [hj]; decide)]
        have e2 : ρ cs (g1 χ) (ω j) = ρ cs (cs.simple j) (ω j) := by unfold g1; rw [prod_om hM χ, ite_eq_left hj]
        rw [e1, map_mul, Module.End.mul_apply, e2, ssq, hwp p le_rfl, ← csh ((dn χ st)^[p] (-1, j)), sgm, dnsh, LINKM.sh_m1 hM χ hm hst hj, dnup p p _ le_rfl, Nat.sub_self]; rfl
      rw [k1, k2] at this
      convert this using 1
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · rw [h, hvj]; exact k1.symm
        · exact (hvO' l h).symm
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · exact k2.symm
        · exact (hvO' l h).symm
end
end LV1.PLZ5

port_deps PLZ5.walk_ex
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
open STARM (Lst)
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
local notation "PP" => MP hM χ hm2 hst
include hM hst hm2 in
theorem walk_ex {k : B} (hk : χ.colour k = true) {x : B → ℝ} (hx : ∀ l, l ≠ k → 0 < x l) {U : Set (V × V)} (hU : U ∈ 𝓝 (chP M (Function.update x k 0))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ γ : ℝ → V × V, Continuous γ ∧ γ (ph0 m) = chP M (Function.update x k δ) ∧ γ (ph1 m) = FUSSRAY.wL cs (cs.simple k) (chP M (Function.update x k δ)) ∧
      ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → φ ≤ ph1 m → AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (γ φ) (wW χ m k x δ p φ) ∧ γ φ ∈ U := by
  classical
  have hm : 1 ≤ m := by omega
  have hpi := Real.pi_pos
  obtain ⟨b1, b2, b3, b4⟩ := ph_b m hm2
  obtain ⟨r1, r2, r3⟩ := ringC hM χ hm2 hst hk
  choose c hc using r3
  have hF : ∀ p ≤ m + 1, vs (aC cs χ st m k p) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k p)) (aC cs χ st m k p) := fun p hp => by
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · obtain ⟨-, a1, a2, -⟩ := hc 0 (Nat.zero_le _); exact ⟨a1, a2⟩
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      obtain ⟨-, -, -, a1, a2, -⟩ := hc q (by omega); exact ⟨a1, a2⟩
  have hal : ∀ p l, l ≠ k → aC cs χ st m k p l = lC cs χ st m l := fun p l hl => by unfold aC; rw [ite_eq_right hl]
  have hJ : ∀ p, ∃ J : (B → ℂ) → V × V, Continuous J ∧ (p ≤ m + 1 → (∀ w, (∀ i, 0 ≤ (w i).re) → AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (J w) w) ∧ ∀ z w, AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) z w → J w = z) := fun p => by
    by_cases hp : p ≤ m + 1
    · obtain ⟨J, j1, j2, j3⟩ := J_exC hM χ hm2 hst (hF p hp).1 (hF p hp).2
      exact ⟨J, j1, fun _ => ⟨j2, j3⟩⟩
    · exact ⟨fun _ => 0, continuous_const, fun h => absurd h hp⟩
  choose J j1 j2 using hJ
  have step : ∀ p ≤ m, ∀ z w w', AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) z w → (w k).re = 0 → 0 ≤ (w k).im → w' k = - w k → (∀ l, l ≠ k → w' l = w l + ((if m / 2 + p = m then Gam M l k else 0 : ℝ) : ℂ) * w k) →
      AtC χ st m (vs (aC cs χ st m k (p + 1))) (aC cs χ st m k (p + 1)) z w' := fun p hp z w w' h1 h2 h3 h4 h5 => by
    obtain ⟨d1, -, d2, -, -, d3⟩ := hc p hp
    obtain ⟨f1, f2, f3⟩ := wall_val hM χ hm2 hst d2 (a' := aC cs χ st m k (p + 1)) (j := k) (fun l hl => by rw [hal _ l hl, hal _ l hl]) d3 h1.1 (by rw [← QU_re' χ st m (vs (aC cs χ st m k p)), h1.2 k, h2]) (by rw [h1.2 k]; exact h3)
    refine ⟨f1, fun l => ?_⟩
    by_cases hl : l = k
    · rw [hl, f2, h1.2 k, h4]
    · rw [f3 l hl, h1.2 l, h1.2 k, h5 l hl, hal _ l hl, d1 l hl]
  have h0C : ∀ y : B → ℝ, (∀ l, 0 ≤ y l) → AtC χ st m (vs (lC cs χ st m)) (lC cs χ st m) (chP M y) fun l => ep χ m l * y l := fun y hy => by
    have := cham_stV hM χ hm2 hst y hy
    rw [← (lC_inj hM χ hm2 hst).2] at this; exact this
  have hup : ∀ δ : ℝ, 0 ≤ δ → ∀ l, 0 ≤ Function.update x k δ l := fun δ hδ l => by
    by_cases h : l = k
    · subst h; simpa using hδ
    · rw [Function.update_of_ne h]; exact (hx l h).le
  let v0 : B → ℂ := fun l => ep χ m l * (Function.update x k 0 l : ℝ)
  have v0k : v0 k = 0 := by show ep χ m k * _ = 0; simp
  have hz0 : ∀ p ≤ m + 1, AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (chP M (Function.update x k 0)) v0 := fun p => by
    induction p with
    | zero => intro _; rw [r1]; exact h0C _ (hup 0 le_rfl)
    | succ p ih => intro hp; exact step p (by omega) _ _ _ (ih (by omega)) (by rw [v0k]; rfl) (by rw [v0k]; exact le_rfl) (by rw [v0k, neg_zero]) fun l _ => by rw [v0k, mul_zero, add_zero]
  have hnear : ∀ p ≤ m + 1, ∀ᶠ δ : ℝ in 𝓝 0, ∀ φ, φ ≤ ph1 m → p * Real.pi - Real.pi / 2 ≤ φ → J p (wW χ m k x δ p φ) ∈ U := fun p hp => by
    have h1 : (J p) ⁻¹' U ∈ 𝓝 v0 := (j1 p).continuousAt.preimage_mem_nhds (by rw [(j2 p hp).2 _ _ (hz0 p hp)]; exact hU)
    obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 h1
    let K : ℝ := 1 + ∑ l, |Gam M l k|
    have hK : ∀ l, |Gam M l k| ≤ K := fun l => (Finset.single_le_sum (f := fun l => |Gam M l k|) (fun i _ => abs_nonneg _) (Finset.mem_univ l)).trans (by show _ ≤ 1 + _; linarith)
    have hK1 : 1 ≤ K := by have : 0 ≤ ∑ l, |Gam M l k| := Finset.sum_nonneg fun i _ => abs_nonneg _
                           show 1 ≤ 1 + _; linarith
    have hs : Tendsto (fun δ : ℝ => K * |δ|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ => K * |δ| := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hs.eventually (gt_mem_nhds hη)] with δ hδ φ hφ hφ'
    refine hb (Metric.mem_ball.2 ((dist_pi_lt_iff hη).2 fun l => ?_))
    have nE : ∀ q : ℕ, ‖(-1 : ℂ) ^ q * (δ * Complex.exp (φ * Complex.I))‖ = |δ| := fun q => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine lt_of_le_of_lt ?_ hδ
    rw [dist_eq_norm]; unfold wW
    split_ifs with h
    · rw [h, v0k, sub_zero, nE]; nlinarith [abs_nonneg δ]
    · have : v0 l = ep χ m l * x l := by show _ * _ = _; rw [Function.update_of_ne h]
      rw [this, add_sub_cancel_left, norm_mul, nE, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmu : |muC m p φ| ≤ 1 := by
        unfold muC; split_ifs with h4 h5
        · simp
        · simp
        · obtain rfl : p = m + 1 := by omega
          have h1' : m * Real.pi + Real.pi / 2 ≤ φ := by push_cast at hφ'; linarith
          rw [abs_le]; constructor
          · have : 0 ≤ (ph1 m - φ) / (ph1 m - (m * Real.pi + Real.pi / 2)) := div_nonneg (by linarith) (by linarith)
            linarith
          · rw [div_le_one (by linarith)]; linarith
      calc |muC m p φ| * |Gam M l k| * |δ| ≤ 1 * K * |δ| := by gcongr; exact hK l
        _ = _ := by ring
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ p ∈ Finset.range (m + 2), ∀ φ, φ ≤ ph1 m → p * Real.pi - Real.pi / 2 ≤ φ → J p (wW χ m k x δ p φ) ∈ U) ∧ (∀ l ∈ Finset.univ.erase k, |Gam M l k| * δ ≤ x l) ∧ 0 < δ := by
    refine Filter.Eventually.and ((Finset.eventually_all _).2 fun p hp => (hnear p (by have := Finset.mem_range.1 hp; omega)).filter_mono nhdsWithin_le_nhds) (Filter.Eventually.and ((Finset.eventually_all _).2 fun l hl => ?_) self_mem_nhdsWithin)
    have : Continuous fun δ : ℝ => |Gam M l k| * δ := by fun_prop
    have h1 := this.tendsto 0; rw [mul_zero] at h1
    exact ((h1.eventually (gt_mem_nhds (hx l (Finset.mem_erase.1 hl).1))).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, d1, d2, d3⟩ := hall.exists
  have d2' : ∀ l, l ≠ k → |Gam M l k| * δ ≤ x l := fun l hl => d2 l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  have hat : ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → φ ≤ ph1 m → AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (J p (wW χ m k x δ p φ)) (wW χ m k x δ p φ) := fun p hp φ h1 h2 h3 =>
    (j2 p hp).1 _ (wW_re χ hm2 hk d3.le d2' hp h1 h2 h3)
  obtain ⟨γ, g1, -, g3⟩ := chain_path (fun p φ => J p (wW χ m k x δ p φ)) (fun p => (j1 p).comp (wW_cont χ k x δ p)) (m + 1) fun p hp => by
    have hp' : p ≤ m := by omega
    have hle : (p : ℝ) * Real.pi ≤ m * Real.pi := mul_le_mul_of_nonneg_right (by exact_mod_cast hp') hpi.le
    have h1 := hat p (by omega) (p * Real.pi + Real.pi / 2) (by linarith) le_rfl (by linarith)
    have ek : wW χ m k x δ p (p * Real.pi + Real.pi / 2) k = δ * Complex.I := by
      unfold wW; rw [ite_eq_left rfl, exp_b]; rw [show (-1 : ℂ) ^ p * (δ * ((-1) ^ p * Complex.I)) = ((-1) ^ p * (-1) ^ p) * (δ * Complex.I) by ring, ← mul_pow]; norm_num
    refine ((j2 (p + 1) (by omega)).2 _ _ (step p hp' _ _ _ h1 (by rw [ek]; simp) (by rw [ek]; simpa using d3.le) ?_ fun l hl => ?_)).symm
    · unfold wW; rw [ite_eq_left rfl, ite_eq_left rfl, pow_succ]; ring
    · rw [ek]; unfold wW; rw [ite_eq_right hl, ite_eq_right hl, exp_b, add_assoc]; congr 1
      have hq : ∀ q : ℕ, (-1 : ℂ) ^ q * (-1) ^ q = 1 := fun q => by rw [← mul_pow]; norm_num
      have m1 : muC m (p + 1) (p * Real.pi + Real.pi / 2) = muC m p (p * Real.pi + Real.pi / 2) + if m / 2 + p = m then 1 else 0 := by
        unfold muC
        rcases Nat.lt_trichotomy (m / 2 + p) m with h | h | h
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        · rcases (show p + 1 ≤ m ∨ p = m by omega) with h5 | h5
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h, zero_add]
          · -- level one: the wall with the numbers `Γ` is the last one
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h, zero_add, h5]
            exact div_self (by linarith)
        · rw [if_neg (by omega : ¬ m / 2 + (p + 1) ≤ m), if_neg (by omega : ¬ m / 2 + p ≤ m), if_pos hp', if_neg (by omega : ¬ m / 2 + p = m), add_zero]
          split_ifs with h5
          · rfl
          · obtain rfl : p = m := by omega
            exact div_self (by linarith)
      rw [m1]
      by_cases h : m / 2 + p = m
      · rw [ite_eq_left h, ite_eq_left h, show m - m / 2 = p by omega]; push_cast
        linear_combination (Gam M l k : ℂ) * δ * Complex.I * hq p
      · rw [ite_eq_right h, ite_eq_right h]; push_cast; ring
  refine ⟨δ, d3, γ, g1, ?_, ?_, fun p hp φ h1 h2 h3 => ?_⟩
  · rw [g3 0 (Nat.zero_le _) _ (by push_cast; linarith) (by push_cast; linarith)]
    refine (j2 0 (Nat.zero_le _)).2 _ _ ?_
    rw [r1]; convert h0C _ (hup δ d3.le) using 1
    funext l; unfold wW
    split_ifs with h
    · subst h; rw [ep_ph χ hk]; simp; ring
    · unfold muC; rw [ite_eq_left (by omega), Function.update_of_ne h]; simp
  · rw [g3 (m + 1) le_rfl _ (by push_cast; linarith) b4]
    refine (j2 (m + 1) le_rfl).2 _ _ ?_
    have h1 := h0C _ (hup δ d3.le)
    obtain ⟨e1, e2⟩ := stc_W hM χ hm2 hst (cs.simple k) h1.1
    have e3 : _root_.FLATCHARTS.WF cs (cs.simple k) (vs (lC cs χ st m)) = vs (aC cs χ st m k (m + 1)) := by
      ext v
      unfold _root_.FLATCHARTS.WF
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨l, rfl⟩ := vs_mem hu
        rw [← r2 l]; exact mem_vs _ l
      · intro h; obtain ⟨l, rfl⟩ := vs_mem h
        exact ⟨_, mem_vs (lC cs χ st m) l, (r2 l).symm⟩
    rw [e3] at e1 e2
    refine ⟨e1, fun l => ?_⟩
    rw [r2, e2 _ (mem_vs _ l), h1.2 l]
    dsimp only
    unfold wW
    split_ifs with h
    · subst h; rw [ep_ph χ hk]
      have : Complex.exp ((ph1 m : ℂ) * Complex.I) = (-1) ^ (m + 1) * Complex.exp (ph0 m * Complex.I) := by
        unfold ph1; push_cast; rw [add_mul, Complex.exp_add, mul_assoc, show ((m : ℂ) + 1) * (Real.pi * Complex.I) = ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [this, Function.update_self]
      rw [show (-1 : ℂ) ^ (m + 1) * (δ * ((-1) ^ (m + 1) * Complex.exp (ph0 m * Complex.I))) = ((-1) ^ (m + 1) * (-1) ^ (m + 1)) * (δ * Complex.exp (ph0 m * Complex.I)) by ring, ← mul_pow]; norm_num; ring
    · unfold muC; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self, zero_div, Function.update_of_ne h]; simp
  · rw [g3 p hp φ h1 h2]
    exact ⟨hat p hp φ h1 h2 h3, d1 p (Finset.mem_range.2 (by omega)) φ h3 h1⟩
end
end LV1.PLZ5
