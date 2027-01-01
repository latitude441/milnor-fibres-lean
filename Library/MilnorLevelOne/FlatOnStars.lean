/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.CoverTubes

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
open Topology Filter

namespace HOLREGM
open _root_.HOLREGM hiding flat_qt
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.SOLM (IsSolm)
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.COVERTUBEM (QT)

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
end Def
end HOLREGM

namespace HOLREGM
open _root_.HOLREGM hiding flat_qt
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM
open _root_.COVERM hiding Qz_eq UNIT_COVERM box reg_off secs unitProof_COVERM
open K1.COVERM
open _root_.COVERTUBEM hiding QT_eq QT_re
open K1.COVERTUBEM
open _root_.SOLM (IsSolm)
open _root_.HOLM (FlatCo)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem)

section Prf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the two forms of the flat coordinates -/
theorem flat_qt {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) {z : VC cs} {w : B → ℂ} (h : FlatCo cs χ st m C y (A : Set Cl) x z w) :
    ∃ A' : Finset Cl, (MP hM χ hm2 hst).At ((toVC cs).symm z) A A' ∧ ∀ i, w i = QU χ st m A ((toVC cs).symm z) (cl χ st m (x i) (y (x i))) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨D, y', f', A0, x', G, lam, mu, hA', hl, hx', hG, h1, h2, h3, h4⟩ := h
  obtain ⟨A', rfl⟩ : ∃ A' : Finset Cl, (A' : Set Cl) = A0 := ⟨(A_fin hM χ hst hA').toFinset, by simp⟩
  have hlk : LK χ st m A A' := ⟨VIII11M.fct_mem χ hM hm hst hA, VIII11M.fct_mem χ hM hm hst hA', hl⟩
  set z' := (toVC cs).symm z with hz'
  let v : B → Cl := fun i => cl χ st m (x i) (y (x i))
  let v' : B → Cl := fun i => cl χ st m (x' i) (y' (x' i))
  have hv : Function.Injective v := vert_inj hM χ hst hA hx
  have hv' : Function.Injective v' := vert_inj hM χ hst hA' hx'
  let p : Cl → ℝ := fun a => ∑ i, if v i = a then lam i else 0
  let p' : Cl → ℝ := fun a => ∑ i, if v' i = a then mu i else 0
  have hp : ∀ i, p (v i) = lam i := fun i => by
    show ∑ j, (if v j = v i then lam j else 0) = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (hv h))]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hp' : ∀ i, p' (v' i) = mu i := fun i => by
    show ∑ j, (if v' j = v' i then mu j else 0) = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (hv' h))]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hvA : ∀ i, v i ∈ A := fun i => Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)
  have hvA' : ∀ i, v' i ∈ A' := fun i => Finset.mem_coe.1 ((hA'.vec _).2 ⟨x' i, hx'.1 i, rfl⟩)
  have s1 : ∀ i, i ∉ A → p i = 0 := fun a ha => Finset.sum_eq_zero fun i _ => if_neg fun h => ha (by rw [← h]; exact hvA i)
  have s2 : ∀ i, i ∉ A' → p' i = 0 := fun a ha => Finset.sum_eq_zero fun i _ => if_neg fun h => ha (by rw [← h]; exact hvA' i)
  have hu := (MP hM χ hm2 hst).uni hlk p p' (fun a => Finset.sum_nonneg fun i _ => by split_ifs; exacts [h1 i, le_rfl]) (fun a => Finset.sum_nonneg fun i _ => by split_ifs; exacts [h2 i, le_rfl]) s1 s2 z' (by
    refine h3.trans ?_
    congr 1
    · refine ((sum_A hM χ hst hA hx (fun a => p a • rv χ m false a)).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
      show p (v i) • _ = _; rw [hp]; rfl
    · refine ((sum_A hM χ hst hA' hx' (fun a => p' a • rv χ m true a)).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
      show p' (v' i) • _ = _; rw [hp']; rfl)
  have hu1 : psiV χ st m z' = p := hu.1
  have hu2 : phiV χ st m z' = p' := hu.2
  refine ⟨A', ⟨hlk, fun i hi => (congrFun hu1 i).trans (s1 i hi), fun i hi => (congrFun hu2 i).trans (s2 i hi)⟩, fun i => ?_⟩
  have e1 : ∑ᶠ b, gV χ st m (A : Set Cl) (v i) b * phiV χ st m z' b = ∑ b ∈ A', gV χ st m (A : Set Cl) (v i) b * p' b := by
    rw [hu2]
    exact finsum_eq_sum_of_support_subset _ fun b hb => Finset.mem_coe.2 (by by_contra h; exact hb (by show _ * p' b = 0; rw [s2 b h, mul_zero]))
  have e2 : ∑ b ∈ A', gV χ st m (A : Set Cl) (v i) b * p' b = ((Gm χ st m G x x').mulVec mu) i := by
    rw [sum_A hM χ hst hA' hx']
    refine Finset.sum_congr rfl fun j _ => ?_
    show gV χ st m (A : Set Cl) (v i) (v' j) * p' (v' j) = Gm χ st m G x x' i j * mu j
    rw [hp']; congr 1
    have h5 := gV_eq hM χ hm hst hA hG hA'.clu.1.pl (hx'.1 j) (lif_mem hM χ hA.clu.1 ((x' j).1 - Lp χ m + 1) (hx.1 i)) (y' (x' j))
    rw [show cl χ st m (lif χ st m ((x' j).1 - Lp χ m + 1) (x i)) (y (lif χ st m ((x' j).1 - Lp χ m + 1) (x i))) = v i from FIVEFLIPS.vtx_lift hM χ hst hA (hx.1 i) _] at h5
    exact h5
  rw [h4]
  show ((lam i : ℝ) : ℂ) + (((Gm χ st m G x x').mulVec mu i : ℝ) : ℂ) * Complex.I = ((psiV χ st m z' (v i) : ℝ) : ℂ) + Complex.I * ((∑ᶠ b, gV χ st m (A : Set Cl) (v i) b * phiV χ st m z' b : ℝ) : ℂ)
  rw [hu1, hp, e1, e2, mul_comm Complex.I]
end Prf
end HOLREGM
end K1
