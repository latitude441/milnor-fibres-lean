/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FanCover

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
open Topology Filter

namespace COVERTUBEM
open _root_.COVERTUBEM hiding QT_eq QT_re
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.ORTHM (IsFramem)
open _root_.HREALM (IsRealFormm)
open _root_.COVERM (IsFlatm)

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
end Def
end COVERTUBEM

namespace COVERTUBEM
open _root_.COVERTUBEM hiding QT_eq QT_re
open F1 F16 FUSSPL CLCHART CLHALF CLFOLDOPP
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM
open _root_.COVA hiding Sta iso_two lam_ex mir_all mir_even mir_odd off_or round step sy_rf yv_bj yv_rel
open K1.COVA
open _root_.COVERM hiding Qz_eq UNIT_COVERM box reg_off secs unitProof_COVERM
open K1.COVERM
open _root_.ORTHM (IsFramem)
open _root_.HREALM (IsRealFormm)
open _root_.SOLM (IsSolm)
open _root_.CLMAXI (rv rv_emb ev_iff real_mat)

section Chart
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable {K : Set ((B → ℝ) × (B → ℝ))} {q : (B → ℂ) → B → ℂ} {s : (B → ℝ) × (B → ℝ) → Reg cs}
end Chart

section Prf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ : (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) → (A → ℂ) → Orb cs}

/-- the chart as a pair of real vectors -/
theorem QT_eq (A : Finset Cl) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : A) : QT cs χ st m A z a = (((Q (MP hM χ hm2 hst) A z).1 a : ℝ) : ℂ) + (((Q (MP hM χ hm2 hst) A z).2 a : ℝ) : ℂ) * Complex.I := by
  unfold QT; rw [QU_eq hM χ hm2 hst]; show _ + Complex.I * _ = _ + _ * Complex.I; rw [mul_comm Complex.I]; rfl

include hM hm2 hst in
theorem QT_re (A : Finset Cl) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : A) : (QT cs χ st m A z a).re = psiV χ st m z a := by
  rw [QT_eq hM χ hm2 hst]; simp [Q]; rfl
end Prf
end COVERTUBEM
end K1
