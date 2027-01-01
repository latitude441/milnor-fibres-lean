/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.Imports

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace FANDAT
open _root_.FANDAT hiding UNIT_REGCONE unitProof_REGCONE
open Topology Filter Set
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Abs
variable {κ : Type} [Fintype κ] [DecidableEq κ] {X E : κ → Type} [∀ c, LinearOrder (X c)] [∀ c, AddCommGroup (E c)] [∀ c, Module ℝ (E c)] (P : ∀ c, PM (X c) (E c))
  {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M'] (e : M' ≃ₗ[ℝ] ∀ c, E c)
end Abs

/-- the regular points of the fan of a Coxeter group depend only on the cone -/
def UNIT_REGCONE : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ st : B → B,
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
    ∀ z z' : (B →₀ ℝ) × (B →₀ ℝ), (∀ a, psiV χ st m z a = 0 ↔ psiV χ st m z' a = 0) → (∀ a, phiV χ st m z a = 0 ↔ phiV χ st m z' a = 0) → (OnMir cs z ↔ OnMir cs z')
end FANDAT

namespace FANDAT
open _root_.FANDAT hiding UNIT_REGCONE unitProof_REGCONE
open Topology Filter Set
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section One
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
end One

section Abs
variable {κ : Type} [Fintype κ] [DecidableEq κ] {X E : κ → Type} [∀ c, LinearOrder (X c)] [∀ c, AddCommGroup (E c)] [∀ c, Module ℝ (E c)] {P : ∀ c, PM (X c) (E c)}
  {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M'] {e : M' ≃ₗ[ℝ] ∀ c, E c}
end Abs

theorem unitProof_REGCONE : UNIT_REGCONE := by
  intro B W _ _ _ _ M cs hM χ m hm2 st hst z z' h1 h2
  have key : ∀ w : W, FUSSRAY.wL cs w z = z ↔ FUSSRAY.wL cs w z' = z' := fun w => by
    rw [fix_iff' hM χ hm2 hst, fix_iff' hM χ hm2 hst]
    exact forall_congr' fun x => by simp only [ne_eq, h1 x, h2 x]
  unfold OnMir
  exact exists_congr fun w => and_congr_right fun _ => by rw [← mir_wL, ← mir_wL]; exact key w
end FANDAT
end K1
