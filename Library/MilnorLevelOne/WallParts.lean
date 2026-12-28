/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevelOne.SeamExtension
import Library.MilnorLevelOne.VertexHub

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1

section -- WA
set_option linter.all false
set_option maxHeartbeats 1000000

namespace WALLN
open _root_.WALLN hiding UNIT_CHN UNIT_XIT
open Topology Filter
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FANVM hiding WF_F WF_V at_of_lnk co_iff fibre flat_all flat_of_coord flp_of_next flp_of_prev flpd_of_next flpd_of_prev lk_flip lnk lnkF_ok lnk_n lnk_ok lnk_ok_dual lnk_star lnk_sur ph_dis ph_inj phi_W ptm pz pz_at pz_cont pz_n pz_ray reg_fan tA_n wallF_lk wall_mem y_n
open K1.FANVM

section Abs
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
end Abs
end WALLN
end -- WA

section -- WD
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace WALLN
open _root_.WALLN hiding UNIT_CHN UNIT_XIT
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsEdgeBasism)
open _root_.PERC (Joint jp)
open _root_.TUBE (WallF Vx)
open _root_.OBEDGE (tube)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open K1.REGKSEAM
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open K1.RSTART
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **(CHN) THE FACETS ROUND THE MIRROR OF THE NODE `l`.** `A` is a facet over the belt cluster `J_s`, `i` a node at the time `s`, `l ≠ i` a node. The `m + 1` PREVIOUS flips of `A` at the vertex of `l`: `F 0 = A`, `F (k+1)` is the previous flip of `F k` at `x k`, the other vertices stay;
the number of the flip number `k` at the vertex of `i` is `2 cos(π / m_il)` for `k = 0` and `l` at the time `s + 1`, and `0` for all other `k` and for `l` at the time `s` (from `FNUM.unitProof_F5`, NumHi: `E_0 → E_m → ... → E_0`; NumLo: `D_0 → D_1 → ... → D_m → D_0`) -/
def UNIT_CHN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ (st : B → B), IsSt cs χ st →
    ∀ (s : ℤ) (i l : B), IsPl χ (s, i) → l ≠ i → ∀ y f (A : Finset (Vx B)), Fct χ st m (Joint χ st m s ∅) y f A →
      ∃ (x : ℕ → Vx B) (F : ℕ → Finset (Vx B)) (c : ℕ → Vx B → ℝ), F 0 = A ∧ x 0 = cl χ st m (jp χ s ∅ l) (y (jp χ s ∅ l)) ∧ (∀ k ≤ m + 1, x k ∉ A.erase (x 0) ∧ F k = insert (x k) (A.erase (x 0))) ∧
        ∀ k < m + 1, WallF χ st m (F (k + 1) : Set (Vx B)) (F k : Set (Vx B)) (x (k + 1)) (x k) (c k) ∧ c k (cl χ st m (s, i) (y (s, i))) = if k = 0 ∧ χ.colour l ≠ χ.colour i then 2 * Real.cos (Real.pi / M i l) else 0

/-- **(XIT) THE SECTION `ξ` NEAR A MIRROR POINT**, for small multiples of a bounded set `V` of `U`: if all positive roots of the `W_b` but the simple root `l` of `W_a` have on `V` a real part `≥ δ > 0` after the turn by `ang`, then `ξ(t u)` is in `TL l` for small `t > 0`, and `α_l(ξ(t u)) = t ρ α_l(u_a) (1 + O(ε))`, with one number `ρ ≠ 0`
(from the factor `hA` of `RSTART.unitProof_XI`, with `IsLoc.ratio` for all roots) -/
def UNIT_XIT : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ ξ, IsSec cs z p ξ → ∀ (a : Fin r) (l : P a), ∃ ρ : ℂ, ρ ≠ 0 ∧
  ∀ (V : Set (US P)) (δ : ℝ), Bornology.IsBounded V → 0 < δ →
    (∀ u ∈ V, ∀ b', ∀ β ∈ F16.positiveRoots (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ ≤ (Complex.exp ((ang χ m i (P b') : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b')) β (u b')).re) →
    ∀ ε : ℝ, 0 < ε → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t < t₁ → ∀ u ∈ V, ξ ((t : ℂ) • u) ∈ TL cs l.1 ∧
      ‖pr M (simpleRoot l.1) (ξ ((t : ℂ) • u)) - (t : ℂ) * ρ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ ≤ ε * ‖(t : ℂ) * ρ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖
end WALLN
end -- WD
end K1
