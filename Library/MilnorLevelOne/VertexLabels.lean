/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexHub

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000
open Topology Filter

namespace RSTART
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_LAB2 UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_LAB2 unitProof_XI
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Good
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row cl_self g0 p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph pm FACETS va)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.PERC (Joint jp)
open _root_.TUBE (Lab Vx)
open _root_.HOLM (FlatCo)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK tt
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU regk_of
open K1.REGKSEAM
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- (H2) the labels: `Φ(u)` is at the link of `A`, and the flat coordinates over `Φ(u)` at `A` are those of the components, at each point with `Re w_j > 0` at the vertex `v_i` -/
def UNIT_LAB2 : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j →
  ∀ (u : US P) (w' : ∀ a, P a → ℂ), (∀ a, FlatCo (pcs cs (P a)) (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (y' a) (A' a) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) (Φ a ((vcH (pcs cs (P a))).symm (u a))) (w' a)) → (∀ a l, 0 < (w' a l).re) →
    AtL χ hm2 hP hs κ τ A (fp cs Φ u) ∧ ∀ (e : VC cs) (w : B → ℂ), (∀ c, FANVM.pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e) = fp cs Φ u c) → FlatCo cs χ st m (Joint χ st m (bs (χ.colour i)) ∅) y (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) xl e w → 0 < (w j).re →
      ∀ a (l : P a) l', xl l' = jp χ (bs (χ.colour i)) ∅ l.1 → w l' = w' a l

theorem unitProof_LAB2 : UNIT_LAB2 := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U u w' hw' hpos
  have hm1 : 1 ≤ m := hm.pos
  have hFc : ∀ a, A' a ∈ Fcs (pchi χ (P a)) (s' a) m := fun a => fct_mem _ (hP.irr a) hm1 (hs a) (U.fct' a)
  have hl : ∀ a, (FANVM.lnk χ hm2 hP hs i κ τ 1 a A : Set (Vx (P a))) = A' a := fun a => FANVM.lnk_star χ hm2 hP hs hF hFc U.star.symm a
  have hE : ∀ a, Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) := fun a => ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) hm1 (hs a) _ _
  have hfct : ∀ a, Fct (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (y' a) (f' a) (FANVM.lnk χ hm2 hP hs i κ τ 1 a A : Set (Vx (P a))) := fun a => by rw [hl a]; exact U.fct' a
  have hco := fun a => (FANVM.co_iff (hP.irr a) (pchi χ (P a)) hm2 (hs a) (hfct a) (hE a) _ (w' a)).1 (by rw [hl a]; exact hw' a)
  refine ⟨fun a => (hco a).1, fun e w he hw hj a l l' hl' => ?_⟩
  obtain ⟨⟨A₁, h1⟩, h2⟩ := (FANVM.co_iff hM χ hm2 hst U.fct U.enu e w).1 hw
  have hv : STARM.vt χ st m xl y j = LINKM.vt χ st m i 1 := by
    show cl χ st m (xl j) (y (xl j)) = cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i))
    rw [U.plc, U.vec, map_one]; rfl
  have hu : 0 < psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i 1) := by
    have h3 := h2 j
    rw [hv] at h3
    have h4 : (w j).re = psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i 1) := by
      rw [h3]; unfold PM.QA; simp; rfl
    rwa [h4] at hj
  obtain ⟨-, -, h5⟩ := FANVM.pz_at hM χ hm2 hst hP hs hF hW 1 a hu h1
  set v' := STARM.vt (pchi χ (P a)) (s' a) m (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) (y' a) l with hv'
  have hvm : v' ∈ A' a := ((U.fct' a).vec _).2 ⟨_, (hE a).1 l, rfl⟩
  have hvl : v' ∈ FANVM.lnk χ hm2 hP hs i κ τ 1 a A := by rw [← Finset.mem_coe, hl a]; exact hvm
  have h6 := h5 v' hvl
  rw [he a] at h6
  -- the place of the image
  have hkp : κ a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l) = jp χ (bs (χ.colour i)) ∅ l.1 := by
    cases hc : χ.colour l.1
    · rw [jp_f (χ := pchi χ (P a)) _ (show (pchi χ (P a)).colour l = false from hc), jp_f (χ := χ) _ hc]
      exact hL.b0 a l hc 0 (Nat.zero_le _)
    · rw [jp_t (χ := pchi χ (P a)) _ (show (pchi χ (P a)).colour l = true from hc), jp_t (χ := χ) _ hc]
      obtain ⟨b1, b2⟩ := hL.b1 a l hc
      cases χ.colour i
      · exact b2 0 (Nat.zero_le _)
      · exact b1
  -- the vertex of the image
  have h7 : ph cs i κ τ 1 a v' = STARM.vt χ st m xl y l' := by
    have h8 : ph cs i κ τ 1 a v' ∈ (A : Set (Vx B)) := by rw [U.star]; exact Or.inr ⟨a, v', hvm, rfl⟩
    obtain ⟨b, hb, h9⟩ := (U.fct.vec _).1 h8
    have h10 : pm cs i κ τ 1 a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l, y' a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l)) ∈ cl χ st m b (y b) := by
      rw [← h9]; exact ⟨_, cl_self (hP.irr a) _ (hs a) _ _, rfl⟩
    obtain ⟨n, h11, -⟩ := cl_sl h10
    have h12 : xl l' = shk χ st m n b := by rw [hl', ← hkp]; exact h11
    rw [h9]
    show _ = cl χ st m (xl l') (y (xl l'))
    rw [h12]; exact (TUBE.vtx_sh hM χ hst U.fct hb n).symm
  rw [h2 l', ← h7, ← h6]
  exact ((hco a).2 l).symm
end RSTART
end K1
