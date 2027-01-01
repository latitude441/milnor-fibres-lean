/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.SeamExtension
public import Library.MilnorLevelOne.VertexHub

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000
open Topology Filter

section Part2

namespace SECTU
open _root_.SECTU hiding belt_sec hub_fac hub_near unitProof_SECT

section Rect
variable {X : Type*} [TopologicalSpace X]
end Rect
end SECTU
end Part2
open Topology Filter

section Part1

namespace SECTU
open _root_.SECTU hiding belt_sec hub_fac hub_near unitProof_SECT
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 rr sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.PERC (Joint jp)
open _root_.TUBE (Lab Vx)
open _root_.HOLM (FlatCo)
open _root_.OBEDGE (tube)
open _root_.VEDGE (Dat Sec)
open _root_.VROT (lam turn S4At IsLocC)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open K1.REGKSEAM
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat ctr_im' start_of unitProof_HUB unitProof_XI
open K1.RSTART
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Tub
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
end Tub
end SECTU
end Part1
open Topology Filter

section Part3

namespace SECTU
open _root_.SECTU hiding belt_sec hub_fac hub_near unitProof_SECT
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 rr sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.PERC (Joint jp)
open _root_.TUBE (Lab Vx)
open _root_.HOLM (FlatCo)
open _root_.OBEDGE (tube)
open _root_.VEDGE (Dat Sec)
open _root_.VROT (lam turn S4At IsLocC)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open K1.REGKSEAM
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat ctr_im' start_of unitProof_HUB unitProof_XI
open K1.RSTART
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Belt
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

section H
variable {Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))} {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} {y' : ∀ a, ℤ × P a → P a →₀ ℝ} {f' : ∀ a, ℤ → F13.parabolic cs (P a)} {A' : ∀ a, Set (Set ((ℤ × P a) × (P a →₀ ℝ)))} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {xl : B → ℤ × B} {j : B}

include hM hst hm2 hP hs in
/-- the facet of the hub is a facet at `v_i`, and its parts are the facets of the hub -/
theorem hub_fac (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) :
    A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A ∧ ∀ a, (FANVM.lnk χ hm2 hP hs i κ τ 1 a A : Set (Vx (P a))) = A' a := by
  have h1 : ∀ a, A' a ∈ Fcs (pchi χ (P a)) (s' a) m := fun a => fct_mem _ (hP.irr a) (by omega) (hs a) (U.fct' a)
  have h2 : Star χ st m i κ τ 1 A' ∈ {A | A ∈ Fcs χ st m ∧ vt χ st m i 1 ∈ A} := (hF 1).1.mapsTo h1
  rw [← U.star] at h2
  exact ⟨(mem_Fs hM χ (by omega) hst).2 h2.1, h2.2, fun a => FANVM.lnk_star χ hm2 hP hs hF h1 U.star.symm a⟩

include hM hst in
/-- **THE FACET OF THE HUB BELONGS TO ALL POINTS NEAR A POINT OF THE BELT** -/
theorem hub_near (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a)) :
    ∀ᶠ u' in 𝓝 (UU (cs := cs) m (χ.colour i) x' v 1), AtL χ hm2 hP hs κ τ A (fp cs Φ u') := by
  obtain ⟨-, -, h3⟩ := hub_fac hM χ hm2 hst hP hs κ τ hF U
  refine eventually_all.2 fun a => ?_
  have h4 := U.flat a (v a) (hv a)
  have hE : Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) := ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) (by omega) (hs a) _ _
  have hFc := U.fct' a
  rw [← h3 a] at h4 hFc
  have h5 := LIFTM.star_near (hP.irr a) (pchi χ (P a)) (hs a) hm2 hFc hE h4 fun l => by rw [Complex.ofReal_re]; exact hv a l
  have e1 : (vcH (pcs cs (P a))).symm (UU (cs := cs) m (χ.colour i) x' v 1 a) = (x' a (v a, sgc m (χ.colour i))).1 := by
    show (vcH (pcs cs (P a))).symm (vc (pcs cs (P a)) (x' a (v a, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1) = _
    rw [Complex.ofReal_one, one_mul, VTX.symm_vc]
  have h6 : Tendsto (fun u : US P => Φ a ((vcH (pcs cs (P a))).symm (u a))) (𝓝 (UU (cs := cs) m (χ.colour i) x' v 1)) (𝓝 (Φ a (x' a (v a, sgc m (χ.colour i))).1)) := by
    rw [← e1]
    exact ((Φ a).continuous.comp ((vcH (pcs cs (P a))).symm.continuous.comp (continuous_apply a))).tendsto _
  filter_upwards [h6.eventually h5] with u' h9
  obtain ⟨w', h7, -⟩ := h9
  obtain ⟨B', h8, -⟩ := HOLREGM.flat_qt (hP.irr a) (pchi χ (P a)) hm2 (hs a) hFc hE h7
  exact ⟨B', h8⟩
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}
local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

/-- **`-i t_A` IS A SECTION AT THE POINTS OF THE BELT** -/
theorem belt_sec (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a))
    (G : Gd cs R R' p ξ (UU (cs := cs) m (χ.colour i) x' v 1)) : SC (UU (cs := cs) m (χ.colour i) x' v 1) fun u' => -(Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u')) := by
  obtain ⟨h, H⟩ := ls hM χ hm2 hst hP hs hF hW (by omega) hR hS G
  obtain ⟨x, hx⟩ := G.x
  obtain ⟨a1, a2, -⟩ := hub_fac hM χ hm2 hst hP hs κ τ hF U
  have h1 := hub_near hM χ hm2 hst hP hs κ τ hF U hv
  have H0 := H
  obtain ⟨-, x₁, hx₁, h2⟩ := H0
  obtain ⟨g, hg, h3⟩ := h2 A a1 a2 h1.self_of_nhds
  have H' := sc_add hM χ hm2 hst hP hs hR G H hx₁ (rneg χ hR hg)
  refine sc_germ hM χ hm2 hst hP hs ?_ H'
  filter_upwards [h1, h3] with u' b1 b2
  have := b2 b1
  show h u' + -g (ξ u') = _
  rw [← this]; ring
end H
end Belt
end SECTU
end Part3
open Topology Filter

section Part4

namespace SECTU
open _root_.SECTU hiding belt_sec hub_fac hub_near unitProof_SECT
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 rr sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.PERC (Joint jp)
open _root_.TUBE (Lab Vx)
open _root_.HOLM (FlatCo)
open _root_.OBEDGE (tube)
open _root_.VEDGE (Dat Sec)
open _root_.VROT (lam turn S4At IsLocC)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub goal_odd_of_units stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ vertexP_of_units
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU atl_W cov crd lift_ex ls near_at regk_of sc_add sc_ball sc_diff sc_equi sc_ext sc_germ sc_opn sc_uniq unitProof_GENI
open K1.REGKSEAM
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat ctr_im' start_of unitProof_HUB unitProof_XI
open K1.RSTART
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}
end Main

theorem unitProof_SECT : UNIT_SECT := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ
  have hm1 : 1 ≤ m := by omega
  have hR := H.real
  -- the constant of the sector
  let K : ℝ := |KK m| + ∑ a, |Real.tan (ang χ m i (P a))|
  have hK0 : 0 ≤ K := by positivity
  have hK1 : KK m ≤ K := (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hK2 : ∀ a, |Real.tan (ang χ m i (P a))| ≤ K := fun a => (Finset.single_le_sum (f := fun a => |Real.tan (ang χ m i (P a))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_left (abs_nonneg _))
  -- the good neighbourhood `D'`
  have hct : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have hDn : ∀ᶠ u in 𝓝 (0 : US P), (URg cs u → Gd cs R R' p ξ u) ∧ (NS cs χ m i K u → ξ u ∈ tube M) := by
    filter_upwards [gd_near χ hm1 hLo hξ hP, hct.eventually (tube_of D.dat D.hp D.hC D.hz hK0), hξ.sec] with u h1 h2 h3
    exact ⟨h1, fun h => h2 fun a l => by rw [h3 a]; exact h a l⟩
  obtain ⟨D', hD, hDo, hD0⟩ := eventually_nhds_iff.1 hDn
  have hD1 := fun u hu => (hD u hu).1
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.isOpen_iff.1 hDo 0 hD0
  let ρ : ℝ := ρ₂ / 2
  have hρ : 0 < ρ := half_pos hρ₂
  have hbD : ∀ u : US P, ‖u‖ ≤ ρ → u ∈ D' ∧ u ∈ Metric.ball (0 : US P) ρ₂ := fun u hu => by
    have : u ∈ Metric.ball (0 : US P) ρ₂ := by rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hu (half_lt_self hρ₂)
    exact ⟨hball this, this⟩
  -- `g₀ ∘ ξ` in `R`
  have addg : ∀ u ∈ D', URg cs u → NS cs χ m i K u → ∀ h, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u (fun u' => h u' + RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u')) ∧
      Sc hM χ hm2 hst hP hs κ τ R Φ ξ u (fun u' => h u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u')) := fun u hu hur hn h hh => by
    have G := hD1 u hu hur
    obtain ⟨e, he⟩ := G.x
    have g := g0_mem D.bd hm (e := e) (by rw [he]; exact (hD u hu).2 hn)
    exact ⟨sc_add hM χ hm2 hst hP hs hR G hh he g, sc_add hM χ hm2 hst hP hs hR G hh he (rneg χ hR g)⟩
  let k₁ : US P → ℂ := fun u' => -(Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u'))
  -- good points
  let Gv : (∀ a, P a → ℝ) → Prop := fun v => ∀ a, Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) (ang χ m i (P a)) (q' a) (c' a) (x' a) (v a)
  have gT : ∀ v, Gv v → ∀ s ∈ Set.Icc (0 : ℝ) 1, UU (cs := cs) m (χ.colour i) x' v s ∈ TU M P ∧ NS cs χ m i K (UU (cs := cs) m (χ.colour i) x' v s) := fun v hv s hs' => by
    refine ⟨fun a l => (((hv a).2 s hs').1 l).1, fun a l => ?_⟩
    have h1 := ((hv a).2 s hs').2.1 l
    rw [map_smul, smul_eq_mul] at h1
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right hK1 h1.1.le)⟩
  let S : Set (US P) := TU M P ∩ Metric.ball 0 ρ₂
  have hSo : IsOpen S := tu_open.inter Metric.isOpen_ball
  have hSc : Convex ℝ S := tu_conv.inter (convex_ball _ _)
  have hSD : ∀ u ∈ S, u ∈ D' ∧ URg cs u := fun u hu => ⟨hball hu.2, tu_reg hP hu.1⟩
  have ex : ∀ y₀ ∈ S, ∀ h, Sc hM χ hm2 hst hP hs κ τ R Φ ξ y₀ h → ∃ h₀, (∀ u ∈ S, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) ∧ h₀ =ᶠ[𝓝 y₀] h := fun y₀ hy₀ h hh => by
    obtain ⟨h₀, a1, a2, -⟩ := sc_ext hM χ hm2 hst hP hs hF hW hm1 hR hS hDo hD1 hSo hSD (hSc.starConvex hy₀) hy₀ hh
    exact ⟨h₀, a1, a2⟩
  have near : ∀ {h₀ : US P → ℂ}, (∀ u ∈ S, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) → ∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀ := fun {h₀} h => by
    filter_upwards [Metric.ball_mem_nhds (0 : US P) hρ₂] with u hu hT; exact h u ⟨hT, hu⟩
  by_cases hg : ∃ v, Gv v ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, UU (cs := cs) m (χ.colour i) x' v s ∈ Metric.ball (0 : US P) ρ
  swap
  · -- no good point: the formula says nothing
    have : ∃ h₀, ∀ u ∈ S, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀ := by
      by_cases hne : S.Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        obtain ⟨h, hh⟩ := ls hM χ hm2 hst hP hs hF hW hm1 hR hS (hD1 _ (hSD _ hy₀).1 (hSD _ hy₀).2)
        obtain ⟨h₀, a1, -⟩ := ex y₀ hy₀ h hh
        exact ⟨h₀, a1⟩
      · exact ⟨0, fun u hu => absurd ⟨u, hu⟩ hne⟩
    obtain ⟨h₀, a1⟩ := this
    exact ⟨h₀, near a1, Metric.ball 0 ρ, Metric.ball_mem_nhds _ hρ, fun v hv hs' => absurd ⟨v, hv, hs'⟩ hg⟩
  obtain ⟨v₀, hv₀, hs₀⟩ := hg
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have bn : ∀ {u : US P}, u ∈ Metric.ball (0 : US P) ρ → ‖u‖ ≤ ρ := fun h => (mem_ball_zero_iff.1 h).le
  have hy₀ : UU (cs := cs) m (χ.colour i) x' v₀ 1 ∈ S := ⟨(gT v₀ hv₀ 1 i1).1, (hbD _ (bn (hs₀ 1 i1))).2⟩
  have b0 := belt_sec hM χ hm2 hst hP hs κ τ hF hW hR hS U (fun a => (hv₀ a).1) (hD1 _ (hSD _ hy₀).1 (hSD _ hy₀).2)
  obtain ⟨h₀, a1, a2⟩ := ex _ hy₀ _ (addg _ (hSD _ hy₀).1 (hSD _ hy₀).2 (gT v₀ hv₀ 1 i1).2 _ b0).1
  refine ⟨h₀, near a1, Metric.ball 0 ρ, Metric.ball_mem_nhds _ hρ, fun v₁ hv₁ hs₁ => ?_⟩
  -- the rectangle
  let k₀ : US P → ℂ := fun u' => h₀ u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u')
  let V : ℝ × ℝ → ∀ a, P a → ℝ := fun e a => v₀ a + e.1 • (v₁ a - v₀ a)
  let φ : ℝ × ℝ → US P := fun e => UU (cs := cs) m (χ.colour i) x' (V e) e.2
  let g : ℝ × ℝ → US P := fun e => ((rr ρ (φ e) : ℝ) : ℂ) • φ e
  let Ω : Set (ℝ × ℝ) := {e | (∀ a, V e a ∈ Orth (P a)) ∧ (e.2 : ℂ) * sgc m (χ.colour i) ∈ Strip m}
  have hΩo : IsOpen Ω := by
    have h1 : IsOpen {e : ℝ × ℝ | ∀ a, V e a ∈ Orth (P a)} := by
      have : {e : ℝ × ℝ | ∀ a, V e a ∈ Orth (P a)} = ⋂ a, (fun e => V e a) ⁻¹' Orth (P a) := by ext e; simp
      rw [this]; exact isOpen_iInter_of_finite fun a => orth_open.preimage (by fun_prop)
    exact h1.inter ((strip_open m).preimage (by fun_prop))
  have hΩc : Convex ℝ Ω := by
    intro e he e' he' s t hs ht hst
    refine ⟨fun a => ?_, ?_⟩
    · have : V (s • e + t • e') a = s • V e a + t • V e' a := by
        funext l; simp only [V, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (1 - s - t) * v₀ a l + 0 * hst - (v₀ a l) * (1 - s - t) - (v₀ a l) * hst
      rw [this]; exact orth_conv (he.1 a) (he'.1 a) hs ht hst
    · have : (((s • e + t • e').2 : ℝ) : ℂ) * sgc m (χ.colour i) = s • ((e.2 : ℂ) * sgc m (χ.colour i)) + t • ((e'.2 : ℂ) * sgc m (χ.colour i)) := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Complex.real_smul]; push_cast; ring
      rw [this]; exact strip_conv m he.2 he'.2 hs ht hst
  have hstr : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * sgc m (χ.colour i) ∈ Strip m := fun s hs' => by
    have hh : ∀ k ≤ m, |(centre m k).im| < ((m : ℝ) + 1) * Real.pi / 2 := fun k hk => by
      have h2 : (centre m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
      have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
      have p0 := Real.pi_pos
      rw [h2, abs_lt]; constructor <;> nlinarith
    show |((s : ℂ) * sgc m (χ.colour i)).im| < _
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hs'.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs'.2) (hh _ (by split_ifs <;> omega))
  have hsq : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := fun e he => by
    refine ⟨fun a => ?_, hstr _ he.2⟩
    have : V e a = (1 - e.1) • v₀ a + e.1 • v₁ a := by funext l; simp only [V, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]; exact orth_conv (hv₀ a).1 (hv₁ a).1 (by linarith [he.1.2]) he.1.1 (by ring)
  have hφ : ContinuousOn φ Ω := continuousOn_pi.2 fun a => by
    have h1 : ContinuousOn (x' a) (Orth (P a) ×ˢ Strip m) := (D.bd' a).lift.1
    have h2 : ContinuousOn (fun e : ℝ × ℝ => x' a (V e a, (e.2 : ℂ) * sgc m (χ.colour i))) Ω := h1.comp (Continuous.continuousOn (by fun_prop)) fun e he => ⟨he.1 a, he.2⟩
    exact ((vcH (pcs cs (P a))).continuous.comp continuous_subtype_val).comp_continuousOn h2
  have hgc : ContinuousOn g Ω := (rr_cont hρ).comp_continuousOn hφ
  have hgN : ∀ e, g e ∈ {u : US P | u ∈ D' ∧ URg cs u} := fun e =>
    ⟨(hbD _ (rr_norm hρ _)).1, urg_smul (uu_reg m _ x' _ _) (Complex.ofReal_ne_zero.2 (rr_pos hρ _).ne')⟩
  have V0 : ∀ s, V (0, s) = v₀ := fun s => by funext a l; simp [V]
  have V1 : ∀ s, V (1, s) = v₁ := fun s => by funext a l; simp [V]
  have g0' : ∀ s ∈ Set.Icc (0 : ℝ) 1, g (0, s) = UU (cs := cs) m (χ.colour i) x' v₀ s := fun s hs' => by
    have e : φ (0, s) = UU (cs := cs) m (χ.colour i) x' v₀ s := by show UU (cs := cs) m _ x' (V (0, s)) s = _; rw [V0]
    show ((rr ρ (φ (0, s)) : ℝ) : ℂ) • φ (0, s) = _
    rw [e, rr_one hρ (bn (hs₀ s hs')), Complex.ofReal_one, one_smul]
  have g1' : ∀ s ∈ Set.Icc (0 : ℝ) 1, g (1, s) = UU (cs := cs) m (χ.colour i) x' v₁ s := fun s hs' => by
    have e : φ (1, s) = UU (cs := cs) m (χ.colour i) x' v₁ s := by show UU (cs := cs) m _ x' (V (1, s)) s = _; rw [V1]
    show ((rr ρ (φ (1, s)) : ℝ) : ℂ) • φ (1, s) = _
    rw [e, rr_one hρ (bn (hs₁ s hs')), Complex.ofReal_one, one_smul]
  -- `k₀` is a section at the points of the tube with the sector condition
  have k0s : ∀ u : US P, ‖u‖ ≤ ρ → u ∈ TU M P → NS cs χ m i K u → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u k₀ := fun u h1 h2 h3 =>
    (addg u (hbD u h1).1 (tu_reg hP h2) h3 _ (a1 u ⟨h2, (hbD u h1).2⟩)).2
  -- the chamber points
  have hch : ∀ e ∈ Ω, e.2 = 0 → φ e ∈ TU M P ∧ NS cs χ m i K (φ e) := fun e he h0 => by
    have key : ∀ a, ∀ l : P a, ∃ y : ℝ, 0 < y ∧ CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot l) (φ e a) = (y : ℂ) := fun a l => by
      obtain ⟨y, y1, y2, -⟩ := (D.bd' a).real (V e a) (he.1 a) 0
      refine ⟨_, y1 l, ?_⟩
      have : φ e a = OBEDGE.re2c y := by
        rw [← y2]; show vc _ (x' a (V e a, (e.2 : ℂ) * sgc m (χ.colour i))).1 = _
        rw [h0, Complex.ofReal_zero, zero_mul]
      rw [this]; exact OBEDGE.pr_re2c _ _
    refine ⟨fun a l => ?_, fun a l => ?_⟩
    · obtain ⟨y, y1, y2⟩ := key a l; rw [y2, Complex.ofReal_re]; exact y1
    · obtain ⟨y, y1, y2⟩ := key a l
      have hcos := ang_lt D.dat a
      rw [y2, mul_comm, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos y1]
      refine ⟨mul_pos y1 hcos, ?_⟩
      have h1 := hK2 a
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos, div_le_iff₀ hcos] at h1
      nlinarith
  have key := rect (N := {u : US P | u ∈ D' ∧ URg cs u}) (G := fun u h => Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h) (fun u hu h hh => (sc_opn hM χ hm2 hst hP hs hDo hD1 hR hu.1 hu.2 hh).mono fun _ h _ => h)
    (fun u hu => by
      obtain ⟨V', hV, hb⟩ := sc_ball hM χ hm2 hst hP hs hF hW hDo hD1 hm1 hR hS hu.1 hu.2
      refine ⟨V', hV, fun y hy hyN h hh => ?_⟩
      obtain ⟨h', e1, e2⟩ := hb y hy hyN.1 hyN.2 h hh
      exact ⟨h', fun z hz hzN => e1 z hz hzN.1 hzN.2, e2⟩)
    (fun u hu h h' H1 H2 hf => sc_uniq hM χ hm2 hst hP hs hF hW hDo hD1 hR hu.1 hu.2 H1 H2 hf) hΩo hΩc hsq hgc (fun e _ => hgN e) (k₀ := k₀) (k₁ := k₁)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hch (t, 0) (hsq ⟨ht, i0⟩) rfl
      exact k0s _ (rr_norm hρ _) (tu_smul (rr_pos hρ _) h1) (ns_smul (rr_pos hρ _) h2))
    (fun s hs' => by rw [g0' s hs']; exact k0s _ (bn (hs₀ s hs')) (gT v₀ hv₀ s hs').1 (gT v₀ hv₀ s hs').2)
    (fun s hs' => by rw [g1' s hs']; exact k0s _ (bn (hs₁ s hs')) (gT v₁ hv₁ s hs').1 (gT v₁ hv₁ s hs').2)
    (fun t ht => by
      -- the point is `UU v' 1` for the scaled `v'`
      have hO := (hsq (show ((t, 1) : ℝ × ℝ) ∈ _ from ⟨ht, i1⟩)).1
      let T : ℝ := Real.log (rr ρ (φ (t, 1)))
      let v' : ∀ a, P a → ℝ := fun a => Real.exp (T * kap (pchi χ (P a)) m) • V (t, 1) a
      have hka0 : ∀ a, 0 < kap (pchi χ (P a)) m := fun a => by unfold kap; positivity
      have e : g (t, 1) = UU (cs := cs) m (χ.colour i) x' v' 1 := by
        funext a
        have h1 := lift_scale (hP.irr a) hm1 (D.bd' a).wt (D.bd' a).edge (D.bd' a).pos (D.bd' a).lift (D.bd' a).real (T * kap (pchi χ (P a)) m) (hO a) (hstr 1 i1)
        show _ = vc _ (x' a (v' a, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1
        rw [show v' a = Real.exp (T * kap (pchi χ (P a)) m) • V (t, 1) a from rfl, h1, lam_real, mul_div_assoc, div_self (hka0 a).ne', mul_one, Real.exp_log (rr_pos hρ _)]
        rfl
      rw [e]
      exact belt_sec hM χ hm2 hst hP hs κ τ hF hW hR hS U (fun a l => mul_pos (Real.exp_pos _) (hO a l)) (by rw [← e]; exact hD1 _ (hgN _).1 (hgN _).2))
    (by
      rw [g0' 1 i1]
      filter_upwards [a2] with u' hu'
      show h₀ u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u') = k₁ u'
      rw [hu']; show k₁ u' + _ + -_ = _; ring)
  rw [g1' 1 i1] at key
  filter_upwards [key] with u' hu'
  have h1 : h₀ u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u') = -(Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u')) := hu'
  linear_combination h1
end SECTU
end Part4
end K1
