/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexChart

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000
open Topology Filter

namespace VTX
open _root_.VTX hiding AtL IxM KM PcM PcM_closed PcM_cov QA_aff QM RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_SC UNIT_TAUK cM chartM chart_one coM datM datX fan_chart fp_ub lnk_F mirM rM small st_closed stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_EXT_of_SC unitProof_FEQ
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
open K1.FANVM (lnk)
open _root_.FANVM (tA)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Sys
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {r : ℕ} {P : Fin r → Set B}
end Sys

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

/-- the fans of the components -/
noncomputable abbrev QM (c : Fin r) : PM (Set ((ℤ × P c) × (P c →₀ ℝ))) ((P c →₀ ℝ) × (P c →₀ ℝ)) := MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

abbrev IxM : Type := FANDAT.Ix (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (QM χ hm2 hP hs)

noncomputable abbrev rM : IxM χ hm2 hP hs → MM P := FANDAT.ray (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (QM χ hm2 hP hs) (eE P)

noncomputable abbrev cM : MM P → IxM χ hm2 hP hs → ℝ := FANDAT.co (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (QM χ hm2 hP hs) (eE P)

/-- the staircase data, for a set `R` that sees only the cone -/
theorem datM {R : Set (MM P)} (hR : ∀ p p', (∀ i, cM χ hm2 hP hs p i = 0 ↔ cM χ hm2 hP hs p' i = 0) → p ∈ R → p' ∈ R) : STAIR.Dat (rM χ hm2 hP hs) (cM χ hm2 hP hs) Set.univ R ∧ (∀ p (l : ℝ), 0 ≤ l → cM χ hm2 hP hs (l • p) = fun i => l * cM χ hm2 hP hs p i) := by
  have hcone : FANDAT.Cone (QM χ hm2 hP hs) fun _ => Set.univ := fun c z z' _ _ _ => trivial
  obtain ⟨d1, d2, -, -⟩ := FANDAT.unitProof_FANDAT (QM χ hm2 hP hs) (eE P) (fun _ => Set.univ) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 a).comp (hecM c)) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 a).comp (hecM c)) hcone
  refine ⟨⟨d1.cont, d1.nn, d1.rep, d1.closed, d1.cone, fun p hp hpR t h0 h1 => hR p _ (fun i => ?_) hpR⟩, d2⟩
  have e : cM χ hm2 hP hs (STAIR.pt (rM χ hm2 hP hs) t) i = t i := congrFun (d1.cone p hp t h0 fun i => (h1 i).1).2 i
  rw [e]; exact h1 i

/-- the coordinates of a translated point -/
theorem coM {p : MM P} {l : IxM χ hm2 hP hs} {s : ℝ} (h0 : 0 < cM χ hm2 hP hs p l) (h1 : -cM χ hm2 hP hs p l < s) (k : IxM χ hm2 hP hs) :
    cM χ hm2 hP hs (p + s • rM χ hm2 hP hs l) k = cM χ hm2 hP hs p k + s * cM χ hm2 hP hs (rM χ hm2 hP hs l) k := by
  have hcone : FANDAT.Cone (QM χ hm2 hP hs) fun _ => Set.univ := fun c z z' _ _ _ => trivial
  obtain ⟨-, -, d3, -⟩ := FANDAT.unitProof_FANDAT (QM χ hm2 hP hs) (eE P) (fun _ => Set.univ) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 a).comp (hecM c)) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 a).comp (hecM c)) hcone
  have e1 : cM χ hm2 hP hs (p + s • rM χ hm2 hP hs l) k = cM χ hm2 hP hs p k + if k = l then s else 0 := (d3 p l s h0 h1).1 k
  have e2 : cM χ hm2 hP hs (rM χ hm2 hP hs l) k = if k = l then 1 else 0 := (FANDAT.co_ray (P := QM χ hm2 hP hs) (e := eE P) l).1 k
  rw [e1, e2]; split_ifs <;> ring

/-- the chart numbers `Q_A` of a component are linear in the coordinates, so affine along the rays -/
theorem QA_aff {p : MM P} {l : IxM χ hm2 hP hs} {s : ℝ} (h0 : 0 < cM χ hm2 hP hs p l) (h1 : -cM χ hm2 hP hs p l < s) (c : Fin r) (A : Finset (Set ((ℤ × P c) × (P c →₀ ℝ)))) (v) (hv : v ∈ (QM χ hm2 hP hs c).V) :
    (QM χ hm2 hP hs c).QA A (eE P (p + s • rM χ hm2 hP hs l) c) v = (QM χ hm2 hP hs c).QA A (eE P p c) v + (s : ℂ) * (QM χ hm2 hP hs c).QA A (eE P (rM χ hm2 hP hs l) c) v := by
  have h := coM χ hm2 hP hs h0 h1
  have a1 : (QM χ hm2 hP hs c).psi (eE P (p + s • rM χ hm2 hP hs l) c) v = (QM χ hm2 hP hs c).psi (eE P p c) v + s * (QM χ hm2 hP hs c).psi (eE P (rM χ hm2 hP hs l) c) v := h ⟨c, false, v, hv⟩
  have a2 : (QM χ hm2 hP hs c).im A (eE P (p + s • rM χ hm2 hP hs l) c) v = (QM χ hm2 hP hs c).im A (eE P p c) v + s * (QM χ hm2 hP hs c).im A (eE P (rM χ hm2 hP hs l) c) v := by
    unfold PM.im
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have a3 : (QM χ hm2 hP hs c).phi (eE P (p + s • rM χ hm2 hP hs l) c) b = (QM χ hm2 hP hs c).phi (eE P p c) b + s * (QM χ hm2 hP hs c).phi (eE P (rM χ hm2 hP hs l) c) b := h ⟨c, true, b, hb⟩
    rw [a3]; ring
  unfold PM.QA
  rw [a1, a2]; push_cast; ring

/-- the mirrors through a point of `U` see only the cone of its image -/
theorem mirM {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (hΦ : ∀ c (g : F13.parabolic cs (P c)) e, Φ c (g • e) = g • Φ c e) {p p' : MM P} (h : ∀ i, cM χ hm2 hP hs p i = 0 ↔ cM χ hm2 hP hs p' i = 0) (j : JJ cs P) :
    aU cs j ((PhiM cs Φ).symm p) = 0 ↔ aU cs j ((PhiM cs Φ).symm p') = 0 := by
  obtain ⟨c, b⟩ := j
  obtain ⟨t, ht⟩ := EXTENDM.mirr (cs := pcs cs (P c)) b
  have key : ∀ q : MM P, aU cs ⟨c, b⟩ ((PhiM cs Φ).symm q) = 0 ↔ ∀ x, (psiV (pchi χ (P c)) (s' c) m (eE P q c) x ≠ 0 ∨ phiV (pchi χ (P c)) (s' c) m (eE P q c) x ≠ 0) → Wa (pcs cs (P c)) t x = x := fun q => by
    obtain ⟨X, hX⟩ : ∃ X : VC (pcs cs (P c)), X = (Φ c).symm (q c) := ⟨_, rfl⟩
    have hy : Φ c X = q c := by rw [hX]; exact (Φ c).apply_symm_apply _
    have e0 : eE P q c = (toVC (pcs cs (P c))).symm (Φ c X) := by rw [hy]; rfl
    have e1 : aU cs ⟨c, b⟩ ((PhiM cs Φ).symm q) = 0 ↔ t • X = X := by
      rw [ht, hX]; exact Iff.rfl
    have e2 : t • X = X ↔ t • Φ c X = Φ c X :=
      ⟨fun h1 => by rw [← hΦ, h1], fun h1 => (Φ c).injective (by rw [hΦ]; exact h1)⟩
    have e3 := sm_symm (cs := pcs cs (P c)) t (Φ c X)
    rw [e1, e2, e0]
    refine Iff.trans ?_ (fix_iff' (hP.irr c) (pchi χ (P c)) hm2 (hs c) t _)
    rw [← e3]
    exact ((toVC (pcs cs (P c))).symm.injective.eq_iff).symm
  rw [key, key]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ (QM χ hm2 hP hs c).V
  · have h1 : psiV (pchi χ (P c)) (s' c) m (eE P p c) x = 0 ↔ psiV (pchi χ (P c)) (s' c) m (eE P p' c) x = 0 := h ⟨c, false, x, hx⟩
    have h2 : phiV (pchi χ (P c)) (s' c) m (eE P p c) x = 0 ↔ phiV (pchi χ (P c)) (s' c) m (eE P p' c) x = 0 := h ⟨c, true, x, hx⟩
    rw [ne_eq, ne_eq, ne_eq, ne_eq, h1, h2]
  · have h1 : ∀ z, psiV (pchi χ (P c)) (s' c) m z x = 0 ∧ phiV (pchi χ (P c)) (s' c) m z x = 0 := fun z => FANDAT.supp_V (P := QM χ hm2 hP hs c) z hx
    simp only [(h1 _).1, (h1 _).2, ne_eq, not_true_eq_false, or_self, false_implies]

/-- `u` near `0` if and only if its coordinates are small: the regions `c < δ` are small -/
theorem small {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (h0 : PhiM cs Φ 0 = 0) {N : Set (US P)} (hN : N ∈ 𝓝 (0 : US P)) : ∃ δ > 0, ∀ u, (∀ k, cM χ hm2 hP hs (PhiM cs Φ u) k < δ) → u ∈ N := by
  obtain ⟨d1, -⟩ := datM χ hm2 hP hs (R := Set.univ) fun _ _ _ _ => trivial
  have hc : Continuous fun t : IxM χ hm2 hP hs → ℝ => (PhiM cs Φ).symm (STAIR.pt (rM χ hm2 hP hs) t) := (PhiM cs Φ).symm.continuous.comp STAIR.pt_cont
  have h1 : (PhiM cs Φ).symm (STAIR.pt (rM χ hm2 hP hs) 0) = 0 := by
    have : STAIR.pt (rM χ hm2 hP hs) 0 = 0 := by unfold STAIR.pt; simp
    rw [this, ← h0, Homeomorph.symm_apply_apply]
  have h2 := hc.continuousAt (x := 0) (by rw [h1]; exact hN)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have h4 : cM χ hm2 hP hs (PhiM cs Φ u) ∈ Metric.ball (0 : IxM χ hm2 hP hs → ℝ) δ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    intro k; rw [Real.norm_eq_abs, abs_of_nonneg (d1.nn _ k)]; exact hu k
  have h5 := h3 h4
  simp only [Set.mem_preimage] at h5
  rwa [d1.rep, Homeomorph.symm_apply_apply] at h5
end Main
end VTX

namespace VTX
open _root_.VTX hiding AtL IxM KM PcM PcM_closed PcM_cov QA_aff QM RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_SC UNIT_TAUK cM chartM chart_one coM datM datX fan_chart fp_ub lnk_F mirM rM small st_closed stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_EXT_of_SC unitProof_FEQ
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
open K1.FANVM (lnk)
open _root_.FANVM (tA)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section One
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the closed star of a facet is closed -/
theorem st_closed (L : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : IsClosed {q : (B → ℝ) × (B → ℝ) | ∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm q) L B'} := by
  have e : {q : (B → ℝ) × (B → ℝ) | ∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm q) L B'} = ⋃ D : {D // D ∈ (MP hM χ hm2 hst).F}, {q : (B → ℝ) × (B → ℝ) | (MP hM χ hm2 hst).At ((toVC cs).symm q) L D.1} := by
    ext q
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨D, h⟩ => ⟨⟨D, ((MP hM χ hm2 hst).lkF h.1).2⟩, h⟩, fun ⟨D, h⟩ => ⟨D.1, h⟩⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun D => ?_
  have hsy : Continuous fun q : (B → ℝ) × (B → ℝ) => (toVC cs).symm q := (COVERM.TV cs).symm.continuous
  have c1 : ∀ a, Continuous fun q : (B → ℝ) × (B → ℝ) => (MP hM χ hm2 hst).psi ((toVC cs).symm q) a := fun a => ((crd_all hM χ hm2 hst).1 a).comp hsy
  have c2 : ∀ a, Continuous fun q : (B → ℝ) × (B → ℝ) => (MP hM χ hm2 hst).phi ((toVC cs).symm q) a := fun a => ((crd_all hM χ hm2 hst).2.1 a).comp hsy
  unfold PM.At
  refine IsClosed.and isClosed_const (IsClosed.and ?_ ?_)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (c1 a) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (c2 a) continuous_const

/-- **the chart of a facet `L`**: the numbers `Q_L ∘ Φ` at the vertices of `L` are, on the points that belong to `L`, a holomorphic chart at each regular point -/
theorem chart_one {Φ : VC cs ≃ₜ VC cs} {R' : Reg cs → Set ((B → ℂ) → ℂ)}
    (hp : ∀ (e : Reg cs) C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x (Φ e.1) w) →
      ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun z => g z i) ∈ R' e) ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x (Φ e'.1) w → w = g (vc cs e'.1))
    {L : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (hL : L ∈ (MP hM χ hm2 hst).F) : ∃ v : B → Set ((ℤ × B) × (B →₀ ℝ)), (∀ j, v j ∈ (MP hM χ hm2 hst).V) ∧
      ∀ e : Reg cs, (∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm (Φ e.1)) L B') → ∃ G : (B → ℂ) → B → ℂ, AnalyticAt ℂ G (vc cs e.1) ∧ (fderiv ℂ G (vc cs e.1)).IsInvertible ∧
        ∀ᶠ x in 𝓝 (vc cs e.1), (∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm (Φ ((vcH cs).symm x))) L B') → (fun j => (MP hM χ hm2 hst).QA L ((toVC cs).symm (Φ ((vcH cs).symm x))) (v j)) = G x := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst ((mem_Fs hM χ hm hst).1 hL)
  obtain ⟨xl, hxl⟩ := enu_ex hM χ hm hst hA.clu
  have hl := STARM.lst_vt χ hM hst hA hxl
  refine ⟨STARM.vt χ st m xl y, fun j => PM.sub_V hL (hl.mem j), fun e he => ?_⟩
  obtain ⟨g, g1, -, g3⟩ := hp e C y f _ xl hA hxl ⟨_, (FANVM.co_iff hM χ hm2 hst hA hxl _ _).2 ⟨he, fun _ => rfl⟩⟩
  refine ⟨g, analyticAt_pi_iff.2 fun j => (g1.1 j).1, g1.2, ?_⟩
  filter_upwards [CLRFUNIQ.vc_nhds cs e g3, CLHREAL.reg_nhds cs e] with x h1 h2 h3
  obtain ⟨e', rfl⟩ := CLRFUNIQ.reg_of cs h2
  have e1 : (vcH cs).symm (vc cs e'.1) = e'.1 := (vcH cs).symm_apply_apply e'.1
  rw [e1] at h3 ⊢
  exact h1 e' rfl _ ((FANVM.co_iff hM χ hm2 hst hA hxl _ _).2 ⟨h3, fun _ => rfl⟩)
end One

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

/-- the facets of the star of `v_i` -/
abbrev KM (i : B) : Type := {A : Finset Cl // A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A}

/-- the points that belong to `A` -/
def PcM (A : Finset Cl) : Set (MM P) := {q | AtL χ hm2 hP hs κ τ A (eE P q)}

theorem PcM_closed (A : Finset Cl) : IsClosed (PcM χ hm2 κ τ hP hs A) := by
  have : PcM χ hm2 κ τ hP hs A = ⋂ c, {q : MM P | q c ∈ {z : (P c → ℝ) × (P c → ℝ) | ∃ B', (QM χ hm2 hP hs c).At ((toVC (pcs cs (P c))).symm z) (lnk χ hm2 hP hs i κ τ 1 c A) B'}} := by
    ext q; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun c => (st_closed (hP.irr c) (pchi χ (P c)) hm2 (hs c) _).preimage (continuous_apply c)
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF hW in
theorem PcM_cov (q : MM P) : ∃ A : KM hM χ hm2 hst i, q ∈ PcM χ hm2 κ τ hP hs A.1 := by
  obtain ⟨y, s, -, -, -, -, h1, -⟩ := FANVM.fibre hM χ hm2 hst hP hs hF hW 1
  obtain ⟨a1, a2, -⟩ := h1 (eE P q, 1) (by simp)
  obtain ⟨A, A', hA⟩ := (MP hM χ hm2 hst).at_ex (s (eE P q, 1))
  obtain ⟨b1, -⟩ := (show _ ∧ _ from ⟨((MP hM χ hm2 hst).lkF hA.1).1, trivial⟩)
  have b2 : vt χ st m i 1 ∈ A := by by_contra hn; exact absurd (hA.2.1 _ hn) a1.ne'
  refine ⟨⟨A, b1, b2⟩, fun c => ?_⟩
  have b3 := (FANVM.pz_at hM χ hm2 hst hP hs hF hW 1 c a1 hA).2.1
  rwa [a2 c] at b3

include hF hW in
theorem lnk_F (A : KM hM χ hm2 hst i) (c : Fin r) : lnk χ hm2 hP hs i κ τ 1 c A.1 ∈ (QM χ hm2 hP hs c).F := (FANVM.lnk_ok hM χ hm2 hst hP hs hF hW 1 c).fac A.1 A.2.1 A.2.2

include hF hW in
/-- **the charts of the pieces** -/
theorem chartM {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (S : Small cs χ m st s' R' Φ) :
    ∃ F : KM hM χ hm2 hst i → MM P → US P,
      (∀ A, ∀ p ∈ PcM χ hm2 κ τ hP hs A.1, ∀ l (s : ℝ), 0 < cM χ hm2 hP hs p l → -cM χ hm2 hP hs p l < s → F A (p + s • rM χ hm2 hP hs l) = F A p + s • F A (rM χ hm2 hP hs l)) ∧
      ∀ u₀, URg cs u₀ → ∀ A : KM hM χ hm2 hst i, PhiM cs Φ u₀ ∈ PcM χ hm2 κ τ hP hs A.1 → ∃ w : US P → US P, AnalyticAt ℂ w u₀ ∧ (fderiv ℂ w u₀).IsInvertible ∧ ∀ᶠ u in 𝓝 u₀, PhiM cs Φ u ∈ PcM χ hm2 κ τ hP hs A.1 → F A (PhiM cs Φ u) = w u := by
  have h0 := fun (A : KM hM χ hm2 hst i) c => chart_one (hP.irr c) (pchi χ (P c)) hm2 (hs c) (Φ := Φ c) (R' := R' c) (S.perR c) (lnk_F hM χ hm2 hst κ τ hP hs hF hW A c)
  choose v v1 v2 using h0
  refine ⟨fun A q c j => (QM χ hm2 hP hs c).QA (lnk χ hm2 hP hs i κ τ 1 c A.1) (eE P q c) (v A c j), fun A p _ l s h1 h2 => ?_, fun u₀ hu A hA => ?_⟩
  · funext c j
    exact QA_aff χ hm2 hP hs h1 h2 c _ _ (v1 A c j)
  · have key := fun c => v2 A c ⟨_, reg_u cs hu c⟩ (hA c)
    choose G g1 g2 g3 using key
    simp only [vcs] at g1 g2 g3
    choose L hL using g2
    have d1 : ∀ c, HasFDerivAt (fun u : US P => G c (u c)) ((L c : (P c → ℂ) →L[ℂ] (P c → ℂ)).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c)) u₀ := fun c => by
      have h1 : HasFDerivAt (G c) (L c : (P c → ℂ) →L[ℂ] (P c → ℂ)) (u₀ c) := by rw [hL c]; exact (g1 c).differentiableAt.hasFDerivAt
      exact h1.comp u₀ (hasFDerivAt_apply c u₀)
    refine ⟨fun u c => G c (u c), ?_, ⟨ContinuousLinearEquiv.piCongrRight L, ?_⟩, ?_⟩
    · refine analyticAt_pi_iff.2 fun c => ?_
      exact AnalyticAt.comp (f := fun u : US P => u c) (g1 c) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c).analyticAt u₀)
    · rw [(hasFDerivAt_pi.2 d1).fderiv]; rfl
    · have h2 : ∀ᶠ u in 𝓝 u₀, ∀ c, (∃ B', (QM χ hm2 hP hs c).At ((toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (u c)))) (lnk χ hm2 hP hs i κ τ 1 c A.1) B') →
          (fun j => (QM χ hm2 hP hs c).QA (lnk χ hm2 hP hs i κ τ 1 c A.1) ((toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (u c)))) (v A c j)) = G c (u c) :=
        eventually_all.2 fun c => (continuous_apply c).continuousAt.eventually (g3 c)
      filter_upwards [h2] with u hu hA'
      funext c
      exact hu c (hA' c)
end Main
end VTX

namespace VTX
open _root_.VTX hiding AtL IxM KM PcM PcM_closed PcM_cov QA_aff QM RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_SC UNIT_TAUK cM chartM chart_one coM datM datX fan_chart fp_ub lnk_F mirM rM small st_closed stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_EXT_of_SC unitProof_FEQ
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
open CLJUMP CLSOL
open _root_.HOLM (FlatCo)
open K1.FANVM (lnk)
open _root_.FANVM (tA)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Roots
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "gf" => F16.CoxeterMatrix.geometricForm
end Roots

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {i : B} {r : ℕ} {P : Fin r → Set B}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}
end Main
end VTX

namespace VTX
open _root_.VTX hiding AtL IxM KM PcM PcM_closed PcM_cov QA_aff QM RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_SC UNIT_TAUK cM chartM chart_one coM datM datX fan_chart fp_ub lnk_F mirM rM small st_closed stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_EXT_of_SC unitProof_FEQ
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
open K1.FANVM (lnk)
open _root_.FANVM (tA)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **(Sc), THE SCALING ESTIMATE FOR `k`.** The hypotheses of `UNIT_EXT` without `NormK`. `u'` is the point whose base point in the fans is `l` times that of `u`, `0 < l ≤ 1`. `a` is the value at the vertex along the scaling paths; `NormK` gives `a = 1` (in the proof of `UNIT_EXT`). The numbers `t_A` do not occur: they are homogeneous of degree 1 (`UNIT_DATM`). -/
def UNIT_SC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)), IsRealFormm cs χ m R →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p →
    ∀ ξ, IsSec cs z p ξ → ∀ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k →
      ∃ a : ℂ, ∃ N ∈ 𝓝 (0 : US P), ∃ C al : ℝ, 0 < al ∧ ∀ u ∈ N, URg cs u → ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ u' : US P, fp cs Φ u' = l • fp cs Φ u → ‖(k u' - a) - l * (k u - a)‖ ≤ C * l ^ al

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF hW in
/-- **the data of `TREXTP`** from the data of the vertex -/
theorem datX {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ}
    (S : Small cs χ m st s' R' Φ) (L : Loc cs χ m R R' i z t p) {ξ : US P → B → ℂ} (hξ : IsSec cs z p ξ) {k : US P → ℂ} (hk : RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k) (a : ℂ) {N : Set (US P)} (hN : N ∈ 𝓝 (0 : US P)) :
    ∃ F : KM hM χ hm2 hst i → MM P → US P, ∃ δ > 0, (∀ u, (∀ l, cM χ hm2 hP hs (PhiM cs Φ u) l < δ) → u ∈ N) ∧
      TREXTP.Dat (aU cs (P := P)) (PhiM cs Φ) (rM χ hm2 hP hs) (cM χ hm2 hP hs) (fun A : KM hM χ hm2 hst i => PcM χ hm2 κ τ hP hs A.1) F
        (fun A q => Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P q) : ℂ)) (SS R ξ a) (fun u => k u - a) δ := by
  have hm : 1 ≤ m := by omega
  have hΦ : ∀ c (g : F13.parabolic cs (P c)) e, Φ c (g • e) = g • Φ c e := fun c => (S.hol c).2.1
  obtain ⟨F, f1, f2⟩ := chartM hM χ hm2 hst κ τ hP hs hF hW S
  have hev := hk.ev.and (hξ.an.eventually_analyticAt.and (winM (χ := χ) hM hm hR hP L hξ a))
  obtain ⟨δ, hδ, hsm⟩ := small χ hm2 hP hs (PhiM_zero χ S) (Filter.inter_mem hev hN)
  refine ⟨F, δ, hδ, fun u hu => (hsm u hu).2, ?_⟩
  have hreg : ∀ p p', (∀ l, cM χ hm2 hP hs p l = 0 ↔ cM χ hm2 hP hs p' l = 0) → ∀ j, aU cs j ((PhiM cs Φ).symm p) = 0 ↔ aU cs j ((PhiM cs Φ).symm p') = 0 := fun p p' h j => mirM χ hm2 hP hs hΦ h j
  exact {
    dat := (datM χ hm2 hP hs (R := {p | (PhiM cs Φ).symm p ∈ EXTENDM.Rr (aU cs (P := P))}) fun p p' h hp j h0 => hp j ((hreg p p' h j).2 h0)).1
    mir := hreg
    an := fun u g h => SS_an hR h
    cl := fun A => PcM_closed χ hm2 κ τ hP hs A.1
    cov := PcM_cov hM χ hm2 hst κ τ hP hs hF hW
    aff := fun A q hq l s h0 h1 => by
      obtain ⟨a1, a2⟩ := tt_ray hM χ hm2 hst hP hs κ τ A.1 q l h0 s h1
      refine ⟨a1.2 hq, f1 A q hq l s h0 h1, ?_⟩
      have a3 : tt hM χ hm2 hst hP hs κ τ A.1 (eE P (q + s • rM χ hm2 hP hs l)) = tt hM χ hm2 hst hP hs κ τ A.1 (eE P q) + s * tt hM χ hm2 hst hP hs κ τ A.1 (eE P (rM χ hm2 hP hs l)) := a2
      show Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P (q + s • rM χ hm2 hP hs l)) : ℂ) = _
      rw [a3, Complex.real_smul]; push_cast; ring
    cont := fun u hu hs' => ((hsm u hs').1.1 ((Rr_iff cs u).1 hu)).1.sub continuousAt_const
    chart := fun u hu _ A hA => f2 u ((Rr_iff cs u).1 hu) A hA
    germ := fun u hu hs' A hA => by
      obtain ⟨-, x, hx, h1⟩ := (hsm u hs').1.1 ((Rr_iff cs u).1 hu)
      obtain ⟨f, hf, h2⟩ := h1 A.1 A.2.1 A.2.2 hA
      refine ⟨_, ⟨(hsm u hs').1.2.1, x, hx, f, hf, rfl⟩, ?_⟩
      filter_upwards [h2] with u' h3 h4
      have h5 := h3 h4
      show k u' - a = f (ξ u') - a - Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P (PhiM cs Φ u')) : ℂ)
      rw [← h5]; show _ = k u' + Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P (PhiM cs Φ u')) : ℂ) - a - _
      ring
    win := fun u j hj hs' => (hsm u hs').1.2.2 j hj }
end Main

theorem unitProof_EXT_of_SC : UNIT_SC → UNIT_EXT := by
  intro hSC B W _ _ M _ _ cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p S L ξ hξ k hk hn
  obtain ⟨a, N, hN, C, al, hal, hsc⟩ := hSC B W M cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p S L ξ hξ k hk
  obtain ⟨F, δ, hδ, hsm, D⟩ := datX hM χ hm2 hst κ τ hP hs hF hW hR S L hξ hk a hN
  have hPz := PhiM_zero (st := st) χ S
  have hΦ : ∀ c (g : F13.parabolic cs (P c)) e, Φ c (g • e) = g • Φ c e := fun c => (S.hol c).2.1
  have scal := (datM χ hm2 hP hs (R := Set.univ) fun _ _ _ _ => trivial).2
  have fpl : ∀ (q : MM P) (l : ℝ), fp cs Φ ((PhiM cs Φ).symm (l • q)) = l • fp cs Φ ((PhiM cs Φ).symm q) := fun q l => by
    rw [← eE_Phi, ← eE_Phi, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, map_smul]
  haveI : Finite (KM hM χ hm2 hst i) := Set.Finite.to_subtype (s := {A : Finset (Set ((ℤ × B) × (B →₀ ℝ))) | A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A}) ((Finset.finite_toSet (MP hM χ hm2 hst).F).subset fun A (h : A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A) => h.1)
  obtain ⟨H, h1, h2⟩ := TREXTP.unitProof_HEXT (US P) (MM P) (US P) (JJ cs P) (IxM χ hm2 hP hs) (KM hM χ hm2 hst i) (aU cs) (PhiM cs Φ) (rM χ hm2 hP hs) (cM χ hm2 hP hs) _ F _ (SS R ξ a) _ δ
    (aU_ne cs hP.irr χ) hδ D scal C al hal fun q hq hqR l l0 l1 => by
      refine hsc ((PhiM cs Φ).symm q) (hsm _ fun l => by rw [Homeomorph.apply_symm_apply]; exact hq l) ((Rr_iff cs _).1 hqR) l l0 l1 _ (fpl q l)
  -- the region is a neighbourhood of `0`
  have hc0 : ∀ l, cM χ hm2 hP hs (PhiM cs Φ 0) l = 0 := fun l => by
    have := congrFun (scal 0 0 le_rfl) l
    rw [hPz]; rw [smul_zero] at this; rw [this, zero_mul]
  have hcc : ∀ l, Continuous fun u => cM χ hm2 hP hs (PhiM cs Φ u) l := fun l => (continuous_apply l).comp (D.dat.cont.comp (PhiM cs Φ).continuous)
  have hU : {u : US P | ∀ l, cM χ hm2 hP hs (PhiM cs Φ u) l < δ} ∈ 𝓝 (0 : US P) := by
    have : ∀ᶠ u in 𝓝 (0 : US P), ∀ l, cM χ hm2 hP hs (PhiM cs Φ u) l < δ := eventually_all.2 fun l => (hcc l).continuousAt.eventually (gt_mem_nhds (show cM χ hm2 hP hs (PhiM cs Φ 0) l < δ from (hc0 l).symm ▸ hδ))
    exact this
  have H0c : ContinuousAt H 0 := h1.continuousAt hU
  obtain ⟨u₀, n1, n2⟩ := hn
  have hseg : Tendsto (fun s : ℝ => (s : ℂ) • u₀) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => (s : ℂ) • u₀ := by fun_prop
    have h3 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have hs01 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs using hs
  -- `H 0 = 0`, along a scaling path
  have H0 : H 0 = 0 := by
    obtain ⟨s, ⟨s0, s1⟩, hs2⟩ := (hs01.and (hseg.eventually hU)).exists
    set v := (s : ℂ) • u₀ with hv
    have hvR : URg cs v := n1 s s0 s1
    have hpath : Tendsto (fun l : ℝ => (PhiM cs Φ).symm (l • PhiM cs Φ v)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun l : ℝ => (PhiM cs Φ).symm (l • PhiM cs Φ v) := (PhiM cs Φ).symm.continuous.comp (by fun_prop)
      have h4 := h3.tendsto 0
      simp only [zero_smul] at h4
      rw [← hPz, Homeomorph.symm_apply_apply] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have hbd : ∀ᶠ l : ℝ in 𝓝[>] 0, ‖H ((PhiM cs Φ).symm (l • PhiM cs Φ v))‖ ≤ C * l ^ al + l * ‖k v - a‖ := by
      filter_upwards [hs01] with l ⟨l0, l1⟩
      have g1 : ∀ x, cM χ hm2 hP hs (PhiM cs Φ ((PhiM cs Φ).symm (l • PhiM cs Φ v))) x < δ := fun x => by
        rw [Homeomorph.apply_symm_apply, scal _ l l0.le]
        have h5 := D.dat.nn (PhiM cs Φ v) x
        have h6 : cM χ hm2 hP hs (PhiM cs Φ v) x < δ := hs2 x
        show l * cM χ hm2 hP hs (PhiM cs Φ v) x < δ
        nlinarith
      have g2 : (PhiM cs Φ).symm (l • PhiM cs Φ v) ∈ EXTENDM.Rr (aU cs (P := P)) := fun j h0 => by
        have h5 := (D.mir (l • PhiM cs Φ v) (PhiM cs Φ v) (fun x => by rw [scal _ l l0.le]; simp [l0.ne']) j).1 h0
        rw [Homeomorph.symm_apply_apply] at h5
        exact (Rr_iff cs v).2 hvR j h5
      rw [h2 _ g2 g1]
      have g3 := hsc v (hsm v hs2) hvR l l0 l1 ((PhiM cs Φ).symm (l • PhiM cs Φ v)) (by have := fpl (PhiM cs Φ v) l; rwa [Homeomorph.symm_apply_apply] at this)
      calc ‖k ((PhiM cs Φ).symm (l • PhiM cs Φ v)) - a‖ = ‖((k ((PhiM cs Φ).symm (l • PhiM cs Φ v)) - a) - l * (k v - a)) + l * (k v - a)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add g3 (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l0]))
    have hz : Tendsto (fun l : ℝ => C * l ^ al + l * ‖k v - a‖) (𝓝[>] 0) (𝓝 0) := by
      have h3 : ContinuousAt (fun l : ℝ => C * l ^ al + l * ‖k v - a‖) 0 := ((Real.continuousAt_rpow_const 0 al (Or.inr hal.le)).const_mul C).add (continuousAt_id.mul_const _)
      have h4 := h3.tendsto
      simp only [Real.zero_rpow hal.ne', mul_zero, zero_mul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (H0c.tendsto.comp hpath) (squeeze_zero_norm' hbd hz)
  -- `a = 1`, from `NormK`
  have ha : a = 1 := by
    have h3 : Tendsto (fun s : ℝ => H ((s : ℂ) • u₀) + a) (𝓝[>] 0) (𝓝 (H 0 + a)) := (H0c.tendsto.comp hseg).add_const a
    rw [H0, zero_add] at h3
    refine tendsto_nhds_unique (h3.congr' ?_) n2
    filter_upwards [hs01, hseg.eventually hU] with s ⟨s0, s1⟩ hs2
    rw [h2 _ ((Rr_iff cs _).2 (n1 s s0 s1)) hs2, sub_add_cancel]
  refine ⟨_, hU, fun u => H u + a, h1.add continuousOn_const, fun u hu hR' => ?_, show H 0 + a = 1 by rw [H0, zero_add, ha]⟩
  show H u + a = k u
  rw [h2 u ((Rr_iff cs u).2 hR') hu, sub_add_cancel]
end VTX
end K1
