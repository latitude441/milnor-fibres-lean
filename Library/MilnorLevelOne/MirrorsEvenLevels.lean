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
open Topology Filter

namespace COVA
open _root_.COVA hiding mir_even off_or sy_rf yv_bj yv_rel
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.FLATCHARTS.PM

section Abs
variable {X E T U : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]
variable {P : PM X E} {K : Set (T × T)} {β : T × T → U} {G : E → U}

namespace Sy
open _root_.COVA.Sy
variable {S : E → E} {σ : X → X}
end Sy
end Abs

section Conc
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => Lp χ m
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- a reflection of `W` is an involution of the model -/
theorem sy_rf {w : W} (hw : IsRf cs w) : Sy (MP hM χ hm2 hst) (FUSSRAY.wL cs w) (Wa cs w) := by
  have hinv := rf_inv hw
  have tt : ∀ a : Cl, Wa cs w (Wa cs w a) = a := fun a => by have := Wa_inv (cs := cs) w a; rwa [hinv] at this
  have key : ∀ {z : V × V} {A A' : Finset Cl}, (MP hM χ hm2 hst).At z A A' → (MP hM χ hm2 hst).At (FUSSRAY.wL cs w z) (A.image (Wa cs w)) (A'.image (Wa cs w)) ∧
      psiV χ st m (FUSSRAY.wL cs w z) = pf (Wa cs w) A (psiV χ st m z) ∧ phiV χ st m (FUSSRAY.wL cs w z) = pf (Wa cs w) A' (phiV χ st m z) := fun {z A A'} h => by
    have hl : LK χ st m (A.image (Wa cs w)) (A'.image (Wa cs w)) := lk_WF hM χ hm2 hst w h.1
    obtain ⟨u1, u2⟩ := push1 hM χ hm2 hst h hl (φ := FUSSRAY.wL cs w) (fun a ha => W_rv χ w false (fcs_vtx χ h.1.1 ha)) (fun a ha => W_rv χ w true (fcs_vtx χ h.1.2.1 ha))
    exact ⟨⟨hl, fun i hi => (congrFun u1 i).trans (pf_off _ _ _ i hi), fun i hi => (congrFun u2 i).trans (pf_off _ _ _ i hi)⟩, u1, u2⟩
  have pp : ∀ (A : Finset Cl) (p : Cl → ℝ), (∀ i, i ∉ A → p i = 0) → ∀ a, pf (Wa cs w) A p (Wa cs w a) = p a := fun A p hp a => by
    by_cases ha : a ∈ A
    · exact pf_at _ _ _ (fun a _ b _ e => Wa_inj w e) ha
    · rw [hp a ha]; exact pf_off _ _ _ _ fun h => by
        obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
        exact ha (Wa_inj w e ▸ hb)
  refine ⟨fun z => ?_, tt, fun h => (key h).1, fun z a => ?_, fun z a => ?_, fun {A A'} h a ha b hb => ?_, fun {A} hA => ?_⟩
  · refine Prod.ext ?_ ?_
    · show ρ cs w (ρ cs w z.1) = z.1
      rw [← rho_mul, rf_sq hw, rho_one]
    · show ρ cs w (ρ cs w z.2) = z.2
      rw [← rho_mul, rf_sq hw, rho_one]
  · obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
    exact (congrFun (key h).2.1 _).trans (pp A _ h.2.1 a)
  · obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
    exact (congrFun (key h).2.2 _).trans (pp A' _ h.2.2 a)
  · have h1 := gV_W hM χ hm2 hst w h ha hb
    rw [← Finset.coe_image] at h1
    exact h1
  · have h1 : LK χ st m (A.image (Wa cs w)) (A.image (Wa cs w)) := lk_WF hM χ hm2 hst w ((MP hM χ hm2 hst).self hA)
    exact ((MP hM χ hm2 hst).lkF h1).1

/-- a point that is on some mirror of the fan is fixed by a reflection -/
theorem off_or {z : V × V} (h : ¬ (MP hM χ hm2 hst).Off z) : ∃ w, IsRf cs w ∧ FUSSRAY.wL cs w z = z := by
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  unfold PM.Off at h
  push Not at h
  obtain ⟨A, A', hz, h⟩ := h
  by_cases h1 : ∀ a ∈ A, (MP hM χ hm2 hst).psi z a = 0 → (MP hM χ hm2 hst).im A z a ≠ 0
  · obtain ⟨b, hb, h2, h3⟩ := h h1
    obtain ⟨s, hs⟩ := ((RP hM χ hm2 hst).mirror' c1 c2 z).2 ⟨A, A', hz, b, hb, h2, h3⟩
    exact ⟨s.1, s.2, hs⟩
  · push Not at h1
    obtain ⟨a, ha, h2, h3⟩ := h1
    obtain ⟨s, hs⟩ := ((RP hM χ hm2 hst).mirror c1 c2 z).2 ⟨A, A', hz, a, ha, h2, h3⟩
    exact ⟨s.1, s.2, hs⟩

include hM hst hm2 in
theorem yv_rel (hev : Even m) {A A' : Finset Cl} (h : LK χ st m A A') {b : Cl} (hb : b ∈ A') : yv b = ∑ a ∈ A, gV χ st m (A : Set Cl) a b • yv a := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  have e : A = (Wn χ m C (b0.1 - LL + 1)).image fun a => cl χ st m a (y a) := Finset.coe_injective (by rw [Finset.coe_image]; exact A_img hM χ hst hA _)
  rw [yv_cl χ hev, G_vec hM χ hm hst hA hB h.2.2 hG hb0]
  conv_rhs => rw [e]
  rw [Finset.sum_image fun a ha a' ha' h => cl_win hM χ hst ha ha' h]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [yv_cl χ hev, ← e, gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 ha]

include hM hst hm2 in
theorem yv_bj (hev : Even m) {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) : Bj A (yv : Cl → V) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hAF
  have hs : Function.Surjective (NL A (yv : Cl → V)) := fun v => by
    obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hA 0 v
    have e : A = (Wn χ m C 0).image fun a => cl χ st m a (y a) := Finset.coe_injective (by rw [Finset.coe_image]; exact A_img hM χ hst hA _)
    refine ⟨fun v => ∑ a ∈ Wn χ m C 0, if cl χ st m a (y a) = v then c a else 0, ?_⟩
    rw [NL_ap, Finset.sum_coe_sort A fun v => (∑ a ∈ Wn χ m C 0, if cl χ st m a (y a) = v then c a else 0) • (yv v : V)]
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm, hc]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_ite_eq, if_pos (by rw [e]; exact Finset.mem_image_of_mem _ ha), yv_cl χ hev]
  have hd : Module.finrank ℝ (A → ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, A_card hM χ hm hst hA, Module.finrank_finsupp_self]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩
variable {T U : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]
variable {K : Set (T × T)} {β : T × T → U} {G : (B →₀ ℝ) × (B →₀ ℝ) → U}

/-- **the condition at the mirrors for even `m`** -/
theorem mir_even (hev : Even m) (D : Dat (MP hM χ hm2 hst) K β G) (hG : ∀ w z, G (FUSSRAY.wL cs w z) = G z) : Mir (MP hM χ hm2 hst) K β G := by
  have hm : 1 ≤ m := by omega
  intro A f z A' h hz hK
  by_contra hO
  obtain ⟨w, hw, hS⟩ := off_or hM χ hm2 hst hO
  have k1 : ∀ {A B : Finset Cl}, (MP hM χ hm2 hst).lk A B → ∀ b ∈ B, (yv b : V) = ∑ a ∈ A, (MP hM χ hm2 hst).g A a b • (yv a : V) := fun h b hb => yv_rel hM χ hm2 hst hev h hb
  have k2 : ∀ A ∈ (MP hM χ hm2 hst).F, Bj A (yv : Cl → V) := fun A hA => yv_bj hM χ hm2 hst hev ((mem_Fs hM χ hm hst).1 hA)
  have h1 := fix_even D (sy_rf hM χ hm2 hst hw) (hG w) k1 k2 hS h hz hK
  obtain ⟨a, ha, h2⟩ := rf_nf hM χ hm2 hst hw hz.1.1
  refine h2 ?_
  have h3 := h1 a ha
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hz.1.1
  obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
  rw [Wa_cl χ w a0 (y a0), yv_cl χ hev, yv_cl χ hev] at h3
  exact (Wa_fix hM χ hst).2 h3
end Conc
end COVA
end K1
