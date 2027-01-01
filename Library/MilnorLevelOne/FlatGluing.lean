/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FacetTubes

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

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open F1 F16 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding pt
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row fac_eq p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem TFramem)
open Filter Topology

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
end Def

section Fin
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)
attribute [local instance] vtop vtop_grp vtop_smul vtop_t2
end Fin

/-- **The theorem of this file**, for each finite irreducible Coxeter system of rank at least two (all bonds), each two-colouring and each `m ≥ 1`; `st` is `i ↦ i*`, given by `F_h α_i = -α_(i*)` -/
def UNIT_GLUEM : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), F16.IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → GLUE cs χ st m
end GLUEM
end

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Pt
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
end Pt

section Lin
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
end Lin
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Off
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
end Off

section Box
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O]
variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}
variable [T2Space O]
end Box
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Ring
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]
variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}
end Ring
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Aux
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
end Aux

section Start
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]
variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}
variable {D : Finset X} {hD : D ∈ P.F} {M : K ≃ₗ[ℝ] (D → ℝ)} {φ0 : X → ℝ} {s0 : K}
end Start
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Start
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]
variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}
variable {D : Finset X} {hD : D ∈ P.F} {M : K ≃ₗ[ℝ] (D → ℝ)} {φ0 : X → ℝ} {s0 : K}
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
end Start
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Sec
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]
variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
variable [T2Space E]
end Sec
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open F1 F16 FUSSPL Filter Topology
open _root_.VIII11M hiding GK_one G_inv K_inv K_row fac_eq p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Turn
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => Lp χ m
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "RM" => FIVEFLIPS.Rem χ st m
local notation "AD" => FIVEFLIPS.Add χ st m
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C C' N : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {b b₁ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

include hM hst hm2 in
/-- the facet after a flip, with the same vectors at the other labels -/
theorem adv (hA : Fct χ st m C y f A) (hb : b ∈ C) (hn : FIVEFLIPS.IsNext χ st m (RM C b) b b₁ c g) :
    ∃ y₁ f₁ A₁, Fct χ st m (AD (RM C b) b₁) y₁ f₁ A₁ ∧ (∀ e ∈ RM C b, y₁ e = y e) ∧ y₁ b₁ = (∑ e ∈ g.support, g e • y e) - y b := by
  have hm : 1 ≤ m := by omega
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA.clu C
  have hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ LL - 1 → 0 ≤ K b a := by
    intro a ha h1 h2
    have h3 := FIVEFLIPS.K_same χ hM hA.clu.1 hK ha b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)
    rw [h3]; split_ifs <;> norm_num
  obtain ⟨y₁, f₁, A₁, h1, h2, h3, -⟩ := FIVEFLIPS.next_link χ hM hm2 hst hA hA (lk_self hM χ hm hst hA) hK hb hn hr
  exact ⟨y₁, f₁, A₁, h1, h2, h3⟩

include hM hst hm2 in
/-- **one step of the model is one flip of the cluster** -/
theorem stp (S : Finset Cl) (hA : Fct χ st m C y f (S : Set Cl)) (hb : b ∈ C) (hn : FIVEFLIPS.IsNext χ st m (RM C b) b b₁ c g) :
    ∃ (y₁ : ℤ × B → V) (f₁ : ℤ → W) (S₁ : Finset Cl), Fct χ st m (AD (RM C b) b₁) y₁ f₁ (S₁ : Set Cl) ∧ (∀ e ∈ RM C b, y₁ e = y e) ∧
      Stp (MP hM χ hm2 hst) S (cl χ st m b (y b)) S₁ (cl χ st m b₁ (y₁ b₁)) (cfe χ st m y g) ∧ y₁ b₁ = (∑ e ∈ g.support, g e • y e) - y b := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  obtain ⟨y₁, f₁, A₁, h1, h2, h3⟩ := adv hM χ hm2 hst hA hb hn
  have hq : nwv χ st m y b b₁ g = cl χ st m b₁ (y₁ b₁) := by unfold nwv; rw [h3]; rfl
  obtain ⟨p1, hC₁⟩ := (FIVEFLIPS.cpl_iff hM χ hm hst _ _).1 hn.cpl₁
  have hnN := FIVEFLIPS.nin hM χ hst hA.clu.1 hb hC₁
  have hbS : cl χ st m b (y b) ∈ S := Finset.mem_coe.1 ((hA.vec _).2 ⟨b, hb, rfl⟩)
  have hlo := hn.lo
  have hhi := hn.hi
  have ho := ord_pos hM χ
  have hnS : cl χ st m b₁ (y₁ b₁) ∉ S := fun h => by
    obtain ⟨e, he, h4⟩ := (hA.vec _).1 (Finset.mem_coe.2 h)
    have h5 : SL χ st m b₁ e := by
      have h6 : ((e, y e) : (ℤ × B) × V) ∈ cl χ st m b₁ (y₁ b₁) := h4 ▸ ⟨0, by rw [sh_zero', mul_zero, sgv_even (by simp)]⟩
      obtain ⟨k, hk⟩ := h6; exact ⟨k, congrArg Prod.fst hk⟩
    have h6 := SL_symm hM χ hst h5
    have h7 : b₁ ∈ C := by obtain ⟨k, rfl⟩ := h6; exact hA.clu.1.sh e he k
    by_cases h8 : SL χ st m b b₁
    · have := SL_win hM χ h8 (by omega) (by omega)
      rw [this] at hlo; omega
    · exact hnN ⟨h7, h8⟩
  have hset : A₁ = ((insert (cl χ st m b₁ (y₁ b₁)) (S.erase (cl χ st m b (y b))) : Finset Cl) : Set Cl) := by
    ext v
    rw [h1.vec, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨a, h4 | h4, rfl⟩
      · right
        refine ⟨fun h5 => h4.2 ?_, ?_⟩
        · rw [h2 a h4] at h5; exact (vx_iff hM χ hst hA hb).1 h5.symm
        · rw [h2 a h4]; exact Finset.mem_coe.1 ((hA.vec _).2 ⟨a, h4.1, rfl⟩)
      · left; exact ((vx_iff hM χ hst h1 (FIVEFLIPS.mem_add χ b₁)).2 h4).symm
    · rintro (rfl | ⟨h4, h5⟩)
      · exact ⟨b₁, FIVEFLIPS.mem_add χ b₁, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 h5)
        have h6 : a ∈ RM C b := ⟨ha, fun h => h4 ((vx_iff hM χ hst hA hb).2 h).symm⟩
        exact ⟨a, Or.inl h6, by rw [h2 a h6]⟩
  refine ⟨y₁, f₁, _, by rw [← hset]; exact h1, h2, ⟨hbS, hnS, rfl, fun D hD hr => ?_⟩, h3⟩
  obtain ⟨-, k1, k2, -⟩ := flipA_ex hM χ hm2 hst hA hb false hn D hD fun d hd => by
    have : gV χ st m (S : Set Cl) (cl χ st m b (y b)) d ≤ 0 := hr d hd
    simp only [bsg]; simpa using this
  rw [hq] at k1 k2
  exact ⟨k1, k2⟩

/-- the state of the turn round the wall `b` of `C`: `j` steps were made and the complement is `b'` -/
structure TS (S : Finset Cl) (C : Set (ℤ × B)) (y : ℤ × B → V) (b : ℤ × B) (j : ℕ) (C' : Set (ℤ × B)) (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl) (b' : ℤ × B) (d : Cl → ℝ) : Prop where
  fct : Fct χ st m C' y' f' (S' : Set Cl)
  mem : b' ∈ C'
  rem : RM C' b' = RM C b
  same : ∀ e ∈ RM C b, y' e = y e
  run : Run (MP hM χ hm2 hst) S (cl χ st m b (y b)) S' (cl χ st m b' (y' b')) j d
  lo : b.1 ≤ b'.1
  hi : b'.1 < b.1 + LL ∨ b' = shk χ st m 1 b
  z1 : ∀ e ∈ RM C b, b'.1 ≤ e.1 → e.1 < b.1 + LL → d (cl χ st m e (y e)) = 0
  z2 : (∀ e ∈ RM C b, d (cl χ st m e (y e)) = 0) → b'.1 = b.1 + j * χ.order

include hM hst hm2 in
/-- one more step of the turn -/
theorem ts_step {S S' : Finset Cl} {j : ℕ} {b' : ℤ × B} {d : Cl → ℝ} (hC : IsCl χ st m C) (hb : b ∈ C) (T : TS hM χ hm2 hst S C y b j C' y' f' S' b' d) (hlt : b'.1 < b.1 + LL) :
    ∃ C₁ y₁ f₁ S₁ b₁ d₁, TS hM χ hm2 hst S C y b (j + 1) C₁ y₁ f₁ S₁ b₁ d₁ ∧ b'.1 < b₁.1 := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hsh : (shk χ st m 1 b).1 = b.1 + LL := by rw [sh_fst']; ring
  obtain ⟨⟨b₁, c, g, hn⟩, -, hu⟩ := FIVEFLIPS.flip1 χ hM hm2 hst C' T.fct.clu b' T.mem
  obtain ⟨u1, ⟨rfl, u2⟩, u3⟩ := hu b₁ c g hn
  obtain ⟨y₁, f₁, S₁, k1, k2, k3, -⟩ := stp hM χ hm2 hst S' T.fct T.mem hn
  obtain ⟨p1, hC₁⟩ := (FIVEFLIPS.cpl_iff hM χ hm hst _ _).1 hn.cpl₁
  have hnN := FIVEFLIPS.nin hM χ hst T.fct.clu.1 T.mem hC₁
  have hlo := hn.lo
  have hhi := hn.hi
  have hsup : ∀ x ∈ g.support, x ∈ RM C b ∧ b'.1 < x.1 ∧ x.1 < b₁.1 := fun x hx => by rw [← T.rem]; exact hn.sup x hx
  -- the next complement does not go over `sh b`
  have hcp : VIII11C.Cpl χ (VIII11J.om M) st m (RM C' b') (shk χ st m 1 b) := by
    rw [T.rem, FIVEFLIPS.cpl_iff hM χ hm hst]
    refine ⟨sh_pl' hM χ hst (hC.1.pl b hb) 1, ?_⟩
    have : AD (RM C b) (shk χ st m 1 b) = C := by
      conv_rhs => rw [← FIVEFLIPS.add_rem χ hC.1 hb]
      ext x
      exact or_congr_right ⟨fun h => SL_trans hM χ hst ⟨1, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) h⟩
    rw [this]; exact hC
  have hover : b₁.1 < b.1 + LL ∨ b₁ = shk χ st m 1 b := by
    by_cases h : b₁.1 < b.1 + LL
    · exact Or.inl h
    · rcases u1 _ hcp (by omega) (by omega) with h1 | h1
      · rw [← h1, hsh] at hlt; omega
      · exact Or.inr h1.symm
  have hb1le : b₁.1 ≤ b.1 + LL := by rcases hover with h | h; exacts [h.le, by rw [h, hsh]]
  have hTl := T.lo
  have hN : ∀ e ∈ RM C b, e ∈ C' := fun e he => by rw [← T.rem] at he; exact he.1
  have hcf : ∀ e ∈ RM C b, b.1 ≤ e.1 → e.1 < b.1 + LL → cfe χ st m y' g (cl χ st m e (y e)) = g e := fun e he h1 h2 => by
    rw [← T.same e he]
    exact cfe_win hM χ hst T.fct (hN e he) h1 h2 fun x hx => by
      obtain ⟨h3, h4, h5⟩ := hsup x hx; exact ⟨hN x h3, by omega, by omega⟩
  have hg0 : ∀ e : ℤ × B, e.1 ≤ b'.1 ∨ b₁.1 ≤ e.1 → g e = 0 := fun e h => by
    by_contra hne
    obtain ⟨-, h4, h5⟩ := hsup e (Finsupp.mem_support_iff.2 hne); omega
  have sg1 : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨_, y₁, f₁, S₁, b₁, _, ⟨k1, FIVEFLIPS.mem_add χ b₁, ?_, fun e he => ?_, .step T.run k3, by omega, hover, fun e he h1 h2 => ?_, fun hz => ?_⟩, by omega⟩
  · rw [← T.rem]
    ext x; constructor
    · rintro ⟨h1 | h1, h2⟩; exacts [h1, absurd h1 h2]
    · refine fun h1 => ⟨Or.inl h1, fun h2 => hnN ?_⟩
      obtain ⟨k, rfl⟩ := SL_symm hM χ hst h2
      exact (FIVEFLIPS.rem_pc hM χ hst T.fct.clu.1 b').sh x h1 k
  · rw [k2 e (by rw [T.rem]; exact he), T.same e he]
  · rw [T.z1 e he (by omega) h2, hcf e he (by omega) h2, hg0 e (Or.inr h1)]; ring
  · have h1 : ∀ e ∈ RM C b, b.1 ≤ e.1 → e.1 < b.1 + LL → d (cl χ st m e (y e)) = 0 ∧ g e = 0 := fun e he h1 h2 => by
      have h3 := hz e he
      rw [hcf e he h1 h2] at h3
      by_cases h4 : b'.1 ≤ e.1
      · have h5 := T.z1 e he h4 h2
        rw [h5, zero_add] at h3
        exact ⟨h5, (mul_eq_zero.1 h3).resolve_left sg1⟩
      · have h5 := hg0 e (Or.inl (by omega))
        rw [h5, mul_zero, add_zero] at h3
        exact ⟨h3, h5⟩
    have h2 : ∀ e ∈ RM C b, d (cl χ st m e (y e)) = 0 := fun e he => by
      obtain ⟨k, h3, h4⟩ := win_ex hM χ (st := st) (m := m) b.1 e
      have h5 : cl χ st m (shk χ st m k e) (y (shk χ st m k e)) = cl χ st m e (y e) := by
        rw [← T.same e he, ← T.same _ ((FIVEFLIPS.rem_pc hM χ hst hC.1 b).sh e he k)]
        exact FIVEFLIPS.vtx_lift hM χ hst T.fct (hN e he) k
      rw [← h5]
      exact (h1 _ ((FIVEFLIPS.rem_pc hM χ hst hC.1 b).sh e he k) h3 (by omega)).1
    have h3 : g = 0 := by
      ext e
      by_contra hne
      obtain ⟨h4, h5, h6⟩ := hsup e (Finsupp.mem_support_iff.2 hne)
      exact hne (h1 e h4 (by omega) (by omega)).2
    have h4 : dv χ b₁ = -dv χ b' := by
      have := u2; rw [h3, Finsupp.sum_zero_index] at this
      exact eq_neg_of_add_eq_zero_right this
    have h5 := time_h hM χ hst (T.fct.clu.1.pl _ T.mem) p1 h4 hlo hhi
    rw [h5, T.z2 h2]; push_cast; ring

include hM hst hm2 in
/-- the whole turn -/
theorem ts_all (S : Finset Cl) (hA : Fct χ st m C y f (S : Set Cl)) (hb : b ∈ C) : ∃ j C' y' f' S' d, TS hM χ hm2 hst S C y b j C' y' f' S' (shk χ st m 1 b) d := by
  have hL := L_pos hM χ (m := m)
  have key : ∀ n : ℕ, (∃ j C' y' f' S' d, TS hM χ hm2 hst S C y b j C' y' f' S' (shk χ st m 1 b) d) ∨ ∃ j C' y' f' S' b' d, TS hM χ hm2 hst S C y b j C' y' f' S' b' d ∧ b.1 + n ≤ b'.1 := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨0, C, y, f, S, b, fun _ => 0, ⟨hA, hb, rfl, fun _ _ => rfl, .refl, le_rfl, Or.inl (by omega), fun _ _ _ _ => rfl, fun _ => by simp⟩, by simp⟩
    | succ n ih =>
      rcases ih with h | ⟨j, C', y', f', S', b', d, T, h⟩
      · exact Or.inl h
      · rcases T.hi with h1 | h1
        · obtain ⟨C₁, y₁, f₁, S₁, b₁, d₁, T₁, h2⟩ := ts_step hM χ hm2 hst hA.clu hb T h1
          exact Or.inr ⟨_, _, _, _, _, _, _, T₁, by push_cast; omega⟩
        · subst h1; exact Or.inl ⟨_, _, _, _, _, _, T⟩
  rcases key ((LL).toNat + 1) with h | ⟨j, C', y', f', S', b', d, T, h⟩
  · exact h
  · rcases T.hi with h1 | h1
    · exfalso
      have : (((LL).toNat + 1 : ℕ) : ℤ) = LL + 1 := by push_cast; rw [Int.toNat_of_nonneg hL.le]
      rw [this] at h; omega
    · subst h1; exact ⟨_, _, _, _, _, _, T⟩

include hM hst hm2 in
/-- two facets over one cluster differ by one element of the group -/
theorem two_f (hA : Fct χ st m C y f A) (hA' : Fct χ st m C y' f' A') : ∃ w : W, ∀ a ∈ C, y' a = ρ cs w (y a) := by
  refine ⟨f' 0 * (f 0)⁻¹, ?_⟩
  refine FIVEFLIPS.vec_agree hM χ hst hA'.clu.1 hA'.clu.1 (y := y') (y' := fun a => ρ cs (f' 0 * (f 0)⁻¹) (y a)) hA'.tw ?_ subset_rfl subset_rfl (fun x hx k => hA'.clu.1.sh x hx k) 0 fun a ha h1 h2 => ?_
  · exact (FLATCHARTS.fct_W χ (f' 0 * (f 0)⁻¹) hA).tw
  · have h3 : a ∈ Wn χ m C 0 := (mem_Wn χ).2 ⟨ha, h1, h2⟩
    show y' a = ρ cs (f' 0 * (f 0)⁻¹) (y a)
    rw [hA'.el 0 a h3, hA.el 0 a h3, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

include hM hst hm2 in
/-- **THE RING OF A WALL of the level-`m` fan**, `h ≥ 3`: the axiom `RingAx` for each map that is constant on the `W`-orbits -/
theorem ringMP {O : Type} (h3 : 3 ≤ χ.order) {G : V × V → O} (hG : ∀ (w : W) z, G (FUSSRAY.wL cs w z) = G z) : RingAx (MP hM χ hm2 hst) G := by
  have hm : 1 ≤ m := by omega
  intro S hS a ha
  obtain ⟨C, y, f, hA⟩ := fct_of hM χ hm hst hS
  obtain ⟨b, hb, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 ha)
  obtain ⟨j, C', y', f', S', d, T⟩ := ts_all hM χ hm2 hst S hA hb
  have hN := FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b
  have hC' : C' = C := by
    rw [← FIVEFLIPS.add_rem χ T.fct.clu.1 T.mem, T.rem]
    conv_rhs => rw [← FIVEFLIPS.add_rem χ hA.clu.1 hb]
    ext x
    exact or_congr_right ⟨fun h => SL_trans hM χ hst ⟨1, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) h⟩
  have hF := T.fct
  rw [hC'] at hF
  obtain ⟨w, hw⟩ := two_f hM χ hm2 hst hA hF
  have hcl : ∀ a ∈ C, Wa cs w (cl χ st m a (y a)) = cl χ st m a (y' a) := fun a ha => by rw [hw a ha]; exact Wa_cl χ w a (y a)
  have hlast : cl χ st m (shk χ st m 1 b) (y' (shk χ st m 1 b)) = Wa cs w (cl χ st m b (y b)) := by
    rw [hcl b hb]; exact FIVEFLIPS.vtx_lift hM χ hst hF hb 1
  have hfix : ∀ e ∈ S.erase (cl χ st m b (y b)), Wa cs w e = e := fun e he => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 he
    obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 h2)
    have : a ∈ RM C b := ⟨ha, fun h => h1 ((vx_iff hM χ hst hA hb).2 h).symm⟩
    rw [hcl a ha, T.same a this]
  refine ⟨S', _, j, d, T.run, Or.inr ?_, fun z z' ht => ?_⟩
  · by_contra hall
    push_neg at hall
    have h1 := T.z2 fun e he => hall _ (Finset.mem_erase.2 ⟨fun h => he.2 ((vx_iff hM χ hst hA hb).1 h.symm), Finset.mem_coe.1 ((hA.vec _).2 ⟨e, he.1, rfl⟩)⟩)
    have h2 : (shk χ st m 1 b).1 = b.1 + 1 * LL := sh_fst' χ 1 b
    rw [h2] at h1
    unfold Lp at h1
    have h4 : ((j : ℤ) - m) * χ.order = 2 := by linarith
    have h5 : (χ.order : ℤ) ∣ 2 := ⟨(j : ℤ) - m, by rw [mul_comm]; exact h4.symm⟩
    have := Int.le_of_dvd (by norm_num) h5
    omega
  · obtain ⟨t1, t2, t3, t4, t5⟩ := ht
    rw [hlast] at t3 t4
    have hSW : img (Wa cs w) S = S' := by
      apply Finset.coe_injective
      ext v
      rw [Finset.mem_coe, img_eq, Finset.mem_image, Finset.mem_coe, ← Finset.mem_coe (s := S'), hF.vec]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 hu)
        exact ⟨a, ha, hcl a ha⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, Finset.mem_coe.1 ((hA.vec _).2 ⟨a, ha, rfl⟩), hcl a ha⟩
    have h5 := (flat5 hM χ hm2 hst).1 w z S (by rw [Stc_eq hM χ hm2 hst]; exact t1)
    rw [hSW, Stc_eq hM χ hm2 hst] at h5
    obtain ⟨n1, n2⟩ := h5
    have c := crd_all hM χ hm2 hst
    obtain ⟨E, hE⟩ := PM.chart (P := MP hM χ hm2 hst) c.1 c.2.1 ((mem_Fs hM χ hm hst).2 ((mem_Fs hM χ hm hst).1 (by obtain ⟨D, hD⟩ := t2; exact ((MP hM χ hm2 hst).lkF hD.1).1)))
    have key : (⟨z', t2⟩ : (MP hM χ hm2 hst).St S') = ⟨FUSSRAY.wL cs w z, n1⟩ := by
      apply E.injective
      apply Subtype.ext
      funext v
      rw [hE, hE]
      have hvS : (v : Cl) ∈ S' := v.2
      have hv' : (v : Cl) ∈ S.image (Wa cs w) := by rw [← img_eq, hSW]; exact hvS
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 hv'
      have h6 := n2 u hu
      rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, huv] at h6
      refine Eq.trans ?_ h6.symm
      show _ = ((MP hM χ hm2 hst).psi z u : ℂ) + Complex.I * ((MP hM χ hm2 hst).im S z u : ℂ)
      by_cases h7 : u = cl χ st m b (y b)
      · subst h7; rw [← huv, ← t3, ← t4]
      · have h8 : u ∈ S.erase (cl χ st m b (y b)) := Finset.mem_erase.2 ⟨h7, hu⟩
        have h9 := t5 u h8
        rw [← huv, hfix u h8, ← h9.1, ← h9.2]
    rw [show z' = _ from congrArg Subtype.val key, hG]
end Turn
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Ro
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
end Ro

section Path
variable {K O : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (S : FS K O)
end Path

section Wall
variable {X K O : Type} [LinearOrder X] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (S : FS K O)
variable {A : Finset X} {L : K →ₗ[ℝ] (X → ℝ)}
variable {tb tb' : (X → ℝ) → (X → ℝ) → O} {a a' : X} {c : X → ℝ}
end Wall
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Glue
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {K O : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (S : FS K O)
variable (tb : Finset X → (X → ℝ) → (X → ℝ) → O)
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
variable {A0 B0 : Finset X}
variable {S tb}
end Glue
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open F1 F16 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding pt
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsFramem TFramem frame_an frame_inv near_lift near_right)
open _root_.HREALM (IsRealFormm)
open _root_.CLMAXI (rv rv_emb ev_iff)
open Topology Filter

section Sol
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable {Γ Γ' : (B → ℂ) → Orb cs} {w : B → ℂ}
end Sol
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Glob
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {K O : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [TopologicalSpace O] [T2Space O] {S : FS K O}
variable {tb : Finset X → (X → ℝ) → (X → ℝ) → O}
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
end Glob
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open F1 F16 FUSSPL Filter Topology
open _root_.VIII11M hiding GK_one G_inv K_inv K_row fac_eq p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Br
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => Lp χ m
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C C' : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

include hM hst hm2 in
/-- **a wall of clusters gives a wall of facets that is one step of the model** -/
theorem wall_stp (S : Finset Cl) (hA : Fct χ st m C y f (S : Set Cl)) (h : TUBE.WallC χ st m C C' b b' c₀) :
    ∃ (S₁ : Finset Cl) (v' : Cl) (c : Cl → ℝ), TUBE.WallF χ st m (S : Set Cl) (S₁ : Set Cl) (cl χ st m b (y b)) v' c ∧ Stp (MP hM χ hm2 hst) S (cl χ st m b (y b)) S₁ v' c ∧ S₁ ∈ (MP hM χ hm2 hst).F := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hlo := h.nx.lo
  have hhi := h.nx.hi
  let g : (ℤ × B) →₀ ℝ := Finsupp.onFinset (Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1) (fun e => if e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 then c₀ e else 0) fun e he => by
    by_contra hn; exact he (if_neg hn)
  have g1 : ∀ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, g e = c₀ e := fun e he => if_pos he
  have g2 : g.support ⊆ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := Finsupp.support_onFinset_subset
  have gs : ∀ F : ℤ × B → V, (g.sum fun e r => r • F e) = ∑ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c₀ e • F e := fun F => by
    refine (Finsupp.sum_of_support_subset g g2 (fun e r => r • F e) fun i _ => zero_smul ℝ _).trans ?_
    exact Finset.sum_congr rfl fun e he => by rw [g1 e he]
  have hn : FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C b) b b' 1 g := by
    refine ⟨(FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl, h.nx.cl⟩, (FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl', h.nx.cl'⟩, hlo, hhi, one_pos, fun e he => ?_, ?_, by rw [h.nx.brk]; norm_num⟩
    · have h1 := g2 he
      refine ⟨((mem_Wn χ).1 h1).1, h.bt e h1 ?_⟩
      rw [← g1 e h1]; exact Finsupp.mem_support_iff.1 he
    · rw [gs, ← h.dr, one_smul]; abel
  obtain ⟨y₁, f₁, S₁, k1, k2, k3, k4⟩ := stp hM χ hm2 hst S hA h.mem hn
  rw [← h.eq] at k1
  obtain ⟨h1, h2, h3, h4, h5⟩ := TUBE.wc_facts hM χ hm hst h
  -- the same element of the group in the window of `b`
  have hw : ∀ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, y e = ρ cs (f b.1) (lv χ e) := fun e he => by
    have k := (mem_Wn χ).1 he
    exact hA.el b.1 e ((mem_Wn χ).2 ⟨k.1.1, k.2⟩)
  have hyb : y b = ρ cs (f b.1) (lv χ b) := hA.el b.1 b ((mem_Wn χ).2 ⟨h.mem, le_rfl, by omega⟩)
  have hyb' : y₁ b' = ρ cs (f b.1) (lv χ b') := by
    have e1 : (∑ e ∈ g.support, g e • y e) = ∑ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c₀ e • y e := gs y
    rw [k4, e1, Finset.sum_congr rfl fun e he => by rw [hw e he, ← map_smul], ← map_sum, ← h.lr, hyb, ← map_sub, add_sub_cancel_left]
  have he : f₁ b.1 = f b.1 := by
    refine el_uniq χ hM hm hst h1 b.1 fun a ha => ?_
    rw [← k1.el b.1 a ha]
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    by_cases h7 : SL χ st m b' a
    · have := SL_win hM χ h7 (by omega) (by omega)
      rw [← this]; exact hyb'
    · have h8 : a ∈ FIVEFLIPS.Rem χ st m C b := by rw [← h3]; exact ⟨a1, h7⟩
      rw [k2 a h8]; exact hw a ((mem_Wn χ).2 ⟨h8, a2, a3⟩)
  obtain ⟨c, hc, hd⟩ := TUBE.wd_core hM χ hm hst h hA k1 he
  refine ⟨S₁, _, c, hc, ?_⟩
  obtain ⟨t1, t2, t3, t4⟩ := k3
  have hce : ∀ e ∈ S.erase (cl χ st m b (y b)), cfe χ st m y g e = c e := fun e he => by
    obtain ⟨x1, x2⟩ := Finset.mem_erase.1 he
    obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 x2)
    have x3 : a ∈ FIVEFLIPS.Rem χ st m C b := ⟨ha, fun h9 => x1 ((vx_iff hM χ hst hA h.mem).2 h9).symm⟩
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) b.1 a
    have x4 : shk χ st m k a ∈ FIVEFLIPS.Rem χ st m C b := (FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b).sh a x3 k
    have x5 : shk χ st m k a ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := (mem_Wn χ).2 ⟨x4, hk⟩
    rw [← FIVEFLIPS.vtx_lift hM χ hst hA ha k, hd.hc _ x4, cfe_win hM χ hst hA x4.1 hk.1 (by omega) fun x hx => ?_, g1 _ x5]
    have x6 := (mem_Wn χ).1 (g2 hx)
    exact ⟨x6.1.1, x6.2.1, by omega⟩
  refine ⟨⟨t1, t2, t3, fun D hD hr => ?_⟩, (mem_Fs hM χ hm hst).2 ((TUBE.over_fcs hM χ hm hst).1 ⟨_, (TUBE.over_iff hM χ hm hst).2 ⟨_, _, k1⟩⟩)⟩
  obtain ⟨r1, r2⟩ := t4 D hD hr
  exact ⟨r1, fun d hd => (r2 d hd).trans (by rw [Finset.sum_congr rfl fun e he => by rw [hce e he]])⟩

include hM hst hm2 in
/-- `Off` in the model is "on no mirror" -/
theorem off_iff (z : V × V) : (MP hM χ hm2 hst).Off z ↔ ¬ OnMir cs z := by
  have F := flat3 hM χ hm2 hst
  constructor
  · intro h h1
    obtain ⟨S, h2, a, ha, h3, h4⟩ := (F.2.2.2.2.1 z).1 h1
    rw [Stc_eq hM χ hm2 hst] at h2
    obtain ⟨D, hD⟩ := h2
    rw [QU_im hM χ hm2 hst] at h4
    exact (h S D hD).1 a ha h3 h4
  · intro h S D hD
    refine ⟨fun a ha h1 h2 => h ((F.2.2.2.2.1 z).2 ⟨S, ?_, a, ha, h1, ?_⟩), fun a ha h1 h2 => h ((F.2.2.2.2.2 z).2 ⟨D, ?_, a, ha, h1, ?_⟩)⟩
    · rw [Stc_eq hM χ hm2 hst]; exact ⟨D, hD⟩
    · rw [QU_im hM χ hm2 hst]; exact h2
    · rw [Std_eq hM χ hm2 hst]; exact ⟨S, (PM.At_dual _).2 hD⟩
    · rw [QL_re hM χ hm2 hst]; exact h2

include hM hst hm2 in
theorem offA_MP : OffA (MP hM χ hm2 hst) := fun z h => (off_iff hM χ hm2 hst z).2 fun h1 => by
  obtain ⟨S, h2, a, ha, h3, h4⟩ := ((flat3 hM χ hm2 hst).2.2.2.2.1 z).1 h1
  rw [Stc_eq hM χ hm2 hst] at h2
  obtain ⟨D, hD⟩ := h2
  rw [QU_im hM χ hm2 hst] at h4
  exact h S D hD a ha h3 h4
end Br
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open F1 F16 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding pt
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row fac_eq p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (TFramem)
open Filter Topology

section Br
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R)
variable {G : Set (Set ((ℤ × B) × (B →₀ ℝ))) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) → Orb cs}

include hM hst hm2 in
theorem enum_ex {S : Finset Cl} (hS : S ∈ (MP hM χ hm2 hst).F) : Nonempty (B ≃ S) := ⟨(Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact ((MP hM χ hm2 hst).cd hS).symm))⟩

include hM hst hm2 in
/-- **the family of real tubes is a family of abstract tubes** -/
theorem tb_MP (hG : TUBE.FamF χ st m (TUBE.RotM cs χ m) (fun Φ => IsTubem cs χ m R Φ (RH B)) (Fcs χ st m) G) : TB (MP hM χ hm2 hst) (FSm cs χ m hM R hR) (tbm G) := by
  have hm : 1 ≤ m := by omega
  have hmem : ∀ {S : Finset Cl}, S ∈ (MP hM χ hm2 hst).F → (S : Set Cl) ∈ Fcs χ st m := fun h => (mem_Fs hM χ hm hst).1 h
  have hen : ∀ {S : Finset Cl}, S ∈ (MP hM χ hm2 hst).F → ∃ (e : B ≃ S) (Φ : (B → ℂ) → Orb cs), IsTubem cs χ m R Φ (RH B) ∧ ∀ q, (∀ a ∈ (S : Set Cl), 0 < (q a).re) → G S q = Φ fun i => q (e i) := fun {S} hS => by
    obtain ⟨e⟩ := enum_ex hM χ hm2 hst hS
    obtain ⟨Φ, h1, h2⟩ := hG.tube S (hmem hS) (fun i => (e i : Cl)) (Subtype.val_injective.comp e.injective) (by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact Finset.mem_coe.2 (e i).2
      · intro hx; exact ⟨e.symm ⟨x, Finset.mem_coe.1 hx⟩, by simp⟩)
    exact ⟨e, Φ, h1, h2⟩
  have rr : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := fun x y => by simp
  have ri : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
  refine ⟨fun S hS u v u' v' h0 h => ?_, fun S hS L hL w hw => ?_, fun S hS a ha => ?_⟩
  · obtain ⟨e, Φ, h1, h2⟩ := hen hS
    unfold tbm
    rw [h2 (fun x => (u x : ℂ) + (v x : ℂ) * Complex.I) fun a ha => by rw [rr]; exact h0 a (Finset.mem_coe.1 ha),
      h2 (fun x => (u' x : ℂ) + (v' x : ℂ) * Complex.I) fun a ha => by rw [rr, (h a (Finset.mem_coe.1 ha)).1]; exact h0 a (Finset.mem_coe.1 ha)]
    exact congrArg Φ (funext fun i => by rw [(h _ (e i).2).1, (h _ (e i).2).2])
  · obtain ⟨e, Φ, h1, h2⟩ := hen hS
    let Lv : (B → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => (LinearMap.proj (e i : Cl) : (Cl → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L
    have hLv : ∀ x i, Lv x i = L x (e i) := fun x i => rfl
    have hbi : Function.Bijective Lv := by
      constructor
      · intro x x' h
        refine hL.1 (funext fun a => ?_)
        have := congrFun h (e.symm a)
        rw [hLv, hLv, Equiv.apply_symm_apply] at this; exact this
      · intro t
        obtain ⟨x, hx⟩ := hL.2 fun a => t (e.symm a)
        refine ⟨x, funext fun i => ?_⟩
        rw [hLv]
        have := congrFun hx (e i); simpa [rs] using this
    let E := LinearEquiv.ofBijective Lv hbi
    let N := LinearMap.toMatrix' Lv
    let K := LinearMap.toMatrix' (E.symm : (B → ℝ) →ₗ[ℝ] (B → ℝ))
    have n1 : N * K = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1
      exact LinearMap.ext fun x => E.apply_symm_apply x
    have n2 : K * N = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1
      exact LinearMap.ext fun x => E.symm_apply_apply x
    have hN : ∀ p : (B → ℝ) × (B → ℝ), (N.map ((↑) : ℝ → ℂ)).mulVec (cxH p) = fun i => (L p.1 (e i) : ℂ) + (L p.2 (e i) : ℂ) * Complex.I := fun p => by
      show (N.map ((↑) : ℝ → ℂ)).mulVec (cx p.1 p.2) = _
      rw [cx_mul, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; rfl
    have hO : IsOpen (RH B) := by
      have : RH B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext w; simp [RH]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
    have hin : ∀ p ∈ TR S L, (N.map ((↑) : ℝ → ℂ)).mulVec (cxH p) ∈ RH B := fun p hp i => by rw [hN]; show 0 < ((L p.1 (e i) : ℂ) + (L p.2 (e i) : ℂ) * Complex.I).re; rw [rr]; exact hp _ (e i).2
    have h3 : Fg cs χ m R Φ ((N.map ((↑) : ℝ → ℂ)).mulVec (cxH w)) := ⟨h1.1.continuousAt (hO.mem_nhds (hin w hw)), h1.2 _ (hin w hw)⟩
    have h4 := fg_lin hR n1 n2 h3
    show Fg cs χ m R (fun w' => FA (tbm G S) L (cxH.symm w')) (cxH w)
    refine fg_congr ?_ h4
    have h5 : ∀ᶠ w' in 𝓝 (cxH w), cxH.symm w' ∈ TR S L := cxH.symm.continuous.continuousAt.eventually (by rw [Homeomorph.symm_apply_apply]; exact TR_open.mem_nhds hw)
    filter_upwards [h5] with w' h6
    unfold FA tbm
    rw [h2 _ fun a ha => by rw [rr]; exact h6 a (Finset.mem_coe.1 ha)]
    have := hN (cxH.symm w')
    rw [Homeomorph.apply_symm_apply] at this
    rw [this]
  · obtain ⟨C, y, f, hA⟩ := fct_of hM χ hm hst hS
    obtain ⟨b, hb, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 ha)
    obtain ⟨b', hb', -⟩ := (PERC.flips hM χ hm hst hA.clu hb).1
    obtain ⟨c₀, hc₀⟩ := TUBE.wallC_ex hM χ hm hst hA.clu hb hb'
    obtain ⟨S₁, v', c, h1, h2, hS₁⟩ := wall_stp hM χ hm2 hst S hA hc₀
    refine ⟨S₁, v', c, h2, fun u v u' w' h3 h4 h5 h6 h7 => ?_⟩
    have key := hG.fit S (hmem hS) S₁ (hmem hS₁) _ v' c h1 (fun x => (u x : ℂ) + (v x : ℂ) * Complex.I) (fun x => (u' x : ℂ) + (w' x : ℂ) * Complex.I)
      (by rw [h5.1, h5.2]; push_cast; ring) (fun e he hne => by
        obtain ⟨k1, k2⟩ := h6 e (Finset.mem_erase.2 ⟨hne, Finset.mem_coe.1 he⟩); rw [k1, k2]; push_cast; ring)
      (fun a ha => by rw [rr]; exact h3 a (Finset.mem_coe.1 ha)) (by rw [ri]; exact h4) (fun e he hne => by rw [ri]; exact h7 e (Finset.mem_erase.2 ⟨hne, Finset.mem_coe.1 he⟩))
    show tbm G S u v = mo cs _ _
    rw [show tbm G S u v = G S (fun x => (u x : ℂ) + (v x : ℂ) * Complex.I) from rfl, rot_of χ key]
    congr 2
    funext x
    show -Complex.I * ((u' x : ℂ) + (w' x : ℂ) * Complex.I) = (w' x : ℂ) + ((-u' x : ℝ) : ℂ) * Complex.I
    push_cast
    linear_combination (-(w' x : ℂ)) * Complex.I_mul_I

include hM hst hm2 in
/-- **the group moves the tubes to the tubes** -/
theorem inv_MP (hI : TUBE.InvF cs (Fcs χ st m) G) (w : W) (z : V × V) (S : Finset Cl) (hz : z ∈ (MP hM χ hm2 hst).St S) (hp : ∀ a ∈ S, 0 < (MP hM χ hm2 hst).psi z a) :
    ∃ S', FUSSRAY.wL cs w z ∈ (MP hM χ hm2 hst).St S' ∧ (∀ a ∈ S', 0 < (MP hM χ hm2 hst).psi (FUSSRAY.wL cs w z) a) ∧
      tbm G S' ((MP hM χ hm2 hst).psi (FUSSRAY.wL cs w z)) ((MP hM χ hm2 hst).im S' (FUSSRAY.wL cs w z)) = tbm G S ((MP hM χ hm2 hst).psi z) ((MP hM χ hm2 hst).im S z) := by
  have hm : 1 ≤ m := by omega
  have hS : (S : Set Cl) ∈ Fcs χ st m := by obtain ⟨D, hD⟩ := hz; exact (mem_Fs hM χ hm hst).1 ((MP hM χ hm2 hst).lkF hD.1).1
  obtain ⟨n1, n2⟩ := (flat5 hM χ hm2 hst).1 w z S (by rw [Stc_eq hM χ hm2 hst]; exact hz)
  rw [Stc_eq hM χ hm2 hst] at n1
  have key : ∀ a ∈ S, (MP hM χ hm2 hst).psi (FUSSRAY.wL cs w z) (Wa cs w a) = (MP hM χ hm2 hst).psi z a ∧ (MP hM χ hm2 hst).im (img (Wa cs w) S) (FUSSRAY.wL cs w z) (Wa cs w a) = (MP hM χ hm2 hst).im S z a := fun a ha => by
    have h1 := n2 a ha
    rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, PM.QA, PM.QA] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    exact ⟨h2, h3⟩
  have hc : ((img (Wa cs w) S : Finset Cl) : Set Cl) = Wa cs w '' (S : Set Cl) := by rw [img_eq, Finset.coe_image]
  refine ⟨_, n1, fun a ha => ?_, ?_⟩
  · rw [img_eq] at ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    rw [(key u hu).1]; exact hp u hu
  · unfold tbm
    rw [hc]
    refine hI S hS w _ _ (fun a ha => ?_) fun a ha => ?_
    · have := hp a (Finset.mem_coe.1 ha); simpa using this
    · rw [(key a (Finset.mem_coe.1 ha)).1, (key a (Finset.mem_coe.1 ha)).2]
end Br
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section Cov
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]
variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
end Cov

section Quot
end Quot
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open F1 F16 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding pt
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsFramem TFramem frame_an frame_inv near_lift near_right)
open _root_.HREALM (IsRealFormm)
open _root_.CLMAXI (rv rv_emb ev_iff)
open _root_.FLATCHARTS (PM)
open Topology Filter

section Fr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
end Fr

section Box
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
end Box
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open Filter Topology
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS

section CovQ
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]
variable {G : E → O}
variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
end CovQ
end GLUEM

namespace GLUEM
open _root_.GLUEM hiding TS TS.fct TS.hi TS.lo TS.mem TS.rem TS.run TS.same TS.z1 TS.z2 UNIT_GLUEM adv enum_ex flatm glueM inv_MP offA_MP off_iff ringMP stp tb_MP ts_all ts_step two_f unitProof_GLUEM wall_stp
open F1 F16 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding pt
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row fac_eq p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem)
open Filter Topology

section Prf6
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- the glued map in the form `IsFlatm` -/
theorem flatm (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) {Γ : (B →₀ ℝ) × (B →₀ ℝ) → Orb cs} (gc : ∀ z, (MP hM χ hm2 hst).Off z → ContinuousAt Γ z) (hinv : ∀ (w : W) z, Γ (FUSSRAY.wL cs w z) = Γ z)
    (g3 : ∀ z0, (MP hM χ hm2 hst).Off z0 → ∀ A0 B0 (h : (MP hM χ hm2 hst).At z0 A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] (B → ℝ)), ∃ Ψ : (B → ℝ) × (B → ℝ) → Orb cs, (∀ᶠ w in 𝓝 (be h.1 J z0), (FSm cs χ m hM R hR).Fl Ψ w) ∧ ∀ᶠ z in 𝓝 z0, Γ z = Ψ (be h.1 J z)) :
    IsFlatm cs χ st m R fun e : Reg cs => Γ ((toVC cs).symm e.1) := by
  have hoff : ∀ e : Reg cs, (MP hM χ hm2 hst).Off ((toVC cs).symm e.1) := fun e => (off_iff hM χ hm2 hst _).2 ((reg_iff e.1).1 e.2)
  have cs1 : Continuous fun e : Reg cs => (toVC cs).symm e.1 := symm_cont.comp continuous_subtype_val
  refine ⟨continuous_iff_continuousAt.2 fun e => ContinuousAt.comp (g := Γ) (gc _ (hoff e)) cs1.continuousAt, fun w e => ?_, fun z₀ e he A D hl hz x => ?_⟩
  · show Γ ((toVC cs).symm (w • e.1)) = _
    rw [symm_smul, hinv]
  · have h : (MP hM χ hm2 hst).At ((toVC cs).symm z₀.1) A D := (tau_iff hM χ hm2 hst hl _).1 hz
    have c := crd_all hM χ hm2 hst
    let J : (A → ℝ) ≃ₗ[ℝ] (B → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ x
    obtain ⟨Ψ, k1, k2⟩ := g3 _ (hoff z₀) A D h J
    have k3 : Fg cs χ m R (fun w => Ψ (cxH.symm w)) (cxH (be h.1 J ((toVC cs).symm z₀.1))) := k1.self_of_nhds
    obtain ⟨g, ⟨-, hF, hN⟩, hr⟩ := k3.2 e (by
      show Ψ (cxH.symm (cxH (be h.1 J ((toVC cs).symm z₀.1)))) = _
      rw [Homeomorph.symm_apply_apply, ← k2.self_of_nhds]; exact he)
    refine ⟨g, hF, hr, ?_⟩
    have hc : Continuous fun p : Reg cs × Reg cs => (cxH (be h.1 J ((toVC cs).symm p.1.1)), p.2) :=
      (cxH.continuous.comp ((be_cont c.1 c.2.1 h.1 J).comp (cs1.comp continuous_fst))).prodMk continuous_snd
    filter_upwards [(hc.tendsto (z₀, e)).eventually hN, ((cs1.comp continuous_fst).tendsto (z₀, e)).eventually k2] with p h1 h2 h3 i
    have h4 := h1 (by
      show Ψ (cxH.symm (cxH (be h.1 J ((toVC cs).symm p.1.1)))) = _
      rw [Homeomorph.symm_apply_apply]; exact h2.symm.trans h3)
    rw [h4]
    show Qz cs χ st m A D ((toVC cs).symm p.1.1) (x i) = ((gm h.1 (rs D ((MP hM χ hm2 hst).re D ((toVC cs).symm p.1.1))) (x i) : ℝ) : ℂ) + (((MP hM χ hm2 hst).im A ((toVC cs).symm p.1.1) (x i) : ℝ) : ℂ) * Complex.I
    unfold Qz
    rw [QU_im hM χ hm2 hst, gm_ap, ← Finset.sum_coe_sort D]
    congr 2
    exact congrArg _ (funext fun b => by beta_reduce; rw [QL_re hM χ hm2 hst]; rfl)
end Prf6

section Prf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem glueM (hM : F16.IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : GLUE cs χ st m := by
  intro R G hR hG hI
  obtain ⟨t1, -, t3⟩ := CLMAXI.orb_top hM χ
  have hm : 1 ≤ m := by omega
  have c := crd_all hM χ hm2 hst
  have c1 : ∀ i, Continuous fun z => (MP hM χ hm2 hst).psi z i := c.1
  have c2 : ∀ i, Continuous fun z => (MP hM χ hm2 hst).phi z i := c.2.1
  have hoff := offA_MP hM χ hm2 hst
  have hiff := off_iff hM χ hm2 hst
  have hset : {z | (MP hM χ hm2 hst).Off z} = {z | ¬ OnMir cs z} := Set.ext hiff
  have hop : IsOpen {z | (MP hM χ hm2 hst).Off z} := by rw [hset]; exact mir_closed.isOpen_compl
  have T := tb_MP hM χ hm2 hst hR hG
  have hJ : ∀ A ∈ (MP hM χ hm2 hst).F, Nonempty ((A → ℝ) ≃ₗ[ℝ] (B → ℝ)) := fun A hA => by
    obtain ⟨e⟩ := enum_ex hM χ hm2 hst hA; exact ⟨LinearEquiv.funCongrLeft ℝ ℝ e⟩
  have hne : Nonempty (Orb cs) := by
    obtain ⟨z, -⟩ := off_ex hM χ hm2 hst
    exact ⟨G ∅ fun _ => 0⟩
  obtain ⟨Γ, g1, g2, g3⟩ := glob_ex c1 c2 hoff hop (fsm_cts hM hR) T hJ
  have gc : ∀ z, (MP hM χ hm2 hst).Off z → ContinuousAt Γ z := fun z hz => by
    obtain ⟨A, D, h⟩ := (MP hM χ hm2 hst).at_ex z
    obtain ⟨J⟩ := hJ A ((MP hM χ hm2 hst).lkF h.1).1
    obtain ⟨Ψ, k1, k2⟩ := g3 z hz A D h J
    exact (ContinuousAt.comp (g := Ψ) (fsm_cts hM hR k1.self_of_nhds) (be_cont c1 c2 h.1 J).continuousAt).congr (k2.mono fun _ h => h.symm)
  have hinv : ∀ (w : W) z, Γ (FUSSRAY.wL cs w z) = Γ z := fun w => glob_inv hop g1 g2 gc (wL_cont w) (fun z => by rw [hiff, hiff, mir_W]) (inv_MP hM χ hm2 hst hI w)
  have hval : ∀ (A : Finset Cl) z, tbm G A ((MP hM χ hm2 hst).psi z) ((MP hM χ hm2 hst).im A z) = G (A : Set Cl) (QU χ st m A z) := fun A z => by
    unfold tbm; congr 1; funext a; rw [QU_eq hM χ hm2 hst, PM.QA, mul_comm Complex.I]
  have hful : ∀ (A : Finset Cl) z, z ∈ (MP hM χ hm2 hst).St A → (∀ a ∈ A, 0 < (MP hM χ hm2 hst).psi z a) → (MP hM χ hm2 hst).Off z := fun A z ⟨D, hD⟩ hp => off_full hoff hD hp
  have hR' := ringMP hM χ hm2 hst (CLSLICE.three_le cs χ hM h2) hinv
  have hbox := box_ex c1 c2 hM hR hJ g3
  obtain ⟨-, hcov⟩ := cov_abs c1 c2 hoff hop hR' hbox
  -- the same map on `M°`
  let H : Mo cs ≃ₜ {z // (MP hM χ hm2 hst).Off z} := Homeomorph.setCongr hset.symm
  have hH : ∀ z, (H z).1 = z.1 := fun z => rfl
  have hcov' : IsCoveringMap (fun z : Mo cs => Γ z.1) := hcov.comp_homeomorph H
  have hsurj : Function.Surjective fun z : Mo cs => Γ z.1 := by
    obtain ⟨z, hz⟩ := off_ex hM χ hm2 hst
    exact Set.range_eq_univ.1 (IsClopen.eq_univ ⟨CLCOVER.cov_range hcov', hcov'.isOpenMap.isOpen_range⟩ ⟨_, ⟨z, hz⟩, rfl⟩)
  refine ⟨Γ, fun A z hz hp => ?_, fun z hz => (gc z ((hiff z).2 hz)).continuousWithinAt, fun z₀ hz₀ S hS => ?_, hinv, fun Γ' k1 k2 z hz => ?_, ⟨hcov', hsurj⟩, ?_, reg_iff, flatm hM χ hm2 hst hR gc hinv g3⟩
  · rw [Stc_eq hM χ hm2 hst] at hz
    rw [← g1 z (hful A z hz hp) A hz hp, hval]
  · -- flat charts
    obtain ⟨T', -, e, e1, e2, e3, e4, -, -, e7⟩ := (flat4 hM χ hm2 hst hz₀).2 S hS
    refine ⟨e, e1, e3, fun A hA => ⟨T' A, e4 A hA⟩, fun v => ?_⟩
    have hz0 := (hiff z₀).2 hz₀
    rw [Stc_eq hM χ hm2 hst] at hS
    obtain ⟨D, hD⟩ := hS
    let J : (S → ℝ) ≃ₗ[ℝ] (B → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ v
    obtain ⟨Ψ, k1, k2⟩ := g3 z₀ hz0 S D hD J
    -- the chart `be` is `e`
    have k3 : ∀ᶠ z in 𝓝 z₀, (MP hM χ hm2 hst).QF S D z = e z := by
      refine e7 _ ?_ fun A hA => ?_
      · filter_upwards [PM.near c1 c2 z₀] with z hz hzS a'
        rw [Stc_eq hM χ hm2 hst] at hzS
        obtain ⟨D', hD'⟩ := hzS
        rw [QU_eq hM χ hm2 hst, PM.QF, PM.QA, PM.psi_re' hD.1 hD'.2.1 a'.2]
      · rw [Stc_eq hM χ hm2 hst] at hA
        obtain ⟨D1, hD1⟩ := hA
        refine ⟨fun a' a => ∑ b' ∈ D, (MP hM χ hm2 hst).g S a' b' * (MP hM χ hm2 hst).h D b' a, ?_⟩
        filter_upwards [PM.near c1 c2 z₀] with z hz hzA a'
        rw [Stc_eq hM χ hm2 hst] at hzA
        obtain ⟨D', hD'⟩ := hzA
        rw [PM.glue hz0 hD (hz A D' hD') hD' a', ← Finset.sum_coe_sort A]
        unfold PM.TQ
        exact Finset.sum_congr rfl fun a _ => by rw [QU_eq hM χ hm2 hst]
    have k4 : ∀ z, cxH (be hD.1 J z) = fun i => (MP hM χ hm2 hst).QF S D z (v i) := fun z => by
      funext i
      show ((gm hD.1 (rs D ((MP hM χ hm2 hst).re D z)) (v i) : ℝ) : ℂ) + (((MP hM χ hm2 hst).im S z (v i) : ℝ) : ℂ) * Complex.I = _
      rw [gm_ap, PM.QF, mul_comm Complex.I, ← Finset.sum_coe_sort D]; rfl
    obtain ⟨N, hN1, hN2, hN3⟩ := mem_nhds_iff.1 k1
    refine ⟨fun w => Ψ (cxH.symm w), cxH '' N, cxH.isOpenMap _ hN2, ⟨_, hN3, by rw [k4, k3.self_of_nhds]⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (hN1 hx : Fg cs χ m R _ _).1.continuousWithinAt
    · rintro _ ⟨x, hx, rfl⟩; exact (hN1 hx : Fg cs χ m R _ _).2
    · filter_upwards [k2, k3] with z h1 h3
      rw [h1, ← h3, ← k4, Homeomorph.symm_apply_apply]
  · -- uniqueness
    have hz' := (hiff z).2 hz
    have hopen : IsOpen {z | ¬ OnMir cs z} := mir_closed.isOpen_compl
    refine ful_uniq (P := MP hM χ hm2 hst) (tb := tbm G) (k2.continuousAt (hopen.mem_nhds hz)) (gc z hz') (Eventually.of_forall fun z' A h1 h3 => ?_) (Filter.Eventually.mono (p := fun z' => (MP hM χ hm2 hst).Off z') (hop.mem_nhds hz') g1)
    rw [hval]; exact (k1 A z' (by rw [Stc_eq hM χ hm2 hst]; exact h1) h3).symm
  · have := mo_t2 (cs := cs)
    let Γq : MoW cs → Orb cs := Quotient.lift (fun z : Mo cs => Γ z.1) fun z z' ⟨w, h⟩ => by show Γ z.1 = Γ z'.1; rw [← h, hinv]
    have hq : ∀ z : Mo cs, Γq (Quotient.mk (moS cs) z) = Γ z.1 := fun z => rfl
    refine ⟨Γq, hq, ?_, fun o => ?_⟩
    · exact cov_q c1 c2 hoff hop hR' hbox (π := Quotient.mk (moS cs) ∘ H.symm) (moq.comp H.symm.isOpenQuotientMap) fun s => rfl
    · obtain ⟨z, hz⟩ := hsurj o; exact ⟨Quotient.mk (moS cs) z, hz⟩
end Prf

theorem unitProof_GLUEM : UNIT_GLUEM := fun cs hM h2 χ m hm st hst => glueM hM h2 χ hm hst
end GLUEM
end K1
