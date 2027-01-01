/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.CoverJoin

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
open Topology Filter

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLSHEET
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open _root_.CLMAXI hiding ev_reg wall

section Sect
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {d : Orb cs}
variable {E : Type} [TopologicalSpace E] [MulAction W E] {p : E → Orb cs} {x : B →₀ ℝ} {σ₀ : VC cs → E}
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M
variable (hcE : ∀ w : W, Continuous fun e : E => w • e) (hpE : ∀ (w : W) e, p (w • e) = p e)
include hcE hpE
end Sect
end LIFTM
end

section

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M

section Fac
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {p q : ℕ} (hpq : p + q ≤ m)
variable {p' q' : ℕ} (hpq' : p' + q' ≤ m) (h1 : p' = p ∨ p = p' + 1) (h2 : q' = q ∨ q' = q + 1) (h3 : p + q' ≤ m)
variable {y y' : ℤ × B → (B →₀ ℝ)} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}
variable {G : ℤ × B → ℤ × B → ℝ}
end Fac
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd

section Lin
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
end Lin
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int pf push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HOLM (FlatCo)
open _root_.ORTHM (IsFramem)

section Fr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
end Fr

section At
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- a point of the cone of `(A, A')` has flat coordinates at `A` -/
theorem flat_at {z : VC cs} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At ((toVC cs).symm z) A A') {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} (hA : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) :
    ∃ w, FlatCo cs χ st m C y (A : Set Cl) x z w := by
  have hm : 1 ≤ m := by omega
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst (h.1.2.1 : (A' : Set Cl) ∈ Fcs χ st m)
  obtain ⟨x', hx'⟩ := enu_ex hM χ hm hst hA'.clu
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  set z' := (toVC cs).symm z with hz'
  refine ⟨_, D, y', f', _, x', G, fun i => psiV χ st m z' (cl χ st m (x i) (y (x i))), fun j => phiV χ st m z' (cl χ st m (x' j) (y' (x' j))), hA', h.1.2.2, hx', hG, fun i => (MP hM χ hm2 hst).psi0 z' _, fun i => (MP hM χ hm2 hst).phi0 z' _, ?_, rfl⟩
  refine h.eq.trans ?_
  congr 1
  · exact (sum_A hM χ hst hA hx (fun a => psiV χ st m z' a • rv χ m false a))
  · exact (sum_A hM χ hst hA' hx' (fun a => phiV χ st m z' a • rv χ m true a))

include hM hst hm2 in
/-- near a point only the cones that contain it occur -/
theorem at_near (z : VC cs) : ∀ᶠ z' in 𝓝 z, ∀ A A' : Finset Cl, (MP hM χ hm2 hst).At ((toVC cs).symm z') A A' → (MP hM χ hm2 hst).At ((toVC cs).symm z) A A' := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  have hc := GLUEM.symm_cont (cs := cs)
  have key : ∀ p : {p : Finset Cl × Finset Cl // p ∈ (MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F}, ∀ᶠ z' in 𝓝 z, (MP hM χ hm2 hst).At ((toVC cs).symm z') p.1.1 p.1.2 → (MP hM χ hm2 hst).At ((toVC cs).symm z) p.1.1 p.1.2 := fun p => by
    have h1 : IsClosed {z' : VC cs | (∀ i, i ∉ p.1.1 → psiV χ st m ((toVC cs).symm z') i = 0) ∧ ∀ i, i ∉ p.1.2 → phiV χ st m ((toVC cs).symm z') i = 0} := by
      have a1 : ∀ i, IsClosed {z' : VC cs | psiV χ st m ((toVC cs).symm z') i = 0} := fun i => isClosed_eq ((c1 i).comp hc) continuous_const
      have a2 : ∀ i, IsClosed {z' : VC cs | phiV χ st m ((toVC cs).symm z') i = 0} := fun i => isClosed_eq ((c2 i).comp hc) continuous_const
      have a3 : {z' : VC cs | (∀ i, i ∉ p.1.1 → psiV χ st m ((toVC cs).symm z') i = 0) ∧ ∀ i, i ∉ p.1.2 → phiV χ st m ((toVC cs).symm z') i = 0} =
          (⋂ i, ⋂ (_ : i ∉ p.1.1), {z' : VC cs | psiV χ st m ((toVC cs).symm z') i = 0}) ∩ ⋂ i, ⋂ (_ : i ∉ p.1.2), {z' : VC cs | phiV χ st m ((toVC cs).symm z') i = 0} := by ext z'; simp
      rw [a3]
      exact (isClosed_iInter fun i => isClosed_iInter fun _ => a1 i).inter (isClosed_iInter fun i => isClosed_iInter fun _ => a2 i)
    by_cases h : (MP hM χ hm2 hst).At ((toVC cs).symm z) p.1.1 p.1.2
    · exact Eventually.of_forall fun _ _ => h
    · by_cases hl : (MP hM χ hm2 hst).lk p.1.1 p.1.2
      · filter_upwards [h1.isOpen_compl.mem_nhds (show z ∈ _ from fun h' => h ⟨hl, h'.1, h'.2⟩)] with z' a b
        exact absurd ⟨b.2.1, b.2.2⟩ a
      · exact Eventually.of_forall fun _ h' => absurd h'.1 hl
  filter_upwards [eventually_all.2 key] with z' h A A' hz'
  exact h ⟨(A, A'), Finset.mem_product.2 ((MP hM χ hm2 hst).lkF hz'.1)⟩ hz'
end At
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.HOLM (FlatCo)
open _root_.ORTHM (IsFramem)

section Reg
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "β" => F16.CoxeterMatrix.geometricForm M
end Reg

section Path
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ}
end Path
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.HOLM (FlatCo)
open _root_.ORTHM (IsFramem)

section Pc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
end Pc
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.HOLM (FlatCo)
open _root_.ORTHM (IsFramem)
open _root_.ODDPLAN (IsLiftOn FamS Orth Strip IsCov centre)
open _root_.GLUEM (mr lamm)

section Wk
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {x : (B → ℝ) × ℂ → Reg cs} (hx : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x)
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {T : Set (TUBE.Vx B) → (TUBE.Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}
end Wk
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int pf push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HOLM (FlatCo)
open _root_.ORTHM (IsFramem)
open _root_.TUBE (Vx Lab Same)
open _root_.PERC (Joint)
open _root_.ODDPLAN (IsBelts VChart IsCov vray)

section Lb
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable (hm2 : 1 ≤ m)

include hM hst hm2 in
/-- the open star is open -/
theorem star_near {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A0 : Set Cl} {x : B → ℤ × B} (hA : Fct χ st m C y f A0) (hx : Enu χ st m C x) {z : VC cs} {w : B → ℂ} (h : FlatCo cs χ st m C y A0 x z w) (hw : ∀ i, 0 < (w i).re) :
    ∀ᶠ z' in 𝓝 z, ∃ w', FlatCo cs χ st m C y A0 x z' w' ∧ ∀ i, 0 < (w' i).re := by
  classical
  obtain ⟨A, rfl⟩ : ∃ A : Finset Cl, (A : Set Cl) = A0 := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  obtain ⟨a1, -, a3, -⟩ := ODDJOIN.cov_tube hM χ hm2 hst hA hx h hw
  obtain ⟨c1, -⟩ := crd_all hM χ hm2 hst
  have hm : 1 ≤ m := by omega
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ a : A, 0 < psiV χ st m ((toVC cs).symm z') a := eventually_all.2 fun a =>
    ((c1 a).comp (GLUEM.symm_cont (cs := cs))).continuousAt.eventually (lt_mem_nhds (a3 a a.2))
  filter_upwards [at_near hM χ hm2 hst z, h1] with z' b1 b2
  obtain ⟨A1, A1', b3⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm z')
  have b4 := b1 A1 A1' b3
  have e : A = A1 := by
    obtain ⟨C1, y1, f1, hA1⟩ := fcs_ex hM χ hm hst (b3.1.1 : (A1 : Set Cl) ∈ Fcs χ st m)
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [A_card hM χ hm hst hA, A_card hM χ hm hst hA1])
    by_contra hn
    exact (a3 a ha).ne' (b4.2.1 a hn)
  subst e
  obtain ⟨w', hw'⟩ := flat_at hM χ hm2 hst b3 hA hx
  refine ⟨w', hw', fun i => ?_⟩
  obtain ⟨A2, c2, c3⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx hw'
  have hi : cl χ st m (x i) (y (x i)) ∈ A := Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)
  rw [c3 i, show (QU χ st m A ((toVC cs).symm z') (cl χ st m (x i) (y (x i)))).re = _ from COVERTUBEM.QT_re hM χ hm2 hst A _ ⟨_, hi⟩]
  exact b2 ⟨_, hi⟩
end Lb

section Vc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {T : Set (Vx B) → (Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}

include hM hst hm2 in
/-- **equality of `G` and `[Θ]` is closed** (step 2 of the hand proof, the part at points where stars meet) -/
theorem eq_closed {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (hΘ : VChart cs χ st m R Hb v Θ) (hG : IsCov cs χ st m R T G) {z₀ : VC cs} (hz : z₀ ∈ Θ.source) (hr : z₀ ∈ Reg cs)
    (hcl : ∃ᶠ e in 𝓝 z₀, ∀ᶠ e' in 𝓝 e, EqAt G Θ e') : ∀ᶠ e in 𝓝 z₀, EqAt G Θ e := by
  classical
  have hm : 1 ≤ m := by omega
  have hRo : IsOpen (Reg cs) := CLFOLDOPP.isOpen_reg cs
  have hr' : Θ z₀ ∈ Reg cs := (hΘ.reg _ hz).2 hr
  let e₀ : Reg cs := ⟨Θ z₀, hr'⟩
  let ζ : Reg cs → Reg cs := fun y => if h : Θ.symm y.1 ∈ Reg cs then ⟨Θ.symm y.1, h⟩ else y
  have z1 : ∀ y : Reg cs, y.1 ∈ Θ.target → (ζ y).1 = Θ.symm y.1 := fun y hy => by
    have h1 : Θ.symm y.1 ∈ Reg cs := (hΘ.reg _ (Θ.map_target hy)).1 (by rw [Θ.right_inv hy]; exact y.2)
    show (if h : Θ.symm y.1 ∈ Reg cs then (⟨Θ.symm y.1, h⟩ : Reg cs) else y).1 = _
    rw [dite_eq_left h1]
  have z2 : ζ e₀ = ⟨z₀, hr⟩ := Subtype.ext (by rw [z1 e₀ (Θ.map_source hz)]; exact Θ.left_inv hz)
  have hTo : ∀ᶠ y : Reg cs in 𝓝 e₀, y.1 ∈ Θ.target := continuous_subtype_val.continuousAt.eventually (Θ.open_target.mem_nhds (Θ.map_source hz))
  have hζ : ∀ᶠ y in 𝓝 e₀, ContinuousAt ζ y := by
    filter_upwards [hTo.eventually_nhds] with y hy
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have h1 : ContinuousAt (fun y : Reg cs => Θ.symm y.1) y := ContinuousAt.comp (g := Θ.symm) (Θ.symm.continuousAt hy.self_of_nhds) continuous_subtype_val.continuousAt
    exact h1.congr (hy.mono fun y' hy' => (z1 y' hy').symm)
  have hζt : Tendsto ζ (𝓝 e₀) (𝓝 (⟨z₀, hr⟩ : Reg cs)) := by have := hζ.self_of_nhds.tendsto; rwa [z2] at this
  -- the frequency, in the coordinates of the image
  have fr : ∀ O ∈ 𝓝 e₀, ∃ y ∈ O, ∀ᶠ y' in 𝓝 y, G (ζ y') = oc cs y' := fun O hO => by
    have a1 : ∀ᶠ a in 𝓝 z₀, ∀ ha : Θ a ∈ Reg cs, (⟨Θ a, ha⟩ : Reg cs) ∈ O := (Θ.continuousAt hz).eventually (ev_reg hO)
    obtain ⟨a, b1, b2, b3, b4⟩ := (hcl.and_eventually (a1.and (Filter.Eventually.and (Θ.open_source.mem_nhds hz) (hRo.mem_nhds hr)))).exists
    have b5 : Θ a ∈ Reg cs := (hΘ.reg _ b3).2 b4
    refine ⟨⟨Θ a, b5⟩, b2 b5, ?_⟩
    have b6 : Tendsto (fun y : Reg cs => Θ.symm y.1) (𝓝 ⟨Θ a, b5⟩) (𝓝 a) := by
      have := (Θ.symm.continuousAt (x := Θ a) (Θ.map_source b3)).tendsto
      rw [Θ.left_inv b3] at this
      exact this.comp continuous_subtype_val.continuousAt
    filter_upwards [b6.eventually b1, continuous_subtype_val.continuousAt.eventually (Θ.open_target.mem_nhds (Θ.map_source b3))] with y c1 c2
    have c3 := z1 y c2
    have c4 : Θ (Θ.symm y.1) = y.1 := Θ.right_inv c2
    have c5 := c1 (c3 ▸ (ζ y).2) (by rw [c4]; exact y.2)
    rw [show ζ y = ⟨Θ.symm y.1, c3 ▸ (ζ y).2⟩ from Subtype.ext c3, c5]
    congr 1; exact Subtype.ext c4
  have hGc := hG.cov.continuous
  have h0 : G (ζ e₀) = oc cs e₀ := by
    have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
    refine tendsto_nhds_unique_of_frequently_eq (hGc.continuousAt.comp hζ.self_of_nhds).tendsto (oc_cont cs).continuousAt.tendsto ?_
    refine frequently_iff.2 fun {O} hO => ?_
    obtain ⟨y, b1, b2⟩ := fr O hO
    exact ⟨y, b1, b2.self_of_nhds⟩
  -- the pieces
  let I := {p : Finset (Set ((ℤ × B) × (B →₀ ℝ))) × Finset (Set ((ℤ × B) × (B →₀ ℝ))) // p ∈ (MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F ∧ (MP hM χ hm2 hst).At ((toVC cs).symm z₀) p.1 p.2}
  have : Finite I := (((MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F).finite_toSet.subset (fun p (hp : p ∈ {p | p ∈ (MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F ∧ (MP hM χ hm2 hst).At ((toVC cs).symm z₀) p.1 p.2}) => hp.1)).to_subtype
  have : Fintype I := Fintype.ofFinite I
  have fl : ∀ i : I, ∃ C y f x, Fct χ st m C y f (i.1.1 : Set _) ∧ Enu χ st m C x := fun i => by
    obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst (i.2.2.1.1 : (i.1.1 : Set _) ∈ Fcs χ st m)
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
    exact ⟨C, y, f, x, hA, hx⟩
  have hG0 : G ⟨z₀, hr⟩ = oc cs e₀ := by rw [← z2]; exact h0
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, IsFramem cs χ m g₀ e₀ := by
    obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm z₀)
    obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst (h.1.1 : (A : Set _) ∈ Fcs χ st m)
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
    obtain ⟨g, h1, -⟩ := hΘ.flat z₀ hz hr' C y f _ x hA hx (flat_at hM χ hm2 hst h hA hx)
    exact ⟨g, h1⟩
  have fin := loc_agree (χ := χ) (m := m) hM hGc hζ h0 hg₀ (I := I) (fun i y => (MP hM χ hm2 hst).At ((toVC cs).symm y.1) i.1.1 i.1.2)
    (by
      filter_upwards [hζt.eventually (continuous_subtype_val.continuousAt.eventually (at_near hM χ hm2 hst z₀))] with y hy
      obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm (ζ y).1)
      exact ⟨⟨(A, A'), Finset.mem_product.2 ((MP hM χ hm2 hst).lkF h.1), hy A A' h⟩, h⟩)
    (fun i => by
      obtain ⟨C, y, f, x, hA, hx⟩ := fl i
      have hw := flat_at hM χ hm2 hst i.2.2 hA hx
      obtain ⟨g, a1, -, a3⟩ := hG.flat ⟨z₀, hr⟩ e₀ hG0 C y f _ x hA hx hw
      obtain ⟨g', b1, -, b3⟩ := hΘ.flat z₀ hz hr' C y f _ x hA hx hw
      refine ⟨g, g', a1, b1, ?_⟩
      have t1 : Tendsto (fun q : Reg cs × Reg cs => (ζ q.1, q.2)) (𝓝 (e₀, e₀)) (𝓝 (⟨z₀, hr⟩, e₀)) := by
        rw [nhds_prod_eq, nhds_prod_eq]; exact (hζt.comp tendsto_fst).prodMk tendsto_snd
      have t2 : Tendsto (fun q : Reg cs × Reg cs => q.1) (𝓝 (e₀, e₀)) (𝓝 e₀) := continuous_fst.tendsto _
      filter_upwards [t1.eventually a3, (hζt.comp t2).eventually (continuous_subtype_val.continuousAt.eventually b3), t2.eventually hTo] with q c1 c2 c3 c4 c5
      obtain ⟨w, hw'⟩ := flat_at hM χ hm2 hst c5 hA hx
      have c6 : Θ (ζ q.1).1 = q.1.1 := by rw [z1 _ c3]; exact Θ.right_inv c3
      have c7 := c2 w hw'
      rw [← c1 c4 w hw', c7]
      show g' (vc cs (Θ (ζ q.1).1)) = _
      rw [c6])
    (fun N hN => by
      obtain ⟨E, hE, hEg⟩ := frame_chart hg₀
      refine frequently_iff.2 fun {O} hO => ?_
      obtain ⟨O', hO1, hO2, hO3⟩ := mem_nhds_iff.1 (Filter.inter_mem hO (E.open_source.mem_nhds hE))
      obtain ⟨y, b1, b2⟩ := fr O' (hO2.mem_nhds hO3)
      obtain ⟨P, hP1, hP2, hP3⟩ := mem_nhds_iff.1 b2
      have hop : IsOpen (E '' (O' ∩ P)) := E.isOpen_image_of_subset_source (hO2.inter hP2) fun q hq => (hO1 hq.1).2
      obtain ⟨p, ⟨q, hq, rfl⟩, hp⟩ := (sub_dense N hN).inter_open_nonempty _ hop ⟨_, y, ⟨b1, hP3⟩, rfl⟩
      refine ⟨q, (hO1 hq.1).1, hP1 hq.2, fun L hL => ?_⟩
      rw [← hEg]
      exact hp L hL)
  -- back to the points of the fan
  have back := (Θ.continuousAt hz).eventually (ev_reg fin)
  filter_upwards [back, Θ.open_source.mem_nhds hz] with e c1 c2 h h'
  have c3 := c1 h'
  have c4 : ζ ⟨Θ e, h'⟩ = ⟨e, h⟩ := Subtype.ext (by rw [z1 _ (Θ.map_source c2)]; exact Θ.left_inv c2)
  rw [← c4]; exact c3
end Vc
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int pf push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HOLM (FlatCo)
open _root_.ORTHM (IsFramem)
open _root_.TUBE (Vx Lab Same)
open _root_.PERC (Joint)
open _root_.ODDPLAN (IsBelts VChart IsCov vray Orth centre)
open _root_.CLAVERAGE (reg_loc)

section St
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {T : Set (Vx B) → (Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}

include hM hst hm2 in
/-- on the open star of a facet over a belt cluster `G` is the belt tube -/
theorem belt_val (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) {s : ℤ} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Vx B)} {x : B → ℤ × B}
    (hA : Fct χ st m (Joint χ st m s ∅) y f A) (hx : Enu χ st m (Joint χ st m s ∅) x) {z : Reg cs} {w : B → ℂ} (h : FlatCo cs χ st m (Joint χ st m s ∅) y A x z.1 w) (hw : ∀ i, 0 < (w i).re)
    {p : ℤ × B → ℂ} (hp : Lab χ st m (Joint χ st m s ∅) p) (hpw : ∀ i, p (x i) = w i) : G z = Hb (Joint χ st m s ∅) p := by
  obtain ⟨q, hq⟩ := TUBE.qex hM χ (by omega) hst hA hp
  have h1 : ∀ a ∈ Joint χ st m s ∅, 0 < (p a).re := fun a ha => by
    obtain ⟨i, hi, -⟩ := hx.2 a ha
    rw [TUBE.lab_SL hM χ hst hA.clu.1 hp (hx.1 i) hi, hpw]; exact hw i
  rw [hS _ ⟨s, rfl⟩ A y f hA p q h1 hq]
  exact hG.tube _ y f A x hA hx z w h hw q fun i => by rw [hq _ (hx.1 i), hpw]

include hM hst hm2 in
/-- the first facet: the vectors `l_v` at the places `(0, j)`, `(1, j)`, and the flat coordinates of the start points -/
theorem start_facet : ∃ y f A, Fct χ st m (Joint χ st m 0 ∅) y f A ∧ Enu χ st m (Joint χ st m 0 ∅) (pf χ st 0 0) ∧ (∀ j, y (pf χ st 0 0 j) = lv χ (pf χ st 0 0 j)) ∧
    ∀ v : B → ℝ, (∀ j, 0 ≤ v j) → FlatCo cs χ st m (Joint χ st m 0 ∅) y A (pf χ st 0 0) (fp cs (stp cs χ m v)) fun j => (v j : ℂ) := by
  have hm : 1 ≤ m := by omega
  have h0 : 0 + 0 ≤ m := by omega
  obtain ⟨y, f, hA, hy⟩ := pF_ex hM χ hm hst h0
  have hx := pf_enu hM χ hst h0
  have hf := fun v : B → ℝ => pf_flat hM χ hm hst h0 h0 (Or.inl rfl) (Or.inl rfl) h0 hA hy (lam := v) (mu := fun _ => 0)
  have e : pC χ st m 0 0 = Joint χ st m 0 ∅ := pC_joint χ
  rw [e] at hA hx hf
  refine ⟨y, f, _, hA, hx, hy, fun v hv => ?_⟩
  have h := hf v hv fun _ => le_rfl
  have e1 : (fun j => (v j : ℂ) * zz χ m (ea χ m 0 0 j) + ((0 : ℝ) : ℂ) * zz χ m (ea χ m 0 0 j + 1)) = stp cs χ m v := by funext j; unfold stp; simp
  have e2 : (CLHALF.cx v fun j => (-1 : ℝ) ^ (nst χ 0 0 j + nst χ 0 0 j) * (0 : ℝ)) = fun j => (v j : ℂ) := by funext j; simp [CLHALF.cx]
  rw [e1, e2] at h; exact h

include hM hst hm2 in
/-- **the start value** (the anchor) -/
theorem start_val (hh : 1 ≤ χ.order) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) {x : (B → ℝ) × ℂ → Reg cs}
    (hx : ∀ v ∈ Orth B, ∀ q, Lab χ st m (Joint χ st m 0 ∅) q → (∀ j, χ.colour j = false → q (0, j) = v j) → (∀ j, χ.colour j = true → q (1, j) = v j) → Hb (Joint χ st m 0 ∅) q = oc cs (x (v, centre m m)))
    (r₀ : Reg cs) (c : Bool) {v : B → ℝ} (hv : v ∈ Orth B) : G (fpr cs r₀ (cz χ m c 0 0 v)) = oc cs (bb χ m x c (0, v)) := by
  obtain ⟨y, f, A, hA, hE, -, hF⟩ := start_facet hM hm2 hst (χ := χ) (m := m)
  obtain ⟨p, h1, h2, -⟩ := lab_of hM χ hst hA.clu hE fun j => (v j : ℂ)
  have e1 : bb χ m x c (0, v) = x (v, centre m m) := by
    unfold bb; rw [centre_sc]; cases c
    · simp only [Bool.false_eq_true, ite_false, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
      refine Subtype.ext ?_
      have h : vc cs (GLUEM.mr cs 0 (x (v, sc m))).1 = vc cs (x (v, sc m)).1 := by rw [GLUEM.vc_mr, Complex.exp_zero, one_smul]
      exact congrArg Subtype.val ((CLMAXI.rv_emb (cs := cs)).injective (a₁ := GLUEM.mr cs 0 (x (v, sc m))) (a₂ := x (v, sc m)) h)
    · simp
  rw [e1, stp_cz, belt_val hM hm2 hst hG hS hA hE (by rw [fpr_val (stp_reg hh hv)]; exact hF v fun j => (hv j).le) (fun i => by simpa using hv i) h1 h2]
  refine hx v hv p h1 (fun j hj => ?_) fun j hj => ?_
  · have := h2 j; simpa [pf, hj] using this
  · have := h2 j; simpa [pf, hj] using this

include hM hst hm2 in
/-- **near the vertex ray `G` is the orbit of the vertex chart** (step 2 of the hand proof) -/
theorem chart_eq (hh : 1 ≤ χ.order) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) (i : B) {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (hΘ : VChart cs χ st m R Hb (pf χ st 0 0 i) Θ) :
    ∃ U : Set (VC cs), IsOpen U ∧ Convex ℝ U ∧ vray cs χ st m (pf χ st 0 0 i) ∈ U ∧ U ⊆ Θ.source ∧ ∀ e ∈ U, EqAt G Θ e := by
  classical
  obtain ⟨U, hUo, hUc, hUv, hU⟩ := CLSHEET.cnv (Θ.open_source.mem_nhds hΘ.src)
  refine ⟨U, hUo, hUc, hUv, hU, ?_⟩
  let S : Set (VC cs) := {e | ∀ᶠ e' in 𝓝 e, EqAt G Θ e'}
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  suffices h : U ∩ Reg cs ⊆ S from fun e he h1 h2 => (h ⟨he, h1⟩ : ∀ᶠ e' in 𝓝 e, EqAt G Θ e').self_of_nhds h1 h2
  refine (reg_loc cs hUo hUc).subset_of_closure_inter_subset hSo ?_ fun e he => ?_
  · -- a point of the open star of the first facet near the vertex ray
    let F : ℝ → VC cs := fun ε => fp cs (stp cs χ m fun j => if j = i then 1 else ε)
    have hF : Continuous F := (fp_cont cs).comp (continuous_pi fun j => by
      show Continuous fun ε : ℝ => (((if j = i then (1 : ℝ) else ε) : ℝ) : ℂ) * zz χ m (ea χ m 0 0 j)
      split_ifs <;> fun_prop)
    have hF0 : F 0 = vray cs χ st m (pf χ st 0 0 i) := by
      rw [vray_pf hM hst]; show fp cs _ = _
      congr 1; funext j; unfold stp
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ∈ U := (hF.continuousAt.eventually (hUo.mem_nhds (by rw [hF0]; exact hUv))).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    have hv : ∀ j, 0 < (if j = i then (1 : ℝ) else ε) := fun j => by split_ifs; exacts [one_pos, h3]
    refine ⟨F ε, ⟨h2, stp_reg hh hv⟩, ?_⟩
    obtain ⟨y, f, A, hA, hE, hy, hFl⟩ := start_facet hM hm2 hst (χ := χ) (m := m)
    have h4 := star_near hM χ hst hm2 hA hE (hFl _ fun j => (hv j).le) fun j => by simpa using hv j
    show ∀ᶠ e' in 𝓝 (F ε), EqAt G Θ e'
    filter_upwards [h4, hUo.mem_nhds h2] with e' ⟨w, h5, h6⟩ h7 h8 h9
    obtain ⟨p, k1, k2, -⟩ := lab_of hM χ hst hA.clu hE w
    rw [belt_val hM hm2 hst hG hS hA hE (z := ⟨e', h8⟩) h5 h6 k1 k2]
    refine hΘ.belt 0 ?_ y f A _ hA hE (hy i) e' (hU _ h7) h9 w h5 h6 p k1 k2
    unfold pf; split_ifs <;> simp
  · obtain ⟨he1, he2, he3⟩ := he
    exact eq_closed hM hm2 hst hΘ hG (hU _ he2) he3 (mem_closure_iff_frequently.1 he1)
end St
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLSHEET
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open _root_.CLMAXI hiding ev_reg wall

section Wa
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {d : Orb cs}
local notation "β" => F16.CoxeterMatrix.geometricForm M
variable {G : Reg cs → Orb cs} {S : VC cs → Reg cs}
end Wa
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLSHEET
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open _root_.ORTHM (IsFramem IsEdgeBasism)
open _root_.ODDPLAN (Orth FamS)
open _root_.CLORTH (PP)
open _root_.OBEDGE (cCh oCh prR re2c)

section Cm
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "β" => F16.CoxeterMatrix.geometricForm M
variable {cs} {χ : Bicolouring cs} {m : ℕ}
end Cm
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLSHEET
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.ORTHM (IsFramem)
open _root_.ODDPLAN (IsLiftOn FamS Orth Strip IsCov VChart vray centre)
open _root_.GLUEM (mr lamm)

section Sq
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {d : Orb cs} {χ : Bicolouring cs} {m : ℕ}
variable {G : Reg cs → Orb cs} {x : (B → ℝ) × ℂ → Reg cs} {r₀ : Reg cs}
end Sq

section Fx
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "β" => F16.CoxeterMatrix.geometricForm M
end Fx
end LIFTM
end

section
open Topology Filter Set

namespace LIFTM
open _root_.LIFTM hiding at_near belt_val chart_eq eq_closed flat_at lift_core sect star_near start_facet start_val unitProof_LIFTM unitProof_LIFTM_odd
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLSHEET
open _root_.CLHALF hiding chart_eq sc
open _root_.CLFOLDOPP hiding mv_smul
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.HOLM (FlatCo)
open _root_.ORTHM (IsFramem)
open _root_.TUBE (Vx Lab Same)
open _root_.PERC (Joint)
open _root_.ODDPLAN (IsLiftOn FamS Orth Strip IsCov VChart vray centre IsBelts IsPerReg SeesBelts)
open _root_.GLUEM (mr lamm)

section Fn
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {st : B → B} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {T : Set (Vx B) → (Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}

/-- **the section of `G` over the tube `C + iV` and its walls** (steps 3 to 5 of the hand proof) -/
theorem sect (hM : IsIrreducible M) (hB : 2 ≤ Fintype.card B) (hm2 : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hb : IsBelts cs χ st m R Hb)
    (hv : ∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) :
    ∃ (d : Orb cs) (S : VC cs → Reg cs) (Y : (B → ℝ) → VC cs), Lft d G (CT cs) S ∧ HLe cs d G S ∧ (∀ v ∈ Orth B, Y v ∈ CT cs ∧ (S (Y v)).1 = fp cs fun j => (v j : ℂ)) ∧ (∀ v ∈ Orth B, InC cs (Y v)) ∧ ∀ e, InC cs e → ∃ v ∈ Orth B, e = Y v := by
  classical
  have hm : 1 ≤ m := by omega
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hh : 1 ≤ χ.order := by omega
  obtain ⟨ω, p, c, x, hω, hp, hc, -, hx, hx2, hx3⟩ := hb.anch
  obtain ⟨Y, y1, y2, y3, y4⟩ := chamber (cs := cs) hM hm hω hp hc hx2
  let r₀ : Reg cs := x (fun _ => 1, 0)
  have hO : ∀ v ∈ Orth B, ∀ j, 0 ≤ v j := fun v hv j => (hv j).le
  have hYC : ∀ v ∈ Orth B, Y v ∈ CT cs := fun v hv j => lt_of_le_of_ne (y3 v (hO v hv) j).2.1 fun h => (hv j).ne' ((y3 v (hO v hv) j).2.2.1 h.symm)
  -- both paths
  have w0 : ∀ v ∈ Orth B, ∀ c, G (fpr cs r₀ (cz χ m c 0 0 v)) = oc cs (bb χ m x c (0, v)) := fun v hv c => start_val hM hm2 hst hh hG hS hx3 r₀ c hv
  have w1 : ∀ v ∈ Orth B, ∀ c : Bool, ∀ k < m, ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), G (fpr cs r₀ (cz χ m c k t v)) = oc cs (bb χ m x c (Real.pi * k / 2 + t, v)) :=
    fun v hv c k hk t ht => walk hM χ hm hst hx hG hh r₀ c (fun v hv => w0 v hv c) k hk t ht v hv
  have hreg : ∀ a : ℝ, 0 ≤ a → a ≤ m → ∀ v ∈ Orth B, fp cs (fun j => (v j : ℂ) * zz χ m a) ∈ Reg cs := fun a h0 h1 v hv => fp_reg cs fun j => by
    have h := zz_Hp cs χ (m := m) h0 h1 hh
    have := Hp_comb h h (hv j).le le_rfl (Or.inl (hv j))
    simpa using this
  have ce : ∀ c v, cz χ m c m 0 v = fun j => (v j : ℂ) * zz χ m (if c = true then 0 else m) := fun c v => funext fun j => cz_end χ v j c
  have w2 : ∀ v ∈ Orth B, G (fpr cs r₀ (cz χ m true m 0 v)) = oc cs (x (v, 0)) := fun v hv => by
    have h := w1 v hv true (m - 1) (by omega) (Real.pi / 2) ⟨by positivity, le_rfl⟩
    rw [cz_next, show m - 1 + 1 = m by omega] at h
    rw [h]; unfold bb; simp only [ite_true]
    congr 3
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast [Nat.cast_sub hm]; ring
    rw [this]; unfold sc; push_cast; ring
  -- the section on the tube
  let v₁ : B → ℝ := fun _ => 1
  have hv₁ : v₁ ∈ Orth B := fun _ => one_pos
  let d : Orb cs := oc cs r₀
  have hYv : ∀ v ∈ Orth B, ocx cs d (Y v) = oc cs (x (v, 0)) := fun v hv => by rw [← y2 v hv]; exact ocx_eq (x (v, 0)).2
  obtain ⟨S, hS1, hS2⟩ := Lft.ex (d := d) hG.cov (CT_open cs) ((CT_convex cs).starConvex (hYC v₁ hv₁)) (CT_reg cs) (hYC v₁ hv₁) (s := fpr cs r₀ (cz χ m true m 0 v₁)) (by rw [w2 v₁ hv₁, hYv v₁ hv₁])
  have hOc : IsPreconnected (Orth B) := by
    have : Convex ℝ (Orth B) := fun u hu v hv r s hr hs hrs j => by
      show 0 < r * u j + s * v j
      rcases hr.eq_or_lt with h | h
      · subst h; rw [zero_add] at hrs; subst hrs; simpa using hv j
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hu j)) (mul_nonneg hs (hv j).le)
    exact this.isPreconnected
  have hS3 : ∀ v ∈ Orth B, S (Y v) = fpr cs r₀ (cz χ m true m 0 v) := by
    have c1 : ContinuousOn (fun v => S (Y v)) (Orth B) := hS1.1.comp (y1.mono hO) hYC
    have c2 : ContinuousOn (fun v => fpr cs r₀ (cz χ m true m 0 v)) (Orth B) := by
      refine fpr_cont.comp ((cz_cont χ true m).comp (by fun_prop : Continuous fun v : B → ℝ => ((0 : ℝ), v))).continuousOn fun v hv => ?_
      show fp cs (cz χ m true m 0 v) ∈ Reg cs
      rw [ce]; simpa using hreg 0 le_rfl (Nat.cast_nonneg m) v hv
    exact hG.cov.eqOn_of_comp_eqOn hOc c1 c2 (fun v hv => by
      show G _ = G _
      rw [hS1.2 _ (hYC v hv), w2 v hv, hYv v hv]) hv₁ hS2
  have hS4 : ∀ v ∈ Orth B, (S (Y v)).1 = fp cs fun j => (v j : ℂ) * zz χ m 0 := fun v hv => by
    have h : fp cs (cz χ m true m 0 v) ∈ Reg cs := by rw [ce]; simpa using hreg 0 le_rfl (Nat.cast_nonneg m) v hv
    rw [hS3 v hv, fpr_val h, ce]; simp
  -- the turned points
  have hC : ∀ v ∈ Orth B, ∀ r ∈ Icc 0 (uM m), mv cs (lamm χ m * ((r : ℂ) * Complex.I)) (Y v) ∈ CT cs := fun v hv r hr j => by
    rw [(ro_mv cs _ _ _).1, (y3 v (hO v hv) j).1, mul_zero, sub_zero]
    exact mul_pos (turn_cos h2 hr) (hYC v hv j)
  have hS5 : ∀ v ∈ Orth B, (S (mv cs (lamm χ m * ((uM m : ℂ) * Complex.I)) (Y v))).1 = fp cs fun j => (v j : ℂ) * zz χ m m := fun v hv => by
    have h := square hM hh hG.cov hx hv (w1 v hv) (w0 v hv) hS1 (fun r hr => by show mv cs _ (x (v, 0)).1 ∈ _; rw [y2 v hv]; exact hC v hv r hr) (by rw [y2 v hv]; exact hS3 v hv)
    have h' : fp cs (cz χ m false m 0 v) ∈ Reg cs := by rw [ce]; simpa using hreg m (Nat.cast_nonneg m) le_rfl v hv
    rw [← y2 v hv]
    show (S (mr cs _ (x (v, 0))).1).1 = _
    rw [h, fpr_val h', ce]; simp
  refine ⟨d, S, Y, hS1, fun j => ?_, fun v hv => ⟨hYC v hv, by rw [hS4 v hv]; simp [zz_zero]⟩, fun v hv => (inC_iff cs _).2 ⟨fun j => (y3 v (hO v hv) j).1, fun j => hYC v hv j⟩, y4⟩
  -- the wall `j`
  obtain ⟨i, hij⟩ : ∃ i, i ≠ j := Fintype.exists_ne_of_one_lt_card (by omega) j
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℂ, 0 < (Complex.exp s).re ∧ (∀ v ∈ Orth B, mv cs s (Y v) ∈ CT cs) ∧ ∀ v ∈ Orth B, (S (mv cs s (Y v))).1 = fp cs fun j => (v j : ℂ) * zz χ m (ea χ m 0 0 i) := by
    by_cases hi : χ.colour i = true
    · have e : ea χ m 0 0 i = m := by unfold ea; simp [hi]
      rw [e]
      exact ⟨_, turn_cos h2 ⟨uM_nn, le_rfl⟩, fun v hv => hC v hv _ ⟨uM_nn, le_rfl⟩, hS5⟩
    · have e : ea χ m 0 0 i = 0 := by unfold ea; simp [hi]
      have e1 : ∀ e : VC cs, mv cs 0 e = e := CLFOLDOPP.mv_zero cs
      rw [e]
      exact ⟨0, by simp, fun v hv => by rw [e1]; exact hYC v hv, fun v hv => by rw [e1]; exact hS4 v hv⟩
  obtain ⟨Θ, hΘ⟩ := hv _ (pf_pl hM χ hst 0 0 i)
  obtain ⟨U, hUo, -, hUv, hU, hE⟩ := chart_eq hM hm2 hst hh hG hS i hΘ
  set z := zz χ m (ea χ m 0 0 i) with hz
  rw [vray_pf hM hst, ← hz] at hUv
  -- the small coordinates
  obtain ⟨ε, he1, he2⟩ : ∃ ε : ℝ, 0 < ε ∧ fp cs (fun k => ((if k = i then 1 else if k = j then 0 else ε : ℝ) : ℂ) * z) ∈ U := by
    have hF : Continuous fun ε : ℝ => fp cs (fun k => ((if k = i then 1 else if k = j then 0 else ε : ℝ) : ℂ) * z) := (fp_cont cs).comp (continuous_pi fun k => by split_ifs <;> fun_prop)
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), fp cs (fun k => ((if k = i then 1 else if k = j then 0 else ε : ℝ) : ℂ) * z) ∈ U := by
      refine (hF.continuousAt.eventually (hUo.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      convert hUv using 2
      funext k; by_cases h : k = i
      · subst h; simp
      · simp [h]
    obtain ⟨ε, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨ε, h5, h4⟩
  let b : ℝ → B → ℝ := fun t k => if k = i then 1 else if k = j then t else ε
  have hb : Continuous b := continuous_pi fun k => by show Continuous fun t : ℝ => if k = i then (1 : ℝ) else if k = j then t else ε; split_ifs <;> fun_prop
  have b0 : ∀ t : ℝ, 0 ≤ t → ∀ k, 0 ≤ b t k := fun t ht k => by show 0 ≤ if k = i then (1 : ℝ) else if k = j then t else ε; split_ifs; exacts [zero_le_one, ht, he1.le]
  have b1 : ∀ t : ℝ, 0 < t → b t ∈ Orth B := fun t ht k => by show 0 < if k = i then (1 : ℝ) else if k = j then t else ε; split_ifs; exacts [one_pos, ht, he1]
  have b2 : b 0 j = 0 := by show (if j = i then (1 : ℝ) else if j = j then 0 else ε) = 0; simp [hij.symm]
  have b3 : ∀ k, b 0 k = 0 → k = j := fun k hk => by
    by_contra h
    have : b 0 k = if k = i then 1 else ε := by show (if k = i then (1 : ℝ) else if k = j then 0 else ε) = _; simp [h]
    rw [this] at hk; split_ifs at hk; exacts [one_ne_zero hk, he1.ne' hk]
  let a : ℝ → VC cs := fun t => fp cs fun k => (b t k : ℂ) * z
  have ha : Continuous a := (fp_cont cs).comp (continuous_pi fun k => (Complex.continuous_ofReal.comp ((continuous_apply k).comp hb)).mul continuous_const)
  let z₀ := mv cs s (Y (b 0))
  have q0 := y3 (b 0) (b0 0 le_rfl)
  have r1 : ∀ k, ro cs (simpleRoot k) z₀ = (Complex.exp s).re * ro cs (simpleRoot k) (Y (b 0)) := fun k => by rw [(ro_mv cs _ _ _).1, (q0 k).1, mul_zero, sub_zero]
  have r2 : ∀ k, 0 ≤ ro cs (simpleRoot k) z₀ := fun k => by rw [r1]; exact mul_nonneg hs1.le (q0 k).2.1
  have r3 : ∀ k, ro cs (simpleRoot k) z₀ = 0 → k = j := fun k hk => by
    rw [r1] at hk; exact b3 k ((q0 k).2.2.1 ((mul_eq_zero.1 hk).resolve_left hs1.ne'))
  have r4 : ro cs (simpleRoot j) (Y (b 0)) = 0 := (q0 j).2.2.2 b2
  have r5 : ro cs (simpleRoot j) z₀ = 0 := by rw [r1, r4, mul_zero]
  have r6 : io cs (simpleRoot j) z₀ = 0 := by rw [(ro_mv cs _ _ _).2, (q0 j).1, r4]; simp
  have hsj : cs.simple j • vray cs χ st m (pf χ st 0 0 i) = vray cs χ st m (pf χ st 0 0 i) := by
    rw [vray_pf hM hst]; exact fix_of cs (by rw [ro_fps, Pi.single_eq_of_ne hij.symm]; simp) (by rw [io_fps, Pi.single_eq_of_ne hij.symm]; simp)
  obtain ⟨xb, hxb⟩ : ∃ xb : B →₀ ℝ, IsCh M xb := by
    refine ⟨∑ k, (1 : ℝ) • TWM.fundW M k, fun k => ?_⟩
    rw [form_fp cs, Finset.sum_eq_single k (fun l _ hl => by simp [simpleRoot, Ne.symm hl]) (by simp)]; simp [simpleRoot]
  have ev : ∀ {f : ℝ → VC cs} {l : VC cs}, Tendsto f (𝓝[Ici 0] 0) (𝓝 l) → Tendsto f (𝓝[>] 0) (𝓝 l) := fun h => h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine wall (a := a) (z := fun t => mv cs s (Y (b t))) (a₀ := a 0) (z₀ := z₀) hxb hG.cov hG.winv hS1 j hΘ.reg (hΘ.inv _ hsj) hUo hU hE ((ha.tendsto 0).mono_left nhdsWithin_le_nhds) he2
    (fix_of cs (by rw [ro_fps, b2]; simp) (by rw [io_fps, b2]; simp)) (ev ?_) (fun u hu hne => ?_) r5 r6 (fun w hw => stab_wall cs r2 r3 w hw) (fix_of cs r5 r6) (fun t ht => hs2 _ (b1 t ht)) fun t ht => hs3 _ (b1 t ht)
  · have h1 : ContinuousOn (fun t => Y (b t)) (Ici 0) := y1.comp hb.continuousOn fun t ht => b0 t ht
    have h2 : Continuous fun e : VC cs => mv cs s e := (mv_cont cs).comp (continuous_const.prodMk continuous_id)
    exact (h2.tendsto _).comp (h1 0 (mem_Ici.2 le_rfl))
  · obtain ⟨k, h3, h4⟩ := supp_ne cs hu hne
    exact pos_of cs hu r2 h4 (lt_of_le_of_ne (r2 k) fun h => h3 (r3 k h.symm))

/-- **LIFT** for the levels `m ≥ 1` -/
theorem lift_core (hM : IsIrreducible M) (hB : 2 ≤ Fintype.card B) (hm2 : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hb : IsBelts cs χ st m R Hb)
    (hv : ∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) :
    ∃ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ ∧ (∀ e, G (Φ e) = oc cs e) ∧ SeesBelts cs χ st m Hb Φ := by
  classical
  obtain ⟨d, S, Y, s1, s2, s3, s5, s4⟩ := sect hM hB hm2 hst hb hv hG hS
  obtain ⟨xb, hxb⟩ : ∃ xb : B →₀ ℝ, IsCh M xb := by
    refine ⟨∑ k, (1 : ℝ) • TWM.fundW M k, fun k => ?_⟩
    rw [form_fp cs, Finset.sum_eq_single k (fun l _ hl => by simp [simpleRoot, Ne.symm hl]) (by simp)]; simp [simpleRoot]
  obtain ⟨f, f1, f2, f3, f4⟩ := sectionE_ex (fun w => continuous_const_smul w) hG.winv hG.cov hxb s1 s2
  have inj : Function.Injective f := fun e e' h => by
    obtain ⟨g, hg⟩ := (oc_eq cs).1 ((f2 e).symm.trans ((congrArg G h).trans (f2 e')))
    have h1 : e = g • e' := Subtype.ext hg.symm
    have h2 : g • f e' = f e' := by rw [← f3, ← h1, h]
    rw [h1, reg_free hM χ h2, one_smul]
  have lh : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp (g := G) (f := f) (by rw [show G ∘ f = oc cs from funext f2]; exact HOLREGM.oc_lho hM χ) hG.cov.isLocalHomeomorph f1
  have sur : Function.Surjective f := fun z => by
    let e₁ : Reg cs := S (toVC cs (xb, 0))
    have hc : IsConnected (Reg cs) := ⟨⟨e₁.1, e₁.2⟩, by have := CLAVERAGE.reg_loc cs isOpen_univ convex_univ; rwa [Set.univ_inter] at this⟩
    have hpc := (CLFOLDOPP.isOpen_reg cs).isConnected_iff_isPathConnected.1 hc
    have : PathConnectedSpace (Reg cs) := isPathConnected_iff_pathConnectedSpace.1 hpc
    let γ : Path (f e₁) z := PathConnectedSpace.somePath _ _
    let q : C(ℝ, Orb cs) := ⟨fun t => G (γ.extend t), hG.cov.continuous.comp γ.continuous_extend⟩
    obtain ⟨F, ⟨F1, F2⟩, -⟩ := (CLDISC.oc_cov hM χ).existsUnique_continuousMap_lifts q 0 e₁ (by show oc cs e₁ = G (γ.extend 0); rw [γ.extend_zero, f2])
    have h := hG.cov.eq_of_comp_eq (g₁ := fun t => f (F t)) (g₂ := fun t => γ.extend t) (f1.comp F.continuous) γ.continuous_extend (funext fun t => (f2 _).trans (congrFun F2 t)) 0 (by rw [F1, γ.extend_zero])
    exact ⟨F 1, by have := congrFun h 1; rwa [γ.extend_one] at this⟩
  let Φ : Reg cs ≃ₜ Reg cs := (Equiv.ofBijective f ⟨inj, sur⟩).toHomeomorphOfContinuousOpen f1 lh.isOpenMap
  have hΦ : ∀ e, Φ e = f e := fun e => rfl
  have hc1 : ∀ v (hv : v ∈ Orth B), (f ⟨Y v, CT_reg cs (s3 v hv).1⟩).1 = fp cs fun j => (v j : ℂ) := fun v hv => by rw [f4 _ (s3 v hv).1]; exact (s3 v hv).2
  refine ⟨Φ, ⟨f3, fun e C y g A x hA hx hw => ?_, fun e => ?_⟩, f2, fun s y g A x hA hx e w hw hp p hpl hpw => ?_⟩
  · obtain ⟨g, h1, -, h2⟩ := hG.flat (Φ e) e (f2 e) C y g A x hA hx hw
    refine ⟨g, ?_, h1.1, h1.2, fun k hk => SOLM.sol_span cs χ m (CLMAXI.reg_ne e) hk h1.1 h1.2⟩
    have t : Tendsto (fun e' => (Φ e', e')) (𝓝 e) (𝓝 (Φ e, e)) := (Φ.continuous.prodMk continuous_id).tendsto e
    filter_upwards [t.eventually h2] with e' h3
    exact h3 (f2 e')
  · show InC cs e.1 ↔ InC cs (Φ e).1
    constructor
    · intro he
      obtain ⟨v, hv, h⟩ := s4 _ he
      rw [inC_fp]; refine ⟨v, hv, ?_⟩
      rw [← hc1 v hv, hΦ]; congr 2; exact Subtype.ext h
    · intro he
      obtain ⟨v, hv, h⟩ := (inC_fp cs _).1 he
      have h1 : e = ⟨Y v, CT_reg cs (s3 v hv).1⟩ := inj (Subtype.ext (by rw [hc1 v hv, ← h, hΦ]))
      rw [h1]; exact s5 v hv
  · rw [← belt_val hM hm2 hst hG hS hA hx hw hp hpl hpw]; exact f2 e

/-- **UNIT_LIFT holds for the levels `m ≥ 1`** -/
theorem unitProof_LIFTM : ODDPLAN.UNIT_LIFT fun m => 1 ≤ m := by
  intro B W _ _ M _ _ cs hM hB χ m hm2 st hst R Hb hb hv T G hG hS
  exact lift_core hM hB hm2 hst hb hv hG hS

/-- the form that the plan uses -/
theorem unitProof_LIFTM_odd : ODDPLAN.UNIT_LIFT fun m => Odd m ∧ 1 ≤ m := by
  intro B W _ _ M _ _ cs hM hB χ m hm
  exact unitProof_LIFTM B W M cs hM hB χ m hm.2
end Fn
end LIFTM
end
end K1
