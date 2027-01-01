/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PerRegOfHolFormm
public import Library.MilnorTools.CopiesBridge
public import Library.MilnorTools.FlipBEx
public import Library.MilnorTools.StcEq
public import Library.MilnorTools.FixIff
public import Library.MilnorTools.OffInt
public import Library.MilnorTools.PsiW

@[expose] public section

/-!
# The flat chart, read after the period map, is one frame of solutions

HAND PROOF. A point `z` of the space of pairs is in the star of a facet `A` if its coordinates at `A` are defined; `QU` are these flat coordinates. `Φ` is a homeomorphism of the regular set with the property `hP`: near each point the coordinates of a facet at `Φ(e)` are a frame `G` of solutions of the flat system at `e`.
(1) `flatCo`: the definition of the coordinates by the matrices between two linked facets is the same as the definition by the star. Take the linked facet `A'` of a point of the star, write both facets with their labels, and compare the two formulas term by term.
(2) `stc_W`: an element of `W` moves the star of `A` to the star of `w A` and keeps the coordinates. So `hP` also holds at the point `w Φ(e)` (`fac_one`).
(3) `star_pos`: near a point of the star of `A`, the star is the part in which the real parts of the chart coordinates are at least 0, because the coordinates are a homeomorphism from the star to this part.
(4) `key`: let `ch` be the flat chart at `w Φ(e)` that is given on the star of a facet `D`. On the star of each other facet through this point the chart is a real linear image of the coordinates of that facet. So by (2) it is an analytic function `f_A` of `e'` on each of these finitely many stars, and these stars cover a neighbourhood. The chart is continuous. On the open part where all real parts are positive, which is not empty and is in the star of `D` by (3), it is equal to the frame `G`. The gluing lemma `ENDA.glue_eq` (a continuous function on a ball that is at each point equal to one of finitely many analytic functions, and is equal to an analytic function on an open part, is equal to it on the ball) gives that the chart is `G` on a whole neighbourhood.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.ambiguousOpen false

namespace K1

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

open Filter Topology

namespace ENDC

open _root_.ENDC hiding flatCo

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL HOLM

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 chg22 crd_all fac_Psi fan_Psi fixA fixB fix_iff' flat2 flat3 flat4 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem flatCo {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : VIII11M.Fct χ st m C y f (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))))
    (hx : VIII11M.Enu χ st m C x) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ∈ Stc χ st m A) :
    FlatCo cs χ st m C y (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) x (toVC cs z) fun i => QU χ st m A z (VIII11M.cl χ st m (x i) (y (x i))) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A', hl, hzt⟩ := hz
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst hl.2.1
  obtain ⟨x', hx'⟩ := enu_ex hM χ hm hst hB.clu
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  have h2 := flat2 hM χ hm2 hst
  obtain ⟨-, -, p3, p4, -⟩ := h2.2.2.1 A A' hl z hzt
  obtain ⟨A1, A1', -, q1, q2, -⟩ := (h2.1 z).1
  refine ⟨D, y', f', A', x', G, fun i => psiV χ st m z (VIII11M.cl χ st m (x i) (y (x i))), fun j => phiV χ st m z (VIII11M.cl χ st m (x' j) (y' (x' j))), hB, hl.2.2, hx', hG, fun _ => q1 _, fun _ => q2 _, ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    refine p3.trans ?_
    rw [sum_A hM χ hst hA hx, sum_A hM χ hst hB hx']
    rfl
  · funext i
    have hi : VIII11M.cl χ st m (x i) (y (x i)) ∈ A := by
      have h3 := vert_rng hM χ hst hA hx
      exact Finset.mem_coe.1 (h3 ▸ Set.mem_range_self i)
    have hD : ∀ b ∈ D, FUSSPL.IsPl χ b := hB.clu.1.pl
    refine (p4 _ hi).trans ?_
    rw [sum_A hM χ hst hB hx']
    show _ = ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I
    rw [mul_comm Complex.I, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gV_lif hM χ hm hst hA hG hD (hx.1 i) (hx'.1 j) (y' (x' j)), Complex.ofReal_mul]
    rfl

end ENDC

end

section

open Topology Filter

namespace ENDN

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open F1 F16 F18 F74 CLJUMP CLSTAB CLHALF CLFOLDOPP

open _root_.CLCHART hiding instContinuousSMulRealVC instFiniteDimensionalRealVC instIsTopologicalAddGroupVC instT2SpaceVC

open _root_.VIII10A hiding TT

open CONFN

open _root_.FUSSPL hiding TT

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law st_ex tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 chg22 crd_all fac_Psi fan_Psi fixA fixB fix_iff' flat2 flat3 flat4 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding TT at_W psi_W symW

open K1.HOMEON

open _root_.CLMAXI (rv rv_emb)

section Key

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem stc_fac {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) : (A : Set Cl) ∈ Fcs χ st m := by
  obtain ⟨A', h, -⟩ := hz; exact h.1

include hM hst hm2 in
theorem stc_W (w : W) {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) : FUSSRAY.wL cs w z ∈ Stc χ st m (WF cs w A) ∧ ∀ a ∈ A, QU χ st m (WF cs w A) (FUSSRAY.wL cs w z) (Wa cs w a) = QU χ st m A z a := by
  let _ := actW cs
  have h := symW hM χ hm2 hst
  rw [Stc_eq hM χ hm2 hst] at hz
  refine ⟨by rw [Stc_eq hM χ hm2 hst]; exact h.st w z A hz, fun a ha => ?_⟩
  rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst]
  exact h.qa w z A hz a ha

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : ∀ (e : Reg cs) C y f A x, VIII11M.Fct χ st m C y f A → VIII11M.Enu χ st m C x → (∃ w, HOLM.FlatCo cs χ st m C y A x (Φ e).1 w) →
      ∃ G : (B → ℂ) → B → ℂ, (∀ᶠ e' in 𝓝 e, ∀ w, HOLM.FlatCo cs χ st m C y A x (Φ e').1 w → w = G (vc cs e'.1)) ∧ IsFramem cs χ m G (vc cs e.1))

include hM hst hm2 hP in
/-- the coordinates of one labelled facet at the point `w Φ(e)` are a frame -/
theorem fac_one (e : Reg cs) (w : W) {D : B → Cl} (hD : Function.Injective D) (hz : TT Φ w e ∈ Stc χ st m (vs D)) :
    ∃ G : (B → ℂ) → B → ℂ, IsFramem cs χ m G (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, TT Φ w e' ∈ Stc χ st m (vs D) → ∀ i, QU χ st m (vs D) (TT Φ w e') (D i) = G (vc cs e'.1) i := by
  have hm : 1 ≤ m := by omega
  have back : ∀ e' : Reg cs, FUSSRAY.wL cs w⁻¹ (TT Φ w e') = (toVC cs).symm (Φ e').1 := fun e' => by
    rw [TT_eq, rm_val, ← tv_smul, ← tv_smul, inv_smul_smul]
  have hz' := fun (e' : Reg cs) (h : TT Φ w e' ∈ Stc χ st m (vs D)) => stc_W hM χ hm2 hst w⁻¹ h
  simp only [back] at hz'
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst (stc_fac hM χ hm2 hst (hz' e hz).1)
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
  have co := fun (e' : Reg cs) (h : TT Φ w e' ∈ Stc χ st m (vs D)) => ENDC.flatCo hM χ hm2 hst hA hx (hz' e' h).1
  simp only [LinearEquiv.apply_symm_apply] at co
  obtain ⟨G, g1, g2⟩ := hP e C y f _ x hA hx ⟨_, co e hz⟩
  have hπ : ∀ i, ∃ j, Wa cs w⁻¹ (D i) = VIII11M.cl χ st m (x j) (y (x j)) := fun i =>
    enu_vtx hM χ hst hA hx (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (mem_vs D i)))
  choose π hπ using hπ
  have hi : Function.Injective π := fun i j h => hD (by
    have h1 := hπ i
    rw [h, ← hπ j] at h1
    have h2 := congrArg (Wa cs w) h1
    rwa [FLATCHARTS.Wa_inv, FLATCHARTS.Wa_inv] at h2)
  let πe : B ≃ B := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hi)
  refine ⟨_, frame_lin cs χ g2 (LinearEquiv.funCongrLeft ℂ ℂ πe).toContinuousLinearEquiv, ?_⟩
  filter_upwards [g1] with e' h1 h2 i
  have h3 := congrFun (h1 _ (co e' h2)) (π i)
  refine Eq.trans ?_ h3
  show _ = QU χ st m _ _ _
  rw [← hπ i]
  exact ((hz' e' h2).2 _ (mem_vs D i)).symm

include hM hst hm2 in
/-- near a point of the star of `As` the star is the part where the flat coordinates have real parts `≥ 0` -/
theorem star_pos {As : Finset Cl} {z1 : V × V} (hz : z1 ∈ Stc χ st m As) {ch : OpenPartialHomeomorph (V × V) (As → ℂ)} (h0 : z1 ∈ ch.source) (h1 : ∀ z ∈ ch.source, z ∈ Stc χ st m As → ∀ a : As, ch z a = QU χ st m As z a) :
    ∀ᶠ z in 𝓝 z1, (∀ a, 0 ≤ (ch z a).re) → z ∈ Stc χ st m As := by
  obtain ⟨ε, hε⟩ := (flat2 hM χ hm2 hst).2.2.2.1 As (stc_fac hM χ hm2 hst hz)
  have e1 : ∀ z ∈ ch.source, ∀ h : z ∈ Stc χ st m As, ch z = (ε ⟨z, h⟩).1 := fun z hz h => funext fun a => (h1 z hz h a).trans (hε ⟨z, h⟩ a).symm
  let k : {q : As → ℂ | ∀ a, 0 ≤ (q a).re} → V × V := fun q => (ε.symm q).1
  have hk : Continuous k := continuous_subtype_val.comp ε.symm.continuous
  have hk1 : k (ε ⟨z1, hz⟩) = z1 := by show (ε.symm (ε ⟨z1, hz⟩)).1 = z1; rw [ε.symm_apply_apply]
  have h2 : ∀ᶠ q in 𝓝 (ε ⟨z1, hz⟩), k q ∈ ch.source := hk.continuousAt.eventually (ch.open_source.mem_nhds (by rw [hk1]; exact h0))
  rw [nhds_subtype_eq_comap, eventually_comap, ← e1 z1 h0 hz] at h2
  filter_upwards [(ch.continuousAt h0).eventually h2, ch.open_source.mem_nhds h0] with z h3 h4 h5
  have h6 : k ⟨ch z, h5⟩ ∈ ch.source := h3 ⟨ch z, h5⟩ rfl
  have h7 : k ⟨ch z, h5⟩ ∈ Stc χ st m As := (ε.symm ⟨ch z, h5⟩).2
  have h8 : ch (k ⟨ch z, h5⟩) = ch z := by
    rw [e1 _ h6 h7]
    show (ε (ε.symm ⟨ch z, h5⟩)).1 = _
    rw [ε.apply_symm_apply]
  rw [← ch.injOn h6 h4 h8]; exact h7

include hM hst hm2 hP in
/-- **the key lemma of L7** (step A with the dictionary C): the flat chart at `z1 = w Φ(e)` with the first chart of the labelled facet `D`, read after the period map, is ONE frame of solutions near `e`, on all of a neighbourhood -/
theorem key (e : Reg cs) (w : W) {D : B → Cl} (hD : Function.Injective D) (hz : TT Φ w e ∈ Stc χ st m (vs D)) {ch : OpenPartialHomeomorph (V × V) (vs D → ℂ)} (hf : IsFlat χ st m (TT Φ w e) (vs D) ch)
    (hs : ∀ z ∈ ch.source, (∃ A, z ∈ Stc χ st m A) ∧ ∀ A, z ∈ Stc χ st m A → TT Φ w e ∈ Stc χ st m A) :
    ∃ G : (B → ℂ) → B → ℂ, IsFramem cs χ m G (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, TT Φ w e' ∈ ch.source ∧ ∀ i, ch (TT Φ w e') ⟨D i, mem_vs D i⟩ = G (vc cs e'.1) i := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨h0, h1, h2⟩ := hf
  obtain ⟨G, g1, g2⟩ := fac_one hM χ hm2 hst hP e w hD hz
  refine ⟨G, g1, ?_⟩
  have hA : ∀ A : Finset Cl, ∃ f : (B → ℂ) → B → ℂ, (∀ i, AnalyticAt ℂ (fun v => f v i) (vc cs e.1)) ∧ (TT Φ w e ∈ Stc χ st m A → ∀ᶠ e' in 𝓝 e, TT Φ w e' ∈ ch.source → TT Φ w e' ∈ Stc χ st m A →
      ∀ i, ch (TT Φ w e') ⟨D i, mem_vs D i⟩ = f (vc cs e'.1) i) := fun A => by
    by_cases hzA : TT Φ w e ∈ Stc χ st m A
    · obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst (stc_fac hM χ hm2 hst hzA)
      obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
      let E : B → Cl := fun i => VIII11M.cl χ st m (x i) (y (x i))
      have hE : Function.Injective E := vert_inj hM χ hst hF hx
      have hEA : vs E = A := Finset.coe_injective ((vs_coe E).trans (vert_rng hM χ hst hF hx).symm)
      rw [← hEA] at hzA
      obtain ⟨H, k1, k2⟩ := fac_one hM χ hm2 hst hP e w hE hzA
      obtain ⟨T, hT⟩ := h2 _ hzA
      refine ⟨fun v i => ∑ j, (T (D i) (E j) : ℂ) * H v j, fun i => ?_, fun _ => ?_⟩
      · exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (k1.1 j).1
      · filter_upwards [k2] with e' h3 h4 h5 i
        rw [← hEA] at h5
        refine (hT _ h4 h5 _).trans ?_
        rw [vs_sum hE]
        exact Finset.sum_congr rfl fun j _ => by rw [h3 h5 j]
    · exact ⟨fun _ _ => 0, fun _ => analyticAt_const, fun h => absurd h hzA⟩
  choose f f1 f2 using hA
  have hT := TT_emb (cs := cs) Φ w
  have hTc : ContinuousAt (TT Φ w) e := hT.continuous.continuousAt
  have n1 : ∀ᶠ e' in 𝓝 e, TT Φ w e' ∈ ch.source := hTc.eventually (ch.open_source.mem_nhds h0)
  have n2 : ∀ᶠ e' in 𝓝 e, (∀ a, 0 ≤ (ch (TT Φ w e') a).re) → TT Φ w e' ∈ Stc χ st m (vs D) := hTc.eventually (star_pos hM χ hm2 hst hz h0 h1)
  have n3 : ∀ᶠ e' in 𝓝 e, ∀ A : Fs χ st m, TT Φ w e ∈ Stc χ st m A.1 → TT Φ w e' ∈ ch.source → TT Φ w e' ∈ Stc χ st m A.1 → ∀ i, ch (TT Φ w e') ⟨D i, mem_vs D i⟩ = f A.1 (vc cs e'.1) i := by
    rw [eventually_all]; intro A
    by_cases h : TT Φ w e ∈ Stc χ st m A.1
    · exact (f2 A.1 h).mono fun e' h3 _ => h3
    · exact Eventually.of_forall fun e' h3 => absurd h3 h
  have hr := rv_emb (cs := cs)
  have n4 : ∀ᶠ v in 𝓝 (vc cs e.1), ∃ e' : Reg cs, rv cs e' = v ∧ (TT Φ w e' ∈ ch.source ∧ ((∀ a, 0 ≤ (ch (TT Φ w e') a).re) → TT Φ w e' ∈ Stc χ st m (vs D)) ∧
      (∀ A : Fs χ st m, TT Φ w e ∈ Stc χ st m A.1 → TT Φ w e' ∈ ch.source → TT Φ w e' ∈ Stc χ st m A.1 → ∀ i, ch (TT Φ w e') ⟨D i, mem_vs D i⟩ = f A.1 (vc cs e'.1) i) ∧
      (TT Φ w e' ∈ Stc χ st m (vs D) → ∀ i, QU χ st m (vs D) (TT Φ w e') (D i) = G (vc cs e'.1) i)) := by
    filter_upwards [hr.isOpenMap.image_mem_nhds (n1.and (n2.and (n3.and g2)))] with v ⟨e', h, hv⟩ using ⟨e', hv, h⟩
  have n5 : ∀ᶠ v in 𝓝 (vc cs e.1), ∀ (A : Fs χ st m) i, AnalyticAt ℂ (fun v => f A.1 v i) v := by
    rw [eventually_all]; intro A; rw [eventually_all]; intro i
    exact (f1 A.1 i).eventually_analyticAt
  have n6 : ∀ᶠ v in 𝓝 (vc cs e.1), ∀ i, AnalyticAt ℂ (fun v => G v i) v := by
    rw [eventually_all]; intro i
    exact (g1.1 i).1.eventually_analyticAt
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 (n4.and (n5.and n6))
  have : Nonempty (Reg cs) := ⟨e⟩
  let κ : (B → ℂ) → Reg cs := Function.invFun (rv cs)
  have hκ : ∀ e' : Reg cs, κ (rv cs e') = e' := Function.leftInverse_invFun hr.injective
  let F : (B → ℂ) → B → ℂ := fun v i => ch (TT Φ w (κ v)) ⟨D i, mem_vs D i⟩
  have hF : ∀ e' : Reg cs, F (rv cs e') = fun i => ch (TT Φ w e') ⟨D i, mem_vs D i⟩ := fun e' => by show (fun i => ch (TT Φ w (κ (rv cs e'))) _) = _; rw [hκ]
  have Fc : ∀ i, ContinuousOn (fun v => F v i) (Metric.ball (vc cs e.1) r) := fun i v hv => by
    obtain ⟨⟨e', rfl, h3, -⟩, -⟩ := hball v hv
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hr.continuousAt_iff]
    have h4 : (fun v => F v i) ∘ rv cs = fun e' => ch (TT Φ w e') ⟨D i, mem_vs D i⟩ := funext fun e' => congrFun (hF e') i
    rw [h4]
    exact (continuous_apply _).continuousAt.comp ((ch.continuousAt h3).comp hT.continuous.continuousAt)
  let O : Set (B → ℂ) := Metric.ball (vc cs e.1) r ∩ (fun v i => (F v i).re) ⁻¹' {q | ∀ i, 0 < q i}
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage (continuousOn_pi.2 fun i => Complex.continuous_re.comp_continuousOn (Fc i)) Metric.isOpen_ball (by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i))
  have surj : ∀ a : vs D, ∃ i, a = ⟨D i, mem_vs D i⟩ := fun ⟨a, ha⟩ => by
    obtain ⟨i, rfl⟩ := vs_mem ha; exact ⟨i, rfl⟩
  have hOne : O.Nonempty := by
    have m1 : ∀ᶠ z in 𝓝 (TT Φ w e), ∃ e' : Reg cs, rv cs e' ∈ Metric.ball (vc cs e.1) r ∧ TT Φ w e' = z := by
      have : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ Metric.ball (vc cs e.1) r := hr.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
      filter_upwards [hT.isOpenMap.image_mem_nhds this] with z ⟨e', h, hz⟩ using ⟨e', h, hz⟩
    have m2 : ∀ᶠ q in 𝓝 (ch (TT Φ w e)), ∃ e' : Reg cs, rv cs e' ∈ Metric.ball (vc cs e.1) r ∧ ch (TT Φ w e') = q := by
      rw [← ch.map_nhds_eq h0, eventually_map]
      filter_upwards [m1] with z ⟨e', h, hz⟩ using ⟨e', h, by rw [hz]⟩
    have m3 : Tendsto (fun t : ℝ => fun a => ch (TT Φ w e) a + (t : ℂ)) (𝓝[>] 0) (𝓝 (ch (TT Φ w e))) := by
      have : Continuous fun t : ℝ => fun a => ch (TT Φ w e) a + (t : ℂ) := by fun_prop
      have h3 := this.tendsto 0
      simp only [Complex.ofReal_zero, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨e', h3, h4⟩, h5⟩ := ((m3.eventually m2).and self_mem_nhdsWithin).exists
    refine ⟨rv cs e', h3, fun i => ?_⟩
    show 0 < (F (rv cs e') i).re
    rw [hF, h4]
    show 0 < (ch (TT Φ w e) _ + (t : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re, h1 _ h0 hz]
    have h6 : 0 ≤ (QU χ st m (vs D) (TT Φ w e) (D i)).re := by
      obtain ⟨ε, hε⟩ := (flat2 hM χ hm2 hst).2.2.2.1 _ (stc_fac hM χ hm2 hst hz)
      have := (ε ⟨_, hz⟩).2 ⟨D i, mem_vs D i⟩
      rwa [hε] at this
    exact add_pos_of_nonneg_of_pos h6 h5
  have fin : ∀ i, ∀ v ∈ Metric.ball (vc cs e.1) r, F v i = G v i := fun i => by
    refine ENDA.glue_eq (ι := Fs χ st m) (O := O) Metric.isOpen_ball (convex_ball _ _) (Fc i) (f := fun A v => f A.1 v i) (fun A v hv => (hball v hv).2.1 A i) (fun v hv => (hball v hv).2.2 i) (fun v hv => ?_) hO Set.inter_subset_left hOne fun v hv => ?_
    · obtain ⟨⟨e', rfl, h3, -, h4, -⟩, -⟩ := hball v hv
      obtain ⟨⟨A, h5⟩, h6⟩ := hs _ h3
      refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst h5)⟩, ?_⟩
      rw [hF]
      exact h4 ⟨A, _⟩ (h6 A h5) h3 h5 i
    · obtain ⟨⟨e', rfl, h3, h4, -, h5⟩, -⟩ := hball v hv.1
      have h6 : ∀ i, 0 < (F (rv cs e') i).re := hv.2
      rw [hF] at h6 ⊢
      have h7 : TT Φ w e' ∈ Stc χ st m (vs D) := h4 fun a => by obtain ⟨j, rfl⟩ := surj a; exact (h6 j).le
      exact (h1 _ h3 h7 _).trans (h5 h7 i)
  have hrc : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ Metric.ball (vc cs e.1) r := hr.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
  filter_upwards [hrc, n1] with e' h3 h4
  refine ⟨h4, fun i => ?_⟩
  have := fin i _ h3
  rw [hF] at this
  exact this

end Key

end ENDN

end

end K1
