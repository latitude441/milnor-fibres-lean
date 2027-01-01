/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlanOddOfOne
public import Library.MilnorTools.FrameSymm

@[expose] public section

/-!
# The inverse of a period map has a germ at each fundamental weight

HAND PROOF. `Φ` is a period map on the regular part that agrees with the given belts, and `Θ` is a chart at a vertex place `v`.
1. Tools. `rr_clopen`: a convex open set without finitely many complex hyperplanes is connected (the function that is `0` on a clopen part and `1` on the rest is holomorphic off the hyperplanes, so it is `0` by the identity theorem `EXTENDM.hyp_id`). `loc_inv`: a holomorphic map with an invertible derivative has a local holomorphic inverse. `glr`: a continuous map that has at each point one of the values of finitely many holomorphic maps is holomorphic. `loc_id` is the identity theorem near one point.
2. `an_loc`: `Θ ∘ Φ` is holomorphic on the regular part. The open stars of the facets cover the space. On the star of one facet the flat coordinates of both maps are frames of solutions, so `Θ ∘ Φ` is a local inverse of one frame after another one, a holomorphic map. There are finitely many facets, so `glr` applies.
3. `near_ray`, `star_in`, `seed0`: near the ray of `v` there are points in the open star of a facet of the joint of `v`. There `Φ` and `Θ` are both read from the same belt, so `Θ ∘ Φ` is, near one point `e₀`, the action of one element `γ` of `W`.
4. `good_ray`: near the ray take a ball and remove the mirrors. By step 1 it is connected. The set where `Θ ∘ Φ = γ` near the point is open, closed (by `loc_id`) and not empty, so `Θ ∘ Φ = γ` there. So `γ⁻¹ Θ` is a local homeomorphism over the ray, mirrors included, that inverts `Φ`.
5. `good_weight`: the ray of `v = (t, j)` is `ζ^(mt) F_t ω_j`. `Φ` commutes with `ζ` and with `W`, so the germ moves to the fundamental weight `ω_j`.
6. `germ_ge_two`: each node `j` has a place with the time `0` or `1`, by its colour, so there is a germ at each fundamental weight.

FIDELITY. This is a support file and states no printed result. The belts, the vertex charts and the period map on the regular part are hypotheses of `germ_ge_two`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

open Topology Filter

open scoped ContDiff

namespace GERMM

section An

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {J : Type*} [Finite J]

/-- a convex open set without finitely many complex hyperplanes is connected: a subset that is not empty, open and closed in it is all of it -/
theorem rr_clopen (α : J → E →L[ℂ] ℂ) {N : Set E} (hN : IsOpen N) (hc : Convex ℝ N) {S : Set E} (hS : IsOpen S) (hSN : S ⊆ N ∩ EXTENDM.Rr α) (hne : S.Nonempty) (hcl : ∀ x ∈ N ∩ EXTENDM.Rr α, x ∈ closure S → x ∈ S) :
    ∀ x ∈ N ∩ EXTENDM.Rr α, x ∈ S := by
  classical
  intro x hx
  let q : E → ℂ := fun x => if x ∈ S then 0 else 1
  have hq : DifferentiableOn ℂ q (N ∩ EXTENDM.Rr α) := fun y hy => by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h : y ∈ S
    · have h1 : q =ᶠ[𝓝 y] fun _ => 0 := eventually_of_mem (hS.mem_nhds h) fun z hz => ite_eq_left hz
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq h1
    · have h1 : y ∉ closure S := fun h' => h (hcl y hy h')
      have h2 : q =ᶠ[𝓝 y] fun _ => 1 := eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds h1) fun z hz => ite_eq_right fun h => hz (subset_closure h)
      exact (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq h2
  have h := EXTENDM.hyp_id α hN hc hq hS (hne.mono fun y hy => ⟨hy, hSN hy⟩) (fun y hy => ite_eq_left hy.1) x hx
  by_contra h1
  exact one_ne_zero ((ite_eq_right h1).symm.trans h)

/-- a holomorphic map with an invertible derivative is a local coordinate system with a holomorphic inverse -/
theorem loc_inv {B : Type} [Fintype B] {g : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hg : AnalyticAt ℂ g z₀) (hi : (fderiv ℂ g z₀).IsInvertible) :
    ∃ H : OpenPartialHomeomorph (B → ℂ) (B → ℂ), z₀ ∈ H.source ∧ (∀ z, H z = g z) ∧ AnalyticAt ℂ H.symm (g z₀) := by
  obtain ⟨E, hE⟩ := hi
  have h1 : HasStrictFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) z₀ := by rw [hE]; exact hg.hasStrictFDerivAt
  let H := h1.toOpenPartialHomeomorph g
  have hH : ∀ z, H z = g z := fun z => rfl
  have hs : z₀ ∈ H.source := h1.mem_toOpenPartialHomeomorph_source
  have ht : g z₀ ∈ H.target := H.map_source hs
  have h2 : H.symm (g z₀) = z₀ := H.left_inv hs
  have h3 : ContDiffAt ℂ ω H.symm (g z₀) := H.contDiffAt_symm ht (f₀' := E) (by rw [h2]; exact h1.hasFDerivAt) (by rw [h2]; exact hg.contDiffAt)
  exact ⟨H, hs, hH, h3.analyticAt⟩

end An

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open CLMAXI (rv_emb ev_iff)

section Rg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "crv" => CLMAXI.rv

/-- **gluing**: a map from `V_ℂ^reg` to `ℂ^B`, continuous near `e`, that has at each point near `e` one of the values of finitely many holomorphic maps, is holomorphic near `e` -/
theorem glr {ι : Type*} [Finite ι] {e : Reg cs} {F : Reg cs → B → ℂ} (hF : ∀ᶠ e' in 𝓝 e, ContinuousAt F e') {f : ι → (B → ℂ) → B → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) (vc cs e.1))
    (h : ∀ᶠ e' in 𝓝 e, ∃ i, F e' = f i (vc cs e'.1)) : ∃ g : (B → ℂ) → B → ℂ, AnalyticAt ℂ g (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, F e' = g (vc cs e'.1) := by
  obtain ⟨r, hr, hb⟩ := ball_of (h.and hF)
  obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i => (hf i).eventually_analyticAt)
  set r2 := min r r1
  have hr2 : 0 < r2 := lt_min hr hr1
  have hre := rv_emb (cs := cs)
  have : Nonempty (Reg cs) := ⟨e⟩
  let κ : (B → ℂ) → Reg cs := Function.invFun (crv cs)
  have hκ : ∀ e' : Reg cs, κ (crv cs e') = e' := Function.leftInverse_invFun hre.injective
  have h2 : ∀ j, ∃ i, ∀ v ∈ Metric.ball (vc cs e.1) r2, F (κ v) j = f i v j := fun j => by
    refine glue_one (F := fun v => F (κ v) j) (f := fun i v => f i v j) Metric.isOpen_ball (convex_ball _ _) ⟨_, Metric.mem_ball_self hr2⟩ (fun v hv => ?_) (fun i v hv => ?_) fun v hv => ?_
    · obtain ⟨e', rfl, -, h3⟩ := hb v (Metric.ball_subset_ball (min_le_left _ _) hv)
      refine ContinuousAt.continuousWithinAt ?_
      rw [← hre.continuousAt_iff]
      have : (fun v => F (κ v) j) ∘ crv cs = fun e' => F e' j := by funext e'; show F (κ _) j = _; rw [hκ]
      rw [this]
      exact (continuous_apply j).continuousAt.comp h3
    · exact analyticAt_pi_iff.1 (hb1 v (Metric.ball_subset_ball (min_le_right _ _) hv) i) j
    · obtain ⟨e', rfl, ⟨i, h3⟩, -⟩ := hb v (Metric.ball_subset_ball (min_le_left _ _) hv)
      exact ⟨i, by show F (κ _) j = _; rw [hκ]; exact congrFun h3 j⟩
  choose k hk using h2
  refine ⟨fun v j => f (k j) v j, AnalyticAt.pi fun j => analyticAt_pi_iff.1 (hf (k j)) j, ?_⟩
  filter_upwards [hre.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2))] with e' he
  funext j
  have := hk j _ he
  rwa [hκ] at this

/-- **the identity theorem near one point** -/
theorem loc_id {e : Reg cs} {g₁ g₂ : (B → ℂ) → B → ℂ} (a1 : AnalyticAt ℂ g₁ (vc cs e.1)) (a2 : AnalyticAt ℂ g₂ (vc cs e.1)) (h : ∃ᶠ e1 in 𝓝 e, ∀ᶠ e' in 𝓝 e1, g₁ (vc cs e'.1) = g₂ (vc cs e'.1)) :
    ∀ᶠ e' in 𝓝 e, g₁ (vc cs e'.1) = g₂ (vc cs e'.1) := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (a1.eventually_analyticAt.and a2.eventually_analyticAt)
  have h6 : ∀ᶠ e' in 𝓝 e, crv cs e' ∈ Metric.ball (vc cs e.1) r := (rv_emb (cs := cs)).continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨e1, h1, h2⟩ := (h.and_eventually h6).exists
  have h9 : g₁ =ᶠ[𝓝 (crv cs e1)] g₂ := by
    have h10 := (rv_emb (cs := cs)).map_nhds_eq e1
    have h11 : ∀ᶠ z in map (crv cs) (𝓝 e1), g₁ z = g₂ z := h1
    rwa [h10] at h11
  have h12 : Set.EqOn g₁ g₂ (Metric.ball (vc cs e.1) r) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) (convex_ball _ _).isPreconnected h2 h9
  exact h6.mono fun e' h => h12 h

end Rg

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- a point with all `ψ_a > 0`, `a ∈ A`, is in `St(A)` -/
theorem star_in {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {z : V × V} (h : ∀ a ∈ A, 0 < psiV χ st m z a) : z ∈ Stc χ st m A := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A1, B1, h1⟩ := (MP hM χ hm2 hst).at_ex z
  have h2 : A ⊆ A1 := fun a ha => by_contra fun h3 => (h a ha).ne' (h1.2.1 a h3)
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have h3 : A = A1 := Finset.eq_of_subset_of_card_le h2 (by rw [(MP hM χ hm2 hst).cd hAF, (MP hM χ hm2 hst).cd ((MP hM χ hm2 hst).lkF h1.1).1])
  rw [Stc_eq hM χ hm2 hst]
  rw [← h3] at h1
  exact ⟨B1, h1⟩

include hM hst hm2 in
/-- the points `ρ_1(v) + ε ∑ ρ_1(a)`, `a ∈ A`, are in the open star of a facet `A` with the vertex `v` -/
theorem near_ray {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {v : Cl} (hv : v ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ a ∈ A, 0 < psiV χ st m (VIII11M.rv χ m false v + ε • ∑ b ∈ A, VIII11M.rv χ m false b) a := by
  classical
  have hm : 1 ≤ m := by omega
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have hl := (MP hM χ hm2 hst).self hAF
  obtain ⟨u1, -⟩ := (MP hM χ hm2 hst).uni hl (fun b => if b ∈ A then (if b = v then 1 + ε else ε) else 0) (fun _ => 0) (fun b => by split_ifs <;> positivity) (fun _ => le_rfl) (fun _ hb => ite_eq_right hb) (fun _ _ => rfl)
    (VIII11M.rv χ m false v + ε • ∑ b ∈ A, VIII11M.rv χ m false b) (by
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      rw [Finset.smul_sum]
      have h1 : ∀ b ∈ A, (if b ∈ A then (if b = v then 1 + ε else ε) else 0 : ℝ) • (MP hM χ hm2 hst).r1 b = (if b = v then VIII11M.rv χ m false v else 0) + ε • VIII11M.rv χ m false b := fun b hb => by
        rw [ite_eq_left hb]
        by_cases h : b = v
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; exact (add_smul (1 : ℝ) ε (VIII11M.rv χ m false b)).trans (congrArg (fun z : V × V => z + ε • VIII11M.rv χ m false b) (one_smul ℝ _))
        · rw [ite_eq_right h, ite_eq_right h, zero_add]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' A v, ite_eq_left hv])
  intro a ha
  have h2 := congrFun u1 a
  have h3 : psiV χ st m (VIII11M.rv χ m false v + ε • ∑ b ∈ A, VIII11M.rv χ m false b) a = if a = v then 1 + ε else ε := by
    refine Eq.trans h2 ?_
    exact ite_eq_left ha
  rw [h3]
  split_ifs <;> positivity

open ODDPLAN (VChart SeesBelts vray)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)}

variable {Φ : Reg cs ≃ₜ Reg cs}

theorem tv_TT (e : Reg cs) : toVC cs (TT Φ 1 e) = (Φ e).1 := by
  rw [TT_eq, rm_val]
  have : ∀ z : V × V, FUSSRAY.wL cs (1 : W) z = z := fun z => by
    rw [← wLH_apply]; show (tv cs).symm ((1 : W) • tv cs z) = z; rw [one_smul, Homeomorph.symm_apply_apply]
  rw [this]; exact (toVC cs).apply_symm_apply _

theorem ph_cont : Continuous fun e' : Reg cs => (Φ e').1 := continuous_subtype_val.comp Φ.continuous

theorem th_cont {e : Reg cs} (h : (Φ e).1 ∈ Θ.source) : ContinuousAt (fun e' : Reg cs => vc cs (Θ (Φ e').1)) e :=
  ContinuousAt.comp (g := fun z : VC cs => vc cs (Θ z)) (f := fun e' : Reg cs => (Φ e').1) (x := e) ((vcH cs).continuous.continuousAt.comp (Θ.continuousAt h)) ph_cont.continuousAt

include hM hst hm2 in
/-- **the vertex chart after the period map is holomorphic** -/
theorem an_loc (hP : EXTENDM.IsPerReg cs χ st m Φ) (hΘ : VChart cs χ st m R Hb v Θ) {e : Reg cs} (he : (Φ e).1 ∈ Θ.source) : ∃ g : (B → ℂ) → B → ℂ, AnalyticAt ℂ g (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, vc cs (Θ (Φ e').1) = g (vc cs e'.1) := by
  classical
  have hm : 1 ≤ m := by omega
  have hz := TT_off (cs := cs) Φ e
  have hreg : Θ (Φ e).1 ∈ Reg cs := (hΘ.reg _ he).2 (Φ e).2
  have hsrc : ∀ᶠ e' in 𝓝 e, (Φ e').1 ∈ Θ.source := ph_cont.continuousAt.eventually (Θ.open_source.mem_nhds he)
  have key : ∀ A : Finset Cl, ∃ h : (B → ℂ) → B → ℂ, AnalyticAt ℂ h (vc cs e.1) ∧ (TT Φ 1 e ∈ Stc χ st m A → ∀ᶠ e' in 𝓝 e, TT Φ 1 e' ∈ Stc χ st m A → vc cs (Θ (Φ e').1) = h (vc cs e'.1)) := fun A => by
    by_cases hA : TT Φ 1 e ∈ Stc χ st m A
    · obtain ⟨C, y, f, hF⟩ := VIII11M.fcs_ex hM χ hm hst (stc_fac hM χ hm2 hst hA)
      obtain ⟨x, hx⟩ := VIII11M.enu_ex hM χ hm hst hF.clu
      have fl : ∀ e', TT Φ 1 e' ∈ Stc χ st m A → HOLM.FlatCo cs χ st m C y A x (Φ e').1 fun i => QU χ st m A (TT Φ 1 e') (VIII11M.cl χ st m (x i) (y (x i))) := fun e' h => by
        have := ENDC.flatCo hM χ hm2 hst hF hx h
        rwa [tv_TT] at this
      obtain ⟨G, g1, g2⟩ := hP.2 e C y f A x hF hx ⟨_, fl e hA⟩
      obtain ⟨g, k1, -, k2⟩ := hΘ.flat _ he hreg C y f A x hF hx ⟨_, fl e hA⟩
      have aG : AnalyticAt ℂ G (vc cs e.1) := frame_an g2
      have ag : AnalyticAt ℂ g (vc cs (Θ (Φ e).1)) := AnalyticAt.pi fun i => (k1.1 i).1
      obtain ⟨H, h1, h2, h3⟩ := loc_inv ag k1.2
      have k3 : ∀ᶠ e' in 𝓝 e, ∀ w, HOLM.FlatCo cs χ st m C y A x (Φ e').1 w → w = g (vc cs (Θ (Φ e').1)) := ph_cont.continuousAt.eventually k2
      have e0 : g (vc cs (Θ (Φ e).1)) = G (vc cs e.1) := (k3.self_of_nhds _ (fl e hA)).symm.trans (g1.self_of_nhds _ (fl e hA))
      refine ⟨fun v => H.symm (G v), ?_, fun _ => ?_⟩
      · exact AnalyticAt.comp (g := H.symm) (f := G) (by rw [← e0]; exact h3) aG
      · have h4 : ∀ᶠ e' in 𝓝 e, vc cs (Θ (Φ e').1) ∈ H.source := (th_cont he).eventually (H.open_source.mem_nhds h1)
        filter_upwards [g1, k3, h4] with e' i1 i2 i3 i4
        rw [← i1 _ (fl e' i4), i2 _ (fl e' i4), ← h2, H.left_inv i3]
    · exact ⟨fun _ => 0, analyticAt_const, fun h => absurd h hA⟩
  choose h h1 h2 using key
  obtain ⟨A₀, hA₀⟩ := stc_ex hM χ hm2 hst (TT Φ 1 e)
  obtain ⟨T, hT, c, c0, c1, -⟩ := (flat4 hM χ hm2 hst hz).2 _ hA₀
  have n1 : ∀ᶠ e' in 𝓝 e, TT Φ 1 e' ∈ c.source := (TT_emb (cs := cs) Φ 1).continuous.continuousAt.eventually (c.open_source.mem_nhds c0)
  have n2 : ∀ᶠ e' in 𝓝 e, ∀ A : Fs χ st m, TT Φ 1 e ∈ Stc χ st m A.1 → TT Φ 1 e' ∈ Stc χ st m A.1 → vc cs (Θ (Φ e').1) = h A.1 (vc cs e'.1) := by
    rw [eventually_all]; intro A
    by_cases hA : TT Φ 1 e ∈ Stc χ st m A.1
    · exact (h2 A.1 hA).mono fun e' h _ => h
    · exact Eventually.of_forall fun e' h => absurd h hA
  refine glr (ι := Fs χ st m) (F := fun e' => vc cs (Θ (Φ e').1)) (hsrc.mono fun e' h => th_cont h) (f := fun A => h A.1) (fun A => h1 A.1) ?_
  filter_upwards [n1, n2] with e' i1 i2
  obtain ⟨⟨A, hA⟩, i3⟩ := c1 _ i1
  exact ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, i2 _ (i3 A hA) hA⟩

include hM hst hm2 in
/-- in the open star of the facet `[J_(t_v), 1]` the vertex chart after the period map is one element of `W`, near one point `e₀` with `Φ(e₀)` near the ray of `v` -/
theorem seed0 (hΘ : VChart cs χ st m R Hb v Θ) (hv : IsPl χ v) (hS : SeesBelts cs χ st m Hb Φ) {N : Set (VC cs)} (hN : IsOpen N) (hvN : vray cs χ st m v ∈ N) (hNs : N ⊆ Θ.source) :
    ∃ (e₀ : Reg cs) (γ : W), (Φ e₀).1 ∈ N ∧ ∀ᶠ e in 𝓝 e₀, Θ (Φ e).1 = γ • e.1 := by
  classical
  have hm : 1 ≤ m := by omega
  have hC := PERC.joint_cl hM χ hm hst v.1 ∅
  obtain ⟨y, f, hA', hf⟩ := fct_ex hM χ hm hst hC 1 v.1
  obtain ⟨A, hAA⟩ : ∃ A : Finset Cl, (A : Set Cl) = fac χ st m (PERC.Joint χ st m v.1 ∅) 1 v.1 := ⟨(A_fin hM χ hst hA').toFinset, Set.Finite.coe_toFinset _⟩
  rw [← hAA] at hA'
  obtain ⟨x, hx⟩ := VIII11M.enu_ex hM χ hm hst hC
  have hvC : v ∈ PERC.Joint χ st m v.1 ∅ := ⟨v, hv, Or.inr (Or.inl ⟨rfl, Set.notMem_empty _⟩), ODDEND.sl_rfl hM χ hst _⟩
  have hvW : v ∈ Wn χ m (PERC.Joint χ st m v.1 ∅) v.1 := (mem_Wn χ).2 ⟨hvC, le_rfl, by have := PERC.LL_ge hM χ hm; omega⟩
  have hyv : y v = lv χ v := by rw [hA'.el v.1 v hvW, hf, map_one]; rfl
  have hvA : VIII11M.cl χ st m v (lv χ v) ∈ A := Finset.mem_coe.1 ((hA'.vec _).2 ⟨v, hvC, by rw [hyv]⟩)
  have hAF : (A : Set Cl) ∈ Fcs χ st m := fct_mem χ hM hm hst hA'
  have hO : IsOpen {z : V × V | ∀ a ∈ A, 0 < psiV χ st m z a} := by
    have : {z : V × V | ∀ a ∈ A, 0 < psiV χ st m z a} = ⋂ a ∈ A, {z | 0 < psiV χ st m z a} := by ext z; simp
    rw [this]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const ((flat2 hM χ hm2 hst).2.1 a).1
  have one : ∀ e : Reg cs, (∀ a ∈ A, 0 < psiV χ st m (TT Φ 1 e) a) → (Φ e).1 ∈ Θ.source → ∃ g : W, g • e.1 = Θ (Φ e).1 := fun e h he => by
    have hreg : Θ (Φ e).1 ∈ Reg cs := (hΘ.reg _ he).2 (Φ e).2
    have h1 := ENDC.flatCo hM χ hm2 hst hA' hx (star_in hM χ hm2 hst hAF h)
    rw [tv_TT] at h1
    have h2 : ∀ i, 0 < (QU χ st m A (TT Φ 1 e) (VIII11M.cl χ st m (x i) (y (x i)))).re := fun i => by
      have h3 : VIII11M.cl χ st m (x i) (y (x i)) ∈ A := Finset.mem_coe.1 ((hA'.vec _).2 ⟨x i, hx.1 i, rfl⟩)
      have h4 : (QU χ st m A (TT Φ 1 e) (VIII11M.cl χ st m (x i) (y (x i)))).re = psiV χ st m (TT Φ 1 e) (VIII11M.cl χ st m (x i) (y (x i))) := by unfold QU; simp
      rw [h4]; exact h _ h3
    have h5 : TUBE.Lab χ st m (PERC.Joint χ st m v.1 ∅) fun a => QU χ st m A (TT Φ 1 e) (VIII11M.cl χ st m a (y a)) := fun a ha => by
      show QU χ st m A (TT Φ 1 e) _ = QU χ st m A (TT Φ 1 e) _
      congr 1
      have h6 := cl_sh hM χ hst (m := m) 1 a (y a)
      rw [mul_one] at h6
      rw [hA'.tw a ha]; exact h6
    have b1 := hΘ.belt v.1 (Or.inl rfl) y f A x hA' hx hyv _ he hreg _ h1 h2 _ h5 fun i => rfl
    have b2 := hS v.1 y f A x hA' hx e _ h1 h2 _ h5 fun i => rfl
    exact (oc_eq cs).1 (b1.symm.trans b2)
  have hTT := (TT_emb (cs := cs) Φ 1).continuous
  have hN' : IsOpen ((tv cs) ⁻¹' N) := hN.preimage (tv cs).continuous
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) + ε • ∑ b ∈ A, VIII11M.rv χ m false b ∈ (tv cs) ⁻¹' N := by
    have h2 : Continuous fun ε : ℝ => VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) + ε • ∑ b ∈ A, VIII11M.rv χ m false b := continuous_const.add (continuous_id.smul continuous_const)
    refine (h2.continuousAt.eventually (hN'.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) + (0 : ℝ) • ∑ b ∈ A, VIII11M.rv χ m false b ∈ (tv cs) ⁻¹' N
    rw [zero_smul, add_zero]; exact hvN
  obtain ⟨ε, h2, hε⟩ := (h1.and self_mem_nhdsWithin).exists
  have h3 := near_ray hM χ hm2 hst hAF hvA hε
  obtain ⟨e₀, h4⟩ := TT_surj (Φ := Φ) (off_int hM χ hm2 hst hAF h3)
  rw [← h4] at h2 h3
  have h5 : (Φ e₀).1 ∈ N := by rw [← tv_TT]; exact h2
  obtain ⟨γ, hγ⟩ := one e₀ h3 (hNs h5)
  refine ⟨e₀, γ, h5, ?_⟩
  have n1 : ∀ᶠ e in 𝓝 e₀, ∀ a ∈ A, 0 < psiV χ st m (TT Φ 1 e) a := hTT.continuousAt.eventually (hO.mem_nhds h3)
  have n2 : ∀ᶠ e in 𝓝 e₀, (Φ e).1 ∈ Θ.source := ph_cont.continuousAt.eventually (Θ.open_source.mem_nhds (hNs h5))
  have n3 : ∀ᶠ e in 𝓝 e₀, ∀ g : W, g ≠ γ → vc cs (g • e.1) ≠ vc cs (Θ (Φ e).1) := by
    rw [eventually_all]; intro g
    by_cases hg : g = γ
    · exact Eventually.of_forall fun e h => absurd hg h
    · have c1 : ContinuousAt (fun e : Reg cs => vc cs (g • e.1)) e₀ := ((vcH cs).continuous.comp ((cont_smul cs g).comp continuous_subtype_val)).continuousAt
      have h6 : vc cs (g • e₀.1) ≠ vc cs (Θ (Φ e₀).1) := fun h => hg (by
        have h7 : g • e₀.1 = γ • e₀.1 := (vc_inj cs h).trans hγ.symm
        have h8 : (γ⁻¹ * g) • e₀ = e₀ := Subtype.ext (by show (γ⁻¹ * g) • e₀.1 = e₀.1; rw [mul_smul, h7, inv_smul_smul])
        have h9 := CLMFD.reg_free cs h8
        rw [inv_mul_eq_one] at h9; exact h9.symm)
      exact ((c1.sub (th_cont (hNs h5))).eventually_ne (sub_ne_zero.2 h6)).mono fun e h _ => sub_ne_zero.1 h
  filter_upwards [n1, n2, n3] with e i1 i2 i3
  obtain ⟨g, hg⟩ := one e i1 i2
  by_cases h : g = γ
  · rw [← h, hg]
  · exact absurd (congrArg (vc cs) hg) (i3 g h)

include hM hst hm2 in
/-- near the ray of the place `v` the vertex chart after the period map is one element of `W`: the inverse of `Φ` has a germ at this ray, mirrors included -/
theorem good_ray (hP : EXTENDM.IsPerReg cs χ st m Φ) (hΘ : VChart cs χ st m R Hb v Θ) (hv : IsPl χ v) (hS : SeesBelts cs χ st m Hb Φ) : Good Φ (VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v))) := by
  classical
  have h0 : (vcH cs).symm ⁻¹' Θ.source ∈ 𝓝 (vc cs (vray cs χ st m v)) := by
    refine (Θ.open_source.preimage (vcH cs).symm.continuous).mem_nhds ?_
    show (vcH cs).symm (vcH cs (vray cs χ st m v)) ∈ Θ.source
    rw [Homeomorph.symm_apply_apply]; exact hΘ.src
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h0
  set N : Set (VC cs) := vcH cs ⁻¹' Metric.ball (vc cs (vray cs χ st m v)) r with hNdef
  have hN : IsOpen N := Metric.isOpen_ball.preimage (vcH cs).continuous
  have hvN : vray cs χ st m v ∈ N := Metric.mem_ball_self hr
  have hNs : N ⊆ Θ.source := fun z hz => by
    have h1 := hb hz
    have h2 : (vcH cs).symm (vcH cs z) ∈ Θ.source := h1
    rwa [Homeomorph.symm_apply_apply] at h2
  obtain ⟨e₀, γ, s1, s2⟩ := seed0 hM χ hm2 hst hΘ hv hS hN hvN hNs
  let j : Reg cs → B → ℂ := fun e => vc cs (Φ e).1
  have hj : IsOpenEmbedding j := (rv_emb (cs := cs)).comp Φ.isOpenEmbedding
  let S₀ : Set (Reg cs) := {e | (Φ e).1 ∈ N ∧ ∀ᶠ e' in 𝓝 e, Θ (Φ e').1 = γ • e'.1}
  have hS₀ : IsOpen S₀ := (hN.preimage ph_cont).inter isOpen_setOfPred_eventually_nhds
  have all : ∀ w ∈ Metric.ball (vc cs (vray cs χ st m v)) r ∩ Rr (al cs), w ∈ j '' S₀ := by
    refine rr_clopen (al cs) Metric.isOpen_ball (convex_ball _ _) (hj.isOpenMap _ hS₀) ?_ ⟨_, e₀, ⟨s1, s2⟩, rfl⟩ ?_
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨he.1, reg_Rr.2 ⟨Φ e, rfl⟩⟩
    · rintro w ⟨hw, hw'⟩ hcl
      obtain ⟨e1, rfl⟩ := reg_Rr.1 hw'
      obtain ⟨e, rfl⟩ := Φ.surjective e1
      refine ⟨e, ⟨hw, ?_⟩, rfl⟩
      have h1 : e ∈ closure S₀ := by
        rw [hj.isInducing.closure_eq_preimage_closure_image]; exact hcl
      obtain ⟨g, g1, g2⟩ := an_loc hM χ hm2 hst hP hΘ (hNs hw)
      have g3 : AnalyticAt ℂ (fun z => CLHREAL.wC cs γ z) (vc cs e.1) := (CLHREAL.wC cs γ).analyticAt _
      have h2 : ∃ᶠ e1 in 𝓝 e, ∀ᶠ e' in 𝓝 e1, g (vc cs e'.1) = CLHREAL.wC cs γ (vc cs e'.1) := by
        refine ((mem_closure_iff_frequently.1 h1).and_eventually g2.eventually_nhds).mono fun e1 h => ?_
        filter_upwards [h.1.2, h.2] with e' i1 i2
        rw [← i2, i1, CLHREAL.wC_vc]
      filter_upwards [g2, loc_id g1 g3 h2] with e' i1 i2
      exact vc_inj cs (by rw [i1, i2, CLHREAL.wC_vc])
  refine ⟨(tv cs).toOpenPartialHomeomorph.trans ((Θ.restrOpen N hN).trans (Homeomorph.smul γ⁻¹).toOpenPartialHomeomorph), ?_, fun e he => ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.preimage_univ, Set.inter_univ, Set.mem_preimage, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hΘ.src, hvN⟩
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.preimage_univ, Set.inter_univ, Set.mem_preimage, OpenPartialHomeomorph.restrOpen_source] at he
    have h1 : tv cs (TT Φ 1 e) = (Φ e).1 := tv_TT e
    rw [h1] at he
    obtain ⟨e', h2, h3⟩ := all (vc cs (Φ e).1) ⟨he.2, reg_Rr.2 ⟨Φ e, rfl⟩⟩
    obtain rfl := hj.injective h3
    show γ⁻¹ • Θ (tv cs (TT Φ 1 e')) = e'.1
    rw [h1, h2.2.self_of_nhds, inv_smul_smul]

include hM hst hm2 in
/-- from the ray of the place `v` to the fundamental weight of its node: `ζ^(-m t_v)`, then `F_(t_v)⁻¹ ∈ W` -/
theorem good_weight (hP : EXTENDM.IsPerReg cs χ st m Φ) (v : ℤ × B) (h : Good Φ (VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)))) : Good Φ (TWM.fundW M v.2, 0) := by
  have h4 : VIII11M.rv χ m false (VIII11M.cl χ st m v (lv χ v)) = ROTCM.rotL B (((m : ℤ) * v.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0)) := by
    have h3 := ((p114 χ hM hm2 hst).2.2.2.2.1 v (lv χ v)).1
    rw [h3]
    have h5 : ((lv χ v, 0) : V × V) = FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0) := by
      refine Prod.ext rfl ?_
      show (0 : V) = ρ cs (Fw χ v.1) 0
      rw [map_zero]
    rw [h5]
    congr 2
    push_cast; ring
  rw [h4] at h
  have h2 := h.tr (roH B ((-((m : ℤ) * v.1) : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (mvH cs (((-((m : ℤ) * v.1) : ℤ) : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))) (ex _) (ex_surj _) (fun _ => rfl) fun e => ze_pow hM χ hm2 hst hP _ e
  have h6 : roH B ((-((m : ℤ) * v.1) : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (ROTCM.rotL B (((m : ℤ) * v.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0))) = FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0) := by
    show ROTCM.rotL B _ (ROTCM.rotL B _ _) = _
    rw [← ROTCM.rotL_add, ← add_mul, ← Int.cast_add, neg_add_cancel, Int.cast_zero, zero_mul, rotL_zero]
  rw [h6] at h2
  have h7 := h2.tr (wLH cs (Fw χ v.1)⁻¹) (Homeomorph.smul (Fw χ v.1)⁻¹) (fun e => (Fw χ v.1)⁻¹ • e) (MulAction.surjective _) (fun _ => rfl) fun e => by rw [TT_W χ hP, wLH_apply]
  have h8 : wLH cs (Fw χ v.1)⁻¹ (FUSSRAY.wL cs (Fw χ v.1) (TWM.fundW M v.2, 0)) = (TWM.fundW M v.2, 0) := by
    rw [← wLH_apply]
    show (tv cs).symm ((Fw χ v.1)⁻¹ • tv cs ((tv cs).symm (Fw χ v.1 • tv cs (TWM.fundW M v.2, 0)))) = _
    rw [Homeomorph.apply_symm_apply, inv_smul_smul, Homeomorph.symm_apply_apply]
  rw [h8] at h7; exact h7

theorem germ_of_good {j : B} (h : Good Φ (TWM.fundW M j, 0)) : ∃ T : OpenPartialHomeomorph (VC cs) (VC cs), toVC cs (TWM.fundW M j, 0) ∈ T.source ∧ ∀ e : Reg cs, (Φ e).1 ∈ T.source → T (Φ e).1 = e.1 := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨(tv cs).symm.toOpenPartialHomeomorph.trans T, ?_, fun e he => ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_preimage]
    show (tv cs).symm (tv cs _) ∈ _
    rw [Homeomorph.symm_apply_apply]; exact h1
  · have h3 : (tv cs).symm (Φ e).1 = TT Φ 1 e := by rw [← tv_TT]; exact (tv cs).symm_apply_apply _
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_preimage] at he
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply]
    rw [h3] at he ⊢
    exact h2 e he

end Fan

end GERMM

namespace ODDPLAN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

/-- **GERM.** For each `m ≥ 2`, both parities. -/
theorem germ_ge_two : UNIT_GERM fun m => 2 ≤ m := by
  intro B W _ _ M _ _ cs hM hB χ m hm2 st hst R Hb hbelts hΘ Φ hP hS j
  have hP' : EXTENDM.IsPerReg cs χ st m Φ := ⟨hP.winv, fun e C y f A x hA hx hw => by
    obtain ⟨G, h1, h2, h3, h4⟩ := hP.per e C y f A x hA hx hw
    exact ⟨G, h1, h2, h3, h4⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, FUSSPL.IsPl χ (t, j) := by
    unfold FUSSPL.IsPl
    cases h : χ.colour j
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨Θ, hv⟩ := hΘ _ ht
  exact GERMM.germ_of_good (GERMM.good_weight hM χ hm2 hst hP' (t, j) (GERMM.good_ray hM χ hm2 hst hP' hv ht hS))

end ODDPLAN

end
