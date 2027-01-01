/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OffOfHalf
public import Library.MilnorTools.Place
public import Library.MilnorTools.PermOfHeart
public import Library.MilnorTools.FlatHomeo
public import Library.MilnorTools.CoordOfPer
public import Library.MilnorTools.HolFormm

@[expose] public section

/-!
# The flat charts after the period map are frames of solutions

HAND PROOF.
1. `line_an`, `glue_eq`. Let `f` be a continuous function on an open convex set. Suppose that at each point its value is a value of one of a finite number of holomorphic functions, and that `f` equals one of them, `g`, on an open part. Then `f = g` everywhere. On a complex line two of the functions agree identically or only at isolated points, so `f` is holomorphic off isolated points. These are removable, and the identity theorem applies.
2. `flatCo`. At a point of the star of a facet the values of the chart are the flat coordinates of the point.
3. `frame_lin`, `frame_loc`. A linear isomorphism carries frames to frames, and by the inverse function theorem a frame is a local coordinate system.
4. `tv`, `rm`, `orbHomeo` identify the two descriptions of the regular space and of its quotient by `W`.
5. `fac_one`. At a point `w Φ(e)` the coordinates of a labelled facet are a frame on the part that lies in the star. Use `w⁻¹` to move to the chamber.
6. `star_pos`. Near a point of the star, the star is the part where the real parts are `≥ 0`.
7. `key`. Near `e` the flat chart, read after the period map, is continuous. At each point it has one of a finite number of holomorphic values, one for each facet. On an open part it is the frame of step 5. By step 1 it is this frame everywhere near `e`.

The theorems `per_DQ` and `per_three` treat the level 1 with `STABFIN.headline`, and `st_ex` gives the involution of the nodes.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

open Topology Filter

open scoped Manifold ContDiff

namespace ENDN

open DN HEARTN FREEN SMCD

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `G` is a FRAME OF SOLUTIONS OF LEVEL `m` near `z₀`: each coordinate `G_i` is in `Sol_m(W)` near `z₀` (`SOLM.IsSolm`), the derivative of `G` at `z₀` is invertible, and the elements of `Sol_m(W)` near `z₀` are exactly the linear combinations of the `G_i`.
For `m = 1` it is `STABZ.IsFrame`. -/
def IsFramem (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (G : (B → ℂ) → B → ℂ) (z₀ : B → ℂ) : Prop :=
  (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) z₀) ∧ (fderiv ℂ G z₀).IsInvertible ∧ ∀ f, SOLM.IsSolm cs χ m f z₀ → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * G z i

variable [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {N : ℤ}

/-- the class map `Stab(D_N) → Stab(D_N)/Br` -/
noncomputable def cln (σ : StabN B N) : StabBrN B N := Quotient.mk'' σ

/-- the central charges `(Z(S_i))_i ∈ ℂ^B` of the simple objects of the standard heart -/
def ZcN (S : B → DQN B N) (σ : StabN B N) : B → ℂ := fun i => σ.Z (S i)

end Def

def UNIT_ENDI : Prop :=
  ∀ (m : ℕ) (N : ℤ), 1 ≤ m → N = m + 2 → ∀ (B W : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
    (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → VIII10C.IsOrient M →
    ((∃ S : B → DQN B N, Simples N B S) ∧ PathConnectedSpace (StabN B N) ∧ SimplyConnectedSpace (StabN B N)) ∧
    ((∀ (g : BrN B N) (σ : StabN B N), g • σ = σ → g = 1) ∧ IsQuotientCoveringMap (cln : StabN B N → StabBrN B N) (BrN B N)) ∧
    (Nonempty (StabBrN B N ≃ₜ Orb cs) ∧ ∀ Ξ : StabBrN B N ≃ₜ Orb cs, IsCoveringMap fun σ : StabN B N => Ξ (cln σ)) ∧
    (2 ≤ m → ∀ (χ : Bicolouring cs) (st : B → B), (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) → ∀ S : B → DQN B N, Simples N B S →
      (∃ a, CONFN.Family χ st m S a) ∧ ∀ a, CONFN.Family χ st m S a →
      ∃! Ξ : StabBrN B N ≃ₜ Orb cs, ∀ (σ : StabN B N) (Y : B → DQN B N), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) →
        (∃ z : Reg cs, HOMEON.IsPt χ st m (a Y) σ Y ((toVC cs).symm z.1)) ∧ ∀ z : Reg cs, HOMEON.IsPt χ st m (a Y) σ Y ((toVC cs).symm z.1) → Ξ (cln σ) = oc cs z ∧
          ∀ e, HOMEON.IsFlat χ st m ((toVC cs).symm z.1) (CONFN.vs (a Y)) e →
            ∀ᶠ τ in 𝓝 σ, ∃ z' : Reg cs, (toVC cs).symm z'.1 ∈ e.source ∧ Ξ (cln τ) = oc cs z' ∧ ∀ i, Complex.I * e ((toVC cs).symm z'.1) ⟨a Y i, HOMEON.mem_vs (a Y) i⟩ = τ.Z (Y i))

end ENDN

end

section

open Filter Topology Set

namespace ENDA

/-- on the line: a continuous function on a preconnected open set of `ℂ` that has at each point one of the values of finitely many analytic functions is analytic -/
theorem line_an {ι : Type*} [Finite ι] {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {F : ℂ → ℂ} (hF : ContinuousOn F U) {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (h : ∀ z ∈ U, ∃ i, F z = f i z) : AnalyticOnNhd ℂ F U := by
  classical
  have h1 : ∀ z ∈ U, ∀ i j, (∀ᶠ w in 𝓝[≠] z, f i w ≠ f j w) ∨ (∀ w ∈ U, f i w = f j w) := fun z hz i j => by
    rcases (hf i z hz).eventually_eq_or_eventually_ne (hf j z hz) with h2 | h2
    · exact Or.inr fun w hw => (hf i).eqOn_of_preconnected_of_eventuallyEq (hf j) hc hz h2 hw
    · exact Or.inl h2
  have h2 : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ F w := fun z hz => by
    have h3 : ∀ᶠ w in 𝓝[≠] z, ∀ i j, f i w ≠ f j w ∨ ∀ w ∈ U, f i w = f j w := by
      rw [eventually_all]; intro i
      rw [eventually_all]; intro j
      rcases h1 z hz i j with h4 | h4
      · exact h4.mono fun w hw => Or.inl hw
      · exact Eventually.of_forall fun w => Or.inr h4
    filter_upwards [h3, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw hwU
    obtain ⟨i, hi⟩ := h w hwU
    have h5 : ∀ᶠ v in 𝓝 w, F v = f i v := by
      have h6 : ∀ j, ∀ᶠ v in 𝓝 w, F v = f j v → F v = f i v := fun j => by
        rcases hw i j with h7 | h7
        · have h8 : ContinuousAt F w := hF.continuousAt (hU.mem_nhds hwU)
          have h9 : F w ≠ f j w := by rw [hi]; exact h7
          exact ((h8.sub (hf j w hwU).continuousAt).tendsto.eventually_ne (sub_ne_zero.2 h9)).mono fun v hv e => absurd (sub_eq_zero.2 e) hv
        · filter_upwards [hU.mem_nhds hwU] with v hv e
          rw [e, h7 v hv]
      filter_upwards [eventually_all.2 h6, hU.mem_nhds hwU] with v hv hvU
      obtain ⟨j, hj⟩ := h v hvU
      exact hv j hj
    exact ((hf i w hwU).differentiableAt).congr_of_eventuallyEq h5
  exact fun z hz => Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (h2 z hz) (hF.continuousAt (hU.mem_nhds hz))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **the gluing lemma**: `D` is open and convex, `F` is continuous on `D` and at each point of `D` it has one of the values of finitely many holomorphic functions; if `F = g` on a nonempty open part `O` of `D`, `g` holomorphic on `D`, then `F = g` on `D` -/
theorem glue_eq {ι : Type*} [Finite ι] {D O : Set E} (hD : IsOpen D) (hc : Convex ℝ D) {F g : E → ℂ} (hF : ContinuousOn F D) {f : ι → E → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) D) (hg : AnalyticOnNhd ℂ g D)
    (h : ∀ x ∈ D, ∃ i, F x = f i x) (hO : IsOpen O) (hOD : O ⊆ D) (hne : O.Nonempty) (hFg : ∀ x ∈ O, F x = g x) : ∀ x ∈ D, F x = g x := by
  intro x hx
  obtain ⟨p, hp⟩ := hne
  let l : ℂ → E := fun t => p + t • (x - p)
  have hl : Continuous l := by fun_prop
  have hla : ∀ t, AnalyticAt ℂ l t := fun t => by fun_prop
  have hU : IsOpen (l ⁻¹' D) := hD.preimage hl
  have hUc : Convex ℝ (l ⁻¹' D) := by
    intro s hs t ht a b ha hb hab
    have h1 : l (a • s + b • t) = a • l s + b • l t := by
      show p + (a • s + b • t) • (x - p) = a • (p + s • (x - p)) + b • (p + t • (x - p))
      have h2 : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
      rw [add_smul, smul_add, smul_add, smul_assoc, smul_assoc]
      nth_rw 1 [← h2]
      abel
    show l (a • s + b • t) ∈ D
    rw [h1]; exact hc hs ht ha hb hab
  have h0 : l 0 = p := by show p + (0 : ℂ) • (x - p) = p; rw [zero_smul, add_zero]
  have h1 : l 1 = x := by show p + (1 : ℂ) • (x - p) = x; rw [one_smul]; abel
  have a1 : AnalyticOnNhd ℂ (F ∘ l) (l ⁻¹' D) :=
    line_an hU hUc.isPreconnected (hF.comp hl.continuousOn fun t ht => ht) (f := fun i => f i ∘ l) (fun i t ht => (hf i (l t) ht).comp (hla t)) fun t ht => h (l t) ht
  have a2 : AnalyticOnNhd ℂ (g ∘ l) (l ⁻¹' D) := fun t ht => (hg (l t) ht).comp (hla t)
  have h3 : F ∘ l =ᶠ[𝓝 0] g ∘ l := by
    filter_upwards [(hO.preimage hl).mem_nhds (show l 0 ∈ O by rw [h0]; exact hp)] with t ht
    exact hFg (l t) ht
  have h4 := a1.eqOn_of_preconnected_of_eventuallyEq a2 hUc.isPreconnected (show l 0 ∈ D by rw [h0]; exact hOD hp) h3 (show l 1 ∈ D by rw [h1]; exact hx)
  simpa only [Function.comp, h1] using h4

end ENDA

end

section

open Filter Topology

namespace ENDC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOLM

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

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

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FLATCHARTS HOMEON

section Sol

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ}

theorem solm_zero (z₀ : B → ℂ) : SOLM.IsSolm cs χ m (fun _ => 0) z₀ := by
  refine ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => ?_, ?_⟩⟩
  · simp
  · simp

theorem solm_sum {I : Type} (s : Finset I) {f : I → (B → ℂ) → ℂ} {z₀ : B → ℂ} (h : ∀ i, SOLM.IsSolm cs χ m (f i) z₀) (c : I → ℂ) : SOLM.IsSolm cs χ m (fun z => ∑ i ∈ s, c i * f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using solm_zero cs χ z₀
  | insert a s ha ih =>
    have := (SOLM.isSol_lin cs χ m (h a) ih (c a) 1).1
    refine (congrArg (fun f => SOLM.IsSolm cs χ m f z₀) (funext fun z => ?_)).mp this
    rw [Finset.sum_insert ha]
    simp

/-- a linear isomorphism takes a frame of level `m` to a frame of level `m` (the text of `STABZ.frame_lin`) -/
theorem frame_lin {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (h : IsFramem cs χ m G z₀) (L : (B → ℂ) ≃L[ℂ] (B → ℂ)) : IsFramem cs χ m (fun z => L (G z)) z₀ := by
  obtain ⟨h1, ⟨N, h2⟩, h3⟩ := h
  refine ⟨fun i => ?_, ⟨N.trans L, ?_⟩, fun f hf => ?_⟩
  · have : (fun z => L (G z) i) = fun z => ∑ j, L (fun k => if j = k then 1 else 0) i * G z j := funext fun z => STABZ.lin_sum L.toLinearEquiv.toLinearMap (G z) i
    rw [this]
    exact solm_sum cs χ Finset.univ h1 _
  · have : fderiv ℂ (fun z => L (G z)) z₀ = (L : (B → ℂ) →L[ℂ] (B → ℂ)).comp (fderiv ℂ G z₀) := L.comp_fderiv (f := G)
    rw [this, ← h2]; rfl
  · obtain ⟨c, hc⟩ := h3 f hf
    refine ⟨fun j => ∑ i, c i * L.symm (fun k => if j = k then 1 else 0) i, ?_⟩
    filter_upwards [hc] with z hz
    rw [hz]
    have h4 : ∀ i, G z i = ∑ j, L.symm (fun k => if j = k then 1 else 0) i * L (G z) j := fun i => by
      have := STABZ.lin_sum L.symm.toLinearEquiv.toLinearMap (L (G z)) i
      exact (congrFun (L.symm_apply_apply (G z)) i).symm.trans this
    calc ∑ i, c i * G z i = ∑ i, ∑ j, c i * (L.symm (fun k => if j = k then 1 else 0) i * L (G z) j) := Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← h4 i]
      _ = ∑ j, ∑ i, c i * (L.symm (fun k => if j = k then 1 else 0) i * L (G z) j) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- the other direction for `m = 1`: a frame is a frame of level 1 -/
theorem frame_one (hM : IsIrreducible M) (G : (B → ℂ) → B → ℂ) (z₀ : B → ℂ) : IsFramem cs χ 1 G z₀ ↔ STABZ.IsFrame cs χ G z₀ := by
  have h := (SOLM.unitProof_SOLM B W M cs hM χ).1
  unfold IsFramem STABZ.IsFrame
  simp only [h]

end Sol

section Sp

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance] vtop vtop_grp vtop_smul vtop_t2

instance : IsTopologicalAddGroup (VC cs) := inferInstanceAs (IsTopologicalAddGroup ((B → ℝ) × (B → ℝ)))

instance : ContinuousSMul ℝ (VC cs) := inferInstanceAs (ContinuousSMul ℝ ((B → ℝ) × (B → ℝ)))

instance : T2Space (VC cs) := inferInstanceAs (T2Space ((B → ℝ) × (B → ℝ)))

instance : FiniteDimensional ℝ (VC cs) := inferInstanceAs (FiniteDimensional ℝ ((B → ℝ) × (B → ℝ)))

/-- `V × V` and `V_ℂ` are one space -/
noncomputable def tv (cs : CoxeterSystem M W) : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ VC cs where
  toEquiv := (toVC cs).toEquiv
  continuous_toFun := LinearMap.continuous_of_finiteDimensional (toVC cs).toLinearMap
  continuous_invFun := LinearMap.continuous_of_finiteDimensional (toVC cs).symm.toLinearMap

theorem tv_symm (e : VC cs) : (tv cs).symm e = (toVC cs).symm e := rfl

theorem tv_smul (g : W) (e : VC cs) : (toVC cs).symm (g • e) = FUSSRAY.wL cs g ((toVC cs).symm e) := by
  show (toVC cs).symm (toVC cs (CLSTAB.act cs g ((toVC cs).symm e))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- on no mirror = regular -/
theorem reg_mir (e : VC cs) : ¬ OnMir cs ((toVC cs).symm e) ↔ e ∈ Reg cs := by
  have h : ∀ t : W, (F16.CoxeterSystem.geometricRepresentation cs t ((toVC cs).symm e).1 = ((toVC cs).symm e).1 ∧ F16.CoxeterSystem.geometricRepresentation cs t ((toVC cs).symm e).2 = ((toVC cs).symm e).2) ↔ t • e = e := fun t => by
    rw [← (toVC cs).symm.injective.eq_iff, tv_smul]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  constructor
  · rintro hz t ⟨u, i, ht⟩ h2
    exact hz ⟨t, ⟨u, i, ht⟩, (h t).2 h2⟩
  · rintro he ⟨w, ⟨u, i, hw⟩, h2⟩
    exact he w ⟨u, i, hw⟩ ((h w).1 h2)

/-- `V_ℂ^reg` and `M°` are one space -/
noncomputable def rm (cs : CoxeterSystem M W) : Reg cs ≃ₜ Mo cs := ((tv cs).symm).subtype fun e => (reg_mir e).symm

theorem rm_val (e : Reg cs) : (rm cs e).1 = (toVC cs).symm e.1 := rfl

theorem rm_smul (g : W) (e : Reg cs) : (rm cs (g • e)).1 = FUSSRAY.wL cs g (rm cs e).1 := tv_smul g e.1

/-- an equivariant homeomorphism `V_ℂ^reg → V_ℂ^reg` gives one of `V_ℂ^reg/W` to `M°/W` -/
noncomputable def orbHomeo (Φ : Reg cs ≃ₜ Reg cs) (hΦ : ∀ (g : W) (e : Reg cs), Φ (g • e) = g • Φ e) : Orb cs ≃ₜ MoW cs where
  toEquiv := Quotient.congr (ra := MulAction.orbitRel W (Reg cs)) (rb := orbM cs) (Φ.trans (rm cs)).toEquiv fun e e' => by
    show (∃ g : W, g • e' = e) ↔ ∃ w : W, FUSSRAY.wL cs w (rm cs (Φ e)).1 = (rm cs (Φ e')).1
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [← rm_smul, ← hΦ, inv_smul_smul]⟩
    · rintro ⟨w, h⟩
      refine ⟨w⁻¹, ?_⟩
      rw [← rm_smul, ← hΦ] at h
      have := Φ.injective ((rm cs).injective (Subtype.ext h))
      rw [← this, inv_smul_smul]
  continuous_toFun := by
    refine (isQuotientMap_quotient_mk' (s := MulAction.orbitRel W (Reg cs))).continuous_iff.2 ?_
    exact (continuous_quotient_mk' (s := orbM cs)).comp (Φ.trans (rm cs)).continuous
  continuous_invFun := by
    refine (isQuotientMap_quotient_mk' (s := orbM cs)).continuous_iff.2 ?_
    exact (continuous_quotient_mk' (s := MulAction.orbitRel W (Reg cs))).comp (Φ.trans (rm cs)).symm.continuous

end Sp

end ENDN

end

section

open Topology Filter

namespace ENDN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN

open CLMAXI (rv rv_emb)

section Vs

variable {B : Type} [Fintype B]

theorem vs_coe (D : B → Set ((ℤ × B) × (B →₀ ℝ))) : (vs D : Set (Set ((ℤ × B) × (B →₀ ℝ)))) = Set.range D := by
  unfold vs; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem vs_mem {D : B → Set ((ℤ × B) × (B →₀ ℝ))} {a : Set ((ℤ × B) × (B →₀ ℝ))} (h : a ∈ vs D) : ∃ i, D i = a := by
  have := Finset.mem_coe.2 h; rwa [vs_coe] at this

theorem vs_sum {D : B → Set ((ℤ × B) × (B →₀ ℝ))} (hD : Function.Injective D) (F : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) : ∑ a ∈ vs D, F a = ∑ j, F (D j) := by
  unfold vs; exact Finset.sum_image fun a _ b _ h => hD h

end Vs

section Key

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the point of the fan of `e` after the period map `Φ` and the element `w` -/
noncomputable def TT (Φ : Reg cs ≃ₜ Reg cs) (w : W) (e : Reg cs) : V × V := (rm cs (w • Φ e)).1

theorem TT_eq (Φ : Reg cs ≃ₜ Reg cs) (w : W) (e : Reg cs) : TT Φ w e = FUSSRAY.wL cs w (rm cs (Φ e)).1 := rm_smul w (Φ e)

theorem TT_emb (Φ : Reg cs ≃ₜ Reg cs) (w : W) : IsOpenEmbedding (TT Φ w) := by
  have h1 : IsOpenEmbedding (Subtype.val : Reg cs → VC cs) := (isOpen_reg cs).isOpenEmbedding_subtypeVal
  exact (tv cs).symm.isOpenEmbedding.comp (h1.comp ((Homeomorph.smul w).isOpenEmbedding.comp Φ.isOpenEmbedding))

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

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

section

open Topology Filter

open scoped Manifold ContDiff

namespace ENDN

open DN HEARTN FREEN SMCD

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (rv rv_emb)

section Mfd

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem frame_an {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (h : IsFramem cs χ m G z₀) : AnalyticAt ℂ G z₀ := AnalyticAt.pi fun i => (h.1 i).1

/-- a frame is a local coordinate system -/
theorem frame_loc {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (h : IsFramem cs χ m G z₀) : ∃ H : OpenPartialHomeomorph (B → ℂ) (B → ℂ), z₀ ∈ H.source ∧ (∀ z, H z = G z) ∧ ContDiffAt ℂ ω H.symm (G z₀) := by
  have hG := frame_an h
  obtain ⟨-, ⟨E, hE⟩, -⟩ := h
  have h1 : HasStrictFDerivAt G (E : (B → ℂ) →L[ℂ] (B → ℂ)) z₀ := by rw [hE]; exact hG.hasStrictFDerivAt
  let H := h1.toOpenPartialHomeomorph G
  have hH : ∀ z, H z = G z := fun z => rfl
  have hs : z₀ ∈ H.source := h1.mem_toOpenPartialHomeomorph_source
  have ht : G z₀ ∈ H.target := H.map_source hs
  have h2 : H.symm (G z₀) = z₀ := H.left_inv hs
  exact ⟨H, hs, hH, H.contDiffAt_symm ht (f₀' := E) (by rw [h2]; exact h1.hasFDerivAt) (by rw [h2]; exact hG.contDiffAt)⟩

variable [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {N : ℤ} {S : B → DQN B N}

/-- the property (3) of the period map -/
def IsPerN (χ : Bicolouring cs) (m : ℕ) (S : B → DQN B N) (Ξ : StabBrN B N ≃ₜ Orb cs) : Prop :=
  ∀ (σ : StabN B N) (e : Reg cs), Ξ (cln σ) = oc cs e → ∃ G, IsFramem cs χ m G (vc cs e.1) ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cln p.1) = oc cs p.2 → ZcN S p.1 = G (vc cs p.2.1)

variable {Ξ : StabBrN B N ≃ₜ Orb cs} (hΞ : IsPerN χ m S Ξ)

end Mfd

end ENDN

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace ENDN

open CategoryTheory DN HEARTN FREEN SMCD

open VIII10C.CatStab (Cond Quo)

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Three

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- the property (3) for any dg algebra of the form of `DN.Dat` -/
def PerDat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : Dat B) : Prop :=
  ∀ S : B → VIII10C.DG.D t.h, (∀ i, t.simp i (S i)) → ∃ Ξ : Quo (C := VIII10C.DG.D t.h) (fun X => ∃ i, t.simp i X) ≃ₜ Orb cs,
    ∀ (σ : Cond (VIII10C.DG.D t.h)) (e : Reg cs), Ξ (Quotient.mk'' σ) = oc cs e → ∃ G, IsFramem cs χ 1 G (vc cs e.1) ∧
      ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (Quotient.mk'' p.1) = oc cs p.2 → (fun i => p.1.Z (S i)) = G (vc cs p.2.1)

theorem per_DQ (hM : F16.IsIrreducible M) (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hQ : VIII10C.IsOrient M) (χ : Bicolouring cs) (S : B → VIII10C.DG.DQ B) (hS : STABZ.IsSimples S) :
    ∃ Ξ : VIII10C.DG.StabBr B ≃ₜ Orb cs, ∀ (σ : VIII10C.DG.Stab B) (e : Reg cs), Ξ (STABZ.cl σ) = oc cs e → ∃ G, IsFramem cs χ 1 G (vc cs e.1) ∧
      ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (STABZ.cl p.1) = oc cs p.2 → STABZ.Zc S p.1 = G (vc cs p.2.1) := by
  have h1 : STABFIN.BR94Q B := (REDUC.nodes_all ⟨M, W, inferInstance, inferInstance, cs, hB, hQ⟩).br94q
  obtain ⟨c, -, -, Ξ, h⟩ := (STABFIN.headline B W M cs hM hB χ hQ h1).2 S hS
  let _ := c
  refine ⟨Ξ.toHomeomorph, fun σ e he => ?_⟩
  obtain ⟨G, g1, g2⟩ := h σ e he
  exact ⟨G, (frame_one cs χ hM G _).2 g1, g2⟩

theorem per_three (hM : F16.IsIrreducible M) (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hQ : VIII10C.IsOrient M) (χ : Bicolouring cs) {S : B → DQN B 3} (hS : Simples 3 B S) :
    ∃ Ξ : StabBrN B 3 ≃ₜ Orb cs, IsPerN χ 1 S Ξ := by
  have h : PerDat cs χ (⟨degN 3, dGN B 3, gamN B 3⟩ : Dat B) := (congrArg (PerDat cs χ) (dat3 B)).mpr (per_DQ hM hB hQ χ)
  exact h S hS

end Three

section Asm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem st_ex (hM : F16.IsIrreducible M) (χ : Bicolouring cs) : ∃ st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i) :=
  (FLATCHARTS.unitProof_FLATCH3 cs hM χ 2 le_rfl).1.exists

end Asm

end ENDN

end
