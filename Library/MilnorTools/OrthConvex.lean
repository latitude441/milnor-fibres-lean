/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PrSumRe
public import Library.MilnorTools.TubeOfFlat

@[expose] public section

/-!
# The edge basis on the closed chamber, and tools for its inverse

HAND PROOF.
1. `EB` is an edge basis in general form: flat pairs `(p_j, w_j)`, where `w_j` is the gradient of `p_j`, with `p_j(o_k) = δ_jk` at the edges `o_k` of the chamber. A flat pair whose gradient is zero at one point is zero (`flat_all`). So the gradients are independent at each point of the open chamber (`EB.indep`), and the derivative of `P = (p_j)` is invertible there (`EB.inv`).
2. `EB.sign`. By the theorem on one edge function, `p_j` is zero on the wall `j` and positive off this wall.
3. `EB.grow`, `EB.compact`. `P` is homogeneous of degree `κ > 0` and is not zero on the closed chamber off `0`. By compactness of the unit sphere `|P(x)| ≥ c |x|^κ` with `c > 0`. So the preimage of a compact set is compact.
4. `bij_proper`, `EB.open_bij`. On the open chamber `P` is a proper local homeomorphism to the open orthant. The chamber is connected and the orthant is simply connected, so `P` is a bijection.
5. `EB.onto`. The image of the closed chamber is closed and contains the open orthant, so it is the closed orthant.
6. `EB.inj`. Injectivity on the closed chamber is by induction on the rank. If `P(x) = P(y)` has a zero coordinate `j`, then both points are on the wall `j`, and the other functions restrict to an edge basis of this wall. If no coordinate is zero, use step 4.
7. `eb`, `PP_homeo`, `PP_symm`. The solutions of the group system with the values `δ_jk` at the edges are such an edge basis. So `P` is a homeomorphism of the closed chamber onto the closed orthant, and its inverse is analytic on the open orthant.
8. `glue_inv`, `inv_uniq`. Analytic local inverses along a continuous right inverse on a set `S` agree on small balls round the points of `S`. So they give one analytic right inverse near `S`. On a connected open set two right inverses that agree at one point are equal.
9. `sol_turn`, `QQ_tp`. By the Euler equation a solution at the point `e^(2it/(h+2)) x` is `e^(it)` times its value at `x`. So the turned chamber points go to the turned rays.
10. `oc_tube`, `sol_gC`, `frame_lift`, `near_lift`, `eq_near`, `uniq_cont`. The orbit map is injective on the tube over the chamber, because the chamber is a fundamental domain for the real parts. The solutions are invariant under `W`, so a frame moves between two lifts. Two maps to the orbit space with frames that agree near one point of a connected open set agree on this set.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLORTH

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLBOUND REDUCE

open FANCHAR (Lists)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

def IsEdgeBasis (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) : Prop :=
  (∀ j, BV cs χ (tube M) (p j)) ∧ ∀ i j, p j (cv (ω i)) = if i = j then 1 else 0

/-- The real map `P = (p_1, …, p_n)` on the closed chamber. -/
noncomputable def PP (p : B → (B → ℂ) → ℂ) (x : B → ℝ) : B → ℝ := fun j => (p j (re2c x)).re

/-- The factor of the node `j`: `1` for a black node (`true`) and `i` for a white node (`false`). -/
noncomputable def kc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (j : B) : ℂ := if χ.colour j = true then 1 else Complex.I

/-- The complex coordinates `Q_j = κ_j s_j p_j` on the tube `C + iV`, for positive scalings `s_j`. -/
noncomputable def QQ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s : B → ℝ) (p : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j => kc χ j * ((s j : ℂ) * p j z)

/-- The point with the arguments `t` (black) and `t + π/2` (white) and with the absolute values `r`: `w_j = e^(it) κ_j r_j`. -/
noncomputable def ray {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℝ) (r : B → ℝ) : B → ℂ := fun j => Complex.exp ((t : ℂ) * Complex.I) * (kc χ j * (r j : ℂ))

/-- The set of the points `w` with `arg w_j = t` for black `j` and `arg w_j = t + π/2` for white `j`, `t ∈ I`. -/
def Rays {cs : CoxeterSystem M W} (χ : Bicolouring cs) (I : Set ℝ) : Set (B → ℂ) := {w | ∃ t ∈ I, ∃ r : B → ℝ, (∀ j, 0 < r j) ∧ w = ray χ t r}

end Def

/-- **ORTH: the start value of the tube maps.** `W` finite irreducible, `h` its Coxeter number, `C` the open chamber, `ω_i` its edges, `H_j` the wall of the simple root `α_j`. -/
def UNIT_CLORTH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
  (Lists χ O ∧ ∀ (c' : B → B →₀ ℝ) (k : B), IsFlipAt χ O c' k → ∀ i, i ≠ k → Gm cs χ O c' i k = max 0 (-v0 χ k i) ∧ (χ.colour k = false → Gm cs χ O c' i k = 0)) ∧
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∃ p, IsEdgeBasis cs χ ω p) ∧ ∀ p, IsEdgeBasis cs χ ω p →
  ((∀ x ∈ cCh M, ∀ j, p j (re2c x) = ((PP p x j : ℝ) : ℂ)) ∧ (∀ x ∈ cCh M, ∀ t : ℝ, 0 < t → PP p (t • x) = t ^ (((χ.order : ℝ) + 2) / 2) • PP p x) ∧
    (∃ H : cCh M ≃ₜ {y : B → ℝ // ∀ j, 0 ≤ y j}, ∀ x, (H x).1 = PP p x.1) ∧
    (∀ I : Set B, PP p '' {x | x ∈ cCh M ∧ ∀ j, prR M (simpleRoot j) x = 0 ↔ j ∈ I} = {y | (∀ j, 0 ≤ y j) ∧ ∀ j, y j = 0 ↔ j ∈ I}) ∧
    ∃ ψ : (B → ℝ) → B → ℝ, AnalyticOnNhd ℝ (PP p) (oCh M) ∧ (∀ x ∈ oCh M, (fderiv ℝ (PP p) x).IsInvertible) ∧ AnalyticOnNhd ℝ ψ {y | ∀ j, 0 < y j} ∧
      (∀ x ∈ oCh M, (∀ j, 0 < PP p x j) ∧ ψ (PP p x) = x) ∧ ∀ y, (∀ j, 0 < y j) → ψ y ∈ oCh M ∧ PP p (ψ y) = y) ∧
  ∀ s : B → ℝ, (∀ j, 0 < s j) → ∃ (U : Set (B → ℂ)) (ψ : (B → ℂ) → B → ℂ) (Γ : (B → ℂ) → Orb cs),
    IsOpen U ∧ Rays χ (Set.Ioo (-Real.pi) Real.pi) ⊆ U ∧ AnalyticOnNhd ℂ ψ U ∧ (∀ w ∈ U, ψ w ∈ tube M ∧ QQ χ s p (ψ w) = w) ∧
    (∀ x ∈ oCh M, ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, ray χ t (fun j => s j * PP p x j) ∈ U ∧
      ψ (ray χ t (fun j => s j * PP p x j)) = Complex.exp (2 / ((χ.order : ℂ) + 2) * ((t : ℂ) * Complex.I)) • re2c x) ∧
    (∀ w ∈ U, ∃ e : Reg cs, vc cs e.1 = ψ w ∧ TFrame cs χ Γ w e (QQ χ s p)) ∧
    ContinuousOn Γ U ∧ (∀ w ∈ U, ∀ e, Γ w = oc cs e → ∃ g, TFrame cs χ Γ w e g) ∧ Set.InjOn Γ U ∧
    ∃ N : Set (B → ℂ), IsOpen N ∧ IsPreconnected N ∧ N ⊆ HP B ∩ U ∧ Rays χ (Set.Ioo 0 (Real.pi / 2)) ⊆ N ∧
      ∀ Γ' : (B → ℂ) → Orb cs, ContinuousOn Γ' N → (∀ w ∈ N, ∀ e, Γ' w = oc cs e → ∃ g, TFrame cs χ Γ' w e g) →
        (∃ w₀ ∈ N, ∃ e₀ : Reg cs, vc cs e₀.1 = ψ w₀ ∧ TFrame cs χ Γ' w₀ e₀ (QQ χ s p)) → Set.EqOn Γ' Γ N

end CLORTH

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLORTH

open OBEDGE.Abs

section Cover

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

/-- a proper local homeomorphism of a connected Hausdorff space to a simply connected space is one to one and onto -/
theorem bij_proper [T2Space E] [ConnectedSpace E] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hf : IsLocalHomeomorph f) (hp : IsProperMap f) : Function.Bijective f := by
  have hch : ∀ x, ∀ e ∈ f ⁻¹' {x}, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧ φ = f := fun x e _ => by
    obtain ⟨φ, h1, h2⟩ := hf e
    exact ⟨φ, h1, h2.symm⟩
  have hc : IsCoveringMap f := fun x => hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    ((hp.isCompact_preimage isCompact_singleton).finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl (hch x))) (hch x)
  constructor
  · intro a b hab
    obtain ⟨s, ⟨hsa, hs⟩, -⟩ := hc.existsUnique_continuousMap_lifts (⟨id, continuous_id⟩ : C(X, X)) (f a) a rfl
    have h1 : (s : X → E) ∘ f = id := hc.eq_of_comp_eq (s.continuous.comp hc.continuous) continuous_id (by funext e; exact congrFun hs (f e)) a hsa
    calc a = s (f a) := (congrFun h1 a).symm
      _ = s (f b) := congrArg s hab
      _ = b := congrFun h1 b
  · rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨hp.isClosedMap.isClosed_range, hf.isOpenMap.isOpen_range⟩ (Set.range_nonempty f)

end Cover

section EBdef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

/-- an edge basis of flat pairs -/
structure EB (a o : J → E) (b : ι → E) (μ κ : ℝ) (p : J → E → ℝ) (w : J → E → E) : Prop where
  flat : ∀ j, Flat a b μ κ (p j) (w j)
  val : ∀ j k, p j (o k) = if k = j then 1 else 0

/-- the map with the coordinates `p_j` -/
def fm (p : J → E → ℝ) (x : E) : J → ℝ := fun j => p j x

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ}

theorem flat_zero : Flat a b μ κ (fun _ => 0) (fun _ => 0) where
  cont := continuousOn_const
  grad x _ := by rw [map_zero]; exact hasFDerivAt_const _ _
  sys x _ := by
    have : Om b μ x 0 = 0 := by simp [Om]
    rw [this]; exact hasFDerivAt_const _ _
  euler x _ := by simp

theorem flat_sum {p : J → E → ℝ} {w : J → E → E} (H : ∀ j, Flat a b μ κ (p j) (w j)) (c : J → ℝ) (s : Finset J) :
    Flat a b μ κ (fun x => ∑ j ∈ s, c j * p j x) (fun x => ∑ j ∈ s, c j • w j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using flat_zero
  | insert j s hj ih =>
    have := (H j).comb ih (c j) 1
    simpa only [Finset.sum_insert hj, one_mul, one_smul] using this

/-- a flat pair with `w z = 0` at one point has `p = 0` on the closed chamber -/
theorem flat_all (F : Fr a o b T) {p : E → ℝ} {w : E → E} (H : Flat a b μ κ p w) (hμ : 0 ≤ μ) (hκ : 0 < κ) {z : E} (hz : z ∈ Ch a) (h0 : w z = 0) : ∀ x ∈ Cl a, p x = 0 := by
  have h3 : ∀ x ∈ Ch a, p x = 0 := fun x hx => by
    have h4 := H.euler x hx
    rw [H.zero F hμ hz h0 hx, inner_zero_left] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hκ.ne'
  intro x hx
  have h4 : Set.EqOn p (fun _ => 0) (closure (Ch a)) := Set.EqOn.of_subset_closure (s := Ch a) (fun x hx => h3 x hx) (by rw [F.closure_Ch]; exact H.cont) continuousOn_const subset_closure le_rfl
  exact h4 (by rw [F.closure_Ch]; exact hx)

variable {p : J → E → ℝ} {w : J → E → E}

/-- the gradients of the edge basis are independent at each point of the open chamber -/
theorem EB.indep (F : Fr a o b T) (H : EB a o b μ κ p w) (hμ : 0 ≤ μ) (hκ : 0 < κ) {z : E} (hz : z ∈ Ch a) {c : J → ℝ} (h : ∑ j, c j • w j z = 0) : c = 0 := by
  funext k
  have h1 := flat_all F (flat_sum H.flat c Finset.univ) hμ hκ hz h (o k) (F.edge_mem k)
  simpa [H.val] using h1

/-- the coordinates of the chamber -/
noncomputable def crd (F : Fr a o b T) : E ≃ₗ[ℝ] (J → ℝ) where
  toFun x j := ⟪a j, x⟫
  invFun y := ∑ j, y j • o j
  map_add' x y := by funext j; exact inner_add_right _ _ _
  map_smul' c x := by funext j; exact inner_smul_right _ _ _
  left_inv x := F.exp x
  right_inv y := by
    funext j
    show ⟪a j, ∑ k, y k • o k⟫ = y j
    rw [inner_sum, Finset.sum_eq_single j (fun k _ h => by rw [inner_smul_right, F.dual j k (Ne.symm h), mul_zero]) (fun h => absurd (Finset.mem_univ j) h), inner_smul_right, F.one, mul_one]

/-- the derivative of `P` -/
noncomputable def dfm (w : J → E → E) (z : E) : E →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j => innerSL ℝ (w j z)

theorem EB.deriv (H : EB a o b μ κ p w) {z : E} (hz : z ∈ Ch a) : HasFDerivAt (fm p) (dfm w z) z := hasFDerivAt_pi.2 fun j => (H.flat j).grad z hz

theorem EB.inv [FiniteDimensional ℝ E] (F : Fr a o b T) (H : EB a o b μ κ p w) (hμ : 0 ≤ μ) (hκ : 0 < κ) {z : E} (hz : z ∈ Ch a) : ∃ e : E ≃L[ℝ] (J → ℝ), (e : E →L[ℝ] (J → ℝ)) = dfm w z := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (J → ℝ) := (crd F).finrank_eq
  have h1 : Function.Surjective (dfm w z).toLinearMap := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h2 : (fun j => g (Pi.single j 1)) = 0 := by
      refine H.indep F hμ hκ hz (ext_inner_right ℝ fun ξ => ?_)
      have h3 : g (dfm w z ξ) = 0 := hg ⟨ξ, rfl⟩
      rw [sum_inner, inner_zero_left, ← h3]
      conv_rhs => rw [← Finset.univ_sum_single (dfm w z ξ)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 : (Pi.single j (dfm w z ξ j) : J → ℝ) = (dfm w z ξ j) • Pi.single j 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h4, map_smul, real_inner_smul_left, smul_eq_mul, mul_comm]; rfl
    refine hg0 (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
    exact congrFun h2 j
  have h2 : Function.Injective (dfm w z).toLinearMap := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 h1
  exact ⟨(LinearEquiv.ofBijective (dfm w z).toLinearMap ⟨h2, h1⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

theorem EB.strict (H : EB a o b μ κ p w) {z : E} (hz : z ∈ Ch a) : HasStrictFDerivAt (fm p) (dfm w z) z := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (f' := dfm w) (by filter_upwards [isOpen_Ch.mem_nhds hz] with y hy using H.deriv hy) ?_
  have h1 : Continuous fun v : J → E => (ContinuousLinearMap.pi fun j => innerSL ℝ (v j) : E →L[ℝ] (J → ℝ)) := by
    have : (fun v : J → E => (ContinuousLinearMap.pi fun j => innerSL ℝ (v j) : E →L[ℝ] (J → ℝ))) =
        fun v => ∑ j, (ContinuousLinearMap.single ℝ (fun _ : J => ℝ) j).comp (innerSL ℝ (v j)) := by
      funext v
      refine ContinuousLinearMap.ext fun ξ => funext fun k => ?_
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    fun_prop
  exact h1.continuousAt.comp (continuousAt_pi.2 fun j => ((H.flat j).sys z hz).continuousAt)

theorem EB.cont (H : EB a o b μ κ p w) : ContinuousOn (fm p) (Cl a) := continuousOn_pi.2 fun j => (H.flat j).cont

/-- homogeneity on the closed chamber -/
theorem flat_hom (F : Fr a o b T) {p : E → ℝ} {w : E → E} (H : Flat a b μ κ p w) (hκ : κ = 1 + μ * T) (h0 : κ ≠ 0) {x : E} (hx : x ∈ Cl a) {t : ℝ} (ht : 0 < t) : p (t • x) = t ^ κ * p x := by
  have h1 : Set.EqOn (fun x => p (t • x)) (fun x => t ^ κ * p x) (Ch a) := fun x hx => by
    have := H.p_exp F hκ h0 hx (Real.log t)
    rw [Real.exp_log ht] at this
    show p (t • x) = _
    rw [this, Real.rpow_def_of_pos ht, mul_comm κ]
  have h2 : Set.EqOn (fun x => p (t • x)) (fun x => t ^ κ * p x) (closure (Ch a)) := h1.of_subset_closure
    (by rw [F.closure_Ch]; exact H.cont.comp (continuous_const_smul t).continuousOn fun x hx => smul_mem_Cl ht.le hx) (by rw [F.closure_Ch]; exact continuousOn_const.mul H.cont) subset_closure le_rfl
  exact h2 (by rw [F.closure_Ch]; exact hx)

end EBdef

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : J → E → ℝ} {w : J → E → E}

variable (hμ : 0 < μ) (hκ : κ = 1 + μ * T) (hκ0 : 0 < κ) (hT : 2 ≤ Fintype.card J → 1 < μ * T) (F : Fr a o b T) (H : EB a o b μ κ p w)

include hμ hκ hκ0 hT F H

/-- `p_j(x) = 0` on the wall `j` only, `p_j ≥ 0` -/
theorem EB.sign (j : J) {x : E} (hx : x ∈ Cl a) : 0 ≤ p j x ∧ (p j x = 0 ↔ ⟪a j, x⟫ = 0) := by
  obtain ⟨h1, h2, -⟩ := edge_three hμ hκ hκ0 hT F (H.flat j) (j := j) (by rw [H.val, ite_eq_left rfl]) (fun k hk => by rw [H.val, ite_eq_right hk])
  by_cases h : ⟪a j, x⟫ = 0
  · have := h1 x hx h
    exact ⟨this.ge, fun _ => h, fun _ => this⟩
  · have := h2 x hx h
    exact ⟨this.le, fun h' => absurd h' this.ne', fun h' => absurd h' h⟩

theorem EB.pos {x : E} (hx : x ∈ Ch a) (j : J) : 0 < p j x :=
  lt_of_le_of_ne (H.sign hμ hκ hκ0 hT F j (Ch_sub hx)).1 fun h => (hx j).ne' ((H.sign hμ hκ hκ0 hT F j (Ch_sub hx)).2.1 h.symm)

theorem EB.pos' {x : E} (hx : x ∈ Cl a) (h : ∀ j, 0 < p j x) : x ∈ Ch a := fun j =>
  lt_of_le_of_ne (hx j) fun h0 => (h j).ne' ((H.sign hμ hκ hκ0 hT F j hx).2.2 h0.symm)

theorem EB.zero {x : E} (hx : x ∈ Cl a) (h : fm p x = 0) : x = 0 := by
  rw [← F.exp x]
  exact Finset.sum_eq_zero fun j _ => by rw [(H.sign hμ hκ hκ0 hT F j hx).2.1 (congrFun h j), zero_smul]

/-- `P` grows like `|x|^κ` -/
theorem EB.grow : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Cl a, c * ‖x‖ ^ κ ≤ ‖fm p x‖ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hS : IsCompact (Metric.sphere (0 : E) 1 ∩ Cl a) := (isCompact_sphere _ _).inter_right isClosed_Cl
  have hu : ∀ x ∈ Cl a, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 ∩ Cl a ∧ fm p x = ‖x‖ ^ κ • fm p (‖x‖⁻¹ • x) := fun x hx h0 => by
    have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
    have h1 : ‖x‖⁻¹ • x ∈ Cl a := smul_mem_Cl (inv_nonneg.2 hn.le) hx
    refine ⟨⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], h1⟩, funext fun j => ?_⟩
    have h2 := flat_hom F (H.flat j) hκ hκ0.ne' h1 hn
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h2
    exact h2
  by_cases hne : (Metric.sphere (0 : E) 1 ∩ Cl a).Nonempty
  · obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne ((H.cont.mono Set.inter_subset_right).norm)
    have hz0 : 0 < ‖fm p z‖ := norm_pos_iff.2 fun h => by
      have h1 := H.zero hμ hκ hκ0 hT F hz.2 h
      have h2 := mem_sphere_zero_iff_norm.1 hz.1
      rw [h1, norm_zero] at h2; exact zero_ne_one h2
    refine ⟨‖fm p z‖, hz0, fun x hx => ?_⟩
    by_cases h0 : x = 0
    · rw [h0, norm_zero, Real.zero_rpow hκ0.ne', mul_zero]; exact norm_nonneg _
    · obtain ⟨h1, h2⟩ := hu x hx h0
      rw [h2, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) κ), mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin h1) (Real.rpow_nonneg (norm_nonneg x) κ)
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases h0 : x = 0
    · rw [h0, norm_zero, Real.zero_rpow hκ0.ne', mul_zero]; exact norm_nonneg _
    · exact absurd ⟨_, (hu x hx h0).1⟩ hne

/-- the preimages of compact sets are compact -/
theorem EB.compact {K : Set (J → ℝ)} (hK : IsCompact K) : IsCompact (Cl a ∩ fm p ⁻¹' K) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨c, hc, hg⟩ := H.grow hμ hκ hκ0 hT F
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (H.cont.preimage_isClosed_of_isClosed isClosed_Cl hK.isClosed) ?_
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := (max R 0 / c) ^ κ⁻¹)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have h1 : c * ‖x‖ ^ κ ≤ max R 0 := (hg x hx.1).trans ((hR _ hx.2).trans (le_max_left _ _))
  have h2 : ‖x‖ ^ κ ≤ max R 0 / c := by rw [le_div_iff₀ hc, mul_comm]; exact h1
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg x) κ) h2 (inv_nonneg.2 hκ0.le)
  rwa [← Real.rpow_mul (norm_nonneg x), mul_inv_cancel₀ hκ0.ne', Real.rpow_one] at h3

omit hμ hκ hκ0 hT F H [FiniteDimensional ℝ E] [DecidableEq J] in
theorem orth_open : IsOpen {y : J → ℝ | ∀ j, 0 < y j} := by
  have : {y : J → ℝ | ∀ j, 0 < y j} = ⋂ j, {y | 0 < y j} := by ext; simp
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

/-- **the open chamber**: `P` is one to one and onto the open orthant -/
theorem EB.open_bij : Set.BijOn (fm p) (Ch a) {y | ∀ j, 0 < y j} := by
  let X := Ch a
  let Y : Set (J → ℝ) := {y | ∀ j, 0 < y j}
  have hm : Set.MapsTo (fm p) X Y := fun x hx => H.pos hμ hκ hκ0 hT F hx
  let f : X → Y := hm.restrict
  have hfc : Continuous f := ((H.cont.mono Ch_sub).domRestrict).subtype_mk _
  have hYc : Convex ℝ Y := by
    intro x hx y hy s t hs ht hst j
    have h1 := hx j
    have h2 := hy j
    show 0 < s * x j + t * y j
    rcases hs.eq_or_lt with h | h
    · subst h; rw [zero_add] at hst; subst hst; simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg ht h2.le)
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 ((convex_Ch (a := a)).isConnected ⟨_, F.ctr_mem⟩)
  have : ContractibleSpace Y := hYc.contractibleSpace ⟨fun _ => 1, fun _ => one_pos⟩
  have : LocallyPathConnectedSpace Y := orth_open.locallyPathConnectedSpace
  have : LocallyCompactSpace Y := orth_open.locallyCompactSpace
  have hl : IsLocalHomeomorph f := by
    refine IsLocalHomeomorph.of_comp (g := (Subtype.val : Y → J → ℝ)) ?_ orth_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph hfc
    have h1 : IsLocalHomeomorphOn (fm p) X := by
      refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
      obtain ⟨e, he⟩ := H.inv F hμ.le hκ0 hx
      have h2 : HasStrictFDerivAt (fm p) (e : E →L[ℝ] (J → ℝ)) x := by rw [he]; exact H.strict hx
      exact ⟨h2.toOpenPartialHomeomorph _, h2.mem_toOpenPartialHomeomorph_source, fun y _ => rfl⟩
    have h3 : IsLocalHomeomorph (Subtype.val : X → E) := isOpen_Ch.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h3 ⊢
    exact h1.comp h3 fun x _ => x.2
  have hpr : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun {K} hK => ?_⟩
    have h1 := H.compact hμ hκ hκ0 hT F (hK.image continuous_subtype_val)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have h2 : Subtype.val '' (f ⁻¹' K) = Cl a ∩ fm p ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Ch_sub x.2, f x, hx, rfl⟩
      · rintro ⟨hx, y, hy, hyx⟩
        have h3 : x ∈ Ch a := H.pos' hμ hκ hκ0 hT F hx fun j => by have := y.2 j; rw [hyx] at this; exact this
        refine ⟨⟨x, h3⟩, ?_, rfl⟩
        have : f ⟨x, h3⟩ = y := Subtype.ext hyx.symm
        rw [Set.mem_preimage, this]; exact hy
    rw [h2]; exact h1
  obtain ⟨h1, h2⟩ := bij_proper hl hpr
  refine ⟨hm, fun x hx y hy h => congrArg Subtype.val (@h1 ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext h)), fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := h2 ⟨y, hy⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- **onto**: the image of the closed chamber is the closed orthant -/
theorem EB.onto : fm p '' Cl a = {y | ∀ j, 0 ≤ y j} := by
  refine Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩ j; exact (H.sign hμ hκ hκ0 hT F j hx).1) fun y hy => ?_
  have h1 : IsClosed (fm p '' (Cl a ∩ fm p ⁻¹' Metric.closedBall y 1)) := ((H.compact hμ hκ hκ0 hT F (isCompact_closedBall y 1)).image_of_continuousOn (H.cont.mono Set.inter_subset_left)).isClosed
  have h2 : Tendsto (fun t : ℝ => y + t • (fun _ => 1 : J → ℝ)) (𝓝[>] 0) (𝓝 y) := by
    have h3 : Continuous fun t : ℝ => y + t • (fun _ => 1 : J → ℝ) := by fun_prop
    have h4 := h3.tendsto 0
    rw [zero_smul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h5 : y ∈ fm p '' (Cl a ∩ fm p ⁻¹' Metric.closedBall y 1) := by
    refine h1.mem_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin, h2 (Metric.closedBall_mem_nhds y one_pos)] with t ht h6
    obtain ⟨x, hx, h7⟩ := (H.open_bij hμ hκ hκ0 hT F).surjOn (a := y + t • (fun _ => 1 : J → ℝ)) (fun j => by
      show 0 < y j + t * 1
      have h8 : (0 : ℝ) < t := ht
      have h9 := hy j
      linarith)
    exact ⟨x, ⟨Ch_sub hx, by rw [Set.mem_preimage, h7]; exact h6⟩, h7⟩
  obtain ⟨x, hx, h6⟩ := h5
  exact ⟨x, hx.1, h6⟩

end Main

/-- **one to one on the closed chamber**, by induction on the rank: a common zero coordinate puts both points on one wall, and the restriction to this wall is an edge basis of the wall -/
theorem EB.inj {ι : Type} [Fintype ι] {T μ κ : ℝ} (hμ : 0 < μ) (hκ : κ = 1 + μ * T) (hκ0 : 0 < κ) : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : Type) [Fintype J] [DecidableEq J] (a o : J → E) (b : ι → E) (p : J → E → ℝ) (w : J → E → E), Fintype.card J = n → Fr a o b T → EB a o b μ κ p w → (2 ≤ n → 1 < μ * T) → Set.InjOn (fm p) (Cl a) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ J _ _ a o b p w hn F H _ x _ y _ _
    have : IsEmpty J := Fintype.card_eq_zero_iff.1 hn
    rw [← F.exp x, ← F.exp y]; simp
  | succ n ih =>
    intro E _ _ _ J _ _ a o b p w hn F H hT x hx y hy hxy
    have hT' : 2 ≤ Fintype.card J → 1 < μ * T := by rw [hn]; exact hT
    by_cases h : ∃ j, ⟪a j, x⟫ = 0
    · obtain ⟨j, hj⟩ := h
      have hj' : ⟪a j, y⟫ = 0 := by
        rw [← (H.sign hμ hκ hκ0 hT' F j hy).2, ← (H.sign hμ hκ hκ0 hT' F j hx).2.2 hj]; exact (congrFun hxy j).symm
      choose w' hw' using fun k => (H.flat k).facet F hμ j
      have hc : Fintype.card {k // k ≠ j} = n := by rw [Fintype.card_subtype_compl, hn, Fintype.card_unique]; omega
      have h1 := ih (Kf (a j)) {k // k ≠ j} _ _ _ (fun k y => p k (y : E)) (fun k => w' k) hc (F.facet j)
        ⟨fun k => hw' k, fun k l => by
          show p k (o l) = _
          rw [H.val]; simp only [Subtype.ext_iff]⟩ (fun h => hT (by omega))
      have h2 := @h1 ⟨x, mem_Kf.2 hj⟩ (facet_Cl.2 hx) ⟨y, mem_Kf.2 hj'⟩ (facet_Cl.2 hy) (funext fun k => congrFun hxy k)
      exact congrArg Subtype.val h2
    · push Not at h
      have hx' : x ∈ Ch a := fun j => lt_of_le_of_ne (hx j) (Ne.symm (h j))
      have hy' : y ∈ Ch a := H.pos' hμ hκ hκ0 hT' F hy fun j => by
        have := H.pos hμ hκ hκ0 hT' F hx' j
        rwa [show p j x = p j y from congrFun hxy j] at this
      exact (H.open_bij hμ hκ hκ0 hT' F).injOn hx' hy' hxy

end CLORTH

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLORTH

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLBOUND

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the inverse function theorem in the form used here -/
theorem loc_inv {𝕜 : Type*} [RCLike 𝕜] {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] {f : E → G} {x : E}
    (h : AnalyticAt 𝕜 f x) (hi : (fderiv 𝕜 f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E G, (∀ y, e y = f y) ∧ x ∈ e.source ∧ AnalyticAt 𝕜 e.symm (f x) := by
  obtain ⟨L, hL⟩ := hi
  have h1 : HasStrictFDerivAt f (L : E →L[𝕜] G) x := by rw [hL]; exact h.hasStrictFDerivAt
  have h2 := h1.mem_toOpenPartialHomeomorph_source
  exact ⟨h1.toOpenPartialHomeomorph f, fun _ => rfl, h2, (h1.toOpenPartialHomeomorph f).analyticAt_symm' (i := L) h2 h hL.symm⟩

section W

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include hM hω hp

theorem edge_real {x : B → ℝ} (hx : x ∈ cCh M) (j : B) : p j (re2c x) = ((PP p x j : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h := two_c cs hφ hM hω (bv_im cs χ hM (hp.1 j)) (IsRSol.zero cs) (fun i => by rw [← cv_re2c, hp.2]; split_ifs <;> simp) x hx
  exact Complex.ext (by rw [Complex.ofReal_re]; rfl) (by rw [Complex.ofReal_im]; exact h)

theorem eb {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y) :
    EB (fun j => φ (simpleRoot j)) (fun j => φ (ω j)) (fun u : PL cs => φ u.1.1) 1 (1 + 1 * ((χ.order : ℝ) / 2)) (fun j y => PP p ((Psi φ).symm y) j) (fun j => gr φ fun x => PP p x j) where
  flat j := (bv_re cs χ hM (hp.1 j)).flat cs hφ
  val j k := by
    show (p j (re2c ((Psi φ).symm (φ (ω k))))).re = _
    rw [Psi_symm, ← cv_re2c, hp.2]; split_ifs <;> simp

theorem PP_sign {x : B → ℝ} (hx : x ∈ cCh M) (j : B) : 0 ≤ PP p x j ∧ (PP p x j = 0 ↔ prR M (simpleRoot j) x = 0) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h := (eb cs hM hω hp hφ).sign one_pos rfl (kpos cs hφ hM hω) (hT cs hφ hM hω) (frame cs hφ hM χ hω) j ((mem_cCh hφ).1 hx)
  simpa only [ContinuousLinearEquiv.symm_apply_apply, inner_Psi hφ] using h

theorem PP_open {x : B → ℝ} (hx : x ∈ cCh M) : x ∈ oCh M ↔ ∀ j, 0 < PP p x j :=
  ⟨fun h j => lt_of_le_of_ne (PP_sign cs hM hω hp hx j).1 fun h0 => (h j).ne' ((PP_sign cs hM hω hp hx j).2.1 h0.symm),
    fun h j => lt_of_le_of_ne (hx j) fun h0 => (h j).ne' ((PP_sign cs hM hω hp hx j).2.2 h0.symm)⟩

theorem PP_inj : Set.InjOn (PP p) (cCh M) := fun x hx y hy h => by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := EB.inj one_pos rfl (kpos cs hφ hM hω) _ _ _ _ _ _ _ _ rfl (frame cs hφ hM χ hω) (eb cs hM hω hp hφ) (hT cs hφ hM hω)
  exact (Psi φ).injective (h1 ((mem_cCh hφ).1 hx) ((mem_cCh hφ).1 hy) (by
    show PP p ((Psi φ).symm (Psi φ x)) = PP p ((Psi φ).symm (Psi φ y))
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, h]))

theorem PP_onto {y : B → ℝ} (hy : ∀ j, 0 ≤ y j) : ∃ x ∈ cCh M, PP p x = y := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := (eb cs hM hω hp hφ).onto one_pos rfl (kpos cs hφ hM hω) (hT cs hφ hM hω) (frame cs hφ hM χ hω)
  obtain ⟨x, hx, h2⟩ := (Set.ext_iff.1 h1 y).2 hy
  exact ⟨(Psi φ).symm x, (mem_cCh' hφ).2 hx, h2⟩

theorem PP_cont : ContinuousOn (PP p) (cCh M) := continuousOn_pi.2 fun j => (bv_re cs χ hM (hp.1 j)).cont

theorem PP_compact {K : Set (B → ℝ)} (hK : IsCompact K) : IsCompact (cCh M ∩ PP p ⁻¹' K) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := ((eb cs hM hω hp hφ).compact one_pos rfl (kpos cs hφ hM hω) (hT cs hφ hM hω) (frame cs hφ hM χ hω) hK).image (Psi φ).symm.continuous
  have h2 : cCh M ∩ PP p ⁻¹' K = (Psi φ).symm '' (Abs.Cl (fun j => φ (simpleRoot j)) ∩ fm (fun j y => PP p ((Psi φ).symm y) j) ⁻¹' K) := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      refine ⟨Psi φ x, ⟨(mem_cCh hφ).1 hx, ?_⟩, ContinuousLinearEquiv.symm_apply_apply _ _⟩
      show PP p ((Psi φ).symm (Psi φ x)) ∈ K
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact hxK
    · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
      exact ⟨(mem_cCh' hφ).2 hy, hyK⟩
  rw [h2]; exact h1

theorem PP_hom {x : B → ℝ} (hx : x ∈ cCh M) {t : ℝ} (ht : 0 < t) : PP p (t • x) = t ^ (((χ.order : ℝ) + 2) / 2) • PP p x := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  funext j
  have h1 := flat_hom (frame cs hφ hM χ hω) ((eb cs hM hω hp hφ).flat j) rfl (kpos cs hφ hM hω).ne' ((mem_cCh hφ).1 hx) ht
  rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
  rw [h1, Pi.smul_apply, smul_eq_mul]
  congr 2; ring

/-- **the homeomorphism of the closed chamber onto the closed orthant** -/
theorem PP_homeo : ∃ H : cCh M ≃ₜ {y : B → ℝ // ∀ j, 0 ≤ y j}, ∀ x, (H x).1 = PP p x.1 := by
  let f : cCh M → {y : B → ℝ // ∀ j, 0 ≤ y j} := fun x => ⟨PP p x.1, fun j => (PP_sign cs hM hω hp x.2 j).1⟩
  have hfc : Continuous f := ((PP_cont cs hM hω hp).domRestrict).subtype_mk _
  have hcl : IsClosed {y : B → ℝ | ∀ j, 0 ≤ y j} := by
    have : {y : B → ℝ | ∀ j, 0 ≤ y j} = ⋂ j, {y | 0 ≤ y j} := by ext; simp
    rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have : LocallyCompactSpace {y : B → ℝ // ∀ j, 0 ≤ y j} := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hpr : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun {K} hK => ?_⟩
    have h1 := PP_compact cs hM hω hp (hK.image continuous_subtype_val)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have h2 : Subtype.val '' (f ⁻¹' K) = cCh M ∩ PP p ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, f x, hx, rfl⟩
      · rintro ⟨hx, y, hy, hyx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : f ⟨x, hx⟩ = y := Subtype.ext hyx.symm
        rw [Set.mem_preimage, this]; exact hy
    rw [h2]; exact h1
  have hb : Function.Bijective f := ⟨fun x y h => Subtype.ext (PP_inj cs hM hω hp x.2 y.2 (congrArg Subtype.val h)), fun y => by
    obtain ⟨x, hx, h⟩ := PP_onto cs hM hω hp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hfc hpr.isClosedMap, fun x => rfl⟩

theorem PP_an {x : B → ℝ} (hx : x ∈ oCh M) : AnalyticAt ℝ (PP p) x := by
  refine AnalyticAt.pi fun j => ?_
  have h1 : AnalyticAt ℝ (p j) (RC B x) := ((hp.1 j).1 _ (re2c_tube.2 hx)).1.restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (h1.comp ((RC B).analyticAt x))

theorem PP_inv {x : B → ℝ} (hx : x ∈ oCh M) : (fderiv ℝ (PP p) x).IsInvertible := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have H := eb cs hM hω hp hφ
  have hx' := (mem_oCh hφ).1 hx
  obtain ⟨e, he⟩ := H.inv (frame cs hφ hM χ hω) zero_le_one (kpos cs hφ hM hω) hx'
  have h1 := H.deriv hx'
  rw [← he] at h1
  have h2 := h1.comp x (Psi φ : (B → ℝ) →L[ℝ] EV B).hasFDerivAt
  have h3 : (fm (fun j y => PP p ((Psi φ).symm y) j) ∘ (Psi φ)) = PP p := funext fun x => by
    show PP p ((Psi φ).symm (Psi φ x)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have h4 : HasFDerivAt (PP p) ((e : EV B →L[ℝ] (B → ℝ)).comp (Psi φ : (B → ℝ) →L[ℝ] EV B)) x := by
    rw [← h3]; exact h2
  exact ⟨(Psi φ).trans e, by rw [h4.fderiv]; rfl⟩

/-- the inverse of `P` -/
theorem PP_symm : ∃ ψ : (B → ℝ) → B → ℝ, (∀ y, (∀ j, 0 ≤ y j) → ψ y ∈ cCh M ∧ PP p (ψ y) = y) ∧ (∀ x ∈ cCh M, ψ (PP p x) = x) ∧ (∀ y, (∀ j, 0 < y j) → ψ y ∈ oCh M) ∧
    AnalyticOnNhd ℝ ψ {y | ∀ j, 0 < y j} := by
  classical
  choose! ψ hψ1 hψ2 using fun (y : B → ℝ) (hy : ∀ j, 0 ≤ y j) => PP_onto cs hM hω hp hy
  have h3 : ∀ x ∈ cCh M, ψ (PP p x) = x := fun x hx => PP_inj cs hM hω hp (hψ1 _ fun j => (PP_sign cs hM hω hp hx j).1) hx (hψ2 _ fun j => (PP_sign cs hM hω hp hx j).1)
  have h4 : ∀ y, (∀ j, 0 < y j) → ψ y ∈ oCh M := fun y hy => (PP_open cs hM hω hp (hψ1 y fun j => (hy j).le)).2 (by rw [hψ2 y fun j => (hy j).le]; exact hy)
  refine ⟨ψ, fun y hy => ⟨hψ1 y hy, hψ2 y hy⟩, h3, h4, fun y hy => ?_⟩
  have hx := h4 y hy
  have hxy := hψ2 y fun j => (hy j).le
  obtain ⟨e, he, hs, ha⟩ := loc_inv (PP_an cs hM hω hp hx) (PP_inv cs hM hω hp hx)
  rw [hxy] at ha
  obtain ⟨φ, hφ⟩ := ex_model cs
  have hyt : y ∈ e.target := by rw [← hxy, ← he]; exact e.map_source hs
  have hey : e.symm y = ψ y := by conv_lhs => rw [← hxy, ← he, e.left_inv hs]
  refine ha.congr ?_
  have h5 : ∀ᶠ y' in 𝓝 y, e.symm y' ∈ oCh M := by
    have h6 := e.continuousAt_symm hyt
    exact h6.eventually (by rw [hey]; exact (isOpen_oCh hφ).mem_nhds hx)
  filter_upwards [h5, e.open_target.mem_nhds hyt] with y' h7 h8
  have h9 : PP p (e.symm y') = y' := by rw [← he, e.right_inv h8]
  conv_rhs => rw [← h9]
  exact (h3 _ fun j => (h7 j).le).symm

end W

end CLORTH

end

section

open Topology Filter

namespace CLORTH

section Glue

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- two analytic right inverses of `f` on a preconnected open set that agree at one point are equal, if `f` is locally one to one at the values -/
theorem inv_uniq {f : E → G} {Z : Set G} (hZ : IsPreconnected Z) (hZo : IsOpen Z) {g₁ g₂ : G → E} (h1 : AnalyticOnNhd ℂ g₁ Z) (h2 : AnalyticOnNhd ℂ g₂ Z)
    (e1 : ∀ u ∈ Z, f (g₁ u) = u) (e2 : ∀ u ∈ Z, f (g₂ u) = u) {z : G} (hz : z ∈ Z) (h : g₁ z = g₂ z) (hl : ∃ O ∈ 𝓝 (g₁ z), Set.InjOn f O) : Set.EqOn g₁ g₂ Z := by
  obtain ⟨O, hO, hi⟩ := hl
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 hZ hz ?_
  have a1 := (h1 z hz).continuousAt.eventually hO
  have a2 := (h2 z hz).continuousAt.eventually (by rw [← h]; exact hO)
  filter_upwards [a1, a2, hZo.mem_nhds hz] with u b1 b2 b3
  exact hi b1 b2 (by rw [e1 u b3, e2 u b3])

/-- **gluing**: `f` has analytic local inverses at the points of the open set `D`, and `s` is a continuous right inverse of `f` on a set `S` with values in `D`. Then `s` extends to an analytic right inverse of `f` on a union of balls round the points of `S` -/
theorem glue_inv {f : E → G} {D : Set E} (hD : IsOpen D) (hf : ∀ x ∈ D, ∃ e : OpenPartialHomeomorph E G, (∀ y, e y = f y) ∧ x ∈ e.source ∧ AnalyticAt ℂ e.symm (f x))
    {S : Set G} {s : G → E} (hs : ContinuousOn s S) (hsD : ∀ y ∈ S, s y ∈ D) (hfs : ∀ y ∈ S, f (s y) = y) {O : G → Set G} (hO : ∀ y ∈ S, O y ∈ 𝓝 y) :
    ∃ (ρ : G → ℝ) (ψ : G → E), (∀ y ∈ S, 0 < ρ y ∧ Metric.ball y (ρ y) ⊆ O y) ∧ (∀ y ∈ S, ψ y = s y) ∧ ∀ y ∈ S, ∀ u ∈ Metric.ball y (ρ y), AnalyticAt ℂ ψ u ∧ ψ u ∈ D ∧ f (ψ u) = u := by
  classical
  have key : ∀ y ∈ S, ∃ (r : ℝ) (g : G → E), 0 < r ∧ Metric.ball y (2 * r) ⊆ O y ∧ (∀ u ∈ Metric.ball y (2 * r), AnalyticAt ℂ g u ∧ g u ∈ D ∧ f (g u) = u) ∧ ∀ y' ∈ S, y' ∈ Metric.ball y (2 * r) → g y' = s y' := by
    intro y hy
    obtain ⟨e, he, hes, hea⟩ := hf (s y) (hsD y hy)
    rw [hfs y hy] at hea
    have hyt : y ∈ e.target := by rw [← hfs y hy, ← he]; exact e.map_source hes
    have hey : e.symm y = s y := by conv_lhs => rw [← hfs y hy, ← he, e.left_inv hes]
    have h1 : ∀ᶠ u in 𝓝 y, u ∈ O y ∧ (AnalyticAt ℂ e.symm u ∧ e.symm u ∈ D ∧ f (e.symm u) = u) := by
      filter_upwards [hO y hy, hea.eventually_analyticAt, (e.continuousAt_symm hyt).eventually (by rw [hey]; exact hD.mem_nhds (hsD y hy)), e.open_target.mem_nhds hyt] with u a1 a2 a3 a4
      exact ⟨a1, a2, a3, by rw [← he, e.right_inv a4]⟩
    have h2 : ∀ᶠ u in 𝓝 y, u ∈ S → s u ∈ e.source := eventually_nhdsWithin_iff.1 ((hs y hy).eventually (e.open_source.mem_nhds hes))
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    refine ⟨r / 2, e.symm, by positivity, fun u hu => ?_, fun u hu => ?_, fun u hu hu' => ?_⟩
    · exact (h3 u (by rwa [mul_div_cancel₀ r two_ne_zero] at hu)).1.1
    · exact (h3 u (by rwa [mul_div_cancel₀ r two_ne_zero] at hu)).1.2
    · have h4 := (h3 u (by rwa [mul_div_cancel₀ r two_ne_zero] at hu')).2 hu
      conv_lhs => rw [← hfs u hu, ← he, e.left_inv h4]
  choose! ρ g h0 h1 h2 h3 using key
  have hsub : ∀ y ∈ S, Metric.ball y (ρ y) ⊆ Metric.ball y (2 * ρ y) := fun y hy => Metric.ball_subset_ball (by linarith [h0 y hy])
  have ag' : ∀ y ∈ S, ∀ y' ∈ S, ρ y' ≤ ρ y → ∀ u ∈ Metric.ball y (ρ y), u ∈ Metric.ball y' (ρ y') → g y u = g y' u := by
    intro y hy y' hy' hle u hu hu'
    have h4 : y' ∈ Metric.ball y (2 * ρ y) := by
      have a1 := Metric.mem_ball.1 hu
      have a2 := Metric.mem_ball.1 hu'
      have a3 := dist_triangle_left y' y u
      rw [Metric.mem_ball]; linarith
    have h5 : y' ∈ Metric.ball y' (2 * ρ y') := Metric.mem_ball_self (by linarith [h0 y' hy'])
    have h6 : g y y' = g y' y' := by rw [h3 y hy y' hy' h4, h3 y' hy' y' hy' h5]
    have hc : IsPreconnected (Metric.ball y (2 * ρ y) ∩ Metric.ball y' (2 * ρ y')) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    refine inv_uniq (f := f) hc (Metric.isOpen_ball.inter Metric.isOpen_ball) (fun v hv => (h2 y hy v hv.1).1) (fun v hv => (h2 y' hy' v hv.2).1)
      (fun v hv => (h2 y hy v hv.1).2.2) (fun v hv => (h2 y' hy' v hv.2).2.2) ⟨h4, h5⟩ h6 ?_ ⟨hsub y hy hu, hsub y' hy' hu'⟩
    obtain ⟨e, he, hes, -⟩ := hf _ (h2 y hy y' h4).2.1
    exact ⟨e.source, e.open_source.mem_nhds hes, fun a ha b hb hab => e.injOn ha hb (by rw [he, he, hab])⟩
  have ag : ∀ y ∈ S, ∀ y' ∈ S, ∀ u ∈ Metric.ball y (ρ y), u ∈ Metric.ball y' (ρ y') → g y u = g y' u := fun y hy y' hy' u hu hu' =>
    (le_total (ρ y') (ρ y)).elim (fun h => ag' y hy y' hy' h u hu hu') fun h => (ag' y' hy' y hy h u hu' hu).symm
  let ψ : G → E := fun u => if h : ∃ y ∈ S, u ∈ Metric.ball y (ρ y) then g h.choose u else s u
  have hψ : ∀ y ∈ S, ∀ u ∈ Metric.ball y (ρ y), ψ u = g y u := fun y hy u hu => by
    have h : ∃ y ∈ S, u ∈ Metric.ball y (ρ y) := ⟨y, hy, hu⟩
    show dite _ _ _ = _
    rw [dite_eq_left h]
    exact ag _ h.choose_spec.1 y hy u h.choose_spec.2 hu
  refine ⟨ρ, ψ, fun y hy => ⟨h0 y hy, (hsub y hy).trans (h1 y hy)⟩, fun y hy => ?_, fun y hy u hu => ?_⟩
  · have hb : y ∈ Metric.ball y (ρ y) := Metric.mem_ball_self (h0 y hy)
    rw [hψ y hy y hb, h3 y hy y hy (hsub y hy hb)]
  · obtain ⟨b1, b2, b3⟩ := h2 y hy u (hsub y hy hu)
    refine ⟨b1.congr ?_, by rw [hψ y hy u hu]; exact b2, by rw [hψ y hy u hu]; exact b3⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv using (hψ y hy v hv).symm

/-- a union of balls round the points of a preconnected set is preconnected -/
theorem balls_conn {S : Set G} (hS : IsPreconnected S) {ρ : G → ℝ} (h0 : ∀ y ∈ S, 0 < ρ y) : IsPreconnected (⋃ y ∈ S, Metric.ball y (ρ y)) := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst h; simpa using isPreconnected_empty
  have hsub : S ⊆ ⋃ y ∈ S, Metric.ball y (ρ y) := fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self (h0 y hy))
  refine isPreconnected_of_forall x fun u hu => ?_
  obtain ⟨y, hy, huy⟩ := Set.mem_iUnion₂.1 hu
  exact ⟨S ∪ Metric.ball y (ρ y), Set.union_subset hsub (Set.subset_biUnion_of_mem (u := fun y => Metric.ball y (ρ y)) hy), Or.inl hx, Or.inr huy,
    hS.union y hy (Metric.mem_ball_self (h0 y hy)) (convex_ball _ _).isPreconnected⟩

end Glue

end CLORTH

end

section

open Topology Filter

namespace CLORTH

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLBOUND REDUCE

section Ray

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem kc_ne (j : B) : kc χ j ≠ 0 := by unfold kc; split_ifs; exacts [one_ne_zero, Complex.I_ne_zero]

theorem ray_cont : Continuous fun x : ℝ × (B → ℝ) => ray χ x.1 x.2 := by unfold ray; fun_prop

theorem orth_convex : Convex ℝ {r : B → ℝ | ∀ j, 0 < r j} := by
  intro x hx y hy s t hs ht hst j
  have h1 := hx j
  have h2 := hy j
  show 0 < s * x j + t * y j
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using h2
  · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg ht h2.le)

/-- the turned rays with `0 < t < π/2` are in the tube `HP` -/
theorem rays_HP : Rays χ (Set.Ioo 0 (Real.pi / 2)) ⊆ HP B := by
  rintro _ ⟨t, ht, r, hr, rfl⟩ j
  have h1 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have h2 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  unfold ray kc
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  split_ifs
  · have : ((((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) * (1 * (r j : ℂ))).im = Real.sin t * r j := by simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [this]; exact mul_pos h1 (hr j)
  · have : ((((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) * (Complex.I * (r j : ℂ))).im = Real.cos t * r j := by simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [this]; exact mul_pos h2 (hr j)

end Ray

end CLORTH

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLORTH

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLBOUND REDUCE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section W

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

theorem two_le (hM : IsIrreducible M) (χ : Bicolouring cs) : (2 : ℝ) ≤ χ.order := by
  obtain ⟨⟨i⟩, -⟩ := id hM
  have h := trace_sq cs hM χ (simpleRoot i)
  have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := F16.Glue.geometricForm_simpleRoot_self i
  rw [h1, mul_one] at h
  have h2 := Finset.single_le_sum (f := fun u : PL cs => F16.CoxeterMatrix.geometricForm M u.1.1 (simpleRoot i) ^ 2) (fun u _ => sq_nonneg _) (Finset.mem_univ (simP cs i))
  rw [h] at h2
  simp only [simP_val, h1] at h2
  linarith

/-- the turned point `e^(2it/(h+2)) x` -/
noncomputable def tp (χ : Bicolouring cs) (t : ℝ) (x : B → ℝ) : B → ℂ := Complex.exp (2 / ((χ.order : ℂ) + 2) * ((t : ℂ) * Complex.I)) • re2c x

/-- the turned points are in the tube for `|t| < π` -/
theorem tp_tube (hM : IsIrreducible M) {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) {x : B → ℝ} (hx : x ∈ oCh M) : tp cs χ t x ∈ tube M := fun j => by
  have h2 := two_le cs hM χ
  have e1 : (2 / ((χ.order : ℂ) + 2) * ((t : ℂ) * Complex.I)) = ((2 / ((χ.order : ℝ) + 2) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h3 : pr M (simpleRoot j) (tp cs χ t x) = Complex.exp (((2 / ((χ.order : ℝ) + 2) * t : ℝ) : ℂ) * Complex.I) * ((prR M (simpleRoot j) x : ℝ) : ℂ) := by
    unfold tp; rw [map_smul, e1, pr_re2c, smul_eq_mul]
  rw [h3, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  refine mul_pos (Real.cos_pos_of_mem_Ioo ?_) (hx j)
  have hpi := Real.pi_pos
  have h4 : 2 / ((χ.order : ℝ) + 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have h5 : 0 < 2 / ((χ.order : ℝ) + 2) := by positivity
  constructor
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]

/-- a solution on the tube along the turned points: `f(e^(2it/(h+2)) x) = e^(it) f(x)` -/
theorem sol_turn (hM : IsIrreducible M) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSol cs χ f z) {x : B → ℝ} (hx : x ∈ oCh M) {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    f (tp cs χ t x) = Complex.exp ((t : ℂ) * Complex.I) * f (re2c x) := by
  have hd : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I)) * f (tp cs χ t x)) 0 t := by
    intro t ht
    have hs := hf _ (tp_tube cs hM ht hx (χ := χ))
    have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa using this
    have a2 : HasDerivAt (fun t : ℝ => tp cs χ t x) ((2 / ((χ.order : ℂ) + 2) * Complex.I) • tp cs χ t x) t := by
      have : HasDerivAt (fun t : ℝ => tp cs χ t x) _ t := (a1.const_mul (2 / ((χ.order : ℂ) + 2))).cexp.smul_const (re2c x)
      convert this using 1
      show _ • (_ • _) = _
      rw [smul_smul, mul_comm]
    have a4 : HasDerivAt (fun t : ℝ => f (tp cs χ t x)) (Complex.I * f (tp cs χ t x)) t := by
      have b1 : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f (tp cs χ t x)).restrictScalars ℝ) (tp cs χ t x) := hs.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      have b2 : HasDerivAt (fun t : ℝ => f (tp cs χ t x)) _ t := b1.comp_hasDerivAt t a2
      convert b2 using 1
      show _ = fderiv ℂ f (tp cs χ t x) ((2 / ((χ.order : ℂ) + 2) * Complex.I) • tp cs χ t x)
      rw [map_smul, hs.2.self_of_nhds.2, smul_eq_mul]
      have := CLBOUND.hh2 cs χ
      field_simp
    have a5 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I))) (Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I) t := a1.neg.cexp
    have a6 := a5.mul a4
    convert a6 using 1
    ring
  have h0 : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have h5 := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-Real.pi) Real.pi).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) ht h0
  have h6 : tp cs χ 0 x = re2c x := by unfold tp; simp
  simp only [h6, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h5
  rw [← h5, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j)

include hM hω hp hs

/-- `Q(e^(2it/(h+2)) x) = e^(it) Q(x)`: the turned point goes to the turned ray -/
theorem QQ_tp {x : B → ℝ} (hx : x ∈ oCh M) {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) : QQ χ s p (tp cs χ t x) = ray χ t (fun j => s j * PP p x j) := by
  funext j
  unfold QQ ray
  rw [sol_turn cs hM (hp.1 j).1 hx ht, edge_real cs hM hω hp (fun j => (hx j).le)]
  push_cast; ring

/-- `Q` is a frame at each point of the tube -/
theorem QQ_frame {z : B → ℂ} (hz : z ∈ tube M) : (∀ j, IsSol cs χ (fun z => QQ χ s p z j) z) ∧ (fderiv ℂ (QQ χ s p) z).IsInvertible := by
  have h1 : ∀ j, IsSol cs χ (fun z => QQ χ s p z j) z := fun j => by
    refine CLSOL.isSol_congr cs χ (Eventually.of_forall fun y => ?_) (CLSOL.isSol_lin cs χ ((hp.1 j).1 z hz) (CLSOL.isSol_zero cs χ z) (kc χ j * (s j : ℂ)) 0).1
    show kc χ j * (s j : ℂ) * p j y + 0 * 0 = kc χ j * ((s j : ℂ) * p j y)
    ring
  refine ⟨h1, ?_⟩
  obtain ⟨E, hE⟩ := frame_tube cs χ hM hp.1 (fun F hF => ⟨_, expand cs χ hM hω hp.1 hp.2 hF⟩) hz
  have hne : ∀ j, kc χ j * (s j : ℂ) ≠ 0 := fun j => mul_ne_zero (kc_ne χ j) (by exact_mod_cast (hs j).ne')
  let D : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.piCongrRight fun j => ContinuousLinearEquiv.smulLeft (Units.mk0 _ (hne j))
  have h2 : HasFDerivAt (fun y i => p i y) (E : (B → ℂ) →L[ℂ] (B → ℂ)) z := by
    rw [hE]; exact (differentiableAt_pi.2 fun i => ((hp.1 i).1 z hz).1.differentiableAt).hasFDerivAt
  have h3 := (D : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp z h2
  have h4 : ((D : (B → ℂ) →L[ℂ] (B → ℂ)) ∘ fun y i => p i y) = QQ χ s p := by
    funext y j
    show (kc χ j * (s j : ℂ)) * p j y = kc χ j * ((s j : ℂ) * p j y)
    ring
  rw [h4] at h3
  exact ⟨E.trans D, by rw [h3.fderiv]; rfl⟩

end W

end CLORTH

end

section

open Topology Filter

namespace CLORTH

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLBOUND REDUCE

open CLMAXI (IsFrame rv rv_emb ev_iff frame_inv frame_an sol_ev)

open FANCHAR (Lists mem_ap)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Lift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

/-- the points of the tube are regular -/
theorem tube_reg (hM : IsIrreducible M) (χ : Bicolouring cs) {z : B → ℂ} (hz : z ∈ tube M) : z ∈ LINEZ.RegC cs := (good_tube cs χ hM).2.2.1 z hz

open Classical in
/-- the regular point with the coordinates `z` -/
noncomputable def lif (e₀ : Reg cs) (z : B → ℂ) : Reg cs := if h : (vcH cs).symm z ∈ Reg cs then ⟨(vcH cs).symm z, h⟩ else e₀

theorem lif_vc (e₀ : Reg cs) {z : B → ℂ} (hz : z ∈ LINEZ.RegC cs) : vc cs (lif cs e₀ z).1 = z := by
  have h0 : vc cs ((vcH cs).symm z) = z := (vcH cs).apply_symm_apply z
  have h : (vcH cs).symm z ∈ Reg cs := (LINEZ.regC_iff cs _).1 (by rw [h0]; exact hz)
  unfold lif; rw [dite_eq_left h]; exact h0

theorem lif_cont (hM : IsIrreducible M) (χ : Bicolouring cs) (e₀ : Reg cs) {z : B → ℂ} (hz : z ∈ tube M) : ContinuousAt (lif cs e₀) z := by
  rw [rv_emb.isInducing.continuousAt_iff]
  refine continuousAt_id.congr ?_
  filter_upwards [(good_tube cs χ hM).1.mem_nhds hz] with y hy
  exact (lif_vc cs e₀ (tube_reg cs hM χ hy)).symm

/-- **the orbit map is one to one on the tube**: `C` is a fundamental chamber, and `Re (g z) = g (Re z)` -/
theorem oc_tube {e e' : Reg cs} (he : vc cs e.1 ∈ tube M) (he' : vc cs e'.1 ∈ tube M) (h : oc cs e = oc cs e') : e = e' := by
  obtain ⟨g, hg⟩ := (oc_eq cs).1 h
  obtain ⟨v, hv⟩ := (toVC cs).surjective e'.1
  have h1 : ∀ v : (B →₀ ℝ) × (B →₀ ℝ), vc cs (toVC cs v) ∈ tube M → v.1 ∈ F9.openChamber M := fun v hv i => by
    have h2 := hv i
    rw [pr_vc] at h2
    have h3 : 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) v.1 := by simpa using h2
    exact h3
  have h2 : g = 1 := by
    refine F9.Glue.eq_one_of_mem_openChamber cs (h1 v (by rw [hv]; exact he')) ?_
    have h3 : vc cs (toVC cs (CLSTAB.act cs g v)) ∈ tube M := by rw [← smul_toVC, hv, hg]; exact he
    exact h1 _ h3
  exact Subtype.ext (by rw [← hg, h2, one_smul])

/-- the solutions are invariant under `W` -/
theorem sol_gC (g : W) {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f (LINEZ.gC cs g z₀)) : IsSol cs χ (fun z => f (LINEZ.gC cs g z)) z₀ := by
  classical
  let σ' := F16.CoxeterSystem.geometricRepresentation cs
  set L := LINEZ.gC cs g with hLd
  have hsum : ∀ F : (B →₀ ℝ) → ℂ, (∀ u, F (-u) = F u) → (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then F u.1 else 0) = (1 / 2 : ℂ) * ∑ b ∈ CLSOL.RR cs, F b := fun F hF => by
    have h := CLSOL.pos_sum cs F hF
    first
      | (rw [h]; done)
      | (rw [h, smul_eq_mul])
  have hre : ∀ F : (B →₀ ℝ) → ℂ, ∑ b ∈ CLSOL.RR cs, F (σ' g b) = ∑ b ∈ CLSOL.RR cs, F b := fun F => by
    refine Finset.sum_bij (fun b _ => σ' g b) (fun b hb => (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((CLSOL.mem_RR cs).1 hb)))
      (fun b _ b' _ h => F16.Glue.geometricRepresentation_apply_injective cs g h) (fun b hb => ?_) fun b _ => rfl
    exact ⟨σ' g⁻¹ b, (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ ((CLSOL.mem_RR cs).1 hb)), F16.Glue.geometricRepresentation_apply_inv_apply cs g b⟩
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨AnalyticAt.comp (g := f) (f := L) hf.1 (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    have hev : ∀ (ψ : (B → ℂ) →L[ℂ] ℂ) (x y w : B → ℂ), ∀ u : B →₀ ℝ, pr M (-u) x * pr M (-u) y / pr M (-u) w * ψ (cv (-u)) = pr M u x * pr M u y / pr M u w * ψ (cv u) := fun ψ x y w u => by
      rw [CLSOL.pr_neg, CLSOL.pr_neg, CLSOL.pr_neg, CLSOL.cv_neg, map_neg, neg_mul_neg, div_neg, neg_mul_neg]
    rw [hsum (fun u => pr M u (L ξ) * pr M u (L η) / pr M u (L z) * fderiv ℂ f (L z) (cv u)) (hev _ _ _ _),
      hsum (fun u => pr M u ξ * pr M u η / pr M u z * ((fderiv ℂ f (L z)).comp L) (cv u)) (hev _ _ _ _), ← hre]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    show pr M (σ' g b) (L ξ) * pr M (σ' g b) (L η) / pr M (σ' g b) (L z) * fderiv ℂ f (L z) (cv (σ' g b)) = pr M b ξ * pr M b η / pr M b z * fderiv ℂ f (L z) (L (cv b))
    rw [hLd, LINEZ.pr_gC, LINEZ.pr_gC, LINEZ.pr_gC, LINEZ.gC_cv]
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]

/-- the linear bijection `g` of `V_ℂ` -/
noncomputable def gE (g : W) : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.equivOfInverse (LINEZ.gC cs g) (LINEZ.gC cs g⁻¹) (LINEZ.gC_inv cs g) (LINEZ.gC_inv' cs g)

/-- a frame at one lift gives a frame at each other lift -/
theorem frame_lift {Γ : (B → ℂ) → Orb cs} {w : B → ℂ} {e e' : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFrame cs χ Γ w e g) (he : oc cs e = oc cs e') : ∃ g', TFrame cs χ Γ w e' g' := by
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  obtain ⟨a, ha⟩ := (oc_eq cs).1 he
  have hv : LINEZ.gC cs a (vc cs e'.1) = vc cs e.1 := by rw [LINEZ.gC_vc, ha]
  refine ⟨fun z => g (LINEZ.gC cs a z), h1.trans he, ⟨fun i => ?_, ?_⟩, ?_⟩
  · exact sol_gC cs a (f := fun z => g z i) (by rw [hv]; exact h2 i)
  · obtain ⟨E, hE⟩ := h3
    refine ⟨(gE cs a).trans E, ?_⟩
    have h5 : HasFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (LINEZ.gC cs a (vc cs e'.1)) := by
      rw [hv, hE]; exact (differentiableAt_pi.2 fun i => (h2 i).1.differentiableAt).hasFDerivAt
    exact (h5.comp (vc cs e'.1) (LINEZ.gC cs a).hasFDerivAt).fderiv.symm
  · have h6 : Continuous fun p : (B → ℂ) × Reg cs => (p.1, a • p.2) := continuous_fst.prodMk ((continuous_const_smul a).comp continuous_snd)
    have h7 : a • e' = e := Subtype.ext ha
    have h8 := h6.tendsto (w, e')
    simp only [h7] at h8
    filter_upwards [h8.eventually h4] with p h9 h10
    have h11 : oc cs (a • p.2) = oc cs p.2 := (oc_eq cs).2 ⟨a, rfl⟩
    have h12 := h9 (h10.trans h11.symm)
    show g (LINEZ.gC cs a (vc cs p.2.1)) = p.1
    rw [LINEZ.gC_vc]; exact h12

end Lift

section Uniq

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- near a point with a frame, `Γ(w')` is the orbit of a point `e'` near `e` with `g(e') = w'` -/
theorem near_lift {Γ : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFrame cs χ Γ w e g) (hc : ContinuousAt Γ w) {P : Reg cs → Prop} (hP : ∀ᶠ e' in 𝓝 e, P e') :
    ∀ᶠ w' in 𝓝 w, ∃ e', P e' ∧ oc cs e' = Γ w' ∧ g (rv cs e') = w' := by
  obtain ⟨h1, -, h3⟩ := h
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h3
  have h4 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (P e' ∧ p2 e') ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds (hP.and hp2)
  rw [← h1] at h4
  filter_upwards [hc.eventually h4, hp1] with w' ⟨e', ⟨h5, h6⟩, h7⟩ h8
  exact ⟨e', h5, h7, hp h8 h6 h7.symm⟩

/-- `Γ ∘ g` is the orbit map near `e` -/
theorem near_right {Γ : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFrame cs χ Γ w e g) (hc : ContinuousAt Γ w) : g (rv cs e) = w ∧ ∀ᶠ e' in 𝓝 e, Γ (g (rv cs e')) = oc cs e' := by
  have h0 : g (rv cs e) = w := h.2.2.self_of_nhds h.1
  obtain ⟨H, hH1, hH2⟩ := frame_inv h.2.1
  have hS : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ H.source := ev_iff.2 (H.open_source.mem_nhds hH1)
  have h1 := near_lift h hc hS
  have h2 : ContinuousAt (fun e' => g (rv cs e')) e := ContinuousAt.comp (g := g) (f := rv cs) (frame_an h.2.1).continuousAt rv_emb.continuous.continuousAt
  have h3 : ∀ᶠ e' in 𝓝 e, ∃ e'', rv cs e'' ∈ H.source ∧ oc cs e'' = Γ (g (rv cs e')) ∧ g (rv cs e'') = g (rv cs e') := by
    have h4 := h2.tendsto
    simp only [h0] at h4
    exact h4.eventually h1
  refine ⟨h0, ?_⟩
  filter_upwards [h3, hS] with e' ⟨e'', a1, a2, a3⟩ a4
  have : e'' = e' := rv_emb.injective (H.injOn a1 a4 (by rw [hH2, hH2, a3]))
  rw [← a2, this]

/-- two maps with the same frame at one lift are equal near the point -/
theorem eq_near {Γ₁ Γ₂ : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g₁ g₂ : (B → ℂ) → B → ℂ} (h₁ : TFrame cs χ Γ₁ w e g₁) (h₂ : TFrame cs χ Γ₂ w e g₂) (c₁ : ContinuousAt Γ₁ w)
    (c₂ : ContinuousAt Γ₂ w) (hg : ∀ᶠ z in 𝓝 (rv cs e), g₁ z = g₂ z) : Γ₁ =ᶠ[𝓝 w] Γ₂ := by
  obtain ⟨H, hH1, hH2⟩ := frame_inv h₂.2.1
  have hS : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ H.source ∧ g₁ (rv cs e') = g₂ (rv cs e') := (ev_iff.2 (H.open_source.mem_nhds hH1)).and (ev_iff.2 hg)
  filter_upwards [near_lift h₁ c₁ hS, near_lift h₂ c₂ hS] with w' ⟨e', ⟨a1, a2⟩, a3, a4⟩ ⟨e'', ⟨b1, b2⟩, b3, b4⟩
  have : e' = e'' := rv_emb.injective (H.injOn a1 b1 (by rw [hH2, hH2, ← a2, a4, b4]))
  rw [← a3, ← b3, this]

/-- **uniqueness of the continuation**: two maps with (T1) on a preconnected open set that are equal near one point are equal -/
theorem uniq_cont (hM : IsIrreducible M) {Γ₁ Γ₂ : (B → ℂ) → Orb cs} {N : Set (B → ℂ)} (hN : IsOpen N) (hNc : IsPreconnected N) (c₁ : ContinuousOn Γ₁ N) (c₂ : ContinuousOn Γ₂ N)
    (f₁ : ∀ w ∈ N, ∀ e, Γ₁ w = oc cs e → ∃ g, TFrame cs χ Γ₁ w e g) (f₂ : ∀ w ∈ N, ∀ e, Γ₂ w = oc cs e → ∃ g, TFrame cs χ Γ₂ w e g) {w₀ : B → ℂ} (h0 : w₀ ∈ N) (h : Γ₁ =ᶠ[𝓝 w₀] Γ₂) :
    Set.EqOn Γ₁ Γ₂ N := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  let u : Set (B → ℂ) := {w | Γ₁ =ᶠ[𝓝 w] Γ₂}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hsub : N ⊆ u := by
    refine hNc.subset_of_closure_inter_subset hu ⟨w₀, h0, h⟩ fun w ⟨hw, hwN⟩ => ?_
    have a₁ : ContinuousAt Γ₁ w := c₁.continuousAt (hN.mem_nhds hwN)
    have a₂ : ContinuousAt Γ₂ w := c₂.continuousAt (hN.mem_nhds hwN)
    have hne : (𝓝[u] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
    have e0 : Γ₁ w = Γ₂ w := by
      refine tendsto_nhds_unique (a₁.tendsto.mono_left (nhdsWithin_le_nhds (s := u))) ((a₂.tendsto.mono_left (nhdsWithin_le_nhds (s := u))).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with v (hv : Γ₁ =ᶠ[𝓝 v] Γ₂) using hv.self_of_nhds.symm
    obtain ⟨e, he⟩ := oc_surj cs (Γ₁ w)
    obtain ⟨g₁, k₁⟩ := f₁ w hwN e he.symm
    obtain ⟨g₂, k₂⟩ := f₂ w hwN e (by rw [← e0, he])
    obtain ⟨b0, b1⟩ := near_right k₁ a₁
    have b2 : ContinuousAt (fun e' => (g₁ (rv cs e'), e')) e := (ContinuousAt.comp (g := g₁) (f := rv cs) (frame_an k₁.2.1).continuousAt rv_emb.continuous.continuousAt).prodMk continuousAt_id
    have b3 : ∀ᶠ e' in 𝓝 e, Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e') := by
      have b4 := b2.tendsto
      simp only [b0] at b4
      exact b4.eventually k₂.2.2
    have hcov : ∀ {p : (B → ℂ) → Prop}, (∀ᶠ e' in 𝓝 e, p (rv cs e')) → ∀ᶠ z in 𝓝 (rv cs e), p z := fun h => ev_iff.1 h
    have b4 : ∀ᶠ e' in 𝓝 e, (Γ₁ (g₁ (rv cs e')) = oc cs e' ∧ (Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e'))) ∧ AnalyticAt ℂ g₁ (rv cs e') ∧ AnalyticAt ℂ g₂ (rv cs e') :=
      (b1.and b3).and ((ev_iff.2 (frame_an k₁.2.1).eventually_analyticAt).and (ev_iff.2 (frame_an k₂.2.1).eventually_analyticAt))
    have b5 : ∀ᶠ z in 𝓝 (rv cs e), ∃ e' : Reg cs, rv cs e' = z ∧ (Γ₁ (g₁ (rv cs e')) = oc cs e' ∧ (Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e'))) ∧ AnalyticAt ℂ g₁ (rv cs e') ∧ AnalyticAt ℂ g₂ (rv cs e') :=
      hcov (p := fun z => ∃ e' : Reg cs, rv cs e' = z ∧ (Γ₁ (g₁ (rv cs e')) = oc cs e' ∧ (Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e'))) ∧ AnalyticAt ℂ g₁ (rv cs e') ∧ AnalyticAt ℂ g₂ (rv cs e'))
        (b4.mono fun e' h => ⟨e', rfl, h⟩)
    obtain ⟨r, hr, b6⟩ := Metric.eventually_nhds_iff_ball.1 b5
    have b7 : ∀ᶠ w' in 𝓝 w, ∃ e', rv cs e' ∈ Metric.ball (rv cs e) r ∧ oc cs e' = Γ₁ w' ∧ g₁ (rv cs e') = w' := near_lift k₁ a₁ (ev_iff.2 (Metric.ball_mem_nhds _ hr))
    obtain ⟨w', hw'u, e', c1, c2, c3⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := u) (a := w)) (b7.filter_mono nhdsWithin_le_nhds)).exists
    have c4 : g₁ =ᶠ[𝓝 (rv cs e')] g₂ := by
      have d1 : ContinuousAt g₁ (rv cs e') := by obtain ⟨e₂, d2, -, d3, -⟩ := b6 _ c1; rw [d2] at d3; exact d3.continuousAt
      have d4 : ∀ᶠ z in 𝓝 (rv cs e'), g₁ z ∈ u := d1.eventually (by rw [c3]; exact hu.mem_nhds hw'u)
      filter_upwards [d4, Metric.isOpen_ball.mem_nhds c1] with z d5 d6
      obtain ⟨e₂, d7, ⟨d8, d9⟩, -⟩ := b6 z d6
      rw [d7] at d8 d9
      have d10 : Γ₁ (g₁ z) = Γ₂ (g₁ z) := Filter.EventuallyEq.eq_of_nhds (d5 : Γ₁ =ᶠ[𝓝 (g₁ z)] Γ₂)
      exact (d9 (by rw [← d10, d8])).symm
    have an₁ : AnalyticOnNhd ℂ g₁ (Metric.ball (rv cs e) r) := fun z hz => by obtain ⟨e₂, d2, -, d3, -⟩ := b6 z hz; rw [d2] at d3; exact d3
    have an₂ : AnalyticOnNhd ℂ g₂ (Metric.ball (rv cs e) r) := fun z hz => by obtain ⟨e₂, d2, -, -, d3⟩ := b6 z hz; rw [d2] at d3; exact d3
    have c5 := an₁.eqOn_of_preconnected_of_eventuallyEq an₂ (convex_ball _ _).isPreconnected c1 c4
    exact eq_near k₁ k₂ a₁ a₂ (by filter_upwards [Metric.ball_mem_nhds _ hr] with z hz using c5 hz)
  exact fun w hw => Filter.EventuallyEq.eq_of_nhds (hsub hw)

end Uniq

end CLORTH

end
