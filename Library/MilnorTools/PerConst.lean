/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HalfReal
public import Library.MilnorTools.ZcLApply

@[expose] public section

/-!
# Periods between moving real points are carried by the dual flat fields

Here `φ` is the function `∏_k (p² - z_k²)^m / p^(2m)` of `p`, `g` its root that is explicit on the upper half plane, `θ² = ς = ±1`, and `U` a primitive of `θ g κ_l` on the upper half plane (`PD`). At a real point `t` where `ς φ > 0` the imaginary part of `U` has a limit `VV U t`.

HAND PROOF.
1. The upper half plane is convex, so the primitive exists (`pd_ex`). `Per` is the difference of the limits `VV` at two such points `t₁`, `t₂`.
2. `VV_lin`: two primitives of the same function on the upper half plane differ by a constant. So `VV` is linear in `l` up to a constant, and `Per` does not depend on the primitive (`Per_eq`) and is linear in `l` (`Per_sum`).
3. `PP_open`, `PP_move`: the condition `ς φ > 0` is open in the point `z` and in `t`, and `VV U` is constant on an interval of such `t`. So `t` can move to a near point.
4. `Per_const`: let `S` be a convex set of regular real points, `L` a solution of the dual flat system on `S`, and `τ₁`, `τ₂` continuous functions with values at such points. Near each `z₀` the value `Per` at `L` is constant: compare `z₀` and `z` along the segment by `loc_const`, and move the ends by step 3. `S` is connected, so the value is constant on `S`.
5. `Per_flat`: let `w` be a flat field that represents the linear form `Per` at one point. For each `l` take the dual flat field `L` with the value `l` at `z`. The pairing of `L` and `w` is constant, and so is `Per` at `L`. So `w` represents `Per` at each point of `S`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

theorem pd_ex (m : ℕ) (z l : RV n) (θ : ℂ) : ∃ U : ℂ → ℂ, ∀ p ∈ UH, HasDerivAt U (θ * gg m z p * kk m (Zc z) (Zc l) p) p := by
  refine UH_prim fun p hp => ?_
  exact ((((gg_diff m z).differentiableAt ((show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)).const_mul θ).mul (kk_an (UH_reg hp z)).differentiableAt).differentiableWithinAt

/-- a primitive on the upper half plane -/
noncomputable def PrU (m : ℕ) (z l : RV n) (θ : ℂ) : ℂ → ℂ := (pd_ex m z l θ).choose

theorem PrU_pd (m : ℕ) (z l : RV n) {θ : ℂ} {ς : ℝ} (h : θ ^ 2 = (ς : ℂ)) (h1 : ς = 1 ∨ ς = -1) : PD m z l θ ς (PrU m z l θ) :=
  ⟨h, h1, (pd_ex m z l θ).choose_spec⟩

/-- the period between two positive real points -/
noncomputable def Per (m : ℕ) (z : RV n) (θ : ℂ) (t₁ t₂ : ℝ) (l : RV n) : ℝ := VV (PrU m z l θ) t₁ - VV (PrU m z l θ) t₂

theorem VV_lin {m : ℕ} {z l₁ l₂ l : RV n} {θ : ℂ} {ς : ℝ} {U₁ U₂ U : ℂ → ℂ} (H₁ : PD m z l₁ θ ς U₁) (H₂ : PD m z l₂ θ ς U₂) (H : PD m z l θ ς U) (a b : ℝ)
    (hl : l = a • l₁ + b • l₂) : ∃ c : ℝ, ∀ t, PP m z ς t → VV U t = a * VV U₁ t + b * VV U₂ t + c := by
  have hk : ∀ p, kk m (Zc z) (Zc l) p = a * kk m (Zc z) (Zc l₁) p + b * kk m (Zc z) (Zc l₂) p := fun p => by
    rw [← kk_add]; congr 1; funext k; rw [hl]; simp [Zc]
  have hd : ∀ p ∈ UH, HasDerivAt (fun p => a * U₁ p + b * U₂ p) (θ * gg m z p * kk m (Zc z) (Zc l) p) p := fun p hp => by
    refine (((H₁.dU p hp).const_mul (a : ℂ)).add ((H₂.dU p hp).const_mul (b : ℂ))).congr_deriv ?_
    rw [hk]; ring
  have hi : Complex.I ∈ UH := by show 0 < Complex.I.im; simp
  set C : ℂ := U Complex.I - (a * U₁ Complex.I + b * U₂ Complex.I) with hC
  have h1 : EqOn U (fun p => a * U₁ p + b * U₂ p + C) UH :=
    (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).eqOn_of_deriv_eq (show Convex ℝ UH from convex_halfSpace_im_gt 0).isPreconnected (fun p hp => (H.dU p hp).differentiableAt.differentiableWithinAt)
      (fun p hp => ((hd p hp).add_const C).differentiableAt.differentiableWithinAt) (fun p hp => by rw [(H.dU p hp).deriv, ((hd p hp).add_const C).deriv]) hi (by simp only [hC]; ring)
  refine ⟨C.im, fun t ht => ?_⟩
  have := UH_bot t
  have h2 := ((((ht.lim H₁).const_mul a).add ((ht.lim H₂).const_mul b))).add_const C.im
  refine tendsto_nhds_unique (ht.lim H) (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [h1 hp]; simp

theorem Per_eq {m : ℕ} {z l : RV n} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PD m z l θ ς U) {t₁ t₂ : ℝ} (h1 : PP m z ς t₁) (h2 : PP m z ς t₂) :
    Per m z θ t₁ t₂ l = VV U t₁ - VV U t₂ := by
  obtain ⟨c, hc⟩ := VV_lin H H (PrU_pd m z l H.θs H.ς1) 1 0 (by simp)
  unfold Per; rw [hc _ h1, hc _ h2]; ring

theorem Per_sum {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {t₁ t₂ : ℝ} (h1 : PP m z ς t₁) (h2 : PP m z ς t₂) (l : RV n) :
    Per m z θ t₁ t₂ l = bpR l fun k => Per m z θ t₁ t₂ (Pi.single k 1) := by
  classical
  have hP := fun l => PrU_pd m z l hθ hς
  have key : ∀ (a b : ℝ) (l₁ l₂ : RV n), Per m z θ t₁ t₂ (a • l₁ + b • l₂) = a * Per m z θ t₁ t₂ l₁ + b * Per m z θ t₁ t₂ l₂ := fun a b l₁ l₂ => by
    obtain ⟨c, hc⟩ := VV_lin (hP l₁) (hP l₂) (hP _) a b rfl
    unfold Per; rw [hc _ h1, hc _ h2]; ring
  let F : RV n →ₗ[ℝ] ℝ :=
    { toFun := Per m z θ t₁ t₂
      map_add' := fun x y => by simpa using key 1 1 x y
      map_smul' := fun c x => by simpa using key c 0 x 0 }
  have h3 := F.pi_apply_eq_sum_univ l
  simp only [smul_eq_mul] at h3
  show F l = _
  rw [h3]; unfold bpR
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  show F _ = F _
  congr 1; funext j; simp [Pi.single_apply, eq_comm]

/-- positivity is open in the point and the parameter -/
theorem PP_open {m : ℕ} {z₀ : RV n} {ς t₀ : ℝ} (h : PP m z₀ ς t₀) : ∀ᶠ q : RV n × ℝ in 𝓝 (z₀, t₀), PP m q.1 ς q.2 := by
  have h1 : ∀ᶠ q : RV n × ℝ in 𝓝 (z₀, t₀), q.2 ≠ 0 := (continuous_snd.continuousAt (x := (z₀, t₀))).eventually_ne h.ne
  have h2 : ∀ᶠ q : RV n × ℝ in 𝓝 (z₀, t₀), ∀ k, (q.2 : ℂ) ^ 2 ≠ Zc q.1 k ^ 2 := eventually_all.2 fun k => by
    have h3 : Continuous fun q : RV n × ℝ => (q.2 : ℂ) ^ 2 - Zc q.1 k ^ 2 := by unfold Zc; fun_prop
    filter_upwards [h3.continuousAt.eventually_ne (sub_ne_zero.2 (h.rg k))] with q hq using sub_ne_zero.1 hq
  have h3 : ContinuousAt (fun q : RV n × ℝ => (ς * phi m (Zc q.1) q.2).re) (z₀, t₀) := by
    have h4 : ContinuousAt (fun q : RV n × ℝ => phi m (Zc q.1) q.2) (z₀, t₀) := by
      unfold phi
      refine ContinuousAt.div ?_ ?_ (pow_ne_zero _ (by exact_mod_cast h.ne))
      · have : Continuous fun q : RV n × ℝ => ∏ k, ((q.2 : ℂ) ^ 2 - Zc q.1 k ^ 2) ^ m := by unfold Zc; fun_prop
        exact this.continuousAt
      · have : Continuous fun q : RV n × ℝ => (q.2 : ℂ) ^ (2 * m) := by fun_prop
        exact this.continuousAt
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul h4)
  filter_upwards [h1, h2, h3.eventually (lt_mem_nhds h.ps)] with q g1 g2 g3 using ⟨g1, g2, g3⟩

/-- the parameter may be moved to a near point -/
theorem PP_move {m : ℕ} {z₀ : RV n} {ς : ℝ} {τ : RV n → ℝ} {S : Set (RV n)} (hz : z₀ ∈ S) (hτ : ContinuousOn τ S) (h : PP m z₀ ς (τ z₀)) :
    ∀ᶠ z in 𝓝[S] z₀, PP m z ς (τ z₀) ∧ PP m z ς (τ z) ∧ ∀ {l : RV n} {θ : ℂ} {U : ℂ → ℂ}, PD m z l θ ς U → VV U (τ z) = VV U (τ z₀) := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (PP_open h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hε), (hτ z₀ hz).eventually_mem (ball_mem_nhds (τ z₀) hε)] with z g1 g2
  have h2 : ∀ t ∈ ball (τ z₀) ε, PP m z ς t := fun t ht => h1 (z, t) (by
    rw [mem_ball, Prod.dist_eq]; exact max_lt g1 ht)
  exact ⟨h2 _ (mem_ball_self hε), h2 _ g2, fun H => VV_const H (convex_ball _ _).isPreconnected h2 g2 (mem_ball_self hε)⟩

/-- **The period between two moving positive points is carried along by the dual flat fields.** -/
theorem Per_const {m : ℕ} {S : Set (RV n)} (hr : S ⊆ RegR n) (hc : Convex ℝ S) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {τ₁ τ₂ : RV n → ℝ}
    (c₁ : ContinuousOn τ₁ S) (c₂ : ContinuousOn τ₂ S) (p₁ : ∀ z ∈ S, PP m z ς (τ₁ z)) (p₂ : ∀ z ∈ S, PP m z ς (τ₂ z)) {L : RV n → RV n} (hL : RF (-1) m L S)
    {a b : RV n} (ha : a ∈ S) (hb : b ∈ S) : Per m a θ (τ₁ a) (τ₂ a) (L a) = Per m b θ (τ₁ b) (τ₂ b) (L b) := by
  refine hc.isPreconnected.induction₂' (fun a b => Per m a θ (τ₁ a) (τ₂ a) (L a) = Per m b θ (τ₁ b) (τ₂ b) (L b)) (fun z₀ h0 => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) ha hb
  obtain ⟨η, hη, h1⟩ := loc_const (p₁ z₀ h0) (p₂ z₀ h0)
  have h2 : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, |(z₀ + t • (z - z₀)) k ^ 2 - z₀ k ^ 2| < η := by
    obtain ⟨ε, hε, h3⟩ : ∃ ε > 0, ∀ y ∈ ball z₀ ε, ∀ k, |y k ^ 2 - z₀ k ^ 2| < η := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun k => by
      have h4 : Continuous fun y : RV n => |y k ^ 2 - z₀ k ^ 2| := by fun_prop
      exact h4.continuousAt.eventually (gt_mem_nhds (by simpa using hη)))
    filter_upwards [ball_mem_nhds z₀ hε] with z hz t ht
    exact h3 _ ((convex_ball z₀ ε).add_smul_sub_mem (mem_ball_self hε) hz ht)
  filter_upwards [PP_move h0 c₁ (p₁ z₀ h0), PP_move h0 c₂ (p₂ z₀ h0), h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h3 hz
  have e0 : z₀ + (0 : ℝ) • (z - z₀) = z₀ := by simp
  have e1 : z₀ + (1 : ℝ) • (z - z₀) = z := by simp
  have P0 := PrU_pd m z₀ (L z₀) hθ hς
  have P1 := PrU_pd m z (L z) hθ hς
  have h4 := h1 (fun t => z₀ + t • (z - z₀)) (fun t => L (z₀ + t • (z - z₀))) (z - z₀) θ (hL.seg hr hc h0 hz) h3 (PrU m z₀ (L z₀) θ) (PrU m z (L z) θ)
    (by simp only [e0]; exact P0) (by simp only [e1]; exact P1) (by simp only [e0]; exact p₁ z₀ h0) (by simp only [e0]; exact p₂ z₀ h0) (by simp only [e1]; exact a1) (by simp only [e1]; exact b1)
  have h5 : Per m z₀ θ (τ₁ z₀) (τ₂ z₀) (L z₀) = Per m z θ (τ₁ z) (τ₂ z) (L z) := by
    unfold Per; rw [a3 P1, b3 P1, h4]
  exact ⟨h5, h5.symm⟩

/-- **The period vector is a flat field.** -/
theorem Per_flat {m : ℕ} {S : Set (RV n)} (hS : IsOpen S) (hr : S ⊆ RegR n) (hc : Convex ℝ S) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {τ₁ τ₂ : RV n → ℝ}
    (c₁ : ContinuousOn τ₁ S) (c₂ : ContinuousOn τ₂ S) (p₁ : ∀ z ∈ S, PP m z ς (τ₁ z)) (p₂ : ∀ z ∈ S, PP m z ς (τ₂ z)) {w : RV n → RV n} (hw : RF 1 m w S)
    {z₀ : RV n} (h0 : z₀ ∈ S) (h : ∀ l, Per m z₀ θ (τ₁ z₀) (τ₂ z₀) l = bpR l (w z₀)) {z : RV n} (hz : z ∈ S) (l : RV n) : Per m z θ (τ₁ z) (τ₂ z) l = bpR l (w z) := by
  obtain ⟨L, h3, h4⟩ := rf_exists (-1) m hS hc hr hz l
  have h5 := RF.pair hc h4 hw h0 hz
  rw [← h3, h5, ← h, Per_const hr hc hθ hς c₁ c₂ p₁ p₂ h4 hz h0]

end DNPOS
