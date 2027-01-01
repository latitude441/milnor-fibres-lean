/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InvOfInj
public import Library.MilnorTools.NearRoot
public import Library.MilnorTools.PlanCloses
public import Library.MilnorTools.CoordSelf
public import Library.MilnorTools.CellSmul
public import Library.MilnorTools.BasisApply

@[expose] public section

/-!
# One wall of a cell has one neighbour

HAND PROOF. `Q` is the flat map of `W` for an even `m ≥ 2`, `Z` a cell (a component of the set of the regular points with a real value of `Q`), and `K` its image, an open cone. On the tube over `K` there is a section `G` of `Q`, continuous up to the closure. Let `η` be a point of an open wall `l = 0` of `K`.
(1) One node (`isq1`): for a group with one node the flat map is `z ↦ ± z^(m+1)`; the system is checked by differentiation.
(2) At a point of the mirror of `b`, the differential of `Q` kills `b`, and its values are orthogonal to `b` (`dQ_b`, `dQ_im`; the second one by the reflection in `b`).
(3) `wall_perp`, `one_mirror`: let the limit point `G(η)` be on the mirror of `b`. For `u` with `l(u) = 0`, `G` is holomorphic along `η + t u`, and `Q G = id`; so `u` is a value of the differential of `Q` at `G(η)`, and by (2) `(b, u) = 0`. So `b` is a multiple of the normal of the wall. Two different positive roots are not proportional, so `G(η)` is on exactly one mirror.
(4) `chart1`: near a point on exactly one mirror, the normal form of `Q` has the one-node group of (1) as its only component: with a local chart `Θ`, `Q = Θ + (c (b, Θ)^(m+1) - (b, Θ)) b`. For a simple root this is the general normal form, and the group moves the general case to this one.
(5) `turns`: so in the chart, a half turn of the value of `Q` around the wall is a turn of the coordinate `(b, Θ)` by the angle divided by `m + 1`. For all wall points `v` near `η` and small `a > 0`, this gives a continuous path `L(v, a, θ)` in the regular points with `Q L = v + a e^(-iθ) y`.
(6) `near_wall`: at `θ = π` the values are real, and the set of the pairs `(v, a)` is convex, so all the ends are in one cell. So all wall points near `η` have a half turn to one and the same cell. The target is unique (`half_uniq`), by the uniqueness of lifts of paths under `Q`.
(7) `onewall`: the wall is connected and the target is locally constant on it, so the wall has one neighbour.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


set_option maxHeartbeats 1000000

section

namespace OW

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open EVEN (deg ep IsQ Rg)

open CLHREAL (PR mem_PR simple_PR pr_cv)

section One

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (χ : Bicolouring cs) {m : ℕ} {o : B}

theorem gf_oo (cs : CoxeterSystem M W) (o : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot o) (simpleRoot o) = 1 := NFORM.one_PR cs (simple_PR cs o)

theorem pr_o (cs : CoxeterSystem M W) {o : B} (ho : ∀ j, j = o) (z : B → ℂ) : pr M (simpleRoot o) z = z o := by
  rw [CLFOLDOPP.pr_apply, EVEN.sum1 ho, gf_oo cs]; simp

theorem root_o (ho : ∀ j, j = o) {b : B →₀ ℝ} (hb : b ∈ PR cs) : b = simpleRoot o := by
  have h0 : b = b o • simpleRoot o := by
    ext j; rw [ho j]; simp [simpleRoot]
  have h1 := NFORM.one_PR cs hb
  have h2 : 0 ≤ b o := ((mem_PR cs).1 hb).2 o
  rw [h0] at h1
  simp only [map_smul, LinearMap.smul_apply, gf_oo cs, smul_eq_mul, mul_one] at h1
  have h3 : b o = 1 := by nlinarith
  rw [h0, h3, one_smul]

theorem lbl_o (ho : ∀ j, j = o) (u : Lbl cs) (hu : IsNonneg u.1) : u.1 = simpleRoot o :=
  root_o (cs := cs) ho ((mem_PR cs).2 ⟨EV6.apos_roots cs u.2, hu⟩)

theorem lbl_ex (cs : CoxeterSystem M W) (o : B) : ∃ u : Lbl cs, u.1 = simpleRoot o ∧ IsNonneg u.1 := by
  have h := (mem_PR cs).1 (simple_PR cs o)
  exact ⟨⟨simpleRoot o, by simp only [aPos, Set.Finite.mem_toFinset, Set.mem_setOf_eq]; simp [h.2]; exact Or.inl ⟨1, o, by simp⟩⟩, rfl, h.2⟩

theorem rg_o (ho : ∀ j, j = o) {z : B → ℂ} : z ∈ Rg cs ↔ z o ≠ 0 := by
  constructor
  · intro h
    obtain ⟨u, h1, h2⟩ := lbl_ex cs o
    have := h u h2
    rwa [h1, pr_o cs ho] at this
  · intro h u hu
    rw [lbl_o ho u hu, pr_o cs ho]; exact h

/-- the group acts by signs -/
theorem act_o (ho : ∀ j, j = o) (g : W) : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ z, EVEN.wC cs g z = e • z := by
  induction g using cs.simple_induction_left with
  | one => exact ⟨1, Or.inl rfl, fun z => by rw [EV6.wC_one, one_smul]⟩
  | mul_simple_left w j ih =>
    obtain ⟨e, he, h⟩ := ih
    refine ⟨-e, by rcases he with rfl | rfl <;> simp, fun z => ?_⟩
    rw [EV6.wC_mul, h]
    funext k
    have h1 := EV6.pr_sj_self cs j (e • z)
    rw [ho j, pr_o cs ho, pr_o cs ho] at h1
    rw [ho k, ho j, h1]; simp

/-- the flat map -/
noncomputable def Q1 (χ : Bicolouring cs) (m : ℕ) (o : B) (z : B → ℂ) : B → ℂ := fun _ => (ep χ m o : ℂ) * z o ^ (m + 1)

theorem ep_sq (χ : Bicolouring cs) (m : ℕ) (o : B) : ep χ m o * ep χ m o = 1 := by
  unfold EVEN.ep; split_ifs
  · rw [← mul_pow]; norm_num
  · norm_num

theorem deg_o (ho : ∀ j, j = o) (he : Even m) : deg χ m = m + 1 := by
  unfold EVEN.deg; rw [EVEN.ord2 χ ho, Nat.div_mul_cancel he.two_dvd]

theorem dQ1 (z : B → ℂ) (c : ℂ) (n : ℕ) : HasFDerivAt (fun z : B → ℂ => c * z o ^ (n + 1)) ((c * ((n + 1 : ℕ) * z o ^ n)) • (ContinuousLinearMap.proj o : (B → ℂ) →L[ℂ] ℂ)) z := by
  have h := ((hasFDerivAt_apply (𝕜 := ℂ) o z).pow (n + 1)).const_mul c
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp; ring

theorem sol1 (ho : ∀ j, j = o) (hm : 1 ≤ m) {z₀ : B → ℂ} (hz : z₀ o ≠ 0) : IsSolm cs χ m (fun z => (ep χ m o : ℂ) * z o ^ (m + 1)) z₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hne : ∀ᶠ z : B → ℂ in 𝓝 z₀, z o ≠ 0 := (continuous_apply o).continuousAt.eventually_ne hz
  refine ⟨(analyticAt_const.mul (((ContinuousLinearMap.proj o : (B → ℂ) →L[ℂ] ℂ).analyticAt _).pow _)), ?_⟩
  filter_upwards [hne] with z h
  set c : ℂ := (ep χ (k + 1) o : ℂ)
  have h1 : ∀ w : B → ℂ, fderiv ℂ (fun z : B → ℂ => c * z o ^ (k + 1 + 1)) w = (c * ((k + 1 + 1 : ℕ) * w o ^ (k + 1))) • (ContinuousLinearMap.proj o : (B → ℂ) →L[ℂ] ℂ) := fun w => (dQ1 w c (k + 1)).fderiv
  refine ⟨fun ξ η => ?_, ?_⟩
  · have h2 : (fun w : B → ℂ => fderiv ℂ (fun z : B → ℂ => c * z o ^ (k + 1 + 1)) w η) = fun w => (c * (k + 1 + 1 : ℕ) * η o) * w o ^ (k + 1) := by
      funext w; rw [h1]; simp; ring
    rw [h2, (dQ1 z _ k).fderiv]
    obtain ⟨u, hu1, hu2⟩ := lbl_ex cs o
    rw [Fintype.sum_eq_single u (fun v hv => if_neg fun hv' => hv (Subtype.ext ((lbl_o ho v hv').trans hu1.symm))), if_pos hu2, hu1, h1]
    simp only [pr_o cs ho, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have h3 : cv (simpleRoot o : B →₀ ℝ) o = 1 := by simp [cv, simpleRoot]
    rw [h3]; field_simp; ring
  · rw [h1, EVEN.ord2 χ ho]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    push_cast; ring

/-- **the flat map of a group with one node** -/
theorem isq1 (ho : ∀ j, j = o) (hm : 1 ≤ m) (he : Even m) : IsQ cs χ m (Q1 χ m o) := by
  have hep : (ep χ m o : ℂ) * ep χ m o = 1 := by exact_mod_cast ep_sq χ m o
  have hep0 : (ep χ m o : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hep
  have hd := deg_o χ ho he
  have hD : ∀ z, HasFDerivAt (Q1 χ m o) (ContinuousLinearMap.pi fun _ : B => ((ep χ m o : ℂ) * ((m + 1 : ℕ) * z o ^ m)) • (ContinuousLinearMap.proj o : (B → ℂ) →L[ℂ] ℂ)) z := fun z =>
    hasFDerivAt_pi.2 fun _ => dQ1 z _ m
  have hI : ∀ z, (fderiv ℂ (Q1 χ m o) z).IsInvertible ↔ z ∈ Rg cs := fun z => by
    rw [(hD z).fderiv, rg_o (cs := cs) ho]
    constructor
    · rintro ⟨E, hE⟩ h0
      have h1 : E (fun _ => 1) = 0 := by
        rw [← ContinuousLinearEquiv.coe_coe, hE]; funext j
        have : m ≠ 0 := by omega
        simp [h0, this]
      have h2 := E.injective (h1.trans (map_zero E).symm)
      exact one_ne_zero (congrFun h2 o)
    · intro h0
      have hc : (ep χ m o : ℂ) * ((m + 1 : ℕ) * z o ^ m) ≠ 0 := mul_ne_zero hep0 (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)) (pow_ne_zero _ h0))
      refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc), ContinuousLinearMap.ext fun v => funext fun j => ?_⟩
      rw [ho j]; rfl
  have hS : ∀ z ∈ Rg cs, ∀ i, IsSolm cs χ m (fun z => Q1 χ m o z i) z := fun z hz i => sol1 χ ho hm ((rg_o (cs := cs) ho).1 hz)
  refine ⟨fun z => ?_, fun c z => ?_, ⟨1, one_pos, fun z => ?_⟩, fun g z => ?_, fun z => ?_, hI, fun z₀ hz f => ⟨fun hf => ?_, ?_⟩, ?_⟩
  · exact AnalyticAt.pi fun _ => (analyticAt_const.mul (((ContinuousLinearMap.proj o : (B → ℂ) →L[ℂ] ℂ).analyticAt _).pow _))
  · funext i; simp only [Q1, Pi.smul_apply, smul_eq_mul, hd]; ring
  · have h1 : ‖(ep χ m o : ℂ)‖ = 1 := by
      have := congrArg norm hep
      rw [norm_mul, norm_one] at this
      nlinarith [norm_nonneg (ep χ m o : ℂ)]
    have h2 : ‖z‖ ≤ ‖z o‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by rw [ho j]
    have h3 := norm_le_pi_norm (Q1 χ m o z) o
    simp only [Q1, norm_mul, h1, one_mul, norm_pow] at h3
    rw [one_mul, hd]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans h3
  · obtain ⟨e, h1, h2⟩ := act_o (cs := cs) ho g
    rw [h2, h2]
    have h3 : e ^ (m + 1) = e := by
      rcases h1 with rfl | rfl
      · simp
      · rw [pow_succ, he.neg_one_pow, one_mul]
    funext i
    simp only [Q1, Pi.smul_apply, smul_eq_mul, mul_pow, h3]; ring
  · funext i; simp [Q1]
  · exact SOLM.sol_span cs χ m hz hf (hS z₀ hz) ((hI z₀).2 hz)
  · rintro ⟨c, hc⟩
    refine SOLM.isSol_congr cs χ m (f := fun z => c o * Q1 χ m o z o + 0 * Q1 χ m o z o) ?_ (SOLM.isSol_lin cs χ m (hS z₀ hz o) (hS z₀ hz o) (c o) 0).1
    filter_upwards [hc] with z h
    rw [h, EVEN.sum1 ho]; ring
  · rintro z ⟨v, rfl, hv⟩ j
    have h1 := hv o
    rw [pr_o cs ho] at h1
    have h2 : 0 < v o := h1
    rw [ho j, pr_o cs ho]
    have h3 : Q1 χ m o (EVEN.rc v) o = ((ep χ m o * v o ^ (m + 1) : ℝ) : ℂ) := by simp [Q1, EVEN.rc]
    rw [h3, Complex.ofReal_re, ← mul_assoc, ep_sq, one_mul]
    exact pow_pos h2 _

end One

end OW

end

section

namespace OW

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open EVEN (deg ep IsQ Rg rc TK Kc)

open CLHREAL (PR mem_PR simple_PR pr_cv wC)

open EV6 (Sec Rp)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

theorem equi' (hQ : IsQ cs χ m Q) (g : W) (z : B → ℂ) : Q (wC cs g z) = wC cs g (Q z) := by
  rw [← EV6.wC_eq, ← EV6.wC_eq]; exact hQ.equi g z

theorem rg_pr {z : B → ℂ} : z ∈ Rg cs ↔ ∀ b ∈ PR cs, pr M b z ≠ 0 := by
  constructor
  · intro h b hb
    have h1 := (mem_PR cs).1 hb
    obtain ⟨⟨w, i, hw⟩, hn⟩ := h1
    refine h ⟨b, ?_⟩ hn
    unfold aPos; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; exact Or.inl ⟨⟨(w, i), hw⟩, hn⟩
  · intro h u hu
    exact h _ ((mem_PR cs).2 ⟨EV6.apos_roots cs u.2, hu⟩)

/-- the differential of `Q` at a point of the mirror of `b` kills `b` -/
theorem dQ_b (hQ : IsQ cs χ m Q) (hm : 1 ≤ m) {z₀ : B → ℂ} {b : B →₀ ℝ} (hb : b ∈ PR cs) (h0 : pr M b z₀ = 0) : fderiv ℂ Q z₀ (cv b) = 0 := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  funext i
  have h1 : ∀ z ∈ Rg cs, IsSolm cs χ m (fun z => Q z i) z := fun z hz => (hQ.sol z hz _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => by simp [Pi.single_apply]⟩
  have h2 := TUBEM.perp cs hm hω (fun z => analyticAt_pi_iff.1 (hQ.ana z) i) h1 hb h0
  have h3 := (hasFDerivAt_pi'.1 (hQ.ana z₀).differentiableAt.hasFDerivAt i).fderiv
  rw [h3] at h2
  exact h2

/-- the values of this differential are orthogonal to `b` -/
theorem dQ_im (hQ : IsQ cs χ m Q) (hm : 1 ≤ m) {z₀ : B → ℂ} {b : B →₀ ℝ} (hb : b ∈ PR cs) (h0 : pr M b z₀ = 0) (v : B → ℂ) : pr M b (fderiv ℂ Q z₀ v) = 0 := by
  have hs := NFORM.wC_refl cs hb
  have hz : wC cs (rootRefl cs b) z₀ = z₀ := by rw [hs, h0]; simp
  have hd := (hQ.ana z₀).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun z => Q (wC cs (rootRefl cs b) z)) ((fderiv ℂ Q z₀).comp (wC cs (rootRefl cs b))) z₀ :=
    HasFDerivAt.comp z₀ (by rw [hz]; exact hd) (wC cs (rootRefl cs b)).hasFDerivAt
  have h2 : HasFDerivAt (fun z => Q (wC cs (rootRefl cs b) z)) ((wC cs (rootRefl cs b)).comp (fderiv ℂ Q z₀)) z₀ := by
    have : (fun z => Q (wC cs (rootRefl cs b) z)) = fun z => wC cs (rootRefl cs b) (Q z) := funext fun z => equi' hQ _ z
    rw [this]; exact (wC cs (rootRefl cs b)).hasFDerivAt.comp z₀ hd
  have h3 := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => pr M b (L v)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [hs, hs, map_sub, map_smul, dQ_b hQ hm hb h0, smul_zero, sub_zero, map_sub, map_smul, pr_cv, NFORM.one_PR cs hb] at h3
  simp only [smul_eq_mul, Complex.ofReal_one, mul_one] at h3
  linear_combination h3 / 2

variable {K : Set (B → ℝ)} {G : (B → ℂ) → B → ℂ} {η y : B → ℝ} {l : (B → ℝ) →ₗ[ℝ] ℝ} {ε : ℝ}

/-- the closed half ball at an open wall is in the closed cone -/
theorem half_cl (hε : 0 < ε) (hK : ∀ v, ‖v - η‖ < ε → (v ∈ K ↔ 0 < l v)) (hy : 0 < l y) {v : B → ℝ} (hv : ‖v - η‖ < ε) (h0 : 0 ≤ l v) : v ∈ closure K := by
  have hc : Tendsto (fun s : ℝ => v + s • y) (𝓝[>] 0) (𝓝 v) := by
    have : Continuous fun s : ℝ => v + s • y := by fun_prop
    have h := this.tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖(v + s • y) - η‖ < ε := by
    have h1 : Tendsto (fun s : ℝ => ‖(v + s • y) - η‖) (𝓝[>] 0) (𝓝 ‖v - η‖) := (hc.sub_const η).norm
    exact h1.eventually_lt_const hv
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hn, self_mem_nhdsWithin] with s h1 h2
  rw [hK _ h1, map_add, map_smul, smul_eq_mul]
  have := mul_pos (show (0 : ℝ) < s from h2) hy
  linarith

/-- **each root of a mirror through the limit point is orthogonal to the wall** -/
theorem wall_perp (hQ : IsQ cs χ m Q) (hm : 1 ≤ m) (S : Sec (Rg cs) Q K G) (hη : l η = 0) (hy : 0 < l y) (hε : 0 < ε) (hK : ∀ v, ‖v - η‖ < ε → (v ∈ K ↔ 0 < l v))
    {b : B →₀ ℝ} (hb : b ∈ PR cs) (h0 : pr M b (G (rc η)) = 0) {u : B → ℝ} (hu : l u = 0) : pr M b (rc u) = 0 := by
  let Ω : Set ℂ := {t | ‖t‖ * ‖u‖ < ε}
  have hΩ : IsOpen Ω := isOpen_lt (by fun_prop) continuous_const
  have h0Ω : (0 : ℂ) ∈ Ω := by show ‖(0 : ℂ)‖ * ‖u‖ < ε; simpa using hε
  have hin : ∀ t ∈ Ω, rc η + t • rc u ∈ closure (TK K) := fun t ht => by
    rw [EV6.cl_TK]
    show Rp (rc η + t • rc u) ∈ closure K
    have e : Rp (rc η + t • rc u) = η + t.re • u := by
      rw [EV6.Rp_add, EV6.Rp_smul, EV6.Rp_rc, EV6.Rp_rc, EV6.Ip_rc]; simp
    rw [e]
    refine half_cl hε hK hy ?_ (by rw [map_add, map_smul, hη, hu]; simp)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm t) (norm_nonneg u)).trans_lt ht
  have hd : DifferentiableAt ℂ (fun t : ℂ => G (rc η + t • rc u)) 0 := (S.hol hΩ hin).differentiableAt (hΩ.mem_nhds h0Ω)
  have e0 : G (rc η + (0 : ℂ) • rc u) = G (rc η) := by rw [zero_smul, add_zero]
  have h1 : HasDerivAt (fun t : ℂ => Q (G (rc η + t • rc u))) (fderiv ℂ Q (G (rc η)) (deriv (fun t : ℂ => G (rc η + t • rc u)) 0)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℂ) (l := Q) ?_ hd.hasDerivAt
    rw [e0]; exact (hQ.ana _).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => rc η + t • rc u) (rc u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (rc u)).const_add (rc η)
  have h3 : (fun t : ℂ => Q (G (rc η + t • rc u))) =ᶠ[𝓝 0] fun t => rc η + t • rc u := by
    filter_upwards [hΩ.mem_nhds h0Ω] with t ht
    exact S.q' (EV6.Q_cont hQ) (hin t ht)
  rw [← (h1.unique (h2.congr_of_eventuallyEq h3))]
  exact dQ_im hQ hm hb h0 _

/-- **the limit point over an open wall is on exactly one mirror**, and the wall is in its image -/
theorem one_mirror (hQ : IsQ cs χ m Q) (hm : 1 ≤ m) (S : Sec (Rg cs) Q K G) (hη : l η = 0) (hy : 0 < l y) (hε : 0 < ε) (hK : ∀ v, ‖v - η‖ < ε → (v ∈ K ↔ 0 < l v))
    (hG : G (rc η) ∉ Rg cs) : ∃ b ∈ PR cs, (∀ b' ∈ PR cs, pr M b' (G (rc η)) = 0 ↔ b' = b) ∧ (∀ u, l u = 0 → pr M b (rc u) = 0) ∧ pr M b (rc y) ≠ 0 := by
  rw [rg_pr] at hG
  push Not at hG
  obtain ⟨b, hb, h0⟩ := hG
  have key : ∀ b ∈ PR cs, pr M b (G (rc η)) = 0 → ∀ v : B → ℝ, pr M b (rc v) = ((l v / l y : ℝ) : ℂ) * pr M b (rc y) := fun b hb h0 v => by
    have h1 := wall_perp hQ hm S hη hy hε hK hb h0 (u := v - (l v / l y) • y) (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy.ne', sub_self])
    have h2 : rc v = rc (v - (l v / l y) • y) + ((l v / l y : ℝ) : ℂ) • rc y := by
      rw [← EV6.rc_smul, ← EV6.rc_add, sub_add_cancel]
    rw [h2, map_add, h1, zero_add, map_smul, smul_eq_mul]
  have ne : ∀ b ∈ PR cs, pr M b (G (rc η)) = 0 → pr M b (rc y) ≠ 0 := fun b hb h0 h => by
    have h1 := key b hb h0 (fun i => b i)
    rw [h, mul_zero] at h1
    have h2 : (rc fun i => b i) = cv b := rfl
    rw [h2, pr_cv, NFORM.one_PR cs hb] at h1
    simp at h1
  refine ⟨b, hb, fun b' hb' => ⟨fun h0' => ?_, fun h => h ▸ h0⟩, fun u hu => wall_perp hQ hm S hη hy hε hK hb h0 hu, ne b hb h0⟩
  by_contra hne
  obtain ⟨x, hx, hx'⟩ := NFORM.prop_PR cs hb hb' fun h => hne h.symm
  have hz : ∀ v : B → ℝ, pr M b (rc v) = 0 → pr M b' (rc v) = 0 := fun v h => by
    rw [key b hb h0] at h
    have h1 := (mul_eq_zero.1 h).resolve_right (ne b hb h0)
    rw [key b' hb' h0', h1, zero_mul]
  refine hx' ?_
  have hre : ∀ (b : B →₀ ℝ) (v : B → ℝ), (pr M b (rc v)).im = 0 := fun b v => by rw [EV6.pr_rc]; exact Complex.ofReal_im _
  rw [EV6.ri_eq x, map_add, map_smul, smul_eq_mul] at hx ⊢
  have h1 := congrArg Complex.re hx
  have h2 := congrArg Complex.im hx
  simp [hre] at h1 h2
  rw [hz _ (Complex.ext h1 (hre _ _)), hz _ (Complex.ext h2 (hre _ _))]; simp

end Two

end OW

end

section

namespace OW

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVEN (deg ep IsQ Rg rc TK Kc)

open CLHREAL (PR mem_PR simple_PR pr_cv wC pr_wC wC_inv wC_inv' wC_cv pb pb_or pb_mem pr_neg)

open FUSSLINK (pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Three

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- the one-node set as the only component -/
theorem comps1 (i : B) : Comps M (Finset.univ.erase i) (fun _ : Fin 1 => ({i} : Set B)) := by
  refine ⟨fun j => by simp, fun j k h => absurd (Subsingleton.elim j k) h, fun j k h => absurd (Subsingleton.elim j k) h, fun _ => ?_⟩
  haveI : Unique ({i} : Set B) := Set.uniqueSingleton i
  haveI : Subsingleton ({i} : Set B) := inferInstance
  haveI : Nonempty ({i} : Set B) := ⟨⟨i, rfl⟩⟩
  exact ⟨inferInstance, ⟨SimpleGraph.Preconnected.of_subsingleton⟩⟩

/-- a positive root with support in one node is the simple root -/
theorem supp1 {i : B} {b : B →₀ ℝ} (hb : b ∈ PR cs) (h : ∀ j, j ≠ i → b j = 0) : b = simpleRoot i := by
  have h0 : b = b i • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [simpleRoot]
    · simp [simpleRoot, h j hj, Finsupp.single_apply, Ne.symm hj]
  have h1 := NFORM.one_PR cs hb
  have h2 : 0 ≤ b i := ((mem_PR cs).1 hb).2 i
  rw [h0] at h1
  simp only [map_smul, LinearMap.smul_apply, gf_oo cs, smul_eq_mul, mul_one] at h1
  have h3 : b i = 1 := by nlinarith
  rw [h0, h3, one_smul]

/-- the chart at a point whose only mirror is that of a simple root -/
theorem chart0 (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) (hQ : IsQ cs χ m Q) {z₀ : B → ℂ} {i : B} (hz : ∀ b ∈ PR cs, pr M b z₀ = 0 ↔ b = simpleRoot i) :
    ∃ (Θ : (B → ℂ) → B → ℂ) (c : ℂ), AnalyticAt ℂ Θ z₀ ∧ Θ z₀ = Q z₀ ∧ (fderiv ℂ Θ z₀).IsInvertible ∧
      ∀ᶠ z in 𝓝 z₀, Q z = Θ z + (c * pr M (simpleRoot i) (Θ z) ^ (m + 1) - pr M (simpleRoot i) (Θ z)) • cv (simpleRoot i) := by
  obtain ⟨P, hP, hi, hPi⟩ : ∃ P : Fin 1 → Set B, Comps M (Finset.univ.erase i) P ∧ (∀ j, i ∈ P j) ∧ ∀ j, ∀ k ∈ P j, k = i := ⟨_, comps1 i, fun _ => rfl, fun _ _ h => h⟩
  let o : P 0 := ⟨i, hi 0⟩
  have ho : ∀ j : P 0, j = o := fun j => Subtype.ext (hPi 0 _ j.2)
  obtain ⟨⟨π, hπ⟩, h1⟩ := NFORM.unitProof_NFORM B W M cs hM χ m hm he Q (NFORM.isq_of hQ) (Finset.univ.erase i) 1 P hP
  let Q' : ∀ j, (P j → ℂ) → P j → ℂ := fun j => Q1 (pchi χ (P j)) m ⟨i, hi j⟩
  have hQ' : ∀ j, NFORM.IsQ (pcs cs (P j)) (pchi χ (P j)) m (Q' j) := fun j => NFORM.isq_of (isq1 (pchi χ (P j)) (fun k => Subtype.ext (hPi j _ k.2)) hm he)
  have hz' : ∀ b ∈ PR cs, pr M b z₀ = 0 ↔ ∀ j ∈ Finset.univ.erase i, b j = 0 := fun b hb => by
    rw [hz b hb]
    constructor
    · rintro rfl j hj
      simp [simpleRoot, Finsupp.single_apply, (Finset.ne_of_mem_erase hj).symm]
    · intro h
      exact supp1 hb fun j hj => h j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  obtain ⟨⟨Θ, lam, hN⟩, -⟩ := h1 π hπ Q' hQ' z₀ hz'
  refine ⟨Θ, (ep (pchi χ (P 0)) m o : ℂ), hN.ana, hN.val, hN.inv, ?_⟩
  filter_upwards [hN.comp 0, hN.flat] with z h2 h3
  set a := pr M (simpleRoot i) (Θ z)
  have h4 : pr M (simpleRoot i) (Q z) = (ep (pchi χ (P 0)) m o : ℂ) * a ^ (m + 1) := by
    rw [← hπ 0 o (Q z), h2, pr_o (pcs cs (P 0)) ho]
    show (ep (pchi χ (P 0)) m o : ℂ) * (π 0 (Θ z)) o ^ (m + 1) = _
    rw [← pr_o (pcs cs (P 0)) ho (π 0 (Θ z)), hπ 0 o (Θ z)]
  refine sub_eq_zero.1 (NFORM.nondeg cs fun k => ?_)
  have h5 := h3 (simpleRoot k - gf (simpleRoot i) (simpleRoot k) • simpleRoot i) (fun j hj => by
    have hj' : j = i := by simpa using hj
    rw [hj', map_sub, map_smul, gf_oo cs]; simp)
  have h6 : ∀ x : B → ℂ, pr M (simpleRoot k - gf (simpleRoot i) (simpleRoot k) • simpleRoot i) x = pr M (simpleRoot k) x - (gf (simpleRoot i) (simpleRoot k) : ℂ) * pr M (simpleRoot i) x := fun x => by
    simp only [CLFOLDOPP.pr_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [h6, h6, h4] at h5
  rw [map_sub, map_add, map_smul, pr_cv, NFORM.gf_comm (simpleRoot k), smul_eq_mul]
  linear_combination h5

/-- **the chart at a point of exactly one mirror** -/
theorem chart1 (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) (hQ : IsQ cs χ m Q) {z₀ : B → ℂ} {b : B →₀ ℝ} (hb : b ∈ PR cs) (hz : ∀ b' ∈ PR cs, pr M b' z₀ = 0 ↔ b' = b) :
    ∃ (Θ : (B → ℂ) → B → ℂ) (c : ℂ), AnalyticAt ℂ Θ z₀ ∧ Θ z₀ = Q z₀ ∧ (fderiv ℂ Θ z₀).IsInvertible ∧
      ∀ᶠ z in 𝓝 z₀, Q z = Θ z + (c * pr M b (Θ z) ^ (m + 1) - pr M b (Θ z)) • cv b := by
  obtain ⟨⟨g, i, hg⟩, hbn⟩ := (mem_PR cs).1 hb
  have hg' : σ g (simpleRoot i) = b := hg
  have hz1 : ∀ b' ∈ PR cs, pr M b' (wC cs g⁻¹ z₀) = 0 ↔ b' = simpleRoot i := fun b' hb' => by
    rw [pr_wC, inv_inv]
    constructor
    · intro h
      have h1 : σ g b' ∈ roots cs := by
        obtain ⟨⟨g', j, hj⟩, -⟩ := (mem_PR cs).1 hb'
        refine ⟨g * g', j, ?_⟩
        rw [F16.Glue.geometricRepresentation_mul_apply]; exact congrArg _ hj
      have h2 := pb_mem cs h1
      have h3 : pr M (pb (σ g b')) z₀ = 0 := by
        rcases pb_or (σ g b') with e | e <;> rw [e]
        · exact h
        · rw [pr_neg, h, neg_zero]
      have h4 := (hz _ h2).1 h3
      have inj : ∀ x y, σ g x = σ g y → x = y := fun x y h => by
        have := congrArg (σ g⁻¹) h
        rwa [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, map_one] at this
      rcases pb_or (σ g b') with e | e <;> rw [e] at h4
      · exact inj _ _ (h4.trans hg'.symm)
      · exfalso
        have h5 : b' = -simpleRoot i := inj _ _ (by rw [map_neg, hg', ← h4, neg_neg])
        have h6 := ((mem_PR cs).1 hb').2 i
        rw [h5] at h6; simp [simpleRoot] at h6; linarith
    · rintro rfl; rw [hg']; exact (hz b hb).2 rfl
  obtain ⟨Θ, c, a1, a2, a3, a4⟩ := chart0 hM hm he hQ hz1
  have hpr : ∀ x, pr M b (wC cs g x) = pr M (simpleRoot i) x := fun x => by
    rw [pr_wC, ← hg', ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, map_one]; rfl
  have hd := a1.differentiableAt.hasFDerivAt
  have hD : HasFDerivAt (fun z => wC cs g (Θ (wC cs g⁻¹ z))) ((wC cs g).comp ((fderiv ℂ Θ (wC cs g⁻¹ z₀)).comp (wC cs g⁻¹))) z₀ :=
    (wC cs g).hasFDerivAt.comp z₀ (hd.comp z₀ (wC cs g⁻¹).hasFDerivAt)
  refine ⟨fun z => wC cs g (Θ (wC cs g⁻¹ z)), c, ?_, ?_, ?_, ?_⟩
  · exact ((wC cs g).analyticAt _).comp (a1.comp ((wC cs g⁻¹).analyticAt _))
  · show wC cs g (Θ (wC cs g⁻¹ z₀)) = Q z₀
    rw [a2, equi' hQ, wC_inv']
  · rw [hD.fderiv]
    obtain ⟨E, hE⟩ := a3
    let e : ∀ g : W, (B → ℂ) ≃L[ℂ] (B → ℂ) := fun g => ContinuousLinearEquiv.equivOfInverse (wC cs g) (wC cs g⁻¹) (wC_inv cs g) (wC_inv' cs g)
    refine ⟨((e g⁻¹).trans E).trans (e g), ContinuousLinearMap.ext fun v => ?_⟩
    show wC cs g (E (wC cs g⁻¹ v)) = wC cs g (fderiv ℂ Θ (wC cs g⁻¹ z₀) (wC cs g⁻¹ v))
    rw [← hE]; rfl
  · have ht : Tendsto (wC cs g⁻¹) (𝓝 z₀) (𝓝 (wC cs g⁻¹ z₀)) := (wC cs g⁻¹).continuous.continuousAt
    filter_upwards [ht.eventually a4] with z h
    have h1 := congrArg (wC cs g) h
    rw [← equi' hQ, wC_inv', map_add, map_smul, wC_cv, hg'] at h1
    rw [h1, hpr]

end Three

end OW

end

section

namespace OW

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVEN (deg ep IsQ Rg rc TK Kc IsCell Xr Half CELLS)

open CLHREAL (PR mem_PR simple_PR pr_cv wC)

open EV6 (Sec Rp)

section Four

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- `Q` maps each mirror into itself -/
theorem mirb (hQ : IsQ cs χ m Q) {b : B →₀ ℝ} (hb : b ∈ PR cs) {z : B → ℂ} (h : pr M b z = 0) : pr M b (Q z) = 0 := by
  have hs := NFORM.wC_refl cs hb
  have h1 := equi' hQ (rootRefl cs b) z
  rw [hs z, h, mul_zero, zero_smul, sub_zero, hs] at h1
  have h2 := congrArg (pr M b) h1
  rw [map_sub, map_smul, pr_cv, NFORM.one_PR cs hb] at h2
  simp only [smul_eq_mul, Complex.ofReal_one, mul_one] at h2
  linear_combination h2 / 2

/-- the point of the turn in the chart: `x` = the coordinate along `b` at the start -/
noncomputable def pt (m : ℕ) (b : B →₀ ℝ) (y : B → ℝ) (β x : ℂ) (v : B → ℝ) (a θ : ℝ) : B → ℂ :=
  rc v + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc y + (Complex.exp (-(θ * Complex.I) / (m + 1 : ℕ)) * x - (a : ℂ) * Complex.exp (-(θ * Complex.I)) * β) • cv b

theorem nexp (θ : ℝ) : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _

theorem nexp' (n : ℕ) (θ : ℝ) : ‖Complex.exp (-(θ * Complex.I) / (n : ℕ))‖ = 1 := by
  rw [show -((θ : ℂ) * Complex.I) / (n : ℕ) = ((-θ / n : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _

variable {K : Set (B → ℝ)} {G : (B → ℂ) → B → ℂ} {η y : B → ℝ} {l : (B → ℝ) →ₗ[ℝ] ℝ} {ε : ℝ}

/-- **the half turns at all points of an open wall near `η`, with one formula** -/
theorem turns (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) (hQ : IsQ cs χ m Q) (S : Sec (Rg cs) Q K G) (hη : l η = 0) (hy : 0 < l y) (hε : 0 < ε) (hK : ∀ v, ‖v - η‖ < ε → (v ∈ K ↔ 0 < l v))
    (hG : G (rc η) ∉ Rg cs) : ∃ (δ : ℝ) (L : (B → ℝ) → ℝ → ℝ → B → ℂ), 0 < δ ∧
      ContinuousOn (fun p : (B → ℝ) × ℝ × ℝ => L p.1 p.2.1 p.2.2) ({v | l v = 0 ∧ ‖v - η‖ < δ} ×ˢ Set.Ioo 0 δ ×ˢ Set.univ) ∧
      ∀ v, l v = 0 → ‖v - η‖ < δ → ∀ a ∈ Set.Ioo 0 δ, v + a • y ∈ K ∧ L v a 0 = G (rc (v + a • y)) ∧
        ∀ θ, L v a θ ∈ Rg cs ∧ Q (L v a θ) = rc v + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc y := by
  obtain ⟨b, hb, hz, hw, hβ⟩ := one_mirror hQ hm S hη hy hε hK hG
  set z₀ := G (rc η) with hz0
  set β := pr M b (rc y) with hβd
  obtain ⟨Θ, c, a1, a2, ⟨E, hE⟩, a4⟩ := chart1 hM hm he hQ hb hz
  have hηK : η ∈ closure K := half_cl hε hK hy (by simpa using hε) hη.ge
  have hcl : ∀ v ∈ closure K, rc v ∈ closure (TK K) := fun v hv => by rw [EV6.cl_TK]; show Rp (rc v) ∈ closure K; rwa [EV6.Rp_rc]
  have hQz : Q z₀ = rc η := S.q' (EV6.Q_cont hQ) (hcl η hηK)
  have hst : HasStrictFDerivAt Θ (E : (B → ℂ) →L[ℂ] B → ℂ) z₀ := by rw [hE]; exact a1.hasStrictFDerivAt
  let e := hst.toOpenPartialHomeomorph Θ
  have hes : z₀ ∈ e.source := hst.mem_toOpenPartialHomeomorph_source
  have hec : ∀ z, e z = Θ z := fun z => rfl
  have hoff : ∀ᶠ z in 𝓝 z₀, ∀ b' ∈ PR cs, b' ≠ b → pr M b' z ≠ 0 := by
    refine (Finset.eventually_all (PR cs)).2 fun b' hb' => ?_
    by_cases h : b' = b
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [(pr M b').continuous.continuousAt.eventually_ne (mt (hz b' hb').1 h)] with z hz' _ using hz'
  have hΘ0 : e z₀ = rc η := by rw [hec, a2, hQz]
  have hsy : ContinuousAt e.symm (rc η) := by rw [← hΘ0]; exact e.continuousAt_symm (e.map_source hes)
  have hsy0 : e.symm (rc η) = z₀ := by rw [← hΘ0]; exact e.left_inv hes
  have hT : ∀ᶠ w in 𝓝 (rc η), w ∈ e.target ∧ (∀ b' ∈ PR cs, b' ≠ b → pr M b' (e.symm w) ≠ 0) ∧ Q (e.symm w) = Θ (e.symm w) + (c * pr M b (Θ (e.symm w)) ^ (m + 1) - pr M b (Θ (e.symm w))) • cv b := by
    have ht : Tendsto e.symm (𝓝 (rc η)) (𝓝 z₀) := by have := hsy.tendsto; rwa [hsy0] at this
    exact (e.open_target.eventually_mem (hΘ0 ▸ e.map_source hes)).and ((ht.eventually hoff).and (ht.eventually a4))
  obtain ⟨r, hr, hT⟩ := Metric.eventually_nhds_iff.1 hT
  let X : (B → ℝ) → ℝ → ℂ := fun v a => pr M b (Θ (G (rc (v + a • y))))
  have hGc : ContinuousWithinAt (fun v : B → ℝ => G (rc v)) (closure K) η := (S.ct (rc η) (hcl η hηK)).comp EV6.rc_cont.continuousWithinAt hcl
  have hprη : pr M b (rc η) = 0 := hw η hη
  let A : ℝ := ‖rc y‖ + ‖β‖ * ‖cv b‖ + 1
  have hA : 0 < A := by positivity
  let C : ℝ := ‖cv b‖ + 1
  have hC : 0 < C := by positivity
  have hX : ∀ᶠ v in 𝓝[closure K] η, G (rc v) ∈ e.source ∧ ContinuousAt Θ (G (rc v)) ∧ Q (G (rc v)) = Θ (G (rc v)) + (c * pr M b (Θ (G (rc v))) ^ (m + 1) - pr M b (Θ (G (rc v)))) • cv b ∧ ‖pr M b (Θ (G (rc v)))‖ < r / (4 * C) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, ‖pr M b (Θ z)‖ < r / (4 * C) := by
      have h2 : ContinuousAt (fun z => ‖pr M b (Θ z)‖) z₀ := ((pr M b).continuous.continuousAt.comp a1.continuousAt).norm
      refine h2.eventually_lt continuousAt_const ?_
      show ‖pr M b (Θ z₀)‖ < _
      rw [a2, hQz, hprη, norm_zero]; positivity
    exact hGc.tendsto.eventually ((e.open_source.eventually_mem hes).and ((a1.eventually_analyticAt.mono fun z h => h.continuousAt).and (a4.and h1)))
  obtain ⟨ρ, hρ, hX⟩ := Metric.mem_nhdsWithin_iff.1 hX
  let δ : ℝ := min (min (ε / 2) (ε / (2 * (‖y‖ + 1)))) (min (min (ρ / 2) (ρ / (2 * (‖y‖ + 1)))) (min (r / 4) (r / (4 * A))))
  have hy1 : 0 < ‖y‖ + 1 := by positivity
  have hδ : 0 < δ := by positivity
  have hsz : ∀ v : B → ℝ, ‖v - η‖ < δ → ∀ a ∈ Set.Ioo 0 δ, ∀ κ : ℝ, 0 < κ → δ ≤ κ / 2 → δ ≤ κ / (2 * (‖y‖ + 1)) → ‖(v + a • y) - η‖ < κ := fun v hv a ha κ hκ h1 h2 => by
    have h3 : ‖(v + a • y) - η‖ ≤ ‖v - η‖ + a * ‖y‖ := by
      rw [show v + a • y - η = (v - η) + a • y by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha.1]
    have h4 : a * (‖y‖ + 1) ≤ κ / 2 := by
      have := (ha.2.le.trans h2)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    nlinarith [ha.1, norm_nonneg y]
  have hd1 : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ ε / (2 * (‖y‖ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : δ ≤ ρ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd4 : δ ≤ ρ / (2 * (‖y‖ + 1)) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd5 : δ ≤ r / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd6 : δ ≤ r / (4 * A) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hin : ∀ v, l v = 0 → ‖v - η‖ < δ → ∀ a ∈ Set.Ioo 0 δ, v + a • y ∈ K := fun v h0 hv a ha => by
    rw [hK _ (hsz v hv a ha ε hε hd1 hd2), map_add, map_smul, h0, zero_add]
    exact mul_pos ha.1 hy
  have hpt : ∀ v, l v = 0 → ‖v - η‖ < δ → ∀ a ∈ Set.Ioo 0 δ, G (rc (v + a • y)) ∈ e.source ∧ ContinuousAt Θ (G (rc (v + a • y))) ∧
      rc (v + a • y) = Θ (G (rc (v + a • y))) + (c * X v a ^ (m + 1) - X v a) • cv b ∧ ‖X v a‖ < r / (4 * C) := fun v h0 hv a ha => by
    have h1 := hin v h0 hv a ha
    obtain ⟨h2, h3, h4, h5⟩ := hX ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hsz v hv a ha ρ hρ hd3 hd4, subset_closure h1⟩
    exact ⟨h2, h3, by rw [← h4]; exact (S.q _ (by show Rp (rc _) ∈ K; rwa [EV6.Rp_rc])).symm, h5⟩
  have hrc : ∀ (v : B → ℝ) (a : ℝ), rc (v + a • y) = rc v + (a : ℂ) • rc y := fun v a => by rw [EV6.rc_add, EV6.rc_smul]
  have hbb : pr M b (cv b) = 1 := by rw [pr_cv, NFORM.one_PR cs hb]; simp
  have hXe : ∀ v, l v = 0 → ‖v - η‖ < δ → ∀ a ∈ Set.Ioo 0 δ, c * X v a ^ (m + 1) = a * β := fun v h0 hv a ha => by
    have h1 := congrArg (pr M b) (hpt v h0 hv a ha).2.2.1
    rw [hrc, map_add, map_smul, hw v h0, map_add, map_smul, hbb] at h1
    simp only [smul_eq_mul, zero_add, mul_one] at h1
    have h2 : pr M b (Θ (G (rc v + (a : ℂ) • rc y))) = X v a := by show _ = pr M b (Θ (G (rc (v + a • y)))); rw [hrc]
    rw [h2] at h1
    linear_combination -h1
  let w : (B → ℝ) → ℝ → ℝ → B → ℂ := fun v a θ => pt m b y β (X v a) v a θ
  have hw1 : ∀ v, l v = 0 → ∀ a θ, pr M b (w v a θ) = Complex.exp (-(θ * Complex.I) / (m + 1 : ℕ)) * X v a := fun v h0 a θ => by
    show pr M b (pt m b y β (X v a) v a θ) = _
    unfold pt
    rw [map_add, map_add, map_smul, map_smul, hbb, hw v h0]
    simp only [smul_eq_mul]
    rw [← hβd]; ring
  have hw2 : ∀ v, l v = 0 → ‖v - η‖ < δ → ∀ a ∈ Set.Ioo 0 δ, ∀ θ, dist (w v a θ) (rc η) < r := fun v h0 hv a ha θ => by
    have h1 := (hpt v h0 hv a ha).2.2.2
    have e1 : w v a θ - rc η = rc (v - η) + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • (rc y - β • cv b) + (Complex.exp (-(θ * Complex.I) / (m + 1 : ℕ)) * X v a) • cv b := by
      have : rc v = rc (v - η) + rc η := by rw [← EV6.rc_add, sub_add_cancel]
      show pt m b y β (X v a) v a θ - rc η = _
      unfold pt
      rw [this]; module
    have h2 : ‖rc (v - η)‖ ≤ ‖v - η‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      show ‖((v - η) j : ℂ)‖ ≤ _
      rw [Complex.norm_real]; exact norm_le_pi_norm (v - η) j
    have h3 : ‖((a : ℂ) * Complex.exp (-(θ * Complex.I))) • (rc y - β • cv b)‖ ≤ a * A := by
      rw [norm_smul, norm_mul, nexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1]
      refine mul_le_mul_of_nonneg_left ?_ ha.1.le
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]; show _ ≤ ‖rc y‖ + ‖β‖ * ‖cv b‖ + 1; linarith
    have h4 : ‖(Complex.exp (-(θ * Complex.I) / (m + 1 : ℕ)) * X v a) • cv b‖ ≤ ‖X v a‖ * C := by
      rw [norm_smul, norm_mul, nexp', one_mul]
      exact mul_le_mul_of_nonneg_left (by show ‖cv b‖ ≤ ‖cv b‖ + 1; linarith) (norm_nonneg _)
    have h5 : ‖X v a‖ * C < r / 4 := by
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    have h6 : a * A < r / 4 := by
      have := ha.2.trans_le hd6
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    rw [dist_eq_norm, e1]
    have h7 := norm_add₃_le (a := rc (v - η)) (b := ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • (rc y - β • cv b)) (c := (Complex.exp (-(θ * Complex.I) / (m + 1 : ℕ)) * X v a) • cv b)
    linarith
  refine ⟨δ, fun v a θ => e.symm (w v a θ), hδ, ?_, fun v h0 hv a ha => ⟨hin v h0 hv a ha, ?_, fun θ => ?_⟩⟩
  ·
    rintro ⟨v, a, θ⟩ ⟨⟨h0, hv⟩, ha, -⟩
    have h1 := hpt v h0 hv a ha
    have hKn : ∀ᶠ p : (B → ℝ) × ℝ × ℝ in 𝓝 (v, a, θ), p.1 + p.2.1 • y ∈ K := by
      have : Continuous fun p : (B → ℝ) × ℝ × ℝ => p.1 + p.2.1 • y := by fun_prop
      exact this.continuousAt.eventually_mem (S.o.mem_nhds (hin v h0 hv a ha))
    have hXc : ContinuousAt (fun p : (B → ℝ) × ℝ × ℝ => X p.1 p.2.1) (v, a, θ) := by
      have h2 : ContinuousAt G (rc (v + a • y)) := (S.an _ (by show Rp (rc _) ∈ K; rw [EV6.Rp_rc]; exact hin v h0 hv a ha)).continuousAt
      have h3 : ContinuousAt (fun p : (B → ℝ) × ℝ × ℝ => rc (p.1 + p.2.1 • y)) (v, a, θ) := (EV6.rc_cont.comp (by fun_prop : Continuous fun p : (B → ℝ) × ℝ × ℝ => p.1 + p.2.1 • y)).continuousAt
      have h4 : ContinuousAt (fun p : (B → ℝ) × ℝ × ℝ => G (rc (p.1 + p.2.1 • y))) (v, a, θ) := ContinuousAt.comp (f := fun p : (B → ℝ) × ℝ × ℝ => rc (p.1 + p.2.1 • y)) h2 h3
      exact (pr M b).continuous.continuousAt.comp (ContinuousAt.comp (f := fun p : (B → ℝ) × ℝ × ℝ => G (rc (p.1 + p.2.1 • y))) h1.2.1 h4)
    have hwc : ContinuousAt (fun p : (B → ℝ) × ℝ × ℝ => w p.1 p.2.1 p.2.2) (v, a, θ) := by
      have hr1 : Continuous fun p : (B → ℝ) × ℝ × ℝ => rc p.1 := EV6.rc_cont.comp continuous_fst
      have hr2 : Continuous fun p : (B → ℝ) × ℝ × ℝ => (p.2.1 : ℂ) * Complex.exp (-(p.2.2 * Complex.I)) := by fun_prop
      have hr3 : Continuous fun p : (B → ℝ) × ℝ × ℝ => Complex.exp (-(p.2.2 * Complex.I) / (m + 1 : ℕ)) := by fun_prop
      exact (hr1.continuousAt.add (hr2.continuousAt.smul continuousAt_const)).add (((hr3.continuousAt.mul hXc).sub (hr2.continuousAt.mul continuousAt_const)).smul continuousAt_const)
    exact (ContinuousAt.comp (f := fun p : (B → ℝ) × ℝ × ℝ => w p.1 p.2.1 p.2.2) (e.continuousAt_symm (hT (hw2 v h0 hv a ha θ)).1) hwc).continuousWithinAt
  ·
    obtain ⟨h1, -, h2, -⟩ := hpt v h0 hv a ha
    have h3 : w v a 0 = e (G (rc (v + a • y))) := by
      rw [hec]
      have h4 := hXe v h0 hv a ha
      rw [h4, hrc] at h2
      show pt m b y β (X v a) v a 0 = _
      rw [hrc, eq_sub_of_add_eq h2.symm]
      unfold pt; simp only [Complex.ofReal_zero, zero_mul, neg_zero, zero_div, Complex.exp_zero, mul_one, one_mul]
      module
    show e.symm (w v a 0) = _
    rw [h3]; exact e.left_inv h1
  ·
    obtain ⟨h1, h2, h3⟩ := hT (hw2 v h0 hv a ha θ)
    have h4 : Θ (e.symm (w v a θ)) = w v a θ := e.right_inv h1
    have h5 : Q (e.symm (w v a θ)) = rc v + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc y := by
      have h6 : c * (Complex.exp (-(θ * Complex.I) / (m + 1 : ℕ)) * X v a) ^ (m + 1) = Complex.exp (-(θ * Complex.I)) * (a * β) := by
        rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)), ← hXe v h0 hv a ha]; ring
      rw [h3, h4, hw1 v h0, h6]
      show pt m b y β (X v a) v a θ + _ = _
      unfold pt; module
    refine ⟨rg_pr.2 fun b' hb' h => ?_, h5⟩
    by_cases hbb' : b' = b
    · subst hbb'
      have h6 := mirb hQ hb h
      rw [h5, map_add, map_smul, hw v h0, zero_add, smul_eq_mul] at h6
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ha.1.ne') (Complex.exp_ne_zero _)) hβ h6
    · exact h2 b' hb' hbb' h

end Four

end OW

end

section

namespace OW

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVEN (deg ep IsQ Rg rc TK Kc IsCell Xr Half CELLS ONEWALL)

open EV6 (Sec Rp)

section Five

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- **the half turn at one point has one target** -/
theorem half_uniq (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {Z Z₁ Z₂ : Set (B → ℂ)} (hZ : IsCell cs Q Z) (h₁ : IsCell cs Q Z₁) (h₂ : IsCell cs Q Z₂) {η y : B → ℝ}
    (H₁ : Half cs Q Z Z₁ η y) (H₂ : Half cs Q Z Z₂ η y) : Z₁ = Z₂ := by
  obtain ⟨a₁, L₁, h1, c1, p1⟩ := H₁
  obtain ⟨a₂, L₂, h2, c2, p2⟩ := H₂
  obtain ⟨-, -, -, -, inj, -⟩ := hC Z hZ
  let a := min a₁ a₂ / 2
  have ha : 0 < min a₁ a₂ := lt_min h1 h2
  have m1 : a ∈ Set.Ioo 0 a₁ := ⟨half_pos ha, (half_lt_self ha).trans_le (min_le_left _ _)⟩
  have m2 : a ∈ Set.Ioo 0 a₂ := ⟨half_pos ha, (half_lt_self ha).trans_le (min_le_right _ _)⟩
  obtain ⟨s1, t1, q1⟩ := p1 a m1
  obtain ⟨s2, t2, q2⟩ := p2 a m2
  have hpi : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have cc : Continuous fun θ : ℝ => (a, θ) := by fun_prop
  have k1 : ContinuousOn (fun θ => L₁ a θ) (Set.Icc 0 Real.pi) := c1.comp cc.continuousOn fun θ hθ => ⟨m1, hθ⟩
  have k2 : ContinuousOn (fun θ => L₂ a θ) (Set.Icc 0 Real.pi) := c2.comp cc.continuousOn fun θ hθ => ⟨m2, hθ⟩
  have h := EV6.lift_eq isPreconnected_Icc k1 k2 (fun θ hθ => EV6.Q_inj hQ _ (q1 θ hθ).1) (fun θ hθ => (q1 θ hθ).2.trans (q2 θ hθ).2.symm) hpi
    (inj s1 s2 ((q1 0 hpi).2.trans (q2 0 hpi).2.symm)) (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le, le_rfl⟩)
  exact EV6.cell_eq h₁ h₂ t1 (by rw [show L₁ a Real.pi = L₂ a Real.pi from h]; exact t2)

/-- **near a point of an open wall the half turn exists and has one target** -/
theorem near_wall (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {l : (B → ℝ) →ₗ[ℝ] ℝ} {η y : B → ℝ} {ε : ℝ}
    (hη : l η = 0) (hy : 0 < l y) (hε : 0 < ε) (hK : ∀ v, ‖v - η‖ < ε → (v ∈ Kc Q Z ↔ 0 < l v)) :
    ∃ δ > 0, ∃ Z₁, IsCell cs Q Z₁ ∧ ∀ v, l v = 0 → ‖v - η‖ < δ → Half cs Q Z Z₁ v y := by
  obtain ⟨G, S, hG, hfr⟩ := EV6.sec_ex hC hZ
  have h1 : η ∈ frontier (Kc Q Z) := by
    refine ⟨half_cl hε hK hy (by simpa using hε) hη.ge, ?_⟩
    rw [S.o.interior_eq, hK η (by simpa using hε), hη]; exact lt_irrefl 0
  obtain ⟨δ, L, hδ, hc, hL⟩ := turns hM hm he hQ S hη hy hε hK (hfr η h1)
  let D : Set ((B → ℝ) × ℝ) := {v | l v = 0 ∧ ‖v - η‖ < δ} ×ˢ Set.Ioo 0 δ
  have hD : Convex ℝ D := by
    refine Convex.prod ?_ (convex_Ioo _ _)
    have : {v : B → ℝ | l v = 0 ∧ ‖v - η‖ < δ} = {v | l v = 0} ∩ Metric.ball η δ := by ext v; simp [dist_eq_norm]
    rw [this]
    exact (convex_hyperplane l.isLinear 0).inter (convex_ball _ _)
  have hXr : ∀ p ∈ D, L p.1 p.2 Real.pi ∈ Xr cs Q := fun p hp => by
    obtain ⟨-, -, h2⟩ := hL p.1 hp.1.1 hp.1.2 p.2 hp.2
    obtain ⟨h3, h4⟩ := h2 Real.pi
    refine ⟨h3, fun i => ?_⟩
    rw [h4, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp [rc]
  have hcD : ContinuousOn (fun p : (B → ℝ) × ℝ => L p.1 p.2 Real.pi) D :=
    hc.comp (f := fun p : (B → ℝ) × ℝ => (p.1, p.2, Real.pi)) (by fun_prop : Continuous fun p : (B → ℝ) × ℝ => (p.1, p.2, Real.pi)).continuousOn fun p hp => ⟨hp.1, hp.2, Set.mem_univ _⟩
  have hp0 : (η, δ / 2) ∈ D := ⟨⟨hη, by simpa using hδ⟩, half_pos hδ, half_lt_self hδ⟩
  refine ⟨δ, hδ, _, ⟨_, hXr _ hp0, rfl⟩, fun v h0 hv => ⟨δ, L v, hδ, ?_, fun a ha => ?_⟩⟩
  · exact hc.comp (f := fun p : ℝ × ℝ => (v, p.1, p.2)) (by fun_prop : Continuous fun p : ℝ × ℝ => (v, p.1, p.2)).continuousOn fun p hp => ⟨⟨h0, hv⟩, hp.1, Set.mem_univ _⟩
  · obtain ⟨h2, h3, h4⟩ := hL v h0 hv a ha
    refine ⟨?_, ?_, fun θ _ => h4 θ⟩
    · obtain ⟨z, hz, hz'⟩ := h2
      rw [h3, ← hz', hG z hz]; exact hz
    · exact (hD.isPreconnected.image _ hcD).subset_connectedComponentIn ⟨_, hp0, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hXr p hp) ⟨(v, a), ⟨⟨h0, hv⟩, ha⟩, rfl⟩

/-- **E4: ONE WALL, ONE NEIGHBOUR** -/
theorem onewall (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) : ONEWALL cs Q := by
  intro Z hZ F l y hF hl hy hK
  have near : ∀ η ∈ F, ∃ δ > 0, ∃ Z₁, IsCell cs Q Z₁ ∧ ∀ v, l v = 0 → ‖v - η‖ < δ → Half cs Q Z Z₁ v y := fun η hη => by
    obtain ⟨ε, hε, h⟩ := hK η hη
    exact near_wall hM hm he hQ hC hZ (hl hη) hy hε h
  refine ⟨fun η hη => ?_, fun η hη η' hη' Z₁ Z₂ h₁ h₂ H₁ H₂ => ?_⟩
  · obtain ⟨δ, hδ, Z₁, h1, h2⟩ := near η hη
    exact ⟨Z₁, h1, h2 η (hl hη) (by simpa using hδ)⟩
  · obtain ⟨Z₀, h0, a, b⟩ : ∃ Z₀, IsCell cs Q Z₀ ∧ Half cs Q Z Z₀ η y ∧ Half cs Q Z Z₀ η' y := by
      refine hF.isPreconnected.induction₂ (fun η η' => ∃ Z₀, IsCell cs Q Z₀ ∧ Half cs Q Z Z₀ η y ∧ Half cs Q Z Z₀ η' y) (fun x hx => ?_) (fun u v w hu hv hw => ?_) (fun u v _ _ => ?_) hη hη'
      · obtain ⟨δ, hδ, Z₁, h1, h2⟩ := near x hx
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)] with v hv hd
        exact ⟨Z₁, h1, h2 x (hl hx) (by simpa using hδ), h2 v (hl hv) (by rwa [Metric.mem_ball, dist_eq_norm] at hd)⟩
      · rintro ⟨X, hX, a1, a2⟩ ⟨Y, hY, b1, b2⟩
        rw [half_uniq hQ hC hZ hY hX b1 a2] at b2
        exact ⟨X, hX, a1, b2⟩
      · rintro ⟨X, hX, a1, a2⟩; exact ⟨X, hX, a2, a1⟩
    exact (half_uniq hQ hC hZ h₁ h0 H₁ a).trans (half_uniq hQ hC hZ h0 h₂ b H₂)

end Five

/-- the clauses E1 to E4 from E1 alone (E2 and E3 are `EV6.noline` and `EV6.chamber`) -/
theorem cells_of_E1 (h : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
    ∀ Q, IsQ cs χ m Q → CELLS cs Q) : EVEN.UNIT_CELLS :=
  EV6.cells_join fun B W _ _ M _ _ cs hM χ m hm he Q hQ => ⟨h B W M cs hM χ m hm he Q hQ, onewall hM hm he hQ (h B W M cs hM χ m hm he Q hQ)⟩

end OW

end
