/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EntirePoly

@[expose] public section

/-!
# The polynomial map of an even level is proper, and it has a section over the tube `Re w_j > 0`

HAND PROOF. For an even level `m` the edge basis is given by homogeneous polynomials `Q_1, …, Q_n`
of one degree (`PD`, `PD.ex`). Let `Fm = (Q_1, …, Q_n)`. The main theorem `sect` gives a holomorphic
map `G` on the set of the `w` with all `Re w_j > 0`, with regular values, with `Fm (G w) = w`, and
with `G (Fm x) = x` for `x` in the open chamber.

(1) Critical points spread (`crit_line`). Let `f` be an entire solution of the system and let `df =
0` at `z₀`. Let `v` be a direction along the flat of `z₀`: each root that is 0 at `z₀` is 0 at `v`.
Then the system in the direction `v` has no pole at `z₀` (`reg_dir`), and along `z₀ + s v` it is a
linear differential equation for `df` with bounded coefficients. By the Gronwall inequality `df = 0`
for small `s`, and by the identity theorem for all `s`.

(2) The differential at a mirror (`perp`). Multiply the system in the direction `ξ` at `z₀ + s ξ` by
`s` and let `s → 0`. The result is `∑ (b, ξ) df(b) = 0`, the sum over the positive roots `b` with
`(b, z₀) = 0`, first for regular `ξ` and then for all `ξ` by continuity. Take the `ξ` with `(b, ξ)`
equal to the conjugate of `df(b)` for all `b` (`dual_ex`). Then `∑ |df(b)|² = 0`, so each `df(b)` is
0.

(3) No common zero except 0 (`null`). Let `Fm z₀ = 0`, `z₀ = x + i y`. Take a small `t > 0` such
that the roots that are 0 at `x + t y` are 0 at `x` and at `y`, and move `x + t y` into the closed
chamber. Let `J` be the set of the simple roots that are not 0 at `x + t y`. If a combination `f = ∑
c_j Q_j` has `df = 0` at `z₀`, then by (1) `df = 0` at `x + t y` and at all points of its face; by
the Euler relation (`euler`) `f = 0` on the face. The values of the edge basis on the face are all
the vectors that are positive on `J` and 0 off `J`, so `c_j = 0` for `j ∈ J`. Together with (2), the
matrix of the `dQ_j(α_k)` at `z₀`, `j, k ∈ J`, is invertible. The Euler relation gives `dQ_j(z₀) =
0` for all `j`, so the coordinates of `z₀` at the simple roots of `J` are 0. The other simple roots
are 0 at `x` and at `y`. Hence `(x, x) = (y, y) = 0`, and `z₀ = 0`.

(4) Properness. By homogeneity and (3), `δ ‖z‖^d ≤ ‖Fm z‖` with some `δ > 0` (`lower`), so `Fm` is
proper (`Fm_proper`).

(5) The mirrors (`hyper`). On the mirror of `α_j` the action formula gives `Q_j = Q_j - 2 Q_j`, so
`Q_j = 0`. A group element acts on the `Q_j` by a real invertible matrix (`row`). So the images of
all mirrors are in finitely many real hyperplanes. At a regular point the Jacobian is not 0, and
`Fm` is a chart (`Fm_inv`, `chart`).

(6) The section (`sect`). Let `D` be the tube `Re w_j > 0` without these hyperplanes. Over `D` the
map `Fm` is proper and a local homeomorphism, so it is a covering. For `w ∈ D` the path from `Re w`
to `w` is in `D` after its start, because the hyperplanes are real. At the start there is the point
of the open chamber with the values `Re w`. A path with such a start lifts (`lift_start`), and the
lift is continuous in `w`. Its end is `G w`; it is holomorphic on `D`. It is locally bounded because
`Fm` is proper, so it extends across the hyperplanes (`ext_loc`, `ext_glob`; one complex variable at
a time, `rem_open`). By continuity `Fm (G w) = w` on the whole tube. The chain rule shows that the
Jacobian at `G w` is not 0, so `G w` is regular (`jac_reg`). At the real points off the hyperplanes
the path is constant, so `G` is the inverse of `Fm` on the chamber; the other real points follow by
continuity.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace TUBEM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ORTHM (IsEdgeBasism)

open OBEDGE (tube re2c oCh)

open POLYM (Rg)

/-- the open tube of the points with `Re w_j > 0` for all `j` -/
def RT (B : Type) : Set (B → ℂ) := {w | ∀ j, 0 < (w j).re}

end TUBEM

section

open Topology Filter

namespace TUBEM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR)

open HREALM POLYM

open CLBOUND (re2c_cl cv_re2c)

open CLORTH (PP)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj pr_ptt gf_pos gf_sum gf_act rho_ex lc ptt_tube ex_g pb pb_or pb_mem pr_neg pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Zero

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

variable {f : (B → ℂ) → ℂ}

theorem Rg_freq (z : B → ℂ) : ∃ᶠ y in 𝓝 z, y ∈ Rg cs := by
  obtain ⟨g, hg⟩ := ex_g cs z
  refine hg.mono fun y hy => ?_
  have h1 := Rg_wC cs g⁻¹ (Rg_tube cs hy)
  rwa [wC_inv] at h1

theorem an2 (ha : ∀ z, AnalyticAt ℂ f z) (η z : B → ℂ) : AnalyticAt ℂ (fun w => fderiv ℂ f w η) z :=
  ((ContinuousLinearMap.apply ℂ ℂ η).analyticAt _).comp (ha z).fderiv

theorem basis_apply (L : (B → ℂ) →L[ℂ] ℂ) (v : B → ℂ) : L v = ∑ k, v k * L (Pi.single k 1) := by
  have h1 : v = ∑ k, v k • (Pi.single k 1 : B → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem basis_ext {L L' : (B → ℂ) →L[ℂ] ℂ} (h : ∀ k, L (Pi.single k 1) = L' (Pi.single k 1)) : L = L' := by
  ext v; rw [basis_apply L, basis_apply L']; exact Finset.sum_congr rfl fun k _ => by rw [h]

/-- the Euler relation holds at all points -/
theorem euler (ha : ∀ z, AnalyticAt ℂ f z) (hs : ∀ z ∈ Rg cs, IsSolm cs χ m f z) (z : B → ℂ) : fderiv ℂ f z z = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z := by
  have h1 : ContinuousAt (fun z => fderiv ℂ f z z) z := (ha z).fderiv.continuousAt.clm_apply continuousAt_id
  have h2 : ContinuousAt (fun z => (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z) z := continuousAt_const.mul (ha z).continuousAt
  exact tendsto_nhds_unique_of_frequently_eq h1 h2 ((Rg_freq cs z).mono fun y hy => ((isSol_iff cs χ m).1 (hs y hy)).2.self_of_nhds.2)

/-- in a direction `v` along the flat of `z₀` the system is regular at `z₀` -/
theorem reg_dir (ha : ∀ z, AnalyticAt ℂ f z) (hs : ∀ z ∈ Rg cs, IsSolm cs χ m f z) {z₀ v : B → ℂ} (hv : ∀ b ∈ PR cs, pr M b z₀ = 0 → pr M b v = 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ η, fderiv ℂ (fun w => fderiv ℂ f w η) z v = ∑ b ∈ PR cs, (m : ℂ) * (pr M b v * pr M b η / pr M b z * fderiv ℂ f z (cv b)) := by
  have h0 : ∀ᶠ z in 𝓝 z₀, ∀ b ∈ PR cs, pr M b z₀ ≠ 0 → pr M b z ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases h : pr M b z₀ = 0
    · exact Eventually.of_forall fun z h' => absurd h h'
    · filter_upwards [(pr M b).continuous.continuousAt.eventually_ne h] with z hz _ using hz
  filter_upwards [h0] with z hz η
  have h1 : ContinuousAt (fun z => fderiv ℂ (fun w => fderiv ℂ f w η) z v) z := (an2 ha η z).fderiv.continuousAt.clm_apply continuousAt_const
  have h2 : ContinuousAt (fun z => ∑ b ∈ PR cs, (m : ℂ) * (pr M b v * pr M b η / pr M b z * fderiv ℂ f z (cv b))) z := by
    refine tendsto_finsetSum _ fun b hb => ?_
    by_cases h : pr M b z₀ = 0
    · simp only [hv b hb h, zero_mul, zero_div, mul_zero]; exact tendsto_const_nhds
    · exact continuousAt_const.mul ((continuousAt_const.div (pr M b).continuous.continuousAt (hz b hb h)).mul ((ha z).fderiv.continuousAt.clm_apply continuousAt_const))
  exact tendsto_nhds_unique_of_frequently_eq h1 h2 ((Rg_freq cs z).mono fun y hy => ((isSol_iff cs χ m).1 (hs y hy)).2.self_of_nhds.1 v η)

/-- **a critical point spreads along its flat** -/
theorem crit_line (ha : ∀ z, AnalyticAt ℂ f z) (hs : ∀ z ∈ Rg cs, IsSolm cs χ m f z) {z₀ v : B → ℂ} (hv : ∀ b ∈ PR cs, pr M b z₀ = 0 → pr M b v = 0) (h0 : fderiv ℂ f z₀ = 0) (s : ℂ) : fderiv ℂ f (z₀ + s • v) = 0 := by
  set G : ℂ → B → ℂ := fun s k => fderiv ℂ f (z₀ + s • v) (Pi.single k 1) with hG
  have hline : Continuous fun s : ℂ => z₀ + s • v := by fun_prop
  have hl0 : Tendsto (fun s : ℂ => z₀ + s • v) (𝓝 0) (𝓝 z₀) := by
    have h2 := hline.tendsto 0
    rwa [zero_smul, add_zero] at h2
  set φ : (B → ℂ) → ℝ := fun z => ∑ k : B, ∑ b ∈ PR cs, ‖(m : ℂ)‖ * (‖pr M b v * pr M b (Pi.single k 1) / pr M b z‖ * ∑ i, ‖cv b i‖) with hφ
  have hφc : ContinuousAt φ z₀ := by
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun b hb => ?_
    by_cases h : pr M b z₀ = 0
    · simp only [hv b hb h, zero_mul, zero_div, norm_zero, mul_zero]; exact tendsto_const_nhds
    · exact continuousAt_const.mul (((continuousAt_const.div (pr M b).continuous.continuousAt h).norm).mul continuousAt_const)
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ => by positivity
  have key : ∀ᶠ s in 𝓝 (0 : ℂ), φ (z₀ + s • v) ≤ φ z₀ + 1 ∧ ∀ η, fderiv ℂ (fun w => fderiv ℂ f w η) (z₀ + s • v) v = ∑ b ∈ PR cs, (m : ℂ) * (pr M b v * pr M b η / pr M b (z₀ + s • v) * fderiv ℂ f (z₀ + s • v) (cv b)) :=
    hl0.eventually ((hφc.eventually (ge_mem_nhds (lt_add_one _))).and (reg_dir cs ha hs hv))
  obtain ⟨ε, hε, hkey⟩ := Metric.eventually_nhds_iff.1 key
  have hGd : ∀ s, HasDerivAt G (fun k => fderiv ℂ (fun w => fderiv ℂ f w (Pi.single k 1)) (z₀ + s • v) v) s := fun s => by
    refine hasDerivAt_pi.2 fun k => ?_
    have a1 : HasDerivAt (fun s : ℂ => z₀ + s • v) v s := by simpa using ((hasDerivAt_id s).smul_const v).const_add z₀
    exact (an2 ha (Pi.single k 1) (z₀ + s • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt s a1
  have hb : ∀ s : ℂ, dist s 0 < ε → ‖fun k => fderiv ℂ (fun w => fderiv ℂ f w (Pi.single k 1)) (z₀ + s • v) v‖ ≤ (φ z₀ + 1) * ‖G s‖ := fun s hs' => by
    obtain ⟨k1, k2⟩ := hkey hs'
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by have := hφ0 z₀; linarith) (norm_nonneg _))).2 fun k => ?_
    rw [k2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k1 (norm_nonneg _))
    have k3 : ∀ b, ‖fderiv ℂ f (z₀ + s • v) (cv b)‖ ≤ (∑ i, ‖cv b i‖) * ‖G s‖ := fun b => by
      rw [basis_apply, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (G s) i) (norm_nonneg _)
    have k4 : ‖∑ b ∈ PR cs, (m : ℂ) * (pr M b v * pr M b (Pi.single k 1) / pr M b (z₀ + s • v) * fderiv ℂ f (z₀ + s • v) (cv b))‖ ≤ (∑ b ∈ PR cs, ‖(m : ℂ)‖ * (‖pr M b v * pr M b (Pi.single k 1) / pr M b (z₀ + s • v)‖ * ∑ i, ‖cv b i‖)) * ‖G s‖ := by
      rw [Finset.sum_mul]
      refine norm_sum_le_of_le _ fun b _ => ?_
      rw [norm_mul, norm_mul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k3 b) (norm_nonneg _)) (norm_nonneg _)
    refine k4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun k : B => ∑ b ∈ PR cs, ‖(m : ℂ)‖ * (‖pr M b v * pr M b (Pi.single k 1) / pr M b (z₀ + s • v)‖ * ∑ i, ‖cv b i‖)) (fun k _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ k)
  have hG0 : G 0 = 0 := by funext k; simp only [hG, zero_smul, add_zero, h0]; rfl
  have hz : ∀ s : ℂ, dist s 0 < ε → G s = 0 := fun s hs' => by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((t : ℂ) * s)) (s • fun k => fderiv ℂ (fun w => fderiv ℂ f w (Pi.single k 1)) (z₀ + ((t : ℂ) * s) • v) v) t := fun t => by
      have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * s) s t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const s
      exact (hGd ((t : ℂ) * s)).scomp t a1
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t : ℝ => G ((t : ℂ) * s)) (a := 0) (b := 1) (δ := 0) (K := ‖s‖ * (φ z₀ + 1)) (ε := 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt) (by simp [hG0]) (fun t ht => by
        rw [norm_smul, add_zero, mul_assoc]
        refine mul_le_mul_of_nonneg_left (hb _ ?_) (norm_nonneg _)
        rw [dist_zero_right] at hs' ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) hs') 1 (Set.right_mem_Icc.2 zero_le_one)
    rw [gronwallBound_ε0, zero_mul] at hg
    have := norm_le_zero_iff.1 hg
    simpa using this
  have hGa : AnalyticOnNhd ℂ G Set.univ := (Complex.analyticOnNhd_univ_iff_differentiable).2 fun s => (hGd s).differentiableAt
  have h1 := hGa.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) (fun s _ => analyticAt_const) isPreconnected_univ (Set.mem_univ 0) (by filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with s hs' using hz s hs') (Set.mem_univ s)
  exact basis_ext fun k => by have := congrFun h1 k; simpa [hG] using this

/-- the vector that is dual to a linear form -/
theorem dual_ex {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (L : (B → ℂ) →L[ℂ] ℂ) : ∃ ξ : B → ℂ, ∀ u : B →₀ ℝ, pr M u ξ = (starRingEnd ℂ) (L (cv u)) := by
  refine ⟨∑ i, (starRingEnd ℂ) (L (cv (simpleRoot i))) • cv (ω i), fun u => ?_⟩
  have h1 : ∀ j, pr M (simpleRoot j) (∑ i, (starRingEnd ℂ) (L (cv (simpleRoot i))) • cv (ω i)) = (starRingEnd ℂ) (L (cv (simpleRoot j))) := fun j => by
    rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, pr_cv, hω, if_neg (Ne.symm hi)]; simp) (fun h => absurd (Finset.mem_univ j) h), map_smul, pr_cv, hω, if_pos rfl]
    simp
  have h2 : cv u = ∑ i, (u i : ℂ) • cv (simpleRoot i) := by
    funext k
    simp only [cv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun i _ hi => by unfold simpleRoot; rw [Finsupp.single_apply, if_neg hi]; simp) (fun h => absurd (Finset.mem_univ k) h), F16.Glue.simpleRoot_apply_self]
    simp
  rw [pr_sum, h2, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h1, map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]

/-- **at each point the differential kills the roots of the mirrors through the point** -/
theorem perp (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (ha : ∀ z, AnalyticAt ℂ f z) (hs : ∀ z ∈ Rg cs, IsSolm cs χ m f z) {z₀ : B → ℂ} {b₀ : B →₀ ℝ} (hb₀ : b₀ ∈ PR cs) (h0 : pr M b₀ z₀ = 0) :
    fderiv ℂ f z₀ (cv b₀) = 0 := by
  classical
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h1 : ∀ ξ ∈ Rg cs, ∑ b ∈ (PR cs).filter (fun b => pr M b z₀ = 0), pr M b ξ * fderiv ℂ f z₀ (cv b) = 0 := fun ξ hξ => by
    have hξ' := (Rg_iff cs).1 hξ
    have hl0 : Tendsto (fun s : ℂ => z₀ + s • ξ) (𝓝[≠] 0) (𝓝 z₀) := by
      have h1 : Continuous fun s : ℂ => z₀ + s • ξ := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hreg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), z₀ + s • ξ ∈ Rg cs := by
      have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ b ∈ PR cs, pr M b (z₀ + s • ξ) ≠ 0 := by
        rw [Filter.eventually_all_finset]
        intro b hb
        by_cases h : pr M b z₀ = 0
        · filter_upwards [self_mem_nhdsWithin] with s hs'
          rw [map_add, map_smul, h, zero_add, smul_eq_mul]; exact mul_ne_zero hs' (hξ' b hb)
        · exact ((pr M b).continuous.continuousAt.tendsto.comp hl0).eventually_ne h
      exact h2.mono fun s hs' => (Rg_iff cs).2 hs'
    have hL : Tendsto (fun s : ℂ => s * fderiv ℂ (fun w => fderiv ℂ f w ξ) (z₀ + s • ξ) ξ) (𝓝[≠] 0) (𝓝 (0 * fderiv ℂ (fun w => fderiv ℂ f w ξ) z₀ ξ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul (((an2 ha ξ z₀).fderiv.continuousAt.clm_apply continuousAt_const).tendsto.comp hl0)
    have hR : Tendsto (fun s : ℂ => ∑ b ∈ PR cs, (m : ℂ) * (s * (pr M b ξ * pr M b ξ / pr M b (z₀ + s • ξ)) * fderiv ℂ f (z₀ + s • ξ) (cv b))) (𝓝[≠] 0)
        (𝓝 (∑ b ∈ PR cs, (m : ℂ) * ((if pr M b z₀ = 0 then pr M b ξ else 0) * fderiv ℂ f z₀ (cv b)))) := by
      refine tendsto_finsetSum _ fun b hb => tendsto_const_nhds.mul (Tendsto.mul ?_ (((ha z₀).fderiv.continuousAt.clm_apply continuousAt_const).tendsto.comp hl0))
      by_cases h : pr M b z₀ = 0
      · rw [if_pos h]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs'
        have h2 := hξ' b hb
        have h3 : s ≠ 0 := hs'
        rw [map_add, map_smul, h, zero_add, smul_eq_mul]; field_simp
      · rw [if_neg h]
        have h2 : Tendsto (fun s : ℂ => s * (pr M b ξ * pr M b ξ / pr M b (z₀ + s • ξ))) (𝓝[≠] 0) (𝓝 (0 * (pr M b ξ * pr M b ξ / pr M b z₀))) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).mul (tendsto_const_nhds.div ((pr M b).continuous.continuousAt.tendsto.comp hl0) h)
        rwa [zero_mul] at h2
    have h2 := tendsto_nhds_unique (hL.congr' (by
      filter_upwards [hreg] with s hs'
      rw [((isSol_iff cs χ m).1 (hs _ hs')).2.self_of_nhds.1 ξ ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring)) hR
    rw [zero_mul, ← Finset.mul_sum] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left hm0
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h3
    split_ifs <;> simp
  have h2 : ∀ ξ, ∑ b ∈ (PR cs).filter (fun b => pr M b z₀ = 0), pr M b ξ * fderiv ℂ f z₀ (cv b) = 0 := fun ξ => by
    have h3 : Continuous fun ξ : B → ℂ => ∑ b ∈ (PR cs).filter (fun b => pr M b z₀ = 0), pr M b ξ * fderiv ℂ f z₀ (cv b) := by fun_prop
    exact tendsto_nhds_unique_of_frequently_eq h3.continuousAt continuousAt_const ((Rg_freq cs ξ).mono h1)
  obtain ⟨ξ, hξ⟩ := dual_ex hω (fderiv ℂ f z₀)
  have h3 := congrArg Complex.re (h2 ξ)
  simp only [hξ, Complex.re_sum, Complex.zero_re, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re] at h3
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).1 h3 b₀ (Finset.mem_filter.2 ⟨hb₀, h0⟩)
  exact Complex.normSq_eq_zero.1 h4

end Zero

end TUBEM

end

section

open Topology Filter

namespace TUBEM

theorem rem_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set ℂ} (hU : IsOpen U) (Z : Finset ℂ) : ∀ g : ℂ → F, (∀ ζ ∈ U, ζ ∉ Z → DifferentiableAt ℂ g ζ) → (∃ C : ℝ, ∀ ζ ∈ U, ζ ∉ Z → ‖g ζ‖ ≤ C) →
    ∃ G : ℂ → F, (∀ ζ ∈ U, DifferentiableAt ℂ G ζ) ∧ ∀ ζ ∉ Z, G ζ = g ζ := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact fun g h _ => ⟨g, fun ζ hζ => h ζ hζ (Finset.notMem_empty _), fun _ _ => rfl⟩
  | insert c Z hc ih =>
    rintro g h ⟨C, hC⟩
    have hin : ∀ {ζ}, ζ ≠ c → ζ ∉ Z → ζ ∉ insert c Z := fun h1 h2 h3 => (Finset.mem_insert.1 h3).elim h1 h2
    have hout : ∀ {ζ}, ζ ∉ insert c Z → ζ ≠ c ∧ ζ ∉ Z := fun h1 => ⟨fun h2 => h1 (h2 ▸ Finset.mem_insert_self _ _), fun h2 => h1 (Finset.mem_insert_of_mem h2)⟩
    by_cases hcU : c ∈ U
    · set g₁ := Function.update g c (limUnder (𝓝[≠] c) g) with hg₁
      have e1 : ∀ ζ, ζ ≠ c → g₁ ζ = g ζ := fun ζ hζ => Function.update_of_ne hζ _ _
      set s : Set ℂ := U ∩ (Z : Set ℂ)ᶜ with hs
      have hso : IsOpen s := hU.inter Z.finite_toSet.isClosed.isOpen_compl
      have hsc : c ∈ s := ⟨hcU, hc⟩
      have h1 : DifferentiableOn ℂ g₁ s := by
        refine Complex.differentiableOn_update_limUnder_of_bddAbove (hso.mem_nhds hsc) (fun ζ hζ => (h ζ hζ.1.1 (hin hζ.2 hζ.1.2)).differentiableWithinAt) ⟨C, ?_⟩
        rintro _ ⟨ζ, hζ, rfl⟩
        exact hC ζ hζ.1.1 (hin hζ.2 hζ.1.2)
      have k1 : ∀ ζ ∈ U, ζ ∉ Z → DifferentiableAt ℂ g₁ ζ := fun ζ hζU hζ => (h1 ζ ⟨hζU, hζ⟩).differentiableAt (hso.mem_nhds ⟨hζU, hζ⟩)
      have k2 : ∃ C : ℝ, ∀ ζ ∈ U, ζ ∉ Z → ‖g₁ ζ‖ ≤ C := by
        refine ⟨max C ‖g₁ c‖, fun ζ hζU hζ => ?_⟩
        by_cases h2 : ζ = c
        · subst h2; exact le_max_right _ _
        · rw [e1 ζ h2]; exact (hC ζ hζU (hin h2 hζ)).trans (le_max_left _ _)
      obtain ⟨G, hG, hGe⟩ := ih g₁ k1 k2
      exact ⟨G, hG, fun ζ hζ => by rw [hGe ζ (hout hζ).2, e1 ζ (hout hζ).1]⟩
    · obtain ⟨G, hG, hGe⟩ := ih g (fun ζ hζU hζ => h ζ hζU (hin (fun h2 => hcU (h2 ▸ hζU)) hζ)) ⟨C, fun ζ hζU hζ => hC ζ hζU (hin (fun h2 => hcU (h2 ▸ hζU)) hζ)⟩
      exact ⟨G, hG, fun ζ hζ => hGe ζ (hout hζ).2⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {ι : Type*} [Finite ι] {L : ι → E →L[ℂ] ℂ} {T : Set E} {Γ : E → F}

/-- points off the hyperplanes are dense -/
theorem off_freq {u : E} (hu : ∀ i, L i u ≠ 0) (w : E) : ∃ᶠ w' in 𝓝 w, ∀ i, L i w' ≠ 0 := by
  have h1 : Tendsto (fun ζ : ℂ => w + ζ • u) (𝓝[≠] 0) (𝓝 w) := by
    have h1 : Continuous fun s : ℂ => w + s • u := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine h1.frequently (Eventually.frequently ?_)
  rw [Filter.eventually_all]
  intro i
  by_cases h : L i w = 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [map_add, map_smul, h, zero_add, smul_eq_mul]; exact mul_ne_zero hs (hu i)
  · exact ((L i).continuous.continuousAt.tendsto.comp h1).eventually_ne h

theorem off_open (hT : IsOpen T) : IsOpen {w | w ∈ T ∧ ∀ i, L i w ≠ 0} := by
  have h : {w | w ∈ T ∧ ∀ i, L i w ≠ 0} = T ∩ ⋂ i, {w | L i w ≠ 0} := by ext w; simp
  rw [h]; exact hT.inter (isOpen_iInter_of_finite fun i => isOpen_ne_fun (L i).continuous continuous_const)

theorem ext_loc (hT : IsOpen T) {u : E} (hu : ∀ i, L i u ≠ 0) (hΓ : ∀ w ∈ T, (∀ i, L i w ≠ 0) → AnalyticAt ℂ Γ w) {w₀ : E} (h0 : w₀ ∈ T) (hb : ∃ C : ℝ, ∀ᶠ w in 𝓝 w₀, (∀ i, L i w ≠ 0) → ‖Γ w‖ ≤ C) :
    ∃ (G : E → F) (V : Set E), IsOpen V ∧ w₀ ∈ V ∧ (∀ w ∈ V, DifferentiableAt ℂ G w) ∧ ∀ w ∈ V, (∀ i, L i w ≠ 0) → G w = Γ w := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hC.and (hT.mem_nhds h0))
  obtain ⟨R, hR0, hR1, hR2⟩ : ∃ R : ℝ, 0 < R ∧ R * ‖u‖ < ε / 2 ∧ ∀ i, ‖L i w₀‖ ≠ R * ‖L i u‖ := by
    have h1 : ∀ᶠ R : ℝ in 𝓝[>] 0, R * ‖u‖ < ε / 2 := by
      have h2 : Tendsto (fun R : ℝ => R * ‖u‖) (𝓝 0) (𝓝 (0 * ‖u‖)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h2
      exact nhdsWithin_le_nhds (h2.eventually (gt_mem_nhds (half_pos hε)))
    have h2 : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ i, ‖L i w₀‖ ≠ R * ‖L i u‖ := by
      rw [Filter.eventually_all]
      intro i
      by_cases h : L i w₀ = 0
      · filter_upwards [self_mem_nhdsWithin] with R hR
        rw [h, norm_zero]; exact (mul_pos hR (norm_pos_iff.2 (hu i))).ne
      · have h3 : Tendsto (fun R : ℝ => R * ‖L i u‖) (𝓝 0) (𝓝 (0 * ‖L i u‖)) := (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h3
        exact nhdsWithin_le_nhds ((h3.eventually (gt_mem_nhds (norm_pos_iff.2 h))).mono fun R hR => hR.ne')
    have h6 : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
    obtain ⟨R, h3, h4, h5⟩ := (h6.and (h1.and h2)).exists
    exact ⟨R, h3, h4, h5⟩
  set V : Set E := Metric.ball w₀ (ε / 2) ∩ ⋂ i, {w | ‖L i w‖ ≠ R * ‖L i u‖} with hV
  have hVo : IsOpen V := Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun i => isOpen_ne_fun (L i).continuous.norm continuous_const)
  have hin : ∀ w ∈ V, ∀ ζ : ℂ, ‖ζ‖ * ‖u‖ < ε / 2 → dist (w + ζ • u) w₀ < ε := fun w hw ζ hζ => by
    have h1 := Metric.mem_ball.1 hw.1
    rw [dist_eq_norm] at h1 ⊢
    have h2 := norm_add_le (w - w₀) (ζ • u)
    rw [norm_smul] at h2
    have h3 : w + ζ • u - w₀ = w - w₀ + ζ • u := by abel
    rw [h3]; linarith
  have hcirc : ∀ w ∈ V, ∀ θ : ℝ, w + circleMap 0 R θ • u ∈ T ∧ ∀ i, L i (w + circleMap 0 R θ • u) ≠ 0 := fun w hw θ => by
    have h1 : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR0]
    refine ⟨(hball (hin w hw _ (by rw [h1]; exact hR1))).2, fun i h2 => ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at h2
    have h3 : ‖L i w‖ = R * ‖L i u‖ := by rw [eq_neg_of_add_eq_zero_left h2, norm_neg, norm_mul, h1]
    exact Set.mem_iInter.1 hw.2 i h3
  have hDo := off_open (L := L) hT
  refine ⟨fun w => Real.circleAverage (fun ζ => Γ (w + ζ • u)) 0 R, V, hVo, ⟨Metric.mem_ball_self (half_pos hε), Set.mem_iInter.2 hR2⟩, fun w hw => ?_, fun w hw hwL => ?_⟩
  ·
    obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hw)
    have hc : Continuous fun x : E × ℝ => x.1 + circleMap 0 R x.2 • u := continuous_fst.add (((continuous_circleMap 0 R).comp continuous_snd).smul continuous_const)
    have hK : IsCompact ((fun x : E × ℝ => x.1 + circleMap 0 R x.2 • u) '' (Metric.closedBall w r ×ˢ Set.uIcc 0 (2 * Real.pi))) := ((isCompact_closedBall w r).prod isCompact_uIcc).image hc
    have hKD : (fun x : E × ℝ => x.1 + circleMap 0 R x.2 • u) '' (Metric.closedBall w r ×ˢ Set.uIcc 0 (2 * Real.pi)) ⊆ {w | w ∈ T ∧ ∀ i, L i w ≠ 0} := by
      rintro _ ⟨x, hx, rfl⟩; exact hcirc _ (hrV hx.1) _
    obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℂ Γ) fun y hy => (hΓ y (hKD hy).1 (hKD hy).2).fderiv.continuousAt.continuousWithinAt
    have hcon : ∀ x ∈ V, Continuous fun θ : ℝ => Γ (x + circleMap 0 R θ • u) := fun x hx => continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (f := fun θ : ℝ => x + circleMap 0 R θ • u) (hΓ _ (hcirc x hx θ).1 (hcirc x hx θ).2).continuousAt (by fun_prop)
    have hcon' : Continuous fun θ : ℝ => fderiv ℂ Γ (w + circleMap 0 R θ • u) := continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (f := fun θ : ℝ => w + circleMap 0 R θ • u) (hΓ _ (hcirc w hw θ).1 (hcirc w hw θ).2).fderiv.continuousAt (by fun_prop)
    have h1 := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi) (F := fun x θ => Γ (x + circleMap 0 R θ • u)) (F' := fun x θ => fderiv ℂ Γ (x + circleMap 0 R θ • u)) (x₀ := w)
      (bound := fun _ => C') (Metric.closedBall_mem_nhds w hr) (by filter_upwards [hVo.mem_nhds hw] with x hx using (hcon x hx).aestronglyMeasurable) ((hcon w hw).intervalIntegrable _ _) hcon'.aestronglyMeasurable
      (Eventually.of_forall fun θ hθ x hx => hC' _ ⟨(x, θ), ⟨hx, Set.uIoc_subset_uIcc hθ⟩, rfl⟩) (continuous_const.intervalIntegrable _ _)
      (Eventually.of_forall fun θ hθ x hx => by
        have h2 := (hΓ _ (hcirc x (hrV hx) θ).1 (hcirc x (hrV hx) θ).2).differentiableAt.hasFDerivAt
        exact h2.comp x ((hasFDerivAt_id x).add_const _))
    exact (h1.differentiableAt.const_smul ((2 * Real.pi)⁻¹ : ℝ))
  ·
    classical
    have := Fintype.ofFinite ι
    set Z : Finset ℂ := Finset.univ.image fun i => -(L i w / L i u) with hZ
    have hZ' : ∀ ζ ∉ Z, ∀ i, L i (w + ζ • u) ≠ 0 := fun ζ hζ i h2 => hζ (by
      rw [hZ, Finset.mem_image]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [map_add, map_smul, smul_eq_mul] at h2
      rw [eq_neg_of_add_eq_zero_left h2, neg_div, neg_neg, mul_div_assoc, div_self (hu i), mul_one])
    set U : Set ℂ := {ζ | ‖ζ‖ * ‖u‖ < ε / 2} with hUd
    have hUo : IsOpen U := isOpen_lt (continuous_norm.mul continuous_const) continuous_const
    obtain ⟨g, hg1, hg2⟩ := rem_open hUo Z (fun ζ => Γ (w + ζ • u)) (fun ζ hζ hζ' => by
        have h2 := (hΓ _ (hball (hin w hw ζ hζ)).2 (hZ' ζ hζ')).differentiableAt
        exact DifferentiableAt.comp (f := fun ζ : ℂ => w + ζ • u) ζ h2 (by fun_prop))
      ⟨C, fun ζ hζ hζ' => (hball (hin w hw ζ hζ)).1 (hZ' ζ hζ')⟩
    have hcl : ∀ ζ ∈ Metric.closedBall (0 : ℂ) |R|, ζ ∈ U := fun ζ hζ => by
      rw [mem_closedBall_zero_iff, abs_of_pos hR0] at hζ
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hζ (norm_nonneg _)) hR1
    have h1 : Real.circleAverage g 0 R = g 0 := circleAverage_of_differentiable_on_off_countable (s := ∅) Set.countable_empty (fun ζ hζ => (hg1 ζ (hcl ζ hζ)).continuousAt.continuousWithinAt)
      (fun ζ hζ => hg1 ζ (hcl ζ (Metric.ball_subset_closedBall hζ.1)))
    have h2 : Real.circleAverage (fun ζ => Γ (w + ζ • u)) 0 R = Real.circleAverage g 0 R := by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => (hg2 _ fun hmem => ?_).symm
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      refine (hcirc w hw θ).2 i ?_
      rw [← hi, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ (hu i), add_neg_cancel]
    show Real.circleAverage (fun ζ => Γ (w + ζ • u)) 0 R = Γ w
    rw [h2, h1, hg2 0 fun hmem => ?_, zero_smul, add_zero]
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    exact div_ne_zero (hwL i) (hu i) (neg_eq_zero.1 hi)

/-- **the extension across the hyperplanes** -/
theorem ext_glob (hT : IsOpen T) {u : E} (hu : ∀ i, L i u ≠ 0) (hΓ : ∀ w ∈ T, (∀ i, L i w ≠ 0) → AnalyticAt ℂ Γ w) (hb : ∀ w₀ ∈ T, ∃ C : ℝ, ∀ᶠ w in 𝓝 w₀, (∀ i, L i w ≠ 0) → ‖Γ w‖ ≤ C) :
    ∃ G : E → F, (∀ w ∈ T, DifferentiableAt ℂ G w) ∧ ∀ w ∈ T, (∀ i, L i w ≠ 0) → G w = Γ w := by
  have h1 : ∀ w₀, ∃ G : E → F, w₀ ∈ T → ∃ V : Set E, IsOpen V ∧ w₀ ∈ V ∧ (∀ w ∈ V, DifferentiableAt ℂ G w) ∧ ∀ w ∈ V, (∀ i, L i w ≠ 0) → G w = Γ w := fun w₀ => by
    by_cases h0 : w₀ ∈ T
    · obtain ⟨G, V, h⟩ := ext_loc hT hu hΓ h0 (hb w₀ h0); exact ⟨G, fun _ => ⟨V, h⟩⟩
    · exact ⟨0, fun h => absurd h h0⟩
  choose G hG using h1
  have key : ∀ w₀ ∈ T, ∀ V : Set E, IsOpen V → (∀ w ∈ V, DifferentiableAt ℂ (G w₀) w) → (∀ w ∈ V, (∀ i, L i w ≠ 0) → G w₀ w = Γ w) → ∀ w ∈ V, w ∈ T → G w w = G w₀ w := fun w₀ h0 V hV h2 h3 w hw hwT => by
    obtain ⟨V', k1, k2, k3, k4⟩ := hG w hwT
    refine tendsto_nhds_unique_of_frequently_eq (k3 w k2).continuousAt (h2 w hw).continuousAt (((off_freq hu w).and_eventually ((k1.eventually_mem k2).and (hV.eventually_mem hw))).mono ?_)
    rintro y ⟨h5, h6, h7⟩
    rw [k4 y h6 h5, h3 y h7 h5]
  refine ⟨fun w => G w w, fun w hw => ?_, fun w hw hwL => ?_⟩
  · obtain ⟨V, k1, k2, k3, k4⟩ := hG w hw
    refine (k3 w k2).congr_of_eventuallyEq ?_
    filter_upwards [k1.mem_nhds k2, hT.mem_nhds hw] with y hy hy' using key w hw V k1 k3 k4 y hy hy'
  · obtain ⟨V, k1, k2, k3, k4⟩ := hG w hw
    exact k4 w k2 hwL

end TUBEM

end

section

open Topology Filter unitInterval

namespace TUBEM

/-- a path in `X` whose points for `s ≠ 0` are in a set `S`, over which `p` is a covering, lifts from each start point near which `p` is a local homeomorphism -/
theorem lift_start {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {S : Set X} (hcov : IsCoveringMapOn p S) (γ : C(I, X)) (hγ : ∀ s, s ≠ 0 → γ s ∈ S) {e₀ : E} (φ : OpenPartialHomeomorph E X) (hφ : ∀ e, φ e = p e) (h0 : e₀ ∈ φ.source) (he : p e₀ = γ 0) :
    ∃ g : C(I, E), (∀ s, p (g s) = γ s) ∧ g 0 = e₀ := by
  have h1 : ∀ᶠ s : I in 𝓝 0, γ s ∈ φ.target := by
    have h2 : γ 0 ∈ φ.target := by rw [← he, ← hφ]; exact φ.map_source h0
    exact γ.continuous.continuousAt.eventually (φ.open_target.mem_nhds h2)
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : I, 0 < ε ∧ ∀ s ≤ ε, γ s ∈ φ.target := by
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 : (0 : ℝ) < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    refine ⟨⟨min (δ / 2) 1, h3.le, min_le_right _ _⟩, Subtype.mk_lt_mk.2 h3, fun s hs => h2 ?_⟩
    have h4 : (s : ℝ) ≤ min (δ / 2) 1 := hs
    rw [Subtype.dist_eq, Real.dist_eq]
    show |(s : ℝ) - 0| < δ
    rw [sub_zero, abs_of_nonneg s.2.1]
    have := h4.trans (min_le_left _ _)
    linarith
  set m1 : I → I := fun s => max s ε with hm1
  have hm1c : Continuous m1 := continuous_id.max continuous_const
  have hS : ∀ s, γ (m1 s) ∈ S := fun s => hγ _ (lt_of_lt_of_le hε (le_max_right _ _)).ne'
  have cov' := hcov.isCoveringMap_restrictPreimage
  have hεε : φ.symm (γ ε) ∈ p ⁻¹' S := by
    show p _ ∈ S
    rw [← hφ, φ.right_inv (hεt ε le_rfl)]; exact hγ ε hε.ne'
  obtain ⟨g₁, hg1, hg2⟩ := cov'.exists_path_lifts (⟨fun s => ⟨γ (m1 s), hS s⟩, (γ.continuous.comp hm1c).subtype_mk _⟩ : C(I, S)) ⟨φ.symm (γ ε), hεε⟩ (by
    refine Subtype.ext ?_
    show γ (m1 0) = p (φ.symm (γ ε))
    rw [← hφ, φ.right_inv (hεt ε le_rfl)]
    have : m1 0 = ε := max_eq_right hε.le
    rw [this])
  have hg1' : ∀ s, p (g₁ s).1 = γ (m1 s) := fun s => congrArg Subtype.val (congrFun hg1 s)
  have hconst : (g₁ ε) = ⟨φ.symm (γ ε), hεε⟩ := by
    have k1 : Continuous fun s : I => g₁ (min s ε) := g₁.continuous.comp (continuous_id.min continuous_const)
    have k2 := cov'.isSeparatedMap.eq_of_comp_eq cov'.isLocalHomeomorph.isLocallyInjective k1 (continuous_const (y := (⟨φ.symm (γ ε), hεε⟩ : p ⁻¹' S))) (by
      funext s
      refine Subtype.ext ?_
      show p (g₁ (min s ε)).1 = p (φ.symm (γ ε))
      rw [hg1', ← hφ (φ.symm _), φ.right_inv (hεt ε le_rfl)]
      have : m1 (min s ε) = ε := max_eq_right (min_le_right _ _)
      rw [this]) 0 (by show g₁ (min 0 ε) = _; rw [min_eq_left hε.le, hg2])
    have k3 := congrFun k2 ε
    simpa using k3
  have hc1 : Continuous fun s : I => φ.symm (γ (min s ε)) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have h2 : ContinuousAt φ.symm (γ (min s ε)) := φ.symm.continuousAt (hεt _ (min_le_right _ _))
    exact ContinuousAt.comp (f := fun s : I => γ (min s ε)) h2 (γ.continuous.comp (continuous_id.min continuous_const)).continuousAt
  refine ⟨⟨fun s => if s ≤ ε then φ.symm (γ (min s ε)) else (g₁ s).1, Continuous.if_le hc1 (continuous_subtype_val.comp g₁.continuous) continuous_id continuous_const fun s hs => ?_⟩, fun s => ?_, ?_⟩
  · subst hs; rw [min_self, hconst]
  · show p (if s ≤ ε then φ.symm (γ (min s ε)) else (g₁ s).1) = γ s
    split_ifs with h
    · rw [min_eq_left h, ← hφ, φ.right_inv (hεt s h)]
    · rw [hg1']; congr 1; exact max_eq_left (not_le.1 h).le
  · show (if (0 : I) ≤ ε then φ.symm (γ (min 0 ε)) else (g₁ 0).1) = e₀
    rw [if_pos hε.le, min_eq_left hε.le, ← he, ← hφ, φ.left_inv h0]

end TUBEM

end

section

open Topology Filter

namespace TUBEM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM

open CLBOUND (re2c_cl cv_re2c)

open CLORTH (PP loc_inv)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC pr_sj_self cv_simple cv_add cv_smul ptt ptt_surj pr_ptt gf_pos gf_sum gf_act rho_ex lc ptt_tube ex_g pb pb_or pb_mem pr_neg pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Null

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

structure PD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) (Q : B → MvPolynomial B ℂ) (a : B → B → ℝ) : Prop where
  hom : ∀ j, (Q j).IsHomogeneous (m / 2 * χ.order + 1)
  cl : ∀ j, ∀ z ∈ closure (tube M), MvPolynomial.eval z (Q j) = p j z
  sol : ∀ j, ∀ z ∈ Rg cs, IsSolm cs χ m (fun z => MvPolynomial.eval z (Q j)) z
  act : ∀ j k z, MvPolynomial.eval (wC cs (cs.simple j) z) (Q k) = MvPolynomial.eval z (Q k) + a j k * MvPolynomial.eval z (Q j)
  neg : ∀ j, a j j = -2
  jac : ∃ c : ℂ, c ≠ 0 ∧ ∀ z, (CLSOL.Jm (fun i z => MvPolynomial.eval z (Q i)) z).det = c * CLSOL.prodF cs z ^ m

/-- the polynomial map `(Q_1, …, Q_n)` -/
noncomputable def Fm (Q : B → MvPolynomial B ℂ) (z : B → ℂ) : B → ℂ := fun j => MvPolynomial.eval z (Q j)

theorem PD.ex (hm : 1 ≤ m) (he : Even m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) : ∃ Q a, PD cs χ m p Q a := by
  obtain ⟨q, E⟩ := ex_model' cs hm hM hω hp
  obtain ⟨a, h1, -, h3, h4⟩ := numbers cs hm hM hω E
  have ha : ∀ j, a j j = -2 := fun j => by
    have := h3 j
    rw [pow_succ, he.neg_one_pow] at this
    linear_combination this
  have har : ∀ j k, ((a j k).re : ℂ) = a j k := fun j k => Complex.conj_eq_iff_re.1 (by rw [h4, he.neg_one_pow, one_mul])
  obtain ⟨P, k1, k2, k3, k4, k5⟩ := polys cs hm he hM hω E h1 ha
  exact ⟨P, fun j k => (a j k).re, k1, k2, k3, fun j k z => by rw [har]; exact k4 j k z, fun j => by simp only [ha]; norm_num, k5⟩

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

theorem Fm_an (Q : B → MvPolynomial B ℂ) (z : B → ℂ) : AnalyticAt ℂ (Fm Q) z := AnalyticAt.pi fun j => eval_an (Q j) z

theorem Fm_cont (Q : B → MvPolynomial B ℂ) : Continuous (Fm Q) := continuous_iff_continuousAt.2 fun z => (Fm_an Q z).continuousAt

section

variable (P : PD cs χ m p Q a)

include P

theorem Fm_act (k : B) (z : B → ℂ) (l : B) : Fm Q (wC cs (cs.simple k) z) l = Fm Q z l + a k l * Fm Q z k := P.act k l z

theorem Fm_act0 (g : W) : ∀ z, Fm Q z = 0 → Fm Q (wC cs g z) = 0 := by
  refine cs.simple_induction_right (p := fun g => ∀ z, Fm Q z = 0 → Fm Q (wC cs g z) = 0) g (fun z h => by rwa [wC_one]) (fun g k ih z h => ?_)
  rw [wC_mul]
  refine ih _ (funext fun l => ?_)
  rw [Fm_act cs P, h]; simp

theorem Fm_smul (t : ℂ) (z : B → ℂ) : Fm Q (t • z) = t ^ (m / 2 * χ.order + 1) • Fm Q z := by
  funext j
  show MvPolynomial.eval (t • z) (Q j) = t ^ _ * MvPolynomial.eval z (Q j)
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = m / 2 * χ.order + 1 := by
    have := P.hom j (MvPolynomial.mem_support_iff.1 hd)
    rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl fun i _ => (by simp : d i • (1 : B → ℕ) i = d i)] at this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

variable (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include hm hM hω hp

theorem Fm_re {x : B → ℝ} (hx : x ∈ cCh M) (j : B) : Fm Q (re2c x) j = ((PP p x j : ℝ) : ℂ) := by
  rw [← edge_real cs hm hM hω hp hx j]; exact P.cl j _ (re2c_cl cs χ hM hx)

/-- **the polynomials have no common zero but 0** -/
theorem null {z₀ : B → ℂ} (h0 : Fm Q z₀ = 0) : z₀ = 0 := by
  classical
  obtain ⟨x0, y0, rfl⟩ := ptt_surj z₀
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ b ∈ PR cs, gf b (x0 + t • y0) = 0 → gf b x0 = 0 ∧ gf b y0 = 0 := by
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases hx : gf b x0 = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht h
      have ht' : (0 : ℝ) < t := ht
      rw [map_add, map_smul, hx, zero_add, smul_eq_mul] at h
      exact ⟨hx, (mul_eq_zero.1 h).resolve_left ht'.ne'⟩
    · have h3 : Tendsto (fun t : ℝ => gf b x0 + t * gf b y0) (𝓝[>] 0) (𝓝 (gf b x0 + 0 * gf b y0)) := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at h3
      filter_upwards [h3.eventually_ne hx] with t ht h
      rw [map_add, map_smul, smul_eq_mul] at h; exact absurd h ht
  obtain ⟨t, ht⟩ := h1.exists
  obtain ⟨g, hg⟩ := F73.Bridge.exists_mem_closedChamber cs (x0 + t • y0)
  set x1 := σ g x0 with hx1
  set y1 := σ g y0 with hy1
  set r1 := x1 + t • y1 with hr1
  have hr : ∀ i, 0 ≤ gf (simpleRoot i) r1 := fun i => by rw [hr1, hx1, hy1, ← map_smul, ← map_add]; exact hg i
  have hz1 : Fm Q (ptt x1 y1) = 0 := by rw [hx1, hy1, ← wC_ptt]; exact Fm_act0 cs P g _ h0
  have hrel : ∀ b ∈ PR cs, gf b r1 = 0 → gf b x1 = 0 ∧ gf b y1 = 0 := fun b hb h => by
    have hc := pb_mem cs (F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ ((mem_PR cs).1 hb).1)
    rw [hr1, hx1, hy1, ← map_smul, ← map_add, gf_act] at h
    rw [hx1, hy1, gf_act, gf_act]
    rcases pb_or (σ g⁻¹ b) with h4 | h4
    · rw [h4] at hc; exact ht _ hc h
    · rw [h4] at hc
      have := ht _ hc (by rw [map_neg, LinearMap.neg_apply, h, neg_zero])
      simpa using this
  set z1 := ptt x1 y1 with hz1d
  have hzb : ∀ b ∈ PR cs, pr M b z1 = 0 → gf b x1 = 0 ∧ gf b y1 = 0 := fun b hb h => by
    rw [hz1d, pr_ptt] at h
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp at e1 e2
    exact ⟨e1, e2⟩
  have hzs : ∀ i, gf (simpleRoot i) r1 = 0 → pr M (simpleRoot i) z1 = 0 := fun i h => by
    obtain ⟨e1, e2⟩ := hrel _ (simple_PR cs i) h
    rw [hz1d, pr_ptt, e1, e2]; simp
  set fc : (B → ℂ) → (B → ℂ) → ℂ := fun c z => ∑ j, c j * MvPolynomial.eval z (Q j) with hfc
  have fa : ∀ c z, AnalyticAt ℂ (fc c) z := fun c z => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (eval_an (Q j) z)
  have fs : ∀ c, ∀ z ∈ Rg cs, IsSolm cs χ m (fc c) z := fun c z hz => sol_sum cs χ m Finset.univ (fun j => P.sol j z hz) c
  have fd : ∀ c z, fderiv ℂ (fc c) z = ∑ j, c j • fderiv ℂ (fun z => MvPolynomial.eval z (Q j)) z := fun c z => by
    have h2 : HasFDerivAt (fc c) (∑ j, c j • fderiv ℂ (fun z => MvPolynomial.eval z (Q j)) z) z := HasFDerivAt.fun_sum fun j _ => (eval_an (Q j) z).differentiableAt.hasFDerivAt.const_mul (c j)
    exact h2.fderiv
  have hκ : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) ≠ 0 := by
    have : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
    exact div_ne_zero this two_ne_zero
  have K : ∀ c : B → ℂ, fderiv ℂ (fc c) z1 = 0 → ∀ i, gf (simpleRoot i) r1 ≠ 0 → c i = 0 := fun c hc i hi => by
    have k1 : fderiv ℂ (fc c) (cv r1) = 0 := by
      have k2 := crit_line cs (fa c) (fs c) (z₀ := z1) (v := cv y1) (fun b hb h => by rw [pr_cv, (hzb b hb h).2]; simp) hc ((t : ℂ) - Complex.I)
      have k3 : z1 + ((t : ℂ) - Complex.I) • cv y1 = cv r1 := by
        rw [hz1d, ptt, hr1, cv_add, cv_smul, sub_smul]; abel
      rwa [k3] at k2
    have k4 : ∀ r' : B →₀ ℝ, (∀ j, gf (simpleRoot j) r1 = 0 → gf (simpleRoot j) r' = 0) → fc c (cv r') = 0 := fun r' hr' => by
      have k5 := crit_line cs (fa c) (fs c) (z₀ := cv r1) (v := cv (r' - r1)) (fun b hb h => by
        rw [pr_cv] at h ⊢
        have h2 : gf b r1 = 0 := by exact_mod_cast h
        have h3 : gf b r' = 0 := by
          rw [gf_sum] at h2 ⊢
          have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (((mem_PR cs).1 hb).2 i) (hr i)).1 h2
          refine Finset.sum_eq_zero fun i hi => ?_
          rcases mul_eq_zero.1 (h4 i hi) with h5 | h5
          · rw [h5, zero_mul]
          · rw [hr' i h5, mul_zero]
        rw [map_sub, h2, h3]; simp) k1 1
      rw [one_smul, ← cv_add, add_sub_cancel] at k5
      have k6 := euler cs (fa c) (fs c) (cv r')
      rw [k5, zero_apply] at k6
      exact (mul_eq_zero.1 k6.symm).resolve_left hκ
    have k7 : ∀ y : B → ℝ, (∀ j, 0 ≤ y j) → (∀ j, y j = 0 ↔ gf (simpleRoot j) r1 = 0) → ∑ j, c j * (y j : ℂ) = 0 := fun y hy hy' => by
      have k8 : y ∈ PP p '' {x | x ∈ cCh M ∧ ∀ j, prR M (simpleRoot j) x = 0 ↔ j ∈ {j | gf (simpleRoot j) r1 = 0}} := by
        rw [PP_faces cs hm hM hω hp]; exact ⟨hy, hy'⟩
      obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := k8
      have k9 := k4 (Finsupp.equivFunOnFinite.symm x) fun j hj => by
        rw [← prR_coe]; exact (hx' j).2 hj
      rw [cv_re2c] at k9
      rw [← k9]
      exact Finset.sum_congr rfl fun j _ => by rw [← Fm_re cs P hm hM hω hp hx j]; rfl
    have k10 := k7 (fun j => if gf (simpleRoot j) r1 = 0 then 0 else 1) (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs with h <;> simp [h])
    have k11 := k7 (fun j => (if gf (simpleRoot j) r1 = 0 then 0 else 1) + if j = i then 1 else 0) (fun j => by split_ifs <;> norm_num) (fun j => by
      by_cases h : gf (simpleRoot j) r1 = 0
      · have : j ≠ i := fun e => hi (e ▸ h)
        simp [h, this]
      · simp only [h, if_false, iff_false]; split_ifs <;> norm_num)
    simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib] at k11
    rw [k10, zero_add, Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj]; simp) (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at k11
    simpa using k11
  set J := {j : B // gf (simpleRoot j) r1 ≠ 0} with hJ
  set N : Matrix J J ℂ := Matrix.of fun k j => fderiv ℂ (fun z => MvPolynomial.eval z (Q j.1)) z1 (cv (simpleRoot k.1)) with hN
  set ex : (J → ℂ) → B → ℂ := fun c j => if h : gf (simpleRoot j) r1 ≠ 0 then c ⟨j, h⟩ else 0 with hex
  have hexs : ∀ (c : J → ℂ) (G : B → ℂ), ∑ j, ex c j * G j = ∑ j : J, c j * G j.1 := fun c G => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => gf (simpleRoot j) r1 ≠ 0), Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ gf (simpleRoot j) r1 ≠ 0) fun j hj => by simp only [hex, dif_neg (Finset.mem_filter.1 hj).2, zero_mul], add_zero,
      Finset.sum_subtype (p := fun j => gf (simpleRoot j) r1 ≠ 0) _ (fun j => by simp)]
    exact Finset.sum_congr rfl fun j _ => by simp only [hex, dif_pos j.2]
  have hNc : ∀ c : J → ℂ, ∀ k : J, N.mulVec c k = fderiv ℂ (fc (ex c)) z1 (cv (simpleRoot k.1)) := fun c k => by
    rw [fd, sum_apply]
    show ∑ j, N k j * c j = ∑ j, ex c j * fderiv ℂ (fun z => MvPolynomial.eval z (Q j)) z1 (cv (simpleRoot k.1))
    rw [hexs c fun j => fderiv ℂ (fun z => MvPolynomial.eval z (Q j)) z1 (cv (simpleRoot k.1))]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hperp : ∀ c i, gf (simpleRoot i) r1 = 0 → fderiv ℂ (fc c) z1 (cv (simpleRoot i)) = 0 := fun c i hi => perp cs hm hω (fa c) (fs c) (simple_PR cs i) (hzs i hi)
  have hinj : Function.Injective N.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h2 : fderiv ℂ (fc (ex c)) z1 = 0 := basis_ext fun k => by
      rw [← cv_simple]
      by_cases hk : gf (simpleRoot k) r1 = 0
      · rw [hperp _ k hk]; rfl
      · rw [← hNc c ⟨k, hk⟩]; exact congrFun hc ⟨k, hk⟩
    funext j
    have h3 := K _ h2 j.1 j.2
    simpa [hex, j.2] using h3
  have hsur := LinearMap.injective_iff_surjective.1 hinj
  have hz1i : ∀ i, gf (simpleRoot i) r1 ≠ 0 → z1 i = 0 := fun i hi => by
    obtain ⟨c, hc⟩ := hsur (Pi.single ⟨i, hi⟩ 1)
    have h2 : fderiv ℂ (fc (ex c)) z1 z1 = 0 := by
      rw [euler cs (fa _) (fs _)]
      have : fc (ex c) z1 = 0 := Finset.sum_eq_zero fun j _ => by
        have := congrFun hz1 j
        rw [show MvPolynomial.eval z1 (Q j) = 0 from this, mul_zero]
      rw [this, mul_zero]
    rw [basis_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h), ← cv_simple, ← hNc c ⟨i, hi⟩] at h2
    · have h3 : N.mulVec c ⟨i, hi⟩ = 1 := by have := congrFun hc ⟨i, hi⟩; simpa using this
      rwa [h3, mul_one] at h2
    · rw [← cv_simple]
      by_cases hk' : gf (simpleRoot k) r1 = 0
      · rw [hperp _ k hk', mul_zero]
      · rw [← hNc c ⟨k, hk'⟩]
        have h3 : N.mulVec c ⟨k, hk'⟩ = 0 := by
          have := congrFun hc ⟨k, hk'⟩
          rw [Pi.single_eq_of_ne (fun e => hk (congrArg Subtype.val e))] at this
          exact this
        rw [h3, mul_zero]
  have hxy : ∀ i, gf (simpleRoot i) r1 ≠ 0 → x1 i = 0 ∧ y1 i = 0 := fun i hi => by
    have h2 := hz1i i hi
    have e1 := congrArg Complex.re h2
    have e2 := congrArg Complex.im h2
    simp [hz1d, ptt, cv] at e1 e2
    exact ⟨e1, e2⟩
  have hpos : ∀ x : B →₀ ℝ, gf x x = 0 → x = 0 := fun x h => by
    by_contra hne; exact (F16.Glue.geometricForm_pos cs x hne).ne' h
  have hx0 : x1 = 0 := hpos _ (by
    rw [gf_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : gf (simpleRoot i) r1 = 0
    · rw [(hrel _ (simple_PR cs i) hi).1, mul_zero]
    · rw [(hxy i hi).1, zero_mul])
  have hy0 : y1 = 0 := hpos _ (by
    rw [gf_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : gf (simpleRoot i) r1 = 0
    · rw [(hrel _ (simple_PR cs i) hi).2, mul_zero]
    · rw [(hxy i hi).2, zero_mul])
  have h2 : wC cs g (ptt x0 y0) = 0 := by rw [wC_ptt, ← hx1, ← hy1, hx0, hy0, ptt]; funext i; simp [cv]
  rw [← wC_inv cs g (ptt x0 y0), h2, map_zero]

/-- the lower bound of the polynomial map -/
theorem lower : ∃ δ : ℝ, 0 < δ ∧ ∀ z, δ * ‖z‖ ^ (m / 2 * χ.order + 1) ≤ ‖Fm Q z‖ := by
  have hK : IsCompact (Metric.sphere (0 : B → ℂ) 1) := isCompact_sphere _ _
  obtain ⟨⟨i₀⟩, -⟩ := id hM
  have : Nonempty B := ⟨i₀⟩
  have hne : (Metric.sphere (0 : B → ℂ) 1).Nonempty := ⟨fun _ => 1, by
    rw [mem_sphere_zero_iff_norm, pi_norm_const]; simp⟩
  obtain ⟨z₀, h1, h2⟩ := hK.exists_isMinOn hne (Fm_cont Q).norm.continuousOn
  have h3 : 0 < ‖Fm Q z₀‖ := norm_pos_iff.2 fun h => by
    have := null cs P hm hM hω hp h
    rw [this, mem_sphere_zero_iff_norm, norm_zero] at h1; exact zero_ne_one h1
  refine ⟨‖Fm Q z₀‖, h3, fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_pow (Nat.succ_ne_zero _), mul_zero]; exact norm_nonneg _
  · have h4 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h5 : z = (‖z‖ : ℂ) • ((‖z‖ : ℂ)⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h4.ne'), one_smul]
    have h6 : ((‖z‖ : ℂ)⁻¹ • z) ∈ Metric.sphere (0 : B → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h4.ne']
    have h7 := h2 h6
    conv_rhs => rw [h5]
    rw [Fm_smul cs P, norm_smul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left h7 (by positivity)

theorem Fm_proper : IsProperMap (Fm Q) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨Fm_cont Q, fun K hK => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := lower cs P hm hM hω hp
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (Fm_cont Q)) (isBounded_iff_forall_norm_le.2 ⟨max 1 (R / δ), fun z hz => ?_⟩)
  rcases le_total ‖z‖ 1 with h2 | h2
  · exact h2.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hδ, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h2 (Nat.succ_ne_zero _)) hδ.le).trans ((h1 z).trans (hR _ hz))

end

section

variable (P : PD cs χ m p Q a)

include P

theorem row (g : W) : ∀ l : B → ℝ, l ≠ 0 → ∃ l' : B → ℝ, l' ≠ 0 ∧ ∀ z, ∑ i, (l i : ℂ) * Fm Q (wC cs g z) i = ∑ i, (l' i : ℂ) * Fm Q z i := by
  refine cs.simple_induction_right (p := fun g => ∀ l : B → ℝ, l ≠ 0 → ∃ l' : B → ℝ, l' ≠ 0 ∧ ∀ z, ∑ i, (l i : ℂ) * Fm Q (wC cs g z) i = ∑ i, (l' i : ℂ) * Fm Q z i) g (fun l hl => ⟨l, hl, fun z => by rw [wC_one]⟩) (fun g k ih l hl => ?_)
  obtain ⟨l₁, h1, h2⟩ := ih l hl
  refine ⟨fun i => l₁ i + if i = k then ∑ j, l₁ j * a k j else 0, fun h => h1 ?_, fun z => ?_⟩
  · have h3 : ∀ i, i ≠ k → l₁ i = 0 := fun i hi => by have := congrFun h i; simpa [hi] using this
    have h4 := congrFun h k
    simp only [if_true, Pi.zero_apply] at h4
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [h3 i hi, zero_mul]) (fun h => absurd (Finset.mem_univ k) h), P.neg] at h4
    funext i
    by_cases hi : i = k
    · subst hi; show l₁ i = 0; linarith
    · exact h3 i hi
  · rw [wC_mul, h2]
    simp only [Fm_act cs P, mul_add, Finset.sum_add_distrib, Complex.ofReal_add, add_mul]
    congr 1
    symm
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [if_neg hi]; simp) (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- **the images of the mirrors are in finitely many real hyperplanes** -/
theorem hyper : ∃ l : W × B → B → ℝ, (∀ i, l i ≠ 0) ∧ ∀ z, z ∉ Rg cs → ∃ i, ∑ j, (l i j : ℂ) * Fm Q z j = 0 := by
  classical
  choose l h1 h2 using fun i : W × B => row cs P i.1 (Pi.single i.2 1) (fun h => by have := congrFun h i.2; simp at this)
  refine ⟨l, h1, fun z hz => ?_⟩
  rw [Rg_iff] at hz
  push Not at hz
  obtain ⟨b, hb, h0⟩ := hz
  obtain ⟨w, j, hw⟩ : ∃ (w : W) (j : B), σ w (simpleRoot j) = b := by
    obtain ⟨w, j, h⟩ := ((mem_PR cs).1 hb).1; exact ⟨w, j, h⟩
  refine ⟨(w⁻¹, j), ?_⟩
  rw [← h2]
  have h3 : pr M (simpleRoot j) (wC cs w⁻¹ z) = 0 := by rw [pr_wC, inv_inv, hw, h0]
  have h4 : wC cs (cs.simple j) (wC cs w⁻¹ z) = wC cs w⁻¹ z := by
    obtain ⟨x, y, hxy⟩ := ptt_surj (wC cs w⁻¹ z)
    rw [hxy] at h3 ⊢
    rw [pr_ptt] at h3
    have e1 := congrArg Complex.re h3
    have e2 := congrArg Complex.im h3
    simp at e1 e2
    rw [wC_ptt, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, e1, e2]
    simp
  have h5 := Fm_act cs P j (wC cs w⁻¹ z) j
  rw [h4, P.neg] at h5
  have h6 : Fm Q (wC cs w⁻¹ z) j = 0 := by push_cast at h5; linear_combination (1 / 2 : ℂ) * h5
  show ∑ i, ((Pi.single j 1 : B → ℝ) i : ℂ) * Fm Q (wC cs w⁻¹ z) i = 0
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) (fun h => absurd (Finset.mem_univ j) h), h6, mul_zero]

end

/-- a real vector off finitely many hyperplanes -/
theorem avoid {ι : Type*} [Finite ι] {l : ι → B → ℝ} (hl : ∀ i, l i ≠ 0) : ∃ u : B → ℝ, ∀ i, ∑ j, l i j * u j ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  let K : ι → Submodule ℝ (B → ℝ) := fun i => LinearMap.ker (∑ j, l i j • (LinearMap.proj j : (B → ℝ) →ₗ[ℝ] ℝ))
  have hK : ∀ i u, u ∈ K i ↔ ∑ j, l i j * u j = 0 := fun i u => by simp [K, LinearMap.mem_ker]
  have h1 : (⊤ : Submodule ℝ (B → ℝ)) ∉ Finset.univ.image K := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    refine hl i (funext fun j => ?_)
    have h2 : (Pi.single j 1 : B → ℝ) ∈ K i := by rw [hi]; trivial
    rw [hK, Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one] at h2
    exact h2
  have h2 := Subspace.biUnion_ne_univ_of_top_notMem h1
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 h2
  refine ⟨u, fun i h3 => hu ?_⟩
  exact Set.mem_biUnion (Finset.mem_image_of_mem K (Finset.mem_univ i)) ((hK i u).2 h3)

end Null

end TUBEM

end

section

open Topology Filter unitInterval

namespace TUBEM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM

open CLBOUND (re2c_cl cv_re2c)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Sect

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "Tb" => OBEDGE.tube M

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

theorem rt_open : IsOpen (RT B) := by
  have h : RT B = ⋂ j, {w | 0 < (w j).re} := by ext w; simp [RT]
  rw [h]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))

section

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m)

include P hm

/-- the derivative of the polynomial map is invertible exactly at the regular points -/
theorem jac_reg {z : B → ℂ} (h : (CLSOL.Jm (fun i z => MvPolynomial.eval z (Q i)) z).det ≠ 0) : z ∈ Rg cs := by
  obtain ⟨c, hc, h1⟩ := P.jac
  intro u hu h2
  refine h ?_
  rw [h1]
  have : CLSOL.prodF cs z = 0 := by
    unfold CLSOL.prodF
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by rw [if_pos hu]; exact h2)
  rw [this, zero_pow (by omega), mul_zero]

theorem Fm_fd (z v : B → ℂ) (i : B) : fderiv ℂ (Fm Q) z v i = ∑ k, v k * CLSOL.Jm (fun i z => MvPolynomial.eval z (Q i)) z i k := by
  have h1 : fderiv ℂ (Fm Q) z v i = fderiv ℂ (fun z => MvPolynomial.eval z (Q i)) z v := by
    have h2 : HasFDerivAt (Fm Q) (ContinuousLinearMap.pi fun i => fderiv ℂ (fun z => MvPolynomial.eval z (Q i)) z) z := hasFDerivAt_pi.2 fun i => (eval_an (Q i) z).differentiableAt.hasFDerivAt
    rw [h2.fderiv]; rfl
  rw [h1, basis_apply]; rfl

theorem Fm_inv {z : B → ℂ} (hz : z ∈ Rg cs) : (fderiv ℂ (Fm Q) z).IsInvertible := by
  obtain ⟨c, hc, h1⟩ := P.jac
  have hd : (CLSOL.Jm (fun i z => MvPolynomial.eval z (Q i)) z).det ≠ 0 := by rw [h1]; exact mul_ne_zero hc (pow_ne_zero m (CLSOL.prodF_ne cs hz))
  have hinj : Function.Injective (fderiv ℂ (Fm Q) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun i => ?_)
    have := congrFun hv i
    rw [Fm_fd cs P hm] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℂ (Fm Q) z : (B → ℂ) →ₗ[ℂ] (B → ℂ)) hinj).toContinuousLinearEquiv, by ext v; rfl⟩

/-- near a regular point the polynomial map is a chart with a holomorphic inverse -/
theorem chart {z : B → ℂ} (hz : z ∈ Rg cs) : ∃ e : OpenPartialHomeomorph (B → ℂ) (B → ℂ), (∀ y, e y = Fm Q y) ∧ z ∈ e.source ∧ AnalyticAt ℂ e.symm (Fm Q z) :=
  loc_inv (Fm_an Q z) (Fm_inv cs P hm hz)

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include hM hω hp

/-- **the section of the polynomial map over the tube `Re w_j > 0`** -/
theorem sect : ∃ G : (B → ℂ) → B → ℂ, (∀ w ∈ RT B, AnalyticAt ℂ G w ∧ G w ∈ Rg cs ∧ Fm Q (G w) = w) ∧ ∀ x ∈ oCh M, G (Fm Q (re2c x)) = re2c x := by
  obtain ⟨l, hl, hyp⟩ := hyper cs P
  have : Finite (W × B) := inferInstance
  obtain ⟨u, hu⟩ := avoid hl
  set L : W × B → (B → ℂ) →L[ℂ] ℂ := fun i => ∑ j, (l i j : ℂ) • ContinuousLinearMap.proj j with hL
  have hLa : ∀ i w, L i w = ∑ j, (l i j : ℂ) * w j := fun i w => by simp [hL, sum_apply]
  have hLu : ∀ i, L i (re2c u) ≠ 0 := fun i => by
    rw [hLa]
    have := hu i
    show ∑ j, (l i j : ℂ) * ((u j : ℝ) : ℂ) ≠ 0
    exact_mod_cast this
  set D : Set (B → ℂ) := {w | w ∈ RT B ∧ ∀ i, L i w ≠ 0} with hD
  have hDo : IsOpen D := off_open rt_open
  have hDR : ∀ z, Fm Q z ∈ D → z ∈ Rg cs := fun z hz => by
    by_contra h
    obtain ⟨i, hi⟩ := hyp z h
    exact hz.2 i (by rw [hLa]; exact hi)
  have hprop := Fm_proper cs P hm hM hω hp
  have hloc : IsLocalHomeomorphOn (Fm Q) (Rg cs) := IsLocalHomeomorphOn.mk _ _ fun z hz => by
    obtain ⟨e, h1, h2, -⟩ := chart cs P hm hz
    exact ⟨e, h2, fun y _ => (h1 y).symm⟩
  have hcov : IsCoveringMapOn (Fm Q) D := by
    refine hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun w hw => ?_) (hloc.mono fun z hz => hDR z hz)
    have h1 : IsCompact (Fm Q ⁻¹' {w}) := hprop.isCompact_preimage isCompact_singleton
    refine h1.finite (IsDiscrete.of_openPartialHomeomorph (Fm Q) subset_rfl fun z hz => ?_)
    obtain ⟨e, h2, h3, -⟩ := chart cs P hm (hDR z (by rw [show Fm Q z = w from hz]; exact hw))
    exact ⟨e, h3, funext h2⟩
  obtain ⟨ψ, s1, s2, s3, s4⟩ := PP_symm cs hm hM hω hp
  have hst : ∀ v : B → ℝ, (∀ j, 0 < v j) → re2c (ψ v) ∈ Rg cs ∧ Fm Q (re2c (ψ v)) = re2c v := fun v hv => by
    refine ⟨Rg_tube cs ?_, funext fun j => ?_⟩
    · have h1 := s3 v hv
      intro j
      have h2 := h1 j
      have h3 : pr M (simpleRoot j) (re2c (ψ v)) = ((prR M (simpleRoot j) (ψ v) : ℝ) : ℂ) := by
        rw [prR_apply]; simp [pr, re2c, sum_apply]
      rw [h3, Complex.ofReal_re]; exact h2
    · rw [Fm_re cs P hm hM hω hp (s1 v fun j => (hv j).le).1, (s1 v fun j => (hv j).le).2]; rfl
  have hψc : ∀ v : B → ℝ, (∀ j, 0 < v j) → ContinuousAt (fun v => re2c (ψ v)) v := fun v hv => by
    have h1 : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    exact h1.continuousAt.comp (s4 v hv).continuousAt
  set γ : I × D → B → ℂ := fun q j => ((q.2.1 j).re : ℂ) + ((q.1 : ℝ) : ℂ) * (((q.2.1 j).im : ℂ) * Complex.I) with hγ
  have hγc : Continuous γ := by
    refine continuous_pi fun j => ?_
    have h1 : Continuous fun q : I × D => q.2.1 j := (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp h1)).add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp h1)).mul continuous_const))
  have hγ1 : ∀ w : D, γ (1, w) = w.1 := fun w => funext fun j => by simp [hγ, Complex.re_add_im]
  have hγ0 : ∀ w : D, γ (0, w) = re2c fun j => (w.1 j).re := fun w => funext fun j => by simp [hγ, re2c]
  have hγD : ∀ (w : D) (s : I), s ≠ 0 → γ (s, w) ∈ D := fun w s hs => by
    have hs' : (s : ℝ) ≠ 0 := fun h => hs (Subtype.ext h)
    refine ⟨fun j => by simpa [hγ] using w.2.1 j, fun i h => w.2.2 i ?_⟩
    rw [hLa] at h ⊢
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp [hγ, Complex.re_sum, Complex.im_sum] at e1 e2
    have e3 : ∑ j, l i j * (w.1 j).im = 0 := by
      have : (s : ℝ) * ∑ j, l i j * (w.1 j).im = 0 := by rw [Finset.mul_sum, ← e2]; exact Finset.sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.1 this).resolve_left hs'
    refine Complex.ext ?_ ?_
    · simpa [Complex.re_sum] using e1
    · simpa [Complex.im_sum] using e3
  have hlift : ∀ w : D, ∃ g : C(I, B → ℂ), (∀ s, Fm Q (g s) = γ (s, w)) ∧ g 0 = re2c (ψ fun j => (w.1 j).re) := fun w => by
    obtain ⟨h1, h2⟩ := hst (fun j => (w.1 j).re) w.2.1
    obtain ⟨e, h3, h4, -⟩ := chart cs P hm h1
    exact lift_start hcov ⟨fun s => γ (s, w), hγc.comp (Continuous.prodMk_left w)⟩ (hγD w) e h3 h4 (by rw [h2]; exact (hγ0 w).symm)
  choose g hg1 hg2 using hlift
  have hgR : ∀ w s, g w s ∈ Rg cs := fun w s => by
    by_cases hs : s = 0
    · subst hs; rw [hg2]; exact (hst _ w.2.1).1
    · exact hDR _ (by rw [hg1]; exact hγD w s hs)
  set pr' : Rg cs → B → ℂ := fun z => Fm Q z.1 with hpr'
  have hloc' : IsLocalHomeomorph pr' := by
    have h3 : IsLocalHomeomorph (Subtype.val : Rg cs → B → ℂ) := (Rg_open cs).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h3 ⊢
    exact hloc.comp h3 fun x _ => x.2
  have hsep : IsSeparatedMap pr' := T2Space.isSeparatedMap _
  have hjoint : Continuous fun q : I × D => (⟨g q.2 q.1, hgR q.2 q.1⟩ : Rg cs) := by
    refine hloc'.continuous_lift hsep ⟨γ, hγc⟩ (funext fun q => hg1 q.2 q.1) ?_ fun w => (g w).continuous.subtype_mk _
    refine Continuous.subtype_mk ?_ _
    simp only [hg2]
    refine continuous_iff_continuousAt.2 fun w => ?_
    have h1 : Continuous fun w : D => fun j => (w.1 j).re := continuous_pi fun j => Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val)
    exact ContinuousAt.comp (g := fun v => re2c (ψ v)) (f := fun w : D => fun j => (w.1 j).re) (hψc _ w.2.1) h1.continuousAt
  classical
  set Γ : (B → ℂ) → B → ℂ := fun w => if h : w ∈ D then g ⟨w, h⟩ 1 else 0 with hΓ
  have hΓe : ∀ w (h : w ∈ D), Γ w = g ⟨w, h⟩ 1 := fun w h => by simp only [hΓ, dif_pos h]
  have hΓF : ∀ w ∈ D, Fm Q (Γ w) = w := fun w h => by rw [hΓe w h, hg1, hγ1]
  have hΓR : ∀ w ∈ D, Γ w ∈ Rg cs := fun w h => by rw [hΓe w h]; exact hgR _ _
  have hΓc : ∀ w ∈ D, ContinuousAt Γ w := fun w h => by
    have h1 : ContinuousOn Γ D := by
      rw [continuousOn_iff_continuous_restrict]
      have h2 : Continuous fun w : D => ((⟨g w 1, hgR w 1⟩ : Rg cs) : B → ℂ) := continuous_subtype_val.comp (hjoint.comp (Continuous.prodMk_right 1))
      exact h2.congr fun w => (hΓe w.1 w.2).symm
    exact h1.continuousAt (hDo.mem_nhds h)
  have hΓa : ∀ w ∈ D, AnalyticAt ℂ Γ w := fun w h => by
    obtain ⟨e, h1, h2, h3⟩ := chart cs P hm (hΓR w h)
    rw [hΓF w h] at h3
    refine h3.congr ?_
    filter_upwards [(hΓc w h).eventually (e.open_source.mem_nhds h2), hDo.mem_nhds h] with y hy hyD
    have h4 := e.left_inv hy
    rw [h1, hΓF y hyD] at h4; exact h4
  obtain ⟨G, hG1, hG2⟩ := ext_glob (Γ := Γ) rt_open hLu (fun w hw hwL => hΓa w ⟨hw, hwL⟩) fun w₀ h0 => by
    have h1 : IsCompact (Fm Q ⁻¹' Metric.closedBall w₀ 1) := hprop.isCompact_preimage (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ := h1.isBounded.exists_norm_le
    refine ⟨C, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds w₀ one_pos, rt_open.mem_nhds h0] with w hw hwT hwL
    exact hC _ (by rw [Set.mem_preimage, hΓF w ⟨hwT, hwL⟩]; exact hw)
  have hGF : ∀ w ∈ RT B, Fm Q (G w) = w := fun w hw => by
    refine tendsto_nhds_unique_of_frequently_eq ((Fm_cont Q).continuousAt.comp (hG1 w hw).continuousAt) continuousAt_id (((off_freq hLu w).and_eventually (rt_open.eventually_mem hw)).mono ?_)
    rintro y ⟨h1, h2⟩
    show Fm Q (G y) = y
    rw [hG2 y h2 h1, hΓF y ⟨h2, h1⟩]
  have hGR : ∀ w ∈ RT B, G w ∈ Rg cs := fun w hw => by
    refine jac_reg cs P hm fun h => ?_
    have h1 : HasFDerivAt (fun w => Fm Q (G w)) ((fderiv ℂ (Fm Q) (G w)).comp (fderiv ℂ G w)) w := (Fm_an Q (G w)).differentiableAt.hasFDerivAt.comp w (hG1 w hw).hasFDerivAt
    have h2 : HasFDerivAt (fun w => Fm Q (G w)) (ContinuousLinearMap.id ℂ (B → ℂ)) w := (hasFDerivAt_id w).congr_of_eventuallyEq (by filter_upwards [rt_open.mem_nhds hw] with y hy using hGF y hy)
    have h3 := h1.unique h2
    set N : Matrix B B ℂ := Matrix.of fun k l => fderiv ℂ G w (Pi.single l 1) k with hN
    have h4 : CLSOL.Jm (fun i z => MvPolynomial.eval z (Q i)) (G w) * N = 1 := by
      ext i l
      have h5 : fderiv ℂ (Fm Q) (G w) (fderiv ℂ G w (Pi.single l 1)) i = (Pi.single l 1 : B → ℂ) i := by
        have := congrArg (fun A : (B → ℂ) →L[ℂ] (B → ℂ) => A (Pi.single l 1) i) h3; exact this
      rw [Fm_fd cs P hm] at h5
      have h7 : (1 : Matrix B B ℂ) i l = (Pi.single l 1 : B → ℂ) i := by rw [Matrix.one_apply, Pi.single_apply]
      rw [Matrix.mul_apply, h7, ← h5]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h6 := congrArg Matrix.det h4
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h6
    exact zero_ne_one h6
  refine ⟨G, fun w hw => ⟨?_, hGR w hw, hGF w hw⟩, fun x hx => ?_⟩
  · obtain ⟨e, h1, h2, h3⟩ := chart cs P hm (hGR w hw)
    rw [hGF w hw] at h3
    refine h3.congr ?_
    filter_upwards [(hG1 w hw).continuousAt.eventually (e.open_source.mem_nhds h2), rt_open.mem_nhds hw] with y hy hyD
    have h4 := e.left_inv hy
    rw [h1, hGF y hyD] at h4; exact h4
  have hreal : ∀ v : B → ℝ, (∀ j, 0 < v j) → re2c v ∈ D → G (re2c v) = re2c (ψ v) := fun v hv hvD => by
    rw [hG2 _ hvD.1 hvD.2, hΓe _ hvD]
    have h0 := hst v hv
    have hre : (fun j => ((re2c v) j).re) = v := funext fun j => Complex.ofReal_re _
    have h1 := hsep.eq_of_comp_eq hloc'.isLocallyInjective (A := I) (g₁ := fun s => (⟨g ⟨_, hvD⟩ s, hgR _ s⟩ : Rg cs)) (g₂ := fun _ => ⟨re2c (ψ v), h0.1⟩) ((g _).continuous.subtype_mk _) continuous_const (by
      funext s
      show Fm Q (g ⟨_, hvD⟩ s) = Fm Q (re2c (ψ v))
      rw [hg1, h0.2]
      funext j
      simp [hγ, re2c]) 0 (Subtype.ext (by show g ⟨_, hvD⟩ 0 = _; rw [hg2]; simp only [hre]))
    exact congrArg Subtype.val (congrFun h1 1)
  have hx' : x ∈ cCh M := fun j => (hx j).le
  have hv : ∀ j, 0 < PP p x j := (PP_open cs hm hM hω hp hx').1 hx
  have hFx : Fm Q (re2c x) = re2c (PP p x) := funext fun j => Fm_re cs P hm hM hω hp hx' j
  rw [hFx]
  have hc : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have h1 : ContinuousAt (fun v => G (re2c v)) (PP p x) := by
    have h2 : re2c (PP p x) ∈ RT B := fun j => by show 0 < (((PP p x j : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; exact hv j
    exact ContinuousAt.comp (g := G) (f := re2c) (hG1 _ h2).continuousAt hc.continuousAt
  have h2 : ∃ᶠ v in 𝓝 (PP p x), (∀ j, 0 < v j) ∧ re2c v ∈ D := by
    have h3 : Tendsto (fun t : ℝ => PP p x + t • u) (𝓝[≠] 0) (𝓝 (PP p x)) := by
      have h1 : Continuous fun s : ℝ => PP p x + s • u := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h3.frequently (Eventually.frequently ?_)
    have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ j, 0 < (PP p x + t • u) j := by
      rw [Filter.eventually_all]
      exact fun j => ((continuous_apply j).continuousAt.tendsto.comp h3).eventually (lt_mem_nhds (hv j))
    have h5 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ∑ j, l i j * (PP p x + t • u) j ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      have h6 : ∀ t : ℝ, ∑ j, l i j * (PP p x + t • u) j = ∑ j, l i j * PP p x j + t * ∑ j, l i j * u j := fun t => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [h6]
      by_cases h7 : ∑ j, l i j * PP p x j = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h7, zero_add]; exact mul_ne_zero ht (hu i)
      · have h8 : Tendsto (fun t : ℝ => ∑ j, l i j * PP p x j + t * ∑ j, l i j * u j) (𝓝[≠] 0) (𝓝 (∑ j, l i j * PP p x j + 0 * ∑ j, l i j * u j)) := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul, add_zero] at h8
        exact h8.eventually_ne h7
    filter_upwards [h4, h5] with t h6 h7
    refine ⟨h6, fun j => by show 0 < ((((PP p x + t • u) j : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; exact h6 j, fun i => ?_⟩
    rw [hLa]
    have := h7 i
    show ∑ j, (l i j : ℂ) * (((PP p x + t • u) j : ℝ) : ℂ) ≠ 0
    exact_mod_cast this
  have h3 := tendsto_nhds_unique_of_frequently_eq h1 (hψc _ hv) (h2.mono fun v h => hreal v h.1 h.2)
  have h4 : G (re2c (PP p x)) = re2c (ψ (PP p x)) := h3
  rw [h4, s2 x hx']

end

end Sect

end TUBEM

end
