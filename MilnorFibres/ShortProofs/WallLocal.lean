/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.SimpleRR
import Library.MilnorTools.LcESBridge

/-!
# Lemma 3.2, step: the local data of the normal model (Lemma A.1)

HAND PROOF. Let `z` be a real point of the closed chamber, `W_z` its group, with the components `K`. Lemma A.1 gives near `z` a holomorphic map `π_K` with values in `V_K`, `π_K(z) = 0`, with differential `pr_K` at `z`, which commutes with `W_z`, takes flat functions of `W_K` to flat functions of `W`,
and with `b(π_K(x)) = b(x) u_b(x)`, `u_b(z) = 1`, for the roots `b` of `W_K`.
(1) `into`, `into_lim`: by the differential, `π_K(z + rζ)/r → pr_K ζ` for `r → 0+`, uniformly for `ζ` in a compact set.
(2) `Red.fac_pos`, `Red.real`: near `z` the factors `u_b` have positive real part, so `π_K` takes a real point of `C` near `z` into the tube `C_K + iV_K` and a real point of a wall `H_i` to the wall of `α_i`.
(3) `hom_cl`: a flat function is homogeneous of degree `κ = 1 + mh/2` on the closed tube; on the open tube by the Euler equation of the system, on the boundary by continuity.
(4) `seg_eq`: two analytic functions that are equal near one end of a segment are equal near the other end. QED

FIDELITY STATEMENT. A support file of Lemma 3.2. The structure `Red` lists the clauses of Lemma A.1 that are used, and `red_ex` proves them from the proved form of Lemma A.1. `tube M` is `C + iV`, `re2c x` a real point as a point of `V_ℂ`. No published theorem is a hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
namespace MilnorFibres.WallLocal
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSLINK (em pcs pchi Comps)
open SOLM (IsSolm)
open CLSOL (RR mem_RR)
open CLHREAL (wC PR mem_PR Dj)
open HREALM (EBm IsTurnm)
open CLHREAL (lc)
open OBEDGE (tube re2c cCh oCh prR pr_re2c)
open Z3Flat
open Z3Sec (YC Zr Nr)
open LINKM (Pts)
attribute [local instance] FUSSLINK.setFin

/-! ### two general lemmas -/
section Gen
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `g (z + r ζ) / r` is near `L ζ`, uniformly for `ζ` in a compact set -/
theorem into {g : E → F} {L : E →L[ℂ] F} {z : E} (h : HasFDerivAt g L z) (h0 : g z = 0) {K : Set E} (hK : IsCompact K) {O : Set F} (hO : IsOpen O) (hKO : ∀ ζ ∈ K, L ζ ∈ O) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ζ ∈ K, ((r : ℂ))⁻¹ • g (z + (r : ℂ) • ζ) ∈ O := by
  obtain ⟨δ, hδ, h1⟩ := (hK.image L.continuous).exists_thickening_subset_open hO (by rintro _ ⟨ζ, hζ, rfl⟩; exact hKO ζ hζ)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hR0 : 0 < |R| + 1 := by positivity
  have h2 := (h.isLittleO.def (show 0 < δ / (2 * (|R| + 1)) by positivity))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / (|R| + 1) by positivity)] with r hr ζ hζ
  have hζR : ‖ζ‖ < |R| + 1 := lt_of_le_of_lt ((hR ζ hζ).trans (le_abs_self R)) (by linarith)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have h4 := h3 (z + (r : ℂ) • ζ) (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hn]
    calc r * ‖ζ‖ ≤ r * (|R| + 1) := mul_le_mul_of_nonneg_left hζR.le hr.1.le
      _ < ε := (lt_div_iff₀ hR0).1 hr.2)
  rw [h0, sub_zero, add_sub_cancel_left, map_smul, norm_smul, hn] at h4
  refine h1 (Metric.mem_thickening_iff.2 ⟨L ζ, ⟨ζ, hζ, rfl⟩, ?_⟩)
  rw [dist_eq_norm]
  have e : ((r : ℂ))⁻¹ • g (z + (r : ℂ) • ζ) - L ζ = ((r : ℂ))⁻¹ • (g (z + (r : ℂ) • ζ) - (r : ℂ) • L ζ) := by rw [smul_sub, inv_smul_smul₀ hr0]
  rw [e, norm_smul, norm_inv, hn, inv_mul_lt_iff₀ hr.1]
  refine lt_of_le_of_lt h4 ?_
  have h5 : δ / (2 * (|R| + 1)) * (r * ‖ζ‖) ≤ δ / (2 * (|R| + 1)) * (r * (|R| + 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hζR.le hr.1.le) (by positivity)
  have h6 : δ / (2 * (|R| + 1)) * (r * (|R| + 1)) = r * δ / 2 := by field_simp
  nlinarith [mul_pos hr.1 hδ]

theorem into_lim {g : E → F} {L : E →L[ℂ] F} {z : E} (h : HasFDerivAt g L z) (h0 : g z = 0) (ζ : E) : Tendsto (fun r : ℝ => ((r : ℂ))⁻¹ • g (z + (r : ℂ) • ζ)) (𝓝[>] 0) (𝓝 (L ζ)) := by
  refine tendsto_nhds.2 fun O hO hζ => ?_
  filter_upwards [into h h0 (isCompact_singleton (x := ζ)) hO (by rintro _ rfl; exact hζ)] with r hr using hr ζ rfl

/-- two analytic functions that are equal near one end of a segment are equal near the other end -/
theorem seg_eq {G : Set E} (hG : IsOpen G) {f g : E → ℂ} (hf : ∀ x ∈ G, AnalyticAt ℂ f x) (hg : ∀ x ∈ G, AnalyticAt ℂ g x) {x y : E} (hxy : segment ℝ x y ⊆ G) (h : f =ᶠ[𝓝 x] g) : f =ᶠ[𝓝 y] g := by
  have hc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, h1⟩ := hc.exists_thickening_subset_open hG hxy
  have h2 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Metric.thickening δ (segment ℝ x y)) (fun w hw => hf w (h1 hw)) (fun w hw => hg w (h1 hw)) ((convex_segment x y).thickening δ).isPreconnected (Metric.self_subset_thickening hδ _ (left_mem_segment ℝ x y)) h
  filter_upwards [Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ _ (right_mem_segment ℝ x y))] with w hw using h2 hw
end Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem re2c_add (x y : B → ℝ) (r : ℝ) : re2c (x + r • y) = re2c x + (r : ℂ) • re2c y := by funext i; simp [re2c]

/-- a flat function on the tube is homogeneous of the degree `κ`, also at the boundary -/
theorem hom_cl {f : (B → ℂ) → ℂ} (hf : BOUNDM.BVm cs χ m (tube M) f) (hM : IsIrreducible M) {r : ℝ} (hr : 0 < r) {y : B → ℂ} (hy : y ∈ closure (tube M)) :
    f ((r : ℂ) • y) = ((Real.exp (((m : ℝ) * χ.order + 2) / 2 * Real.log r) : ℝ) : ℂ) * f y := by
  have hs : ∀ {r : ℝ} (_ : 0 < r) {y : B → ℂ}, y ∈ tube M → (r : ℂ) • y ∈ tube M := fun {r} hr {y} hy j => by
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos hr (hy j)
  have hc : ∀ {y : B → ℂ}, y ∈ closure (tube M) → (r : ℂ) • y ∈ closure (tube M) := fun {y} hy => by
    rw [CLBOUND.closure_tube cs χ hM] at hy ⊢
    intro j
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_nonneg hr.le (hy j)
  have h1 : EqOn (fun y => f ((r : ℂ) • y)) (fun y => ((Real.exp (((m : ℝ) * χ.order + 2) / 2 * Real.log r) : ℝ) : ℂ) * f y) (tube M) := fun y hy => by
    have h2 := RK2M.hom_path (χ := χ) (m := m) (f := f) (z := y) (s := ((Real.log r : ℝ) : ℂ)) fun τ hτ => by
      have e : Complex.exp ((τ : ℂ) * ((Real.log r : ℝ) : ℂ)) = ((Real.exp (τ * Real.log r) : ℝ) : ℂ) := by push_cast; rfl
      rw [e]; exact hf.1 _ (hs (Real.exp_pos _) hy)
    have e : Complex.exp ((Real.log r : ℝ) : ℂ) = (r : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hr]
    rw [e] at h2
    show f _ = _
    rw [h2]; congr 1; unfold RK2M.km; push_cast; rfl
  exact h1.of_subset_closure (hf.2.comp (by fun_prop) fun y hy => hc hy) (continuousOn_const.mul hf.2) subset_closure subset_rfl hy

/-- **the local data of Lemma A.1 for one component `K`** -/
structure Red (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (K : Set B) (z : B → ℂ) (π : (B → ℂ) → K → ℂ) : Prop where
  cont : ∀ᶠ x in 𝓝 z, ContinuousAt π x
  zero : π z = 0
  der : HasFDerivAt π (CXV.prL cs K) z
  fac : ∀ i : K, ∃ u : (B → ℂ) → ℂ, ContinuousAt u z ∧ u z = 1 ∧ ∀ᶠ x in 𝓝 z, pr (F13.restrictMatrix M K) (simpleRoot i) (π x) = pr M (simpleRoot i.1) x * u x
  pull : ∀ᶠ x in 𝓝 z, (∀ b ∈ roots cs, pr M b x ≠ 0) → ∀ f, IsSolm (pcs cs K) (pchi χ K) m f (π x) → IsSolm cs χ m (fun y => f (π y)) x

variable (cs) in
/-- `ζ ↦ pr_{V_c} ζ` in simple coordinates -/
theorem prL_simple (K : Set B) (i : K) (ζ : B → ℂ) : pr (F13.restrictMatrix M K) (simpleRoot i) (CXV.prL cs K ζ) = pr M (simpleRoot i.1) ζ := by
  rw [CXV.proj_pr (CXV.prL_spec cs K), FUSSLINK.em_simple]

variable {K : Set B} {z : B → ℂ} {π : (B → ℂ) → K → ℂ}

/-- near `z` the factors `u_i` have positive real part -/
theorem Red.fac_pos (D : Red cs χ m K z π) : ∀ᶠ x in 𝓝 z, ∀ i : K, ∃ u : ℂ, 0 < u.re ∧ pr (F13.restrictMatrix M K) (simpleRoot i) (π x) = pr M (simpleRoot i.1) x * u := by
  haveI : Finite K := inferInstance
  refine eventually_all.2 fun i => ?_
  obtain ⟨u, h1, h2, h3⟩ := D.fac i
  have h4 : ∀ᶠ x in 𝓝 z, 0 < (u x).re := (Complex.continuous_re.continuousAt.comp h1).eventually_const_lt (by show 0 < (u z).re; rw [h2]; norm_num)
  filter_upwards [h3, h4] with x a b using ⟨u x, b, a⟩

/-- a real point of the closed chamber near `z` goes to the closed tube, a point of the open chamber to the tube -/
theorem Red.real (D : Red cs χ m K z π) (hK : IsIrreducible (F13.restrictMatrix M K)) : ∀ᶠ x in 𝓝 z, ∀ x' : B → ℝ, x = re2c x' → (x' ∈ oCh M → π x ∈ tube (F13.restrictMatrix M K)) ∧ (x' ∈ cCh M → π x ∈ closure (tube (F13.restrictMatrix M K))) ∧
    ∀ i : K, pr M (simpleRoot i.1) x = 0 → pr (F13.restrictMatrix M K) (simpleRoot i) (π x) = 0 := by
  filter_upwards [D.fac_pos] with x hx x' he
  have h1 : ∀ i : K, ∃ u : ℂ, 0 < u.re ∧ (pr (F13.restrictMatrix M K) (simpleRoot i) (π x)).re = prR M (simpleRoot i.1) x' * u.re := fun i => by
    obtain ⟨u, h2, h3⟩ := hx i
    exact ⟨u, h2, by rw [h3, he, pr_re2c, Complex.re_ofReal_mul]⟩
  refine ⟨fun h i => ?_, fun h => ?_, fun i h => ?_⟩
  · obtain ⟨u, h2, h3⟩ := h1 i
    rw [h3]; exact mul_pos (h i.1) h2
  · rw [CLBOUND.closure_tube (pcs cs K) (pchi χ K) hK]
    intro i
    obtain ⟨u, h2, h3⟩ := h1 i
    rw [h3]; exact mul_nonneg (h i.1) h2.le
  · obtain ⟨u, -, h3⟩ := hx i
    rw [h3, h, zero_mul]

/-- **the local data exist**, for the point `z` and the components of its group -/
theorem red_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ ∀ i ∈ N, b i = 0) :
    ∃ p : ∀ c, (B → ℂ) → P c → ℂ, (∀ c, Red cs χ m (P c) z (p c)) ∧
      (∀ (w : W) (u : ∀ c, F13.parabolic cs (P c)), wC cs w z = z → Pts cs w u → ∀ᶠ x in 𝓝 z, ∀ c, p c (wC cs w x) = wC (pcs cs (P c)) (u c) (p c x)) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ S, IsSector cs z S → ∀ x ∈ S, x ∈ Metric.ball z R → ∀ F, (∀ x ∈ S, IsSolm cs χ m F x) → Zr cs z S F →
        ∃ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) ∧ F =ᶠ[𝓝 x] fun y => ∑ c, f' c (p c y) := by
  obtain ⟨p, R, hR, h1, h2, h3, h4, h5, h6⟩ := PLZ5.normal_std hM χ hm hP hz
  refine ⟨p, fun c => ⟨(h1 c).1.eventually_continuousAt, (h1 c).2.1, (h1 c).2.2, fun i => ?_, ?_⟩, h2, R, hR, fun S hS x hx hxR => (h5 S hS x hx hxR).2.2⟩
  · obtain ⟨u, a1, a2, a3⟩ := h4 c (simpleRoot i) (PLZ5.simple_RR' (pcs cs (P c)) i)
    refine ⟨u, a1.continuousAt, a2, a3.mono fun x hx => ?_⟩
    rw [hx.2, FUSSLINK.em_simple]
  · filter_upwards [Metric.ball_mem_nhds z hR] with x hx hr f hf
    obtain ⟨b1, b2⟩ := h6 (fun _ => x) continuousOn_const fun t _ => ⟨hx, hr⟩
    have b3 := b2 (fun d _ y => if h : d = c then f (fun i => y ⟨i.1, by rw [h]; exact i.2⟩) else 0) fun d t ht => ⟨?_, Eventually.of_forall fun _ => EventuallyEq.rfl⟩
    · refine SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => ?_) (b3 0 ⟨le_rfl, zero_le_one⟩).1
      show (∑ d, _) = _
      rw [Finset.sum_eq_single c (fun d _ hd => by rw [dif_neg hd]) (fun h => absurd (Finset.mem_univ c) h), dif_pos rfl]
    · by_cases h : d = c
      · subst h
        simpa using hf
      · simp only [dif_neg h]
        exact SOLM.isSol_zero (pcs cs (P d)) (pchi χ (P d)) m _
end MilnorFibres.WallLocal
#print axioms MilnorFibres.WallLocal.red_ex
#print axioms MilnorFibres.WallLocal.hom_cl
#print axioms MilnorFibres.WallLocal.Red.real
#print axioms MilnorFibres.WallLocal.seg_eq
#print axioms MilnorFibres.WallLocal.into_lim
