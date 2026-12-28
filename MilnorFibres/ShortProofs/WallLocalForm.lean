/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.WallCompare

/-!
# Lemma 3.2, step: the local form at the open wall

HAND PROOF. (1) `rank_one`. For `W = A_1` the degree is `κ = 1 + m · 2/2 = m + 1`; so the wall function is `α^(m+1)`, scaled to `1` at `ω`.
(2) `form_at`. Let `x_0` be a point of the open wall `H_j`. Its group is `{1, s_j}`. By Lemma A.1 `p_j = f' ∘ π` near a point of the sector `C + iV` at `x_0`, with a flat function `f' = A α^(m+1)` of `A_1`, and `α(π(y)) = α_j(y) u(y)` with a holomorphic function `u`, `u(x_0) = 1`. So `p_j = α_j^(m+1) e`
with `e = A u^(m+1)`, and `A ≠ 0` since `p_j > 0` on `C`. By analytic continuation this holds on the whole part of the tube near `x_0`.
(3) `form`. For each `x_0` take the open convex set `U(x_0) = {y : |α_k(y) - α_k(x_0)| < r for each k}` with a small `r`. If `y` lies in two of these sets, replace `α_j(y)` by a small positive number: the new point is in both sets and in the tube. There the two factors `e` are equal to `p_j/α_j^(m+1)`, so they are equal on the convex overlap.
So the factors join to one holomorphic function without zeros on the union `N` of the sets, which contains the open wall. QED

FIDELITY STATEMENT. A support file of Lemma 3.2. `N` is an open set of `V_ℂ`, `e` a holomorphic function on `N` without zeros, and `p_j = α_j^(m+1) e` on `N ∩ (C + iV)`. The library roots have square `1`; the constant goes into `e`. `m ≥ 1`. No published theorem is a hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
namespace MilnorFibres.WallLocalForm
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSLINK (em pcs pchi Comps)
open SOLM (IsSolm)
open CLSOL (RR mem_RR)
open CLHREAL (wC PR mem_PR Dj lc)
open HREALM (EBm IsTurnm)
open OBEDGE (tube re2c cCh oCh prR pr_re2c)
open Z3Flat
open Z3Sec (YC Zr Nr)
open LINKM (Pts)
open MilnorFibres.WallLocal
open MilnorFibres.WallCompare
attribute [local instance] FUSSLINK.setFin
local notation "gf" => F16.CoxeterMatrix.geometricForm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-! ### rank one -/

/-- the Coxeter number of `A_1` is `2` -/
theorem order_one (hu : ∀ i k : B, i = k) (j : B) : χ.order = 2 := by
  have hs : ∀ b : Bool, χ.prod b = if χ.colour j = b then cs.simple j else 1 := fun b => by
    split_ifs with h
    · have e : (Finset.univ.filter fun k => χ.colour k = b) = {j} := by ext k; simp [hu k j, h]
      unfold Bicolouring.prod
      exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
    · have e : (Finset.univ.filter fun k => χ.colour k = b) = ∅ := by ext k; simp [hu k j, h]
      unfold Bicolouring.prod
      exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_empty _ _)
  unfold Bicolouring.order
  rw [hs, hs]
  have := F16.Glue.orderOf_simple cs j
  cases χ.colour j <;> simpa using this

/-- **rank one**: the wall function is `(α_j/α_j(ω_j))^(m+1)` -/
theorem rank_one (hu : ∀ i k : B, i = k) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) (j : B) {y : B → ℂ} (hy : y ∈ tube M) :
    p j y = pr M (simpleRoot j) y ^ (m + 1) := by
  set a := pr M (simpleRoot j) y with ha
  have h1 : 0 < a.re := hy j
  have ha0 : a ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have hv : ∀ c : ℂ, pr M (simpleRoot j) (c • cv (ω j)) = c := fun c => by rw [map_smul, CLHREAL.pr_cv, CLBOUND.wt_val hω]; simp
  have hya : y = a • cv (ω j) := ext_simple cs fun i => by rw [hu i j, hv]
  have he : Complex.exp (Complex.log a) = a := Complex.exp_log ha0
  have h2 := RK2M.hom_path (χ := χ) (m := m) (f := p j) (z := cv (ω j)) (s := Complex.log a) fun τ hτ => (E.bv j).1 _ fun i => by
    rw [hu i j, hv, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h3 : |Complex.arg a| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)
    have h4 : (((τ : ℂ) * Complex.log a)).im = τ * Complex.arg a := by rw [Complex.im_ofReal_mul, Complex.log_im]
    rw [h4]
    have h5 := abs_lt.1 h3
    constructor <;> nlinarith [hτ.1, hτ.2, Real.pi_pos]
  rw [he, ← hya, E.edge cs hω, ite_eq_left rfl, mul_one] at h2
  rw [h2]
  have h6 : RK2M.km χ m = ((m + 1 : ℕ) : ℂ) := by unfold RK2M.km; rw [order_one hu j]; push_cast; ring
  rw [h6, Complex.exp_nat_mul, he]

/-! ### the chart at a point of the open wall -/

/-- the part of the tube near a real point of the closed chamber is a sector -/
theorem tube_sector' (hM : IsIrreducible M) {x₀ : B → ℝ} (hx₀ : x₀ ∈ cCh M) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, IsSector cs (re2c x₀) {x | x ∈ Metric.ball (re2c x₀) ρ ∧ x ∈ tube M} := by
  obtain ⟨v, hv⟩ := CLHREAL.rho_ex cs
  set z : B → ℂ := re2c x₀ with hzd
  have hzp : ∀ k, pr M (simpleRoot k) z = ((prR M (simpleRoot k) x₀ : ℝ) : ℂ) := fun k => by rw [hzd, pr_re2c]
  have h1 : ∀ᶠ x in 𝓝 z, ∀ b ∈ RR cs, pr M b z ≠ 0 → pr M b x ≠ 0 := (RR cs).eventually_all.2 fun b _ => by
    by_cases h : pr M b z = 0
    · exact Eventually.of_forall fun x h' => absurd h h'
    · exact ((pr M b).continuous.continuousAt.eventually_ne h).mono fun x hx _ => hx
  have h2 : ∀ᶠ x in 𝓝 z, ∀ k, pr M (simpleRoot k) z ≠ 0 → 0 < (pr M (simpleRoot k) x).re := eventually_all.2 fun k => by
    by_cases hk : pr M (simpleRoot k) z = 0
    · exact Eventually.of_forall fun x h' => absurd hk h'
    · have h0 : 0 < (pr M (simpleRoot k) z).re := by
        rw [hzp] at hk ⊢
        rw [Complex.ofReal_re]; exact lt_of_le_of_ne (hx₀ k) fun h => hk (by rw [← h, Complex.ofReal_zero])
      have h1 : ContinuousAt (fun x => (pr M (simpleRoot k) x).re) z := (Complex.continuous_re.comp (pr M (simpleRoot k)).continuous).continuousAt
      exact (h1.eventually_const_lt h0).mono fun x hx _ => hx
  obtain ⟨ρ₀, hρ₀, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hlim : Tendsto (fun r : ℝ => z + (r : ℂ) • cv v) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun r : ℝ => z + (r : ℂ) • cv v := by fun_prop
    exact (h.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually (Metric.ball_mem_nhds z hρ.1)).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have ht₀ : z + (r : ℂ) • cv v ∈ tube M := fun k => by
    rw [map_add, map_smul, hzp, CLHREAL.pr_cv, hv, smul_eq_mul, Complex.ofReal_one, mul_one, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos (hx₀ k) hr0
  have hsub : ∀ x ∈ Metric.ball z ρ, x ∈ Metric.ball z ρ₀ := fun x hx => Metric.ball_subset_ball hρ.2.le hx
  have hpos : ∀ b ∈ roots cs, ∀ x ∈ tube M, ∀ y ∈ tube M, 0 < (1 * pr M b x).re * (1 * pr M b y).re := fun b hb x hx y hy => by
    rw [one_mul, one_mul]
    rcases (F73.Bridge.root_nonneg_or_nonpos cs hb).1 with h | h
    · have hb' := (mem_PR cs).2 ⟨hb, h⟩
      exact mul_pos (CLHREAL.re_pos cs hb' hx) (CLHREAL.re_pos cs hb' hy)
    · have hb' : -b ∈ PR cs := (mem_PR cs).2 ⟨(mem_RR cs).1 (CLSOL.neg_RR cs ((mem_RR cs).2 hb)), fun i => by have := h i; simpa using this⟩
      have h4 := CLHREAL.re_pos cs hb' hx
      have h5 := CLHREAL.re_pos cs hb' hy
      rw [CLSOL.pr_neg, Complex.neg_re] at h4 h5
      nlinarith
  have h0 : z + (r : ℂ) • cv v ∈ {x | x ∈ Metric.ball z ρ ∧ ∀ b ∈ roots cs, pr M b z = 0 → (1 * pr M b x).re ≠ 0} := ⟨hr, fun b hb _ h => by
    have := hpos b hb _ ht₀ _ ht₀
    rw [h, mul_zero] at this; exact lt_irrefl _ this⟩
  refine ⟨1, ρ, z + (r : ℂ) • cv v, norm_one, hρ.1, fun x hx b hb h => (h3 x (hsub x hx)).1 b ((mem_RR cs).2 hb) h, h0, ?_⟩
  rw [comp_eq cs h0]
  ext x
  refine and_congr_right fun hx => ⟨fun h b hb _ => hpos b hb _ ht₀ _ h, fun h k => ?_⟩
  by_cases hk : pr M (simpleRoot k) z = 0
  · have h7 := h (simpleRoot k) (F16.Glue.simpleRoot_mem_roots cs k) hk
    rw [one_mul, one_mul] at h7
    exact (pos_iff_pos_of_mul_pos h7).1 (ht₀ k)
  · exact (h3 x (hsub x hx)).2 k hk

/-- **the local form at one point of the open wall** -/
theorem form_at (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) (j : B)
    {x₀ : B → ℝ} (hj : prR M (simpleRoot j) x₀ = 0) (hk : ∀ k, k ≠ j → 0 < prR M (simpleRoot k) x₀) :
    ∃ e : (B → ℂ) → ℂ, ∀ᶠ y in 𝓝 (re2c x₀), AnalyticAt ℂ e y ∧ e y ≠ 0 ∧ (y ∈ tube M → p j y = pr M (simpleRoot j) y ^ (m + 1) * e y) := by
  classical
  obtain ⟨v, hv⟩ := CLHREAL.rho_ex cs
  set z : B → ℂ := re2c x₀ with hzd
  have hcC : x₀ ∈ cCh M := fun k => by
    by_cases h : k = j
    · rw [h, hj]
    · exact (hk k h).le
  have hzp : ∀ k, pr M (simpleRoot k) z = ((prR M (simpleRoot k) x₀ : ℝ) : ℂ) := fun k => by rw [hzd, pr_re2c]
  have hzj : pr M (simpleRoot j) z = 0 := by rw [hzp, hj, Complex.ofReal_zero]
  obtain ⟨n, P, hP⟩ := FUSSLINK.comps_exist M (Finset.univ.erase j)
  have hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ ∀ i ∈ Finset.univ.erase j, b i = 0 := fun b hb => by
    rw [Z3Sec.root_sum ((mem_RR cs).1 hb) fun k => by rw [hzp]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hcC k⟩]
    refine forall_congr' fun i => ?_
    by_cases h : i = j
    · subst h; simp [hzj]
    · have : pr M (simpleRoot i) z ≠ 0 := by rw [hzp]; exact_mod_cast (hk i h).ne'
      simp [h, this]
  obtain ⟨c, hjc⟩ := (hP.cover j).1 (by simp)
  have hPd : ∀ d, ∀ i : P d, i.1 = j := fun d i => by
    have := (hP.cover i.1).2 ⟨d, i.2⟩
    simpa using this
  have hdc : ∀ d, d = c := fun d => by
    by_contra h
    obtain ⟨i⟩ := (hP.irr d).1
    exact Set.disjoint_left.1 (hP.disj d c h) i.2 (by rw [hPd d i]; exact hjc)
  obtain ⟨π, R, hR, h1, -, -, h4, h5, -⟩ := PLZ5.normal_std hM χ hm hP hz
  obtain ⟨u, u1, u2, u3⟩ := h4 c (simpleRoot ⟨j, hjc⟩) (PLZ5.simple_RR' (pcs cs (P c)) ⟨j, hjc⟩)
  have hu : ∀ i k : P c, i = k := fun i k => Subtype.ext ((hPd c i).trans (hPd c k).symm)
  obtain ⟨ω', hω'⟩ := F9.Glue.exists_isFundamentalWeights (pcs cs (P c))
  obtain ⟨p', q', E'⟩ := EBm.ex (pcs cs (P c)) hm (hP.irr c) (pchi χ (P c)) hω'
  -- a good ball
  have g1 : ∀ᶠ y in 𝓝 z, AnalyticAt ℂ u y ∧ 0 < (u y).re ∧ ContinuousAt (π c) y ∧ pr (F13.restrictMatrix M (P c)) (simpleRoot ⟨j, hjc⟩) (π c y) = pr M (simpleRoot j) y * u y := by
    have a1 : ∀ᶠ y in 𝓝 z, 0 < (u y).re := (Complex.continuous_re.continuousAt.comp u1.continuousAt).eventually_const_lt (by show 0 < (u z).re; rw [u2]; norm_num)
    filter_upwards [u1.eventually_analyticAt, a1, (h1 c).1.eventually_continuousAt, u3] with y b1 b2 b3 b4
    refine ⟨b1, b2, b3, ?_⟩
    rw [b4.2, FUSSLINK.em_simple]
  obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 g1
  obtain ⟨ρ, hsec, hρ⟩ := ((tube_sector' (cs := cs) hM hcC).and (Ioo_mem_nhdsGT (lt_min hρ₀ hR))).exists
  have hρ0 : ∀ y ∈ Metric.ball z ρ, y ∈ Metric.ball z ρ₀ := fun y hy => Metric.ball_subset_ball (hρ.2.le.trans (min_le_left _ _)) hy
  have hρR : ∀ y ∈ Metric.ball z ρ, y ∈ Metric.ball z R := fun y hy => Metric.ball_subset_ball (hρ.2.le.trans (min_le_right _ _)) hy
  -- the start point
  have hlim : Tendsto (fun r : ℝ => re2c (x₀ + r • (v : B → ℝ))) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun r : ℝ => z + (r : ℂ) • re2c (v : B → ℝ) := by fun_prop
    exact ((h.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds).congr fun r => (re2c_add _ _ _).symm
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually (Metric.ball_mem_nhds z hρ.1)).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  set x' : B → ℝ := x₀ + r • (v : B → ℝ) with hx'
  have hxp : ∀ k, prR M (simpleRoot k) x' = prR M (simpleRoot k) x₀ + r := fun k => by
    rw [hx', map_add, map_smul, OBEDGE.prR_coe, hv, smul_eq_mul, mul_one]
  have hxC : x' ∈ oCh M := fun k => by rw [hxp]; exact add_pos_of_nonneg_of_pos (hcC k) hr0
  set x₁ := re2c x' with hx₁
  have hx₁T : x₁ ∈ tube M := OBEDGE.re2c_tube.2 hxC
  have hπ : π c x₁ ∈ tube (F13.restrictMatrix M (P c)) := fun i => by
    obtain ⟨-, b2, -, b4⟩ := hb x₁ (hρ0 _ hr)
    rw [hu i ⟨j, hjc⟩, b4, hx₁, pr_re2c, Complex.re_ofReal_mul]; exact mul_pos (hxC j) b2
  have hZr : Zr cs z {x | x ∈ Metric.ball z ρ ∧ x ∈ tube M} (p j) := by
    filter_upwards [(Nr.of_sector hsec).near] with y hy hyY
    have a1 : y ∈ closure (tube M) := closure_mono (show {x | x ∈ Metric.ball z ρ ∧ x ∈ tube M} ⊆ tube M from fun x hx => hx.2) (hy hyY)
    have a2 := p_wall hM hω E j a1 (hyY _ (F16.Glue.simpleRoot_mem_roots cs j) hzj)
    have a3 := (((E.bv j).2 y a1).mono (fun x (hx : x ∈ {x | x ∈ Metric.ball z ρ ∧ x ∈ tube M}) => subset_closure hx.2)).tendsto
    rwa [a2] at a3
  obtain ⟨f', hf', hfe⟩ := (h5 _ hsec x₁ ⟨hr, hx₁T⟩ (hρR _ hr)).2.2 (p j) (fun x hx => (E.bv j).1 x hx.2) hZr
  obtain ⟨F, ⟨k1, k2⟩, -⟩ := SOLM.germ_ex (pcs cs (P c)) (pchi χ (P c)) m (hP.irr c) OBEDGE.isOpen_tube OBEDGE.convex_tube (OBEDGE.noMirror_tube (pcs cs (P c))) hπ (hf' c)
  obtain ⟨A, hA⟩ := HREALM.lc_ex (pcs cs (P c)) hm (hP.irr c) hω' E' k1.1
  have hnear : p j =ᶠ[𝓝 x₁] fun y => pr M (simpleRoot j) y ^ (m + 1) * (A ⟨j, hjc⟩ * u y ^ (m + 1)) := by
    have hc1 : ContinuousAt (π c) x₁ := (hb x₁ (hρ0 _ hr)).2.2.1
    filter_upwards [hfe, hc1.eventually k2, hc1.eventually (OBEDGE.isOpen_tube.mem_nhds hπ), Metric.isOpen_ball.mem_nhds (hρ0 _ hr)] with y a1 a2 a3 a4
    rw [a1, Finset.sum_eq_single c (fun d _ hd => absurd (hdc d) hd) (fun h => absurd (Finset.mem_univ c) h), ← a2, hA _ a3]
    show (∑ i, _) = _
    rw [Finset.sum_eq_single ⟨j, hjc⟩ (fun i _ hi => absurd (hu i _) hi) (fun h => absurd (Finset.mem_univ _) h), rank_one hu (hP.irr c) hω' E' _ a3, (hb y a4).2.2.2]
    ring
  have hA0 : A ⟨j, hjc⟩ ≠ 0 := fun h => by
    have a1 := hnear.self_of_nhds
    simp only [h, zero_mul, mul_zero] at a1
    rw [hx₁, E.re j x' (fun k => (hxC k).le)] at a1
    exact (E.pos j x' (fun k => (hxC k).le) (hxC j).ne').ne' (by exact_mod_cast a1)
  refine ⟨fun y => A ⟨j, hjc⟩ * u y ^ (m + 1), ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hρ.1] with y hy
  have hu0 : u y ≠ 0 := fun h => by have := (hb y (hρ0 _ hy)).2.1; rw [h] at this; simp at this
  refine ⟨analyticAt_const.mul ((hb y (hρ0 _ hy)).1.pow _), mul_ne_zero hA0 (pow_ne_zero _ hu0), fun hyT => ?_⟩
  refine (seg_eq (G := Metric.ball z ρ ∩ tube M) (Metric.isOpen_ball.inter OBEDGE.isOpen_tube) (fun x hx => ((E.bv j).1 x hx.2).1) (fun x hx => ?_) (((convex_ball z ρ).inter OBEDGE.convex_tube).segment_subset ⟨hr, hx₁T⟩ ⟨hy, hyT⟩) hnear).self_of_nhds
  exact ((pr M (simpleRoot j)).analyticAt x |>.pow _).mul (analyticAt_const.mul ((hb x (hρ0 _ hx.1)).1.pow _))

/-- **the local form along the whole open wall** -/
theorem form (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) (j : B) :
    ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ), IsOpen N ∧ (∀ x, prR M (simpleRoot j) x = 0 → (∀ k, k ≠ j → 0 < prR M (simpleRoot k) x) → re2c x ∈ N) ∧ AnalyticOnNhd ℂ e N ∧ (∀ z ∈ N, e z ≠ 0) ∧
      ∀ z ∈ N ∩ tube M, p j z = pr M (simpleRoot j) z ^ (m + 1) * e z := by
  classical
  let Wj := {x : B → ℝ // prR M (simpleRoot j) x = 0 ∧ ∀ k, k ≠ j → 0 < prR M (simpleRoot k) x}
  let U : Wj → ℝ → Set (B → ℂ) := fun x r => {y | ∀ k, ‖pr M (simpleRoot k) y - pr M (simpleRoot k) (re2c x.1)‖ < r}
  have hUo : ∀ x r, IsOpen (U x r) := fun x r => by
    have : U x r = ⋂ k, {y | ‖pr M (simpleRoot k) y - pr M (simpleRoot k) (re2c x.1)‖ < r} := by ext y; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (((pr M (simpleRoot k)).continuous.sub continuous_const).norm) continuous_const
  have hUc : ∀ x r, Convex ℝ (U x r) := fun x r => by
    have : U x r = ⋂ k, (pr M (simpleRoot k)).restrictScalars ℝ ⁻¹' Metric.ball (pr M (simpleRoot k) (re2c x.1)) r := by ext y; simp [U, dist_eq_norm]
    rw [this]
    exact convex_iInter fun k => (convex_ball _ r).linear_preimage ((pr M (simpleRoot k)).restrictScalars ℝ).toLinearMap
  have hexp : ∀ y : B → ℂ, y = ∑ k, pr M (simpleRoot k) y • cv (ω k) := fun y => ext_simple cs fun i => by
    rw [map_sum, Finset.sum_eq_single i (fun k _ hk => by rw [map_smul, CLHREAL.pr_cv, CLBOUND.wt_val hω, ite_eq_right (Ne.symm hk)]; simp) (fun h => absurd (Finset.mem_univ i) h), map_smul, CLHREAL.pr_cv, CLBOUND.wt_val hω]
    simp
  have hsm : ∀ (x : Wj) (δ : ℝ), 0 < δ → ∃ r, 0 < r ∧ U x r ⊆ Metric.ball (re2c x.1) δ := fun x δ hδ => by
    have hS : 0 < ∑ k, ‖(cv (ω k) : B → ℂ)‖ + 1 := by positivity
    refine ⟨δ / (∑ k, ‖(cv (ω k) : B → ℂ)‖ + 1), div_pos hδ hS, fun y hy => ?_⟩
    set r := δ / (∑ k, ‖(cv (ω k) : B → ℂ)‖ + 1) with hr
    have hr0 : 0 < r := div_pos hδ hS
    rw [mem_ball_iff_norm, hexp (y - re2c x.1)]
    calc _ ≤ ∑ k, ‖pr M (simpleRoot k) (y - re2c x.1) • cv (ω k)‖ := norm_sum_le _ _
      _ ≤ ∑ k, r * ‖(cv (ω k) : B → ℂ)‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_smul, map_sub]; exact mul_le_mul_of_nonneg_right (hy k).le (norm_nonneg _)
      _ = r * ∑ k, ‖(cv (ω k) : B → ℂ)‖ := (Finset.mul_sum _ _ _).symm
      _ < r * (∑ k, ‖(cv (ω k) : B → ℂ)‖ + 1) := by nlinarith
      _ = δ := div_mul_cancel₀ _ hS.ne'
  have h1 : ∀ x : Wj, ∃ (r : ℝ) (e : (B → ℂ) → ℂ), 0 < r ∧ ∀ y ∈ U x r, (AnalyticAt ℂ e y ∧ e y ≠ 0 ∧ (y ∈ tube M → p j y = pr M (simpleRoot j) y ^ (m + 1) * e y)) ∧ ∀ k, k ≠ j → 0 < (pr M (simpleRoot k) y).re := fun x => by
    obtain ⟨e, he⟩ := form_at hM hm hω E j x.2.1 x.2.2
    have h2 : ∀ᶠ y in 𝓝 (re2c x.1), ∀ k, k ≠ j → 0 < (pr M (simpleRoot k) y).re := eventually_all.2 fun k => by
      by_cases hk : k = j
      · exact Eventually.of_forall fun y h => absurd hk h
      · have h3 : ContinuousAt (fun y => (pr M (simpleRoot k) y).re) (re2c x.1) := (Complex.continuous_re.comp (pr M (simpleRoot k)).continuous).continuousAt
        exact (h3.eventually_const_lt (by show 0 < (pr M (simpleRoot k) (re2c x.1)).re; rw [pr_re2c, Complex.ofReal_re]; exact x.2.2 k hk)).mono fun y hy _ => hy
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (he.and h2)
    obtain ⟨r, hr, h5⟩ := hsm x δ hδ
    exact ⟨r, e, hr, fun y hy => h4 y (h5 hy)⟩
  choose r e hr he using h1
  -- on an overlap the two factors are equal
  have hov : ∀ x x' : Wj, ∀ y ∈ U x (r x) ∩ U x' (r x'), e x y = e x' y := fun x x' y hy => by
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min (hr x) (hr x'))
    set y' := y + ((s : ℂ) - pr M (simpleRoot j) y) • cv (ω j) with hy'
    have hy1 : ∀ k, pr M (simpleRoot k) y' = if k = j then (s : ℂ) else pr M (simpleRoot k) y := fun k => by
      rw [hy', map_add, map_smul, CLHREAL.pr_cv, CLBOUND.wt_val hω]
      split_ifs with h
      · subst h; simp
      · simp
    have hyU : ∀ w : Wj, y ∈ U w (r w) → s < r w → y' ∈ U w (r w) := fun w h1 h2 k => by
      rw [hy1]
      split_ifs with h
      · subst h
        rw [pr_re2c, w.2.1, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact h2
      · exact h1 k
    have hyI : y' ∈ U x (r x) ∩ U x' (r x') := ⟨hyU x hy.1 (hs'.trans_le (min_le_left _ _)), hyU x' hy.2 (hs'.trans_le (min_le_right _ _))⟩
    have hyT : y' ∈ tube M := fun k => by
      rw [hy1]
      split_ifs with h
      · simpa using hs
      · exact (he x y hy.1).2 k h
    have hO : IsOpen (U x (r x) ∩ U x' (r x')) := (hUo _ _).inter (hUo _ _)
    refine (seg_eq hO (fun w hw => (he x w hw.1).1.1) (fun w hw => (he x' w hw.2).1.1) (((hUc _ _).inter (hUc _ _)).segment_subset hyI hy) ?_).self_of_nhds
    filter_upwards [hO.mem_nhds hyI, OBEDGE.isOpen_tube.mem_nhds hyT] with w h1 h2
    have h3 : pr M (simpleRoot j) w ^ (m + 1) ≠ 0 := pow_ne_zero _ fun h => by have := h2 j; rw [h] at this; simp at this
    exact mul_left_cancel₀ h3 (((he x w h1.1).1.2.2 h2).symm.trans ((he x' w h1.2).1.2.2 h2))
  let N : Set (B → ℂ) := ⋃ x, U x (r x)
  let e' : (B → ℂ) → ℂ := fun y => if h : ∃ x, y ∈ U x (r x) then e h.choose y else 0
  have he' : ∀ x, ∀ y ∈ U x (r x), e' y = e x y := fun x y hy => by
    have h : ∃ x, y ∈ U x (r x) := ⟨x, hy⟩
    show (if h : ∃ x, y ∈ U x (r x) then e h.choose y else 0) = _
    rw [dif_pos h]; exact hov _ _ y ⟨h.choose_spec, hy⟩
  refine ⟨N, e', isOpen_iUnion fun x => hUo _ _, fun x h1 h2 => mem_iUnion.2 ⟨⟨x, h1, h2⟩, fun k => by rw [sub_self, norm_zero]; exact hr _⟩, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact (he x y hx).1.1.congr (by filter_upwards [(hUo x (r x)).mem_nhds hx] with w hw using (he' x w hw).symm)
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    rw [he' x y hx]; exact (he x y hx).1.2.1
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hy.1
    rw [he' x y hx]; exact (he x y hx).1.2.2 hy.2
end MilnorFibres.WallLocalForm
#print axioms MilnorFibres.WallLocalForm.rank_one
#print axioms MilnorFibres.WallLocalForm.form_at
#print axioms MilnorFibres.WallLocalForm.form
