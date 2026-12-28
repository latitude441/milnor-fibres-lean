/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.PjChS

/-!
# The coordinate and the section at a vertex point, and functions that are zero on a real form

HAND PROOF. (1) `pc_ex`: at the real point `2ω_i` the coordinate `P` to the components of the group of the vertex exists with `p_l = p'_l ∘ P_c` on the tube (`coord_tube`). The half turn number of the colour and the dilation by a real number act on the flat system by known factors. So the coordinate can be moved to the point `ζ ω_i`, where `ζ` is the unit number of the cone of this colour, and the relation to the functions `p_l` stays true with the same normalisation (`lam_zq`). (2) `ps_ex`: the mirrors of this point are those of the parabolic subgroup without the node `i`, so the section of `P` exists by the general theorem (`sec_ex`).
(3) `tot_real`: let `f` be analytic at `x` and 0 at the points `x + a` for small `a` in a real form `R`. For `y` near `x` write `y - x = a + i b` with small `a, b ∈ R`. The function `τ ↦ f(x + a + τ b)` is analytic for `|τ| < 2` and 0 for real `τ`. So it is 0, and at `τ = i` this is `f(y) = 0`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.all false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS FANVM EXTENDM HOMEON CONFN ENDN

open FUSSLINK (em pcs pchi Comps)

open SOLM (IsSolm)

open CLSOL (RR)

open VROT (IsLocC turn)

open VTX (US IsSec)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

attribute [local instance] FUSSLINK.setFin

section Ex

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem lam_zq (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (a : ℝ) : VROT.lam χ m ((a : ℂ) + if σ = true then -(Complex.I * Real.pi * m / 2) else 0) = (Real.exp (a / (((m : ℝ) * χ.order + 2) / 2)) : ℂ) * zq χ m σ := by
  have h : ((m : ℂ) * χ.order + 2) ≠ 0 := by
    have : ((m : ℝ) * χ.order + 2) ≠ 0 := by positivity
    exact_mod_cast this
  unfold VROT.lam zq
  rw [add_div, Complex.exp_add]
  congr 1
  · push_cast; rfl
  · split_ifs
    · congr 1; push_cast; field_simp
    · simp

/-- **the coordinate `P` of the print at `z_v` exists** -/
theorem pc_ex (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {p : B → (B → ℂ) → ℂ} (h : WF cs χ m p)
    {p' : ∀ c, P c → (P c → ℂ) → ℂ} (h' : ∀ c, WF (pcs cs (P c)) (pchi χ (P c)) m (p' c)) : ∃ t P0, IsPc cs χ m i P p p' t P0 := by
  set wi : B → ℝ := (TWM.fundW M i : B → ℝ) with hwi
  let ω : B → B →₀ ℝ := fun l => (2 : ℝ) • TWM.fundW M l
  have hω : F8.IsFundamentalWeights M ω := fun l j => by
    show F16.CoxeterMatrix.geometricForm M (simpleRoot j) ((2 : ℝ) • TWM.fundW M l) = _
    have k : ip M (simpleRoot j) (TWM.fundW M l) = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M l) := rfl
    rw [LINKM.ip_om hM χ] at k
    rw [map_smul, smul_eq_mul, ← k]
  have ew : (cv (ω i) : B → ℂ) = re2c ((2 : ℝ) • wi) := rfl
  obtain ⟨Q, t, hQ, hE⟩ := coord_tube hM hm hω hP h h'
  have hw0 : ∀ l, 0 ≤ prR M (simpleRoot l) ((2 : ℝ) • wi) := fun l => by rw [map_smul, hwi, fw_pr hM χ]; split_ifs <;> norm_num
  have hre := fun c => coord_real hM hm (hP.irr c) hw0 (hQ c) h (h' c) ((hE 1).mono fun x hx hS => (hx hS).2 c)
  let κ : ℝ := ((m : ℝ) * χ.order + 2) / 2
  have hκ : 0 < κ := by show 0 < ((m : ℝ) * χ.order + 2) / 2; positivity
  let κ' : Fin r → ℝ := fun c => ((m : ℝ) * (pchi χ (P c)).order + 2) / 2
  have hκ' : ∀ c, 0 < κ' c := fun c => by show 0 < ((m : ℝ) * (pchi χ (P c)).order + 2) / 2; positivity
  let a : ℝ := -(κ * Real.log 2)
  let C : ℂ := (a : ℂ) + if χ.colour i = true then -(Complex.I * Real.pi * m / 2) else 0
  have l1 : VROT.lam χ m C = (1 / 2 : ℝ) * zq χ m (χ.colour i) := by
    rw [lam_zq, show a / (((m : ℝ) * χ.order + 2) / 2) = -Real.log 2 from by show -(κ * Real.log 2) / κ = _; field_simp, Real.exp_neg, Real.exp_log two_pos]; norm_num
  have l2 : ∀ c, VROT.lam (pchi χ (P c)) m C = (Real.exp (a / κ' c) : ℂ) * zq (pchi χ (P c)) m (χ.colour i) := fun c => lam_zq _ _ _ _
  have l3 : ∀ x : B → ℝ, VROT.lam χ m (-C) • zq χ m (χ.colour i) • re2c x = re2c ((2 : ℝ) • x) := fun x => by
    have e1 : zq χ m (χ.colour i) • re2c x = VROT.lam χ m C • re2c ((2 : ℝ) • x) := by
      rw [l1]; funext j; unfold re2c; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e1, VROT.lam_c']
  refine ⟨fun c => (t c : ℂ) * (VROT.lam (pchi χ (P c)) m C * VROT.lam χ m (-C)), fun c => turn cs χ m C (P c) (Q c), fun c => ?_, ?_⟩
  · have k := VROT.unitProof_ROTL B W M cs χ m (P c) _ (t c) (Q c) (hQ c) C
    have e2 : VROT.lam χ m C • (cv (ω i) : B → ℂ) = zq χ m (χ.colour i) • re2c wi := by rw [ew, ← l3, VROT.lam_c]
    rwa [e2] at k
  · have c2 : Tendsto (fun x : B → ℝ => (2 : ℝ) • x) (𝓝 wi) (𝓝 ((2 : ℝ) • wi)) := (continuous_const_smul (2 : ℝ)).tendsto wi
    have hE1 := hE 1
    rw [ew] at hE1
    filter_upwards [c2.eventually ((re2c_cont.continuousAt (x := (2 : ℝ) • wi)).eventually hE1), c2.eventually (eventually_all.2 hre)] with x b1 b2 hx c
    have hx2 : (2 : ℝ) • x ∈ oCh M := fun l => by rw [map_smul]; exact mul_pos two_pos (hx l)
    obtain ⟨d1, d2⟩ := b1 fun j _ => by
      rw [pr_re2c, Complex.ofReal_re, Complex.ofReal_im, abs_zero]; exact ⟨hx2 j, by have := hx2 j; linarith⟩
    obtain ⟨d3, d4⟩ := d2 c
    set w : P c → ℂ := Q c (re2c ((2 : ℝ) • x)) with hw
    let w' : P c → ℝ := fun k => (w k).re
    have ew' : w = re2c w' := funext fun k => (Complex.conj_eq_iff_re.1 (congrFun (b2 c) k)).symm
    have hw' : w' ∈ oCh (F13.restrictMatrix M (P c)) := OBEDGE.re2c_tube.1 (ew' ▸ d3)
    refine ⟨Real.exp (a / κ' c) • w', fun k => by rw [map_smul]; exact mul_pos (Real.exp_pos _) (hw' k), ?_, fun l => ?_⟩
    · show VROT.lam (pchi χ (P c)) m C • Q c (VROT.lam χ m (-C) • zq χ m (χ.colour i) • re2c x) = _
      rw [l3, l2, ← hw, ew']; funext j; unfold re2c; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    · have e3 : re2c (Real.exp (a / κ' c) • w') = ((Real.exp (a / κ' c) : ℝ) : ℂ) • w := by
        rw [ew']; funext j; unfold re2c; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
      have e4 : re2c x = (((1 / 2 : ℝ)) : ℂ) • re2c ((2 : ℝ) • x) := by
        funext j; unfold re2c; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
      rw [e3, p_hom (h' c) l d3 (Real.exp_pos _), ← d4 l, e4, p_hom h l.1 d1 (by norm_num : (0 : ℝ) < 1 / 2), Real.log_exp]
      congr 3
      show κ * Real.log (1 / 2) = κ' c * (a / κ' c)
      rw [mul_div_cancel₀ _ (hκ' c).ne', one_div, Real.log_inv]; show _ = -(κ * Real.log 2); ring

/-- the section of the print exists for each such coordinate -/
theorem ps_ex (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {p : B → (B → ℂ) → ℂ} {p' : ∀ c, P c → (P c → ℂ) → ℂ} {t P0} (hQ : IsPc cs χ m i P p p' t P0) :
    ∃ ξ : US P → B → ℂ, IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 ξ := by
  have hz : ∀ b ∈ RR cs, pr M b (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) = 0 ↔ b i = 0 := fun b _ => by
    rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (zq_ne χ _), ← cv_re2c, CLHREAL.pr_cv, Complex.ofReal_eq_zero]
    have k : ip M b (TWM.fundW M i) = 2 * F16.CoxeterMatrix.geometricForm M b (TWM.fundW M i) := rfl
    have k2 : ip M b (TWM.fundW M i) = b i := by
      conv_lhs => rw [← Finsupp.sum_single b]
      rw [Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _), map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
      · rw [show Finsupp.single i (b i) = b i • (simpleRoot i : B →₀ ℝ) by unfold simpleRoot; simp, map_smul, LinearMap.smul_apply, LINKM.ip_om hM χ, ite_eq_left rfl]; simp
      · intro l _ hl
        rw [show Finsupp.single l (b l) = b l • (simpleRoot l : B →₀ ℝ) by unfold simpleRoot; simp, map_smul, LinearMap.smul_apply, LINKM.ip_om hM χ, ite_eq_right hl]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← k2, k]; constructor <;> intro h <;> linarith
  obtain ⟨ξ, h1, h2, h3, h4⟩ := VSEC.sec_ex hP hz hQ.loc
  refine ⟨ξ, h1, h2, h3, fun g hg => ?_⟩
  simp only [VTX.ac_eq] at hg ⊢
  exact h4 g hg

end Ex

/-- a function that is analytic at `x` and zero at the points `x + a`, `a` small in a real form `R`, is zero near `x` -/
theorem tot_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) {R : Set E} (K : ℝ) (hR : ∀ u, ∃ a ∈ R, ∃ b ∈ R, u = a + Complex.I • b ∧ ‖a‖ ≤ K * ‖u‖ ∧ ‖b‖ ≤ K * ‖u‖) (hc : ∀ a ∈ R, ∀ b ∈ R, ∀ s : ℝ, a + (s : ℂ) • b ∈ R)
    (h0 : ∀ᶠ a in 𝓝 (0 : E), a ∈ R → f (x + a) = 0) : ∀ᶠ y in 𝓝 x, f y = 0 := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  obtain ⟨ε, hε, hz⟩ := Metric.eventually_nhds_iff_ball.1 h0
  let K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set d := min δ ε / (4 * K') with hd
  have hd0 : 0 < d := div_pos (lt_min hδ hε) (by positivity)
  have hdm : 4 * K' * d = min δ ε := by rw [hd]; field_simp
  filter_upwards [Metric.ball_mem_nhds x hd0] with y hy
  obtain ⟨a, ha, b, hb', e, n1, n2⟩ := hR (y - x)
  have hy' : ‖y - x‖ < d := by rwa [← dist_eq_norm]
  have m1 : ‖a‖ ≤ K' * d := n1.trans (mul_le_mul (le_max_left _ _) hy'.le (norm_nonneg _) hK'.le)
  have m2 : ‖b‖ ≤ K' * d := n2.trans (mul_le_mul (le_max_left _ _) hy'.le (norm_nonneg _) hK'.le)
  let φ : ℂ → ℂ := fun τ => f (x + a + τ • b)
  have hin : ∀ τ ∈ Metric.ball (0 : ℂ) 2, x + a + τ • b ∈ Metric.ball x (min δ ε) := fun τ hτ => by
    have hτ' : ‖τ‖ < 2 := by simpa using hτ
    rw [Metric.mem_ball, dist_eq_norm, show x + a + τ • b - x = a + τ • b by abel]
    have h1 : ‖τ • b‖ ≤ 2 * (K' * d) := by rw [norm_smul]; exact mul_le_mul hτ'.le m2 (norm_nonneg _) (by norm_num)
    have h2 := norm_add_le a (τ • b)
    have h3 : 0 < K' * d := mul_pos hK' hd0
    rw [← hdm]; linarith
  have an : AnalyticOnNhd ℂ φ (Metric.ball 0 2) := fun τ hτ => by
    have h1 := hb _ (Metric.ball_subset_ball (min_le_left _ _) (hin τ hτ))
    exact AnalyticAt.comp (g := f) (f := fun τ : ℂ => x + a + τ • b) h1 (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have real0 : ∀ s : ℝ, |s| < 2 → φ (s : ℂ) = 0 := fun s hs => by
    have h1 : (s : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simpa using hs
    have h2 := hin _ h1
    have h3 : a + (s : ℂ) • b ∈ Metric.ball (0 : E) ε := by
      rw [Metric.mem_ball, dist_eq_norm] at h2 ⊢
      rw [show x + a + (s : ℂ) • b - x = a + (s : ℂ) • b - 0 by abel] at h2
      exact h2.trans_le (min_le_right _ _)
    show f (x + a + (s : ℂ) • b) = 0
    rw [add_assoc]; exact hz _ h3 (hc a ha b hb' s)
  have fr : ∃ᶠ τ in 𝓝[≠] (0 : ℂ), φ τ = 0 := by
    have t1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with s hs; exact fun h => hs (Complex.ofReal_eq_zero.1 h)⟩
    refine t1.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) two_pos)] with s hs
    exact real0 s (by simpa using hs)
  have := an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected (Metric.mem_ball_self two_pos) fr (show Complex.I ∈ Metric.ball (0 : ℂ) 2 by simp)
  have e2 : y = x + a + Complex.I • b := by rw [add_assoc, ← e]; abel
  rw [e2]; exact this

end PLZ5
