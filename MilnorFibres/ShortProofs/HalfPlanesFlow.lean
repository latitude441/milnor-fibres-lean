/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.HalfPlanesLift
public import Library.MilnorSteps.UpComplNull

@[expose] public section

/-!
# Lemma 8.8, part A: the vertical flow

HAND PROOF. `u` is the height function, `g₊` (`gp`) the function that is the derivative of the local
charts `G` with `Im G = u > 0`. The flow `fl a p` moves `p` along the curve on which `u` grows with
speed `1`, to the height `u(p) + a`. It is defined by the lift of the vertical segment, which exists
when `u(p) + a > 0`, and is unique (`lift_ex`, `lift_uniq`).

(1) `fl_curve`, `fl_der`, `fl_uniq`: the flow line through `p` has the derivative `i/g₊`, and a
curve through `p` with this derivative that stays in `{u > 0}` is the flow line. So the flow has the
group law (`fl_add`).

(2) `fl_small`: in a chart `G` near a point the flow is the translation `G ↦ G + i b`. So for short
times it is holomorphic, with the derivative `g₊(q)/g₊(fl b q)`.

(3) `fl_hol`: the flow is holomorphic for each `a` with `u(p) + a > 0`. By (2) and the group law,
the set of the `t ∈ [0, 1]` for which the flow for the time `t a` has the claimed derivative at `p`
has a neighbourhood property: near each `t₁` all `t` are in the set or none is. It contains `0`, and
`[0, 1]` is connected.

(4) `Lines`: let the branches `λ_j` of the inverse at the poles be given on `{Im v > 0, |v| > R}`,
with `u(λ_j(v)) = Im v`. By (1) they are flow lines: `fl s (λ_j(v)) = λ_j(v + i s)`. Put `Φ_j(v) =
fl (-(R + 1)) (λ_j(v + i(R + 1)))` for all `v` in the upper half-plane. This extends `λ_j`, is
holomorphic with the derivative `1/g₊`, and `u(Φ_j(v)) = Im v`. The flow by `R + 1` is injective and
moves each point to a height larger than `R`. So the `Φ_j` are injective, have disjoint images, and
cover `{u > 0}`, because the `λ_j` have these properties above the height `R`.

(5) `Lines.comp`, `Lines.one`: the images of the `Φ_j` are open, connected and disjoint, so they are
the components of `{u > 0}`. On each of them the inverse `G` of `Φ_j` is holomorphic, with `G' = g₊`
and `Im G = u`.

FIDELITY. This is a support file for the proof of Lemma 8.8. `Lines.one` is part (1) of this lemma
for a potential with given lines at the poles; the printed lemma is not stated here.

Lemma 8.8, part A: the vertical flow on {u > 0} between arbitrary positive heights.
-/
namespace MilnorFibres.HalfPlanes
open Complex Set MeasureTheory Filter Topology Metric
open PLZ1
open scoped NNReal

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

open Classical in
/-- the vertical flow: the end of the lifted segment from `p` upwards by `a` (downwards if `a < 0`) -/
noncomputable def fl (Pole : Set ℂ) (u : ℂ → ℝ) (a : ℝ) (p : ℂ) : ℂ := if h : ∃ γ, LTr Pole u p ((a:ℂ) * I) γ then h.choose 1 else p

theorem imaI (a : ℝ) : ((a:ℂ) * I).im = a := by simp

theorem fl_eq (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {a : ℝ} (ha : 0 < u p + a) {γ : ℝ → ℂ} (h : LTr Pole u p ((a:ℂ) * I) γ) : fl Pole u a p = γ 1 := by
  have hex : ∃ γ, LTr Pole u p ((a:ℂ) * I) γ := ⟨γ, h⟩
  rw [fl, dif_pos hex]
  exact lift_uniq hP hex.choose_spec h

theorem fl_curve (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {a : ℝ} (ha : 0 < u p + a) {γ : ℝ → ℂ} (h : LTr Pole u p ((a:ℂ) * I) γ) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) :
    fl Pole u (τ * a) p = γ τ := by
  have hm : ∀ t ∈ Icc (0:ℝ) 1, τ * t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨mul_nonneg hτ.1 ht.1, mul_le_one₀ hτ.2 ht.1 ht.2⟩
  have h1 : LTr Pole u p (((τ * a : ℝ):ℂ) * I) (fun t => γ (τ * t)) := by
    refine ⟨by simp [h.zero], fun t ht => ?_, fun t ht => ?_⟩
    · have h2 := (h.der _ (hm t ht)).scomp (h := fun t => τ * t) (h' := τ) t (((hasDerivAt_id t).const_mul τ).hasDerivWithinAt.congr_deriv (mul_one τ)) hm
      refine h2.congr_deriv ?_
      rw [Complex.real_smul]; push_cast; ring
    · have h2 := h.up _ (hm t ht)
      refine ⟨h2.1, ?_⟩
      rw [h2.2, imaI, imaI]; ring
  have h2 : 0 < u p + τ * a := by
    have := seg_low (min_le_left (u p) (u p + a)) (min_le_right (u p) (u p + a)) hτ
    exact (lt_min hp.2 ha).trans_le this
  rw [fl_eq hP hB hp h2 h1, mul_one]

theorem fl_ex (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {a : ℝ} (ha : 0 < u p + a) : ∃ γ, LTr Pole u p ((a:ℂ) * I) γ := lift_ex hP hB hp (by rw [imaI]; exact ha)

theorem fl_zero (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) : fl Pole u 0 p = p := by
  obtain ⟨γ, h⟩ := fl_ex hP hB hp (a := 0) (by rw [add_zero]; exact hp.2)
  have := fl_curve hP hB hp (by rw [add_zero]; exact hp.2) h (τ := 0) ⟨le_rfl, zero_le_one⟩
  rwa [mul_zero, h.zero] at this

theorem fl_up (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {a : ℝ} (ha : 0 < u p + a) : fl Pole u a p ∈ Up Pole u ∧ u (fl Pole u a p) = u p + a := by
  obtain ⟨γ, h⟩ := fl_ex hP hB hp ha
  rw [fl_eq hP hB hp ha h]
  have := h.up 1 ⟨zero_le_one, le_rfl⟩
  rwa [imaI, one_mul] at this

theorem fl_within (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {b : ℝ} (hb : b ≠ 0) (hb' : 0 < u p + b) {s : ℝ} (hs : s ∈ uIcc 0 b) :
    HasDerivWithinAt (fun s => fl Pole u s p) (I / gp u (fl Pole u s p)) (uIcc 0 b) s := by
  obtain ⟨γ, h⟩ := fl_ex hP hB hp hb'
  have hm : ∀ t ∈ uIcc 0 b, t / b ∈ Icc (0:ℝ) 1 := fun t ht => by
    rcases lt_or_gt_of_ne hb with h1 | h1
    · rw [uIcc_of_ge h1.le] at ht
      exact ⟨div_nonneg_of_nonpos ht.2 h1.le, (div_le_one_of_neg h1).2 ht.1⟩
    · rw [uIcc_of_le h1.le] at ht
      exact ⟨div_nonneg ht.1 h1.le, (div_le_one h1).2 ht.2⟩
  have hc : ∀ t ∈ uIcc 0 b, fl Pole u t p = γ (t / b) := fun t ht => by
    have := fl_curve hP hB hp hb' h (hm t ht)
    rwa [div_mul_cancel₀ t hb] at this
  have h2 := (h.der _ (hm s hs)).scomp (h := fun t => t / b) (h' := 1 / b) s ((hasDerivAt_id s).div_const b).hasDerivWithinAt hm
  refine (h2.congr hc (hc s hs)).congr_deriv ?_
  rw [hc s hs, Complex.real_smul]
  have : (b:ℂ) ≠ 0 := by exact_mod_cast hb
  push_cast; field_simp

/-- the flow line through `p` -/
theorem fl_der (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {a : ℝ} (ha : 0 < u p + a) : HasDerivAt (fun s => fl Pole u s p) (I / gp u (fl Pole u a p)) a := by
  have hv := hp.2
  set b₂ := -(u p) + min (u p) (u p + a) / 2 with hb2
  have m0 : 0 < min (u p) (u p + a) := lt_min hv ha
  have m1 := min_le_left (u p) (u p + a)
  have m2 := min_le_right (u p) (u p + a)
  have h2 : b₂ < 0 := by rw [hb2]; linarith
  have h2' : b₂ < a := by rw [hb2]; linarith
  have h1 : 0 < |a| + 1 := by positivity
  have h1' : a < |a| + 1 := by linarith [le_abs_self a]
  have w : ∀ b, b ≠ 0 → 0 < u p + b → HasDerivWithinAt (fun s => fl Pole u s p) (I / gp u (fl Pole u a p)) (uIcc 0 b) a := fun b hb hb' => by
    by_cases hab : a ∈ uIcc 0 b
    · exact fl_within hP hB hp hb hb' hab
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [uIcc, isClosed_Icc.closure_eq]; exact hab)
  have h3 := (w b₂ h2.ne (by rw [hb2]; linarith)).union (w (|a| + 1) h1.ne' (by linarith))
  refine h3.hasDerivAt ?_
  rw [uIcc_of_ge h2.le, uIcc_of_le h1.le, Icc_union_Icc_eq_Icc h2.le h1.le]
  exact Icc_mem_nhds h2' h1'

/-- a curve with the derivative `I / g₊` is the flow line -/
theorem fl_uniq (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {a : ℝ} (ha : 0 < u p + a) {c : ℝ → ℂ} (h0 : c 0 = p)
    (h : ∀ s ∈ uIcc 0 a, HasDerivAt c (I / gp u (c s)) s ∧ c s ∈ Up Pole u ∧ u (c s) = u p + s) : c a = fl Pole u a p := by
  have hm : ∀ t ∈ Icc (0:ℝ) 1, t * a ∈ uIcc 0 a := fun t ht => by
    rcases le_total 0 a with h1 | h1
    · rw [uIcc_of_le h1]; exact ⟨mul_nonneg ht.1 h1, mul_le_of_le_one_left h1 ht.2⟩
    · rw [uIcc_of_ge h1]; exact ⟨by nlinarith [ht.1, ht.2], mul_nonpos_of_nonneg_of_nonpos ht.1 h1⟩
  have h1 : LTr Pole u p ((a:ℂ) * I) (fun t => c (t * a)) := by
    refine ⟨by simp [h0], fun t ht => ?_, fun t ht => ?_⟩
    · have h2 := (h _ (hm t ht)).1.scomp (h := fun t => t * a) (h' := a) t (((hasDerivAt_id t).mul_const a).congr_deriv (one_mul a))
      refine h2.hasDerivWithinAt.congr_deriv ?_
      rw [Complex.real_smul]; ring
    · have h2 := (h _ (hm t ht)).2
      exact ⟨h2.1, by rw [h2.2, imaI]⟩
  rw [fl_eq hP hB hp ha h1, one_mul]

/-- the flow is a (local) group -/
theorem fl_add (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) {a b : ℝ} (ha : 0 < u p + a) (hab : 0 < u p + (a + b)) :
    fl Pole u b (fl Pole u a p) = fl Pole u (a + b) p := by
  have h1 := fl_up hP hB hp ha
  symm
  refine fl_uniq hP hB h1.1 (by rw [h1.2]; linarith) (c := fun s => fl Pole u (a + s) p) (by simp) fun s hs => ?_
  have h2 : 0 < u p + (a + s) := by
    rcases le_total 0 b with h3 | h3
    · rw [uIcc_of_le h3] at hs; linarith [hs.1]
    · rw [uIcc_of_ge h3] at hs; linarith [hs.1]
  have h3 := fl_up hP hB hp h2
  exact ⟨(fl_der hP hB hp h2).comp_const_add a s, h3.1, by rw [h3.2, h1.2]; ring⟩

/-- charts with `Im F > 0` differ by real translations, so the flow is holomorphic for short times -/
theorem fl_small (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {q : ℂ} (hq : q ∈ Up Pole u) :
    ∃ δ > 0, ∀ q' ∈ ball q δ, ∀ b : ℝ, |b| < δ → q' ∈ Up Pole u ∧ 0 < u q' + b ∧ HasDerivAt (fl Pole u b) (gp u q' / gp u (fl Pole u b q')) q' := by
  obtain ⟨r, hr, G, hG⟩ := hP.pos hq
  have hGd : DifferentiableOn ℂ G (ball q r) := fun p hp => (hG p hp).2.1.differentiableAt.differentiableWithinAt
  have hs : HasStrictDerivAt G (gp u q) q := by
    have := (hGd.analyticAt (ball_mem_nhds q hr)).hasStrictDerivAt
    rwa [(hG q (mem_ball_self hr)).2.1.deriv] at this
  have hsf := hs.hasStrictFDerivAt_equiv (gp_ne hP hq)
  let e := hsf.toOpenPartialHomeomorph G
  have hqs : q ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source
  have heG : ∀ x, e x = G x := fun x => rfl
  let T : Set ℂ := e.target ∩ (e.symm : ℂ → ℂ) ⁻¹' ball q r
  have hTo : IsOpen T := e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_ball
  have hqT : G q ∈ T := ⟨e.map_source hqs, by show e.symm (e q) ∈ ball q r; rw [e.left_inv hqs]; exact mem_ball_self hr⟩
  obtain ⟨η, hη, hηT⟩ := Metric.isOpen_iff.1 hTo _ hqT
  have hev : ∀ᶠ x in 𝓝 q, x ∈ e.source ∧ x ∈ ball q r ∧ G x ∈ ball (G q) (η / 2) :=
    Filter.Eventually.and (e.open_source.mem_nhds hqs) (Filter.Eventually.and (ball_mem_nhds q hr) ((hs.hasDerivAt.continuousAt).eventually (ball_mem_nhds _ (by positivity))))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- in the chart the flow is the translation by `i b`
  have key : ∀ q' ∈ ball q δ, ∀ b : ℝ, |b| < η / 2 → G q' + b * I ∈ T ∧ 0 < u q' + b ∧ e.symm (G q' + b * I) = fl Pole u b q' := by
    intro q' hq' b hb
    obtain ⟨a1, a2, a3⟩ := h1 q' hq'
    have hT : ∀ s : ℝ, |s| < η / 2 → G q' + s * I ∈ T := fun s hs => hηT (by
      rw [mem_ball, dist_eq_norm] at a3 ⊢
      calc ‖G q' + s * I - G q‖ = ‖(G q' - G q) + s * I‖ := by congr 1; ring
        _ ≤ ‖G q' - G q‖ + ‖(s:ℂ) * I‖ := norm_add_le _ _
        _ < η := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hu' : u q' = (G q').im := (hG q' a2).2.2.2.2.1
    have hc : ∀ s : ℝ, |s| < η / 2 → HasDerivAt (fun s : ℝ => e.symm (G q' + s * I)) (I / gp u (e.symm (G q' + s * I))) s ∧ e.symm (G q' + s * I) ∈ Up Pole u ∧ u (e.symm (G q' + s * I)) = u q' + s := fun s hs => by
      have b1 := hT s hs
      have b2 := hG _ b1.2
      have b3 : HasDerivAt e.symm (gp u (e.symm (G q' + s * I)))⁻¹ (G q' + s * I) := e.hasDerivAt_symm b1.1 (gp_ne hP b2.1) b2.2.1
      have b4 : HasDerivAt (fun s : ℝ => G q' + (s:ℂ) * I) I s := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (G q')
        simpa using this
      refine ⟨(b3.comp s b4).congr_deriv (by rw [div_eq_inv_mul]), b2.1, ?_⟩
      rw [b2.2.2.2.2.1, ← heG, e.right_inv b1.1, add_im, imaI, hu']
    have hpos : 0 < u q' + b := by rw [← (hc b hb).2.2]; exact (hc b hb).2.1.2
    refine ⟨hT b hb, hpos, ?_⟩
    refine fl_uniq hP hB (hG q' a2).1 hpos (c := fun s => e.symm (G q' + s * I)) ?_ fun s hs => hc s ?_
    · show e.symm (G q' + ((0:ℝ):ℂ) * I) = q'
      rw [Complex.ofReal_zero, zero_mul, add_zero, ← heG, e.left_inv a1]
    · have : |s| ≤ |b| := by
        have := abs_sub_left_of_mem_uIcc hs; simpa using this
      linarith
  refine ⟨min δ (η / 2), by positivity, fun q' hq' b hb => ?_⟩
  have hq1 : q' ∈ ball q δ := ball_subset_ball (min_le_left _ _) hq'
  have hb1 : |b| < η / 2 := hb.trans_le (min_le_right _ _)
  obtain ⟨k1, k2, k3⟩ := key q' hq1 b hb1
  have a2 := (h1 q' hq1).2.1
  refine ⟨(hG q' a2).1, k2, ?_⟩
  have b2 := hG _ k1.2
  have b3 : HasDerivAt e.symm (gp u (e.symm (G q' + b * I)))⁻¹ (G q' + b * I) := e.hasDerivAt_symm k1.1 (gp_ne hP b2.1) b2.2.1
  have b4 := b3.comp q' ((hG q' a2).2.1.add_const ((b:ℂ) * I))
  rw [k3] at b4
  refine (b4.congr_of_eventuallyEq ?_).congr_deriv (by rw [div_eq_inv_mul])
  filter_upwards [isOpen_ball.mem_nhds hq1] with x hx
  exact (key x hx b hb1).2.2.symm

/-- **the flow between arbitrary positive heights is holomorphic** -/
theorem fl_hol (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {p₀ : ℂ} (hp : p₀ ∈ Up Pole u) {a : ℝ} (ha : 0 < u p₀ + a) : HasDerivAt (fl Pole u a) (gp u p₀ / gp u (fl Pole u a p₀)) p₀ := by
  let A : ℝ → Prop := fun t => HasDerivAt (fl Pole u (t * a)) (gp u p₀ / gp u (fl Pole u (t * a) p₀)) p₀
  have hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < u p₀ + t * a := fun t ht => (lt_min hp.2 ha).trans_le (seg_low (min_le_left (u p₀) (u p₀ + a)) (min_le_right (u p₀) (u p₀ + a)) ht)
  have hA0 : A 0 := by
    show HasDerivAt (fl Pole u (0 * a)) _ p₀
    rw [zero_mul, fl_zero hP hB hp, div_self (gp_ne hP hp)]
    refine (hasDerivAt_id p₀).congr_of_eventuallyEq ?_
    filter_upwards [hP.isOpen.mem_nhds hp] with p hp' using fl_zero hP hB hp'
  have step2 : ∀ t₁ ∈ Icc (0:ℝ) 1, ∃ ε > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, |t - t₁| < ε → |t' - t₁| < ε → A t → A t' := by
    intro t₁ ht₁
    obtain ⟨δ, hδ, h⟩ := fl_small hP hB (fl_up hP hB hp (hpos t₁ ht₁)).1
    have hc : ContinuousAt (fun t : ℝ => fl Pole u (t * a) p₀) t₁ :=
      ContinuousAt.comp (f := fun t : ℝ => t * a) (g := fun s => fl Pole u s p₀) (fl_der hP hB hp (hpos t₁ ht₁)).continuousAt (by fun_prop)
    obtain ⟨ε₁, hε₁, h1⟩ := Metric.continuousAt_iff.1 hc δ hδ
    refine ⟨min ε₁ (δ / (2 * (|a| + 1))), by positivity, fun t ht t' ht' h2 h3 hA => ?_⟩
    have hb : |(t' - t) * a| < δ := by
      have e1 : |t' - t| < δ / (|a| + 1) := by
        have := abs_sub_le t' t₁ t
        have h2' := h2.trans_le (min_le_right _ _)
        have h3' := h3.trans_le (min_le_right _ _)
        rw [abs_sub_comm t₁ t] at this
        calc _ < δ / (2 * (|a| + 1)) + δ / (2 * (|a| + 1)) := by linarith
          _ = _ := by field_simp; ring
      rw [abs_mul]
      calc _ ≤ |t' - t| * (|a| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < _ := (lt_div_iff₀ (by positivity)).1 e1
    have hq := h1 (show dist t t₁ < ε₁ from h2.trans_le (min_le_left _ _))
    obtain ⟨-, -, h4⟩ := h _ hq _ hb
    have h5 := h4.comp p₀ hA
    have e2 : t * a + (t' - t) * a = t' * a := by ring
    have e3 := fl_add hP hB hp (hpos t ht) (b := (t' - t) * a) (by rw [e2]; exact hpos t' ht')
    rw [e2] at e3
    rw [e3] at h5
    refine (h5.congr_of_eventuallyEq ?_).congr_deriv ?_
    · have c1 : ∀ s : ℝ, 0 < u p₀ + s → ∀ᶠ p in 𝓝 p₀, 0 < u p + s := fun s hs => ((hP.contAt hp.1).add_const s).eventually (lt_mem_nhds hs)
      filter_upwards [hP.isOpen.mem_nhds hp, c1 _ (hpos t ht), c1 _ (hpos t' ht')] with p g1 g2 g3
      have := fl_add hP hB g1 g2 (b := (t' - t) * a) (by rw [e2]; exact g3)
      rw [e2] at this; exact this.symm
    · have g1 := gp_ne hP (fl_up hP hB hp (hpos t ht)).1
      field_simp
  have hA1 : A 1 := by
    refine (isPreconnected_Icc (a := (0:ℝ)) (b := 1)).induction₂' (fun t t' => A t → A t') (fun t ht => ?_) (fun a b c _ _ _ h1 h2 h => h2 (h1 h)) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hA0
    obtain ⟨δ, hδ, h⟩ := step2 t ht
    have : ∀ᶠ y in 𝓝[Icc 0 1] t, y ∈ Icc (0:ℝ) 1 ∧ |y - t| < δ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t hδ)] with y h1 h2
      exact ⟨h1, by rwa [mem_ball, Real.dist_eq] at h2⟩
    filter_upwards [this] with y hy
    exact ⟨h t ht y hy.1 (by simpa using hδ) hy.2, h y hy.1 t ht hy.2 (by simpa using hδ)⟩
  have : A 1 := hA1
  simp only [A, one_mul] at this; exact this

/-- the lines at the poles: `lam j` is a branch of `z(w)`, `w = ± z^{-d}`, on `{Im v > 0, |v| > R}`; they cover the part `u > R` -/
structure Lines (Pole : Set ℂ) (u : ℂ → ℝ) {J : Type} (R : ℝ) (lam : J → ℂ → ℂ) : Prop where
  pos : 0 < R
  up : ∀ j v, 0 < v.im → R < ‖v‖ → lam j v ∈ Up Pole u ∧ u (lam j v) = v.im ∧ HasDerivAt (lam j) (gp u (lam j v))⁻¹ v
  cov : ∀ p ∈ Up Pole u, R < u p → ∃ j v, 0 < v.im ∧ R < ‖v‖ ∧ lam j v = p
  inj : ∀ j k v v', 0 < v.im → R < ‖v‖ → 0 < v'.im → R < ‖v'‖ → lam j v = lam k v' → j = k ∧ v = v'

/-- the continuation of a line downwards to all positive heights -/
noncomputable def Ph (Pole : Set ℂ) (u : ℂ → ℝ) {J : Type} (R : ℝ) (lam : J → ℂ → ℂ) (j : J) (v : ℂ) : ℂ := fl Pole u (-(R + 1)) (lam j (v + ((R + 1 : ℝ):ℂ) * I))

section
variable {J : Type} {R : ℝ} {lam : J → ℂ → ℂ}

theorem Lines.hi (hL : Lines Pole u R lam) {v : ℂ} (hv : 0 < v.im) {s : ℝ} (hs : 0 ≤ s) : 0 < (v + (s:ℂ) * I).im ∧ ‖v‖ ≤ ‖v + (s:ℂ) * I‖ ∧ s ≤ ‖v + (s:ℂ) * I‖ := by
  have h1 : (v + (s:ℂ) * I).im = v.im + s := by rw [add_im, imaI]
  have h2 : (v + (s:ℂ) * I).re = v.re := by simp
  refine ⟨by rw [h1]; linarith, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, h1, h2]; nlinarith
  · have := (le_abs_self _).trans (Complex.abs_im_le_norm (v + (s:ℂ) * I)); rw [h1] at this; linarith

/-- the lines are vertical flow lines -/
theorem Lines.fl_lam (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) (j : J) {v : ℂ} (hv : 0 < v.im) (hR : R < ‖v‖) {s : ℝ} (hs : 0 ≤ s) :
    fl Pole u s (lam j v) = lam j (v + (s:ℂ) * I) := by
  have h1 := hL.up j v hv hR
  symm
  refine fl_uniq hP hB h1.1 (by rw [h1.2.1]; linarith) (c := fun s => lam j (v + (s:ℂ) * I)) (by simp) fun t ht => ?_
  rw [uIcc_of_le hs] at ht
  have h2 := hL.hi hv ht.1
  have h3 := hL.up j _ h2.1 (hR.trans_le h2.2.1)
  have b4 : HasDerivAt (fun s : ℝ => v + (s:ℂ) * I) I t := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add v
    simpa using this
  exact ⟨(h3.2.2.comp t b4).congr_deriv (by rw [div_eq_inv_mul]), h3.1, by rw [h3.2.1, h1.2.1, add_im, imaI]⟩

theorem Lines.ph (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) (j : J) {v : ℂ} (hv : 0 < v.im) :
    Ph Pole u R lam j v ∈ Up Pole u ∧ u (Ph Pole u R lam j v) = v.im ∧ HasDerivAt (Ph Pole u R lam j) (gp u (Ph Pole u R lam j v))⁻¹ v ∧ fl Pole u (R + 1) (Ph Pole u R lam j v) = lam j (v + ((R + 1 : ℝ):ℂ) * I) := by
  have hR := hL.pos
  have h2 := hL.hi hv (s := R + 1) (by linarith)
  have h3 := hL.up j _ h2.1 (by linarith [h2.2.2])
  have h4 : u (lam j (v + ((R + 1 : ℝ):ℂ) * I)) = v.im + (R + 1) := by rw [h3.2.1, add_im, imaI]
  have h5 := fl_up hP hB h3.1 (a := -(R + 1)) (by rw [h4]; linarith)
  refine ⟨h5.1, by show u (fl _ _ _ _) = _; rw [h5.2, h4]; ring, ?_, ?_⟩
  · have h6 := (fl_hol hP hB h3.1 (a := -(R + 1)) (by rw [h4]; linarith)).comp v (h3.2.2.comp_add_const v _)
    refine h6.congr_deriv ?_
    have g1 := gp_ne hP h3.1
    show gp u (lam j (v + ((R + 1 : ℝ):ℂ) * I)) / gp u (Ph Pole u R lam j v) * _ = _
    field_simp
  · show fl Pole u (R + 1) (fl Pole u (-(R + 1)) _) = _
    rw [fl_add hP hB h3.1 (by rw [h4]; linarith) (by rw [h4]; linarith), neg_add_cancel, fl_zero hP hB h3.1]

theorem Lines.ph_eq (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) (j : J) {v : ℂ} (hv : 0 < v.im) (hR : R < ‖v‖) : Ph Pole u R lam j v = lam j v := by
  have h1 := hL.up j v hv hR
  have h0 := hL.pos
  rw [Ph, ← hL.fl_lam hP hB j hv hR (s := R + 1) (by linarith), fl_add hP hB h1.1 (by rw [h1.2.1]; linarith) (by rw [h1.2.1]; linarith), add_neg_cancel, fl_zero hP hB h1.1]

theorem Lines.ph_inj (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) {j k : J} {v v' : ℂ} (hv : 0 < v.im) (hv' : 0 < v'.im) (h : Ph Pole u R lam j v = Ph Pole u R lam k v') : j = k ∧ v = v' := by
  have h0 := hL.pos
  have h1 := (hL.ph hP hB j hv).2.2.2
  have h2 := (hL.ph hP hB k hv').2.2.2
  rw [h, h2] at h1
  have h3 := hL.hi hv (s := R + 1) (by linarith)
  have h4 := hL.hi hv' (s := R + 1) (by linarith)
  obtain ⟨h5, h6⟩ := hL.inj k j _ _ h4.1 (by linarith [h4.2.2]) h3.1 (by linarith [h3.2.2]) h1
  exact ⟨h5.symm, (add_right_cancel h6).symm⟩

theorem Lines.ph_cov (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) {p : ℂ} (hp : p ∈ Up Pole u) : ∃ j v, 0 < v.im ∧ Ph Pole u R lam j v = p := by
  have h0 := hL.pos
  have h1 := fl_up hP hB hp (a := R + 1) (by linarith [hp.2])
  obtain ⟨j, v, h2, h3, h4⟩ := hL.cov _ h1.1 (by rw [h1.2]; linarith [hp.2])
  have h5 := (hL.up j v h2 h3).2.1
  rw [h4, h1.2] at h5
  refine ⟨j, v - ((R + 1 : ℝ):ℂ) * I, by rw [sub_im, imaI]; linarith [hp.2], ?_⟩
  rw [Ph, sub_add_cancel, h4, fl_add hP hB hp (by linarith [hp.2]) (by rw [add_neg_cancel, add_zero]; exact hp.2), add_neg_cancel, fl_zero hP hB hp]

theorem hp_conn : IsPreconnected {z : ℂ | 0 < z.im} := by
  have : {z : ℂ | 0 < z.im} = Complex.imLm ⁻¹' (Ioi 0) := by ext w; simp
  rw [this]; exact ((convex_Ioi _).linear_preimage _).isPreconnected

theorem Lines.ph_open (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) (j : J) {s : Set ℂ} (hs : IsOpen s) (hs' : s ⊆ {z : ℂ | 0 < z.im}) : IsOpen (Ph Pole u R lam j '' s) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (Ph Pole u R lam j) {z : ℂ | 0 < z.im} := fun z hz => (hL.ph hP hB j hz).2.2.1.differentiableAt.differentiableWithinAt
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  have h1 := hL.ph hP hB j (hs' hv)
  have h2 := (hd.analyticAt (ho.mem_nhds (hs' hv))).hasStrictDerivAt
  rw [h1.2.2.1.deriv] at h2
  rw [← h2.map_nhds_eq (inv_ne_zero (gp_ne hP h1.1))]
  exact image_mem_map (hs.mem_nhds hv)

/-- **the components of `{u > 0}` are the continued lines** -/
theorem Lines.comp (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) {Ω : Set ℂ} (hΩ : Ω ∈ Comps (Up Pole u)) : ∃ j, Ω = Ph Pole u R lam j '' {z : ℂ | 0 < z.im} := by
  obtain ⟨p, hp, rfl⟩ := hΩ
  obtain ⟨j, v, hv, rfl⟩ := hL.ph_cov hP hB hp
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨j, Subset.antisymm ?_ ?_⟩
  · let U₂ : Set ℂ := ⋃ k : {k // k ≠ j}, Ph Pole u R lam k.1 '' {z : ℂ | 0 < z.im}
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := U₂) (hL.ph_open hP hB j ho Subset.rfl) (isOpen_iUnion fun k => hL.ph_open hP hB k.1 ho Subset.rfl) ?_ ?_ ⟨_, mem_connectedComponentIn hp, v, hv, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ hx
      obtain ⟨k, b, hb, h⟩ := mem_iUnion.1 hx
      exact k.2 (hL.ph_inj hP hB hb ha h).1
    · intro q hq
      obtain ⟨k, w, hw, rfl⟩ := hL.ph_cov hP hB (connectedComponentIn_subset _ _ hq)
      by_cases hk : k = j
      · subst hk; exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hk⟩, w, hw, rfl⟩)
  · refine (hp_conn.image _ fun w hw => (hL.ph hP hB j hw).2.2.1.continuousAt.continuousWithinAt).subset_connectedComponentIn ⟨v, hv, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact (hL.ph hP hB j hw).1

/-- **Lemma 8.8 (1)** for a potential with lines at the poles -/
theorem Lines.one (hP : Pot φ Pole u) (hB : Bnd φ Pole u) (hL : Lines Pole u R lam) (j : J) : ∃ G : ℂ → ℂ, (∀ p ∈ Ph Pole u R lam j '' {z : ℂ | 0 < z.im}, HasDerivAt G (gp u p) p ∧ (G p).im = u p ∧ Ph Pole u R lam j (G p) = p) ∧
    ∀ z : ℂ, 0 < z.im → G (Ph Pole u R lam j z) = z := by
  classical
  let Ψ := Ph Pole u R lam j
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let G : ℂ → ℂ := fun p => if h : ∃ z : ℂ, 0 < z.im ∧ Ψ z = p then h.choose else 0
  have hG : ∀ z : ℂ, 0 < z.im → G (Ψ z) = z := fun z hz => by
    have h : ∃ z' : ℂ, 0 < z'.im ∧ Ψ z' = Ψ z := ⟨z, hz, rfl⟩
    have : G (Ψ z) = h.choose := dif_pos h
    rw [this]; exact (hL.ph_inj hP hB h.choose_spec.1 hz h.choose_spec.2).2
  refine ⟨G, ?_, hG⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 := hL.ph hP hB j hz
  have e1 : G (Ψ z) = z := hG z hz
  refine ⟨?_, by show (G (Ψ z)).im = _; rw [e1]; exact h1.2.1.symm, by show Ψ (G (Ψ z)) = Ψ z; rw [e1]⟩
  have hGc : ContinuousAt G (Ψ z) := by
    intro s hs
    rw [e1] at hs
    obtain ⟨t, ht1, ht2, ht3⟩ := _root_.mem_nhds_iff.1 (inter_mem hs (ho.mem_nhds hz))
    show G ⁻¹' s ∈ 𝓝 (Ψ z)
    refine mem_of_superset ((hL.ph_open hP hB j ht2 fun x hx => (ht1 hx).2).mem_nhds ⟨z, ht3, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    show G (Ψ x) ∈ s
    rw [hG x (ht1 hx).2]; exact (ht1 hx).1
  have h3 : HasDerivAt Ψ (gp u (Ψ z))⁻¹ (G (Ψ z)) := by rw [e1]; exact h1.2.2.1
  have h4 := HasDerivAt.of_local_left_inverse hGc h3 (inv_ne_zero (gp_ne hP h1.1)) (by
    filter_upwards [(hL.ph_open hP hB j ho Subset.rfl).mem_nhds ⟨z, hz, rfl⟩] with q hq
    obtain ⟨x, hx, rfl⟩ := hq
    show Ψ (G (Ψ x)) = Ψ x; rw [hG x hx])
  rwa [inv_inv] at h4
end
end MilnorFibres.HalfPlanes
