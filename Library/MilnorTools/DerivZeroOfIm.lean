/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EventuallyExpNeg

@[expose] public section

/-!
# Local heights |Im w| of a quadratic differential

HAND PROOF. A height of `F dp²` is locally `|Im w|` with `(w')² = F`. (1) `deriv_zero_of_im`: a holomorphic function with constant imaginary part has derivative
`0`, by the open mapping theorem. (2) `sign_const'`: if `(w')² = (S')²` on a connected open set, then `w = S + c` or `w = -S + c`, since one of the two factors
of `(w')² - (S')²` is `0` near a point. (3) `abs_const`: if `|Im S + c| = |Im S + c'|` near a point and `S` is not constant, then `c = c'`. So on a connected
open set a height is `|Im S + c|` with one constant `c` (`height_const'`). (4) `exists_sqrt_ball`: a holomorphic function without zero on a disc has a square
root, by a logarithm. (5) `exists_mod`: at a zero `ζ` of odd order put `p = ζ + s²`; then the differential has an odd primitive `Ω(s)`. (6) `hl_loc`, `hl_zero`,
`hl_cont`: `|Im Ω(√(p - ζ))|` does not depend on the choice of the root; it is a height near `ζ`, continuous, with the value `0` at `ζ`. (7) `fill`: each height
on a punctured disc or annulus round `ζ` is this one. Pull it back by `p = ζ + s²`. The annulus is connected, so by (3) the pull-back is `|Im Ω + c|`. It is
even in `s` and `Ω` is odd, so `|Im Ω + c| = |Im Ω - c|` and `c = 0`.

FIDELITY. Support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

theorem deriv_zero_of_im {S : ℂ → ℂ} {z : ℂ} (hS : AnalyticAt ℂ S z) {a : ℝ} (h : ∀ᶠ q in 𝓝 z, (S q).im = a) : ∀ᶠ q in 𝓝 z, deriv S q = 0 := by
  rcases hS.eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · filter_upwards [h1.eventually_nhds] with q hq
    have : S =ᶠ[𝓝 q] fun _ => S z := hq
    rw [this.deriv_eq]; simp
  · exfalso
    have h2 : ∀ᶠ y in 𝓝 (S z), y.im = a := h1 (by rw [mem_map]; exact h)
    have h3 : (S z).im = a := h2.self_of_nhds
    have h4 : Tendsto (fun t : ℝ => S z + t * Complex.I) (𝓝[>] 0) (𝓝 (S z)) := by
      have : Continuous fun t : ℝ => S z + t * Complex.I := by fun_prop
      have h5 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h5, h6⟩ := ((h4.eventually h2).and self_mem_nhdsWithin).exists
    have h7 : (0 : ℝ) < t := h6
    simp [h3] at h5
    linarith

theorem abs_const {S : ℂ → ℂ} {z : ℂ} (hS : AnalyticAt ℂ S z) (hn : ¬ ∀ᶠ q in 𝓝 z, deriv S q = 0) {c c' : ℝ}
    (h : ∀ᶠ q in 𝓝 z, |(S q).im + c| = |(S q).im + c'|) : c = c' := by
  by_contra hcc
  refine hn (deriv_zero_of_im hS (a := -(c + c') / 2) ?_)
  filter_upwards [h] with q hq
  rcases abs_eq_abs.1 hq with h1 | h1
  · exact (hcc (by linarith)).elim
  · linarith

theorem abs_const_neg {S : ℂ → ℂ} {z : ℂ} (hS : AnalyticAt ℂ S z) (hn : ¬ ∀ᶠ q in 𝓝 z, deriv S q = 0) {c c' : ℝ}
    (h : ∀ᶠ q in 𝓝 z, |(S q).im + c| = |-(S q).im + c'|) : c = -c' := by
  refine abs_const hS hn (h.mono fun q hq => ?_)
  rw [hq, ← abs_neg]; congr 1; ring

theorem sign_const' {w S : ℂ → ℂ} {z : ℂ} (hw : AnalyticAt ℂ w z) (hS : AnalyticAt ℂ S z) (h : ∀ᶠ q in 𝓝 z, deriv w q ^ 2 = deriv S q ^ 2) :
    ∃ c : ℂ, ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ᶠ q in 𝓝 z, w q = e * S q + c := by
  obtain ⟨e, he, h2⟩ : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ᶠ q in 𝓝 z, deriv w q = e * deriv S q := by
    rcases (hw.deriv.sub hS.deriv).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · exact ⟨1, Or.inl rfl, h1.mono fun q hq => by rw [one_mul]; exact sub_eq_zero.1 hq⟩
    rcases (hw.deriv.add hS.deriv).eventually_eq_zero_or_eventually_ne_zero with h3 | h3
    · exact ⟨-1, Or.inr rfl, h3.mono fun q hq => by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left hq⟩
    exfalso
    obtain ⟨q, ⟨h4, h5⟩, h6⟩ := ((h1.and h3).and (h.filter_mono nhdsWithin_le_nhds)).exists
    have : (deriv w q - deriv S q) * (deriv w q + deriv S q) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 this with h7 | h7
    · exact h4 h7
    · exact h5 h7
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (hw.eventually_analyticAt.and hS.eventually_analyticAt))
  refine ⟨w z - e * S z, e, he, ?_⟩
  have h4 : EqOn w (fun q => e * S q + (w z - e * S z)) (ball z r) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball z r).isPreconnected (fun q hq => (h3 q hq).2.1.differentiableAt.differentiableWithinAt)
      (fun q hq => (((h3 q hq).2.2.differentiableAt.const_mul e).add_const _).differentiableWithinAt) (fun q hq => ?_) (mem_ball_self hr) (by ring)
    rw [deriv_add_const, deriv_const_mul _ (h3 q hq).2.2.differentiableAt]; exact (h3 q hq).1
  filter_upwards [ball_mem_nhds z hr] with q hq using h4 hq

/-- locally `h = |Im w|`, `w'² = f` -/
def Loc (f : ℂ → ℂ) (h : ℂ → ℝ) (p : ℂ) : Prop := ∃ w : ℂ → ℂ, AnalyticAt ℂ w p ∧ ∀ᶠ q in 𝓝 p, h q = |(w q).im| ∧ deriv w q ^ 2 = f q

theorem Loc.cont {f : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} (H : Loc f h p) : ContinuousAt h p := by
  obtain ⟨w, hw, hq⟩ := H
  exact ((Complex.continuous_im.continuousAt.comp hw.continuousAt).abs).congr (hq.mono fun q h2 => h2.1.symm)

theorem Loc.congr {f f' : ℂ → ℂ} {h h' : ℂ → ℝ} {p : ℂ} (H : Loc f h p) (hf : ∀ᶠ q in 𝓝 p, f' q = f q) (hh : ∀ᶠ q in 𝓝 p, h' q = h q) : Loc f' h' p := by
  obtain ⟨w, hw, hq⟩ := H
  exact ⟨w, hw, by filter_upwards [hq, hf, hh] with q h1 h2 h3; exact ⟨h3.trans h1.1, h1.2.trans h2.symm⟩⟩

theorem height_const' {f : ℂ → ℂ} {h : ℂ → ℝ} {S : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) (hne : D.Nonempty)
    (hloc : ∀ p ∈ D, Loc f h p) (hS : DifferentiableOn ℂ S D) (hS2 : ∀ p ∈ D, deriv S p ^ 2 = f p)
    (hn : ∀ p ∈ D, ¬ ∀ᶠ q in 𝓝 p, deriv S q = 0) : ∃ c : ℝ, ∀ p ∈ D, h p = |(S p).im + c| := by
  have hSa : ∀ p ∈ D, AnalyticAt ℂ S p := fun p hp => hS.analyticAt (hD.mem_nhds hp)
  have h1 : ∀ p ∈ D, ∃ c : ℝ, ∀ᶠ q in 𝓝 p, h q = |(S q).im + c| := by
    intro p hp
    obtain ⟨w, hw, h2⟩ := hloc p hp
    obtain ⟨c, e, he, h3⟩ := sign_const' hw (hSa p hp) (by
      filter_upwards [h2, hD.mem_nhds hp] with q h4 h5; rw [h4.2, hS2 q h5])
    rcases he with rfl | rfl
    · exact ⟨c.im, by filter_upwards [h2, h3] with q h4 h5; rw [h4.1, h5]; simp⟩
    · refine ⟨-c.im, ?_⟩
      filter_upwards [h2, h3] with q h4 h5
      rw [h4.1, h5, ← abs_neg]; congr 1; simp; ring
  choose! c hc using h1
  have h2 : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, c q = c p := by
    intro p hp
    filter_upwards [(hc p hp).eventually_nhds, hD.mem_nhds hp] with q h3 h4
    exact abs_const (hSa q h4) (hn q h4) (by filter_upwards [h3, hc q h4] with z h5 h6; rw [← h5, ← h6])
  obtain ⟨p₀, hp₀⟩ := hne
  refine ⟨c p₀, fun p hp => ?_⟩
  have h3 : c p = c p₀ := by
    have hl : IsLocallyConstant fun p : D => c p := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro p
      exact (continuous_subtype_val.continuousAt (x := p)).eventually (h2 p p.2)
    have : PreconnectedSpace D := Subtype.preconnectedSpace hDc
    exact hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨p, hp⟩ : D)) (mem_univ ⟨p₀, hp₀⟩)
  rw [← h3]; exact (hc p hp).self_of_nhds

theorem exists_sqrt_ball {A : ℂ → ℂ} {ζ : ℂ} {r : ℝ} (hA : DifferentiableOn ℂ A (ball ζ r)) (h0 : ∀ p ∈ ball ζ r, A p ≠ 0) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball ζ r) ∧ ∀ p ∈ ball ζ r, B p ^ 2 = A p := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, by rw [ball_eq_empty.2 hr]; exact differentiableOn_empty, by rw [ball_eq_empty.2 hr]; simp⟩
  have hm : ζ ∈ ball ζ r := mem_ball_self hr
  have hd : DifferentiableOn ℂ (fun p => deriv A p / A p) (ball ζ r) := (hA.deriv isOpen_ball).div hA h0
  obtain ⟨L, hL0, hL⟩ := hd.isExactOn_ball.with_val_at ζ 0
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self (A ζ)
  have hLd : DifferentiableOn ℂ L (ball ζ r) := fun p hp => (hL p hp).differentiableAt.differentiableWithinAt
  have key : EqOn (fun p => A p * Complex.exp (-L p)) (fun _ => A ζ) (ball ζ r) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball ζ r).isPreconnected (hA.mul hLd.neg.cexp) (differentiableOn_const _) (fun p hp => ?_) hm (by simp [hL0])
    have h1 := (hA.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
    have h2 := h1.mul (hL p hp).neg.cexp
    have h3 : deriv (fun p => A p * Complex.exp (-L p)) p = deriv A p * Complex.exp (-L p) + A p * (Complex.exp (-L p) * -(deriv A p / A p)) := h2.deriv
    rw [h3]; simp only [deriv_const]
    have := h0 p hp
    field_simp; ring
  refine ⟨fun p => b * Complex.exp (L p / 2), (hLd.div_const 2).cexp.const_mul b, fun p hp => ?_⟩
  have h1 : A p * Complex.exp (-L p) = A ζ := key hp
  rw [mul_pow, ← Complex.exp_nat_mul, sq, ← hb, ← h1, mul_assoc, ← Complex.exp_add]
  rw [show -L p + ((2 : ℕ) : ℂ) * (L p / 2) = 0 by push_cast; ring]; simp

/-- The primitive in the variable `s`, `s² = p - ζ`. -/
structure Mod (F : ℂ → ℂ) (ζ : ℂ) (r : ℝ) (Ω : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Ω (ball 0 r)
  zero : Ω 0 = 0
  odd : ∀ s ∈ ball (0 : ℂ) r, Ω (-s) = -Ω s
  der : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → deriv Ω s ^ 2 = F (ζ + s ^ 2) * (2 * s) ^ 2

theorem exists_mod {A a F : ℂ → ℂ} {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hA : DifferentiableOn ℂ A (ball ζ (r ^ 2))) (h0 : ∀ p ∈ ball ζ (r ^ 2), A p ≠ 0)
    (ha : DifferentiableOn ℂ a (ball ζ (r ^ 2))) {m : ℕ} (hm : Odd m) (hF : ∀ p ∈ ball ζ (r ^ 2), p ≠ ζ → F p = (p - ζ) ^ m * A p * (a p / (p - ζ)) ^ 2) :
    ∃ Ω, Mod F ζ r Ω := by
  obtain ⟨B, hB, hB2⟩ := exists_sqrt_ball hA h0
  have hmaps : MapsTo (fun s : ℂ => ζ + s ^ 2) (ball 0 r) (ball ζ (r ^ 2)) := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero
  have hd1 : DifferentiableOn ℂ (fun s : ℂ => ζ + s ^ 2) (ball 0 r) := by fun_prop
  have hG : DifferentiableOn ℂ (fun s : ℂ => 2 * s ^ (m - 1) * (B (ζ + s ^ 2) * a (ζ + s ^ 2))) (ball 0 r) :=
    (by fun_prop : DifferentiableOn ℂ (fun s : ℂ => 2 * s ^ (m - 1)) (ball 0 r)).mul ((hB.comp hd1 hmaps).mul (ha.comp hd1 hmaps))
  obtain ⟨Ω, h1, h2⟩ := hG.isExactOn_ball.with_val_at 0 0
  have hme : Even (m - 1) := Nat.Odd.sub_odd hm odd_one
  have hm1 : 1 ≤ m := hm.pos
  refine ⟨Ω, fun s hs => (h2 s hs).differentiableAt.differentiableWithinAt, h1, ?_, fun s hs hs0 => ?_⟩
  · have hneg : ∀ s ∈ ball (0 : ℂ) r, -s ∈ ball (0 : ℂ) r := fun s hs => by simpa using hs
    have h3 : ∀ s ∈ ball (0 : ℂ) r, HasDerivAt (fun s => Ω (-s) + Ω s) 0 s := by
      intro s hs
      have h4 : HasDerivAt (fun s : ℂ => Ω (-s)) (2 * (-s) ^ (m - 1) * (B (ζ + (-s) ^ 2) * a (ζ + (-s) ^ 2)) * -1) s :=
        HasDerivAt.comp_of_eq (h₂ := Ω) (h := fun s : ℂ => -s) s (h2 (-s) (hneg s hs)) (hasDerivAt_neg s) rfl
      refine (h4.add (h2 s hs)).congr_deriv ?_
      rw [hme.neg_pow, neg_sq]; ring
    have h5 : EqOn (fun s => Ω (-s) + Ω s) (fun _ => 0) (ball 0 r) :=
      isOpen_ball.eqOn_of_deriv_eq (convex_ball _ r).isPreconnected (fun s hs => (h3 s hs).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
        (fun s hs => by rw [(h3 s hs).deriv]; simp) (mem_ball_self hr) (by simp [h1])
    exact fun s hs => eq_neg_of_add_eq_zero_left (h5 hs)
  · have h3 : ζ + s ^ 2 ≠ ζ := by simpa using hs0
    rw [(h2 s hs).deriv, hF _ (hmaps hs) h3, ← hB2 _ (hmaps hs)]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, add_sub_cancel_left]
    field_simp
    ring

/-- The local height at an odd zero. -/
noncomputable def hl (ζ : ℂ) (Ω : ℂ → ℂ) (p : ℂ) : ℝ := |(Ω ((p - ζ) ^ (1 / 2 : ℂ))).im|

theorem hl_sq {F Ω : ℂ → ℂ} {ζ : ℂ} {r : ℝ} (H : Mod F ζ r Ω) {s : ℂ} (hs : s ∈ ball (0 : ℂ) r) : hl ζ Ω (ζ + s ^ 2) = |(Ω s).im| := by
  unfold hl
  rw [add_sub_cancel_left]
  have h1 : ((s ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = s ^ 2 := by rw [← Complex.cpow_mul_nat]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · rw [h2]
  · rw [h2, H.odd s hs]; simp

theorem exists_root_ball {ζ p : ℂ} {r : ℝ} (hr : 0 < r) (hp : p ∈ ball ζ (r ^ 2)) : ∃ s ∈ ball (0 : ℂ) r, p = ζ + s ^ 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (p - ζ)
  refine ⟨s, ?_, by rw [sq, ← hs]; ring⟩
  rw [mem_ball, dist_eq_norm, hs, norm_mul, ← sq] at hp
  rw [mem_ball_zero_iff]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le hp

theorem hl_loc {F Ω : ℂ → ℂ} {ζ : ℂ} {r : ℝ} (hr : 0 < r) (H : Mod F ζ r Ω) {p : ℂ} (hp : p ∈ ball ζ (r ^ 2)) (hpζ : p ≠ ζ) : Loc F (hl ζ Ω) p := by
  obtain ⟨s, hs, rfl⟩ := exists_root_ball hr hp
  have hs0 : s ≠ 0 := by rintro rfl; simp at hpζ
  let σ : ℂ → ℂ := fun q => s * ((q - ζ) / s ^ 2) ^ (1 / 2 : ℂ)
  have h1 : (ζ + s ^ 2 - ζ) / s ^ 2 = 1 := by field_simp; ring
  have hσ0 : σ (ζ + s ^ 2) = s := by simp only [σ]; rw [h1]; simp
  have hσa : AnalyticAt ℂ σ (ζ + s ^ 2) := by
    refine analyticAt_const.mul (AnalyticAt.cpow ((analyticAt_id.sub analyticAt_const).div_const) analyticAt_const ?_)
    show (ζ + s ^ 2 - ζ) / s ^ 2 ∈ Complex.slitPlane
    rw [h1]; exact Complex.one_mem_slitPlane
  have hσ2 : ∀ q, σ q ^ 2 = q - ζ := fun q => by
    simp only [σ]; rw [mul_pow, ← Complex.cpow_mul_nat]; norm_num; field_simp
  have hev : ∀ᶠ q in 𝓝 (ζ + s ^ 2), σ q ∈ ball (0 : ℂ) r ∧ σ q ≠ 0 ∧ AnalyticAt ℂ σ q := by
    refine (hσa.continuousAt.eventually_mem (by rw [hσ0]; exact isOpen_ball.mem_nhds hs)).and ((hσa.continuousAt.eventually_ne (by rw [hσ0]; exact hs0)).and hσa.eventually_analyticAt)
  refine ⟨fun q => Ω (σ q), AnalyticAt.comp_of_eq (H.diff.analyticAt (isOpen_ball.mem_nhds hs)) hσa hσ0, ?_⟩
  filter_upwards [hev] with q ⟨h2, h3, h4⟩
  have h5 : q = ζ + σ q ^ 2 := by rw [hσ2]; ring
  refine ⟨by conv_lhs => rw [h5]
             exact hl_sq H h2, ?_⟩
  have h6 : HasDerivAt (fun q => Ω (σ q)) (deriv Ω (σ q) * deriv σ q) q :=
    HasDerivAt.comp_of_eq q (H.diff.differentiableAt (isOpen_ball.mem_nhds h2)).hasDerivAt h4.differentiableAt.hasDerivAt rfl
  have h7 : 2 * σ q * deriv σ q = 1 := by
    have h8 : HasDerivAt (fun q => σ q ^ 2) (2 * σ q * deriv σ q) q := by
      have := h4.differentiableAt.hasDerivAt.fun_pow 2
      simpa using this
    have h9 : (fun q => σ q ^ 2) = fun q => q - ζ := funext hσ2
    rw [h9] at h8
    exact h8.unique ((hasDerivAt_id q).sub_const ζ)
  rw [h6.deriv, mul_pow, H.der _ h2 h3, ← h5, mul_assoc, ← mul_pow, h7]; simp

theorem hl_zero {F Ω : ℂ → ℂ} {ζ : ℂ} {r : ℝ} (hr : 0 < r) (H : Mod F ζ r Ω) : hl ζ Ω ζ = 0 := by
  have := hl_sq H (mem_ball_self hr); simpa [H.zero] using this

theorem hl_cont {F Ω : ℂ → ℂ} {ζ : ℂ} {r : ℝ} (hr : 0 < r) (H : Mod F ζ r Ω) : ContinuousAt (hl ζ Ω) ζ := by
  unfold ContinuousAt
  rw [hl_zero hr H]
  have h1 : ContinuousAt Ω 0 := (H.diff.differentiableAt (ball_mem_nhds _ hr)).continuousAt
  have h2 : Tendsto (fun p : ℂ => (p - ζ) ^ (1 / 2 : ℂ)) (𝓝 ζ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : ∀ p : ℂ, ‖(p - ζ) ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖p - ζ‖ := fun p => by
      have h4 : ‖(p - ζ) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖p - ζ‖ := by rw [← norm_pow, ← Complex.cpow_mul_nat]; norm_num
      rw [← h4, Real.sqrt_sq (norm_nonneg _)]
    simp only [h3]
    have : Continuous fun p : ℂ => Real.sqrt ‖p - ζ‖ := by fun_prop
    simpa using this.tendsto ζ
  have h3 : Tendsto Ω (𝓝 0) (𝓝 0) := by have := h1.tendsto; rwa [H.zero] at this
  have h4 := ((Complex.continuous_im.tendsto 0).comp (h3.comp h2)).abs
  simp only [Complex.zero_im, abs_zero] at h4
  exact h4

theorem annulus_preconnected (a b : ℝ) : IsPreconnected {s : ℂ | a < ‖s‖ ∧ ‖s‖ < b ∧ s ≠ 0} := by
  have h1 : {s : ℂ | a < ‖s‖ ∧ ‖s‖ < b ∧ s ≠ 0} = Complex.exp '' {z | a < Real.exp z.re ∧ Real.exp z.re < b} := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨Complex.log p, ?_, Complex.exp_log h3⟩
      show a < Real.exp (Complex.log p).re ∧ Real.exp (Complex.log p).re < b
      rw [← Complex.norm_exp, Complex.exp_log h3]; exact ⟨h1, h2⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by rw [Complex.norm_exp]; exact hz.1, by rw [Complex.norm_exp]; exact hz.2, Complex.exp_ne_zero z⟩
  rw [h1]
  refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
  have h2 : Convex ℝ {z : ℂ | a < Real.exp z.re ∧ Real.exp z.re < b} := by
    have h3 : OrdConnected {t : ℝ | a < Real.exp t ∧ Real.exp t < b} := ⟨fun x hx y hy t ht =>
      ⟨hx.1.trans_le (Real.exp_le_exp.2 ht.1), (Real.exp_le_exp.2 ht.2).trans_lt hy.2⟩⟩
    exact h3.convex.linear_preimage Complex.reLm
  exact h2.isPreconnected

/-- **Filling a disc at an odd zero**: a height on the annulus is the local height. -/
theorem fill {F Ω : ℂ → ℂ} {ζ : ℂ} {r ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r) (H : Mod F ζ r Ω) {h : ℂ → ℝ}
    (hloc : ∀ p, ρ ^ 2 < ‖p - ζ‖ → ‖p - ζ‖ < r ^ 2 → Loc F h p)
    (hn : ∀ p, p ≠ ζ → ‖p - ζ‖ < r ^ 2 → ¬ ∀ᶠ q in 𝓝 p, F q = 0) :
    ∀ p, ρ ^ 2 < ‖p - ζ‖ → ‖p - ζ‖ < r ^ 2 → h p = hl ζ Ω p := by
  have hr : 0 < r := hρ.trans_lt hρr
  let D : Set ℂ := {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < r ∧ s ≠ 0}
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)
  have hDm : ∀ s ∈ D, s ∈ ball (0 : ℂ) r := fun s hs => mem_ball_zero_iff.2 hs.2.1
  have hnorm : ∀ s : ℂ, ‖ζ + s ^ 2 - ζ‖ = ‖s‖ ^ 2 := fun s => by rw [add_sub_cancel_left, norm_pow]
  have hD1 : ∀ s ∈ D, ρ ^ 2 < ‖ζ + s ^ 2 - ζ‖ ∧ ‖ζ + s ^ 2 - ζ‖ < r ^ 2 := fun s hs => by
    rw [hnorm]
    exact ⟨pow_lt_pow_left₀ hs.1 hρ two_ne_zero, pow_lt_pow_left₀ hs.2.1 (norm_nonneg _) two_ne_zero⟩
  have hsq : ∀ s : ℂ, HasDerivAt (fun s : ℂ => ζ + s ^ 2) (2 * s) s := fun s => by
    have := ((hasDerivAt_id s).pow 2).const_add ζ
    simpa using this
  have hsqa : ∀ s : ℂ, AnalyticAt ℂ (fun s : ℂ => ζ + s ^ 2) s := fun s => analyticAt_const.add (analyticAt_id.pow 2)
  have hloc' : ∀ s ∈ D, Loc (fun s => F (ζ + s ^ 2) * (2 * s) ^ 2) (fun s => h (ζ + s ^ 2)) s := by
    intro s hs
    obtain ⟨w, hw, hq⟩ := hloc _ (hD1 s hs).1 (hD1 s hs).2
    refine ⟨fun s => w (ζ + s ^ 2), AnalyticAt.comp_of_eq hw (hsqa s) rfl, ?_⟩
    filter_upwards [(hsqa s).continuousAt.eventually hq, (hsqa s).continuousAt.eventually hw.eventually_analyticAt] with t h1 h2
    refine ⟨h1.1, ?_⟩
    have h3 : HasDerivAt (fun s => w (ζ + s ^ 2)) (deriv w (ζ + t ^ 2) * (2 * t)) t := HasDerivAt.comp_of_eq t h2.differentiableAt.hasDerivAt (hsq t) rfl
    rw [h3.deriv, mul_pow, h1.2]
  have hnd : ∀ s ∈ D, ¬ ∀ᶠ q in 𝓝 s, deriv Ω q = 0 := by
    intro s hs h1
    refine hn (ζ + s ^ 2) (by simpa using hs.2.2) (hD1 s hs).2 ?_
    have hopen : 𝓝 (ζ + s ^ 2) ≤ map (fun s : ℂ => ζ + s ^ 2) (𝓝 s) := by
      rcases (hsqa s).eventually_constant_or_nhds_le_map_nhds with h2 | h2
      · exfalso
        have h3 : (fun s : ℂ => ζ + s ^ 2) =ᶠ[𝓝 s] fun _ => ζ + s ^ 2 := h2
        have h4 := h3.deriv_eq
        rw [(hsq s).deriv, deriv_const] at h4
        exact hs.2.2 (by simpa using h4)
      · exact h2
    refine hopen ?_
    rw [mem_map]
    filter_upwards [h1, hDo.mem_nhds hs] with t h2 h3
    have h4 := H.der t (hDm t h3) h3.2.2
    rw [h2] at h4
    show F (ζ + t ^ 2) = 0
    have h5 : (2 * t) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero h3.2.2)
    exact (mul_eq_zero.1 (by rw [← h4]; simp)).resolve_right h5
  have hmid : (((ρ + r) / 2 : ℝ) : ℂ) ∈ D := by
    have h1 : 0 < (ρ + r) / 2 := by positivity
    refine ⟨?_, ?_, by exact_mod_cast h1.ne'⟩ <;> rw [Complex.norm_real, Real.norm_of_nonneg h1.le] <;> linarith
  obtain ⟨c, hc⟩ := height_const' hDo (annulus_preconnected ρ r) ⟨_, hmid⟩ hloc' (H.diff.mono hDm) (fun s hs => H.der s (hDm s hs) hs.2.2) hnd
  have hnegD : ∀ s ∈ D, -s ∈ D := fun s hs => ⟨by rw [norm_neg]; exact hs.1, by rw [norm_neg]; exact hs.2.1, neg_ne_zero.2 hs.2.2⟩
  have hc0 : c = 0 := by
    have h1 := abs_const_neg (H.diff.analyticAt (isOpen_ball.mem_nhds (hDm _ hmid))) (hnd _ hmid) (c := c) (c' := c) (by
      filter_upwards [hDo.mem_nhds hmid] with s hs
      have h2 := hc s hs
      have h3 := hc (-s) (hnegD s hs)
      rw [neg_sq, H.odd s (hDm s hs), Complex.neg_im] at h3
      rw [← h2, ← h3])
    linarith
  intro p h1 h2
  obtain ⟨s, hs, rfl⟩ := exists_root_ball hr (by rw [mem_ball, dist_eq_norm]; exact h2)
  rw [hl_sq H hs]
  have h3 : ρ < ‖s‖ := by rw [hnorm] at h1; exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  have h4 := hc s ⟨h3, by simpa using hs, norm_pos_iff.1 (hρ.trans_lt h3)⟩
  rw [h4, hc0, add_zero]

end DNPOS
