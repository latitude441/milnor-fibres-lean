/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.RankTwoGraph

/-!
# Example 1.3, fifth part: the graph divides the sphere into 8 discs with one zero of `P` in each

From the paper on parking complexes and Milnor fibres of reflection groups. The claim: the graph `|t⁴ + 2t| = |2t³ + 1|` divides the sphere `ℂ ∪ {∞}` into 8 discs with one zero of `P` in each. The zeros are `0`, `∞` and the solutions of `t³ = -2` and of `t³ = -1/2`.

HAND PROOF. Use the polar form of the graph: `|t|` is `1`, `M(t)` or `1/M(t)`, where `M(t) = R(cos 3θ) ≥ 1`. The complement has these parts. (1) `|t| < 1/M(t)`, with `0`. The map `t ↦ M(t) t` is a homeomorphism of the plane, because `M` does not change on rays, is continuous off `0` and is bounded; it carries the part onto the open unit disc.
(2) `|t| > M(t)`, with `∞`. The map `t ↦ 1/t` of the sphere carries it onto (1), as `M(1/t) = M(t)`. (3) For `k = 0, 1, 2` the points `r e^(2πi(k+x)/3)` with `0 < x < 1` and `1 < r < M`; the coordinates `x` and `(r-1)/(M-1)` give a homeomorphism with an open square. (4) The points with `0 < x < 1` and `1/M < r < 1`; `t ↦ t/|t|²` carries them
onto (3). If `cos 3θ = 1`, then `M = 1`, and there is no point between the curves. So these 8 open sets are disjoint, and their union is the complement of the graph.
The zeros: `0` is in (1), `∞` in (2). If `t³ = -2`, then `|t| > 1`, `cos 3θ = -1` and `G(|t|) - 4 = 5/2 - 3(r + 1/r) - 4 < 0`, so `|t| < M(t)`: `t` is in (3). If `t³ = -1/2`, then `|t| < 1` and in the same way `1/|t| < M(t)`: `t` is in (4). Each sector has exactly one solution of each equation, with `x = 1/2`.

FIDELITY. "Divides the sphere into 8 discs": there are 8 open, pairwise disjoint sets, their union is the complement of the graph in the one-point compactification `OnePoint ℂ`, and each is homeomorphic to the open unit disc. As discs are connected, the 8 sets are the connected components of the complement. "One zero of `P` in each": each set has
exactly one element of `Zer`, the set of the 8 zeros. No other difference from the paper.

READER VERDICTS

* `discs`: SAME as its part of the printed statement 1.3: the complement of the graph in the sphere is 8 disjoint open discs with one zero of P in each. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankTwoDiscs
open Topology Filter Set
open RankTwoQuotient (Zer mem_Zer)
open RankTwoGraph

/-! ### an open square is a disc -/

/-- `(0,1)` and `ℝ` -/
def lineH : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  Homeomorph.trans
    { toFun := fun x => (⟨2 * x.1 - 1, by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ : Metric.ball (0 : ℝ) 1)
      invFun := fun y => ⟨(y.1 + 1) / 2, by have h : y.1 ∈ Ioo (0 - 1 : ℝ) (0 + 1) := Real.ball_eq_Ioo (0 : ℝ) 1 ▸ y.2; exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      left_inv := fun x => Subtype.ext (by change (2 * x.1 - 1 + 1) / 2 = x.1; ring)
      right_inv := fun y => Subtype.ext (by change 2 * ((y.1 + 1) / 2) - 1 = y.1; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } (Homeomorph.unitBall (E := ℝ)).symm
def squareH : (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) ≃ₜ Metric.ball (0 : ℂ) 1 :=
  (lineH.prodCongr lineH).trans (Complex.equivRealProdCLM.toHomeomorph.symm.trans (Homeomorph.unitBall (E := ℂ)))

/-! ### the sectors -/

/-- the open sector `k` -/
def Sk (k : Fin 3) : Set ℂ := {t | ∃ r : ℝ, 0 < r ∧ ∃ x ∈ Ioo (0 : ℝ) 1, t = (r : ℂ) * E ((k : ℕ) + x)}
/-- the angle in the sector `k` -/
def xk (k : Fin 3) (t : ℂ) : ℝ := 1 / 2 + 3 * (t / E ((k : ℕ) + 1 / 2)).arg / (2 * Real.pi)
theorem arg_E {r : ℝ} (hr : 0 < r) {k : Fin 3} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((r : ℂ) * E ((k : ℕ) + x) / E ((k : ℕ) + 1 / 2)).arg = 2 * Real.pi * (x - 1 / 2) / 3 := by
  rw [mul_div_assoc, E_sub, show ((k : ℕ) : ℝ) + x - ((k : ℕ) + 1 / 2) = x - 1 / 2 by ring, Complex.arg_real_mul _ hr]
  unfold E
  have hp := Real.pi_pos
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor
  · nlinarith [hx.1]
  · nlinarith [hx.2]
theorem xk_E {r : ℝ} (hr : 0 < r) {k : Fin 3} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : xk k ((r : ℂ) * E ((k : ℕ) + x)) = x := by
  unfold xk; rw [arg_E hr hx]
  have := Real.pi_ne_zero
  field_simp; ring
theorem Sk_eq (k : Fin 3) : Sk k = {t | t / E ((k : ℕ) + 1 / 2) ∈ Complex.slitPlane} ∩ {t | (t / E ((k : ℕ) + 1 / 2)).arg ∈ Ioo (-(Real.pi / 3)) (Real.pi / 3)} := by
  have hp := Real.pi_pos
  ext t; constructor
  · rintro ⟨r, hr, x, hx, rfl⟩
    have h1 : ((r : ℂ) * E ((k : ℕ) + x) / E ((k : ℕ) + 1 / 2)).arg ∈ Ioo (-(Real.pi / 3)) (Real.pi / 3) := by
      rw [arg_E hr hx]; constructor <;> nlinarith [hx.1, hx.2]
    refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (E_ne _)) (E_ne _)⟩, h1⟩
    rw [h] at h1; linarith [h1.2]
  · rintro ⟨h1, h2⟩
    have h0 := (Complex.mem_slitPlane_iff_arg.1 h1).2
    set w := t / E ((k : ℕ) + 1 / 2) with hw
    refine ⟨‖w‖, norm_pos_iff.2 h0, 1 / 2 + 3 * w.arg / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have : -(1 / 2) < 3 * w.arg / (2 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; linarith [h2.1]
      linarith
    · have : 3 * w.arg / (2 * Real.pi) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith [h2.2]
      linarith
    · have e1 : t = w * E ((k : ℕ) + 1 / 2) := (div_mul_cancel₀ _ (E_ne _)).symm
      have e2 : w = (‖w‖ : ℂ) * E (3 * w.arg / (2 * Real.pi)) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
        unfold E; congr 3
        refine congrArg Complex.ofReal ?_
        have := Real.pi_ne_zero
        field_simp
      have e3 : E (3 * w.arg / (2 * Real.pi)) * E ((k : ℕ) + 1 / 2) = E ((k : ℕ) + (1 / 2 + 3 * w.arg / (2 * Real.pi))) := by
        rw [← eq_div_iff (E_ne _), E_sub]; congr 1; ring
      rw [← e3, ← mul_assoc, ← e2]; exact e1
theorem div_cont (k : Fin 3) : Continuous fun t : ℂ => t / E ((k : ℕ) + 1 / 2) := continuous_id.div_const _
theorem arg_c {k : Fin 3} {t : ℂ} (h : t / E ((k : ℕ) + 1 / 2) ∈ Complex.slitPlane) : ContinuousAt (fun t : ℂ => (t / E ((k : ℕ) + 1 / 2)).arg) t :=
  ContinuousAt.comp (g := Complex.arg) (f := fun t : ℂ => t / E ((k : ℕ) + 1 / 2)) (Complex.continuousAt_arg h) (div_cont k).continuousAt
theorem Sk_open (k : Fin 3) : IsOpen (Sk k) := by
  rw [Sk_eq]
  have h1 : IsOpen {t : ℂ | t / E ((k : ℕ) + 1 / 2) ∈ Complex.slitPlane} := Complex.isOpen_slitPlane.preimage (div_cont k)
  have h2 : ContinuousOn (fun t : ℂ => (t / E ((k : ℕ) + 1 / 2)).arg) {t : ℂ | t / E ((k : ℕ) + 1 / 2) ∈ Complex.slitPlane} := fun t ht =>
    (arg_c ht).continuousWithinAt
  exact h2.isOpen_inter_preimage h1 isOpen_Ioo
theorem Sk_ne {k : Fin 3} {t : ℂ} (h : t ∈ Sk k) : t ≠ 0 := by
  obtain ⟨r, hr, x, -, rfl⟩ := h
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (E_ne _)
theorem xk_cont {k : Fin 3} {t : ℂ} (h : t ∈ Sk k) : ContinuousAt (xk k) t := by
  rw [Sk_eq] at h
  unfold xk
  exact continuousAt_const.add ((continuousAt_const.mul (arg_c h.1)).div_const _)
theorem Sk_pol {k : Fin 3} {t : ℂ} (h : t ∈ Sk k) : xk k t ∈ Ioo (0 : ℝ) 1 ∧ t = (‖t‖ : ℂ) * E ((k : ℕ) + xk k t) ∧ Mm t = R (Real.cos (2 * Real.pi * xk k t)) := by
  obtain ⟨r, hr, x, hx, rfl⟩ := h
  rw [xk_E hr hx, nrm hr, Mm_E hr, cos_nat]
  exact ⟨hx, rfl, rfl⟩
theorem Sk_disj {k k' : Fin 3} {t : ℂ} (h : t ∈ Sk k) (h' : t ∈ Sk k') : k = k' := by
  obtain ⟨r, hr, x, hx, rfl⟩ := h
  obtain ⟨r', hr', x', hx', e⟩ := h'
  obtain ⟨-, n, hn⟩ := pol_inj hr hr' e
  exact (ang_uniq hx.1 hx.2 hx'.1.le hx'.2 hn).1
/-- a point `t ≠ 0` with `M(t) ≠ 1` is in a sector -/
theorem Sk_cov {t : ℂ} (h0 : t ≠ 0) (h : Mm t ≠ 1) : ∃ k, t ∈ Sk k := by
  obtain ⟨k, x, hx, hx1, e⟩ := pol_ex h0
  have hn := norm_pos_iff.2 h0
  refine ⟨k, ‖t‖, hn, x, ⟨lt_of_le_of_ne hx fun h1 => h ?_, hx1⟩, e⟩
  rw [e, Mm_E hn, cos_nat, ← h1]
  exact (R_one (Real.cos_le_one _)).2 (by simp)

/-! ### the regions -/

/-- the outer region of the sector `k` -/
def Ro (k : Fin 3) : Set ℂ := {t | t ∈ Sk k ∧ 1 < ‖t‖ ∧ ‖t‖ < Mm t}
/-- the inner region of the sector `k` -/
def Ri (k : Fin 3) : Set ℂ := {t | t ∈ Sk k ∧ ‖t‖ < 1 ∧ 1 < ‖t‖ * Mm t}
/-- the region at `0` -/
def D0 : Set ℂ := {t | ‖t‖ * Mm t < 1}
/-- the region at `∞`, without `∞` -/
def Dw : Set ℂ := {t | Mm t < ‖t‖}

theorem Ro_open (k : Fin 3) : IsOpen (Ro k) := by
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  filter_upwards [(Sk_open k).mem_nhds ht.1, continuous_norm.continuousAt.eventually_const_lt ht.2.1, continuous_norm.continuousAt.eventually_lt (Mm_cont (Sk_ne ht.1)) ht.2.2] with y a b c using ⟨a, b, c⟩
theorem Ri_open (k : Fin 3) : IsOpen (Ri k) := by
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  filter_upwards [(Sk_open k).mem_nhds ht.1, continuous_norm.continuousAt.eventually_lt_const ht.2.1, (continuous_norm.continuousAt.mul (Mm_cont (Sk_ne ht.1))).eventually_const_lt ht.2.2] with y a b c using ⟨a, b, c⟩

theorem sq_pt {k : Fin 3} {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 < 1 + y * (R (Real.cos (2 * Real.pi * x)) - 1) ∧ 1 + y * (R (Real.cos (2 * Real.pi * x)) - 1) < R (Real.cos (2 * Real.pi * x)) := by
  have h1 : 1 < R (Real.cos (2 * Real.pi * x)) := lt_of_le_of_ne (R_ge _) fun h => cos_one hx.1 hx.2 ((R_one (Real.cos_le_one _)).1 h.symm)
  constructor <;> nlinarith [hy.1, hy.2]

/-- the outer region is a square -/
def RoH (k : Fin 3) : Ro k ≃ₜ (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) where
  toFun t := (⟨xk k t.1, (Sk_pol t.2.1).1⟩, ⟨(‖t.1‖ - 1) / (Mm t.1 - 1), by
    have h1 := t.2.2.1; have h2 := t.2.2.2
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩⟩)
  invFun p := ⟨((1 + p.2.1 * (R (Real.cos (2 * Real.pi * p.1.1)) - 1) : ℝ) : ℂ) * E ((k : ℕ) + p.1.1), by
    have h := sq_pt (k := k) p.1.2 p.2.2
    have h0 : 0 < 1 + p.2.1 * (R (Real.cos (2 * Real.pi * p.1.1)) - 1) := by linarith [h.1]
    refine ⟨⟨_, h0, _, p.1.2, rfl⟩, ?_, ?_⟩
    · rw [nrm h0]; exact h.1
    · rw [nrm h0, Mm_E h0, cos_nat]; exact h.2⟩
  left_inv t := Subtype.ext (by
    obtain ⟨-, h1, h2⟩ := Sk_pol t.2.1
    have h3 := t.2.2.1; have h4 := t.2.2.2
    change ((1 + (‖t.1‖ - 1) / (Mm t.1 - 1) * (R (Real.cos (2 * Real.pi * xk k t.1)) - 1) : ℝ) : ℂ) * E ((k : ℕ) + xk k t.1) = t.1
    rw [← h2, div_mul_cancel₀ _ (by linarith : Mm t.1 - 1 ≠ 0), add_sub_cancel]; exact h1.symm)
  right_inv p := by
    have h := sq_pt (k := k) p.1.2 p.2.2
    have h0 : 0 < 1 + p.2.1 * (R (Real.cos (2 * Real.pi * p.1.1)) - 1) := by linarith [h.1]
    refine Prod.ext (Subtype.ext (xk_E h0 p.1.2)) (Subtype.ext ?_)
    change (‖((1 + p.2.1 * (R (Real.cos (2 * Real.pi * p.1.1)) - 1) : ℝ) : ℂ) * E ((k : ℕ) + p.1.1)‖ - 1) / (Mm (((1 + p.2.1 * (R (Real.cos (2 * Real.pi * p.1.1)) - 1) : ℝ) : ℂ) * E ((k : ℕ) + p.1.1)) - 1) = p.2.1
    rw [nrm h0, Mm_E h0, cos_nat, add_sub_cancel_left, mul_div_cancel_right₀]
    linarith [h.1, h.2]
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact continuous_iff_continuousAt.2 fun t => (xk_cont t.2.1).comp continuousAt_subtype_val
    · refine continuous_iff_continuousAt.2 fun t => ?_
      have h3 := t.2.2.1; have h4 := t.2.2.2
      exact ((continuous_norm.comp continuous_subtype_val).sub continuous_const).continuousAt.div (((Mm_cont (Sk_ne t.2.1)).comp continuousAt_subtype_val).sub continuousAt_const) (by change Mm t.1 - 1 ≠ 0; linarith)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 => p.1.1 := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 => p.2.1 := continuous_subtype_val.comp continuous_snd
    exact (Complex.continuous_ofReal.comp (continuous_const.add (h2.mul ((R_cont.comp (Real.continuous_cos.comp (continuous_const.mul h1))).sub continuous_const)))).mul (E_cont.comp (continuous_const.add h1))

/-- the inversion at the unit circle, `t ↦ t/|t|²` -/
def inv (t : ℂ) : ℂ := (((‖t‖ ^ 2)⁻¹ : ℝ) : ℂ) * t
theorem inv_facts {t : ℂ} (ht : t ≠ 0) : ‖inv t‖ = ‖t‖⁻¹ ∧ Mm (inv t) = Mm t ∧ inv (inv t) = t ∧ ∀ k, t ∈ Sk k → inv t ∈ Sk k := by
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have h1 : 0 < (‖t‖ ^ 2)⁻¹ := by positivity
  have hn : ‖inv t‖ = ‖t‖⁻¹ := by
    unfold inv; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le]; field_simp
  refine ⟨hn, Mm_smul h1 t, ?_, ?_⟩
  · have : inv (inv t) = (((‖inv t‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((((‖t‖ ^ 2)⁻¹ : ℝ) : ℂ) * t) := rfl
    rw [this, hn, ← mul_assoc, ← Complex.ofReal_mul]
    have : (‖t‖⁻¹ ^ 2)⁻¹ * (‖t‖ ^ 2)⁻¹ = 1 := by field_simp
    rw [this, Complex.ofReal_one, one_mul]
  · rintro k ⟨r, hr, x, hx, e⟩
    refine ⟨(‖t‖ ^ 2)⁻¹ * r, mul_pos h1 hr, x, hx, ?_⟩
    unfold inv; rw [Complex.ofReal_mul, mul_assoc, ← e]
theorem inv_cont {t : ℂ} (ht : t ≠ 0) : ContinuousAt inv t := by
  unfold inv
  exact (Complex.continuous_ofReal.continuousAt.comp ((continuous_norm.pow 2).continuousAt.inv₀ (pow_ne_zero _ (norm_ne_zero_iff.2 ht)))).mul continuousAt_id
theorem inv_io {k : Fin 3} {t : ℂ} (h : t ∈ Ri k) : inv t ∈ Ro k := by
  have h0 := Sk_ne h.1
  obtain ⟨a, b, -, d⟩ := inv_facts h0
  have hp : 0 < ‖t‖ := norm_pos_iff.2 h0
  refine ⟨d k h.1, ?_, ?_⟩
  · rw [a]; exact (one_lt_inv₀ hp).2 h.2.1
  · rw [a, b, inv_lt_iff_one_lt_mul₀ hp, mul_comm]; exact h.2.2
theorem inv_oi {k : Fin 3} {t : ℂ} (h : t ∈ Ro k) : inv t ∈ Ri k := by
  have h0 := Sk_ne h.1
  obtain ⟨a, b, -, d⟩ := inv_facts h0
  have hp : 0 < ‖t‖ := norm_pos_iff.2 h0
  refine ⟨d k h.1, ?_, ?_⟩
  · rw [a]; exact inv_lt_one_of_one_lt₀ h.2.1
  · rw [a, b, inv_mul_eq_div, one_lt_div hp]; exact h.2.2
/-- the inner region is homeomorphic to the outer region -/
def RiH (k : Fin 3) : Ri k ≃ₜ Ro k where
  toFun t := ⟨inv t.1, inv_io t.2⟩
  invFun t := ⟨inv t.1, inv_oi t.2⟩
  left_inv t := Subtype.ext (inv_facts (Sk_ne t.2.1)).2.2.1
  right_inv t := Subtype.ext (inv_facts (Sk_ne t.2.1)).2.2.1
  continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t => (inv_cont (Sk_ne t.2.1)).comp continuousAt_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t => (inv_cont (Sk_ne t.2.1)).comp continuousAt_subtype_val) _

/-- a radial change of scale is continuous -/
theorem rad_c {f : ℂ → ℝ} (h1 : ∀ t ≠ 0, ContinuousAt f t) {K : ℝ} (h2 : ∀ t, |f t| ≤ K) : Continuous fun t : ℂ => (f t : ℂ) * t := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t = 0
  · subst ht
    have : Tendsto (fun t : ℂ => (f t : ℂ) * t) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℂ => K * ‖t‖) (fun t => ?_) ?_
      · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (h2 t) (norm_nonneg t)
      · have : Continuous fun t : ℂ => K * ‖t‖ := by fun_prop
        simpa using this.tendsto 0
    change Tendsto _ _ (𝓝 ((f 0 : ℂ) * 0)); rw [mul_zero]; exact this
  · exact (Complex.continuous_ofReal.continuousAt.comp (h1 t ht)).mul continuousAt_id
/-- the homeomorphism `t ↦ M(t) t` of the plane -/
def Ph : ℂ ≃ₜ ℂ where
  toFun t := (Mm t : ℂ) * t
  invFun t := (((Mm t)⁻¹ : ℝ) : ℂ) * t
  left_inv t := by
    change (((Mm ((Mm t : ℂ) * t))⁻¹ : ℝ) : ℂ) * ((Mm t : ℂ) * t) = t
    rw [Mm_smul (Mm_pos t), ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Mm_pos t).ne', Complex.ofReal_one, one_mul]
  right_inv t := by
    change (Mm ((((Mm t)⁻¹ : ℝ) : ℂ) * t) : ℂ) * ((((Mm t)⁻¹ : ℝ) : ℂ) * t) = t
    rw [Mm_smul (inv_pos.2 (Mm_pos t)), ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Mm_pos t).ne', Complex.ofReal_one, one_mul]
  continuous_toFun := by
    obtain ⟨K, hK⟩ := Mm_bdd
    exact rad_c (fun t => Mm_cont) fun t => by rw [abs_of_pos (Mm_pos t)]; exact hK t
  continuous_invFun := rad_c (f := fun t => (Mm t)⁻¹) (K := 1) (fun t ht => (Mm_cont ht).inv₀ (Mm_pos t).ne') fun t => by
    rw [abs_of_pos (inv_pos.2 (Mm_pos t))]; exact inv_le_one_of_one_le₀ (Mm_ge t)
theorem D0_eq : D0 = Ph ⁻¹' Metric.ball (0 : ℂ) 1 := by
  ext t
  change ‖t‖ * Mm t < 1 ↔ (Mm t : ℂ) * t ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Mm_pos t).le, mul_comm]
theorem D0_open : IsOpen D0 := by rw [D0_eq]; exact Metric.isOpen_ball.preimage Ph.continuous
def D0H : D0 ≃ₜ Metric.ball (0 : ℂ) 1 := (Homeomorph.setCongr D0_eq).trans (Ph.sets rfl)

/-! ### the inversion of the sphere -/

/-- `t ↦ 1/t` on the sphere -/
def J : OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty => ((0 : ℂ) : OnePoint ℂ)
  | OnePoint.some t => if t = 0 then OnePoint.infty else ((t⁻¹ : ℂ) : OnePoint ℂ)
theorem J_inf : J OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl
theorem J_zero : J ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := if_pos rfl
theorem J_coe {t : ℂ} (ht : t ≠ 0) : J (t : OnePoint ℂ) = ((t⁻¹ : ℂ) : OnePoint ℂ) := if_neg ht
theorem J_J (x : OnePoint ℂ) : J (J x) = x := by
  induction x using OnePoint.rec with
  | infty => rw [J_inf, J_zero]
  | coe t =>
    by_cases ht : t = 0
    · rw [ht, J_zero, J_inf]
    · rw [J_coe ht, J_coe (inv_ne_zero ht), inv_inv]
theorem J_cont : Continuous J := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', J_inf, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun t : ℂ => ((t⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
    refine h1.congr' ?_
    filter_upwards [Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ)))] with t ht
    exact (J_coe fun h => ht h).symm
  | coe t =>
    rw [OnePoint.continuousAt_coe]
    by_cases ht : t = 0
    · subst ht
      rw [continuousAt_iff_punctured_nhds]
      have h0 : (J ∘ (fun t : ℂ => (t : OnePoint ℂ))) 0 = OnePoint.infty := J_zero
      rw [h0]
      have h1 : Tendsto (fun t : ℂ => ((t⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
        have h2 : Tendsto (fun t : ℂ => (t : OnePoint ℂ)) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
          rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
          exact OnePoint.tendsto_coe_infty
        exact h2.comp tendsto_inv₀_nhdsNE_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (J_coe ht).symm
    · have h1 : ContinuousAt (fun t : ℂ => ((t⁻¹ : ℂ) : OnePoint ℂ)) t := OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ ht)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      exact (J_coe hs).symm
def JH : OnePoint ℂ ≃ₜ OnePoint ℂ := ⟨⟨J, J, J_J, J_J⟩, J_cont, J_cont⟩

theorem uu_inv (t : ℂ) : uu t⁻¹ = uu t := by
  by_cases ht : t = 0
  · rw [ht, inv_zero]
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have e : t⁻¹ = (((‖t‖ ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) t := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mul_comm]
  rw [e, uu_smul (by positivity)]
  unfold uu; rw [← map_pow, Complex.conj_re, Complex.norm_conj]
theorem Mm_inv (t : ℂ) : Mm t⁻¹ = Mm t := congrArg R (uu_inv t)

/-! ### the eight regions -/
local notation "co" => (fun t : ℂ => (t : OnePoint ℂ))

/-- the regions: `none` is the region at `0` or at `∞`, `some k` is the inner or the outer region of the sector `k` -/
def Dd : Bool × Option (Fin 3) → Set (OnePoint ℂ)
  | (false, none) => co '' D0
  | (true, none) => J ⁻¹' (co '' D0)
  | (false, some k) => co '' Ri k
  | (true, some k) => co '' Ro k

theorem mem_co {S : Set ℂ} {t : ℂ} : (t : OnePoint ℂ) ∈ co '' S ↔ t ∈ S := OnePoint.coe_injective.mem_set_image
theorem inf_co {S : Set ℂ} : OnePoint.infty ∉ co '' S := by rintro ⟨t, -, h⟩; exact OnePoint.coe_ne_infty t h
theorem zero_D0 : (0 : ℂ) ∈ D0 := by change ‖(0 : ℂ)‖ * _ < 1; rw [norm_zero, zero_mul]; exact one_pos
theorem mem_Dw {t : ℂ} : (t : OnePoint ℂ) ∈ J ⁻¹' (co '' D0) ↔ Mm t < ‖t‖ := by
  rw [mem_preimage]
  by_cases ht : t = 0
  · rw [ht, J_zero, norm_zero]
    exact ⟨fun h => absurd h inf_co, fun h => absurd h (Mm_pos _).le.not_gt⟩
  · have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
    rw [J_coe ht, mem_co]
    change ‖t⁻¹‖ * Mm t⁻¹ < 1 ↔ _
    rw [Mm_inv, norm_inv, inv_mul_eq_div, div_lt_one h0]
theorem inf_mem {i : Bool × Option (Fin 3)} : OnePoint.infty ∈ Dd i ↔ i = (true, none) := by
  obtain ⟨b, o⟩ := i
  cases b <;> cases o
  · exact ⟨fun h => absurd h inf_co, fun h => by simp at h⟩
  · exact ⟨fun h => absurd h inf_co, fun h => by simp at h⟩
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    change J OnePoint.infty ∈ co '' D0
    rw [J_inf, mem_co]; exact zero_D0
  · exact ⟨fun h => absurd h inf_co, fun h => by simp at h⟩

theorem Dd_open (i : Bool × Option (Fin 3)) : IsOpen (Dd i) := by
  have ho : ∀ S : Set ℂ, IsOpen S → IsOpen (co '' S) := fun S h => OnePoint.isOpenEmbedding_coe.isOpenMap S h
  obtain ⟨b, o⟩ := i
  cases b <;> cases o
  exacts [ho _ D0_open, ho _ (Ri_open _), (ho _ D0_open).preimage J_cont, ho _ (Ro_open _)]

theorem coH (S : Set ℂ) : Nonempty (co '' S ≃ₜ S) := ⟨(OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage S).symm⟩
theorem Dd_disc (i : Bool × Option (Fin 3)) : Nonempty (Dd i ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨b, o⟩ := i
  cases b <;> cases o
  · obtain ⟨e⟩ := coH D0; exact ⟨e.trans D0H⟩
  · rename_i k; obtain ⟨e⟩ := coH (Ri k); exact ⟨e.trans ((RiH k).trans ((RoH k).trans squareH))⟩
  · obtain ⟨e⟩ := coH D0; exact ⟨(JH.sets (s := J ⁻¹' (co '' D0)) (t := co '' D0) rfl).trans (e.trans D0H)⟩
  · rename_i k; obtain ⟨e⟩ := coH (Ro k); exact ⟨e.trans ((RoH k).trans squareH)⟩

theorem Dd_uniq {i j : Bool × Option (Fin 3)} {x : OnePoint ℂ} (hi : x ∈ Dd i) (hj : x ∈ Dd j) : i = j := by
  induction x using OnePoint.rec with
  | infty => exact (inf_mem.1 hi).trans (inf_mem.1 hj).symm
  | coe t =>
    have hM := Mm_ge t
    have h0 := norm_nonneg t
    have key : ∀ i, (t : OnePoint ℂ) ∈ Dd i → (i = (false, none) ∧ ‖t‖ * Mm t < 1) ∨ (i = (true, none) ∧ Mm t < ‖t‖) ∨ (∃ k, i = (false, some k) ∧ t ∈ Sk k ∧ ‖t‖ < 1 ∧ 1 < ‖t‖ * Mm t) ∨ ∃ k, i = (true, some k) ∧ t ∈ Sk k ∧ 1 < ‖t‖ ∧ ‖t‖ < Mm t := by
      rintro ⟨b, o⟩ h
      cases b <;> cases o
      · exact Or.inl ⟨rfl, mem_co.1 h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl, mem_co.1 h⟩))
      · exact Or.inr (Or.inl ⟨rfl, mem_Dw.1 h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, mem_co.1 h⟩))
    rcases key i hi with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨k, rfl, a, b, c⟩ | ⟨k, rfl, a, b, c⟩ <;> rcases key j hj with ⟨rfl, a'⟩ | ⟨rfl, a'⟩ | ⟨k', rfl, a', b', c'⟩ | ⟨k', rfl, a', b', c'⟩
    · rfl
    · exfalso; nlinarith
    · exfalso; linarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · rw [Sk_disj a a']
    · exfalso; linarith
    · exfalso; nlinarith
    · exfalso; linarith
    · exfalso; linarith
    · rw [Sk_disj a a']

theorem Dd_cov : ⋃ i, Dd i = (co '' Gam)ᶜ := by
  ext x
  rw [mem_iUnion, mem_compl_iff]
  induction x using OnePoint.rec with
  | infty => exact ⟨fun _ => inf_co, fun _ => ⟨(true, none), inf_mem.2 rfl⟩⟩
  | coe t =>
    rw [mem_co]
    by_cases ht : t = 0
    · subst ht
      exact ⟨fun _ => zero_nGam, fun _ => ⟨(false, none), mem_co.2 zero_D0⟩⟩
    have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
    have hM := Mm_ge t
    have hinv : ‖t‖ = (Mm t)⁻¹ ↔ ‖t‖ * Mm t = 1 := ⟨fun h => by rw [h, inv_mul_cancel₀ (Mm_pos t).ne'], fun h => eq_inv_of_mul_eq_one_left h⟩
    rw [mem_Gam' ht, hinv, not_or, not_or]
    constructor
    · rintro ⟨⟨b, o⟩, h⟩
      cases b <;> cases o
      · have h : ‖t‖ * Mm t < 1 := mem_co.1 h
        exact ⟨fun h1 => by rw [h1] at h; linarith, fun h1 => by rw [h1] at h; nlinarith, h.ne⟩
      · obtain ⟨-, h1, h2⟩ := mem_co.1 h
        exact ⟨h1.ne, fun h3 => by linarith, h2.ne'⟩
      · have h : Mm t < ‖t‖ := mem_Dw.1 h
        exact ⟨fun h1 => by linarith, h.ne', fun h1 => by nlinarith⟩
      · obtain ⟨-, h1, h2⟩ := mem_co.1 h
        exact ⟨h1.ne', h2.ne, fun h3 => by nlinarith⟩
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne h1 with a | a
      · rcases lt_or_gt_of_ne h3 with b | b
        · exact ⟨(false, none), mem_co.2 b⟩
        · obtain ⟨k, hk⟩ := Sk_cov ht (fun h => by rw [h, mul_one] at b; linarith)
          exact ⟨(false, some k), mem_co.2 ⟨hk, a, b⟩⟩
      · rcases lt_or_gt_of_ne h2 with b | b
        · obtain ⟨k, hk⟩ := Sk_cov ht (fun h => by rw [h] at b; linarith)
          exact ⟨(true, some k), mem_co.2 ⟨hk, a, b⟩⟩
        · exact ⟨(true, none), mem_Dw.2 b⟩

/-! ### the zeros -/

theorem cube_uu {t : ℂ} {a : ℝ} (ha : 0 < a) (h : t ^ 3 = -(a : ℂ)) : ‖t‖ ^ 3 = a ∧ uu t = -1 := by
  have h1 : ‖t‖ ^ 3 = a := by rw [← norm_pow, h, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine ⟨h1, ?_⟩
  unfold uu
  rw [h1, h, Complex.neg_re, Complex.ofReal_re, neg_div, div_self ha.ne']
theorem two_le {r : ℝ} (hr : 0 < r) : 2 ≤ r + r⁻¹ := by
  have : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by field_simp; ring
  have := div_nonneg (sq_nonneg (r - 1)) hr.le
  linarith
theorem zero2 {t : ℂ} (h : t ^ 3 = -2) : 1 < ‖t‖ ∧ ‖t‖ < Mm t := by
  obtain ⟨h1, h2⟩ := cube_uu (a := 2) (by norm_num) (by rw [h]; norm_num)
  have h3 : 1 < ‖t‖ := by
    by_contra hn
    have := pow_le_one₀ (n := 3) (norm_nonneg t) (not_lt.1 hn); linarith
  refine ⟨h3, (lt_R (uu_le t) h3.le).2 ?_⟩
  have h4 := two_le (by linarith : 0 < ‖t‖)
  rw [h2]; unfold G; rw [inv_pow, h1]; norm_num; linarith
theorem zeroh {t : ℂ} (h : t ^ 3 = -(1 / 2)) : ‖t‖ < 1 ∧ 1 < ‖t‖ * Mm t := by
  obtain ⟨h1, h2⟩ := cube_uu (a := 1 / 2) (by norm_num) (by rw [h]; norm_num)
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 (by rintro rfl; norm_num at h)
  have h3 : ‖t‖ < 1 := by
    by_contra hn
    have := one_le_pow₀ (n := 3) (not_lt.1 hn); linarith
  refine ⟨h3, ?_⟩
  have h5 : ‖t‖⁻¹ < Mm t := (lt_R (uu_le t) ((one_le_inv₀ h0).2 h3.le)).2 (by
    have h4 := two_le h0
    rw [h2, G_inv]; unfold G; rw [inv_pow, h1]; norm_num; linarith)
  rwa [inv_lt_iff_one_lt_mul₀ h0, mul_comm] at h5
/-- a cube root in a sector is unique, and it exists for a negative number -/
theorem root_uniq {k : Fin 3} {t t' : ℂ} (h : t ∈ Sk k) (h' : t' ∈ Sk k) (e : t ^ 3 = t' ^ 3) : t = t' := by
  obtain ⟨r, hr, x, hx, rfl⟩ := h
  obtain ⟨r', hr', x', hx', rfl⟩ := h'
  have E3 : ∀ y, E y ^ 3 = E (3 * y) := fun y => by rw [E_cube]; unfold E; congr 2; refine congrArg Complex.ofReal ?_; ring
  rw [mul_pow, mul_pow, E3, E3, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at e
  obtain ⟨h1, n, hn⟩ := pol_inj (pow_pos hr 3) (pow_pos hr' 3) e
  have h2 : r = r' := (pow_left_inj₀ hr.le hr'.le (by norm_num)).1 h1
  have h3 : x - x' = n := by linarith
  have a : (n : ℝ) < 1 := by linarith [hx.2, hx'.1]
  have b : (-1 : ℝ) < n := by linarith [hx.1, hx'.2]
  have a : n < 1 := by exact_mod_cast a
  have b : -1 < n := by exact_mod_cast b
  have h4 : n = 0 := by omega
  rw [h4] at h3; push_cast at h3
  rw [h2, show x = x' by linarith]
theorem root_ex (k : Fin 3) {a : ℝ} (ha : 0 < a) : ∃ t ∈ Sk k, t ^ 3 = -(a : ℂ) := by
  have h1 : (a ^ (((3 : ℕ) : ℝ)⁻¹)) ^ 3 = a := Real.rpow_inv_natCast_pow ha.le (by norm_num)
  refine ⟨((a ^ (((3 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) * E ((k : ℕ) + 1 / 2), ⟨_, Real.rpow_pos_of_pos ha _, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  have h2 : Real.cos (2 * Real.pi * ((k : ℕ) + 1 / 2)) = -1 := by
    rw [cos_nat, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  have h3 : Real.sin (2 * Real.pi * ((k : ℕ) + 1 / 2)) = 0 := by
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * ((k : ℕ) + 1 / 2)); rw [h2] at this; nlinarith
  rw [mul_pow, ← Complex.ofReal_pow, h1, E_cube, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2, h3]; simp

theorem Dd_zero (i : Bool × Option (Fin 3)) : ∃! x, x ∈ Dd i ∧ x ∈ Zer := by
  -- the region of each zero
  have z0 : ((0 : ℂ) : OnePoint ℂ) ∈ Dd (false, none) := mem_co.2 zero_D0
  have z2 : ∀ {t : ℂ} {k : Fin 3}, t ∈ Sk k → t ^ 3 = -2 → (t : OnePoint ℂ) ∈ Dd (true, some k) := fun hk h => mem_co.2 ⟨hk, zero2 h⟩
  have zh : ∀ {t : ℂ} {k : Fin 3}, t ∈ Sk k → t ^ 3 = -(1 / 2) → (t : OnePoint ℂ) ∈ Dd (false, some k) := fun hk h => mem_co.2 ⟨hk, zeroh h⟩
  have c2 : ∀ {t : ℂ}, t ^ 3 = -2 → ∃ k, t ∈ Sk k := fun {t} h => Sk_cov (by rintro rfl; norm_num at h) (by have := zero2 h; intro h1; rw [h1] at this; linarith)
  have ch : ∀ {t : ℂ}, t ^ 3 = -(1 / 2) → ∃ k, t ∈ Sk k := fun {t} h => Sk_cov (by rintro rfl; norm_num at h) (by have := zeroh h; intro h1; rw [h1] at this; linarith)
  -- which zeros are in the region `i`
  have cl : ∀ x, x ∈ Dd i → x ∈ Zer → (x = OnePoint.infty ∧ i = (true, none)) ∨ (x = ((0 : ℂ) : OnePoint ℂ) ∧ i = (false, none)) ∨
      (∃ (t : ℂ) (k : Fin 3), x = t ∧ t ∈ Sk k ∧ t ^ 3 = -2 ∧ i = (true, some k)) ∨ ∃ (t : ℂ) (k : Fin 3), x = t ∧ t ∈ Sk k ∧ t ^ 3 = -(1 / 2) ∧ i = (false, some k) := fun x hx hz => by
    induction x using OnePoint.rec with
    | infty => exact Or.inl ⟨rfl, inf_mem.1 hx⟩
    | coe t =>
      rcases mem_Zer.1 hz with h | h | h
      · subst h; exact Or.inr (Or.inl ⟨rfl, Dd_uniq hx z0⟩)
      · obtain ⟨k, hk⟩ := c2 h; exact Or.inr (Or.inr (Or.inl ⟨t, k, rfl, hk, h, Dd_uniq hx (z2 hk h)⟩))
      · obtain ⟨k, hk⟩ := ch h; exact Or.inr (Or.inr (Or.inr ⟨t, k, rfl, hk, h, Dd_uniq hx (zh hk h)⟩))
  have ex : ∃ x, x ∈ Dd i ∧ x ∈ Zer := by
    obtain ⟨b, o⟩ := i
    cases b <;> cases o
    · exact ⟨_, z0, mem_Zer.2 (Or.inl rfl)⟩
    · rename_i k
      obtain ⟨t, hk, h⟩ := root_ex k (a := 1 / 2) (by norm_num)
      have h : t ^ 3 = -(1 / 2) := by rw [h]; norm_num
      exact ⟨t, zh hk h, mem_Zer.2 (Or.inr (Or.inr h))⟩
    · exact ⟨_, inf_mem.2 rfl, mem_insert _ _⟩
    · rename_i k
      obtain ⟨t, hk, h⟩ := root_ex k (a := 2) (by norm_num)
      have h : t ^ 3 = -2 := by rw [h]; norm_num
      exact ⟨t, z2 hk h, mem_Zer.2 (Or.inr (Or.inl h))⟩
  obtain ⟨x, hx, hz⟩ := ex
  refine ⟨x, ⟨hx, hz⟩, fun y ⟨hy, hyz⟩ => ?_⟩
  rcases cl x hx hz with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨t, k, rfl, a, b, e⟩ | ⟨t, k, rfl, a, b, e⟩ <;> rcases cl y hy hyz with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨t', k', rfl, a', b', e'⟩ | ⟨t', k', rfl, a', b', e'⟩ <;>
    rw [e] at e' <;> first | rfl | (exfalso; simp at e'; done) | skip
  · obtain rfl : k = k' := by simpa using e'
    rw [root_uniq a' a (b'.trans b.symm)]
  · obtain rfl : k = k' := by simpa using e'
    rw [root_uniq a' a (b'.trans b.symm)]

/-- **the graph divides the sphere into 8 discs with one zero of `P` in each** -/
theorem discs : ∃ D : Fin 8 → Set (OnePoint ℂ), (∀ i, IsOpen (D i)) ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ ⋃ i, D i = ((fun t : ℂ => (t : OnePoint ℂ)) '' Gam)ᶜ ∧
    (∀ i, Nonempty (D i ≃ₜ Metric.ball (0 : ℂ) 1)) ∧ ∀ i, ∃! x, x ∈ D i ∧ x ∈ Zer := by
  let e : Fin 8 ≃ Bool × Option (Fin 3) := (Fintype.equivFinOfCardEq (by decide)).symm
  refine ⟨fun i => Dd (e i), fun i => Dd_open _, fun i j hij => disjoint_left.2 fun x hx hy => hij (e.injective (Dd_uniq hx hy)), ?_, fun i => Dd_disc _, fun i => Dd_zero _⟩
  rw [← Dd_cov]; exact e.surjective.iUnion_comp Dd
end MilnorFibres.RankTwoDiscs
end
#print axioms MilnorFibres.RankTwoDiscs.discs
