/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OmmNonneg

@[expose] public section

/-!
# Bounded coefficients near a mirror and solutions with windows

HAND PROOF. A window of a class of functions at a point is a sector `{a |ct| < Re(ct)}` in the variable `t` near the point, on which the germ extends to a bounded function.
(1) `four`, `sec_convex`: one of the numbers `1, -1, i, -i` turns a given `z ≠ 0` into a number with real part more than `|z|/2`, and a sector is convex by the triangle inequality. So four sectors cover `t ≠ 0`.
(2) `unitProof_BND`: let `k` be holomorphic off `t = 0` and locally a difference of germs of two classes that have windows. On a ball cut with a sector, which is convex, `k` is one difference `G₁ - G₂` by the identity theorem, so it is bounded there. The four sectors give that `k` is bounded near the point.
(3) `unitProof_PULL`: a class with windows, pulled back by a holomorphic map `x` with `t(x) = κ t`, `κ ≠ 0` at the point, and changed by a holomorphic summand, has windows. Near the point `κ` is almost constant, so a sector with half the opening goes into the given sector.
(4) `unitProof_WIN`: at a point on one mirror only the solutions have windows. The signs of the roots at a near point give a zone without mirrors that contains the part of the sector near the point. A germ of a solution extends to this zone, and the extension is Lipschitz on bounded parts, so it is bounded.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.style.show false

set_option linter.unusedDecidableInType false

open Topology Filter

namespace WINB

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

/-- the sector `Re (c t) > a |c t|`, `0 < a < 1`: its half angle is `arccos a < π/2`; so it is a convex window beside the mirror `t = 0` -/
def Sec {E : Type} (t : E → ℂ) (a : ℝ) (c : ℂ) : Set E := {u | a * ‖c * t u‖ < (c * t u).re}

/-- `S u g`: "`g` is a germ of the class `S` at `u`". **WINDOWS of the class `S` at `u₁`**: for each sector there is a neighbourhood `V` of `u₁` such that each germ of the class at a point of `V ∩ Sec` is the germ of a function that is holomorphic and bounded on `V ∩ Sec`. -/
def Wnd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : E → (E → ℂ) → Prop) (t : E → ℂ) (u₁ : E) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ c : ℂ, c ≠ 0 → ∃ V ∈ 𝓝 u₁, ∀ u₀ ∈ V ∩ Sec t a c, ∀ g, S u₀ g → ∃ G : E → ℂ, AnalyticOnNhd ℂ G (V ∩ Sec t a c) ∧ G =ᶠ[𝓝 u₀] g ∧ ∃ C : ℝ, ∀ u ∈ V ∩ Sec t a c, ‖G u‖ ≤ C

/-- **(1) SOLUTIONS HAVE WINDOWS.** At a point `z₁` of `V_ℂ` that is on the mirror of `α` and on no other mirror, the solutions of level `m` of `W` have windows. -/
def UNIT_WIN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (α : Lbl cs) (z₁ : B → ℂ), pr M α.1 z₁ = 0 → (∀ b : Lbl cs, pr M b.1 z₁ = 0 → b.1 = α.1 ∨ b.1 = -α.1) → Wnd (fun z f => IsSolm cs χ m f z) (fun z => pr M α.1 z) z₁

/-- **(2) PULL BACK.** `x` holomorphic near `u₁`, `t₂(x(u)) = κ(u) t(u)` with `κ` continuous at `u₁`, `κ(u₁) ≠ 0` (the mirror goes to the mirror), `b` holomorphic near `u₁`. If near `u₁` each germ of the class `S'` at `u` is `F ∘ x + b`, `F` a germ of the class `S` at `x(u)`, and `S` has windows at `x(u₁)`, then `S'` has windows at `u₁`. -/
def UNIT_PULL : Prop :=
  ∀ (E E₂ : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] (S : E₂ → (E₂ → ℂ) → Prop) (S' : E → (E → ℂ) → Prop) (t : E → ℂ) (t₂ : E₂ → ℂ) (x : E → E₂) (κ b : E → ℂ) (u₁ : E),
    AnalyticAt ℂ x u₁ → AnalyticAt ℂ b u₁ → ContinuousAt κ u₁ → κ u₁ ≠ 0 → (∀ᶠ u in 𝓝 u₁, t₂ (x u) = κ u * t u) → (∀ᶠ u in 𝓝 u₁, ∀ g, S' u g → ∃ F, S (x u) F ∧ g =ᶠ[𝓝 u] fun u' => F (x u') + b u') →
    Wnd S t₂ (x u₁) → Wnd S' t u₁

/-- **(3) THE BOUND.** `t ≠ 0` a linear form, `t(u₁) = 0`; `S₁`, `S₂` two classes with windows at `u₁`. If `k` is ONE function, holomorphic at each point near `u₁` with `t ≠ 0`, and near each such point the difference of a germ of `S₁` and a germ of `S₂`, then `k` is bounded near `u₁`. -/
def UNIT_BND : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (S₁ S₂ : E → (E → ℂ) → Prop) (t : E →L[ℂ] ℂ) (u₁ : E) (k : E → ℂ), Wnd S₁ t u₁ → Wnd S₂ t u₁ →
    (∀ᶠ u in 𝓝 u₁, t u ≠ 0 → AnalyticAt ℂ k u ∧ ∃ g₁ g₂, S₁ u g₁ ∧ S₂ u g₂ ∧ k =ᶠ[𝓝 u] fun u' => g₁ u' - g₂ u') → ∃ C : ℝ, ∀ᶠ u in 𝓝 u₁, t u ≠ 0 → ‖k u‖ ≤ C

end WINB

namespace WINB

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLBOUND (Zn)

/-- one of the four directions `1, -1, i, -i` is within 45 degrees -/
theorem four {z : ℂ} (hz : z ≠ 0) : ∃ c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ), 1 / 2 * ‖c * z‖ < (c * z).re := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  by_contra hcon
  push Not at hcon
  have a1 := hcon 1 (by simp)
  have a2 := hcon (-1) (by simp)
  have a3 := hcon Complex.I (by simp)
  have a4 := hcon (-Complex.I) (by simp)
  simp at a1 a2 a3 a4
  have b1 : z.re ^ 2 ≤ (‖z‖ / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have b2 : z.im ^ 2 ≤ (‖z‖ / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  nlinarith

theorem sec_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : E →L[ℂ] ℂ) {a : ℝ} (ha : 0 ≤ a) (c : ℂ) : Convex ℝ (Sec t a c) := by
  intro x hx y hy p q hp hq hpq
  have hx : a * ‖c * t x‖ < (c * t x).re := hx
  have hy : a * ‖c * t y‖ < (c * t y).re := hy
  show a * ‖c * t (p • x + q • y)‖ < (c * t (p • x + q • y)).re
  have e : c * t (p • x + q • y) = (p : ℂ) * (c * t x) + (q : ℂ) * (c * t y) := by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h1 : ‖(p : ℂ) * (c * t x) + (q : ℂ) * (c * t y)‖ ≤ p * ‖c * t x‖ + q * ‖c * t y‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul (p : ℂ), norm_mul (q : ℂ), Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  rcases hp.eq_or_lt with h | h
  · subst h
    have : q = 1 := by linarith
    subst this; linarith
  · have h3 := mul_lt_mul_of_pos_left hx h
    have h4 := mul_le_mul_of_nonneg_left hy.le hq
    linarith

theorem unitProof_BND : UNIT_BND := by
  intro E _ _ S₁ S₂ t u₁ k h1 h2 hk
  have key : ∀ c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ), ∃ C : ℝ, ∀ᶠ u in 𝓝 u₁, u ∈ Sec t (1 / 2) c → ‖k u‖ ≤ C := fun c hc => by
    have hc0 : c ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨V₁, hV₁, w1⟩ := h1 (1 / 2) (by norm_num) (by norm_num) c hc0
    obtain ⟨V₂, hV₂, w2⟩ := h2 (1 / 2) (by norm_num) (by norm_num) c hc0
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hk (Filter.inter_mem hV₁ hV₂))
    by_cases hne : (Metric.ball u₁ r ∩ Sec t (1 / 2) c).Nonempty
    · obtain ⟨u₀, hu0, hs0⟩ := hne
      have ht : ∀ u ∈ Sec t (1 / 2) c, t u ≠ 0 := fun u hu h => by
        have hu : 1 / 2 * ‖c * t u‖ < (c * t u).re := hu
        rw [h] at hu; simp at hu
      obtain ⟨p1, p2, p3⟩ := hB hu0
      obtain ⟨-, g₁, g₂, s1, s2, hkg⟩ := p1 (ht _ hs0)
      obtain ⟨G₁, a1, b1, C₁, c1⟩ := w1 u₀ ⟨p2, hs0⟩ g₁ s1
      obtain ⟨G₂, a2, b2, C₂, c2⟩ := w2 u₀ ⟨p3, hs0⟩ g₂ s2
      have hsub : Metric.ball u₁ r ∩ Sec t (1 / 2) c ⊆ V₁ ∩ Sec t (1 / 2) c := fun u hu => ⟨(hB hu.1).2.1, hu.2⟩
      have hsub' : Metric.ball u₁ r ∩ Sec t (1 / 2) c ⊆ V₂ ∩ Sec t (1 / 2) c := fun u hu => ⟨(hB hu.1).2.2, hu.2⟩
      have hEq : Set.EqOn k (fun u => G₁ u - G₂ u) (Metric.ball u₁ r ∩ Sec t (1 / 2) c) :=
        AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun u hu => ((hB hu.1).1 (ht u hu.2)).1) (fun u hu => (a1 u (hsub hu)).sub (a2 u (hsub' hu)))
          ((convex_ball u₁ r).inter (sec_convex t (by norm_num) c)).isPreconnected ⟨hu0, hs0⟩ (by
            filter_upwards [hkg, b1, b2] with u e1 e2 e3
            rw [e1, e2, e3])
      refine ⟨C₁ + C₂, ?_⟩
      filter_upwards [Metric.ball_mem_nhds u₁ hr] with u hu hs
      rw [hEq ⟨hu, hs⟩]
      exact (norm_sub_le _ _).trans (add_le_add (c1 u (hsub ⟨hu, hs⟩)) (c2 u (hsub' ⟨hu, hs⟩)))
    · refine ⟨0, ?_⟩
      filter_upwards [Metric.ball_mem_nhds u₁ hr] with u hu hs
      exact absurd ⟨u, hu, hs⟩ hne
  choose! C hC using key
  refine ⟨∑ c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ), |C c|, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 hC] with u hu ht
  obtain ⟨c, hc, hs⟩ := four ht
  exact (hu c hc hs).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun c => |C c|) (fun c _ => abs_nonneg _) hc))

theorem unitProof_PULL : UNIT_PULL := by
  intro E E₂ _ _ _ _ _ S S' t t₂ x κ b u₁ hx hb hκ hκ0 ht hS hW a ha ha1 c hc
  obtain ⟨V₂, hV₂, w⟩ := hW (a / 2) (by linarith) (by linarith) (c / κ u₁) (div_ne_zero hc hκ0)
  have hκ' : ∀ᶠ u in 𝓝 u₁, ‖κ u / κ u₁ - 1‖ < a / 4 := by
    have h1 : ContinuousAt (fun u => ‖κ u / κ u₁ - 1‖) u₁ := ((hκ.div_const _).sub continuousAt_const).norm
    exact h1.eventually (gt_mem_nhds (by show ‖κ u₁ / κ u₁ - 1‖ < a / 4; rw [div_self hκ0, sub_self, norm_zero]; linarith))
  have hbb : ∀ᶠ u in 𝓝 u₁, ‖b u‖ < ‖b u₁‖ + 1 := hb.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨_, hx.eventually_analyticAt.and (hb.eventually_analyticAt.and (hκ'.and (hbb.and (ht.and (hS.and (hx.continuousAt.eventually hV₂)))))), fun u₀ hu₀ g hg => ?_⟩
  have hmap : ∀ u, ‖κ u / κ u₁ - 1‖ < a / 4 → t₂ (x u) = κ u * t u → u ∈ Sec t a c → x u ∈ Sec t₂ (a / 2) (c / κ u₁) := fun u h1 h2 h3 => by
    have h3 : a * ‖c * t u‖ < (c * t u).re := h3
    show a / 2 * ‖c / κ u₁ * t₂ (x u)‖ < (c / κ u₁ * t₂ (x u)).re
    have e : c / κ u₁ * t₂ (x u) = c * t u + (κ u / κ u₁ - 1) * (c * t u) := by rw [h2]; field_simp; ring
    have h4 : ‖(κ u / κ u₁ - 1) * (c * t u)‖ ≤ a / 4 * ‖c * t u‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
    have h5 := (abs_le.1 (Complex.abs_re_le_norm ((κ u / κ u₁ - 1) * (c * t u)))).1
    have h6 := norm_add_le (c * t u) ((κ u / κ u₁ - 1) * (c * t u))
    rw [e, Complex.add_re]
    have h7 : a / 2 * ‖c * t u + (κ u / κ u₁ - 1) * (c * t u)‖ ≤ a / 2 * (‖c * t u‖ + a / 4 * ‖c * t u‖) := mul_le_mul_of_nonneg_left (h6.trans (by linarith)) (by linarith)
    have h8 : a / 2 * (a / 4 * ‖c * t u‖) ≤ a / 4 * ‖c * t u‖ := by
      have := mul_nonneg (by positivity : 0 ≤ a / 4) (norm_nonneg (c * t u))
      nlinarith
    nlinarith
  obtain ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, hs⟩ := hu₀
  obtain ⟨F, hF, hgF⟩ := q6 g hg
  obtain ⟨G, j1, j2, C, j3⟩ := w (x u₀) ⟨q7, hmap u₀ q3 q5 hs⟩ F hF
  refine ⟨fun u => G (x u) + b u, ?_, ?_, C + (‖b u₁‖ + 1), ?_⟩
  · rintro u ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, hs⟩
    exact (AnalyticAt.comp (g := G) (f := x) (j1 (x u) ⟨q7, hmap u q3 q5 hs⟩) q1).add q2
  · filter_upwards [hgF, q1.continuousAt.eventually j2] with u e1 e2
    rw [e1, e2]
  · rintro u ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, hs⟩
    exact (norm_add_le _ _).trans (add_le_add (j3 _ ⟨q7, hmap u q3 q5 hs⟩) q4.le)

theorem unitProof_WIN : UNIT_WIN := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm α z₁ hα h1 a ha ha1 c hc
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  set e : ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) * c with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hcn.ne']
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he1]; exact one_ne_zero)
  let P : Set (B →₀ ℝ) := {b | b ∈ roots cs ∧ (b = α.1 ∨ 0 < (e * pr M b z₁).re)}
  let Q : Set (B →₀ ℝ) := {b | b ∈ roots cs ∧ 0 < (e * pr M b z₁).im}
  have hlb : ∀ b ∈ roots cs, ∃ u : Lbl cs, u.1 = b ∨ u.1 = -b := fun b hb => by
    rcases CLBOUND.PR_or cs hb with h | h
    · exact ⟨⟨b, (F16.CpfApi.mem_aPos cs b).2 (Or.inl ((show _ ∈ roots cs ∧ IsNonneg _ from by simpa [CLBOUND.PR] using h)))⟩, Or.inl rfl⟩
    · exact ⟨⟨-b, (F16.CpfApi.mem_aPos cs _).2 (Or.inl ((show _ ∈ roots cs ∧ IsNonneg _ from by simpa [CLBOUND.PR] using h)))⟩, Or.inr rfl⟩
  have hng : ∀ b ∈ roots cs, -b ∈ roots cs := fun b hb => CLBOUND.neg_root cs hb
  have hαr : α.1 ∈ roots cs := by
    rcases (F16.CpfApi.mem_aPos cs α.1).1 α.2 with h | ⟨i, hi⟩
    · exact h.1
    · rw [hi]; exact hng _ ⟨1, i, by rw [map_one]; rfl⟩
  have hcov : ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P ∨ b ∈ Q ∨ -b ∈ Q := fun b hb => by
    by_cases h0 : pr M b z₁ = 0
    · obtain ⟨u, hu⟩ := hlb b hb
      have h2 : pr M u.1 z₁ = 0 := by
        rcases hu with h | h
        · rw [h, h0]
        · rw [h, CLSOL.pr_neg, h0, neg_zero]
      have h3 : b = α.1 ∨ -b = α.1 := by
        rcases h1 u h2 with h4 | h4 <;> rcases hu with h5 | h5 <;> rw [h5] at h4
        · exact Or.inl h4
        · exact Or.inr h4
        · exact Or.inr (by rw [h4, neg_neg])
        · exact Or.inl (neg_injective h4)
      rcases h3 with h3 | h3
      · exact Or.inl ⟨hb, Or.inl h3⟩
      · exact Or.inr (Or.inl ⟨hng b hb, Or.inl h3⟩)
    · have h2 : e * pr M b z₁ ≠ 0 := mul_ne_zero he0 h0
      have h3 : e * pr M (-b) z₁ = -(e * pr M b z₁) := by rw [CLSOL.pr_neg, mul_neg]
      by_cases h4 : (e * pr M b z₁).re = 0
      · have h5 : (e * pr M b z₁).im ≠ 0 := fun h => h2 (Complex.ext h4 h)
        rcases lt_or_gt_of_ne h5 with h6 | h6
        · exact Or.inr (Or.inr (Or.inr ⟨hng b hb, by rw [h3, Complex.neg_im]; linarith⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hb, h6⟩))
      · rcases lt_or_gt_of_ne h4 with h6 | h6
        · exact Or.inr (Or.inl ⟨hng b hb, Or.inr (by rw [h3, Complex.neg_re]; linarith)⟩)
        · exact Or.inl ⟨hb, Or.inr h6⟩
  obtain ⟨go, gc, gn, gb⟩ := (BOUNDM.unitProof_BOUNDM B W M cs hM χ m hm).2.1 e P Q he1 (fun b hb => hb.1) (fun b hb => hb.1) hcov
  have hV : ∀ᶠ z in 𝓝 z₁, ∀ b ∈ roots cs, (0 < (e * pr M b z₁).re → 0 < (e * pr M b z).re) ∧ (0 < (e * pr M b z₁).im → 0 < (e * pr M b z).im) := by
    refine (Filter.eventually_all_finite (F73.RootApi.roots_finite cs)).2 fun b _ => ?_
    have hct : Continuous fun z => e * pr M b z := continuous_const.mul (pr M b).continuous
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : 0 < (e * pr M b z₁).re
      · exact ((Complex.continuous_re.comp hct).continuousAt.eventually (lt_mem_nhds h)).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : 0 < (e * pr M b z₁).im
      · exact ((Complex.continuous_im.comp hct).continuousAt.eventually (lt_mem_nhds h)).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  refine ⟨_, hV.and (Metric.ball_mem_nhds z₁ one_pos), fun u₀ hu₀ g hg => ?_⟩
  have hin : ∀ z, (∀ b ∈ roots cs, (0 < (e * pr M b z₁).re → 0 < (e * pr M b z).re) ∧ (0 < (e * pr M b z₁).im → 0 < (e * pr M b z).im)) → z ∈ Sec (fun z => pr M α.1 z) a c → z ∈ Zn M e P Q := fun z h2 h3 => by
    refine ⟨fun b hb => ?_, fun b hb => (h2 b hb.1).2 hb.2⟩
    rcases hb.2 with h4 | h4
    · have h3 : a * ‖c * pr M α.1 z‖ < (c * pr M α.1 z).re := h3
      have h5 : 0 < (c * pr M α.1 z).re := lt_of_le_of_lt (by positivity) h3
      rw [h4, he, mul_assoc, Complex.re_ofReal_mul]; positivity
    · exact (h2 b hb.1).1 h4
  have hu0 := hin u₀ hu₀.1.1 hu₀.2
  obtain ⟨-, -, -, hS, -⟩ := (SOLM.unitProof_SOLM B W M cs hM χ).2 m (Zn M e P Q) go gc ⟨u₀, hu0⟩ gn
  obtain ⟨G, hG, hGg⟩ := (hS u₀ hu0).1.surjOn ⟨g, hg, rfl⟩
  have hball : ∀ z ∈ Metric.ball z₁ 1, z ∈ Metric.closedBall (0 : B → ℂ) (‖z₁‖ + 1) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have h2 := norm_le_norm_add_norm_sub' z z₁
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  obtain ⟨L, hL⟩ := (gb G hG.1).2.1 (‖z₁‖ + 1)
  refine ⟨G, fun z hz => (hG.1 z (hin z hz.1.1 hz.2)).1, Filter.Germ.coe_eq.1 hGg, ‖G u₀‖ + L * 2, ?_⟩
  rintro z ⟨⟨hz, hzb⟩, hzs⟩
  have h2 := hL.dist_le_mul z ⟨hin z hz hzs, hball z hzb⟩ u₀ ⟨hu0, hball u₀ hu₀.1.2⟩
  have h3 : dist z u₀ ≤ 2 := by
    have h4 := dist_triangle_right z u₀ z₁
    have h5 := Metric.mem_ball.1 hzb
    have h6 := Metric.mem_ball.1 hu₀.1.2
    linarith
  have h4 : (L : ℝ) * dist z u₀ ≤ L * 2 := mul_le_mul_of_nonneg_left h3 L.2
  rw [dist_eq_norm] at h2
  have h5 := norm_le_norm_add_norm_sub' (G z) (G u₀)
  linarith

end WINB
