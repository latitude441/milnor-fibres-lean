/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Disjoint arcs in the upper half plane do not cross, and lifts near a fibre of a homogeneous map

HAND PROOF. (1) `exists_log`: a continuous function without zeros on the square has a continuous logarithm. Contract the square to a point. By uniform
continuity the ratios of consecutive values are at distance less than 1 from 1, so the sum of their principal logarithms is a logarithm.

(2) `half`, `up`, `low`: on a connected set on which the values stay in a closed half plane, the imaginary part of the logarithm is the argument up to one
constant.

(3) `nocross`: let `p < a < q < c` be real, `γ` a curve in the upper half plane from `p` to `q` and `δ` one from `a` to `c`. If they do not meet, `γ(t) - δ(u)`
has a logarithm on the square by (1). Its imaginary part changes along the four sides by amounts that (2) computes, and their sum round the square is not 0.
That is a contradiction.

(4) `grow`: a homogeneous `Q` with the only zero 0 has `|Q(z)| ≥ c |z|^d`, by compactness of the sphere. `near` and `sep`: a point with value near `y` is near
the fibre, and the points of a finite fibre have disjoint balls.

(5) `pos_main`: turn a lift by `e^(-it/d)`. The value stays near `y` as the radius goes to 0, so the turned lift stays in the disjoint balls, and by
connectedness in the ball of one point `x` for all `t`. So the limit is `x`. `position` is the uniqueness of limits.

FIDELITY. Support file: it states no printed result of a paper.
-/

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace TRAP

open Set Filter Topology Complex

/-- `γ`, on `[0, 1]`, is an arc from the real point `p` to the real point `q`, and it is in the open upper half plane between the two ends -/
structure Arc (γ : ℝ → ℂ) (p q : ℝ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  src : γ 0 = p
  tgt : γ 1 = q
  im : ∀ t : ℝ, 0 < t → t < 1 → 0 < (γ t).im

/-- disjoint arcs with four different ends do not cross: the ends `p, q` do not separate the ends `a, c` -/
def NOCROSS : Prop := ∀ (γ δ : ℝ → ℂ) (p q a c : ℝ), Arc γ p q → Arc δ a c → (∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, γ t ≠ δ u) → ¬ (p < a ∧ a < q ∧ q < c)

/-- the hypotheses on the map: `Q` is continuous, homogeneous of degree `d`, zero only at `0`, with a finite fibre over `y` -/
structure Hom {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (Q : E → F) (d : ℕ) (y : F) : Prop where
  cont : Continuous Q
  hom : ∀ (c : ℂ) (x : E), Q (c • x) = c ^ d • Q x
  zero : ∀ x, Q x = 0 → x = 0
  fin : {x | Q x = y}.Finite

/-- **POSITION, the general form.** `L a t` is a continuous lift of the points `a e + e^(it) y`, `0 < a < a₀`, `t` in a connected set `J`. Then for `a → 0` the lift tends to `e^(it/d) x`, with one point `x` of the fibre over `y`, for each `t` in `J`. -/
def POSITION : Prop := ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (Q : E → F) (d : ℕ) (e y : F), 1 ≤ d → Hom Q d y →
  ∀ (J : Set ℝ) (a₀ : ℝ) (L : ℝ → ℝ → E), IsPreconnected J → J.Nonempty → 0 < a₀ → ContinuousOn (fun z : ℝ × ℝ => L z.1 z.2) (Ioo 0 a₀ ×ˢ J) →
    (∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, Q (L a t) = (a : ℂ) • e + exp (t * I) • y) →
    ∃! x, Q x = y ∧ ∀ t ∈ J, Tendsto (fun a => L a t) (𝓝[>] 0) (𝓝 (exp (t / d * I) • x))

/-- a continuous function without a zero on a compact convex set has a continuous logarithm -/
theorem exists_log {R : Set (ℝ × ℝ)} (hc : Convex ℝ R) (hk : IsCompact R) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ R) {h : ℝ × ℝ → ℂ} (hh : ContinuousOn h R) (h0 : ∀ x ∈ R, h x ≠ 0) :
    ∃ l : ℝ × ℝ → ℂ, ContinuousOn l R ∧ ∀ x ∈ R, exp (l x) = h x := by
  obtain ⟨m, hm, hm'⟩ := hk.exists_isMinOn ⟨x₀, hx₀⟩ hh.norm
  have hm0 : 0 < ‖h m‖ := norm_pos_iff.2 (h0 m hm)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hk.uniformContinuousOn_of_continuous hh) ‖h m‖ hm0
  obtain ⟨D, hD⟩ := hk.isBounded.subset_closedBall x₀
  obtain ⟨n, hn⟩ := exists_nat_gt (max D 0 / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hδ.le) hn
  set g : ℕ → ℝ × ℝ → ℝ × ℝ := fun k x => x₀ + ((k : ℝ) / n) • (x - x₀) with hg
  have gR : ∀ k ≤ n, ∀ x ∈ R, g k x ∈ R := fun k hk' x hx => by
    have h1 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hk')
    exact hc.add_smul_sub_mem hx₀ hx ⟨by positivity, h1⟩
  have gd : ∀ k, k < n → ∀ x ∈ R, ‖h (g (k + 1) x) / h (g k x) - 1‖ < 1 := fun k hk' x hx => by
    have a1 := gR (k + 1) hk' x hx
    have a2 := gR k hk'.le x hx
    have a3 : dist (g (k + 1) x) (g k x) < δ := by
      have : g (k + 1) x - g k x = (1 / (n : ℝ)) • (x - x₀) := by
        simp only [hg]; push_cast; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      have h2 : dist x x₀ ≤ max D 0 := le_trans (hD hx) (le_max_left _ _)
      calc 1 / (n : ℝ) * dist x x₀ ≤ 1 / (n : ℝ) * max D 0 := by gcongr
        _ < δ := by rw [div_lt_iff₀ hδ] at hn; rw [one_div, inv_mul_lt_iff₀ hn0]; exact hn
    have a4 := hu _ a1 _ a2 a3
    have a5 : ‖h m‖ ≤ ‖h (g k x)‖ := hm' a2
    have a6 : 0 < ‖h (g k x)‖ := lt_of_lt_of_le hm0 a5
    rw [div_sub_one (h0 _ a2), norm_div, div_lt_one a6]
    rw [dist_eq_norm] at a4
    linarith
  have gs : ∀ k, k < n → ∀ x ∈ R, h (g (k + 1) x) / h (g k x) ∈ slitPlane := fun k hk' x hx => by
    have := mem_slitPlane_of_norm_lt_one (gd k hk' x hx)
    rwa [add_sub_cancel] at this
  have gc : ∀ k ≤ n, ContinuousOn (fun x => h (g k x)) R := fun k hk' => hh.comp (by simp only [hg]; fun_prop) fun x hx => gR k hk' x hx
  refine ⟨fun x => log (h x₀) + ∑ k ∈ Finset.range n, log (h (g (k + 1) x) / h (g k x)), ?_, fun x hx => ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun k hk' => ?_)
    have hk' := Finset.mem_range.1 hk'
    exact ((gc (k + 1) hk').div (gc k hk'.le) fun x hx => h0 _ (gR k hk'.le x hx)).clog fun x hx => gs k hk' x hx
  · have key : ∀ j ≤ n, exp (log (h x₀) + ∑ k ∈ Finset.range j, log (h (g (k + 1) x) / h (g k x))) = h (g j x) := by
      intro j
      induction j with
      | zero => intro _; rw [Finset.range_zero, Finset.sum_empty, add_zero, exp_log (h0 _ hx₀)]; simp [hg]
      | succ j ih =>
        intro hj
        have a2 := h0 _ (gR j (by omega) x hx)
        rw [Finset.sum_range_succ, ← add_assoc, exp_add, ih (by omega), exp_log (slitPlane_ne_zero (gs j hj x hx)), mul_div_cancel₀ _ a2]
    have h3 := key n le_rfl
    dsimp only
    rw [h3]
    simp only [hg]
    rw [div_self hn0.ne', one_smul, add_sub_cancel]

/-- a continuous function with values in the multiples of `2π` is constant on a connected set -/
theorem const_int {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K) {f : X → ℝ} (hf : ContinuousOn f K) (h : ∀ x ∈ K, ∃ n : ℤ, f x = n) :
    ∀ x ∈ K, ∀ y ∈ K, f x = f y := by
  have key : ∀ x ∈ K, ∀ y ∈ K, f x ≤ f y := fun x hx y hy => by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := h x hx
    obtain ⟨k, hk⟩ := h y hy
    have h1 : k + 1 ≤ n := by rw [hn, hk] at hlt; exact_mod_cast hlt
    have h1' : (k : ℝ) + 1 ≤ n := by exact_mod_cast h1
    obtain ⟨z, hz, hz'⟩ := hK.intermediate_value hy hx hf (show (k : ℝ) + 1 / 2 ∈ Icc (f y) (f x) by rw [hn, hk]; constructor <;> linarith)
    obtain ⟨j, hj⟩ := h z hz
    rw [hj] at hz'
    have h2 : (2 : ℝ) * j = 2 * k + 1 := by linarith
    have h3 : (2 : ℤ) * j = 2 * k + 1 := by exact_mod_cast h2
    omega
  exact fun x hx y hy => le_antisymm (key x hx y hy) (key y hy x hx)

/-- in a half plane the imaginary part of a continuous logarithm is the principal argument, up to one constant -/
theorem half {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K) {l h : X → ℂ} (hl : ContinuousOn l K) (he : ∀ x ∈ K, exp (l x) = h x) (μ : ℝ)
    (hr : ∀ x ∈ K, 0 ≤ (h x * exp (-(μ * I))).re) : ∀ x ∈ K, ∀ y ∈ K, (l x).im - (l y).im = arg (h x * exp (-(μ * I))) - arg (h y * exp (-(μ * I))) := by
  have hh : ContinuousOn h K := (continuous_exp.comp_continuousOn hl).congr fun x hx => (he x hx).symm
  have hs : ∀ x ∈ K, h x * exp (-(μ * I)) ∈ slitPlane := fun x hx => by
    have h0 : h x * exp (-(μ * I)) ≠ 0 := mul_ne_zero (by rw [← he x hx]; exact exp_ne_zero _) (exp_ne_zero _)
    rw [mem_slitPlane_iff]
    by_contra hn
    push Not at hn
    exact h0 (Complex.ext (le_antisymm hn.1 (hr x hx)) hn.2)
  have hf : ContinuousOn (fun x => ((l x).im - μ - arg (h x * exp (-(μ * I)))) / (2 * Real.pi)) K := by
    refine ContinuousOn.div_const (((continuous_im.comp_continuousOn hl).sub continuousOn_const).sub ?_) _
    intro x hx
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => h x * exp (-(μ * I))) (continuousAt_arg (hs x hx)) ((hh x hx).mul continuousWithinAt_const)
  have h2 := const_int hK hf fun x hx => by
    have h3 : exp (l x - μ * I) = exp (log (h x * exp (-(μ * I)))) := by
      rw [exp_log (slitPlane_ne_zero (hs x hx)), sub_eq_add_neg, exp_add, he x hx]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
    refine ⟨n, ?_⟩
    have h4 := congrArg im hn
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, log_im, intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat] at h4
    rw [div_eq_iff (by positivity)]
    linarith
  intro x hx y hy
  have h3 := h2 x hx y hy
  have h4 : (2 * Real.pi) ≠ 0 := by positivity
  rw [div_left_inj' h4] at h3
  linarith

theorem rot_re (z : ℂ) (μ : ℝ) : (z * exp (-(μ * I))).re = ‖z‖ * Real.cos (arg z - μ) := by
  have h : z * exp (-(μ * I)) = ‖z‖ * exp ((arg z - μ : ℝ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
  rw [h, re_ofReal_mul, exp_ofReal_mul_I_re]

theorem rot_arg {z : ℂ} (hz : z ≠ 0) {μ : ℝ} (h1 : -Real.pi < arg z - μ) (h2 : arg z - μ ≤ Real.pi) : arg (z * exp (-(μ * I))) = arg z - μ := by
  have h : z * exp (-(μ * I)) = ‖z‖ * (cos ((arg z - μ : ℝ) : ℂ) + sin ((arg z - μ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← exp_add, show (arg z : ℂ) * I + -(μ * I) = ((arg z - μ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
  rw [h, arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hz) ⟨h1, h2⟩]

section Sides

variable {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K) {l h : X → ℂ} (hl : ContinuousOn l K) (he : ∀ x ∈ K, exp (l x) = h x)

include hK hl he in
/-- closed upper half plane -/
theorem up (hi : ∀ x ∈ K, 0 ≤ (h x).im) : ∀ x ∈ K, ∀ y ∈ K, (l x).im - (l y).im = arg (h x) - arg (h y) := by
  have h0 : ∀ x ∈ K, h x ≠ 0 := fun x hx => by rw [← he x hx]; exact exp_ne_zero _
  have ha : ∀ x ∈ K, 0 ≤ arg (h x) := fun x hx => arg_nonneg_iff.2 (hi x hx)
  have hp := Real.pi_pos
  have key : ∀ x ∈ K, arg (h x * exp (-((Real.pi / 2 : ℝ) * I))) = arg (h x) - Real.pi / 2 := fun x hx =>
    rot_arg (h0 x hx) (by linarith [ha x hx]) (by linarith [arg_le_pi (h x)])
  intro x hx y hy
  have := half hK hl he (Real.pi / 2) (fun z hz => by
    rw [rot_re, Real.cos_sub_pi_div_two]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (ha z hz) (arg_le_pi _))) x hx y hy
  rw [key x hx, key y hy] at this
  linarith

include hK hl he in
/-- closed lower half plane -/
theorem low (hi : ∀ x ∈ K, (h x).im ≤ 0) : ∀ x ∈ K, ∀ y ∈ K, (l x).im - (l y).im = arg (-h x) - arg (-h y) := by
  intro x hx y hy
  have := up (l := fun x => l x + Real.pi * I) (h := fun x => -h x) hK (hl.add continuousOn_const) (fun z hz => by rw [exp_add, he z hz, exp_pi_mul_I]; ring)
    (fun z hz => by rw [neg_im]; linarith [hi z hz]) x hx y hy
  simp only [add_im] at this
  linarith

end Sides

theorem arg_pos' {x y : ℝ} (h : y < x) : arg ((x : ℂ) - y) = 0 := by rw [← ofReal_sub]; exact arg_ofReal_of_nonneg (by linarith)

theorem arg_neg' {x y : ℝ} (h : x < y) : arg ((x : ℂ) - y) = Real.pi := by rw [← ofReal_sub]; exact arg_ofReal_of_neg (by linarith)

/-- the parts of the square -/
def Bx (t₀ t₁ u₀ u₁ ε τ : ℝ) : Set (ℝ × ℝ) := {z | (t₀ ≤ z.1 ∧ z.1 ≤ t₁) ∧ (u₀ ≤ z.2 ∧ z.2 ≤ u₁) ∧ ε ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ τ}

theorem bx_cv (t₀ t₁ u₀ u₁ ε τ : ℝ) : Convex ℝ (Bx t₀ t₁ u₀ u₁ ε τ) := by
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ ⟨x', y'⟩ ⟨⟨h1', h2'⟩, ⟨h3', h4'⟩, h5', h6'⟩ a b ha hb hab
  dsimp only at h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
  have key : ∀ c u v : ℝ, c ≤ u → c ≤ v → c ≤ a * u + b * v := fun c u v hu hv => by
    have h7 := mul_le_mul_of_nonneg_left hu ha
    have h8 := mul_le_mul_of_nonneg_left hv hb
    have h9 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have key' : ∀ c u v : ℝ, u ≤ c → v ≤ c → a * u + b * v ≤ c := fun c u v hu hv => by
    have := key (-c) (-u) (-v) (by linarith) (by linarith); linarith
  refine ⟨⟨key _ _ _ h1 h1', key' _ _ _ h2 h2'⟩, ⟨key _ _ _ h3 h3', key' _ _ _ h4 h4'⟩, ?_, ?_⟩
  · have := key _ _ _ h5 h5'; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  · have := key' _ _ _ h6 h6'; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith

theorem bx_pc (t₀ t₁ u₀ u₁ ε τ : ℝ) : IsPreconnected (Bx t₀ t₁ u₀ u₁ ε τ) := (bx_cv _ _ _ _ _ _).isPreconnected

theorem bx_cp (ε τ : ℝ) : IsCompact (Bx 0 1 0 1 ε τ) := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_ fun z hz => ⟨hz.1, hz.2.1⟩
  unfold Bx
  simp only [ofPred_and]
  refine ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_))) <;> fun_prop

theorem arc_im {γ : ℝ → ℂ} {p q : ℝ} (h : Arc γ p q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ (γ t).im := by
  rcases h0.lt_or_eq with h2 | rfl
  · rcases h1.lt_or_eq with h3 | rfl
    · exact (h.im t h2 h3).le
    · rw [h.tgt, ofReal_im]
  · rw [h.src, ofReal_im]

/-- disjoint arcs can meet only in their ends -/
theorem meet {γ δ : ℝ → ℂ} {p q a c : ℝ} (hγ : Arc γ p q) (hδ : Arc δ a c) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, γ t ≠ δ u) {t u : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (h : γ t = δ u) : (t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1) := by
  have e : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → (x = 0 ∨ x = 1) ∨ (0 < x ∧ x < 1) := fun x hx => by
    rcases hx.1.lt_or_eq with h1 | h1
    · rcases hx.2.lt_or_eq with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1.symm)
  have g0 : ∀ x : ℝ, x = 0 ∨ x = 1 → (γ x).im = 0 ∧ (δ x).im = 0 := by
    rintro x (rfl | rfl)
    · rw [hγ.src, hδ.src]; exact ⟨ofReal_im _, ofReal_im _⟩
    · rw [hγ.tgt, hδ.tgt]; exact ⟨ofReal_im _, ofReal_im _⟩
  rcases e t ht with h1 | h1 <;> rcases e u hu with h2 | h2
  · exact ⟨h1, h2⟩
  · have := hδ.im u h2.1 h2.2; rw [← h, (g0 t h1).1] at this; exact absurd this (lt_irrefl _)
  · have := hγ.im t h1.1 h1.2; rw [h, (g0 u h2).2] at this; exact absurd this (lt_irrefl _)
  · exact absurd h (hd t h1 u h2)

/-- the continuous logarithm of `γ t - δ u` on a part of the square, and its imaginary part on the four sides -/
theorem frame {γ δ : ℝ → ℂ} {p q a c ε τ : ℝ} (hγ : Arc γ p q) (hδ : Arc δ a c) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hτ : 1 ≤ τ) (h0 : ∀ z ∈ Bx 0 1 0 1 ε τ, γ z.1 ≠ δ z.2) :
    ∃ l : ℝ × ℝ → ℂ, ContinuousOn l (Bx 0 1 0 1 ε τ) ∧ (∀ z ∈ Bx 0 1 0 1 ε τ, exp (l z) = γ z.1 - δ z.2) ∧
      (∀ t t', ε ≤ t → t ≤ 1 → ε ≤ t' → t' ≤ 1 → (l (t, 0)).im - (l (t', 0)).im = arg (γ t - a) - arg (γ t' - a)) ∧
      (∀ u u', 0 ≤ u → u ≤ 1 → u ≤ τ - 1 → 0 ≤ u' → u' ≤ 1 → u' ≤ τ - 1 → (l (1, u)).im - (l (1, u')).im = arg (δ u - q) - arg (δ u' - q)) ∧
      (∀ u u', ε ≤ u → u ≤ 1 → ε ≤ u' → u' ≤ 1 → (l (0, u)).im - (l (0, u')).im = arg (δ u - p) - arg (δ u' - p)) ∧
      ∀ t t', 0 ≤ t → t ≤ 1 → t ≤ τ - 1 → 0 ≤ t' → t' ≤ 1 → t' ≤ τ - 1 → (l (t, 1)).im - (l (t', 1)).im = arg (γ t - c) - arg (γ t' - c) := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => γ z.1 - δ z.2) (Bx 0 1 0 1 ε τ) :=
    (hγ.cont.comp continuousOn_fst fun z (hz : z ∈ Bx 0 1 0 1 ε τ) => hz.1).sub (hδ.cont.comp continuousOn_snd fun z (hz : z ∈ Bx 0 1 0 1 ε τ) => hz.2.1)
  obtain ⟨l, hl, he⟩ := exists_log (bx_cv 0 1 0 1 ε τ) (bx_cp ε τ) (x₀ := (1, 0)) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, by simpa using hε', by simpa using hτ⟩ hc fun z hz => sub_ne_zero.2 (h0 z hz)
  refine ⟨l, hl, he, fun t t' h1 h2 h3 h4 => ?_, fun u u' h1 h2 h3 h4 h5 h6 => ?_, fun u u' h1 h2 h3 h4 => ?_, fun t t' h1 h2 h3 h4 h5 h6 => ?_⟩
  · have hs : Bx 0 1 0 0 ε τ ⊆ Bx 0 1 0 1 ε τ := fun z hz => ⟨hz.1, ⟨hz.2.1.1, hz.2.1.2.trans zero_le_one⟩, hz.2.2⟩
    have := up (bx_pc 0 1 0 0 ε τ) (hl.mono hs) (fun z hz => he z (hs hz)) (fun z hz => by
      have : z.2 = 0 := le_antisymm hz.2.1.2 hz.2.1.1
      rw [this, hδ.src, sub_im, ofReal_im, sub_zero]; exact arc_im hγ hz.1.1 hz.1.2)
      (t, 0) ⟨⟨hε.trans h1, h2⟩, ⟨le_rfl, le_rfl⟩, by simpa using h1, by simpa using h2.trans hτ⟩ (t', 0) ⟨⟨hε.trans h3, h4⟩, ⟨le_rfl, le_rfl⟩, by simpa using h3, by simpa using h4.trans hτ⟩
    simpa only [hδ.src] using this
  · have hs : Bx 1 1 0 1 ε τ ⊆ Bx 0 1 0 1 ε τ := fun z hz => ⟨⟨zero_le_one.trans hz.1.1, hz.1.2⟩, hz.2⟩
    have := low (bx_pc 1 1 0 1 ε τ) (hl.mono hs) (fun z hz => he z (hs hz)) (fun z hz => by
      have : z.1 = 1 := le_antisymm hz.1.2 hz.1.1
      rw [this, hγ.tgt, sub_im, ofReal_im, zero_sub]; linarith [arc_im hδ hz.2.1.1 hz.2.1.2])
      (1, u) ⟨⟨le_rfl, le_rfl⟩, ⟨h1, h2⟩, by dsimp only; linarith, by dsimp only; linarith⟩ (1, u') ⟨⟨le_rfl, le_rfl⟩, ⟨h4, h5⟩, by dsimp only; linarith, by dsimp only; linarith⟩
    simpa only [hγ.tgt, neg_sub] using this
  · have hs : Bx 0 0 0 1 ε τ ⊆ Bx 0 1 0 1 ε τ := fun z hz => ⟨⟨hz.1.1, hz.1.2.trans zero_le_one⟩, hz.2⟩
    have := low (bx_pc 0 0 0 1 ε τ) (hl.mono hs) (fun z hz => he z (hs hz)) (fun z hz => by
      have : z.1 = 0 := le_antisymm hz.1.2 hz.1.1
      rw [this, hγ.src, sub_im, ofReal_im, zero_sub]; linarith [arc_im hδ hz.2.1.1 hz.2.1.2])
      (0, u) ⟨⟨le_rfl, le_rfl⟩, ⟨hε.trans h1, h2⟩, by simpa using h1, by simpa using h2.trans hτ⟩ (0, u') ⟨⟨le_rfl, le_rfl⟩, ⟨hε.trans h3, h4⟩, by simpa using h3, by simpa using h4.trans hτ⟩
    simpa only [hγ.src, neg_sub] using this
  · have hs : Bx 0 1 1 1 ε τ ⊆ Bx 0 1 0 1 ε τ := fun z hz => ⟨hz.1, ⟨zero_le_one.trans hz.2.1.1, hz.2.1.2⟩, hz.2.2⟩
    have := up (bx_pc 0 1 1 1 ε τ) (hl.mono hs) (fun z hz => he z (hs hz)) (fun z hz => by
      have : z.2 = 1 := le_antisymm hz.2.1.2 hz.2.1.1
      rw [this, hδ.tgt, sub_im, ofReal_im, sub_zero]; exact arc_im hγ hz.1.1 hz.1.2)
      (t, 1) ⟨⟨h1, h2⟩, ⟨le_rfl, le_rfl⟩, by dsimp only; linarith, by dsimp only; linarith⟩ (t', 1) ⟨⟨h4, h5⟩, ⟨le_rfl, le_rfl⟩, by dsimp only; linarith, by dsimp only; linarith⟩
    simpa only [hδ.tgt] using this

theorem nocross : NOCROSS := by
  rintro γ δ p q a c hγ hδ hd ⟨h1, h2, h3⟩
  have hp := Real.pi_pos
  obtain ⟨l, -, -, k1, k2, k3, k4⟩ := frame hγ hδ (le_refl 0) zero_le_one one_le_two fun z hz h => by
    obtain ⟨h4 | h4, h5 | h5⟩ := meet hγ hδ hd hz.1 hz.2.1 h <;> rw [h4, h5] at h
    · rw [hγ.src, hδ.src, ofReal_inj] at h; linarith
    · rw [hγ.src, hδ.tgt, ofReal_inj] at h; linarith
    · rw [hγ.tgt, hδ.src, ofReal_inj] at h; linarith
    · rw [hγ.tgt, hδ.tgt, ofReal_inj] at h; linarith
  have e1 := k1 1 0 zero_le_one le_rfl le_rfl zero_le_one
  have e2 := k2 1 0 zero_le_one le_rfl (by norm_num) le_rfl zero_le_one (by norm_num)
  have e3 := k3 1 0 zero_le_one le_rfl le_rfl zero_le_one
  have e4 := k4 1 0 zero_le_one le_rfl (by norm_num) le_rfl zero_le_one (by norm_num)
  rw [hγ.src, hγ.tgt, arg_pos' h2, arg_neg' h1] at e1
  rw [hδ.src, hδ.tgt, arg_pos' h3, arg_neg' h2] at e2
  rw [hδ.src, hδ.tgt, arg_pos' h1, arg_pos' (by linarith)] at e3
  rw [hγ.src, hγ.tgt, arg_neg' h3, arg_neg' (by linarith)] at e4
  linarith

section Pos

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {Q : E → F} {d : ℕ} {y : F}

/-- `Q` grows like the power `d` -/
theorem grow (hd : 1 ≤ d) (H : Hom Q d y) : ∃ c > 0, ∀ z, c * ‖z‖ ^ d ≤ ‖Q z‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := by
      by_contra hz
      have : ((‖z‖⁻¹ : ℝ) : ℂ) • z ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
      rw [h] at this; exact this
    rw [hz, norm_zero, zero_pow (by omega), mul_zero]; exact norm_nonneg _
  · obtain ⟨u, hu, hu'⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h H.cont.norm.continuousOn
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu; exact zero_ne_one hu
    refine ⟨‖Q u‖, norm_pos_iff.2 fun h0 => hu0 (H.zero u h0), fun z => ?_⟩
    by_cases hz : z = 0
    · rw [hz, norm_zero, zero_pow (by omega), mul_zero]; exact norm_nonneg _
    have hz' := norm_ne_zero_iff.2 hz
    have h1 : ((‖z‖⁻¹ : ℝ) : ℂ) • z ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hz']
    have h2 : ‖Q u‖ ≤ ‖Q (((‖z‖⁻¹ : ℝ) : ℂ) • z)‖ := hu' h1
    rw [H.hom, norm_smul, norm_pow, norm_real, norm_inv, norm_norm, inv_pow] at h2
    have h3 : 0 < ‖z‖ ^ d := by positivity
    calc ‖Q u‖ * ‖z‖ ^ d ≤ ((‖z‖ ^ d)⁻¹ * ‖Q z‖) * ‖z‖ ^ d := by gcongr
      _ = ‖Q z‖ := by field_simp

/-- a point with a value near `y` is near the fibre over `y` -/
theorem near (hd : 1 ≤ d) (H : Hom Q d y) {r : ℝ} (hr : 0 < r) : ∃ η > 0, ∀ z, ‖Q z - y‖ < η → ∃ x, Q x = y ∧ ‖z - x‖ < r := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨c, hc, hc'⟩ := grow hd H
  set K : Set E := {z | ‖Q z - y‖ ≤ 1} ∩ ⋂ x ∈ {x | Q x = y}, {z | r ≤ ‖z - x‖} with hK
  have hcl : IsClosed K := by
    refine (isClosed_le (H.cont.sub continuous_const).norm continuous_const).inter (isClosed_biInter fun x _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hb : K ⊆ Metric.closedBall 0 (max 1 ((‖y‖ + 1) / c)) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h2 : ‖z‖ ≤ ‖z‖ ^ d := le_self_pow₀ h1.le (by omega)
      have h3 : ‖Q z‖ ≤ ‖y‖ + 1 := by
        have h4 : ‖Q z - y‖ ≤ 1 := hz.1
        calc ‖Q z‖ = ‖y + (Q z - y)‖ := by rw [add_sub_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)
      rw [le_div_iff₀ hc]
      have := hc' z
      nlinarith
  have hcp : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hcl hb
  have hout : ∀ z, ‖Q z - y‖ ≤ 1 → z ∉ K → ∃ x, Q x = y ∧ ‖z - x‖ < r := fun z h1 h2 => by
    by_contra h3
    push Not at h3
    exact h2 ⟨h1, mem_iInter₂.2 fun x hx => h3 x hx⟩
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun z hz => hout z hz.le (by rw [h]; exact notMem_empty z)⟩
  · obtain ⟨u, hu, hu'⟩ := hcp.exists_isMinOn h (H.cont.sub continuous_const).norm.continuousOn (f := fun z => ‖Q z - y‖)
    have h0 : 0 < ‖Q u - y‖ := by
      refine norm_pos_iff.2 fun h1 => ?_
      have h2 : r ≤ ‖u - u‖ := mem_iInter₂.1 hu.2 u (sub_eq_zero.1 h1)
      rw [sub_self, norm_zero] at h2; linarith
    refine ⟨min 1 ‖Q u - y‖, lt_min one_pos h0, fun z hz => hout z (hz.le.trans (min_le_left _ _)) fun h1 => ?_⟩
    have h2 : ‖Q u - y‖ ≤ ‖Q z - y‖ := hu' h1
    exact absurd (hz.trans_le (min_le_right _ _)) (not_lt.2 h2)

/-- the points of a finite set have a positive distance -/
theorem sep {S : Set E} (hS : S.Finite) : ∃ r > 0, ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → 2 * r ≤ ‖x - x'‖ := by
  classical
  rcases hS.toFinset.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx x' hx' hne => ?_⟩
    have : (x, x') ∈ hS.toFinset.offDiag := Finset.mem_offDiag.2 ⟨hS.mem_toFinset.2 hx, hS.mem_toFinset.2 hx', hne⟩
    rw [h] at this; exact absurd this (Finset.notMem_empty _)
  · obtain ⟨u, hu, hu'⟩ := hS.toFinset.offDiag.exists_min_image (fun u => ‖u.1 - u.2‖) h
    have h1 := (Finset.mem_offDiag.1 hu).2.2
    refine ⟨‖u.1 - u.2‖ / 2, half_pos (norm_pos_iff.2 (sub_ne_zero.2 h1)), fun x hx x' hx' hne => ?_⟩
    have := hu' (x, x') (Finset.mem_offDiag.2 ⟨hS.mem_toFinset.2 hx, hS.mem_toFinset.2 hx', hne⟩)
    dsimp only at this
    linarith

theorem pos_main (hd : 1 ≤ d) (H : Hom Q d y) {e : F} {J : Set ℝ} {a₀ : ℝ} {L : ℝ → ℝ → E} (hJ : IsPreconnected J) (hJ' : J.Nonempty) (ha₀ : 0 < a₀)
    (hL : ContinuousOn (fun z : ℝ × ℝ => L z.1 z.2) (Ioo 0 a₀ ×ˢ J)) (hQ : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, Q (L a t) = (a : ℂ) • e + exp (t * I) • y) :
    ∃ x, Q x = y ∧ ∀ t ∈ J, Tendsto (fun a => L a t) (𝓝[>] 0) (𝓝 (exp (t / d * I) • x)) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  set M : ℝ → ℝ → E := fun a t => exp (-(t / d * I)) • L a t with hM
  have hMc : ContinuousOn (fun z : ℝ × ℝ => M z.1 z.2) (Ioo 0 a₀ ×ˢ J) := ContinuousOn.smul (by fun_prop) hL
  have hMQ : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, ‖Q (M a t) - y‖ ≤ a * ‖e‖ := fun a ha t ht => by
    have h1 : exp (-(t / d * I)) ^ d = exp (-(t * I)) := by rw [← exp_nat_mul]; congr 1; field_simp
    have h2 : exp (-(t * I)) * exp (t * I) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have h3 : ‖exp (-(t * I))‖ = 1 := by rw [← neg_mul, ← ofReal_neg]; exact norm_exp_ofReal_mul_I _
    simp only [hM]
    rw [H.hom, hQ a ha t ht, h1, smul_add, smul_smul _ _ y, h2, one_smul, add_sub_cancel_right, norm_smul, h3, one_mul, norm_smul, norm_real, Real.norm_of_nonneg ha.1.le]
  obtain ⟨r₀, hr₀, hsep⟩ := sep H.fin
  have stay : ∀ r, 0 < r → r ≤ r₀ → ∃ a₁ > 0, a₁ ≤ a₀ ∧ ∃ x, Q x = y ∧ ∀ a ∈ Ioo 0 a₁, ∀ t ∈ J, ‖M a t - x‖ < r := fun r hr hr' => by
    obtain ⟨η, hη, hn⟩ := near hd H hr
    have he : 0 < ‖e‖ + 1 := by positivity
    set a₁ := min a₀ (η / (‖e‖ + 1)) with ha₁
    have ha1 : 0 < a₁ := lt_min ha₀ (div_pos hη he)
    have hsm : ∀ a ∈ Ioo 0 a₁, ∀ t ∈ J, ∃ x, Q x = y ∧ ‖M a t - x‖ < r := fun a ha t ht => by
      refine hn _ (lt_of_le_of_lt (hMQ a ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩ t ht) ?_)
      have h1 := ha.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ he] at h1
      nlinarith [ha.1]
    obtain ⟨t₀, ht₀⟩ := hJ'
    have hmid : a₁ / 2 ∈ Ioo 0 a₁ := ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, hx'⟩ := hsm _ hmid t₀ ht₀
    refine ⟨a₁, ha1, min_le_left _ _, x, hx, fun a ha t ht => ?_⟩
    have hK : IsPreconnected ((fun z : ℝ × ℝ => M z.1 z.2) '' (Ioo 0 a₁ ×ˢ J)) :=
      (isPreconnected_Ioo.prod hJ).image _ (hMc.mono (prod_mono (Ioo_subset_Ioo_right (min_le_left _ _)) subset_rfl))
    have h1 := hK.subset_left_of_subset_union (u := Metric.ball x r) (v := ⋃ x' ∈ {x' | Q x' = y ∧ x' ≠ x}, Metric.ball x' r) Metric.isOpen_ball
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball) (by
        rw [disjoint_iUnion₂_right]
        intro x' h2
        refine Metric.ball_disjoint_ball ?_
        have := hsep x hx x' h2.1 h2.2.symm
        rw [dist_eq_norm]; linarith) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨x', h3, h4⟩ := hsm z.1 hz.1 z.2 hz.2
        by_cases h5 : x' = x
        · left; rw [mem_ball_iff_norm, ← h5]; exact h4
        · right; exact mem_iUnion₂.2 ⟨x', ⟨h3, h5⟩, mem_ball_iff_norm.2 h4⟩)
      ⟨M (a₁ / 2) t₀, mem_image_of_mem (fun z : ℝ × ℝ => M z.1 z.2) (mk_mem_prod hmid ht₀), mem_ball_iff_norm.2 hx'⟩
    exact mem_ball_iff_norm.1 (h1 (mem_image_of_mem (fun z : ℝ × ℝ => M z.1 z.2) (mk_mem_prod ha ht)))
  obtain ⟨b₀, hb₀, -, x, hx, hxM⟩ := stay r₀ hr₀ le_rfl
  refine ⟨x, hx, fun t ht => ?_⟩
  have hlim : Tendsto (fun a => M a t) (𝓝[>] 0) (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨b₁, hb₁, -, x', hx'', hxM'⟩ := stay (min r r₀) (lt_min hr hr₀) (min_le_right _ _)
    have hxx : x' = x := by
      by_contra hne
      have hm : 0 < min b₀ b₁ := lt_min hb₀ hb₁
      have h1 := hxM (min b₀ b₁ / 2) ⟨by linarith, by linarith [min_le_left b₀ b₁]⟩ t ht
      have h2 := hxM' (min b₀ b₁ / 2) ⟨by linarith, by linarith [min_le_right b₀ b₁]⟩ t ht
      have h3 := hsep x' hx'' x hx hne
      have h4 : ‖x' - x‖ ≤ ‖M (min b₀ b₁ / 2) t - x‖ + ‖M (min b₀ b₁ / 2) t - x'‖ := by
        rw [show x' - x = (M (min b₀ b₁ / 2) t - x) - (M (min b₀ b₁ / 2) t - x') by abel]; exact norm_sub_le _ _
      linarith [min_le_right r r₀]
    filter_upwards [Ioo_mem_nhdsGT hb₁] with a ha
    rw [dist_eq_norm, ← hxx]
    exact (hxM' a ha t ht).trans_le (min_le_left _ _)
  have h1 := hlim.const_smul (exp (t / d * I))
  refine h1.congr fun a => ?_
  simp only [hM]
  rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

end Pos

theorem position : POSITION := by
  intro E F _ _ _ _ _ Q d e y hd H J a₀ L hJ hJ' ha₀ hL hQ
  obtain ⟨x, hx, hx'⟩ := pos_main hd H hJ hJ' ha₀ hL hQ
  refine ⟨x, ⟨hx, hx'⟩, fun x₁ ⟨_, h2⟩ => ?_⟩
  obtain ⟨t, ht⟩ := hJ'
  exact smul_right_injective E (exp_ne_zero (t / d * I)) (tendsto_nhds_unique (h2 t ht) (hx' t ht))

end TRAP
