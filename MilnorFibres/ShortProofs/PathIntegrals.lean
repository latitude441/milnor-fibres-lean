/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PowEqZeroIffOfPos

@[expose] public section

/-!
# Integrals of a square root along near paths

HAND PROOF

These are the steps on one function `φ` in the proof of Lemma 8.3. A path is continuous and piecewise continuously differentiable with a bounded derivative, it has no zero of `φ` in its interior, and it carries a continuous branch of `φ^(1/2)`.

**Statement** (`same_path`, `same_loop`). Let two paths go from one zero of the order `m ≥ 1` of `φ` to another one (or to the same one), be near each other in the middle, stay near the two ends in discs with no other zero, and carry branches that belong together at one point. Then the integrals of the branches along the
two paths are equal. The same holds for two near loops without zeros on which the branches are one-valued.

**Proof.** In the middle there is a disc around each point of the path without zeros of `φ`. On it the root has a branch `γ` with a primitive `Γ`. The difference of the integrals along the two paths `α, β` from `s₀` to `s` is the change of `Γ(α(s)) - Γ(β(s))`: in one disc this is clear, and on the intersection of two discs, which is convex, two branches
that agree at one point agree and their primitives differ by a constant. This is `propagate`.
Near a zero `c` let `φ(p) = (p - c)^m h(p)²`. The equation `(p - c) H' + (1 + m/2) H = h` has the holomorphic solution `H(p) = ∫_0^1 t^(m/2) h(c + t(p - c)) dt`, and `γ (p - c) H/h` is a primitive of each branch `γ`. So the integral of the branch `a` along a path from `c` to `α(s₀)` is `a(s₀) (α(s₀) - c) (H/h)(α(s₀))`. So also here the difference of the two
integrals is the difference of a primitive at the two points. The three parts give the difference `0`.

FIDELITY STATEMENT

A support file of Lemma 8.3. Its theorems are steps of the proof; the paper does not state them alone.
AI reader verdict: none, because no numbered statement of the paper is here.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.PathIntegrals
open Complex Set MeasureTheory Filter Topology Metric
open PLZ1 (IsPath val)

/-! ## Branches of the square root and their primitives -/

/-- `γ` is a branch of the square root of `φ` on the open convex set `V` without zeros of `φ`, and `Γ` is a primitive of `γ` -/
structure Br (φ : ℂ → ℂ) (V : Set ℂ) (γ Γ : ℂ → ℂ) : Prop where
  op : IsOpen V
  cx : Convex ℝ V
  sq : ∀ p ∈ V, γ p ^ 2 = φ p
  nz : ∀ p ∈ V, φ p ≠ 0
  cont : ContinuousOn γ V
  prim : ∀ p ∈ V, HasDerivAt Γ (γ p) p

variable {φ : ℂ → ℂ} {Pole : Set ℂ}

theorem Br.ne {V : Set ℂ} {γ Γ : ℂ → ℂ} (B : Br φ V γ Γ) {p : ℂ} (hp : p ∈ V) : γ p ≠ 0 := fun h => B.nz p hp (by rw [← B.sq p hp, h]; simp)

theorem Br.mono {V V' : Set ℂ} {γ Γ : ℂ → ℂ} (B : Br φ V γ Γ) (h : V' ⊆ V) (ho : IsOpen V') (hc : Convex ℝ V') : Br φ V' γ Γ :=
  ⟨ho, hc, fun p hp => B.sq p (h hp), fun p hp => B.nz p (h hp), B.cont.mono h, fun p hp => B.prim p (h hp)⟩

theorem Br.diff {V : Set ℂ} {γ Γ : ℂ → ℂ} (B : Br φ V γ Γ) : DifferentiableOn ℂ γ V := by
  have h1 : DifferentiableOn ℂ Γ V := fun p hp => (B.prim p hp).differentiableAt.differentiableWithinAt
  exact (h1.deriv B.op).congr fun p hp => (B.prim p hp).deriv.symm

/-- a holomorphic function without zeros on a disc has a holomorphic square root -/
theorem exists_root {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r)) (h0 : ∀ p ∈ ball c r, f p ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ ∀ p ∈ ball c r, h p ^ 2 = f p := by
  have hd : DifferentiableOn ℂ (fun p => deriv f p / f p) (ball c r) := (hf.deriv isOpen_ball).div hf h0
  obtain ⟨L, hL⟩ := hd.isExactOn_ball
  obtain ⟨e, he⟩ := IsSquare.exists_sq (f c) (IsAlgClosed.isSquare _)
  have hc := mem_ball_self (x := c) hr
  have hh : ∀ p ∈ ball c r, HasDerivAt (fun p => e * Complex.exp ((L p - L c) / 2)) (e * (Complex.exp ((L p - L c) / 2) * (deriv f p / f p / 2))) p := fun p hp =>
    ((((hL p hp).sub_const (L c)).div_const 2).cexp).const_mul e
  refine ⟨_, fun p hp => (hh p hp).differentiableAt.differentiableWithinAt, ?_⟩
  have hfd : ∀ p ∈ ball c r, HasDerivAt f (deriv f p) p := fun p hp => (hf.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
  have hq : ∀ p ∈ ball c r, HasDerivAt (fun p => (e * Complex.exp ((L p - L c) / 2)) ^ 2 / f p) 0 p := fun p hp => by
    have h1 := ((hh p hp).pow 2).div (hfd p hp) (h0 p hp)
    convert h1 using 1
    have := h0 p hp
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  intro p hp
  have h2 : (e * Complex.exp ((L p - L c) / 2)) ^ 2 / f p = (e * Complex.exp ((L c - L c) / 2)) ^ 2 / f c :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected (fun p hp => (hq p hp).differentiableAt.differentiableWithinAt) (fun p hp => (hq p hp).deriv) hp hc
  rw [sub_self, zero_div, Complex.exp_zero, mul_one, ← he, div_self (h0 c hc), div_eq_one_iff_eq (h0 p hp)] at h2
  exact h2

/-- a branch with a given value at one point -/
theorem exists_br {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ φ (ball c r)) (h0 : ∀ p ∈ ball c r, φ p ≠ 0) {q e : ℂ} (hq : q ∈ ball c r) (he : e ^ 2 = φ q) :
    ∃ γ Γ, Br φ (ball c r) γ Γ ∧ γ q = e := by
  have hr : 0 < r := dist_nonneg.trans_lt hq
  obtain ⟨h, h1, h2⟩ := exists_root hr hf h0
  obtain ⟨H, hH⟩ := h1.isExactOn_ball
  have h3 : h q ^ 2 = e ^ 2 := by rw [h2 q hq, he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
  · exact ⟨h, H, ⟨isOpen_ball, convex_ball c r, h2, h0, h1.continuousOn, hH⟩, h4⟩
  · exact ⟨fun p => - h p, fun p => - H p, ⟨isOpen_ball, convex_ball c r, fun p hp => by rw [neg_sq, h2 p hp], h0, h1.continuousOn.neg, fun p hp => (hH p hp).neg⟩, by show -h q = e; rw [h4, neg_neg]⟩

/-- two branches that agree at one common point agree, and their primitives have the same differences -/
theorem Br.unique {V V' : Set ℂ} {γ Γ γ' Γ' : ℂ → ℂ} (B : Br φ V γ Γ) (B' : Br φ V' γ' Γ') {u v : ℂ} (hu : u ∈ V) (hu' : u ∈ V') (hv : v ∈ V) (hv' : v ∈ V') (h : γ u = γ' u) :
    γ v = γ' v ∧ Γ u - Γ v = Γ' u - Γ' v := by
  have hc : IsPreconnected (V ∩ V') := (B.cx.inter B'.cx).isPreconnected
  have e : EqOn γ γ' (V ∩ V') := hc.eq_of_sq_eq (B.cont.mono inter_subset_left) (B'.cont.mono inter_subset_right)
    (fun p hp => by simp only [Pi.pow_apply]; rw [B.sq p hp.1, B'.sq p hp.2]) (fun {p} hp => B'.ne hp.2) ⟨hu, hu'⟩ h
  refine ⟨e ⟨hv, hv'⟩, ?_⟩
  have hd : ∀ p ∈ V ∩ V', HasDerivAt (fun p => Γ p - Γ' p) 0 p := fun p hp => by
    have := (B.prim p hp.1).sub (B'.prim p hp.2)
    rwa [e hp, sub_self] at this
  have h2 : Γ u - Γ' u = Γ v - Γ' v :=
    (B.op.inter B'.op).is_const_of_deriv_eq_zero hc (fun p hp => (hd p hp).differentiableAt.differentiableWithinAt) (fun p hp => (hd p hp).deriv) ⟨hu, hu'⟩ ⟨hv, hv'⟩
  linear_combination h2

/-! ## Paths -/

theorem sub_path {α a : ℝ → ℂ} {s t s' t' : ℝ} (h : IsPath φ Pole α a s t) (h1 : s ≤ s') (h2 : s' ≤ t') (h3 : t' ≤ t) : IsPath φ Pole α a s' t' := by
  have i1 : Icc s' t' ⊆ Icc s t := Icc_subset_Icc h1 h3
  have i2 : Ioo s' t' ⊆ Ioo s t := Ioo_subset_Ioo h1 h3
  obtain ⟨F, C, hF⟩ := h.pw
  exact ⟨h2, h.cont.mono i1, ⟨F, C, fun τ hτ => hF τ (i2 hτ)⟩, h.gcont.mono i1, fun τ hτ => h.root τ (i1 hτ), fun τ hτ => h.pole τ (i1 hτ), fun τ hτ => h.free τ (i2 hτ)⟩

theorem val_add {α a : ℝ → ℂ} {s t u : ℝ} (h : IsPath φ Pole α a s u) (h1 : s ≤ t) (h2 : t ≤ u) : val α a s u = val α a s t + val α a t u :=
  (intervalIntegral.integral_add_adjacent_intervals (sub_path h le_rfl h1 h2).integrable (sub_path h h1 h2 le_rfl).integrable).symm

/-- the integral along a path from a function with the right derivative -/
theorem ftc {α a f : ℝ → ℂ} {s t : ℝ} (h : IsPath φ Pole α a s t) (hf : ContinuousOn f (Icc s t))
    (hd : ∀ τ ∈ Ioo s t, ∀ α' : ℂ, HasDerivAt α α' τ → HasDerivAt f (a τ * α') τ) : val α a s t = f t - f s := by
  obtain ⟨F, C, hF⟩ := h.pw
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f _ h.le F.countable_toSet hf (fun τ hτ => ?_) h.integrable
  exact hd τ hτ.1 _ ((hF τ hτ.1 hτ.2).1.differentiableAt one_ne_zero).hasDerivAt

/-- the integral along a path in the domain of a branch -/
theorem Br.along {V : Set ℂ} {γ Γ : ℂ → ℂ} (B : Br φ V γ Γ) {α a : ℝ → ℂ} {s t : ℝ} (h : IsPath φ Pole α a s t) (hV : ∀ τ ∈ Icc s t, α τ ∈ V) (hs : γ (α s) = a s) :
    γ (α t) = a t ∧ val α a s t = Γ (α t) - Γ (α s) := by
  have hst := h.le
  have e : EqOn (fun τ => γ (α τ)) a (Icc s t) := isPreconnected_Icc.eq_of_sq_eq (B.cont.comp h.cont hV) h.gcont
    (fun τ hτ => by simp only [Pi.pow_apply]; rw [B.sq _ (hV τ hτ), h.root τ hτ])
    (fun {τ} hτ h0 => B.nz _ (hV τ hτ) (by rw [← h.root τ hτ, h0]; simp)) (left_mem_Icc.2 hst) hs
  refine ⟨e (right_mem_Icc.2 hst), ftc (f := fun τ => Γ (α τ)) h ?_ fun τ hτ α' hα => ?_⟩
  · exact ContinuousOn.comp (t := V) (fun p hp => (B.prim p hp).continuousAt.continuousWithinAt) h.cont hV
  · have hI := Ioo_subset_Icc_self hτ
    have h1 := (B.prim _ (hV τ hI)).comp τ hα
    rwa [show γ (α τ) = a τ from e hI] at h1

/-- **the middle part**: along two near paths the difference of the integrals is the difference of the primitives at the two points -/
theorem propagate {α a β b δ : ℝ → ℂ} {s₀ s₁ ρ : ℝ} (h01 : s₀ ≤ s₁) (hα : IsPath φ Pole α a s₀ s₁) (hβ : IsPath φ Pole β b s₀ s₁) (hδ : ContinuousOn δ (Icc s₀ s₁)) (hρ : 0 < ρ)
    (hφ : ∀ s ∈ Icc s₀ s₁, DifferentiableOn ℂ φ (ball (δ s) ρ) ∧ ∀ p ∈ ball (δ s) ρ, φ p ≠ 0) (hin : ∀ s ∈ Icc s₀ s₁, α s ∈ ball (δ s) (ρ / 2) ∧ β s ∈ ball (δ s) (ρ / 2))
    {V₀ : Set ℂ} {γ₀ Γ₀ : ℂ → ℂ} (B₀ : Br φ V₀ γ₀ Γ₀) (a1 : α s₀ ∈ V₀) (b1 : β s₀ ∈ V₀) (a2 : γ₀ (α s₀) = a s₀) (b2 : γ₀ (β s₀) = b s₀) :
    ∀ s ∈ Icc s₀ s₁, ∃ γ Γ, Br φ (ball (δ s) ρ) γ Γ ∧ γ (α s) = a s ∧ γ (β s) = b s ∧ val α a s₀ s - val β b s₀ s = (Γ (α s) - Γ (β s)) - (Γ₀ (α s₀) - Γ₀ (β s₀)) := by
  have hhalf : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have hin' : ∀ s ∈ Icc s₀ s₁, α s ∈ ball (δ s) ρ ∧ β s ∈ ball (δ s) ρ := fun s hs => ⟨ball_subset_ball (by linarith) (hin s hs).1, ball_subset_ball (by linarith) (hin s hs).2⟩
  -- change of the disc
  have change : ∀ s ∈ Icc s₀ s₁, ∀ (V : Set ℂ) (γ Γ : ℂ → ℂ), Br φ V γ Γ → α s ∈ V → β s ∈ V → γ (α s) = a s → γ (β s) = b s →
      ∃ γ' Γ', Br φ (ball (δ s) ρ) γ' Γ' ∧ γ' (α s) = a s ∧ γ' (β s) = b s ∧ Γ' (α s) - Γ' (β s) = Γ (α s) - Γ (β s) := fun s hs V γ Γ B h1 h2 h3 h4 => by
    obtain ⟨γ', Γ', B', e⟩ := exists_br (hφ s hs).1 (hφ s hs).2 (hin' s hs).1 (hα.root s hs)
    obtain ⟨u1, u2⟩ := B'.unique B (hin' s hs).1 h1 (hin' s hs).2 h2 (e.trans h3.symm)
    exact ⟨γ', Γ', B', e, u1.trans h4, u2⟩
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hδ) (ρ / 2) (by linarith)
  have key : ∀ n : ℕ, ∀ s ∈ Icc s₀ s₁, s ≤ s₀ + n * (η / 2) →
      ∃ γ Γ, Br φ (ball (δ s) ρ) γ Γ ∧ γ (α s) = a s ∧ γ (β s) = b s ∧ val α a s₀ s - val β b s₀ s = (Γ (α s) - Γ (β s)) - (Γ₀ (α s₀) - Γ₀ (β s₀)) := by
    intro n
    induction n with
    | zero =>
      intro s hs h
      obtain rfl : s = s₀ := le_antisymm (by simpa using h) hs.1
      obtain ⟨γ, Γ, B, h1, h2, h3⟩ := change s hs V₀ γ₀ Γ₀ B₀ a1 b1 a2 b2
      exact ⟨γ, Γ, B, h1, h2, by simp [val, h3]⟩
    | succ n ih =>
      intro s hs h
      set s' := max s₀ (s - η / 2) with hs'
      have k1 : s₀ ≤ s' := le_max_left _ _
      have k2 : s' ≤ s := max_le hs.1 (by linarith)
      have k3 : s - η / 2 ≤ s' := le_max_right _ _
      have hsI : s' ∈ Icc s₀ s₁ := ⟨k1, k2.trans hs.2⟩
      obtain ⟨γ, Γ, B, h1, h2, h3⟩ := ih s' hsI (max_le (by have : (0:ℝ) ≤ n := n.cast_nonneg; nlinarith) (by push_cast at h; linarith))
      have near : ∀ τ ∈ Icc s' s, α τ ∈ ball (δ s') ρ ∧ β τ ∈ ball (δ s') ρ := fun τ hτ => by
        have hτI : τ ∈ Icc s₀ s₁ := ⟨k1.trans hτ.1, hτ.2.trans hs.2⟩
        have h4 := hu τ hτI s' hsI (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2])
        have h5 := hin τ hτI
        rw [mem_ball, mem_ball] at h5
        exact ⟨(dist_triangle _ (δ τ) _).trans_lt (by linarith), (dist_triangle _ (δ τ) _).trans_lt (by linarith)⟩
      obtain ⟨c1, c2⟩ := B.along (sub_path hα k1 k2 hs.2) (fun τ hτ => (near τ hτ).1) h1
      obtain ⟨d1, d2⟩ := B.along (sub_path hβ k1 k2 hs.2) (fun τ hτ => (near τ hτ).2) h2
      have hr := right_mem_Icc.2 k2
      obtain ⟨γ', Γ', B', e1, e2, e3⟩ := change s hs _ γ Γ B (near s hr).1 (near s hr).2 c1 d1
      refine ⟨γ', Γ', B', e1, e2, ?_⟩
      rw [val_add (sub_path hα le_rfl hs.1 hs.2) k1 k2, val_add (sub_path hβ le_rfl hs.1 hs.2) k1 k2, c2, d2, e3]
      linear_combination h3
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_ge ((s - s₀) / (η / 2))
  exact key n s hs (by rw [div_le_iff₀ (by linarith)] at hn; linarith)

/-- two loops -/
theorem same_loop {α a β b δ : ℝ → ℂ} {s₀ s₁ ρ : ℝ} (h01 : s₀ ≤ s₁) (hα : IsPath φ Pole α a s₀ s₁) (hβ : IsPath φ Pole β b s₀ s₁) (hδ : ContinuousOn δ (Icc s₀ s₁)) (hρ : 0 < ρ)
    (hφ : ∀ s ∈ Icc s₀ s₁, DifferentiableOn ℂ φ (ball (δ s) ρ) ∧ ∀ p ∈ ball (δ s) ρ, φ p ≠ 0) (hin : ∀ s ∈ Icc s₀ s₁, α s ∈ ball (δ s) (ρ / 2) ∧ β s ∈ ball (δ s) (ρ / 2))
    (hsig : ∀ γ Γ, Br φ (ball (δ s₀) ρ) γ Γ → γ (α s₀) = a s₀ → γ (β s₀) = b s₀)
    (l1 : α s₀ = α s₁) (l2 : a s₀ = a s₁) (l3 : β s₀ = β s₁) (l4 : b s₀ = b s₁) : val α a s₀ s₁ = val β b s₀ s₁ := by
  have h0 := left_mem_Icc.2 h01
  have h1 := right_mem_Icc.2 h01
  have hin' : ∀ s ∈ Icc s₀ s₁, α s ∈ ball (δ s) ρ ∧ β s ∈ ball (δ s) ρ := fun s hs => ⟨ball_subset_ball (by linarith) (hin s hs).1, ball_subset_ball (by linarith) (hin s hs).2⟩
  obtain ⟨γ, Γ, B, e⟩ := exists_br (hφ _ h0).1 (hφ _ h0).2 (hin' _ h0).1 (hα.root _ h0)
  have e' := hsig γ Γ B e
  obtain ⟨γ', Γ', B', e1, e2, e3⟩ := propagate h01 hα hβ hδ hρ hφ hin B (hin' _ h0).1 (hin' _ h0).2 e e' s₁ h1
  have u := B.unique B' (hin' _ h0).1 (l1 ▸ (hin' _ h1).1) (hin' _ h0).2 (l3 ▸ (hin' _ h1).2) (by rw [e, l2, ← e1, l1])
  rw [← l1, ← l3] at e3
  exact sub_eq_zero.1 (by rw [e3]; linear_combination -u.2)

/-! ## The ends -/

/-- a solution of `(p - c) H' + (1 + m/2) H = h` on a disc -/
theorem euler_ode (m : ℕ) {h : ℂ → ℂ} {c : ℂ} {r : ℝ} (hh : DifferentiableOn ℂ h (ball c r)) :
    ∃ H H' : ℂ → ℂ, ∀ p ∈ ball c r, HasDerivAt H (H' p) p ∧ (p - c) * H' p + (1 + m / 2) * H p = h p := by
  have hseg : ∀ p ∈ ball c r, ∀ t ∈ Icc (0:ℝ) 1, c + t * (p - c) ∈ ball c r := fun p hp t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [mem_ball, dist_eq_norm] at hp
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hp
  have hd : ∀ p ∈ ball c r, HasDerivAt h (deriv h p) p := fun p hp => (hh.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
  have hdc : ContinuousOn (deriv h) (ball c r) := (hh.deriv isOpen_ball).continuousOn
  let κ : ℝ := m / 2
  have hκ : 0 ≤ κ := by positivity
  have cκ : Continuous fun t : ℝ => ((t ^ κ : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_rpow_const hκ)
  have cκ' : Continuous fun t : ℝ => ((t ^ (κ + 1) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by linarith))
  have cseg : ∀ p : ℂ, Continuous fun t : ℝ => c + t * (p - c) := fun p => by fun_prop
  have c1 : ∀ p ∈ ball c r, ContinuousOn (fun t : ℝ => ((t ^ κ : ℝ) : ℂ) * h (c + t * (p - c))) (Icc 0 1) := fun p hp =>
    cκ.continuousOn.mul (hh.continuousOn.comp (cseg p).continuousOn (hseg p hp))
  have c2 : ∀ p ∈ ball c r, ContinuousOn (fun t : ℝ => ((t ^ (κ + 1) : ℝ) : ℂ) * deriv h (c + t * (p - c))) (Icc 0 1) := fun p hp =>
    cκ'.continuousOn.mul (hdc.comp (cseg p).continuousOn (hseg p hp))
  have ii : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 := fun hf => by
    refine ContinuousOn.intervalIntegrable ?_; rwa [uIcc_of_le zero_le_one]
  have ms : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → AEStronglyMeasurable f (volume.restrict (uIoc 0 1)) := fun hf => by
    rw [uIoc_of_le zero_le_one]
    exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine ⟨fun p => ∫ t in (0:ℝ)..1, ((t ^ κ : ℝ) : ℂ) * h (c + t * (p - c)), fun p => ∫ t in (0:ℝ)..1, ((t ^ (κ + 1) : ℝ) : ℂ) * deriv h (c + t * (p - c)), fun p hp => ⟨?_, ?_⟩⟩
  · obtain ⟨r', h1, h2⟩ := exists_between (mem_ball.1 hp)
    have hsub : closedBall c r' ⊆ ball c r := closedBall_subset_ball h2
    obtain ⟨C, hC⟩ := (isCompact_closedBall c r').exists_bound_of_continuousOn (hdc.mono hsub)
    have hr' : 0 ≤ r' := dist_nonneg.trans h1.le
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball c r') (bound := fun _ => C) (F' := fun p t => ((t ^ (κ + 1) : ℝ) : ℂ) * deriv h (c + t * (p - c))) (isOpen_ball.mem_nhds h1) ?_ (ii (c1 p hp)) (ms (c2 p hp)) ?_ intervalIntegrable_const ?_).2
    · filter_upwards [isOpen_ball.mem_nhds hp] with q hq using ms (c1 q hq)
    · refine Eventually.of_forall fun t ht q hq => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h3 : c + t * (q - c) ∈ closedBall c r' := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        rw [mem_ball, dist_eq_norm] at hq
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hq.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one ht.1.le ht.2 (by linarith))).trans (hC _ h3)
    · refine Eventually.of_forall fun t ht q hq => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h3 := hd _ (hseg q (hsub (ball_subset_closedBall hq)) t (Ioc_subset_Icc_self ht))
      have h4 : HasDerivAt (fun q : ℂ => c + t * (q - c)) (t : ℂ) q := by simpa using (((hasDerivAt_id q).sub_const c).const_mul (t : ℂ)).const_add c
      have h5 := (h3.comp q h4).const_mul ((t ^ κ : ℝ) : ℂ)
      refine h5.congr_deriv ?_
      rw [Real.rpow_add_one ht.1.ne']; push_cast; ring
  · have hD : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => ((t ^ (κ + 1) : ℝ) : ℂ) * h (c + t * (p - c)))
        ((p - c) * (((t ^ (κ + 1) : ℝ) : ℂ) * deriv h (c + t * (p - c))) + (1 + m / 2) * (((t ^ κ : ℝ) : ℂ) * h (c + t * (p - c)))) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := κ + 1) (Or.inr (by linarith))).ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * (p - c)) (p - c) t := by simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (p - c)).const_add c
      refine (h1.mul ((hd _ (hseg p hp t ht)).comp t h2)).congr_deriv ?_
      rw [add_sub_cancel_right]
      simp only [κ, Function.comp_apply]; push_cast; ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (((ii (c2 p hp)).const_mul _).add ((ii (c1 p hp)).const_mul _))
    rw [intervalIntegral.integral_add ((ii (c2 p hp)).const_mul _) ((ii (c1 p hp)).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    rw [h1, Real.zero_rpow (by linarith)]
    simp

/-- near a zero `c` of the order `m` of `φ` the function `γ (p - c) K` is a primitive of each branch `γ`, with one holomorphic function `K` -/
theorem end_prim {m : ℕ} {q : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hq : DifferentiableOn ℂ q (ball c r)) (h0 : ∀ p ∈ ball c r, q p ≠ 0) (hφ : ∀ p ∈ ball c r, φ p = (p - c) ^ m * q p) :
    ∃ K : ℂ → ℂ, ContinuousOn K (ball c r) ∧ ∀ (V : Set ℂ) (γ Γ : ℂ → ℂ), Br φ V γ Γ → V ⊆ ball c r → c ∉ V → Br φ V γ fun p => γ p * ((p - c) * K p) := by
  obtain ⟨h, h1, h2⟩ := exists_root hr hq h0
  obtain ⟨H, H', hH⟩ := euler_ode m h1
  have hn : ∀ p ∈ ball c r, h p ≠ 0 := fun p hp h3 => h0 p hp (by rw [← h2 p hp, h3]; simp)
  refine ⟨fun p => H p / h p, ContinuousOn.div (fun p hp => (hH p hp).1.continuousAt.continuousWithinAt) h1.continuousOn hn, fun V γ Γ B hV hc => ⟨B.op, B.cx, B.sq, B.nz, B.cont, fun p hp => ?_⟩⟩
  have hw : p - c ≠ 0 := fun h => hc (by rwa [← sub_eq_zero.1 h])
  have hb := hV hp
  have d1 : HasDerivAt γ (deriv γ p) p := (B.diff.differentiableAt (B.op.mem_nhds hp)).hasDerivAt
  have d2 : HasDerivAt h (deriv h p) p := (h1.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
  obtain ⟨d3, e3⟩ := hH p hb
  have d4 : HasDerivAt (fun p : ℂ => p - c) 1 p := (hasDerivAt_id p).sub_const c
  -- the logarithmic derivative of `γ`
  have hg : 2 * γ p * deriv γ p * (p - c) = γ p ^ 2 * m + 2 * ((p - c) ^ m * h p * deriv h p) * (p - c) := by
    have a1 : HasDerivAt (fun p => γ p ^ 2) (2 * γ p * deriv γ p) p := (d1.pow 2).congr_deriv (by push_cast; ring)
    have a2 : HasDerivAt (fun p => (p - c) ^ m * h p ^ 2) (m * (p - c) ^ (m - 1) * h p ^ 2 + (p - c) ^ m * (2 * h p * deriv h p)) p := by
      have := (d4.pow m).mul (d2.pow 2)
      refine this.congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring
    have a3 : (fun p => γ p ^ 2) =ᶠ[𝓝 p] fun p => (p - c) ^ m * h p ^ 2 := by
      filter_upwards [B.op.mem_nhds hp] with x hx
      rw [B.sq x hx, hφ x (hV hx), h2 x (hV hx)]
    have a4 := a1.unique (a2.congr_of_eventuallyEq a3)
    have a5 : γ p ^ 2 = (p - c) ^ m * h p ^ 2 := a3.self_of_nhds
    rw [a4, a5]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · push_cast; ring
    · have : (p - c) ^ m = (p - c) ^ (m - 1) * (p - c) := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [this]; ring
  have hg' : deriv γ p = γ p * (m / (2 * (p - c)) + deriv h p / h p) := by
    have a5 : γ p ^ 2 = (p - c) ^ m * h p ^ 2 := by rw [B.sq p hp, hφ p hb, h2 p hb]
    have hγ := B.ne hp
    have hhp := hn p hb
    have a6 : 2 * γ p * (p - c) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hγ) hw
    refine mul_left_cancel₀ a6 ?_
    have a7 : 2 * γ p * (p - c) * deriv γ p = γ p ^ 2 * m + 2 * ((p - c) ^ m * h p * deriv h p) * (p - c) := by rw [← hg]; ring
    have a8 : (p - c) ^ m * h p * deriv h p = γ p ^ 2 * (deriv h p / h p) := by rw [a5]; field_simp
    rw [a7, a8]; field_simp
  refine (d1.mul (d4.mul (d3.div d2 (hn p hb)))).congr_deriv ?_
  have hhp := hn p hb
  rw [hg']
  have e4 : H' p = (h p - (1 + m / 2) * H p) / (p - c) := by rw [eq_div_iff hw]; linear_combination e3
  rw [e4]
  simp only [Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

/-- the integral along a path that starts in the zero `c` -/
theorem start_val {m : ℕ} (hm : 1 ≤ m) {q : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hq : DifferentiableOn ℂ q (ball c r)) (h0 : ∀ p ∈ ball c r, q p ≠ 0) (hφ : ∀ p ∈ ball c r, φ p = (p - c) ^ m * q p)
    {K : ℂ → ℂ} (hK : ContinuousOn K (ball c r)) (hK' : ∀ (V : Set ℂ) (γ Γ : ℂ → ℂ), Br φ V γ Γ → V ⊆ ball c r → c ∉ V → Br φ V γ fun p => γ p * ((p - c) * K p))
    {α a : ℝ → ℂ} {s t : ℝ} (h : IsPath φ Pole α a s t) (hs : α s = c) (hV : ∀ τ ∈ Icc s t, α τ ∈ ball c r) : val α a s t = a t * ((α t - c) * K (α t)) := by
  have hc0 : φ c = 0 := by rw [hφ c (mem_ball_self hr), sub_self, zero_pow (by omega), zero_mul]
  have dφ : DifferentiableOn ℂ φ (ball c r) := (((differentiableOn_id.sub_const c).pow m).mul hq).congr hφ
  have h1 := ftc (f := fun τ => a τ * ((α τ - c) * K (α τ))) h (h.gcont.mul ((h.cont.sub continuousOn_const).mul (hK.comp h.cont hV))) fun τ hτ α' hα => ?_
  · rw [h1, hs, sub_self]; ring
  · have hI := Ioo_subset_Icc_self hτ
    have hne := h.free τ hτ
    have hαc : α τ ≠ c := fun e => hne (by rw [e, hc0])
    obtain ⟨ρ, hρ, hsub⟩ : ∃ ρ > 0, ball (α τ) ρ ⊆ ball c r \ {c} := Metric.isOpen_iff.1 (isOpen_ball.sdiff isClosed_singleton) _ ⟨hV τ hI, hαc⟩
    have nz : ∀ p ∈ ball (α τ) ρ, φ p ≠ 0 := fun p hp => by
      rw [hφ p (hsub hp).1]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (hsub hp).2)) (h0 p (hsub hp).1)
    obtain ⟨γ, Γ, B, e⟩ := exists_br (dφ.mono fun p hp => (hsub hp).1) nz (mem_ball_self hρ) (h.root τ hI)
    have B' := hK' _ γ Γ B (fun p hp => (hsub hp).1) fun hc => (hsub hc).2 rfl
    have h2 := (B'.prim _ (mem_ball_self hρ)).comp τ hα
    rw [e] at h2
    refine h2.congr_of_eventuallyEq ?_
    have cα : ContinuousAt α τ := hα.continuousAt
    have ca : ContinuousAt a τ := h.gcont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
    have cγ : ContinuousAt (fun τ => γ (α τ)) τ := ContinuousAt.comp (B.cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))) cα
    have h3 : ∀ᶠ σ in 𝓝 τ, a σ + γ (α σ) ≠ 0 := by
      refine (ca.add cγ).eventually_ne ?_
      change a τ + γ (α τ) ≠ 0
      rw [e, ← two_mul]
      exact mul_ne_zero two_ne_zero fun h4 => hne (by rw [← h.root τ hI, h4]; simp)
    filter_upwards [h3, Icc_mem_nhds hτ.1 hτ.2, cα (isOpen_ball.mem_nhds (mem_ball_self hρ))] with σ h4 h5 h6
    have h7 : (a σ + γ (α σ)) * (a σ - γ (α σ)) = 0 := by
      have := B.sq _ h6
      linear_combination h.root σ h5 - this
    have h8 := sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left h4)
    simp only [Function.comp_apply]
    rw [h8]

/-- a zero of the order `m` with its disc -/
def Zero (φ : ℂ → ℂ) (m : ℕ) (c : ℂ) (r : ℝ) : Prop := 0 < r ∧ ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball c r) ∧ (∀ p ∈ ball c r, q p ≠ 0) ∧ ∀ p ∈ ball c r, φ p = (p - c) ^ m * q p

/-- **the ends**: for two paths from the zero `c` in its disc the difference of the integrals is the difference of a primitive -/
theorem start_pair {m : ℕ} (hm : 1 ≤ m) {c : ℂ} {r : ℝ} (hz : Zero φ m c r) {α a β b : ℝ → ℂ} {s t ρ : ℝ} {d : ℂ} (hα : IsPath φ Pole α a s t) (hβ : IsPath φ Pole β b s t)
    (h1 : α s = c) (h2 : β s = c) (hV : ∀ τ ∈ Icc s t, α τ ∈ ball c r ∧ β τ ∈ ball c r) (nz : ∀ p ∈ ball d ρ, φ p ≠ 0) (hin : α t ∈ ball d ρ ∧ β t ∈ ball d ρ)
    {γ Γ : ℂ → ℂ} (B : Br φ (ball d ρ) γ Γ) (e1 : γ (α t) = a t) (e2 : γ (β t) = b t) : ∃ (V : Set ℂ) (Γ' : ℂ → ℂ), Br φ V γ Γ' ∧ α t ∈ V ∧ β t ∈ V ∧ val α a s t - val β b s t = Γ' (α t) - Γ' (β t) := by
  obtain ⟨hr, q, hq, h0, hφ⟩ := hz
  obtain ⟨K, hK, hK'⟩ := end_prim hr hq h0 hφ
  have hc0 : φ c = 0 := by rw [hφ c (mem_ball_self hr), sub_self, zero_pow (by omega), zero_mul]
  have ht := right_mem_Icc.2 hα.le
  have B' := hK' (ball d ρ ∩ ball c r) γ Γ (B.mono inter_subset_left (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))) inter_subset_right fun h => nz c h.1 hc0
  refine ⟨_, _, B', ⟨hin.1, (hV t ht).1⟩, ⟨hin.2, (hV t ht).2⟩, ?_⟩
  rw [start_val hm hr hq h0 hφ hK hK' hα h1 fun τ hτ => (hV τ hτ).1, start_val hm hr hq h0 hφ hK hK' hβ h2 fun τ hτ => (hV τ hτ).2, e1, e2]

/-- **two near paths between the same zeros have the same integral** -/
theorem same_path {m : ℕ} (hm : 1 ≤ m) {α a β b δ : ℝ → ℂ} {u v s₀ s₁ ρ r₀ r₁ : ℝ} {c₀ c₁ : ℂ} (hu : u ≤ s₀) (h01 : s₀ ≤ s₁) (hv : s₁ ≤ v) (hα : IsPath φ Pole α a u v) (hβ : IsPath φ Pole β b u v)
    (z₀ : Zero φ m c₀ r₀) (z₁ : Zero φ m c₁ r₁) (a0 : α u = c₀) (b0 : β u = c₀) (a1 : α v = c₁) (b1 : β v = c₁)
    (hV₀ : ∀ τ ∈ Icc u s₀, α τ ∈ ball c₀ r₀ ∧ β τ ∈ ball c₀ r₀) (hV₁ : ∀ τ ∈ Icc s₁ v, α τ ∈ ball c₁ r₁ ∧ β τ ∈ ball c₁ r₁) (hδ : ContinuousOn δ (Icc s₀ s₁)) (hρ : 0 < ρ)
    (hφ : ∀ s ∈ Icc s₀ s₁, DifferentiableOn ℂ φ (ball (δ s) ρ) ∧ ∀ p ∈ ball (δ s) ρ, φ p ≠ 0) (hin : ∀ s ∈ Icc s₀ s₁, α s ∈ ball (δ s) (ρ / 2) ∧ β s ∈ ball (δ s) (ρ / 2))
    (hsig : ∀ γ Γ, Br φ (ball (δ s₀) ρ) γ Γ → γ (α s₀) = a s₀ → γ (β s₀) = b s₀) : val α a u v = val β b u v := by
  have h0 := left_mem_Icc.2 h01
  have h1 := right_mem_Icc.2 h01
  have hin' : ∀ s ∈ Icc s₀ s₁, α s ∈ ball (δ s) ρ ∧ β s ∈ ball (δ s) ρ := fun s hs => ⟨ball_subset_ball (by linarith) (hin s hs).1, ball_subset_ball (by linarith) (hin s hs).2⟩
  have hα' := sub_path hα hu h01 hv
  have hβ' := sub_path hβ hu h01 hv
  obtain ⟨γ, Γ, B, e⟩ := exists_br (hφ _ h0).1 (hφ _ h0).2 (hin' _ h0).1 (hα'.root _ h0)
  have e' := hsig γ Γ B e
  obtain ⟨V, Γ₀, B₀, v1, v2, v3⟩ := start_pair hm z₀ (sub_path hα le_rfl hu (h01.trans hv)) (sub_path hβ le_rfl hu (h01.trans hv)) a0 b0 hV₀ (hφ _ h0).2 (hin' _ h0) B e e'
  obtain ⟨γ', Γ', B', e1, e2, e3⟩ := propagate h01 hα' hβ' hδ hρ hφ hin B₀ v1 v2 e e' s₁ h1
  -- the reversed paths at the second end
  have hm' : ∀ τ ∈ Icc (-v) (-s₁), -τ ∈ Icc s₁ v := fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨V', Γ₁, B₁, w1, w2, w3⟩ := start_pair hm z₁ (sub_path hα (hu.trans h01) hv le_rfl).rev (sub_path hβ (hu.trans h01) hv le_rfl).rev (by simpa using a1) (by simpa using b1)
    (fun τ hτ => hV₁ _ (hm' τ hτ)) (hφ _ h1).2 (by simpa using hin' _ h1) B' (by simpa using e1) (by simpa using e2)
  rw [PLZ1.val_rev, PLZ1.val_rev] at w3
  simp only [neg_neg] at w1 w2 w3
  have u := B'.unique B₁ (hin' _ h1).1 w1 (hin' _ h1).2 w2 rfl
  rw [val_add hα (hu.trans h01) hv, val_add hβ (hu.trans h01) hv, val_add (sub_path hα le_rfl (hu.trans h01) hv) hu h01, val_add (sub_path hβ le_rfl (hu.trans h01) hv) hu h01]
  linear_combination v3 + e3 - w3 + u.2

/-- the sign: two values of the root at near points belong to one branch -/
theorem sign_ok {d x y e f : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M) (hM : ∀ p ∈ ball d ρ, ‖φ p‖ ≤ M ^ 2) (hx : x ∈ ball d ρ) (hy : y ∈ ball d ρ) (hf : f ^ 2 = φ y)
    (h : ‖e - f‖ + 2 * M / ρ * (dist x d + dist y d) < 2 * ‖e‖) : ∀ γ Γ, Br φ (ball d ρ) γ Γ → γ x = e → γ y = f := by
  intro γ Γ B hγ
  have hb : ∀ p ∈ ball d ρ, ‖γ p‖ ≤ M := fun p hp => by
    refine abs_le_of_sq_le_sq' ?_ hM0 |>.2
    rw [← norm_pow, B.sq p hp]; exact hM p hp
  have hS : ∀ p ∈ ball d ρ, ‖γ p - γ d‖ ≤ 2 * M / ρ * dist p d := fun p hp => by
    rw [← dist_eq_norm]
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball B.diff (fun q hq => ?_) hp
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (γ q) (γ d), hb q hq, hb d (mem_ball_self hρ)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((B.sq y hy).trans hf.symm) with h1 | h1
  · exact h1
  · exfalso
    have h2 : 2 * e = (e - f) + (γ x - γ d) - (γ y - γ d) := by rw [h1, hγ]; ring
    have h3 : 2 * ‖e‖ = ‖2 * e‖ := by rw [norm_mul]; simp
    have h4 := (norm_sub_le ((e - f) + (γ x - γ d)) (γ y - γ d)).trans (add_le_add_left (norm_add_le _ _) _)
    rw [← h2, ← h3] at h4
    nlinarith [hS x hx, hS y hy]

end MilnorFibres.PathIntegrals
end
