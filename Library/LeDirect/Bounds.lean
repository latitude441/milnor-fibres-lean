/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LeDirect.Expansion

@[expose] public section

/-! # The sets `U` and `K`, and expansion off the invariant hyperplanes

HAND PROOF. Let `Q` be homogeneous of degree `D ≥ 2` and zero only at 0, `A` a finite set of linear forms, `u ∘ Q` divisible by `u²` for `u ∈ A`, and `dQ_x` injective for `x` on no hyperplane `u = 0`.
1. `|Q(x)| ≥ c |x|^D` with `c > 0` (minimum on the sphere). So there is `R` with `|Q(x)| > 2|x|` for `|x| ≥ R/2`, and `Q` is proper.
2. There is `d > 0` with `|u(Q(x))| ≤ |u(x)|/4` for `|x| ≤ R` and `|u(x)| ≤ 2d`.
3. Let `U = {|x| < R, |u(x)| > d for u ∈ A}` and `K = {|x| ≤ R/2, |u(x)| ≥ 2d for u ∈ A}`. By 1 and 2, `Q⁻¹(U) ⊂ K`. With `N = 1 +` the sum of the norms `|u|` and `s = 1 + d/(2RN)`, `a + s(x - a) ∈ U` for `a, x ∈ K`.
4. The orbit of a periodic point on no hyperplane is in `K`: else the norms grow along the orbit, or a value `u(x) ≠ 0` shrinks along the orbit. So the module Expansion gives `|μ| ≥ s^r` (`expand_of_dvd`). -/

open Metric Set Filter Topology

namespace LeDirect

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- step 1, first half: a homogeneous map that is zero only at `0` grows like `‖x‖ ^ D` -/
theorem lower [FiniteDimensional ℂ L] {Q : L → L} (hQ : Continuous Q) {D : ℕ} (hD : D ≠ 0) (hom : ∀ (t : ℂ) x, Q (t • x) = t ^ D • Q x)
    (h0 : ∀ x, Q x = 0 → x = 0) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ D ≤ ‖Q x‖ := by
  have : ProperSpace L := FiniteDimensional.proper ℂ L
  have key : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ sphere (0 : L) 1, c ≤ ‖Q x‖ := by
    rcases (sphere (0 : L) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x, hx, hm⟩ := (isCompact_sphere (0 : L) 1).exists_isMinOn hne hQ.norm.continuousOn
      refine ⟨‖Q x‖, norm_pos_iff.2 fun h => ?_, fun y hy => hm hy⟩
      have := h0 x h
      rw [this] at hx; simp at hx
  obtain ⟨c, hc, hcx⟩ := key
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_pow hD, mul_zero]; exact norm_nonneg _
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnc : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := hcx (((‖x‖ : ℝ) : ℂ)⁻¹ • x) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne'])
  have h2 : Q x = ((‖x‖ : ℝ) : ℂ) ^ D • Q (((‖x‖ : ℝ) : ℂ)⁻¹ • x) := by
    rw [← hom, smul_smul, mul_inv_cancel₀ hnc, one_smul]
  rw [h2, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hn.le, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- a homogeneous map that is zero only at `0` is proper -/
theorem tendsto_cocompact [FiniteDimensional ℂ L] {Q : L → L} (hQ : Continuous Q) {D : ℕ} (hD : D ≠ 0) (hom : ∀ (t : ℂ) x, Q (t • x) = t ^ D • Q x)
    (h0 : ∀ x, Q x = 0 → x = 0) : Tendsto Q (cocompact L) (cocompact L) := by
  have : ProperSpace L := FiniteDimensional.proper ℂ L
  obtain ⟨c, hc, h⟩ := lower hQ hD hom h0
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
  simp only [dist_zero_right]
  refine tendsto_atTop_mono h ?_
  exact ((tendsto_pow_atTop hD).comp (tendsto_norm_cocompact_atTop (E := L))).const_mul_atTop hc

/-- an orbit on which a real function strictly grows does not return -/
theorem no_return {X : Type*} {Q : X → X} (φ : X → ℝ) (P : X → Prop) (h : ∀ x, P x → P (Q x) ∧ φ x < φ (Q x)) {x : X} (hx : P x) :
    ∀ r, r ≠ 0 → Q^[r] x ≠ x := by
  have h1 : ∀ r, P (Q^[r] x) ∧ φ x ≤ φ (Q^[r] x) ∧ (r ≠ 0 → φ x < φ (Q^[r] x)) := by
    intro r
    induction r with
    | zero => exact ⟨hx, le_rfl, fun h => absurd rfl h⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have h2 := h _ ih.1
      exact ⟨h2.1, (ih.2.1.trans_lt h2.2).le, fun _ => ih.2.1.trans_lt h2.2⟩
  intro r hr he
  have := (h1 r).2.2 hr
  rw [he] at this
  exact lt_irrefl _ this

/-- **Expansion off the hyperplanes.** `Q` is a homogeneous `C¹` map of degree `D ≥ 2` of a finite-dimensional complex space, zero only at `0`;
`A` is a finite set of linear forms, the square of each `u ∈ A` divides `u ∘ Q`, and `dQ` is injective off the hyperplanes of `A`. Then there is one
`s > 1` so that for each periodic point `p` off the hyperplanes, each eigenvalue of `d(Q^r)_p` has modulus at least `s ^ r`. -/
theorem expand_of_dvd [FiniteDimensional ℂ L] {Q : L → L} (hQ : ContDiff ℂ 1 Q) {D : ℕ} (hD : 2 ≤ D) (hom : ∀ (t : ℂ) x, Q (t • x) = t ^ D • Q x)
    (h0 : ∀ x, Q x = 0 → x = 0) (A : Finset (L →L[ℂ] ℂ)) (hdiv : ∀ u ∈ A, ∃ a : L → ℂ, Continuous a ∧ ∀ x, u (Q x) = u x ^ 2 * a x)
    (hreg : ∀ x, (∀ u ∈ A, u x ≠ 0) → ∀ v, fderiv ℂ Q x v = 0 → v = 0) :
    ∃ s : ℝ, 1 < s ∧ ∀ (r : ℕ) (p : L), r ≠ 0 → Q^[r] p = p → (∀ u ∈ A, u p ≠ 0) →
      ∀ (μ : ℂ) (v : L), v ≠ 0 → fderiv ℂ (Q^[r]) p v = μ • v → s ^ r ≤ ‖μ‖ := by
  classical
  have hPS : ProperSpace L := FiniteDimensional.proper ℂ L
  have hD0 : D ≠ 0 := by omega
  obtain ⟨c, hc, hcx⟩ := lower hQ.continuous hD0 hom h0
  -- the radius
  obtain ⟨R, hR2, hRc⟩ : ∃ R : ℝ, 2 ≤ R ∧ 8 / c ≤ R := ⟨max 2 (8 / c), le_max_left _ _, le_max_right _ _⟩
  have hgrow : ∀ x : L, R / 2 ≤ ‖x‖ → 2 * ‖x‖ < ‖Q x‖ := by
    intro x hx
    have h1 : 1 ≤ ‖x‖ := by linarith
    have h2 : ‖x‖ ^ 2 ≤ ‖x‖ ^ D := pow_le_pow_right₀ h1 hD
    have h3 : 8 ≤ R * c := (div_le_iff₀ hc).1 hRc
    have h4 : 4 ≤ c * ‖x‖ := by nlinarith
    have h5 := hcx x
    have h6 : c * ‖x‖ ^ 2 ≤ c * ‖x‖ ^ D := mul_le_mul_of_nonneg_left h2 hc.le
    nlinarith
  -- the cofactors
  choose! a hac ha using hdiv
  have hMu : ∀ u ∈ A, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : L) R, ‖a u x‖ ≤ M := by
    intro u hu
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : L) R).exists_bound_of_continuousOn (hac u hu).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  choose! Mu hMu0 hMu using hMu
  set M : ℝ := 1 + ∑ u ∈ A, Mu u with hMdef
  have hM1 : 1 ≤ M := by have := Finset.sum_nonneg hMu0; linarith
  have haM : ∀ u ∈ A, ∀ x : L, ‖x‖ ≤ R → ‖a u x‖ ≤ M := fun u hu x hx => by
    have h1 := hMu u hu x (mem_closedBall_zero_iff.2 hx)
    have h2 := Finset.single_le_sum (f := Mu) hMu0 hu
    linarith
  set N : ℝ := 1 + ∑ u ∈ A, ‖u‖ with hNdef
  have hN1 : 1 ≤ N := by have := Finset.sum_nonneg (s := A) fun u _ => norm_nonneg u; linarith
  have huN : ∀ u ∈ A, ‖u‖ ≤ N := fun u hu => by
    have h2 := Finset.single_le_sum (f := fun u : L →L[ℂ] ℂ => ‖u‖) (fun u _ => norm_nonneg u) hu
    linarith
  -- the distance to the hyperplanes
  set δ : ℝ := 1 / (8 * M) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hMδ : M * δ = 1 / 8 := by rw [hδdef]; field_simp
  have hδ1 : δ ≤ 1 / 8 := by nlinarith
  have hcon : ∀ u ∈ A, ∀ x : L, ‖x‖ ≤ R → ‖u x‖ ≤ 2 * δ → ‖u (Q x)‖ ≤ ‖u x‖ / 4 := by
    intro u hu x hx hux
    rw [ha u hu, norm_mul, norm_pow]
    have h1 := haM u hu x hx
    have h2 := norm_nonneg (u x)
    have h3 : ‖u x‖ * ‖a u x‖ ≤ 2 * δ * M := mul_le_mul hux h1 (norm_nonneg _) (by positivity)
    nlinarith
  let U : Set L := {x | ‖x‖ < R ∧ ∀ u ∈ A, δ < ‖u x‖}
  let K : Set L := {x | ‖x‖ ≤ R / 2 ∧ ∀ u ∈ A, 2 * δ ≤ ‖u x‖}
  have hKU : K ⊆ U := fun x hx => ⟨by have := hx.1; linarith, fun u hu => by have := hx.2 u hu; linarith⟩
  have hU : IsOpen U := by
    have : U = {x | ‖x‖ < R} ∩ ⋂ u ∈ A, {x | δ < ‖u x‖} := by ext x; simp [U]
    rw [this]
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_biInter_finset fun u _ => isOpen_lt continuous_const u.continuous.norm)
  -- the decisive inclusion (4)
  have hinv : ∀ x, Q x ∈ U → x ∈ K := by
    intro x hx
    have h1 : ‖x‖ < R / 2 := by
      by_contra h
      have := hgrow x (not_lt.1 h); have := hx.1; have := not_lt.1 h
      linarith
    refine ⟨h1.le, fun u hu => ?_⟩
    by_contra h
    have h2 := hcon u hu x (by linarith) (not_le.1 h).le
    have h3 := hx.2 u hu
    have h4 := not_le.1 h
    linarith
  set s : ℝ := 1 + δ / (2 * R * N) with hsdef
  have hR0 : 0 < R := by linarith
  have hs1 : 1 < s := by have : 0 < δ / (2 * R * N) := by positivity
                         linarith
  have hsR : (s - 1) * (R * N) = δ / 2 := by rw [hsdef]; field_simp; ring
  have hexp : ∀ x ∈ K, ∀ y ∈ K, x + (s : ℂ) • (y - x) ∈ U := by
    intro x hx y hy
    have h1 : x + (s : ℂ) • (y - x) = y + ((s - 1 : ℝ) : ℂ) • (y - x) := by
      push_cast; rw [sub_smul, one_smul]; abel
    have h2 : ‖y - x‖ ≤ R := by have := norm_sub_le y x; have := hx.1; have := hy.1; linarith
    have hs0 : 0 ≤ s - 1 := by linarith
    have h3 : (s - 1) * ‖y - x‖ ≤ (s - 1) * R := mul_le_mul_of_nonneg_left h2 hs0
    have h4 : (s - 1) * R ≤ δ / 2 := by rw [← hsR]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hR0.le hN1) hs0
    rw [h1]
    constructor
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
      have := hy.1; linarith
    · intro u hu
      rw [map_add, map_smul]
      have h5 : ‖((s - 1 : ℝ) : ℂ) • u (y - x)‖ ≤ δ / 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0, ← hsR]
        refine mul_le_mul_of_nonneg_left ((u.le_opNorm _).trans ?_) hs0
        rw [mul_comm R N]; exact mul_le_mul (huN u hu) h2 (norm_nonneg _) (by positivity)
      have h6 := norm_sub_le_norm_add (u y) (((s - 1 : ℝ) : ℂ) • u (y - x))
      have h7 := hy.2 u hu
      linarith
  refine ⟨s, hs1, fun r p hr hper hpA μ v hv hμ => ?_⟩
  -- the orbit is in `K`
  have hzero : ∀ u ∈ A, ∀ (j : ℕ) (x : L), u x = 0 → u (Q^[j] x) = 0 := by
    intro u hu j x hx
    induction j with
    | zero => exact hx
    | succ j ih => rw [Function.iterate_succ_apply', ha u hu, ih]; ring
  have hK : ∀ j, Q^[j] p ∈ K := by
    intro j
    have hy : Q^[r] (Q^[j] p) = Q^[j] p := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
    have hyA : ∀ u ∈ A, u (Q^[j] p) ≠ 0 := by
      intro u hu h
      have h1 := hzero u hu (r * j - j) _ h
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hr)),
        Function.iterate_mul, Function.iterate_fixed hper] at h1
      exact hpA u hu h1
    constructor
    · by_contra h
      refine no_return (Q := Q) (fun x => ‖x‖) (fun x => R / 2 ≤ ‖x‖) (fun x hx => ?_) (not_le.1 h).le r hr hy
      have := hgrow x hx
      constructor <;> linarith
    · intro u hu
      by_contra h
      have hsmall : ‖Q^[j] p‖ ≤ R / 2 := by
        by_contra h
        refine no_return (Q := Q) (fun x => ‖x‖) (fun x => R / 2 ≤ ‖x‖) (fun x hx => ?_) (not_le.1 h).le r hr hy
        have := hgrow x hx
        constructor <;> linarith
      -- all points of the orbit stay in the ball of radius `R / 2`
      have hball : ∀ i, ‖Q^[i] (Q^[j] p)‖ ≤ R / 2 := by
        intro i
        by_contra h
        refine no_return (Q := Q) (fun x => ‖x‖) (fun x => R / 2 ≤ ‖x‖) (fun x hx => ?_) (not_le.1 h).le r hr
          (by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hy])
        have := hgrow x hx
        constructor <;> linarith
      have hdec : ∀ i, ‖u (Q^[i] (Q^[j] p))‖ ≤ ‖u (Q^[j] p)‖ ∧ (i ≠ 0 → ‖u (Q^[i] (Q^[j] p))‖ ≤ ‖u (Q^[j] p)‖ / 4) := by
        intro i
        induction i with
        | zero => exact ⟨le_rfl, fun h => absurd rfl h⟩
        | succ i ih =>
          have h1 := hcon u hu (Q^[i] (Q^[j] p)) (by have := hball i; linarith) (ih.1.trans (not_le.1 h).le)
          rw [← Function.iterate_succ_apply' Q i] at h1
          have h2 := norm_nonneg (u (Q^[j] p))
          have h3 := ih.1
          exact ⟨by linarith, fun _ => by linarith⟩
      have h1 := (hdec r).2 hr
      rw [hy] at h1
      have h2 := norm_pos_iff.2 (hyA u hu)
      linarith
  have hregK : ∀ x ∈ K, ∀ v, fderiv ℂ Q x v = 0 → v = 0 := fun x hx => hreg x fun u hu h => by
    have := hx.2 u hu
    rw [h, norm_zero] at this; linarith
  exact expand hU hKU (fun x hx => hx.1.le) (by linarith) hQ (tendsto_cocompact hQ.continuous hD0 hom h0) hinv hregK hexp hK hper hv hμ

end LeDirect
