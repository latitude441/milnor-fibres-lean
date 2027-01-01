/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ExactId

@[expose] public section

/-!
# The derivative of the correction term along a segment

Here `φ_z(p) = ∏_k (p² - z_k²)^m / p^(2m)`, `L_z(p) = -m/p + ∑_k m p/(p² - z_k²)` is half of the logarithmic derivative of `φ_z`, `κ_(z,l)(p) = -∑_k l_k m z_k/(p² - z_k²)`, and `r(z, z')` is the root of `φ_(z')/φ_z` that is near `1` on the good region.

HAND PROOF.
1. `param_deriv`. If the derivative in `p` is continuous on `[0,1] × U`, it is bounded on `[0,1]` times a small closed disc. So one may differentiate under the integral over `[0,1]` by dominated convergence.
2. `NN_deriv`. Let `ζ(t)` be a segment of regular points in the direction `ξ`, and `l(t)` a solution of the dual flat system of type D along it. Put `N(p) = ∫_0^1 r(ζ(0), ζ(t)) E_t(p) dt`, with `E_t(p) = ∑_k ξ_k l_k(t) m p/(p² - ζ_k(t)²)`. All factors are continuous in `(t, p)`, so step 1 gives `N'` as an integral. By `form_dt` the integrand of `N'` plus `L_(ζ(0))` times the integrand of `N` is the derivative in `t` of `r(ζ(0), ζ(t)) κ_(ζ(t), l(t))(p)`. Integrate from `0` to `1`; at `t = 0` the factor `r` is `1`. The result is `N' = r(ζ(0), ζ(1)) κ_1 - κ_0 - L_(ζ(0)) N`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

/-- Differentiation under the integral over `[0,1]`. -/
theorem param_deriv {Φ Φ' : ℝ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn (fun q : ℝ × ℂ => Φ' q.1 q.2) (Icc 0 1 ×ˢ U))
    (hc1 : ∀ p ∈ U, ContinuousOn (fun t => Φ t p) (Icc 0 1)) (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, HasDerivAt (Φ t) (Φ' t p) p) {p : ℂ} (hp : p ∈ U) :
    HasDerivAt (fun p => ∫ t in (0 : ℝ)..1, Φ t p) (∫ t in (0 : ℝ)..1, Φ' t p) p := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall p ε) := isCompact_Icc.prod (isCompact_closedBall p ε)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono_right hb))
  have hI : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hcp : ∀ p ∈ U, ContinuousOn (fun t => Φ' t p) (Icc 0 1) := fun p hp =>
    hc.comp (f := fun t : ℝ => (t, p)) (by fun_prop) fun t ht => ⟨ht, hp⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (E := ℂ) (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (F := fun p t => Φ t p) (F' := fun p t => Φ' t p) (x₀ := p) (s := ball p ε) (bound := fun _ => C) (ball_mem_nhds p hε) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact ((hc1 q hq).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (by rw [hu]; exact hc1 p hp : ContinuousOn (fun t => Φ t p) (uIcc 0 1)).intervalIntegrable
  · exact ((hcp p hp).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht q hq => hC (t, q) ⟨hI ht, ball_subset_closedBall hq⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht q hq => hd t (hI ht) q (hb (ball_subset_closedBall hq))

/-- The data of a flat dual field on a segment. -/
structure Seg (m : ℕ) (ζ l : ℝ → Fin n → ℂ) (ξ : Fin n → ℂ) : Prop where
  dz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivAt (fun t => ζ t k) (ξ k) t
  dl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivAt (fun t => l t k) (-OmD m (ζ t) ξ (l t) k) t
  reg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j k, j ≠ k → ζ t k - ζ t j ≠ 0 ∧ ζ t k + ζ t j ≠ 0

/-- the correction term -/
noncomputable def NN (m : ℕ) (ζ l : ℝ → Fin n → ℂ) (ξ : Fin n → ℂ) (p : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, rr m (ζ 0) (ζ t) p * EE m (ζ t) ξ (l t) p

theorem NN_deriv {m : ℕ} {ζ l : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} (H : Seg m ζ l ξ) {K : Set ℂ} (hK : IsOpen K) (hG : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, Good (ζ 0) (ζ t) p)
    {p : ℂ} (hp : p ∈ K) :
    HasDerivAt (NN m ζ l ξ) (rr m (ζ 0) (ζ 1) p * kk m (ζ 1) (l 1) p - kk m (ζ 0) (l 0) p - LL m (ζ 0) p * NN m ζ l ξ p) p := by
  let Φ : ℝ → ℂ → ℂ := fun t p => rr m (ζ 0) (ζ t) p * EE m (ζ t) ξ (l t) p
  let Φ' : ℝ → ℂ → ℂ := fun t p => rr m (ζ 0) (ζ t) p * (LL m (ζ t) p - LL m (ζ 0) p) * EE m (ζ t) ξ (l t) p + rr m (ζ 0) (ζ t) p * EE' m (ζ t) ξ (l t) p
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hzc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ContinuousAt (fun t => ζ t k) t := fun t ht k => (H.dz t ht k).continuousAt
  have hlc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ContinuousAt (fun t => l t k) t := fun t ht k => (H.dl t ht k).continuousAt
  have J : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ContinuousAt (fun q : ℝ × ℂ => rr m (ζ 0) (ζ q.1) q.2) (t, p) ∧ ContinuousAt (fun q : ℝ × ℂ => LL m (ζ q.1) q.2) (t, p) ∧
      ContinuousAt (fun q : ℝ × ℂ => LL m (ζ 0) q.2) (t, p) ∧ ContinuousAt (fun q : ℝ × ℂ => EE m (ζ q.1) ξ (l q.1) q.2) (t, p) ∧
      ContinuousAt (fun q : ℝ × ℂ => EE' m (ζ q.1) ξ (l q.1) q.2) (t, p) := by
    intro t ht p hp
    have hg := hG p hp t ht
    have h1 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => ζ q.1 k) (t, p) := fun k => ContinuousAt.comp (f := fun q : ℝ × ℂ => q.1) (g := fun t => ζ t k) (hzc t ht k) continuousAt_fst
    have h2 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => l q.1 k) (t, p) := fun k => ContinuousAt.comp (f := fun q : ℝ × ℂ => q.1) (g := fun t => l t k) (hlc t ht k) continuousAt_fst
    have h3 : ContinuousAt (fun q : ℝ × ℂ => q.2) (t, p) := continuousAt_snd
    have h4 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => q.2 ^ 2 - ζ q.1 k ^ 2) (t, p) := fun k => (h3.pow 2).sub ((h1 k).pow 2)
    have h5 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => q.2 ^ 2 - ζ 0 k ^ 2) (t, p) := fun k => (h3.pow 2).sub continuousAt_const
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold rr
      exact tendsto_finsetProd _ fun k _ => (((h4 k).div (h5 k) (hg.ne k)).cpow continuousAt_const (hg.slit k)).pow m
    · unfold LL
      exact (continuousAt_const.div h3 hg.1).neg.add (tendsto_finsetSum _ fun k _ => (continuousAt_const.mul h3).div (h4 k) (hg.ne' k))
    · unfold LL
      exact (continuousAt_const.div h3 hg.1).neg.add (tendsto_finsetSum _ fun k _ => (continuousAt_const.mul h3).div (h5 k) (hg.ne k))
    · unfold EE
      exact tendsto_finsetSum _ fun k _ => (continuousAt_const.mul (h2 k)).mul ((continuousAt_const.mul h3).div (h4 k) (hg.ne' k))
    · unfold EE'
      refine tendsto_finsetSum _ fun k _ => (continuousAt_const.mul (h2 k)).mul (continuousAt_const.mul ((continuousAt_const.div (h4 k) (hg.ne' k)).sub
        ((continuousAt_const.mul (h3.pow 2)).div ((h4 k).pow 2) (pow_ne_zero 2 (hg.ne' k)))))
  have hcΦ' : ContinuousOn (fun q : ℝ × ℂ => Φ' q.1 q.2) (Icc 0 1 ×ˢ K) := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := J t ht p hp
    exact (((h1.mul (h2.sub h3)).mul h4).add (h1.mul h5)).continuousWithinAt
  have hcΦ : ContinuousOn (fun q : ℝ × ℂ => Φ q.1 q.2) (Icc 0 1 ×ˢ K) := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := J t ht p hp
    exact (h1.mul h4).continuousWithinAt
  have hs : ∀ {Ψ : ℝ → ℂ → ℂ}, ContinuousOn (fun q : ℝ × ℂ => Ψ q.1 q.2) (Icc 0 1 ×ˢ K) → ∀ p ∈ K, ContinuousOn (fun t => Ψ t p) (Icc 0 1) := fun h p hp =>
    h.comp (f := fun t : ℝ => (t, p)) (by fun_prop) fun t ht => ⟨ht, hp⟩
  have hD := param_deriv hK hcΦ' (fun p hp => hs hcΦ p hp) (fun t ht q hq => by
    have hg := hG q hq t ht
    refine ((rr_dp m hg).mul (EE_dp m (ξ := ξ) (l := l t) hg.ne')).congr_deriv ?_
    rfl) hp
  refine hD.congr_deriv ?_
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hi1 : IntervalIntegrable (fun t => Φ' t p) MeasureTheory.volume 0 1 := (by rw [hu]; exact hs hcΦ' p hp : ContinuousOn (fun t => Φ' t p) (uIcc 0 1)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => Φ t p) MeasureTheory.volume 0 1 := (by rw [hu]; exact hs hcΦ p hp : ContinuousOn (fun t => Φ t p) (uIcc 0 1)).intervalIntegrable
  have h1 : ∫ t in (0 : ℝ)..1, (Φ' t p + LL m (ζ 0) p * Φ t p) = rr m (ζ 0) (ζ 1) p * kk m (ζ 1) (l 1) p - rr m (ζ 0) (ζ 0) p * kk m (ζ 0) (l 0) p := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => rr m (ζ 0) (ζ t) p * kk m (ζ t) (l t) p) (fun t ht => ?_) (hi1.add (hi2.const_mul _))
    rw [hu] at ht
    refine (form_dt m (H.dz t ht) (H.dl t ht) (hG p hp t ht) (H.reg t ht)).congr_deriv ?_
    simp only [Φ, Φ']; ring
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul, rr_self m (hG p hp 0 h0).ne, one_mul] at h1
  have h2 : NN m ζ l ξ p = ∫ t in (0 : ℝ)..1, Φ t p := rfl
  rw [h2, ← h1]; ring

end DNPOS
