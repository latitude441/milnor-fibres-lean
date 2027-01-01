/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Positivity on a cone, and polynomials whose derivative divides them at each root

HAND PROOF. (1) `exists_pos_add_mul`: let `X` be compact, `F` and `r` continuous, `r ≥ 0`, and `F > 0` at the zeros of `r`. Then `F + b r > 0` on `X` for some `b > 0`. The open sets `{F + k r > 0}`, `k` a natural number, increase and cover `X`, so one `k` is enough; take `b = k + 1`.
(2) `good_form_on_cone`: let `f₀, f₁, r` be continuous and homogeneous of the same degree on a closed cone `S`, with `r ≥ 0`, `f₀ ≥ 0` where `r = 0`, and `f₁ > 0` where `r = f₀ = 0`. Then `f₀ + ε f₁ + β r > 0` on `S ∖ {0}` for some `ε, β > 0`. Apply (1) on the zeros of `r` in the unit sphere of `S`: this gives
`f₁ + M f₀ > 0` there, and `ε = 1/M`. Apply (1) again on the whole unit sphere of `S` for `β`. Homogeneity gives the other points.
(3) `root_unique_of_deriv_roots`: let `P` be a complex polynomial with `P' ≠ 0` such that each root of `P'` is a root of `P`. Then `P'` has at most one root. At a common root the multiplicity in `P` is one more than in `P'`, so `deg P' + (number of the distinct roots of P') ≤ deg P = deg P' + 1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace DNPOS

theorem exists_pos_add_mul {X : Type*} [TopologicalSpace X] [CompactSpace X] (F r : X → ℝ)
    (hF : Continuous F) (hr : Continuous r) (hr0 : ∀ x, 0 ≤ r x) (h : ∀ x, r x = 0 → 0 < F x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, 0 < F x + b * r x := by
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover (fun k : ℕ => {x : X | 0 < F x + (k : ℝ) * r x})
    (fun k => isOpen_lt continuous_const (hF.add (continuous_const.mul hr)))
    (by
      intro x _
      rw [Set.mem_iUnion]
      rcases (hr0 x).eq_or_lt with h0 | h0
      · exact ⟨0, by simpa using h x h0.symm⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt (-F x / r x)
        refine ⟨k, ?_⟩
        have := (div_lt_iff₀ h0).mp hk
        show 0 < F x + (k : ℝ) * r x
        linarith)
    (by
      refine Monotone.directed_le ?_
      intro a b hab x hx
      have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
      have h2 : 0 < F x + (a : ℝ) * r x := hx
      show 0 < F x + (b : ℝ) * r x
      nlinarith [hr0 x, mul_le_mul_of_nonneg_right h1 (hr0 x)])
  refine ⟨k + 1, by positivity, fun x => ?_⟩
  have h2 : 0 < F x + (k : ℝ) * r x := hk (Set.mem_univ x)
  nlinarith [hr0 x]

theorem good_form_on_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (S : Set E) (hS : IsClosed S) (hcone : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S)
    (D : ℕ) (f₀ f₁ r : E → ℝ) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hr : Continuous r)
    (hom₀ : ∀ x, ∀ t : ℝ, 0 < t → f₀ (t • x) = t ^ D * f₀ x)
    (hom₁ : ∀ x, ∀ t : ℝ, 0 < t → f₁ (t • x) = t ^ D * f₁ x)
    (homr : ∀ x, ∀ t : ℝ, 0 < t → r (t • x) = t ^ D * r x)
    (hr0 : ∀ x, 0 ≤ r x)
    (h0 : ∀ x ∈ S, x ≠ 0 → r x = 0 → 0 ≤ f₀ x)
    (h1 : ∀ x ∈ S, x ≠ 0 → r x = 0 → f₀ x = 0 → 0 < f₁ x) :
    ∃ ε β : ℝ, 0 < ε ∧ 0 < β ∧ ∀ x ∈ S, x ≠ 0 → 0 < f₀ x + ε * f₁ x + β * r x := by
  have hX : IsCompact (S ∩ Metric.sphere (0 : E) 1) := (isCompact_sphere 0 1).inter_left hS
  have hX0 : IsCompact ((S ∩ Metric.sphere (0 : E) 1) ∩ {x | r x = 0}) :=
    hX.inter_right (isClosed_eq hr continuous_const)
  have hne : ∀ x ∈ Metric.sphere (0 : E) 1, x ≠ 0 := by
    intro x hx h
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx
    exact zero_ne_one hx
  have := isCompact_iff_compactSpace.mp hX
  have := isCompact_iff_compactSpace.mp hX0
  obtain ⟨M, hM, hM'⟩ := exists_pos_add_mul
    (fun x : ((S ∩ Metric.sphere (0 : E) 1) ∩ {x | r x = 0} : Set E) => f₁ x) (fun x => f₀ x)
    (hf₁.comp continuous_subtype_val) (hf₀.comp continuous_subtype_val)
    (fun x => h0 x x.2.1.1 (hne x x.2.1.2) x.2.2)
    (fun x hx => h1 x x.2.1.1 (hne x x.2.1.2) x.2.2 hx)
  obtain ⟨β, hβ, hβ'⟩ := exists_pos_add_mul
    (fun x : (S ∩ Metric.sphere (0 : E) 1 : Set E) => f₀ x + M⁻¹ * f₁ x) (fun x => r x)
    ((hf₀.add (continuous_const.mul hf₁)).comp continuous_subtype_val)
    (hr.comp continuous_subtype_val) (fun x => hr0 x)
    (fun x hx => by
      have h2 := hM' ⟨x, x.2, hx⟩
      have h3 : f₀ x + M⁻¹ * f₁ x = M⁻¹ * (f₁ x + M * f₀ x) := by field_simp; ring
      show 0 < f₀ x + M⁻¹ * f₁ x
      rw [h3]
      exact mul_pos (inv_pos.mpr hM) h2)
  refine ⟨M⁻¹, β, inv_pos.mpr hM, hβ, fun x hx hx0 => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hy : (‖x‖⁻¹ • x) ∈ S ∩ Metric.sphere (0 : E) 1 := by
    refine ⟨hcone x hx _ (inv_pos.mpr hn), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h4 := hβ' ⟨_, hy⟩
  simp only [hom₀ x _ (inv_pos.mpr hn), hom₁ x _ (inv_pos.mpr hn), homr x _ (inv_pos.mpr hn)] at h4
  have h5 : (0 : ℝ) < ‖x‖⁻¹ ^ D := pow_pos (inv_pos.mpr hn) D
  have h6 : 0 < ‖x‖⁻¹ ^ D * (f₀ x + M⁻¹ * f₁ x + β * r x) := by nlinarith [h4]
  exact (mul_pos_iff_of_pos_left h5).mp h6

open Polynomial

theorem root_unique_of_deriv_roots (P : ℂ[X]) (hT : derivative P ≠ 0)
    (h : ∀ a, (derivative P).IsRoot a → P.IsRoot a) :
    ∀ a b, (derivative P).IsRoot a → (derivative P).IsRoot b → a = b := by
  have hP : P ≠ 0 := by rintro rfl; simp at hT
  have hcount : (derivative P).roots.card + (derivative P).roots.toFinset.card ≤ P.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq (derivative P).roots, ← Multiset.toFinset_sum_count_eq P.roots,
      Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    calc ∑ a ∈ (derivative P).roots.toFinset, ((derivative P).roots.count a + 1)
        ≤ ∑ a ∈ (derivative P).roots.toFinset, P.roots.count a := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha' : (derivative P).IsRoot a := (mem_roots hT).mp (Multiset.mem_toFinset.mp ha)
          have h1 := derivative_rootMultiplicity_of_root (h a ha')
          have h2 := (rootMultiplicity_pos hP).mpr (h a ha')
          rw [count_roots, count_roots]
          omega
      _ ≤ ∑ a ∈ P.roots.toFinset, P.roots.count a := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [Multiset.mem_toFinset] at ha ⊢
          exact (mem_roots hP).mpr (h a ((mem_roots hT).mp ha))
  rw [IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree, natDegree_derivative] at hcount
  have hd : (derivative P).roots.toFinset.card ≤ 1 := by omega
  intro a b ha hb
  exact Finset.card_le_one.mp hd a (Multiset.mem_toFinset.mpr ((mem_roots hT).mpr ha)) b
    (Multiset.mem_toFinset.mpr ((mem_roots hT).mpr hb))

end DNPOS
