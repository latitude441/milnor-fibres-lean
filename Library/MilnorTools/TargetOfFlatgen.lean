/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.SharpRealOfOne
public import Library.MilnorTools.TargetOfFlat

@[expose] public section

/-!
# The product of the flat structure of a reflection group is associative

HAND PROOF. For a real reflection group with the roots `a_s` let `u ⋆ v = ∑_s a_s(u) a_s(v)/a_s(x) a_s` at a point `x` on no mirror. `star_assoc` says that the operators `v ↦ u ⋆ v` commute.
(1) `u ⋆ (v ⋆ w) - v ⋆ (u ⋆ w)` is a double sum over pairs `(s, s')` of numbers `c(s, s')/(a_s(x) a_s'(x))`, where `c(s, s')` has the factors `a_s(u) a_s'(v) - a_s(v) a_s'(u)`, `a_s'(w)` and `(a_s, a_s')`; it is 0 for `s = s'`.
(2) `line_pf_sum`: take a vector `z` with `a_s(z) ≠ 0` and `a_s(z) a_s'(x) ≠ a_s'(z) a_s(x)` for `s ≠ s'`. It exists (`exists_line`), because a product of polynomials that are not 0 is not 0, and two different reflections have independent roots (`rt_indep`). Partial fractions on the line `x + t z` show that the double sum is 0 if for each `s` the sum over `s'` of `(c(s, s') + c(s', s))/(a_s(z) a_s'(x) - a_s'(z) a_s(x))` is 0.
(3) For a fixed `s = t` let `y` be the point of this line on the mirror of `t`. The denominator is `a_t(z) a_s'(y)`. So the sum is a multiple of the sum of `mirror_sum`.
(4) `mirror_sum`: the summand is an even function `T` of the root, and `T(t b) = -T(b)`, because `y` is on the mirror of `t` and the other factors do not change or change the sign. The reflection `t` permutes the roots up to sign (`sum_refs_conj`). So the sum is equal to its negative, and it is 0.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace N3LAST

namespace FEX

open MvPolynomial FCKOSZ

section

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- Partial fractions on a line, summed over the pairs. -/
theorem line_pf_sum {ι : Type} (R : Finset ι) (α β : ι → ℂ) (c : ι → ι → ℂ)
    (hα : ∀ s ∈ R, α s ≠ 0)
    (hΔ : ∀ s ∈ R, ∀ s' ∈ R, s ≠ s' → β s * α s' - β s' * α s ≠ 0)
    (hc : ∀ s ∈ R, c s s = 0)
    (hm : ∀ s ∈ R, ∑ s' ∈ R, (c s s' + c s' s) / (β s * α s' - β s' * α s) = 0) :
    ∑ s ∈ R, ∑ s' ∈ R, c s s' / (α s * α s') = 0 := by
  have key : ∀ s ∈ R, ∀ s' ∈ R, c s s' / (α s * α s') =
      β s / α s * (c s s' / (β s * α s' - β s' * α s)) + β s' / α s' * (c s s' / (β s' * α s - β s * α s')) := by
    intro s hs s' hs'
    rcases eq_or_ne s s' with h | h
    · rw [← h, hc s hs]; simp
    · have h1 := hα s hs
      have h2 := hα s' hs'
      have h3 := hΔ s hs s' hs' h
      have e4 : β s' * α s - β s * α s' = -(β s * α s' - β s' * α s) := by ring
      rw [e4]
      obtain ⟨D, hD⟩ : ∃ D : ℂ, D = β s * α s' - β s' * α s := ⟨_, rfl⟩
      rw [← hD] at h3 ⊢
      field_simp
      subst hD
      ring
  calc ∑ s ∈ R, ∑ s' ∈ R, c s s' / (α s * α s')
      = ∑ s ∈ R, ∑ s' ∈ R, (β s / α s * (c s s' / (β s * α s' - β s' * α s)) +
          β s' / α s' * (c s s' / (β s' * α s - β s * α s'))) :=
        Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => key s hs s' hs'
    _ = ∑ s ∈ R, ∑ s' ∈ R, β s / α s * (c s s' / (β s * α s' - β s' * α s)) +
        ∑ s ∈ R, ∑ s' ∈ R, β s' / α s' * (c s s' / (β s' * α s - β s * α s')) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ s ∈ R, ∑ s' ∈ R, β s / α s * (c s s' / (β s * α s' - β s' * α s)) +
        ∑ s ∈ R, ∑ s' ∈ R, β s / α s * (c s' s / (β s * α s' - β s' * α s)) := by
        congr 1
        exact Finset.sum_comm
    _ = ∑ s ∈ R, β s / α s * ∑ s' ∈ R, (c s s' + c s' s) / (β s * α s' - β s' * α s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ => by ring
    _ = 0 := Finset.sum_eq_zero fun s hs => by rw [hm s hs, mul_zero]

/-- A sum of an even function of the roots does not change when the group moves the roots. -/
theorem sum_refs_conj (hr : ReflRep ρ) (f : (Fin n → ℝ) → ℂ) (hf : ∀ b, f (-b) = f b) (g : G) :
    ∑ s ∈ refs ρ, f (rt ρ s) = ∑ s ∈ refs ρ, f ((ρ g).mulVec (rt ρ s)) := by
  symm
  refine Finset.sum_bij (fun s _ => g * s * g⁻¹) (fun s hs => refs_conj hr.orth hs g) (fun a _ b _ h => by simpa using h)
    (fun s hs => ⟨g⁻¹ * s * g, ?_, by group⟩) fun s hs => ?_
  · have := refs_conj hr.orth hs g⁻¹; rwa [inv_inv] at this
  · have h5 := refl_conj hr.orth (rt_spec hs) g
    have h6 := refs_conj hr.orth hs g
    obtain ⟨k, hk⟩ := refl_prop (rt_spec h6) h5
    have hk2 : k * k = 1 := by
      have h7 := h5.1
      rw [hk, dotProduct_smul, smul_dotProduct, (rt_spec h6).1] at h7
      simp only [smul_eq_mul] at h7
      linear_combination (1 / 2 : ℝ) * h7
    rcases mul_self_eq_one_iff.1 hk2 with h | h
    · rw [hk, h, one_smul]
    · rw [hk, h, neg_one_smul, hf]

theorem cdot_neg' (b : Fin n → ℝ) (z : Fin n → ℂ) : cdot (-b) z = -cdot b z := by
  unfold cdot
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply]; push_cast; ring

theorem cdot_sub_smul (a b : Fin n → ℝ) (m : ℝ) (z : Fin n → ℂ) :
    cdot (b - m • a) z = cdot b z - (m : ℂ) * cdot a z := by
  unfold cdot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem cdot_sum_smul {ι : Type} (R : Finset ι) (a : Fin n → ℝ) (c : ι → ℂ) (b : ι → Fin n → ℝ) :
    cdot a (fun j => ∑ s ∈ R, c s * (b s j : ℂ)) = ∑ s ∈ R, c s * ((a ⬝ᵥ b s : ℝ) : ℂ) := by
  simp only [cdot, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The sum of step (5): at a point `y` of the mirror of `t`. -/
theorem mirror_sum (hr : ReflRep ρ) {t : G} (ht : t ∈ refs ρ) (y u v w : Fin n → ℂ) (i : Fin n)
    (hy : cdot (rt ρ t) y = 0) :
    ∑ s ∈ refs ρ, ((rt ρ t ⬝ᵥ rt ρ s : ℝ) : ℂ) * (cdot (rt ρ t) u * cdot (rt ρ s) v - cdot (rt ρ t) v * cdot (rt ρ s) u) *
      (cdot (rt ρ s) w * (rt ρ t i : ℂ) - cdot (rt ρ t) w * (rt ρ s i : ℂ)) / cdot (rt ρ s) y = 0 := by
  have h2 := (rt_spec ht).1
  obtain ⟨T, hT⟩ : ∃ T : (Fin n → ℝ) → ℂ, ∀ b, T b =
      ((rt ρ t ⬝ᵥ b : ℝ) : ℂ) * (cdot (rt ρ t) u * cdot b v - cdot (rt ρ t) v * cdot b u) *
        (cdot b w * (rt ρ t i : ℂ) - cdot (rt ρ t) w * (b i : ℂ)) / cdot b y := ⟨_, fun _ => rfl⟩
  have hev : ∀ b, T (-b) = T b := by
    intro b
    rw [hT, hT, cdot_neg', cdot_neg', cdot_neg', cdot_neg', dotProduct_neg, Pi.neg_apply]
    push_cast
    ring
  have hodd : ∀ b, T ((ρ t).mulVec b) = -T b := by
    intro b
    have e : rt ρ t ⬝ᵥ (b - (rt ρ t ⬝ᵥ b) • rt ρ t) = -(rt ρ t ⬝ᵥ b) := by
      rw [dotProduct_sub, dotProduct_smul, h2, smul_eq_mul]; ring
    rw [hT, hT, refl_apply (rt_spec ht) b, cdot_sub_smul, cdot_sub_smul, cdot_sub_smul, cdot_sub_smul, hy, mul_zero, sub_zero, e]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h3 : ∑ s ∈ refs ρ, T (rt ρ s) = ∑ s ∈ refs ρ, T ((ρ t).mulVec (rt ρ s)) := sum_refs_conj hr T hev t
  have h4 : ∑ s ∈ refs ρ, T ((ρ t).mulVec (rt ρ s)) = -∑ s ∈ refs ρ, T (rt ρ s) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => hodd _
  have h5 : ∑ s ∈ refs ρ, T (rt ρ s) = 0 := by linear_combination (1 / 2 : ℂ) * h3 + (1 / 2 : ℂ) * h4
  simpa only [hT] using h5

/-- Two different reflections have independent roots. -/
theorem rt_indep (hr : ReflRep ρ) {s s' : G} (hs : s ∈ refs ρ) (hs' : s' ∈ refs ρ) (hne : s ≠ s') {α α' : ℂ} (hα : α ≠ 0) :
    C α' * rtP (rt ρ s) - C α * rtP (rt ρ s') ≠ 0 := by
  intro h0
  have ev : ∀ z : Fin n → ℂ, α' * cdot (rt ρ s) z - α * cdot (rt ρ s') z = 0 := fun z => by
    have h := congrArg (eval z) h0
    simpa only [map_sub, map_mul, eval_C, eval_rtP, map_zero] using h
  have cc : ∀ a b : Fin n → ℝ, cdot a (fun j => (b j : ℂ)) = ((a ⬝ᵥ b : ℝ) : ℂ) := fun a b => by
    unfold cdot dotProduct; push_cast; rfl
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, rt ρ s' ⬝ᵥ rt ρ s = γ := ⟨_, rfl⟩
  have e1 := (rt_spec hs).1
  have e2 := (rt_spec hs').1
  have h1 := ev (fun j => (rt ρ s j : ℂ))
  have h2 := ev (fun j => (rt ρ s' j : ℂ))
  rw [cc, cc, e1, hγ] at h1
  rw [cc, cc, dotProduct_comm (rt ρ s) (rt ρ s'), hγ, e2] at h2
  push_cast at h1 h2
  have h3 : (γ : ℂ) ^ 2 = 4 := by
    have h : α * ((γ : ℂ) ^ 2 - 4) = 0 := by linear_combination (-(γ : ℂ)) * h1 + 2 * h2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hα
    · linear_combination h
  have h4 : γ ^ 2 = 4 := by exact_mod_cast h3
  have h5 : ∀ j, rt ρ s' j = γ / 2 * rt ρ s j := by
    have hsum : ∑ j, (rt ρ s' j - γ / 2 * rt ρ s j) ^ 2 = 0 := by
      have e : ∑ j, (rt ρ s' j - γ / 2 * rt ρ s j) ^ 2 =
          rt ρ s' ⬝ᵥ rt ρ s' - γ * (rt ρ s' ⬝ᵥ rt ρ s) + γ ^ 2 / 4 * (rt ρ s ⬝ᵥ rt ρ s) := by
        simp only [dotProduct]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, e2, e1, hγ]
      linear_combination (-1 / 2 : ℝ) * h4
    intro j
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (rt ρ s' j - γ / 2 * rt ρ s j)).1 hsum j (Finset.mem_univ j)
    have h7 := pow_eq_zero_iff (two_ne_zero) |>.1 h6
    linarith
  have hv : Matrix.vecMulVec (rt ρ s') (rt ρ s') = Matrix.vecMulVec (rt ρ s) (rt ρ s) := by
    ext j k
    rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, h5 j, h5 k]
    linear_combination (rt ρ s j * rt ρ s k / 4) * h4
  have h8 : ρ s = ρ s' := by rw [(rt_spec hs).2, (rt_spec hs').2, hv]
  exact hne (hr.faithful h8)

/-- A line through `x` in general position. -/
theorem exists_line (hr : ReflRep ρ) (x : Fin n → ℂ) (hx : ∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) :
    ∃ z : Fin n → ℂ, (∀ s ∈ refs ρ, cdot (rt ρ s) z ≠ 0) ∧
      ∀ s ∈ refs ρ, ∀ s' ∈ refs ρ, s ≠ s' → cdot (rt ρ s) z * cdot (rt ρ s') x - cdot (rt ρ s') z * cdot (rt ρ s) x ≠ 0 := by
  classical
  have hP : (∏ s ∈ refs ρ, rtP (rt ρ s)) * ∏ p ∈ (refs ρ ×ˢ refs ρ).filter (fun p : G × G => p.1 ≠ p.2),
      (C (cdot (rt ρ p.2) x) * rtP (rt ρ p.1) - C (cdot (rt ρ p.1) x) * rtP (rt ρ p.2)) ≠ 0 := by
    refine mul_ne_zero mir_ne (Finset.prod_ne_zero_iff.2 fun p hp => ?_)
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact rt_indep hr hp.1.1 hp.1.2 hp.2 (hx p.1 hp.1.1)
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℂ, eval z ((∏ s ∈ refs ρ, rtP (rt ρ s)) *
      ∏ p ∈ (refs ρ ×ˢ refs ρ).filter (fun p : G × G => p.1 ≠ p.2),
        (C (cdot (rt ρ p.2) x) * rtP (rt ρ p.1) - C (cdot (rt ρ p.1) x) * rtP (rt ρ p.2))) ≠ 0 := by
    by_contra hcon
    exact hP (poly_ext fun z => by rw [map_zero]; by_contra h; exact hcon ⟨z, h⟩)
  rw [map_mul, mul_ne_zero_iff] at hz
  refine ⟨z, mir_eval.1 hz.1, fun s hs s' hs' hne => ?_⟩
  have h1 := hz.2
  rw [map_prod, Finset.prod_ne_zero_iff] at h1
  have h2 := h1 (s, s') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, hs'⟩, hne⟩)
  simp only [map_sub, map_mul, eval_C, eval_rtP] at h2
  intro h3
  exact h2 (by linear_combination h3)

/-- **Statement (A).** The operators `v ↦ u ⋆ v` commute at each point on no mirror. -/
theorem star_assoc (hr : ReflRep ρ) : StarAssoc ρ := by
  intro x u v w hx
  obtain ⟨z, hz1, hz2⟩ := exists_line hr x hx
  funext i
  have e1 : ∀ u' v' : Fin n → ℂ, sprod ρ x u' (sprod ρ x v' w) i =
      ∑ s ∈ refs ρ, ∑ s' ∈ refs ρ, cdot (rt ρ s) u' * cdot (rt ρ s') v' * cdot (rt ρ s') w *
        ((rt ρ s ⬝ᵥ rt ρ s' : ℝ) : ℂ) * (rt ρ s i : ℂ) / (cdot (rt ρ s) x * cdot (rt ρ s') x) := by
    intro u' v'
    have e0 : ∀ s : G, cdot (rt ρ s) (sprod ρ x v' w) =
        ∑ s' ∈ refs ρ, cdot (rt ρ s') v' * cdot (rt ρ s') w / cdot (rt ρ s') x * ((rt ρ s ⬝ᵥ rt ρ s' : ℝ) : ℂ) :=
      fun s => cdot_sum_smul (refs ρ) (rt ρ s) (fun s' => cdot (rt ρ s') v' * cdot (rt ρ s') w / cdot (rt ρ s') x)
        (fun s' => rt ρ s')
    show ∑ s ∈ refs ρ, cdot (rt ρ s) u' * cdot (rt ρ s) (sprod ρ x v' w) / cdot (rt ρ s) x * (rt ρ s i : ℂ) = _
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [e0 s, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s' _ => by ring
  have fin := line_pf_sum (refs ρ) (fun s => cdot (rt ρ s) x) (fun s => cdot (rt ρ s) z)
    (fun s s' => (cdot (rt ρ s) u * cdot (rt ρ s') v - cdot (rt ρ s) v * cdot (rt ρ s') u) * cdot (rt ρ s') w *
      ((rt ρ s ⬝ᵥ rt ρ s' : ℝ) : ℂ) * (rt ρ s i : ℂ))
    hx (fun s hs s' hs' h => hz2 s hs s' hs' h) (fun s _ => by ring) ?_
  · rw [e1 u v, e1 v u, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ fin
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  · intro t ht
    have hβ := hz1 t ht
    obtain ⟨y, hy⟩ : ∃ y : Fin n → ℂ, y = x + (-(cdot (rt ρ t) x) / cdot (rt ρ t) z) • z := ⟨_, rfl⟩
    have ey : ∀ s : G, cdot (rt ρ s) y = cdot (rt ρ s) x + -(cdot (rt ρ t) x) / cdot (rt ρ t) z * cdot (rt ρ s) z :=
      fun s => by rw [hy]; exact cdot_add _ _ _ _
    have e3 : ∀ q : ℂ, cdot (rt ρ t) z * (-(cdot (rt ρ t) x) / cdot (rt ρ t) z * q) = -(cdot (rt ρ t) x) * q := fun q => by
      field_simp
    have hy0 : cdot (rt ρ t) y = 0 := by
      have h := e3 1
      rw [mul_one, mul_one] at h
      have h' := ey t
      have h9 : cdot (rt ρ t) z * cdot (rt ρ t) y = 0 := by rw [h', mul_add, mul_comm (-(cdot (rt ρ t) x) / cdot (rt ρ t) z), h]; ring
      exact (mul_eq_zero.1 h9).resolve_left hβ
    have hm := mirror_sum hr ht y u v w i hy0
    rw [← mul_zero (1 / cdot (rt ρ t) z), ← hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have ed : cdot (rt ρ t) z * cdot (rt ρ s') x - cdot (rt ρ s') z * cdot (rt ρ t) x = cdot (rt ρ t) z * cdot (rt ρ s') y := by
      rw [ey s', mul_add, e3]; ring
    rw [ed, dotProduct_comm (rt ρ s') (rt ρ t)]
    ring

end

end FEX

end N3LAST
