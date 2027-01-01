/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.MonoSpan
public import Library.MilnorTools.EvalZeroOfHom

@[expose] public section

/-!
# Relations of low degree between three forms in three variables

HAND PROOF. (1) `low`: an element of degree `b < a` in an ideal that forms of degree `a` generate is 0: take the part of degree `b` of a representation. (2) `no_syz`: three forms `N_i` of degree `a` in three variables with 0 as the only common zero are a regular sequence. Let `∑ N_i η_i = 0` with `η_i` of degree `b < a`. Regularity puts `η_2` in the ideal `(N_0, N_1)`, so `η_2 = 0` by (1); then `η_1 = 0` and `η_0 = 0` in the same way. (3) `kos`: let `f` divide `det(dq, dP, df)`, and put
`w = a q dP - b P dq`. By the Euler relations for `q`, `P`, `f` each entry of the cross product `K = df × w` is a multiple of `f`: `K = f η` with forms `η_l` of degree `a + b - 2 < n - 1`. As `∑ ∂_l f · K_l = 0`, also `∑ ∂_l f · η_l = 0`. The partial derivatives of `f` have 0 as the only common zero, so (2) gives `η = 0`, that is `df × w = 0`. The Euler relations also give `∑ x_l w_l = 0`. With the Euler relation `∑ x_l ∂_l f = n f` this gives `n f w_l = 0`, so `w = 0`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

variable {s : ℕ}

/-- the minor `a b c` of three vectors -/
def mn {K : Type} [CommRing K] {s : ℕ} (A B C : Fin s → K) (a b c : Fin s) : K := A a * (B b * C c - B c * C b) - A b * (B a * C c - B c * C a) + A c * (B a * C b - B b * C a)

/-- the gradient as a vector of polynomials -/
def dP (P : PS s) : Fin s → PS s := fun l => pderiv l P

theorem ev_mn (P Q T : PS s) (x : Fin s → ℂ) (a b c : Fin s) : eval x (mn (dP P) (dP Q) (dP T) a b c) = mn (gr P x) (gr Q x) (gr T x) a b c := by
  simp [mn, dP, gr]

/-- a homogeneous element of low degree in an ideal of forms of a higher degree is 0 -/
theorem low {κ : Type} [Fintype κ] {p : κ → PS s} {a b : ℕ} (hp : ∀ i, (p i).IsHomogeneous a) (hab : b < a) {f : PS s} (hf : f.IsHomogeneous b) (h : f ∈ Ideal.span (Set.range p)) : f = 0 := by
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h
  rw [← homogeneousComponent_eq_self hf, ← hg, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨g', h1, h2⟩ := comp_mul (hp i) (g i) b
  rcases h2 with h2 | ⟨e, he, h2⟩
  · rw [h1, h2, zero_mul]
  · omega

/-- three forms of degree `a` in three variables with the only common zero 0 have no relation of a degree below `a` -/
theorem no_syz {N η : Fin 3 → PS 3} {a b : ℕ} (hN : ∀ i, (N i).IsHomogeneous a) (hz : ∀ y : Fin 3 → ℂ, (∀ i, eval y (N i) = 0) → y = 0) (hη : ∀ i, (η i).IsHomogeneous b) (hab : b < a)
    (h : N 0 * η 0 + N 1 * η 1 + N 2 * η 2 = 0) : ∀ i, η i = 0 := by
  have hr := VI97.isReg_of_zero (θ := N) (by omega) hN hz
  have hJ : ∀ k, FCKOSZ.Jc N k ≤ Ideal.span (Set.range N) := fun k => Ideal.span_mono (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)
  have m0 : ∀ k, 0 < k → N 0 ∈ FCKOSZ.Jc N k := fun k hk => Ideal.subset_span ⟨0, by simpa using hk, rfl⟩
  have m1 : N 1 ∈ FCKOSZ.Jc N 2 := Ideal.subset_span ⟨1, by simp, rfl⟩
  have e2 : η 2 = 0 := by
    refine low hN hab (hη 2) (hJ 2 (hr 2 (η 2) ?_))
    have : N 2 * η 2 = -(η 0 * N 0 + η 1 * N 1) := by linear_combination h
    rw [this]
    exact neg_mem (add_mem (Ideal.mul_mem_left _ _ (m0 2 (by norm_num))) (Ideal.mul_mem_left _ _ m1))
  have e1 : η 1 = 0 := by
    refine low hN hab (hη 1) (hJ 1 (hr 1 (η 1) ?_))
    have : N 1 * η 1 = -(η 0 * N 0) := by rw [e2] at h; linear_combination h
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ (m0 1 (by norm_num)))
  have e0 : η 0 = 0 := by
    have h1 := hr 0 (η 0) (by
      have : N 0 * η 0 = 0 := by rw [e2, e1] at h; linear_combination h
      rw [this]; exact zero_mem _)
    have h2 : FCKOSZ.Jc N ((0 : Fin 3) : ℕ) = ⊥ := FCKOSZ.Jc_zero N
    rw [h2] at h1
    exact h1
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- let `f` be a form of degree `n` in 3 variables with the only critical point 0, and `q`, `P` forms of degrees `a`, `b` with `a + b ≤ n`. If `f` divides the Jacobian determinant of `q, P, f`, then `q^b` and `P^a` are proportional: `a q dP = b P dq` -/
theorem kos {q P f : PS 3} {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ n) (hq : q.IsHomogeneous a) (hP : P.IsHomogeneous b) (hf : f.IsHomogeneous n) (hc : Crit0 f) (h0 : f ≠ 0)
    (hdvd : f ∣ mn (dP q) (dP P) (dP f) 0 1 2) : ∀ l, (a : PS 3) * q * pderiv l P = (b : PS 3) * P * pderiv l q := by
  have Ef := hf.sum_X_mul_pderiv
  have Eq := hq.sum_X_mul_pderiv
  have EP := hP.sum_X_mul_pderiv
  rw [Fin.sum_univ_three, nsmul_eq_mul] at Ef Eq EP
  obtain ⟨T, hT⟩ := hdvd
  simp only [mn, dP] at hT
  let w : Fin 3 → PS 3 := fun l => (a : PS 3) * q * pderiv l P - (b : PS 3) * P * pderiv l q
  let K : Fin 3 → PS 3 := ![pderiv 1 f * w 2 - pderiv 2 f * w 1, pderiv 2 f * w 0 - pderiv 0 f * w 2, pderiv 0 f * w 1 - pderiv 1 f * w 0]
  have hNd : ∀ l, (pderiv l f).IsHomogeneous (n - 1) := fun l => hf.pderiv
  have hw : ∀ l, (w l).IsHomogeneous (a + b - 1) := by
    intro l
    have h1 : ((a : PS 3) * q * pderiv l P).IsHomogeneous (a + b - 1) := by
      have := ((isHomogeneous_C (Fin 3) (a : ℂ)).mul hq).mul (hP.pderiv (i := l))
      rw [map_natCast] at this
      rwa [show 0 + a + (b - 1) = a + b - 1 by omega] at this
    have h2 : ((b : PS 3) * P * pderiv l q).IsHomogeneous (a + b - 1) := by
      have := ((isHomogeneous_C (Fin 3) (b : ℂ)).mul hP).mul (hq.pderiv (i := l))
      rw [map_natCast] at this
      rwa [show 0 + b + (a - 1) = a + b - 1 by omega] at this
    exact h1.sub h2
  have hK : ∀ l, (K l).IsHomogeneous (n - 1 + (a + b - 1)) := by
    intro l
    fin_cases l
    · exact ((hNd 1).mul (hw 2)).sub ((hNd 2).mul (hw 1))
    · exact ((hNd 2).mul (hw 0)).sub ((hNd 0).mul (hw 2))
    · exact ((hNd 0).mul (hw 1)).sub ((hNd 1).mul (hw 0))
  have hKd : ∀ l, f ∣ K l := by
    intro l
    fin_cases l
    · refine ⟨(n : PS 3) * (pderiv 1 q * pderiv 2 P - pderiv 2 q * pderiv 1 P) - T * X 0, ?_⟩
      change pderiv 1 f * w 2 - pderiv 2 f * w 1 = _
      simp only [w]
      linear_combination (pderiv 1 q * pderiv 2 P - pderiv 2 q * pderiv 1 P) * Ef - X 0 * hT + (pderiv 1 P * pderiv 2 f - pderiv 2 P * pderiv 1 f) * Eq + (pderiv 2 q * pderiv 1 f - pderiv 1 q * pderiv 2 f) * EP
    · refine ⟨(n : PS 3) * (pderiv 2 q * pderiv 0 P - pderiv 0 q * pderiv 2 P) - T * X 1, ?_⟩
      change pderiv 2 f * w 0 - pderiv 0 f * w 2 = _
      simp only [w]
      linear_combination (pderiv 2 q * pderiv 0 P - pderiv 0 q * pderiv 2 P) * Ef - X 1 * hT + (pderiv 2 P * pderiv 0 f - pderiv 0 P * pderiv 2 f) * Eq + (pderiv 0 q * pderiv 2 f - pderiv 2 q * pderiv 0 f) * EP
    · refine ⟨(n : PS 3) * (pderiv 0 q * pderiv 1 P - pderiv 1 q * pderiv 0 P) - T * X 2, ?_⟩
      change pderiv 0 f * w 1 - pderiv 1 f * w 0 = _
      simp only [w]
      linear_combination (pderiv 0 q * pderiv 1 P - pderiv 1 q * pderiv 0 P) * Ef - X 2 * hT + (pderiv 0 P * pderiv 1 f - pderiv 1 P * pderiv 0 f) * Eq + (pderiv 1 q * pderiv 0 f - pderiv 0 q * pderiv 1 f) * EP
  have hη : ∀ l, ∃ η : PS 3, K l = f * η ∧ η.IsHomogeneous (a + b - 2) := by
    intro l
    obtain ⟨η, h1⟩ := hKd l
    by_cases hz : K l = 0
    · exact ⟨0, by rw [hz, mul_zero], isHomogeneous_zero _ _ _⟩
    · obtain ⟨u, v, huv, h2, h3⟩ := fac_hom (hK l) hz h1
      have : u = n := h2.inj_right hf h0
      exact ⟨η, h1, by rwa [show a + b - 2 = v by omega]⟩
  choose η h1 h2 using hη
  have h3 : pderiv 0 f * η 0 + pderiv 1 f * η 1 + pderiv 2 f * η 2 = 0 := by
    have h4 : f * (pderiv 0 f * η 0 + pderiv 1 f * η 1 + pderiv 2 f * η 2) = 0 := by
      have e0 := h1 0
      have e1 := h1 1
      have e2 := h1 2
      change pderiv 1 f * w 2 - pderiv 2 f * w 1 = _ at e0
      change pderiv 2 f * w 0 - pderiv 0 f * w 2 = _ at e1
      change pderiv 0 f * w 1 - pderiv 1 f * w 0 = _ at e2
      linear_combination -(pderiv 0 f) * e0 - pderiv 1 f * e1 - pderiv 2 f * e2
    exact (mul_eq_zero.1 h4).resolve_left h0
  have h4 := no_syz (N := fun l => pderiv l f) (η := η) hNd (fun y hy => hc y (funext hy)) h2 (by omega) h3
  have hK0 : ∀ l, K l = 0 := fun l => by rw [h1, h4, mul_zero]
  have k0 : pderiv 1 f * w 2 - pderiv 2 f * w 1 = 0 := hK0 0
  have k1 : pderiv 2 f * w 0 - pderiv 0 f * w 2 = 0 := hK0 1
  have k2 : pderiv 0 f * w 1 - pderiv 1 f * w 0 = 0 := hK0 2
  have hXw : X 0 * w 0 + X 1 * w 1 + X 2 * w 2 = 0 := by
    simp only [w]
    linear_combination (a : PS 3) * q * EP - (b : PS 3) * P * Eq
  have hn0 : (n : PS 3) * f ≠ 0 := mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) h0
  intro l
  have hwl : w l = 0 := by
    refine (mul_eq_zero.1 (?_ : ((n : PS 3) * f) * w l = 0)).resolve_left hn0
    fin_cases l
    · change (n : PS 3) * f * w 0 = 0
      linear_combination (-w 0) * Ef + pderiv 0 f * hXw + X 2 * k1 - X 1 * k2
    · change (n : PS 3) * f * w 1 = 0
      linear_combination (-w 1) * Ef + pderiv 1 f * hXw + X 0 * k2 - X 2 * k0
    · change (n : PS 3) * f * w 2 = 0
      linear_combination (-w 2) * Ef + pderiv 2 f * hXw + X 1 * k0 - X 0 * k1
  exact sub_eq_zero.1 hwl

end PLUF

end
