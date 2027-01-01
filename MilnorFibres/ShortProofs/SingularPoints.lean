/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ToDApply

@[expose] public section

/-!
# Lemma 7.12: polynomials with an `A₃` point

HAND PROOF

**Statement.** Let `k = s - 1 ≥ 2`, let `x ≠ 0` be a point of `E`, and let `u_1, …, u_k` be homogeneous polynomials on `E` that are `0` at `x` and whose differentials at `x` are linearly independent.
Let `a, b, c, c_i` be polynomials on `E` that are not `0` at `x`. Then
`a u_1² + b u_1 u_2² + ∑_{i ≥ 3} c_i u_i²` and, for `k ≥ 3`, `a u_1 u_2 + b u_1 u_3² + c u_2 u_3² + ∑_{i ≥ 4} c_i u_i²` have an `A₃` point at `x`.

**Proof.** By Euler's formula `du_i(x)` is `0` on the vector `x`. So the `u_i` are local coordinates of a complement `T` of `ℂx` at `0`, and `a, b, c, c_i` are units there. We have
`a u_1² + b u_1 u_2² = a (u_1 + (b/2a) u_2²)² - (b²/4a) u_2⁴` and
`a u_1 u_2 + b u_1 u_3² + c u_2 u_3² = a (u_1 + (c/a) u_3²)(u_2 + (b/a) u_3²) - (bc/a) u_3⁴`.
A product of two coordinates is a sum of two squares of coordinates. We put roots of the units into the coordinates and get the normal form.

FIDELITY STATEMENT

**The Lean statement and the text.** `make_a3` has both forms.
* `E` is the space `ℂ^(k+1)` of functions on `Fin (k + 1)`: a basis of `E` is chosen. The polynomials are `MvPolynomial (Fin (k + 1)) ℂ`.
* `u 0, u 1, …` are the `u_1, u_2, …` of the text, and `d i` is `c_{i+1}`.
* `A3Point T F x` is the definition of the text, with the number `j` in the place of the number 1. "Holomorphic coordinates of `T` at `0`" are `k = dim T` analytic functions that are `0` at `0` and have linearly independent
  differentials there; by the inverse function theorem this is the same.
* The text fixes one complement `T`. The Lean statement has every complement `T`.
* The text supposes that `a, b, c, c_i` and the whole polynomial are homogeneous and that the degrees of the `u_i` are positive. The Lean statement does not need these hypotheses, so it is stronger.

READER VERDICTS

* `make_a3` (Lemma 7.12)
  AI reader verdict: STRONGER than the printed Lemma 7.12: both forms, for each complement T; no homogeneity of the coefficients or of the polynomial is needed; E = C^(k+1) in coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MilnorFibres.SingularPoints
open MvPolynomial Topology Filter

/-- `F` has an `A₃` point at `x`, for the complement `T` of the line `ℂx`: there are holomorphic coordinates `z_1, …, z_k` of `T` at `0`
(`k = dim T ≥ 2` analytic functions, `0` at `0`, with linearly independent differentials at `0`) with
`F(x + y) = z_j ^ 4 + ∑_{i ≠ j} z_i ^ 2` for `y ∈ T` near `0`; `j` is the coordinate with the number 1 of the text. -/
def A3Point {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : Submodule ℂ V) (F : V → ℂ) (x : V) : Prop :=
  ∃ (k : ℕ) (z : Fin k → T → ℂ) (j : Fin k), 2 ≤ k ∧ k = Module.finrank ℂ T ∧ (∀ i, AnalyticAt ℂ (z i) 0 ∧ z i 0 = 0) ∧
    LinearIndependent ℂ (fun i => fderiv ℂ (z i) 0) ∧ ∀ᶠ y : T in 𝓝 0, F (x + y) = z j y ^ 4 + ∑ i ∈ Finset.univ.erase j, z i y ^ 2

/-- functions on `V` whose differentials vanish on the line give coordinates of each complement of the line -/
theorem a3_on_complement {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {F : V → ℂ} {x : V} (hx : x ≠ 0) (h : PLUF.IsA3At F x)
    (T : Submodule ℂ V) (hT : IsCompl (ℂ ∙ x) T) : A3Point T F x := by
  obtain ⟨k, z, j, hk, hkV, hz, hli, hF⟩ := h
  have hc : ContinuousAt (fun y : T => x + (y : V)) 0 := by fun_prop
  have h0 : x + ((0 : T) : V) = x := by simp
  have hana : AnalyticAt ℂ (fun y : T => x + (y : V)) 0 := analyticAt_const.add (T.subtypeL.analyticAt 0)
  have hd : HasFDerivAt (fun y : T => x + (y : V)) T.subtypeL 0 := T.subtypeL.hasFDerivAt.const_add x
  have hfd : ∀ i, fderiv ℂ (fun y : T => z i (x + (y : V))) 0 = (fderiv ℂ (z i) x).comp T.subtypeL := fun i => by
    have h1 : HasFDerivAt (z i) (fderiv ℂ (z i) x) (x + ((0 : T) : V)) := by rw [h0]; exact (hz i).1.differentiableAt.hasFDerivAt
    exact (h1.comp (0 : T) hd).fderiv
  refine ⟨k, fun i y => z i (x + (y : V)), j, hk, ?_, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := Submodule.finrank_add_eq_of_isCompl hT
    rw [finrank_span_singleton hx] at h1
    omega
  · have h1 : AnalyticAt ℂ (z i) (x + ((0 : T) : V)) := by rw [h0]; exact (hz i).1
    exact AnalyticAt.comp (g := z i) (f := fun y : T => x + (y : V)) h1 hana
  · change z i (x + ((0 : T) : V)) = 0
    rw [h0]; exact (hz i).2.1
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc0
    refine hli c (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.1 (show v ∈ (ℂ ∙ x) ⊔ T by rw [hT.sup_eq_top]; trivial)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have h1 := congrArg (fun L : T →L[ℂ] ℂ => L ⟨t, ht⟩) hc0
    simp only [hfd, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearMap.zero_apply] at h1
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, (hz _).2.2, smul_zero, zero_add, ContinuousLinearMap.zero_apply, Finset.sum_const_zero]
    exact h1
  · rw [← h0] at hF
    exact hc.eventually hF

/-- **Lemma 7.12.** -/
theorem make_a3 {k : ℕ} (hk : 2 ≤ k) {x : Fin (k + 1) → ℂ} (hx : x ≠ 0) (u : Fin k → MvPolynomial (Fin (k + 1)) ℂ) (e : Fin k → ℕ)
    (hu : ∀ i, (u i).IsHomogeneous (e i)) (hu0 : ∀ i, eval x (u i) = 0) (hli : LinearIndependent ℂ fun i => fderiv ℂ (fun y : Fin (k + 1) → ℂ => eval y (u i)) x)
    (a b c : MvPolynomial (Fin (k + 1)) ℂ) (d : Fin k → MvPolynomial (Fin (k + 1)) ℂ) (ha : eval x a ≠ 0) (hb : eval x b ≠ 0) (hc : eval x c ≠ 0) (hd : ∀ i, eval x (d i) ≠ 0)
    (T : Submodule ℂ (Fin (k + 1) → ℂ)) (hT : IsCompl (ℂ ∙ x) T) :
    -- the first form
    A3Point T (fun y => eval y (a * u ⟨0, by omega⟩ ^ 2 + b * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin k => 2 ≤ (i : ℕ)), d i * u i ^ 2)) x ∧
    -- the second form
    ∀ h3 : 3 ≤ k, A3Point T (fun y => eval y (a * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ + b * u ⟨0, by omega⟩ * u ⟨2, by omega⟩ ^ 2 + c * u ⟨1, by omega⟩ * u ⟨2, by omega⟩ ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => 3 ≤ (i : ℕ)), d i * u i ^ 2)) x := by
  have hux : ∀ i, PLUF.gr (u i) x ⬝ᵥ x = 0 := fun i => by rw [PLUF.euler (hu i), hu0, mul_zero]
  have hli' : LinearIndependent ℂ fun i => PLUF.gr (u i) x := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro r hr
    refine hli r ?_
    simp only [PLUF.ev_fd']
    have h1 := congrArg (PLUF.toD (s := k + 1)) hr
    simpa only [map_sum, map_smul, map_zero] using h1
  constructor
  · refine a3_on_complement hx ?_ T hT
    have h1 := PLUF.form1 u (by simp) hu0 hux hli' ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) a b d ha hb fun i _ _ => hd i
    convert h1 using 3 with y
    have h2 : ((Finset.univ : Finset (Fin k)).erase ⟨1, by omega⟩).erase ⟨0, by omega⟩ = Finset.univ.filter fun i : Fin k => 2 ≤ (i : ℕ) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true, ne_eq, Fin.ext_iff]; omega
    rw [h2, Finset.sum_congr rfl fun i _ => mul_comm (d i) (u i ^ 2)]
    ring
  · intro h3
    refine a3_on_complement hx ?_ T hT
    have h1 := PLUF.form2 u (by simp) hu0 hux hli' ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp) (by simp) a b c d ha hb hc fun i _ _ _ => hd i
    convert h1 using 3 with y
    have h2 : (((Finset.univ : Finset (Fin k)).erase ⟨2, by omega⟩).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ = Finset.univ.filter fun i : Fin k => 3 ≤ (i : ℕ) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true, ne_eq, Fin.ext_iff]; omega
    rw [h2, Finset.sum_congr rfl fun i _ => mul_comm (d i) (u i ^ 2)]
    ring

end MilnorFibres.SingularPoints
end
