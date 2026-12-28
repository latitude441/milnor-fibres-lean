/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 11, item 9: in a finite family of real forms the good ones are the complement of a real hypersurface

PRINTED TEXT (Section 11, item (9)): "More generally, the good forms with real coefficients are the complement of a real hypersurface in a vector space".

HAND PROOF (elimination). Let `b_1, …, b_k` be a basis of the real vector space of the invariant forms of degree `D` with real coefficients, and `P_c = Σ c_k b_k`. Let `P_{c'}` be good. By Hilbert's Nullstellensatz the ideal of the partial derivatives of `P_{c'}` in `ℝ[x]` contains all monomials `x^μ` of one degree `N ≥ 1`, so `x^μ = Σ_i g_{μ,i} ∂_i P_{c'}`, and we can take `g_{μ,i}` homogeneous of degree `N - (D-1)`. With these `g` put `E_μ(c) = Σ_i g_{μ,i} ∂_i P_c`, a form of degree `N` whose coefficients are linear in `c`, and let `δ(c)` be the determinant of the square matrix of these coefficients. Then `δ(c') = 1`. If `δ(c) ≠ 0`, then `P_c` is good: at a common zero `x ∈ ℂ^n` of the partial derivatives all `E_μ(c)` vanish, so all monomials of degree `N` vanish at `x`, and `x = 0`. So the set of the good `c` is the union of the sets `δ ≠ 0` for the polynomials `δ` found in this way. By Hilbert's basis theorem finitely many `δ_1, …, δ_r` are enough. With `R = Σ δ_j²` the good forms are the complement of the zero set of the polynomial `R`, and `R ≠ 0` if there is a good form.

FIDELITY. A real hypersurface is the zero set in a real vector space of a polynomial `R ≠ 0`. `hypersurface` is for any finite family `b` of real forms of degree `D ≥ 2` with one member of the span whose only critical point in `ℂ^n` is `0`; the points of the space are the coefficient vectors `c`. `good_forms_hypersurface` (module `RealGoodForms`) is the case of the invariant forms of `W`. The zero set of `R` can have a smaller dimension than a hypersurface over `ℂ`; the printed sentence is used only for the components of the complement. No cited theorem.

Reader verdicts:
- `hypersurface`: STRONGER, Section 11, item (9), the general form: For any finite family of real forms of one degree; its hypothesis that one member has the only critical point 0 is Theorem 5.1 in the case of the paper.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.RealHypersurface
open MvPolynomial

/-- the only critical point of the real form `P` in `ℂ^n` is `0` -/
def OnlyZero {B : Type} [Fintype B] (P : MvPolynomial B ℝ) : Prop := ∀ x : B → ℂ, (∀ i, aeval x (pderiv i P) = 0) → x = 0

section
variable {B : Type} [Fintype B] [DecidableEq B]

/-- the exponents of degree `N` -/
abbrev Ex (B : Type) [Fintype B] [DecidableEq B] (N : ℕ) : Type := {μ : B →₀ ℕ // μ ∈ Finset.univ.finsuppAntidiag N}

theorem ex_deg {N : ℕ} (μ : Ex B N) : μ.1.degree = N := by
  have := (Finset.mem_finsuppAntidiag.1 μ.2).1
  rw [Finsupp.degree_eq_sum]; exact this

/-- a homogeneous polynomial is the sum over the exponents of its degree -/
theorem sum_ex {N : ℕ} {f : MvPolynomial B ℝ} (hf : f.IsHomogeneous N) (x : B → ℂ) :
    aeval x f = ∑ ν : Ex B N, ((f.coeff ν.1 : ℝ) : ℂ) * ∏ i, x i ^ ν.1 i := by
  rw [aeval_def, eval₂_eq']
  have h1 : f.support ⊆ Finset.univ.finsuppAntidiag N := fun d hd => by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have := hf (mem_support_iff.1 hd)
    rw [← this, ← Finsupp.degree_eq_sum]
    exact DFunLike.congr_fun Finsupp.degree_eq_weight_one d
  rw [Finset.sum_subset h1 fun d _ hd => by rw [notMem_support_iff.1 hd, map_zero, zero_mul]]
  exact (Finset.sum_coe_sort (Finset.univ.finsuppAntidiag N) fun ν : B →₀ ℕ => ((f.coeff ν : ℝ) : ℂ) * ∏ i, x i ^ ν i).symm

/-- the part of degree `N` of `g h` for a form `h` of degree `d ≤ N` is the product of the part of degree `N - d` of `g` with `h` -/
theorem comp_mul {d N : ℕ} (hd : d ≤ N) (g : MvPolynomial B ℝ) {h : MvPolynomial B ℝ} (hh : h.IsHomogeneous d) :
    homogeneousComponent N (g * h) = homogeneousComponent (N - d) g * h := by
  conv_lhs => rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
  have h1 : ∀ j, homogeneousComponent N (homogeneousComponent j g * h) = if j = N - d then homogeneousComponent j g * h else 0 := fun j => by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 ((homogeneousComponent_isHomogeneous j g).mul hh))]
    exact if_congr ⟨fun e => by omega, fun e => by omega⟩ rfl rfl
  simp only [h1, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h2
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

/-- Nullstellensatz: for a form with the only critical point `0` the partial derivatives give all monomials of one degree -/
theorem monomials {P : MvPolynomial B ℝ} {D : ℕ} (hD : 1 ≤ D) (hP : P.IsHomogeneous D) (h0 : OnlyZero P) :
    ∃ N, 1 ≤ N ∧ D - 1 ≤ N ∧ ∀ μ : Ex B N, ∃ g : B → MvPolynomial B ℝ, (∀ i, (g i).IsHomogeneous (N - (D - 1))) ∧ ∑ i, g i * pderiv i P = monomial μ.1 1 := by
  let I : Ideal (MvPolynomial B ℝ) := Ideal.span (Set.range fun i => pderiv i P)
  have h1 : idealOfVars B ℝ ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine (mem_vanishingIdeal_iff (K := ℂ)).2 fun x hx => ?_
    have := h0 x fun i => mem_zeroLocus_iff.1 hx _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [this]; simp
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h1 (fg_idealOfVars B ℝ)
  refine ⟨n + D, by omega, by omega, fun μ => ?_⟩
  have h2 : monomial μ.1 (1 : ℝ) ∈ I := hn (Ideal.pow_le_pow_right (Nat.le_add_right n D) ((monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).2 (ex_deg μ).ge))
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h2
  refine ⟨fun i => homogeneousComponent (n + D - (D - 1)) (g i), fun i => homogeneousComponent_isHomogeneous _ (g i), ?_⟩
  have h3 := congrArg (homogeneousComponent (n + D)) hg
  rw [map_sum, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial 1 (ex_deg μ))), if_pos rfl] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun i _ => (comp_mul (by omega) (g i) hP.pderiv).symm

variable {ι : Type} [Fintype ι]
/-- the form with the coefficient vector `c` -/
def lin (b : ι → MvPolynomial B ℝ) (c : ι → ℝ) : MvPolynomial B ℝ := ∑ k, C (c k) * b k

omit [DecidableEq B] in
theorem lin_hom {b : ι → MvPolynomial B ℝ} {D : ℕ} (hb : ∀ k, (b k).IsHomogeneous D) (c : ι → ℝ) : (lin b c).IsHomogeneous D :=
  IsHomogeneous.sum _ _ _ fun k _ => by simpa using (isHomogeneous_C B (c k)).mul (hb k)

omit [DecidableEq B] in
theorem lin_pderiv (b : ι → MvPolynomial B ℝ) (c : ι → ℝ) (i : B) : pderiv i (lin b c) = ∑ k, C (c k) * pderiv i (b k) := by
  rw [lin, map_sum]; exact Finset.sum_congr rfl fun k _ => pderiv_C_mul

/-- for each good form `P_{c'}` a polynomial `δ` in the coefficients with `δ(c') ≠ 0` such that `P_c` is good if `δ(c) ≠ 0` -/
theorem local_poly {b : ι → MvPolynomial B ℝ} {D : ℕ} (hD : 1 ≤ D) (hb : ∀ k, (b k).IsHomogeneous D) {c' : ι → ℝ} (h0 : OnlyZero (lin b c')) :
    ∃ δ : MvPolynomial ι ℝ, eval c' δ ≠ 0 ∧ ∀ c, eval c δ ≠ 0 → OnlyZero (lin b c) := by
  classical
  obtain ⟨N, hN, hDN, h⟩ := monomials hD (lin_hom hb c') h0
  choose g hg1 hg2 using h
  let A : Matrix (Ex B N) (Ex B N) (MvPolynomial ι ℝ) := fun μ ν => ∑ k, C ((∑ i, g μ i * pderiv i (b k)).coeff ν.1) * X k
  let E : (ι → ℝ) → Ex B N → MvPolynomial B ℝ := fun c μ => ∑ i, g μ i * pderiv i (lin b c)
  have hE : ∀ c μ, E c μ = ∑ k, C (c k) * ∑ i, g μ i * pderiv i (b k) := fun c μ => by
    simp only [E, lin_pderiv, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hA : ∀ c μ ν, eval c (A μ ν) = (E c μ).coeff ν.1 := fun c μ ν => by
    rw [hE]
    simp only [A, map_sum, map_mul, eval_C, eval_X, coeff_sum, coeff_C_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdet : ∀ c, eval c A.det = Matrix.det (fun μ ν : Ex B N => (E c μ).coeff ν.1) := fun c => by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun μ ν => hA c μ ν)
  refine ⟨A.det, ?_, fun c hc x hx => ?_⟩
  · rw [hdet, show (fun μ ν : Ex B N => (E c' μ).coeff ν.1) = (1 : Matrix (Ex B N) (Ex B N) ℝ) from ?_, Matrix.det_one]
    · exact one_ne_zero
    · ext μ ν
      rw [show E c' μ = monomial μ.1 1 from hg2 μ, coeff_monomial, Matrix.one_apply]
      exact if_congr Subtype.ext_iff.symm rfl rfl
  · have hEh : ∀ μ, (E c μ).IsHomogeneous N := fun μ => IsHomogeneous.sum _ _ _ fun i _ => by
      have := (hg1 μ i).mul ((lin_hom hb c).pderiv (i := i))
      rwa [Nat.sub_add_cancel hDN] at this
    let Aℂ : Matrix (Ex B N) (Ex B N) ℂ := fun μ ν => (((E c μ).coeff ν.1 : ℝ) : ℂ)
    have hAd : Aℂ.det ≠ 0 := by
      have e := (algebraMap ℝ ℂ).map_det (Matrix.of fun μ ν : Ex B N => (E c μ).coeff ν.1)
      have e' : Aℂ.det = algebraMap ℝ ℂ (eval c A.det) := (hdet c).symm ▸ e.symm
      rw [e']
      exact fun h => hc ((algebraMap ℝ ℂ).injective (h.trans (map_zero _).symm))
    have hv : Aℂ.mulVec (fun ν => ∏ i, x i ^ ν.1 i) = 0 := funext fun μ => by
      show ∑ ν : Ex B N, (((E c μ).coeff ν.1 : ℝ) : ℂ) * ∏ i, x i ^ ν.1 i = 0
      rw [← sum_ex (hEh μ) x, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hx i, mul_zero]
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hAd hv
    funext i
    have h1 := congrFun hz ⟨Finsupp.single i N, by
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_single]⟩
    simp only [Pi.zero_apply] at h1
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, pow_zero]) (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same] at h1
    exact pow_eq_zero_iff (by omega) |>.1 h1

/-- **Section 11, item 9, for any finite family of real forms.** The forms `P_c = Σ c_k b_k` whose only critical point is `0` are the complement of the zero set of one real polynomial `R ≠ 0`. -/
theorem hypersurface {b : ι → MvPolynomial B ℝ} {D : ℕ} (hD : 1 ≤ D) (hb : ∀ k, (b k).IsHomogeneous D) (hex : ∃ c, OnlyZero (lin b c)) :
    ∃ R : MvPolynomial ι ℝ, R ≠ 0 ∧ ∀ c, OnlyZero (lin b c) ↔ eval c R ≠ 0 := by
  classical
  let S : Set (MvPolynomial ι ℝ) := {δ | ∀ c, eval c δ ≠ 0 → OnlyZero (lin b c)}
  obtain ⟨t, htS, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 ((isNoetherianRing_iff_ideal_fg _).1 inferInstance (Ideal.span S))
  have key : ∀ c, OnlyZero (lin b c) ↔ eval c (∑ δ ∈ t, δ ^ 2) ≠ 0 := fun c => by
    constructor
    · intro h h2
      obtain ⟨δ, d1, d2⟩ := local_poly hD hb h
      rw [map_sum] at h2
      simp only [map_pow] at h2
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun δ _ => sq_nonneg (eval c δ)).1 h2
      have h4 : Ideal.span S ≤ RingHom.ker (eval c) := by
        change Submodule.span _ S ≤ _
        rw [ht]
        exact Submodule.span_le.2 fun δ hδ => (RingHom.mem_ker).2 (pow_eq_zero_iff two_ne_zero |>.1 (h3 δ hδ))
      exact d1 ((RingHom.mem_ker).1 (h4 (Ideal.subset_span d2)))
    · intro h
      by_contra h2
      refine h ?_
      rw [map_sum]
      exact Finset.sum_eq_zero fun δ hδ => by
        rw [map_pow, show eval c δ = 0 from not_not.1 fun h3 => h2 (htS hδ c h3), zero_pow two_ne_zero]
  obtain ⟨c, hc⟩ := hex
  exact ⟨_, fun h => (key c).1 hc (by rw [h, map_zero]), key⟩
end
end MilnorFibres.RealHypersurface
end
#print axioms MilnorFibres.RealHypersurface.hypersurface
