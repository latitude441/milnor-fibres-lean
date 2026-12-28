/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 11, item 1: a positive form exists unless a finite convex combination of evaluations vanishes

PRINTED TEXT (Section 11, item (1)): "This is a problem of separation in a space of finite dimension: by compactness such a form exists if and only if no finite convex combination of the evaluations `P ↦ Re P(x)`, `x ∈ C_1`, `|x| = 1`, vanishes on all invariant forms of this degree."

HAND PROOF. Let `K` be the compact set of the `x ∈ C_1` with `|x| = 1`, and let `F` be the real vector space of the invariant forms; it has finite dimension. Choose a basis `b_1, …, b_d` of `F` and put `φ(x) = (Re b_i(x))_i ∈ ℝ^d`. The image `S = φ(K)` is compact, and by Carathéodory's theorem its convex hull is the image of the compact set `simplex × S^{d+1}` under a continuous map, so it is compact. If `0` is not in the hull, there is a linear function `f` on `ℝ^d` that is positive on the hull, and `P = Σ f(e_i) b_i` has `Re P(x) = f(φ(x)) > 0` for `x ∈ K`, so on `C_1 \ {0}` by homogeneity. If `0 = Σ a_x φ(x)` is a convex combination, then `Σ a_x Re P(x) = 0` for all `P ∈ F`, and no `P` is positive at all these `x`.

FIDELITY. `positive_iff` is the statement for a compact space and a real vector space of finite dimension of functions on it. `positive_form_iff` is the printed statement: `C` is a closed set of `ℂ^B` that is stable under positive scaling (in the paper `C_1`, a finite union of closed cones), `N` is a norm (any continuous function that is positive outside `0` and homogeneous of degree one, so also the `W`-invariant norm of the paper), `G` is a set of linear maps of `ℂ^B` (in the paper `W`), and the forms are the homogeneous polynomials of degree `D` with complex coefficients that are invariant under `G`. No cited theorem.

Reader verdicts:
- `positive_form_iff`: STRONGER, Section 11, item (1): The printed equivalence for any closed cone, any set of linear maps, any degree and any norm-like function; C_1 with m = 1 is a case.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.PositiveFormTest
open Set Module

/-- the convex hull of a compact set in `ℝ^d` is compact -/
theorem compact_hull {d : ℕ} {S : Set (Fin d → ℝ)} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · simp
  let T : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → Fin d → ℝ)) := stdSimplex ℝ (Fin (d + 1)) ×ˢ Set.pi univ fun _ => S
  let F : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Fin d → ℝ) → Fin d → ℝ := fun p => ∑ i, p.1 i • p.2 i
  have hT : IsCompact T := (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hS)
  have hF : Continuous F := by fun_prop
  have : convexHull ℝ S = F '' T := by
    apply Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨t, hts, hai, hx⟩ := hx
      have hcard : t.card ≤ d + 1 := by
        have := hai.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Fin d → ℝ)))
        simp only [Fintype.card_coe, finrank_fintype_fun_eq_card, Fintype.card_fin] at this h2
        omega
      rw [Finset.convexHull_eq] at hx
      obtain ⟨w, hw0, hw1, hw⟩ := hx
      obtain ⟨e⟩ : Nonempty (t ↪ Fin (d + 1)) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
      let g : Fin (d + 1) → Fin d → ℝ := fun i => if h : ∃ y : t, e y = i then (h.choose : Fin d → ℝ) else s0
      let v : Fin (d + 1) → ℝ := fun i => if h : ∃ y : t, e y = i then w h.choose else 0
      have hch : ∀ y : t, ∀ h : ∃ y' : t, e y' = e y, h.choose = y := fun y h => e.injective h.choose_spec
      have ge : ∀ y : t, g (e y) = y := fun y => by
        have h : ∃ y' : t, e y' = e y := ⟨y, rfl⟩
        simp only [g, dif_pos h, hch y h]
      have ve : ∀ y : t, v (e y) = w y := fun y => by
        have h : ∃ y' : t, e y' = e y := ⟨y, rfl⟩
        simp only [v, dif_pos h, hch y h]
      have v0 : ∀ i, i ∉ Set.range e → v i = 0 := fun i hi => by
        simp only [v]; rw [dif_neg]; rintro ⟨y, hy⟩; exact hi ⟨y, hy⟩
      have sumE : ∀ {A : Type} [AddCommMonoid A] (f : Fin (d + 1) → A), (∀ i, i ∉ Set.range e → f i = 0) → ∑ i, f i = ∑ y : t, f (e y) := by
        intro A _ f hf
        rw [← Finset.sum_map Finset.univ e f]
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i fun ⟨y, hy⟩ => hi ?_).symm
        rw [Finset.mem_map]; exact ⟨y, Finset.mem_univ _, hy⟩
      refine ⟨(v, g), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
      · by_cases h : ∃ y : t, e y = i
        · obtain ⟨y, rfl⟩ := h; show 0 ≤ v (e y); rw [ve]; exact hw0 _ y.2
        · exact (v0 i fun ⟨y, hy⟩ => h ⟨y, hy⟩).ge
      · show ∑ i, v i = 1
        rw [sumE v v0]; simp only [ve]
        rw [← hw1]; exact Finset.sum_coe_sort t w
      · show g i ∈ S
        by_cases h : ∃ y : t, e y = i
        · obtain ⟨y, rfl⟩ := h; rw [ge]; exact hts y.2
        · simp only [g, dif_neg h]; exact hs0
      · show ∑ i, v i • g i = x
        rw [sumE (fun i => v i • g i) fun i hi => by simp only [v0 i hi, zero_smul]]
        simp only [ve, ge]
        rw [← hw, Finset.centerMass_eq_of_sum_1 _ _ hw1]
        exact Finset.sum_coe_sort t fun y => w y • y
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => subset_convexHull ℝ S (hz i (mem_univ i))
  rw [this]; exact hT.image hF

/-- **Item 1, for a compact space and a space of functions of finite dimension.** -/
theorem positive_iff {K F : Type*} [TopologicalSpace K] [CompactSpace K] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ev : K → F →ₗ[ℝ] ℝ) (hc : ∀ P, Continuous fun x => ev x P) :
    (∃ P, ∀ x, 0 < ev x P) ↔ ¬ ∃ (s : Finset K) (a : K → ℝ), (∀ x ∈ s, 0 ≤ a x) ∧ ∑ x ∈ s, a x = 1 ∧ ∀ P, ∑ x ∈ s, a x * ev x P = 0 := by
  classical
  constructor
  · rintro ⟨P, hP⟩ ⟨s, a, h0, h1, h2⟩
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (h0 x hx) (hP x).le).1 (h2 P)
    have h4 : ∑ x ∈ s, a x = 0 := Finset.sum_eq_zero fun x hx => (mul_eq_zero.1 (h3 x hx)).resolve_right (hP x).ne'
    rw [h1] at h4; exact one_ne_zero h4
  · intro hno
    let b := finBasis ℝ F
    let φ : K → Fin (finrank ℝ F) → ℝ := fun x i => ev x (b i)
    have hφ : Continuous φ := continuous_pi fun i => hc (b i)
    have hco : IsCompact (convexHull ℝ (range φ)) := compact_hull (isCompact_range hφ)
    have h0 : (0 : Fin (finrank ℝ F) → ℝ) ∉ convexHull ℝ (range φ) := by
      intro h
      rw [convexHull_range_eq_exists_affineCombination] at h
      obtain ⟨s, w, w0, w1, hw⟩ := h
      rw [Finset.affineCombination_eq_linear_combination _ _ _ w1] at hw
      refine hno ⟨s, w, w0, w1, fun P => ?_⟩
      have hP : ∀ x, ev x P = ∑ i, b.repr P i * φ x i := fun x => by
        conv_lhs => rw [← b.sum_repr P, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      have hw' : ∀ i, ∑ x ∈ s, w x * φ x i = 0 := fun i => by
        have := congrFun hw i
        simpa [Finset.sum_apply] using this
      simp only [hP, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_zero (b.repr P i), ← hw' i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hco.isClosed h0
    rw [map_zero] at hu
    refine ⟨∑ i, f (Pi.single i 1) • b i, fun x => ?_⟩
    have h1 := hf (φ x) (subset_convexHull ℝ _ ⟨x, rfl⟩)
    have h2 : f (φ x) = ev x (∑ i, f (Pi.single i 1) • b i) := by
      conv_lhs => rw [show φ x = ∑ i, φ x i • Pi.single i (1 : ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul, φ]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← h2]; exact hu.trans h1

open MvPolynomial in
/-- the real vector space of the forms of degree `D` that are invariant under the maps in `G` -/
def Forms {B : Type} [Fintype B] (G : Set ((B → ℂ) →ₗ[ℂ] (B → ℂ))) (D : ℕ) : Submodule ℝ (MvPolynomial B ℂ) where
  carrier := {P | P.IsHomogeneous D ∧ ∀ g ∈ G, ∀ z, eval (g z) P = eval z P}
  add_mem' := fun h h' => ⟨h.1.add h'.1, fun g hg z => by simp only [map_add, h.2 g hg, h'.2 g hg]⟩
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun g _ z => by simp⟩
  smul_mem' := fun c P h => ⟨by
      rw [show c • P = (c : ℂ) • P from (algebraMap_smul ℂ c P).symm, smul_eq_C_mul]
      simpa using (isHomogeneous_C B (c : ℂ)).mul h.1, fun g hg z => by
      rw [show c • P = (c : ℂ) • P from (algebraMap_smul ℂ c P).symm, smul_eval, smul_eval, h.2 g hg]⟩

open MvPolynomial in
instance forms_finite {B : Type} [Fintype B] (G : Set ((B → ℂ) →ₗ[ℂ] (B → ℂ))) (D : ℕ) : FiniteDimensional ℝ (Forms G D) := by
  haveI : FiniteDimensional ℂ (restrictTotalDegree B ℂ D) := inferInstance
  haveI : FiniteDimensional ℝ (restrictTotalDegree B ℂ D) := FiniteDimensional.complexToReal _
  haveI : FiniteDimensional ℝ ((restrictTotalDegree B ℂ D).restrictScalars ℝ) := this
  refine Submodule.finiteDimensional_of_le (S₂ := (restrictTotalDegree B ℂ D).restrictScalars ℝ) fun P hP => ?_
  rw [Submodule.restrictScalars_mem, mem_restrictTotalDegree]
  exact hP.1.totalDegree_le

open MvPolynomial in
/-- **Section 11, item 1.** An invariant form of degree `D` with positive real part on `C \ {0}` exists if and only if no finite convex combination of the evaluations `P ↦ Re P(x)`, `x ∈ C`, `N x = 1`, vanishes on all invariant forms of degree `D`. -/
theorem positive_form_iff {B : Type} [Fintype B] (G : Set ((B → ℂ) →ₗ[ℂ] (B → ℂ))) (D : ℕ) (C : Set (B → ℂ)) (hC : IsClosed C)
    (hs : ∀ r : ℝ, 0 < r → ∀ x ∈ C, (r : ℂ) • x ∈ C) (N : (B → ℂ) → ℝ) (hN : Continuous N) (hN0 : ∀ x, x ≠ 0 → 0 < N x)
    (hN1 : ∀ r : ℝ, 0 < r → ∀ x, N ((r : ℂ) • x) = r * N x) :
    (∃ P : MvPolynomial B ℂ, (P.IsHomogeneous D ∧ ∀ g ∈ G, ∀ z, eval (g z) P = eval z P) ∧ ∀ x ∈ C, x ≠ 0 → 0 < (eval x P).re) ↔
      ¬ ∃ (s : Finset (B → ℂ)) (a : (B → ℂ) → ℝ), (∀ x ∈ s, x ∈ C ∧ N x = 1) ∧ (∀ x ∈ s, 0 ≤ a x) ∧ ∑ x ∈ s, a x = 1 ∧
        ∀ P : MvPolynomial B ℂ, P.IsHomogeneous D → (∀ g ∈ G, ∀ z, eval (g z) P = eval z P) → ∑ x ∈ s, a x * (eval x P).re = 0 := by
  classical
  have N00 : N 0 = 0 := by
    have h := hN1 2 two_pos 0
    rw [smul_zero] at h; linarith
  let K : Set (B → ℂ) := {x | x ∈ C ∧ N x = 1}
  have hK : IsCompact K := by
    -- `N ≥ c` on the unit sphere of the sup norm
    have hcl : IsClosed K := hC.inter (isClosed_eq hN continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    by_cases hne : (Metric.sphere (0 : B → ℂ) 1).Nonempty
    · obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : B → ℂ) 1).exists_isMinOn hne hN.continuousOn
      have hy0 : y ≠ 0 := fun h => by simp [h] at hy
      refine (Metric.isBounded_closedBall (x := (0 : B → ℂ)) (r := (N y)⁻¹)).subset fun x hx => ?_
      rw [mem_closedBall_zero_iff]
      have hx0 : x ≠ 0 := fun h => by have := hx.2; rw [h, N00] at this; exact zero_ne_one this
      have hp := norm_pos_iff.2 hx0
      have h1 := isMinOn_iff.1 hmin (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne'])
      rw [hN1 _ (inv_pos.2 hp), hx.2, mul_one] at h1
      exact (le_inv_comm₀ hp (hN0 y hy0)).2 h1
    · refine (Metric.isBounded_closedBall (x := (0 : B → ℂ)) (r := 0)).subset fun x hx => ?_
      by_contra h
      have hx0 : x ≠ 0 := fun h' => h (by simp [h'])
      have hp := norm_pos_iff.2 hx0
      exact hne ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let ev : K → Forms G D →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun P => (eval x.1 P.1).re
      map_add' := fun P Q => by simp
      map_smul' := fun c P => by
        show (eval x.1 (c • P.1)).re = c * (eval x.1 P.1).re
        rw [show c • P.1 = (c : ℂ) • P.1 from (algebraMap_smul ℂ c P.1).symm, smul_eval, Complex.re_ofReal_mul] }
  have key := positive_iff ev fun P => Complex.continuous_re.comp ((MvPolynomial.continuous_eval P.1).comp continuous_subtype_val)
  constructor
  · rintro ⟨P, hP, hpos⟩ ⟨s, a, hsK, h0, h1, h2⟩
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (h0 x hx) (hpos x (hsK x hx).1 fun h => by
      have := (hsK x hx).2; rw [h, N00] at this; exact zero_ne_one this).le).1 (h2 P hP.1 hP.2)
    have h4 : ∑ x ∈ s, a x = 0 := Finset.sum_eq_zero fun x hx => (mul_eq_zero.1 (h3 x hx)).resolve_right (hpos x (hsK x hx).1 fun h => by
      have := (hsK x hx).2; rw [h, N00] at this; exact zero_ne_one this).ne'
    rw [h1] at h4; exact one_ne_zero h4
  · intro hno
    obtain ⟨P, hP⟩ := key.2 (by
      rintro ⟨s, a, h0, h1, h2⟩
      refine hno ⟨s.map (Function.Embedding.subtype _), fun x => if h : x ∈ K then a ⟨x, h⟩ else 0, ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact y.2
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        have : (Function.Embedding.subtype (· ∈ K)) y ∈ K := y.2
        show 0 ≤ dite _ _ _
        rw [dif_pos this]; exact h0 y hy
      · refine (Finset.sum_map _ _ _).trans (Eq.trans ?_ h1)
        exact Finset.sum_congr rfl fun y _ => dif_pos y.2
      · intro P hP hPi
        refine (Finset.sum_map _ _ _).trans (Eq.trans ?_ (h2 ⟨P, hP, hPi⟩))
        exact Finset.sum_congr rfl fun y _ => congrArg (· * _) (dif_pos y.2))
    refine ⟨P.1, P.2, fun x hx hx0 => ?_⟩
    have hp := hN0 x hx0
    have h1 := hP ⟨(((N x)⁻¹ : ℝ) : ℂ) • x, hs _ (inv_pos.2 hp) x hx, by rw [hN1 _ (inv_pos.2 hp), inv_mul_cancel₀ hp.ne']⟩
    have h2 : eval ((((N x)⁻¹ : ℝ) : ℂ) • x) P.1 = (((N x)⁻¹ ^ D : ℝ) : ℂ) * eval x P.1 := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg : ∑ i, d i = D := by
        have := P.2.1 (mem_support_iff.1 hd)
        rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl (fun i _ => by simp : ∀ i ∈ Finset.univ, d i • (1 : B → ℕ) i = d i)] at this
      have e : ∏ i ∈ d.support, ((((N x)⁻¹ : ℝ) : ℂ) • x) i ^ d i = (((N x)⁻¹ ^ D : ℝ) : ℂ) * ∏ i ∈ d.support, x i ^ d i := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [show ∑ i ∈ d.support, d i = D from by
          rw [← hdeg]; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi]
        push_cast; rfl
      rw [e]; ring
    change 0 < (eval ((((N x)⁻¹ : ℝ) : ℂ) • x) P.1).re at h1
    rw [h2, Complex.re_ofReal_mul] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (pow_pos (inv_pos.2 hp) D)
end MilnorFibres.PositiveFormTest
end
#print axioms MilnorFibres.PositiveFormTest.positive_form_iff
