/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 11, item 8: the quadric is the cotangent bundle of the sphere

PRINTED TEXT (Section 11, item (8)): "The quadric `{⟨y,y⟩ = 1}` is diffeomorphic to the cotangent bundle of the sphere, and `S(V)` is its zero section."

HAND PROOF. Write `y = a + i b` with `a, b ∈ V`. Then `⟨y,y⟩ = |a|² - |b|² + 2i⟨a,b⟩`, so `y` is on the quadric if and only if `|a|² = 1 + |b|²` and `⟨a,b⟩ = 0`. In particular `a ≠ 0`. The map `(a,b) ↦ (a/|a|, ⟨b, ·⟩)` goes to the pairs `(u, λ)` of a unit vector `u` and a linear form `λ` with `λ(u) = 0`. Such a `λ` is a linear form on `V / ℝu`, that is, on the tangent space `u^⊥` of the sphere at `u`, so the set of these pairs is the cotangent bundle. The inverse map is `(u, ⟨v, ·⟩) ↦ (√(1+|v|²) u, v)`. Both maps are restrictions of smooth maps on open sets of the vector spaces. For `b = 0` we get `(a, 0)`, the zero section. The maps commute with the linear isometries of `V`.

FIDELITY. `V` is any real inner product space of finite dimension. The point `a + i b` of `V_ℂ` is the pair `(a, b)`; `quad_iff` says for `V = ℝ^ι` that `Σ (a_j + i b_j)² = 1` is the condition of `Quad`. `CoT V` is the cotangent bundle of the unit sphere, embedded in `V × V*`: the pairs `(u, λ)` with `|u| = 1` and `λ(u) = 0`. A map between subsets of vector spaces is smooth if it is the restriction of a smooth map on an open set; so "diffeomorphic" is: two such maps that are inverse to each other. `restrict_iso` says that the forms `λ` with `λ(u) = 0` are the linear forms on `u^⊥`, by restriction. No cited theorem.

Reader verdicts:
- `quadric_cotangent`: STRONGER, Section 11, item (8): Mutually inverse smooth maps between the quadric and the cotangent bundle of the sphere, the sphere goes to the zero section; the equivariance under all isometries is extra.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.QuadricCotangent
open scoped RealInnerProductSpace ContDiff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- the quadric `⟨y,y⟩ = 1`, with `y = a + i b` -/
def Quad (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Set (V × V) := {y | ‖y.1‖ ^ 2 - ‖y.2‖ ^ 2 = 1 ∧ ⟪y.1, y.2⟫ = 0}
/-- the cotangent bundle of the unit sphere of `V` -/
def CoT (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Set (V × (V →L[ℝ] ℝ)) := {p | ‖p.1‖ = 1 ∧ p.2 p.1 = 0}

/-- in coordinates: `Σ (a_j + i b_j)² = 1` -/
theorem quad_iff {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) : (a, b) ∈ Quad (EuclideanSpace ℝ ι) ↔ ∑ j, ((a j : ℂ) + (b j : ℂ) * Complex.I) ^ 2 = 1 := by
  have h : ∑ j, ((a j : ℂ) + (b j : ℂ) * Complex.I) ^ 2 = ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪a, b⟫ : ℝ) : ℂ) * Complex.I := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    linear_combination (b j : ℂ) ^ 2 * Complex.I_sq
  rw [h, Complex.ext_iff]
  simp only [Quad, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- the forms `λ` with `λ(u) = 0` are the linear forms on the tangent space `u^⊥` -/
theorem restrict_iso [FiniteDimensional ℝ V] {u : V} (hu : ‖u‖ = 1) :
    Function.Bijective fun l : {l : V →L[ℝ] ℝ // l u = 0} => l.1.comp (Submodule.subtypeL (ℝ ∙ u)ᗮ) := by
  have hpr : ∀ x : V, x = ⟪u, x⟫ • u + (x - ⟪u, x⟫ • u) := fun x => by abel
  have hm : ∀ x : V, x - ⟪u, x⟫ • u ∈ (ℝ ∙ u)ᗮ := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  constructor
  · intro l l' h
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    have h1 := congrArg (fun f : (ℝ ∙ u)ᗮ →L[ℝ] ℝ => f ⟨_, hm x⟩) h
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at h1
    rw [hpr x, map_add, map_add, map_smul, map_smul, l.2, l'.2, h1]
  · intro k
    refine ⟨⟨k.comp ((ℝ ∙ u)ᗮ.orthogonalProjection), ?_⟩, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, Submodule.orthogonalProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self u), map_zero]
    · ext x; simp

/-- the map `(a, b) ↦ (a/|a|, ⟨b, ·⟩)` -/
def toCoT (y : V × V) : V × (V →L[ℝ] ℝ) := (‖y.1‖⁻¹ • y.1, innerSL ℝ y.2)
/-- the map `(u, ⟨v, ·⟩) ↦ (√(1+|v|²) u, v)` -/
def ofCoT [FiniteDimensional ℝ V] (p : V × (V →L[ℝ] ℝ)) : V × V :=
  (Real.sqrt (1 + ‖(InnerProductSpace.toDual ℝ V).symm p.2‖ ^ 2) • p.1, (InnerProductSpace.toDual ℝ V).symm p.2)

/-- **Section 11, item 8.** The quadric is diffeomorphic to the cotangent bundle of the sphere, and the real unit sphere is the zero section. The diffeomorphism commutes with the isometries of `V`. -/
theorem quadric_cotangent [FiniteDimensional ℝ V] :
    -- smooth maps on open sets that contain the two spaces
    (IsOpen {y : V × V | y.1 ≠ 0} ∧ Quad V ⊆ {y | y.1 ≠ 0} ∧ ContDiffOn ℝ ∞ (toCoT (V := V)) {y | y.1 ≠ 0} ∧ ContDiff ℝ ∞ (ofCoT (V := V))) ∧
    -- they map one space to the other and are inverse to each other
    (Set.MapsTo toCoT (Quad V) (CoT V) ∧ Set.MapsTo ofCoT (CoT V) (Quad V) ∧ (∀ y ∈ Quad V, ofCoT (toCoT y) = y) ∧ ∀ p ∈ CoT V, toCoT (ofCoT p) = p) ∧
    -- the unit sphere of `V` is the set of the real points of the quadric, and it is mapped to the zero section by the identity
    ((∀ y ∈ Quad V, y.2 = 0 ↔ (toCoT y).2 = 0) ∧ ∀ a : V, ((a, 0) ∈ Quad V ↔ ‖a‖ = 1) ∧ (‖a‖ = 1 → toCoT (a, 0) = (a, 0))) ∧
    -- isometries
    ∀ (g : V ≃ₗᵢ[ℝ] V), ∀ y : V × V, toCoT (g y.1, g y.2) = (g (toCoT y).1, (toCoT y).2.comp (g.symm : V →L[ℝ] V)) := by
  have hne : ∀ y ∈ Quad V, y.1 ≠ 0 := fun y hy h => by
    have := hy.1; rw [h, norm_zero] at this; nlinarith [sq_nonneg ‖y.2‖]
  have hts : ∀ v : V, (InnerProductSpace.toDual ℝ V).symm (innerSL ℝ v) = v := fun v => (InnerProductSpace.toDual ℝ V).symm_apply_apply v
  have hst : ∀ l : V →L[ℝ] ℝ, innerSL ℝ ((InnerProductSpace.toDual ℝ V).symm l) = l := fun l => (InnerProductSpace.toDual ℝ V).apply_symm_apply l
  refine ⟨⟨isOpen_ne_fun continuous_fst continuous_const, hne, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ContDiffOn.prodMk ?_ ((innerSL ℝ).contDiff.comp contDiff_snd).contDiffOn
    exact ((contDiff_fst.contDiffOn.norm ℝ fun y hy => hy).inv fun y hy => norm_ne_zero_iff.2 hy).smul contDiff_fst.contDiffOn
  · have h1 : ContDiff ℝ ∞ fun p : V × (V →L[ℝ] ℝ) => (InnerProductSpace.toDual ℝ V).symm p.2 := by
      have := ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff (n := ∞)
      exact this.comp contDiff_snd
    refine ContDiff.prodMk (ContDiff.smul (ContDiff.sqrt (contDiff_const.add (h1.norm_sq ℝ)) fun p => by positivity) contDiff_fst) h1
  · intro y hy
    refine ⟨?_, ?_⟩
    · show ‖‖y.1‖⁻¹ • y.1‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne y hy))]
    · show ⟪y.2, ‖y.1‖⁻¹ • y.1⟫ = 0
      rw [inner_smul_right, real_inner_comm, hy.2, mul_zero]
  · intro p hp
    have h1 : ⟪(InnerProductSpace.toDual ℝ V).symm p.2, p.1⟫ = 0 := by rw [InnerProductSpace.toDual_symm_apply]; exact hp.2
    refine ⟨?_, ?_⟩
    · show ‖Real.sqrt _ • p.1‖ ^ 2 - _ = 1
      rw [norm_smul, hp.1, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]; exact add_sub_cancel_right _ _
    · show ⟪Real.sqrt _ • p.1, (InnerProductSpace.toDual ℝ V).symm p.2⟫ = 0
      rw [inner_smul_left, real_inner_comm, h1, mul_zero]
  · intro y hy
    have h0 := norm_pos_iff.2 (hne y hy)
    have h1 : Real.sqrt (1 + ‖y.2‖ ^ 2) = ‖y.1‖ := by
      rw [show 1 + ‖y.2‖ ^ 2 = ‖y.1‖ ^ 2 by linarith [hy.1], Real.sqrt_sq h0.le]
    refine Prod.ext ?_ (hts y.2)
    show Real.sqrt (1 + ‖(InnerProductSpace.toDual ℝ V).symm (innerSL ℝ y.2)‖ ^ 2) • ‖y.1‖⁻¹ • y.1 = y.1
    rw [hts, h1, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  · intro p hp
    refine Prod.ext ?_ (hst p.2)
    have h0 : 0 < Real.sqrt (1 + ‖(InnerProductSpace.toDual ℝ V).symm p.2‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    show ‖Real.sqrt _ • p.1‖⁻¹ • Real.sqrt _ • p.1 = p.1
    rw [norm_smul, hp.1, mul_one, Real.norm_of_nonneg h0.le, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  · intro y _
    constructor
    · intro h; show innerSL ℝ y.2 = 0; rw [h, map_zero]
    · intro h; rw [← hts y.2, show innerSL ℝ y.2 = 0 from h, map_zero]
  · intro a
    refine ⟨?_, fun h => ?_⟩
    · simp only [Quad, Set.mem_setOf_eq, norm_zero, inner_zero_right, and_true]
      constructor
      · intro h; nlinarith [norm_nonneg a, sq_nonneg (‖a‖ - 1)]
      · intro h; rw [h]; norm_num
    · show (‖a‖⁻¹ • a, innerSL ℝ (0 : V)) = _
      rw [h, inv_one, one_smul, map_zero]
  · intro g y
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun x => ?_)
    · show ‖g y.1‖⁻¹ • g y.1 = g (‖y.1‖⁻¹ • y.1)
      rw [g.norm_map, map_smul]
    · show ⟪g y.2, x⟫ = ⟪y.2, g.symm x⟫
      rw [← g.inner_map_map y.2 (g.symm x), g.apply_symm_apply]
end MilnorFibres.QuadricCotangent
end
#print axioms MilnorFibres.QuadricCotangent.quadric_cotangent
#print axioms MilnorFibres.QuadricCotangent.quad_iff
#print axioms MilnorFibres.QuadricCotangent.restrict_iso
