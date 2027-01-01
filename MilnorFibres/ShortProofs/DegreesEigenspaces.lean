/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.DegreesInvariants
public import Library.MilnorTools.FixedIff

@[expose] public section

/-!
# Eigenspaces, a root orthogonal to a fixed space, and multiplicities over the rationals

HAND PROOF. (1) `sepW`: if all basic invariants have equal values at `x` and `x'`, then `x' = w x`
for some `w ∈ W`. If not, choose for each `w` a coordinate in which `w x` and `x'` differ. The
product `G` over `w` of these differences is a polynomial that is `0` on the orbit of `x` and not
`0` at `x'`. Then `N(y) = ∏_u (1 - G(u y)/G(x'))` is invariant, `N(x) = 1` and `N(x') = 0`. But `N`
is a polynomial in the basic invariants, a contradiction.

(2) `springer`: among the elements of `W` whose `μ`-eigenspace contains that of `w`, let `w₁` have a
maximal one, `E₁`. The basic invariants `p_i` with `μ^(d_i) ≠ 1` are `0` on `E₁`. If they are all
`0` at `x`, then `p_i(μ x) = p_i(x)` for all `i`, and by (1) `x` is in the `μ`-eigenspace of some `v
∈ W`. So the common zero set of these `p_i` is in a finite union of eigenspaces, one of which is
`E₁`, and `E₁` is maximal. The dimension theorem gives `n - dim E₁ ≤ #{i : μ^(d_i) ≠ 1}`.

(3) `half`: for `μ` that is not real, the `μ`-eigenspace `E` and its conjugate have the intersection
`0`, because the conjugate is in the eigenspace of the conjugate of `μ`. So `2 dim E ≤ n`, and in
the case of equality the two spaces span the whole space.

(4) `root_ex`: let `u ≠ 1` in `W` fix `E` pointwise. Then `u` fixes the real space `U` spanned by
the real and imaginary parts of the vectors of `E`. If no root is orthogonal to `U`, then `U` is not
a finite union of its intersections with the root hyperplanes, so there is `y ∈ U` on no root
hyperplane. Move `y` into the open chamber by `g ∈ W` (take the maximum of `⟪g y, p⟫` for a `p` in
the chamber). Then `g u g⁻¹` fixes a point of the open chamber, so it is `1`, a contradiction.

(5) `char_rat`, `cyc_dvd`, `totient_le`: if `g` has an integer matrix in a basis, its characteristic
polynomial is rational. The minimal polynomial over the rationals of a primitive root of unity `μ`
of order `e` is the cyclotomic polynomial `Φ_e`, which is irreducible and has simple roots. So if
`μ` has the multiplicity at least `s`, then `Φ_e^s` divides the characteristic polynomial. With `s`
the dimension of the `μ`-eigenspace, this gives `s φ(e) ≤ n`.

FIDELITY. This is a support file for the proof of Proposition 7.13. It does not state the
proposition. The theorem `springer` is a part of Theorem 3.4 of Springer 1974, and `root_ex` is a
consequence of Steinberg's theorem of 1964; both are proved here.

Proposition 7.13, part B: eigenspaces, a root orthogonal to a fixed space, multiplicities over the rationals.
-/
noncomputable section
namespace MilnorFibres.Degrees
open MvPolynomial Module Matrix NCL FOLDU
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- the `μ`-eigenspace of `w` on `V_ℂ` -/
def Eg (w : EV n ≃ₗᵢ[ℝ] EV n) (μ : ℂ) : Submodule ℂ (Fin n → ℂ) := Module.End.eigenspace (Matrix.toLin' (cmat w)) μ
theorem mem_Eg {w : EV n ≃ₗᵢ[ℝ] EV n} {μ : ℂ} {x : Fin n → ℂ} : x ∈ Eg w μ ↔ cmat w *ᵥ x = μ • x := by
  unfold Eg; rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

section Spr
variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Finite W]
/-- the basic invariants separate the orbits -/
theorem sepW {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv W p d) {x x' : Fin n → ℂ} (h : ∀ i, eval x (p i) = eval x' (p i)) : ∃ w ∈ W, cmat w *ᵥ x = x' := by
  classical
  have := Fintype.ofFinite W
  by_contra hne
  push Not at hne
  have h1 : ∀ w : W, ∃ b, (cmat w.1 *ᵥ x) b ≠ x' b := fun w => by
    by_contra h2; push Not at h2; exact hne w.1 w.2 (funext h2)
  choose b hb using h1
  let G : (Fin n → ℂ) → ℂ := fun y => ∏ w : W, (y (b w) - (cmat w.1 *ᵥ x) (b w))
  let GP : W → MvPolynomial (Fin n) ℂ := fun u => ∏ w : W, ((∑ j, C (cmat u.1 (b w) j) * X j) - C ((cmat w.1 *ᵥ x) (b w)))
  have hG : ∀ u y, eval y (GP u) = G (cmat u.1 *ᵥ y) := by
    intro u y
    simp only [GP, G, map_prod, map_sub, map_sum, _root_.map_mul, eval_X, eval_C]
    rfl
  have h0 : G x' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => sub_ne_zero.mpr (hb w).symm
  let N : MvPolynomial (Fin n) ℂ := ∏ u, (1 - C (G x')⁻¹ * GP u)
  have hN : ∀ y, eval y N = ∏ u : W, (1 - (G x')⁻¹ * G (cmat u.1 *ᵥ y)) := by
    intro y
    simp only [N, map_prod, map_sub, _root_.map_mul, _root_.map_one, hG, eval_C]
  obtain ⟨Q, hQ⟩ := hp.gen N (fun g hg y => by
    rw [hN, hN, ← Equiv.prod_comp (Equiv.mulRight (⟨g, hg⟩ : W)) fun u : W => 1 - (G x')⁻¹ * G (cmat u.1 *ᵥ y)]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [← act_mul]; rfl)
  have ev : ∀ y : Fin n → ℂ, eval y (aeval p Q) = eval (fun i => eval y (p i)) Q := fun y => by
    refine (MvPolynomial.map_aeval p (eval y) Q).trans ?_
    have h3 : (eval y).comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) = RingHom.id ℂ := RingHom.ext fun z => by simp
    rw [h3]; rfl
  have h2 : eval x N = eval x' N := by rw [hQ, ev, ev, funext h]
  rw [hN, hN] at h2
  have h3 : ∏ u : W, (1 - (G x')⁻¹ * G (cmat u.1 *ᵥ x)) = 1 := Finset.prod_eq_one fun u _ => by
    have : G (cmat u.1 *ᵥ x) = 0 := Finset.prod_eq_zero (Finset.mem_univ u) (sub_self _)
    rw [this, mul_zero, sub_zero]
  have h4 : ∏ u : W, (1 - (G x')⁻¹ * G (cmat u.1 *ᵥ x')) = 0 := Finset.prod_eq_zero (Finset.mem_univ 1) (by
    have : cmat (1 : W).1 *ᵥ x' = x' := act_one x'
    rw [this, inv_mul_cancel₀ h0, sub_self])
  rw [h3, h4] at h2
  exact one_ne_zero h2

/-- Springer 1974, Theorem 3.4: each eigenspace lies in one of dimension at least the number of degrees `d` with `μ^d = 1` -/
theorem springer {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv W p d) (μ : ℂ) {w : EV n ≃ₗᵢ[ℝ] EV n} (hw : w ∈ W) :
    ∃ w1 ∈ W, Eg w μ ≤ Eg w1 μ ∧ (Finset.univ.filter fun i => μ ^ d i = 1).card ≤ finrank ℂ (Eg w1 μ) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨w1, h1, hm⟩ := (Set.toFinite {v : W | Eg w μ ≤ Eg v.1 μ}).exists_maximalFor (fun v : W => Eg v.1 μ) _ ⟨⟨w, hw⟩, (le_refl (Eg w μ) : Eg w μ ≤ Eg w μ)⟩
  refine ⟨w1.1, w1.2, h1, ?_⟩
  have h := FUSSFACES.kr (ι := {i // μ ^ d i ≠ 1}) (κ := W) (Eg w1.1 μ) (fun i => p i.1) (fun v => Eg v.1 μ)
    (fun i z hz => by
      have h2 := hp.inv w1.1 w1.2 z i.1
      rw [mem_Eg.1 hz, MILROT.ev_smul (hp.hom i.1)] at h2
      have h3 : (μ ^ d i.1 - 1) * eval z (p i.1) = 0 := by rw [sub_mul, h2, one_mul, sub_self]
      rw [aeval_eq_eval]
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 i.2))
    (fun x hx => by
      obtain ⟨v, hv, h2⟩ := sepW hp (x := x) (x' := μ • x) fun i => by
        rw [MILROT.ev_smul (hp.hom i)]
        by_cases h2 : μ ^ d i = 1
        · rw [h2, one_mul]
        · have := hx ⟨i, h2⟩
          rw [aeval_eq_eval] at this
          change eval x (p i) = 0 at this
          rw [this, mul_zero]
      exact ⟨⟨v, hv⟩, mem_Eg.2 h2⟩)
    (fun v hv => hm (h1.trans hv) hv)
  rw [Fintype.card_fin] at h
  have h5 : Fintype.card {i // μ ^ d i ≠ 1} = (Finset.univ.filter fun i => ¬ μ ^ d i = 1).card := Fintype.card_subtype _
  have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => μ ^ d i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at h6
  omega
end Spr

/-- conjugation as a real linear map -/
def cjE : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) := { toFun := cj, invFun := cj, left_inv := cj_cj, right_inv := cj_cj, map_add' := fun x y => funext fun i => map_add _ _ _, map_smul' := fun r x => funext fun i => by simp [cj] }
/-- an eigenspace of half dimension for a value that is not real, and its conjugate, span `V_ℂ` -/
theorem half {w : EV n ≃ₗᵢ[ℝ] EV n} {μ : ℂ} (hμ : (starRingEnd ℂ) μ ≠ μ) : 2 * finrank ℂ (Eg w μ) ≤ n ∧ (2 * finrank ℂ (Eg w μ) = n → ∀ z : Fin n → ℂ, ∃ x ∈ Eg w μ, ∃ y ∈ Eg w μ, z = x + cj y) := by
  let E1 : Submodule ℝ (Fin n → ℂ) := (Eg w μ).restrictScalars ℝ
  let E2 : Submodule ℝ (Fin n → ℂ) := E1.map (cjE (n := n)).toLinearMap
  have hd : Disjoint E1 E2 := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨y, hy, rfl⟩
    have h1 := mem_Eg.1 (show cj y ∈ Eg w μ from hx)
    have h2 := congrArg cj (mem_Eg.1 (show y ∈ Eg w μ from hy))
    rw [cj_act, h1, cj_smul] at h2
    by_contra h0
    have h4 : (μ - (starRingEnd ℂ) μ) • cj y = 0 := by rw [sub_smul, h2, sub_self]
    exact hμ (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h0)).symm
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hd
  have h2 : finrank ℝ E2 = finrank ℝ E1 := LinearEquiv.finrank_map_eq cjE E1
  have h3 : finrank ℝ E1 = 2 * finrank ℂ (Eg w μ) := finrank_real_of_complex (Eg w μ)
  have h4 : finrank ℝ (Fin n → ℂ) = 2 * n := by rw [finrank_real_of_complex]; simp
  refine ⟨by omega, fun h z => ?_⟩
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq E1 E2
  rw [disjoint_iff.1 hd, finrank_bot] at h5
  have h6 : E1 ⊔ E2 = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have h7 : z ∈ E1 ⊔ E2 := by rw [h6]; trivial
  obtain ⟨x, hx, y', ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h7
  exact ⟨x, hx, y, hy, rfl⟩

section Root
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Set (EV n)} {a : ι → EV n}
/-- Steinberg 1964, in the form that is used: an element of `W` that is not 1 and fixes `E` pointwise forces a root orthogonal to `E` -/
theorem root_ex (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) {u : EV n ≃ₗᵢ[ℝ] EV n} (hu : u ∈ reflGroup Φ) (hu1 : u ≠ 1) (E : Submodule ℂ (Fin n → ℂ)) (hE : ∀ x ∈ E, cmat u *ᵥ x = x) :
    ∃ b ∈ Φ, ∀ x ∈ E, br b x = 0 := by
  classical
  let U : Submodule ℝ (EV n) := Submodule.span ℝ {v | ∃ x ∈ E, v = WithLp.toLp 2 (re' x) ∨ v = WithLp.toLp 2 (im' x)}
  have hU : ∀ v ∈ U, u v = v := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, hv⟩ := hv
      obtain ⟨h1, h2⟩ := (cmat_ri u x).1 (hE x hx)
      rcases hv with rfl | rfl
      · exact WithLp.ofLp_injective 2 (by rw [← mat_mulVec, h1])
      · exact WithLp.ofLp_injective 2 (by rw [← mat_mulVec, h2])
    | zero => exact map_zero u
    | add v v' _ _ e e' => rw [map_add, e, e']
    | smul c v _ e => rw [map_smul, e]
  by_cases hb : ∃ b ∈ Φ, ∀ v ∈ U, ⟪b, v⟫ = 0
  · obtain ⟨b, hb, h1⟩ := hb
    refine ⟨b, hb, fun x hx => ?_⟩
    have h2 := h1 _ (Submodule.subset_span ⟨x, hx, Or.inl rfl⟩)
    have h3 := h1 _ (Submodule.subset_span ⟨x, hx, Or.inr rfl⟩)
    have h4 : br b (cr (WithLp.toLp 2 (re' x) : EV n).ofLp + Complex.I • cr (WithLp.toLp 2 (im' x) : EV n).ofLp) = 0 := by
      rw [br_add, br_smul, br_cr, br_cr, h2, h3]; simp
    rw [split x]; exact h4
  · exfalso
    push Not at hb
    obtain ⟨y, hyU, hy⟩ : ∃ y ∈ U, ∀ b ∈ Φ, ⟪b, y⟫ ≠ 0 := by
      let S : Finset (Subspace ℝ U) := h.finite.toFinset.image fun b => LinearMap.ker ((innerₛₗ ℝ b : EV n →ₗ[ℝ] ℝ) ∘ₗ U.subtype)
      have h1 : (⊤ : Subspace ℝ U) ∉ S := fun h1 => by
        obtain ⟨b, hbΦ, h2⟩ := Finset.mem_image.1 h1
        obtain ⟨v, hv, h3⟩ := hb b (h.finite.mem_toFinset.1 hbΦ)
        have : (⟨v, hv⟩ : U) ∈ (⊤ : Subspace ℝ U) := trivial
        rw [← h2] at this
        exact h3 this
      have h2 := Subspace.biUnion_ne_univ_of_top_notMem h1
      obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 h2
      refine ⟨y.1, y.2, fun b hbΦ h3 => hy ?_⟩
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h.finite.mem_toFinset.2 hbΦ))) h3
    obtain ⟨g, hg, hgy⟩ : ∃ g ∈ simpleGroup a, ∀ j, 0 ≤ ⟪a j, g y⟫ := by
      have := finite_simpleGroup h hs
      let B := Basis.mk hs.indep hsp.ge
      let f : EV n →ₗ[ℝ] ℝ := B.constr ℝ fun _ => 1
      obtain ⟨p, hp⟩ : ∃ p : EV n, ∀ j, 0 < ⟪a j, p⟫ := by
        refine ⟨(InnerProductSpace.toDual ℝ (EV n)).symm f.toContinuousLinearMap, fun j => ?_⟩
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
        change 0 < f (a j)
        have : f (B j) = 1 := B.constr_basis ℝ _ j
        rw [Basis.mk_apply] at this
        rw [this]; exact one_pos
      obtain ⟨g, hg⟩ := Finite.exists_max (fun g : simpleGroup a => ⟪g.1 y, p⟫)
      refine ⟨g.1, g.2, fun j => ?_⟩
      have h1 := hg ⟨refl (a j) * g.1, mul_mem (Subgroup.subset_closure ⟨j, rfl⟩) g.2⟩
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at h1
      rw [refl_apply2 (h.norm _ (hs.mem j)), inner_sub_left, real_inner_smul_left] at h1
      by_contra hcon
      push Not at hcon
      nlinarith [hp j, mul_neg_of_neg_of_pos hcon (hp j)]
    have hgR : g ∈ reflGroup Φ := simple_le hs hg
    have h1 : g y ∈ chamber a := fun j => lt_of_le_of_ne (hgy j) fun h0 => by
      have h2 : g⁻¹ (a j) ∈ Φ := group_stable h ((reflGroup Φ).inv_mem hgR) _ (hs.mem j)
      refine hy _ h2 ?_
      rw [h0, ← g.inner_map_map (g⁻¹ (a j)) y]; congr 1; exact g.apply_symm_apply (a j)
    have h2 : g * u * g⁻¹ = 1 := eq_one_of_fix h hs (by
      rw [← reflGroup_eq h hs]; exact mul_mem (mul_mem hgR hu) ((reflGroup Φ).inv_mem hgR)) h1 (by
      change g (u (g⁻¹ (g y))) = g y
      rw [show g⁻¹ (g y) = y from g.symm_apply_apply y, hU y hyU])
    exact hu1 (by rw [mul_inv_eq_one] at h2; exact mul_left_cancel (h2.trans (mul_one g).symm))
end Root

section Rat
/-- the characteristic polynomial of `g` is rational when `g` is an integer matrix in a basis -/
theorem char_rat {ι : Type} [Fintype ι] [DecidableEq ι] (B : Basis ι ℝ (EV n)) {g : EV n ≃ₗᵢ[ℝ] EV n} (A : Matrix ι ι ℤ) (hA : ∀ j, g (B j) = ∑ i, (A i j : ℝ) • B i) :
    (cmat g).charpoly = (A.map (Int.castRingHom ℚ)).charpoly.map (algebraMap ℚ ℂ) := by
  have h1 : (mat g).charpoly = (g.toLinearEquiv : EV n →ₗ[ℝ] EV n).charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    congr 1
  have h2 : LinearMap.toMatrix B B (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) = A.map (Int.castRingHom ℝ) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (g (B j)) i = _
    rw [hA j, B.repr_sum_self]
    rfl
  have h3 := LinearMap.charpoly_toMatrix (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) B
  rw [h2] at h3
  rw [cmat, Matrix.charpoly_map, h1, ← h3, Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.map_map, Polynomial.map_map]
  congr 1

/-- conjugate roots of unity have the same multiplicity: `Φ_e^s` divides a rational polynomial with a root of order `e` and multiplicity at least `s` -/
theorem cyc_dvd {P : Polynomial ℚ} (hP : P ≠ 0) {e s : ℕ} (he : 0 < e) {μ : ℂ} (hμ : IsPrimitiveRoot μ e) (h : s ≤ (P.map (algebraMap ℚ ℂ)).rootMultiplicity μ) : Polynomial.cyclotomic e ℚ ^ s ∣ P := by
  have hm := Polynomial.cyclotomic_eq_minpoly_rat hμ he
  have hu : ¬ IsUnit (Polynomial.cyclotomic e ℚ) := (Polynomial.cyclotomic.irreducible_rat he).not_isUnit
  have hf : FiniteMultiplicity (Polynomial.cyclotomic e ℚ) P := FiniteMultiplicity.of_not_isUnit hu hP
  obtain ⟨Q, hQ, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  set k := multiplicity (Polynomial.cyclotomic e ℚ) P
  have hinj : Function.Injective (algebraMap ℚ ℂ) := (algebraMap ℚ ℂ).injective
  have h1 : (Q.map (algebraMap ℚ ℂ)).rootMultiplicity μ = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero fun h2 => hnd ?_
    rw [hm]
    refine minpoly.dvd ℚ μ ?_
    rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at h2
  have h2 : ((Polynomial.cyclotomic e ℚ).map (algebraMap ℚ ℂ)).rootMultiplicity μ ≤ 1 := by
    rw [Polynomial.map_cyclotomic]
    haveI : NeZero (e : ℂ) := ⟨Nat.cast_ne_zero.2 he.ne'⟩
    exact Polynomial.rootMultiplicity_le_one_of_separable (Polynomial.separable_cyclotomic e ℂ) μ
  have h3 : P.map (algebraMap ℚ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hP
  have h4 : (P.map (algebraMap ℚ ℂ)).rootMultiplicity μ ≤ k := by
    rw [hQ, Polynomial.map_mul, Polynomial.map_pow] at h3 ⊢
    rw [Polynomial.rootMultiplicity_mul h3, h1, add_zero, ← Polynomial.count_roots, Polynomial.roots_pow, Multiset.count_nsmul, Polynomial.count_roots]
    calc k * _ ≤ k * 1 := Nat.mul_le_mul_left _ h2
      _ = k := mul_one _
  exact (pow_dvd_pow _ (h.trans h4)).trans (by rw [hQ]; exact dvd_mul_right _ _)

/-- the eigenspace bound `s φ(e) ≤ n` -/
theorem totient_le {ι : Type} [Fintype ι] [DecidableEq ι] (B : Basis ι ℝ (EV n)) {g : EV n ≃ₗᵢ[ℝ] EV n} (A : Matrix ι ι ℤ) (hA : ∀ j, g (B j) = ∑ i, (A i j : ℝ) • B i) {e : ℕ} (he : 0 < e) {μ : ℂ} (hμ : IsPrimitiveRoot μ e) :
    finrank ℂ (Eg g μ) * e.totient ≤ n := by
  have h1 := char_rat B A hA
  set P := (A.map (Int.castRingHom ℚ)).charpoly with hPd
  have hP : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have h2 : finrank ℂ (Eg g μ) ≤ (P.map (algebraMap ℚ ℂ)).rootMultiplicity μ := by
    have h3 := LinearMap.finrank_genEigenspace_le (Matrix.toLin' (cmat g)) μ 1
    rw [Matrix.charpoly_toLin', h1] at h3
    exact h3
  have h3 := Polynomial.natDegree_le_of_dvd (cyc_dvd hP he hμ h2) hP
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_cyclotomic] at h3
  have h4 : P.natDegree = n := by
    rw [hPd, Matrix.charpoly_natDegree_eq_dim, ← Module.finrank_eq_card_basis B]; simp
  rwa [h4] at h3
end Rat
end MilnorFibres.Degrees
