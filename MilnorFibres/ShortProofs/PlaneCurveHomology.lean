/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.BranchedCover
import MilnorFibres.ShortProofs.PlaneCurves

/-!
# The first homology of the plane curve `P(x_0, x_1) = x_2^d`

PRINTED TEXT (Examples 1.3 and 10.4): the shape space is "the surface of genus $21$ with $8$ punctures".

HAND PROOF. Let `P` be a product of `d ≥ 2` pairwise nonproportional linear forms `l_0, ..., l_(d-1)` in two variables, and let `C` be the curve `P(x_0, x_1) = x_2^d` in the projective plane.
1. (`normal`) Take `u_1 = l_0` and `u_0 = λ l_1`. Each other `l_i` is a multiple of `u_0 - a_i u_1`, and the `d - 1` numbers `a_i` are different. For all but finitely many `λ` on a real line in `ℂ` they have different real parts. After a scaling of `x_2` the curve is `u_2^d = u_1 ∏ (u_0 - a u_1)`, with `a` in a set `A` of `d - 1` numbers.
2. The part `U` with `u_1 ≠ 0` is the affine curve `y^d = ∏ (x - a)`. By `BranchedCover.strip`, `H_1(U)` is free of the rank `(d-2)(d-1)`, and `1 + T_* + ... + T_*^(d-1) = 0` on it, where `T` multiplies `u_2` by `exp(2πi/d)`.
3. The curve has one point with `u_1 = 0`. Near it `s = u_1/u_0` and `y = u_2/u_0` satisfy `y^d = s ∏ (1 - a s)`. For small `s` the product has a continuous `d`-th root `g(s)`, and `w = y/g(s)` is a coordinate with `w^d = s`. So a neighbourhood `V` of the point is a disc, `U ∩ V` is the disc without its centre, and `T` is the rotation `w ↦ exp(2πi/d) w`, which is homotopic to the identity on `U ∩ V`.
4. By `HomologyOfCovers.cap` the map `H_1(U) → H_1(C)` is bijective. So `H_1(C)` is free of the rank `(d-1)(d-2)`.

FIDELITY STATEMENT. `curve_homology`: for `d ≥ 2` and each form `P` of degree `d` in two variables whose only critical point is `0`, the first singular homology with integral coefficients of the curve `curve d P`, that is `P(x_0, x_1) = x_2^d` in `ℙ ℂ (Fin 3 → ℂ)`, is free of the rank `(d-1)(d-2)`. This is the case of the degree-genus formula (N. Hitchin, Algebraic Curves, 2009, Theorem 23) that Examples 1.3 and 10.4 need: there `d = 8` and the rank is `42 = 2·21`. No cited theorem.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.PlaneCurveHomology
open MilnorFibres.HomologyOfCovers MilnorFibres.BranchedCover MilnorFibres.GenusOfSurface Set Topology Projectivization
open scoped LinearAlgebra.Projectivization
open MvPolynomial (eval pderiv)
open RankTwoForm (V2 curve lin det)
variable {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [CharZero k]
abbrev V3 : Type := Fin 3 → ℂ

/-- the map of the plane that a linear automorphism gives -/
theorem lin_homeo (A : V3 ≃ₗ[ℂ] V3) : ∃ h : Plane ≃ₜ Plane, ∀ (v : V3) (hv : v ≠ 0) (hv' : A v ≠ 0), h (mk ℂ v hv) = mk ℂ (A v) hv' := by
  have c : ∀ B : V3 ≃ₗ[ℂ] V3, Continuous (Projectivization.map B.toLinearMap B.injective) := fun B => by
    rw [isQuotientMap_mk'.continuous_iff]
    have h1 : Continuous fun v : {v : V3 // v ≠ 0} => B v.1 := (LinearMap.continuous_of_finiteDimensional B.toLinearMap).comp continuous_subtype_val
    exact continuous_mk h1 fun v => (LinearEquiv.map_ne_zero_iff B).2 v.2
  refine ⟨{ toFun := Projectivization.map A.toLinearMap A.injective, invFun := Projectivization.map A.symm.toLinearMap A.symm.injective, left_inv := fun p => ?_, right_inv := fun p => ?_, continuous_toFun := c A, continuous_invFun := c A.symm }, fun v hv hv' => rfl⟩
  · induction p using Projectivization.ind with
    | h v hv => rw [Projectivization.map_mk, Projectivization.map_mk]; congr 1; exact A.symm_apply_apply v
  · induction p using Projectivization.ind with
    | h v hv => rw [Projectivization.map_mk, Projectivization.map_mk]; congr 1; exact A.apply_symm_apply v

theorem mk_eq {v w : V3} (hv : v ≠ 0) (hw : w ≠ 0) (a : ℂ) (h : a • w = v) : mk ℂ v hv = mk ℂ w hw := (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, h⟩
theorem mk_co {v w : V3} (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) : mk ℂ v hv = mk ℂ w hw := by subst h; rfl

theorem ne1 (q : ℂ × ℂ) : (![q.1, 1, q.2] : V3) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem ne0 (q : ℂ × ℂ) : (![1, q.1, q.2] : V3) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
/-- the chart `x_1 = 1` -/
def e1 (q : ℂ × ℂ) : Plane := mk ℂ ![q.1, 1, q.2] (ne1 q)
/-- the chart `x_0 = 1` -/
def e0 (q : ℂ × ℂ) : Plane := mk ℂ ![1, q.1, q.2] (ne0 q)

theorem perm_emb (σ : Equiv.Perm (Fin 3)) (e : ℂ × ℂ → Plane) (h : ∀ q, ∃ hq, e q = mk ℂ ((![q.1, q.2, 1] : V3) ∘ σ) hq) : IsOpenEmbedding e := by
  obtain ⟨f, hf⟩ := lin_homeo (LinearEquiv.funCongrLeft ℂ ℂ σ)
  have : e = f ∘ aff ∘ (Homeomorph.finTwoArrow (X := ℂ)).symm := funext fun q => by
    obtain ⟨hq, h1⟩ := h q
    rw [h1]
    exact (hf ![q.1, q.2, 1] (aff_ne ![q.1, q.2]) hq).symm
  rw [this]
  exact f.isOpenEmbedding.comp (aff_emb.comp (Homeomorph.finTwoArrow (X := ℂ)).symm.isOpenEmbedding)

theorem e1_emb : IsOpenEmbedding e1 := perm_emb (Equiv.swap 1 2) e1 fun q => by
  have e : (![q.1, q.2, 1] : V3) ∘ Equiv.swap (1 : Fin 3) 2 = ![q.1, 1, q.2] := by funext i; fin_cases i <;> rfl
  exact ⟨by rw [e]; exact ne1 q, mk_co _ _ e.symm⟩
theorem e0_emb : IsOpenEmbedding e0 := perm_emb (finRotate 3).symm e0 fun q => by
  have e : (![q.1, q.2, 1] : V3) ∘ (finRotate 3).symm = ![1, q.1, q.2] := by funext i; fin_cases i <;> rfl
  exact ⟨by rw [e]; exact ne0 q, mk_co _ _ e.symm⟩

/-- the part of a plane set in a chart -/
theorem chart {e : ℂ × ℂ → Plane} (he : IsOpenEmbedding e) {X : Set Plane} {S : Set ℂ} {d : ℕ} {p : ℂ → ℂ} (h : ∀ q : ℂ × ℂ, q.1 ∈ S → (e q ∈ X ↔ q.2 ^ d = p q.1))
    (U : Set X) (hU : ∀ x : X, x ∈ U ↔ ∃ q : ℂ × ℂ, q.1 ∈ S ∧ e q = x.1) : ∃ f : Cu d p S ≃ₜ U, ∀ q, (f q).1.1 = e q.1 := by
  let f : Cu d p S → X := fun q => ⟨e q.1, (h q.1 q.2.1).2 q.2.2⟩
  have hf : IsEmbedding f := by
    have a : Continuous f := (he.continuous.comp continuous_subtype_val).subtype_mk _
    refine IsEmbedding.of_comp a continuous_subtype_val ?_
    exact he.isEmbedding.comp IsEmbedding.subtypeVal
  have hr : range f = U := by
    ext x; rw [hU]; constructor
    · rintro ⟨q, rfl⟩; exact ⟨q.1, q.2.1, rfl⟩
    · rintro ⟨q, hq, hx⟩; exact ⟨⟨q, hq, (h q hq).1 (by rw [hx]; exact x.2)⟩, Subtype.ext hx⟩
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hr), fun q => rfl⟩

section Normal
variable {d : ℕ} (hd : 2 ≤ d) (A : Finset ℂ) (hA : ∀ a ∈ A, ∀ b ∈ A, a.re = b.re → a = b) (hc : A.card = d - 1)

/-- the function near the point at infinity: `y^d = s ∏ (1 - a s)` -/
def pinf (A : Finset ℂ) (s : ℂ) : ℂ := s * ∏ a ∈ A, (1 - a * s)

theorem ginf (hd : 1 ≤ d) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ g : ℂ → ℂ, ContinuousOn g (Metric.ball 0 ρ) ∧ (∀ s ∈ Metric.ball (0 : ℂ) ρ, g s ≠ 0) ∧ ∀ s ∈ Metric.ball (0 : ℂ) ρ, pinf A s = (s - 0) * g s ^ d := by
  let c : ℝ := 1 + ∑ a ∈ A, ‖a‖
  have hc : 0 < c := by have : 0 ≤ ∑ a ∈ A, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a; show 0 < 1 + _; linarith
  have key : ∀ a ∈ A, ∀ s ∈ Metric.ball (0 : ℂ) (1 / c), 0 < (1 - a * s).re := fun a ha s hs => by
    rw [mem_ball_zero_iff, lt_div_iff₀ hc] at hs
    have h1 : ‖a‖ ≤ c := by have := Finset.single_le_sum (f := fun a : ℂ => ‖a‖) (fun a _ => norm_nonneg a) ha; show _ ≤ 1 + _; linarith
    have h2 : (a * s).re < 1 := lt_of_le_of_lt ((Complex.re_le_norm _).trans (by rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) hs
    rw [Complex.sub_re, Complex.one_re]; linarith
  refine ⟨1 / c, by positivity, fun s => ∏ a ∈ A, (1 - a * s) ^ ((d : ℂ)⁻¹), ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact continuousOn_finsetProd _ fun a ha => ContinuousOn.cpow_const (by fun_prop) fun s hs => Or.inl (key a ha s hs)
  · refine Finset.prod_ne_zero_iff.2 fun a ha h => ?_
    rw [Complex.cpow_eq_zero_iff] at h
    have := key a ha s hs; rw [h.1] at this; exact lt_irrefl _ this
  · rw [sub_zero, pinf, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun a _ => (Complex.cpow_nat_inv_pow _ (by omega)).symm

/-- the part near infinity without the point: path connected, and `T` is homotopic to the identity -/
theorem punct (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) {p g : ℂ → ℂ} (g1 : ContinuousOn g (Metric.ball 0 ρ)) (g2 : ∀ s ∈ Metric.ball (0 : ℂ) ρ, g s ≠ 0) (g3 : ∀ s ∈ Metric.ball (0 : ℂ) ρ, p s = (s - 0) * g s ^ d) :
    PathConnectedSpace (Cu d p (Metric.ball 0 ρ \ {0})) ∧ ContinuousMap.Homotopic (Tu hd p (Metric.ball 0 ρ \ {0})) (ContinuousMap.id _) := by
  have dc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have nu : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  constructor
  · let D : Set (ℝ × ℝ) := Ioo 0 ρ ×ˢ univ
    have cD : IsPathConnected D := ((convex_Ioo 0 ρ).prod convex_univ).isPathConnected ⟨(ρ / 2, 0), ⟨by linarith, by linarith⟩, trivial⟩
    haveI := isPathConnected_iff_pathConnectedSpace.1 cD
    let s : D → ℂ := fun z => (z.1.1 : ℂ) * Complex.exp (((d * z.1.2 : ℝ) : ℂ) * Complex.I)
    let w : D → ℂ := fun z => ((z.1.1 ^ ((d : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp ((z.1.2 : ℂ) * Complex.I)
    have hw : ∀ z, w z ^ d = s z := fun z => by
      show (((z.1.1 ^ ((d : ℝ)⁻¹) : ℝ) : ℂ) * _) ^ d = (z.1.1 : ℂ) * _
      rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow z.2.1.1.le (by omega)]
      congr 2; push_cast; ring
    have ns : ∀ z, ‖s z‖ = z.1.1 := fun z => by
      show ‖(z.1.1 : ℂ) * _‖ = _
      rw [norm_mul, nu, mul_one, Complex.norm_real, Real.norm_of_nonneg z.2.1.1.le]
    have bs : ∀ z, s z ∈ Metric.ball (0 : ℂ) ρ \ {0} := fun z => ⟨by rw [mem_ball_zero_iff, ns]; exact z.2.1.2, fun h => by
      have := ns z; rw [show s z = 0 from h, norm_zero] at this; exact absurd z.2.1.1 (by rw [← this]; exact lt_irrefl _)⟩
    have c1 : Continuous fun z : D => (z.1.1 : ℝ) := continuous_fst.comp continuous_subtype_val
    have c2 : Continuous fun z : D => (z.1.2 : ℝ) := continuous_snd.comp continuous_subtype_val
    have cs : Continuous s := (Complex.continuous_ofReal.comp c1).mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul c2)).mul continuous_const))
    have cw : Continuous w := (Complex.continuous_ofReal.comp (c1.rpow_const fun z => Or.inl z.2.1.1.ne')).mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp c2).mul continuous_const))
    let F : D → Cu d p (Metric.ball 0 ρ \ {0}) := fun z => ⟨(s z, w z * g (s z)), bs z, by rw [mul_pow, hw, g3 _ (bs z).1, sub_zero]⟩
    have cF : Continuous F := (cs.prodMk (cw.mul (g1.comp_continuous cs fun z => (bs z).1))).subtype_mk _
    refine Function.Surjective.pathConnectedSpace (f := F) (fun q => ?_) cF
    obtain ⟨⟨x, y⟩, ⟨hx, hx0⟩, hy⟩ := q
    replace hx0 : x ≠ 0 := hx0
    replace hx : x ∈ Metric.ball (0 : ℂ) ρ := hx
    replace hy : y ^ d = p x := hy
    let u := y / g x
    have hu : u ^ d = x := by show (y / g x) ^ d = x; rw [div_pow, hy, g3 x hx, sub_zero, mul_div_assoc, div_self (pow_ne_zero _ (g2 x hx)), mul_one]
    have hn : ‖x‖ ^ ((d : ℝ)⁻¹) = ‖u‖ := by rw [← hu, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)]
    let z : D := ⟨(‖x‖, u.arg), ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx⟩, trivial⟩
    have ew : w z = u := by show ((‖x‖ ^ ((d : ℝ)⁻¹) : ℝ) : ℂ) * _ = u; rw [hn]; exact Complex.norm_mul_exp_arg_mul_I u
    have es : s z = x := by rw [← hw, ew, hu]
    refine ⟨z, Subtype.ext ?_⟩
    show (s z, w z * g (s z)) = (x, y)
    rw [ew, es]; show (x, y / g x * g x) = _; rw [div_mul_cancel₀ _ (g2 x hx)]
  · let r : unitInterval → ℂ := fun t => Complex.exp (((2 * Real.pi * t.1 : ℝ) : ℂ) * Complex.I)
    let r' : unitInterval → ℂ := fun t => Complex.exp (((2 * Real.pi * t.1 / d : ℝ) : ℂ) * Complex.I)
    have hr : ∀ t, r' t ^ d = r t := fun t => by
      show Complex.exp _ ^ d = Complex.exp _
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
    have cr : Continuous r := Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul continuous_const)
    have cr' : Continuous r' := Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_subtype_val).div_const _)).mul continuous_const)
    have bs : ∀ (t : unitInterval) (q : Cu d p (Metric.ball 0 ρ \ {0})), q.1.1 * r t ∈ Metric.ball (0 : ℂ) ρ \ {0} := fun t q =>
      ⟨by rw [mem_ball_zero_iff, norm_mul, nu, mul_one]; exact mem_ball_zero_iff.1 q.2.1.1, mul_ne_zero q.2.1.2 (Complex.exp_ne_zero _)⟩
    have h1 := continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := Cu d p (Metric.ball 0 ρ \ {0})))
    have h3 : Continuous fun z : unitInterval × Cu d p (Metric.ball 0 ρ \ {0}) => z.2.1.1 := continuous_fst.comp h1
    have h4 : Continuous fun z : unitInterval × Cu d p (Metric.ball 0 ρ \ {0}) => z.2.1.2 := continuous_snd.comp h1
    have c1 : Continuous fun z : unitInterval × Cu d p (Metric.ball 0 ρ \ {0}) => z.2.1.1 * r z.1 := h3.mul (cr.comp continuous_fst)
    let H : ContinuousMap.Homotopy (ContinuousMap.id (Cu d p (Metric.ball 0 ρ \ {0}))) (Tu hd p (Metric.ball 0 ρ \ {0})) :=
      { toFun := fun z => ⟨(z.2.1.1 * r z.1, z.2.1.2 / g z.2.1.1 * r' z.1 * g (z.2.1.1 * r z.1)), bs _ _, by
          have e := z.2.2.2
          rw [g3 _ z.2.2.1.1, sub_zero] at e
          show (z.2.1.2 / g z.2.1.1 * r' z.1 * _) ^ d = p _
          rw [g3 _ (bs _ _).1, mul_pow, mul_pow, div_pow, e, hr, mul_div_assoc, div_self (pow_ne_zero _ (g2 _ z.2.2.1.1)), mul_one, sub_zero]⟩
        continuous_toFun := Continuous.subtype_mk (c1.prodMk (((h4.div (g1.comp_continuous h3 fun z => z.2.2.1.1) fun z => g2 _ z.2.2.1.1).mul (cr'.comp continuous_fst)).mul (g1.comp_continuous c1 fun z => (bs _ _).1))) _
        map_zero_left := fun q => Subtype.ext (by
          have a : r 0 = 1 := by show Complex.exp (((2 * Real.pi * 0 : ℝ) : ℂ) * _) = 1; simp
          have b : r' 0 = 1 := by show Complex.exp (((2 * Real.pi * 0 / d : ℝ) : ℂ) * _) = 1; simp
          show (q.1.1 * r 0, q.1.2 / g q.1.1 * r' 0 * g (q.1.1 * r 0)) = q.1
          rw [a, b, mul_one, mul_one, div_mul_cancel₀ _ (g2 _ q.2.1.1)])
        map_one_left := fun q => Subtype.ext (by
          have a : r 1 = 1 := by
            show Complex.exp (((2 * Real.pi * 1 : ℝ) : ℂ) * _) = 1
            rw [mul_one]; push_cast; exact Complex.exp_two_pi_mul_I
          have b : r' 1 = ze d := by
            show Complex.exp (((2 * Real.pi * 1 / d : ℝ) : ℂ) * _) = Complex.exp _
            congr 1; push_cast; ring
          show (q.1.1 * r 1, q.1.2 / g q.1.1 * r' 1 * g (q.1.1 * r 1)) = (q.1.1, ze d * q.1.2)
          rw [a, b, mul_one, mul_assoc, mul_comm (ze d), ← mul_assoc, div_mul_cancel₀ _ (g2 _ q.2.1.1), mul_comm]) }
    exact ⟨H.symm⟩

include hd hA hc in
/-- **the curve in normal form** -/
theorem normal_homology {X : Set Plane} (hX : ∀ (v : V3) (hv : v ≠ 0), mk ℂ v hv ∈ X ↔ v 2 ^ d = v 1 * ∏ a ∈ A, (v 0 - a * v 1)) :
    Module.Free k (Hh k 1 X) ∧ Module.finrank k (Hh k 1 X) = (d - 2) * (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  -- the map `T`
  let c : V3 := ![1, 1, ze d]
  have hc0 : ∀ i, c i ≠ 0 := fun i => by
    have := (ze_prim hd1).ne_zero (by omega)
    fin_cases i
    · exact one_ne_zero
    · exact one_ne_zero
    · exact this
  let LT : V3 ≃ₗ[ℂ] V3 := LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℂ ℂ (c i) (hc0 i)
  have hLT : ∀ v : V3, LT v = ![v 0, v 1, ze d * v 2] := fun v => by
    funext i; fin_cases i
    · exact one_mul _
    · exact one_mul _
    · rfl
  obtain ⟨hT, hT'⟩ := lin_homeo LT
  have TM : ∀ (v : V3) (hv : v ≠ 0) (hv' : (![v 0, v 1, ze d * v 2] : V3) ≠ 0), hT (mk ℂ v hv) = mk ℂ _ hv' := fun v hv hv' =>
    (hT' v hv (by rw [hLT]; exact hv')).trans (mk_co _ _ (hLT v))
  have nz : ∀ (v : V3) (hv : v ≠ 0), (![v 0, v 1, ze d * v 2] : V3) ≠ 0 := fun v hv => by rw [← hLT]; exact (LinearEquiv.map_ne_zero_iff LT).2 hv
  have TX : ∀ p ∈ X, hT p ∈ X := fun p hp => by
    induction p using Projectivization.ind with
    | h v hv =>
      rw [TM v hv (nz v hv), hX]
      show (ze d * v 2) ^ d = v 1 * ∏ a ∈ A, (v 0 - a * v 1)
      rw [mul_pow, ze_pow hd1, one_mul]; exact (hX v hv).1 hp
  let T : C(X, X) := ⟨fun x => ⟨hT x.1, TX _ x.2⟩, (hT.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have T1 : ∀ q, hT (e1 q) = e1 (q.1, ze d * q.2) := fun q => TM _ _ (ne1 (q.1, ze d * q.2))
  have T0 : ∀ q, hT (e0 q) = e0 (q.1, ze d * q.2) := fun q => TM _ _ (ne0 (q.1, ze d * q.2))
  have Td : ∀ x, T^[d] x = x := fun x => Subtype.ext (by
    obtain ⟨p, hp⟩ := x
    induction p using Projectivization.ind with
    | h v hv =>
      have : ∀ j, ∃ h, (T^[j] ⟨mk ℂ v hv, hp⟩).1 = mk ℂ ![v 0, v 1, ze d ^ j * v 2] h := fun j => by
        induction j with
        | zero =>
          have e : (![v 0, v 1, ze d ^ 0 * v 2] : V3) = v := by funext i; fin_cases i <;> simp
          exact ⟨by rw [e]; exact hv, mk_co _ _ e.symm⟩
        | succ j ih =>
          obtain ⟨h, ih⟩ := ih
          rw [Function.iterate_succ_apply']
          have e : (![v 0, v 1, ze d * (ze d ^ j * v 2)] : V3) = ![v 0, v 1, ze d ^ (j + 1) * v 2] := by rw [pow_succ', mul_assoc]
          refine ⟨by rw [← e]; exact nz _ h, ?_⟩
          show hT (T^[j] ⟨mk ℂ v hv, hp⟩).1 = _
          rw [ih, TM _ h (nz _ h)]
          exact mk_co _ _ e
      obtain ⟨h, e⟩ := this d
      rw [e]
      exact mk_co _ _ (by rw [ze_pow hd1, one_mul]; funext i; fin_cases i <;> rfl))
  obtain ⟨ρ, hρ, g, g1, g2, g3⟩ := ginf A hd1
  let B : Set ℂ := Metric.ball 0 ρ
  let R : Set ℂ := {x | x.re ∈ (univ : Set ℝ)}
  let U : Set X := {x | ∃ q : ℂ × ℂ, q.1 ∈ R ∧ e1 q = x.1}
  let V : Set X := {x | ∃ q : ℂ × ℂ, q.1 ∈ B ∧ e0 q = x.1}
  have oU : IsOpen U := by
    have : U = Subtype.val ⁻¹' range e1 := by ext x; exact ⟨fun ⟨q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, trivial, h⟩⟩
    rw [this]; exact e1_emb.isOpen_range.preimage continuous_subtype_val
  have oV : IsOpen V := by
    have : V = Subtype.val ⁻¹' (e0 '' (Prod.fst ⁻¹' B)) := by ext x; exact ⟨fun ⟨q, h, h'⟩ => ⟨q, h, h'⟩, fun ⟨q, h, h'⟩ => ⟨q, h, h'⟩⟩
    rw [this]; exact (e0_emb.isOpenMap _ (Metric.isOpen_ball.preimage continuous_fst)).preimage continuous_subtype_val
  have UV : U ∪ V = univ := eq_univ_of_forall fun x => by
    obtain ⟨p, hp⟩ := x
    induction p using Projectivization.ind with
    | h v hv =>
      by_cases h1 : v 1 = 0
      · have h2 := (hX v hv).1 hp
        rw [h1, zero_mul] at h2
        have h2 : v 2 = 0 := pow_eq_zero_iff (by omega) |>.1 h2
        have h0 : v 0 ≠ 0 := fun h => hv (funext fun i => by fin_cases i <;> assumption)
        refine Or.inr ⟨(0, 0), Metric.mem_ball_self hρ, mk_eq _ _ (v 0)⁻¹ (funext fun i => ?_)⟩
        fin_cases i <;> simp [h0, h1, h2]
      · refine Or.inl ⟨(v 0 / v 1, v 2 / v 1), trivial, mk_eq _ _ (v 1)⁻¹ (funext fun i => ?_)⟩
        fin_cases i <;> simp [h1, div_eq_inv_mul]
  have t1 : MapsTo T U U := by rintro x ⟨q, h, h'⟩; exact ⟨(q.1, ze d * q.2), h, by rw [← T1, h']; rfl⟩
  have t2 : MapsTo T V V := by rintro x ⟨q, h, h'⟩; exact ⟨(q.1, ze d * q.2), h, by rw [← T0, h']; rfl⟩
  obtain ⟨fU, hfU⟩ := chart e1_emb (X := X) (S := R) (d := d) (p := fun x => ∏ a ∈ A, (x - a)) (fun q _ => by
    refine (hX _ _).trans ?_
    show q.2 ^ d = 1 * ∏ a ∈ A, (q.1 - a * 1) ↔ _
    simp only [one_mul, mul_one]) U fun x => Iff.rfl
  have c0 : ∀ q : ℂ × ℂ, e0 q ∈ X ↔ q.2 ^ d = pinf A q.1 := fun q => hX _ _
  obtain ⟨fV, hfV⟩ := chart e0_emb (X := X) (S := B) (d := d) (p := pinf A) (fun q _ => c0 q) V fun x => Iff.rfl
  obtain ⟨fI, hfI⟩ := chart e0_emb (X := X) (S := B \ {0}) (d := d) (p := pinf A) (fun q _ => c0 q) (U ∩ V) fun x => by
    constructor
    · rintro ⟨⟨q', -, h'⟩, q, hq, h⟩
      refine ⟨q, ⟨hq, fun h0 => ?_⟩, h⟩
      rw [← h] at h'
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 h'
      have := congrFun ha 1
      replace this : a * q.1 = 1 := this
      rw [show q.1 = 0 from h0, mul_zero] at this; exact zero_ne_one this
    · rintro ⟨q, ⟨hq, h0⟩, h⟩
      have h0 : q.1 ≠ 0 := h0
      refine ⟨⟨(1 / q.1, q.2 / q.1), trivial, ?_⟩, q, hq, h⟩
      rw [← h]
      refine mk_eq _ _ (q.1)⁻¹ (funext fun i => ?_)
      fin_cases i <;> simp [h0, div_eq_inv_mul]
  haveI := base hd1 (convex_ball (0 : ℂ) ρ) (Metric.mem_ball_self hρ) g1 g2 g3
  haveI : ContractibleSpace V := fV.symm.contractibleSpace
  obtain ⟨pc, ⟨H⟩⟩ := punct hd1 hρ g1 g2 g3
  have cU := strip (k := k) hd1 A hA (d - 2) univ isOpen_univ ordConnected_univ (by
    have : {a : ℂ | a ∈ A ∧ a.re ∈ (univ : Set ℝ)} = (A : Set ℂ) := by ext a; simp
    rw [this, Set.ncard_coe_finset, hc]; omega)
  refine cap (k := k) oU oV UV T t1 t2 hd1 (cU.homeo fU fun q => Subtype.ext (Subtype.ext ?_)) (h1_contr k V) (fI.surjective.pathConnectedSpace fI.continuous) ?_
  · rw [hfU]
    show _ = hT (fU q).1.1
    rw [hfU, T1]; rfl
  · let F1 : C(Cu d (pinf A) (B \ {0}), ↥(U ∩ V)) := ⟨fI, fI.continuous⟩
    let F2 : C(↥(U ∩ V), Cu d (pinf A) (B \ {0})) := ⟨fI.symm, fI.symm.continuous⟩
    have e : rs T (t1.inter_inter t2) = (F1.comp (Tu hd1 (pinf A) (B \ {0}))).comp F2 := ContinuousMap.ext fun x => by
      obtain ⟨q, rfl⟩ := fI.surjective x
      refine Subtype.ext (Subtype.ext ?_)
      show hT (fI q).1.1 = (fI (Tu hd1 (pinf A) (B \ {0}) (fI.symm (fI q)))).1.1
      rw [fI.symm_apply_apply, hfI, hfI, T0]; rfl
    have e' : ContinuousMap.id ↥(U ∩ V) = (F1.comp (ContinuousMap.id _)).comp F2 := ContinuousMap.ext fun x => (fI.apply_symm_apply x).symm
    rw [e, e']
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.comp (.refl _) ⟨H⟩) (.refl _)
end Normal

/-- different complex numbers get different real parts after a multiplication -/
theorem sep {ι : Type} [Finite ι] (b : ι → ℂ) (hb : Function.Injective b) : ∃ l : ℂ, l ≠ 0 ∧ ∀ i j, (l * b i).re = (l * b j).re → i = j := by
  classical
  haveI := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun p : ι × ι => (b p.1 - b p.2).re / (b p.1 - b p.2).im)
  refine ⟨1 + t * Complex.I, fun h => by have := congrArg Complex.re h; simp at this, fun i j h => ?_⟩
  by_contra hij
  have h1 : (b i - b j).re = t * (b i - b j).im := by
    simp at h ⊢; linarith
  by_cases h2 : (b i - b j).im = 0
  · rw [h2, mul_zero] at h1
    exact hij (hb (sub_eq_zero.1 (Complex.ext h1 h2)))
  · exact ht (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, by rw [h1]; field_simp⟩)

/-- **the first homology of the curve `P(x_0, x_1) = x_2^d`** -/
theorem curve_homology {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous d) (hs : ∀ x : V2, fderiv ℂ (fun z : V2 => eval z P) x = 0 ↔ x = 0) :
    Module.Free k (Hh k 1 (planeCurve (curve d P))) ∧ Module.finrank k (Hh k 1 (planeCurve (curve d P))) = (d - 1) * (d - 2) := by
  classical
  obtain ⟨l, hl, hPl⟩ := (RankTwoForm.crit_iff hd P).1 ⟨hP, hs⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let o : Fin n := ⟨0, by omega⟩
  set D := det (l o.succ) (l 0) with hD
  have D0 : D ≠ 0 := hl _ _ (Fin.succ_ne_zero _)
  let α : Fin n → ℂ := fun i => det (l i.succ) (l 0) / D
  let β : Fin n → ℂ := fun i => det (l o.succ) (l i.succ) / D
  have α0 : ∀ i, α i ≠ 0 := fun i => div_ne_zero (hl _ _ (Fin.succ_ne_zero _)) D0
  have hlin : ∀ i (x : V2), eval x (lin (l i.succ)) = α i * eval x (lin (l o.succ)) + β i * eval x (lin (l 0)) := fun i x => by
    rw [RankTwoForm.ev_lin, RankTwoForm.ev_lin, RankTwoForm.ev_lin]
    show _ = det (l i.succ) (l 0) / D * _ + det (l o.succ) (l i.succ) / D * _
    field_simp
    rw [hD]; unfold det; ring
  let b : Fin n → ℂ := fun i => -β i / α i
  have hb : Function.Injective b := fun i j h => by
    by_contra hij
    have h1 : β i * α j = β j * α i := by
      have : -β i / α i = -β j / α j := h
      rw [div_eq_div_iff (α0 i) (α0 j)] at this; linear_combination -this
    refine hl i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) ?_
    have h2 : det (l o.succ) (l i.succ) * det (l j.succ) (l 0) = det (l o.succ) (l j.succ) * det (l i.succ) (l 0) := by
      have : det (l o.succ) (l i.succ) / D * (det (l j.succ) (l 0) / D) = det (l o.succ) (l j.succ) / D * (det (l i.succ) (l 0) / D) := h1
      field_simp at this; exact this
    have h3 : det (l i.succ) (l j.succ) * D = det (l o.succ) (l j.succ) * det (l i.succ) (l 0) - det (l o.succ) (l i.succ) * det (l j.succ) (l 0) := by
      rw [hD]; unfold det; ring
    rw [h2, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_right D0
  obtain ⟨m, m0, hm⟩ := sep b hb
  let A : Finset ℂ := Finset.univ.image fun i => m * b i
  have inj : Function.Injective fun i => m * b i := fun i j h => hm i j (congrArg Complex.re h)
  have hA : ∀ a ∈ A, ∀ a' ∈ A, a.re = a'.re → a = a' := fun a ha a' ha' h => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha'
    show m * b i = m * b j
    rw [hm i j h]
  have cA : A.card = n + 1 - 1 := by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]; rfl
  -- the constant
  let κ : ℂ := ∏ i, α i / m
  have κ0 : κ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (α0 i) m0
  let c : ℂ := κ ^ (((n + 1 : ℕ) : ℂ)⁻¹)
  have hc : c ^ (n + 1) = κ := Complex.cpow_nat_inv_pow _ (by omega)
  have c0 : c ≠ 0 := fun h => κ0 (by rw [← hc, h, zero_pow (by omega)])
  have hev : ∀ x : V2, eval x P = κ * (eval x (lin (l 0)) * ∏ a ∈ A, (m * eval x (lin (l o.succ)) - a * eval x (lin (l 0)))) := fun x => by
    rw [hPl, map_prod, Fin.prod_univ_succ, Finset.prod_image fun i _ j _ h => inj h]
    rw [show κ * (eval x (lin (l 0)) * ∏ i, (m * eval x (lin (l o.succ)) - m * b i * eval x (lin (l 0)))) = eval x (lin (l 0)) * (κ * ∏ i, (m * eval x (lin (l o.succ)) - m * b i * eval x (lin (l 0)))) by ring,
      show κ = ∏ i, α i / m from rfl, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hlin]
    show _ = α i / m * (m * _ - m * (-β i / α i) * _)
    have := α0 i
    field_simp
    ring
  -- the coordinates
  let L : V3 →ₗ[ℂ] V3 := LinearMap.pi ![m • ((l o.succ 0) • LinearMap.proj 0 + (l o.succ 1) • LinearMap.proj 1), (l 0 0) • LinearMap.proj 0 + (l 0 1) • LinearMap.proj 1, c⁻¹ • LinearMap.proj 2]
  have L0 : ∀ v, L v 0 = m * eval ![v 0, v 1] (lin (l o.succ)) := fun v => by rw [RankTwoForm.ev_lin]; rfl
  have L1 : ∀ v, L v 1 = eval ![v 0, v 1] (lin (l 0)) := fun v => by rw [RankTwoForm.ev_lin]; rfl
  have L2 : ∀ v, L v 2 = c⁻¹ * v 2 := fun v => rfl
  have Li : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    have a0 := congrFun hv 0; have a1 := congrFun hv 1; have a2 := congrFun hv 2
    rw [L0] at a0; rw [L1] at a1; rw [L2] at a2
    have a0 := (mul_eq_zero.1 a0).resolve_left m0
    have a2 := (mul_eq_zero.1 a2).resolve_left (inv_ne_zero c0)
    rw [RankTwoForm.ev_lin] at a0 a1
    replace a0 : l o.succ 0 * v 0 + l o.succ 1 * v 1 = 0 := a0
    replace a1 : l 0 0 * v 0 + l 0 1 * v 1 = 0 := a1
    have hD' : D = l o.succ 0 * l 0 1 - l o.succ 1 * l 0 0 := rfl
    have e0 : D * v 0 = 0 := by rw [hD']; linear_combination l 0 1 * a0 - l o.succ 1 * a1
    have e1 : D * v 1 = 0 := by rw [hD']; linear_combination l o.succ 0 * a1 - l 0 0 * a0
    funext i; fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_left D0
    · exact (mul_eq_zero.1 e1).resolve_left D0
    · exact a2
  let E : V3 ≃ₗ[ℂ] V3 := LinearEquiv.ofInjectiveEndo L Li
  have hE : ∀ v, E v = L v := fun v => rfl
  obtain ⟨h, hh⟩ := lin_homeo E
  obtain ⟨F, R⟩ := normal_homology (k := k) hd A hA cA (X := h '' planeCurve (curve (n + 1) P)) fun v hv => by
    obtain ⟨u, rfl⟩ := E.surjective v
    have hu : u ≠ 0 := fun h => hv (by rw [h, map_zero])
    rw [← hh u hu hv, h.injective.mem_set_image, mem_curve (curve_hom hP) u hu, RankTwoForm.ev_curve, sub_eq_zero, hev, hE, L0, L1, L2, mul_pow, inv_pow, hc]
    constructor
    · intro e; rw [← e, inv_mul_cancel_left₀ κ0]
    · intro e; rw [← e, mul_inv_cancel_left₀ κ0]
  let e := eqv (k := k) (h.image (planeCurve (curve (n + 1) P))).toHomotopyEquiv 1
  exact ⟨Module.Free.of_equiv e.symm, by rw [e.finrank_eq, R, mul_comm]⟩
end MilnorFibres.PlaneCurveHomology
end
#print axioms MilnorFibres.PlaneCurveHomology.curve_homology
