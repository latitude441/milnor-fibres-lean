/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.OmmNonneg
import Library.MilnorTools.HopfGeTwo
import Library.MilnorTools.LiftOfFlat

/-!
# Section 1.1: the least degree of a real group is `2`, and the unit sphere of `V` is a retract of `{⟨x, x⟩ = 1}`

PRINTED TEXT (Section 1.1, on the theorem of Orlik on the invariant of least degree of a Shephard group: "its Milnor fibre has an equivariant strong deformation retraction onto a simplicial complex"): "For a real group this degree is $2$, and the unit sphere of $V$ is such a retract of $\{\ip xx=1\}$."

HAND PROOF. The form `⟨x, x⟩` is invariant, homogeneous of degree `2` and not `0`. An invariant form `l` of degree `1` is linear, and `l(b) = l(s_b b) = -l(b)` for a simple root `b`, so `l(b) = 0` for all simple roots and `l = 0`.
Let `x = r + i j` with `r`, `j` in `V`, `a = ⟨r, r⟩`, `b = ⟨j, j⟩`. The equation `⟨x, x⟩ = 1` says `a - b = 1` and `⟨r, j⟩ = 0`. For `t` in `[0, 1]` let `H_t(x) = ((1 + t² b)/a)^(1/2) r + i t j`. Here `a = 1 + b ≥ 1`. Then `⟨H_t(x), H_t(x)⟩ = 1 + t² b - t² b = 1`, `H_1(x) = x`, `H_0(x) = r/a^(1/2)` is a unit vector of `V`, and `H_t(x) = x` if `j = 0`. The formula uses only the form, so `H` commutes with `W`, with `-1` and with complex conjugation.

FIDELITY. `V_ℂ = B → ℂ` in the coordinates of the simple roots, and the roots have length `1` in Lean, so `⟨x, x⟩ = 2 bil M x x`; `Quad` is `{x : 2 bil M x x = 1}`. `V` is the set of the vectors with real coordinates (`cjv x = x`), and `RealSphere` is the set of these in `Quad`.
`least_degree`: (1) an invariant homogeneous polynomial of degree `1` is `0`; (2) there is an invariant homogeneous polynomial of degree `2` that is not `0`, and its values are `2 bil M x x`. Constants (degree `0`) are not counted, as is usual. `sphere_retract`: a continuous map `H` on `[0, 1] × Quad` to `Quad` with `H 1 = id`, `H 0` onto the real unit sphere, `H t x = x` for each `t` and each `x` of the sphere. So the retraction is strong; in the orientation of the time that is common, it is `t ↦ H (1 - t)`. It commutes with `W × μ_2`, where `μ_2 = {1, -1}` acts by scalars (`μ_d` for the degree `d = 2`), and with conjugation. The text says "retract onto a simplicial complex" for the general theorem; the sphere of `V` is the realization of the Coxeter complex, and this known fact is not in the statement. The theorem of Orlik is not used. `W` is finite; it need not be irreducible. `B` is not empty in (2).

Reader verdicts:
- `MilnorFibres.RealQuadric.least_degree`: SAME, Section 1.1, the least degree of a real group: No invariant form of degree 1 except 0, and 2(z,z), the printed <z,z>, is an invariant form of degree 2.
- `MilnorFibres.RealQuadric.sphere_retract`: WEAKER, Section 1.1, the unit sphere is a retract of the quadric: Missing: the sphere is a simplicial complex with the action ('such a retract' refers to a retraction onto a simplicial complex); the equivariant strong deformation retraction of {<x,x>=1} onto the unit sphere is complete.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RealQuadric
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open LOC6Z (bil)
open MILROT (cjv cjv_cjv cjv_c cjv_smul cjv_W kap)
open scoped ComplexConjugate
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- `{x : ⟨x, x⟩ = 1}` -/
def Quad (M : CoxeterMatrix B) : Set (B → ℂ) := {x | 2 * bil M x x = 1}

/-- the unit sphere of `V` -/
def RealSphere (M : CoxeterMatrix B) : Set (B → ℂ) := {x | x ∈ Quad M ∧ cjv x = x}

/-- the vector of `V` of the real parts of the coordinates -/
def reV (x : B → ℂ) : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (x i).re
/-- the vector of `V` of the imaginary parts of the coordinates -/
def imV (x : B → ℂ) : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (x i).im

theorem cv_ap (v : B →₀ ℝ) (i : B) : (cv v : B → ℂ) i = (v i : ℂ) := rfl

theorem split (x : B → ℂ) : x = cv (reV x) + Complex.I • cv (imV x) := by
  funext i
  change x i = ((x i).re : ℂ) + Complex.I * ((x i).im : ℂ)
  rw [mul_comm]; exact (Complex.re_add_im _).symm

theorem bil_cv (u v : B →₀ ℝ) : bil M (cv u) (cv v) = ((bf u v : ℝ) : ℂ) := by rw [CLBOUND.bil_vec, LINEZ.pr_cv]

theorem bil_split (u v : B →₀ ℝ) : bil M (cv u + Complex.I • cv v) (cv u + Complex.I • cv v) = ((bf u u - bf v v : ℝ) : ℂ) + ((2 * bf u v : ℝ) : ℂ) * Complex.I := by
  have h1 : ∀ x y z : B → ℂ, bil M (x + y) z = bil M x z + bil M y z := fun x y z => by
    rw [CLBOUND.bil_symm, map_add, CLBOUND.bil_symm z x, CLBOUND.bil_symm z y]
  have h2 : ∀ (c : ℂ) (x z : B → ℂ), bil M (c • x) z = c * bil M x z := fun c x z => by
    rw [CLBOUND.bil_symm, map_smul, CLBOUND.bil_symm z x, smul_eq_mul]
  rw [h1, map_add, map_add, h2, h2, map_smul, map_smul, bil_cv, bil_cv, bil_cv, bil_cv, F16.Glue.geometricForm_comm v u]
  simp only [smul_eq_mul]; push_cast
  linear_combination (bf v v : ℂ) * Complex.I_mul_I

theorem quad_iff (u v : B →₀ ℝ) : (cv u + Complex.I • cv v : B → ℂ) ∈ Quad M ↔ 2 * bf u u - 2 * bf v v = 1 ∧ bf u v = 0 := by
  unfold Quad
  rw [mem_setOf_eq, bil_split, Complex.ext_iff]
  have e1 : ∀ a b : ℝ, (2 * ((a : ℂ) + (b : ℂ) * Complex.I)).re = 2 * a := fun a b => by simp
  have e2 : ∀ a b : ℝ, (2 * ((a : ℂ) + (b : ℂ) * Complex.I)).im = 2 * b := fun a b => by simp
  rw [e1, e2, Complex.one_re, Complex.one_im]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- the factor `((1 + t² b)/a)^(1/2)` -/
def fac (M : CoxeterMatrix B) (t : ℝ) (x : B → ℂ) : ℝ := √((1 + t ^ 2 * (2 * F16.CoxeterMatrix.geometricForm M (imV x) (imV x))) / (2 * F16.CoxeterMatrix.geometricForm M (reV x) (reV x)))

/-- the deformation -/
def Hq (M : CoxeterMatrix B) (t : ℝ) (x : B → ℂ) : B → ℂ := cv (fac M t x • reV x) + Complex.I • cv (t • imV x)

theorem gC_split (w : W) (x : B → ℂ) : reV (LINEZ.gC cs w x) = F16.CoxeterSystem.geometricRepresentation cs w (reV x) ∧ imV (LINEZ.gC cs w x) = F16.CoxeterSystem.geometricRepresentation cs w (imV x) := by
  have h : LINEZ.gC cs w x = cv (F16.CoxeterSystem.geometricRepresentation cs w (reV x)) + Complex.I • cv (F16.CoxeterSystem.geometricRepresentation cs w (imV x)) := by
    conv_lhs => rw [split x]
    rw [map_add, map_smul, LINEZ.gC_cv, LINEZ.gC_cv]
  constructor
  · ext i
    change (LINEZ.gC cs w x i).re = _
    rw [h]; simp [cv_ap]
  · ext i
    change (LINEZ.gC cs w x i).im = _
    rw [h]; simp [cv_ap]

theorem bf_cont (f : (B → ℂ) → B →₀ ℝ) (hf : ∀ i, Continuous fun x => f x i) : Continuous fun x => bf (f x) (f x) := by
  have h : (fun x => bf (f x) (f x)) = fun x => ∑ i, f x i * ∑ j, f x j * bf (simpleRoot i) (simpleRoot j) := by
    funext x
    have e : f x = ∑ i, f x i • simpleRoot i := by
      ext j; simp [simpleRoot, Finsupp.single_apply]
    conv_lhs => rw [e]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]; fun_prop

/-- **the unit sphere of `V` is an equivariant strong deformation retract of `{⟨x, x⟩ = 1}`** -/
theorem sphere_retract : ∃ H : ℝ → (B → ℂ) → B → ℂ,
    ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Quad M) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Quad M, H t x ∈ Quad M) ∧
    (∀ x ∈ Quad M, H 1 x = x) ∧ (∀ x ∈ Quad M, H 0 x ∈ RealSphere M) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ RealSphere M, H t x = x) ∧
    (∀ (w : W) t x, H t (LINEZ.gC cs w x) = LINEZ.gC cs w (H t x)) ∧ (∀ t x, H t (-x) = -H t x) ∧ ∀ t x, H t (cjv x) = cjv (H t x) := by
  have po : ∀ v : B →₀ ℝ, 0 ≤ bf v v := CLBOUND.bf_nonneg cs
  have q1 : ∀ x ∈ Quad M, 2 * bf (reV x) (reV x) - 2 * bf (imV x) (imV x) = 1 ∧ bf (reV x) (imV x) = 0 := fun x hx => by
    rw [split x] at hx; exact (quad_iff _ _).1 hx
  have real : ∀ v : B →₀ ℝ, cjv (cv v : B → ℂ) = cv v := fun v => funext fun i => Complex.conj_ofReal _
  have im0 : ∀ x : B → ℂ, cjv x = x → imV x = 0 := fun x hx => by
    ext i; exact Complex.conj_eq_iff_im.1 (congrFun hx i)
  refine ⟨Hq M, ?_, fun t ht x hx => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩, fun t ht x hx => ?_, fun w t x => ?_, fun t x => ?_, fun t x => ?_⟩
  · have c1 : ∀ i, Continuous fun x : B → ℂ => reV x i := fun i => Complex.continuous_re.comp (continuous_apply i)
    have c2 : ∀ i, Continuous fun x : B → ℂ => imV x i := fun i => Complex.continuous_im.comp (continuous_apply i)
    have c3 := bf_cont (M := M) reV c1
    have c4 := bf_cont (M := M) imV c2
    have c5 : ContinuousOn (fun p : ℝ × (B → ℂ) => fac M p.1 p.2) (Icc 0 1 ×ˢ Quad M) := by
      unfold fac
      refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.div ?_ ?_ fun p hp => ?_)
      · exact (continuous_const.add ((continuous_fst.pow 2).mul (continuous_const.mul (c4.comp continuous_snd)))).continuousOn
      · exact (continuous_const.mul (c3.comp continuous_snd)).continuousOn
      · have := (q1 _ hp.2).1; have := po (imV p.2); linarith
    refine continuousOn_pi.2 fun i => ?_
    change ContinuousOn (fun p : ℝ × (B → ℂ) => ((fac M p.1 p.2 * reV p.2 i : ℝ) : ℂ) + Complex.I * ((p.1 * imV p.2 i : ℝ) : ℂ)) _
    refine (Complex.continuous_ofReal.comp_continuousOn (c5.mul ((c1 i).comp continuous_snd).continuousOn)).add ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.mul ((c2 i).comp continuous_snd)))).continuousOn
  · obtain ⟨h1, h2⟩ := q1 x hx
    refine (quad_iff _ _).2 ⟨?_, ?_⟩
    · have h3 := po (imV x)
      have h4 : fac M t x ^ 2 = (1 + t ^ 2 * (2 * bf (imV x) (imV x))) / (2 * bf (reV x) (reV x)) := Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
      have h5 : 2 * bf (reV x) (reV x) ≠ 0 := by intro h; linarith
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h6 : fac M t x ^ 2 * (2 * bf (reV x) (reV x)) = 1 + t ^ 2 * (2 * bf (imV x) (imV x)) := by rw [h4]; exact div_mul_cancel₀ _ h5
      linear_combination h6
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h2, mul_zero]
  · obtain ⟨h1, h2⟩ := q1 x hx
    have h3 : fac M 1 x = 1 := by
      unfold fac
      rw [show (1 : ℝ) + 1 ^ 2 * (2 * bf (imV x) (imV x)) = 2 * bf (reV x) (reV x) by linarith, div_self, Real.sqrt_one]
      have := po (imV x); intro h; linarith
    unfold Hq; rw [h3, one_smul, one_smul]; exact (split x).symm
  · obtain ⟨h1, h2⟩ := q1 x hx
    refine (quad_iff _ _).2 ⟨?_, by simp⟩
    have h3 := po (imV x)
    have h5 : 2 * bf (reV x) (reV x) ≠ 0 := by intro h; linarith
    have h4 : fac M 0 x ^ 2 = (1 + 0 ^ 2 * (2 * bf (imV x) (imV x))) / (2 * bf (reV x) (reV x)) := Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
    have h6 : fac M 0 x ^ 2 * (2 * bf (reV x) (reV x)) = 1 := by rw [h4, div_mul_cancel₀ _ h5]; ring
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination h6
  · have : Hq M 0 x = cv (fac M 0 x • reV x) := by
      unfold Hq; rw [zero_smul]; funext i; simp [cv_ap]
    rw [this]; exact real _
  · have h0 := im0 x hx.2
    obtain ⟨h1, h2⟩ := q1 x hx.1
    have h3 : fac M t x = 1 := by
      unfold fac
      rw [h0] at h1 ⊢
      simp only [map_zero, mul_zero, sub_zero, add_zero] at h1 ⊢
      rw [h1]; simp
    unfold Hq; rw [h3, h0, one_smul, smul_zero]; conv_rhs => rw [split x, h0]
  · obtain ⟨h1, h2⟩ := gC_split cs w x
    have h3 : fac M t (LINEZ.gC cs w x) = fac M t x := by
      unfold fac; rw [h1, h2, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]
    unfold Hq; rw [h3, h1, h2, map_add, map_smul, LINEZ.gC_cv, LINEZ.gC_cv, map_smul, map_smul]
  · have h1 : reV (-x) = -reV x := by ext i; rfl
    have h2 : imV (-x) = -imV x := by ext i; rfl
    have h3 : fac M t (-x) = fac M t x := by unfold fac; rw [h1, h2]; simp
    unfold Hq; rw [h3, h1, h2]; funext i; simp [cv_ap]; ring
  · have h1 : reV (cjv x) = reV x := by ext i; exact Complex.conj_re _
    have h2 : imV (cjv x) = -imV x := by ext i; exact Complex.conj_im _
    have h3 : fac M t (cjv x) = fac M t x := by unfold fac; rw [h1, h2]; simp
    unfold Hq; rw [h3, h1, h2]; funext i; simp [cv_ap, cjv]

/-- **the least degree of an invariant form is `2`** -/
theorem least_degree : (∀ P : MvPolynomial B ℂ, P.IsHomogeneous 1 → (∀ (w : W) z, MvPolynomial.eval (LINEZ.gC cs w z) P = MvPolynomial.eval z P) → P = 0) ∧
    (Nonempty B → ∃ P : MvPolynomial B ℂ, P ≠ 0 ∧ P.IsHomogeneous 2 ∧ (∀ (w : W) z, MvPolynomial.eval (LINEZ.gC cs w z) P = MvPolynomial.eval z P) ∧ ∀ z, MvPolynomial.eval z P = 2 * bil M z z) := by
  classical
  have ev : ∀ z : B → ℂ, bil M z z = ∑ i, ∑ j, z i * z j * ((bf (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) := fun z => by
    have e : z = ∑ i, z i • (cv (simpleRoot i) : B → ℂ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [cv_ap, simpleRoot]
      · intro i _ hi; simp [cv_ap, simpleRoot, Finsupp.single_apply, hi]
      · simp
    conv_lhs => rw [e]
    rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, CLBOUND.bil_symm, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, bil_cv, smul_eq_mul, F16.Glue.geometricForm_comm (simpleRoot j)]; ring
  constructor
  · intro P hP hi
    -- a form of degree 1 is linear
    obtain ⟨c, hc⟩ : ∃ c : B → ℂ, P = ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i := by
      refine ⟨fun i => P.coeff (Finsupp.single i 1), ?_⟩
      ext d
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
      by_cases hd : d.degree = 1
      · obtain ⟨i, rfl⟩ : ∃ i, d = Finsupp.single i 1 := by
          have h0 : d ≠ 0 := by rintro rfl; simp at hd
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
          have h1 : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
          have h2 : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le h1).symm
          have h3 : (d - Finsupp.single i 1).degree = 0 := by
            have h4 := hd; rw [h2, map_add] at h4
            have h5 : (Finsupp.single i 1 : B →₀ ℕ).degree = 1 := by simp
            omega
          refine ⟨i, ?_⟩
          rw [h2, (Finsupp.degree_eq_zero_iff _).1 h3, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; rw [if_neg, mul_zero]; intro h; exact hj ((Finsupp.single_left_injective one_ne_zero) h)
        · simp
      · rw [hP.coeff_eq_zero hd]
        symm; refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg, mul_zero]; rintro rfl; exact hd (by simp)
    have hv : ∀ z, MvPolynomial.eval z P = ∑ i, c i * z i := fun z => by rw [hc]; simp
    have h0 : ∀ i, c i = 0 := fun i => by
      obtain ⟨t, -, ht⟩ := LINEZ.refl_ex cs (F16.Glue.simpleRoot_mem_roots cs i)
      have h1 : F16.CoxeterSystem.geometricRepresentation cs t (simpleRoot i) = -simpleRoot i := by
        rw [ht, LINEZ.root_one cs (F16.Glue.simpleRoot_mem_roots cs i)]; module
      have h2 := hi t (cv (simpleRoot i))
      rw [LINEZ.gC_cv, h1, hv, hv] at h2
      have h3 : ∀ s : ℂ, ∑ j, c j * (s * (cv (simpleRoot i) : B → ℂ) j) = s * c i := fun s => by
        rw [Finset.sum_eq_single i]
        · simp [cv_ap, simpleRoot]; ring
        · intro j _ hj; simp [cv_ap, simpleRoot, Finsupp.single_apply, hj.symm]
        · simp
      have h4 := h3 (-1); have h5 := h3 1
      have h6 : ∀ j, (cv (-simpleRoot i) : B → ℂ) j = -1 * (cv (simpleRoot i) : B → ℂ) j := fun j => by simp [cv_ap]
      simp only [h6] at h2
      simp only [one_mul] at h5
      rw [h4, h5] at h2
      have : (2 : ℂ) * c i = 0 := by linear_combination -h2
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    rw [hc]; simp [h0]
  · rintro ⟨i₀⟩
    let P : MvPolynomial B ℂ := ∑ i, ∑ j, MvPolynomial.C (2 * ((bf (simpleRoot i) (simpleRoot j) : ℝ) : ℂ)) * (MvPolynomial.X i * MvPolynomial.X j)
    have hv : ∀ z, MvPolynomial.eval z P = 2 * bil M z z := fun z => by
      rw [ev, Finset.mul_sum]
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    refine ⟨P, fun h0 => ?_, ?_, fun w z => ?_, hv⟩
    · have h1 := hv (cv (simpleRoot i₀))
      rw [h0, bil_cv, LINEZ.root_one cs (F16.Glue.simpleRoot_mem_roots cs i₀)] at h1
      simp at h1
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      have := (MvPolynomial.isHomogeneous_C B (2 * ((bf (simpleRoot i) (simpleRoot j) : ℝ) : ℂ))).mul ((MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j))
      simpa using this
    · rw [hv, hv, split (LINEZ.gC cs w z)]
      obtain ⟨h1, h2⟩ := gC_split cs w z
      rw [h1, h2, bil_split, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation, ← bil_split, ← split]
end MilnorFibres.RealQuadric
end
#print axioms MilnorFibres.RealQuadric.sphere_retract
#print axioms MilnorFibres.RealQuadric.least_degree
