/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.DvdDetOfComb
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.RankMapField

@[expose] public section

/-!
# The differential of an equivariant flat map keeps the flats of the arrangement

HAND PROOF. For a point `x` let `Y_x` be the smallest flat that contains it, and let `f` be the flat map, homogeneous of degree `k h + 1`.

(1) `exists_pre`: each `v ∈ Y_x` is in the image of the Jacobian matrix at `x`. Let `P` be the product of the powers `l^(2k)` of the forms of the mirrors
through `x`. `P` divides each determinant of Cramer's rule for `v`: combine the rows with the normal vector of the mirror, to which `v` is orthogonal. The
Jacobian determinant is `c P R` with `R(x) ≠ 0`. Divide by `P`.

(2) `exists_pre_mem`: the average of the preimage over the pointwise stabilizer of `Y_x` is again a preimage, and it is in `Y_x`. `maps` says that the Jacobian
maps `Y_x` into itself, by equivariance. A surjective endomorphism of a space of finite dimension is injective, so the Jacobian is injective on `Y_x`
(`inj_on`).

(3) `zero_of`: if `f(x) = 0`, Euler's formula gives that the Jacobian takes `x` to 0. As `x ∈ Y_x`, `x = 0`.

(4) `crit_of`: `∑ f_i²` has no critical point other than 0. At a critical point `x` let `u = f(x)`; the row `u` times the Jacobian is 0. The mirrors are real,
so the conjugate of `u` is in `Y_x` and is the image of some `y` by (2). So `∑ u_i ū_i = 0`, `u = 0`, and `x = 0` by (3).

(5) `inv_sq`, `hom_sq`: the form `∑ f_i²` is invariant and homogeneous of degree `2 (k h + 1)`.

FIDELITY. Support file: it states no printed result of a paper.
-/

set_option autoImplicit false

set_option linter.style.haveILetI false

section

open MvPolynomial Matrix Module NCCount FLATMAP

open scoped RealInnerProductSpace

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

namespace FLATFORM

variable {n : ℕ}

/-- The smallest flat `Y_x` of the reflection arrangement of `W` in `V_C = C^n` that contains `x`: the set of all `v` with `⟨b, v⟩ = 0`
for each normal vector `b` of a reflection of `W` with `⟨b, x⟩ = 0`. -/
def flatOf (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (x : Fin n → ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ (b : NCL.EV n) (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n), g ∈ W → IsReflIn b g → NCL.cr b.ofLp ⬝ᵥ x = 0 → NCL.cr b.ofLp ⬝ᵥ v = 0}
  add_mem' hu hv b g hg hb hx := by rw [dotProduct_add, hu b g hg hb hx, hv b g hg hb hx, add_zero]
  zero_mem' b g _ _ _ := dotProduct_zero _
  smul_mem' t u hu b g hg hb hx := by rw [dotProduct_smul, hu b g hg hb hx, smul_zero]

/-- The form `F = ⟨f, f⟩ = ∑ f_i²` of a polynomial map `f = (f_1, ..., f_n)`. -/
noncomputable def sqF (f : Fin n → MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, f i ^ 2

end FLATFORM

end

section

open MvPolynomial Matrix Module NCCount FLATMAP

open scoped RealInnerProductSpace

namespace FLATFORM

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)}

theorem self_mem (x : Fin n → ℂ) : x ∈ flatOf W x := fun _ _ _ _ h => h

theorem fin_refl [Finite W] : Finite (Refl W) :=
  Finite.of_injective (fun s : Refl W => (⟨s.1, s.2.1⟩ : W)) (fun s t h => Subtype.ext (congrArg (fun w : W => w.1) h))

/-- step 1: each `v` in `Y_x` is in the image of `df(x)` (Cramer's rule) -/
theorem exists_pre [Finite W] {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (hd : DetF W k f) (x : Fin n → ℂ)
    {v : Fin n → ℂ} (hv : v ∈ flatOf W x) : ∃ q, evJ f x *ᵥ q = v := by
  classical
  haveI := fin_refl (W := W)
  letI := Fintype.ofFinite (Refl W)
  have hex : ∀ s : Refl W, ∃ b, IsReflIn b s.1 := fun s => s.2.2
  choose β hβ using hex
  obtain ⟨c, hc, hdet⟩ := hd β hβ
  set P : MvPolynomial (Fin n) ℂ := ∏ s ∈ Finset.univ.filter (fun s => NCL.cr (β s).ofLp ⬝ᵥ x = 0), lf (β s) ^ (2 * k) with hP
  set R : MvPolynomial (Fin n) ℂ := ∏ s ∈ Finset.univ.filter (fun s => ¬ NCL.cr (β s).ofLp ⬝ᵥ x = 0), lf (β s) ^ (2 * k) with hR
  have hPR : ∏ s, lf (β s) ^ (2 * k) = P * R := (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hdvd : ∀ j, P ∣ ((Jac f).updateCol j fun i => C (v i)).det := fun j => by
    refine Finset.prod_dvd_of_isRelPrime (fun s _ s' _ hs => pw_rel β hβ (2 * k) hs) fun s hs => ?_
    have hsx := (Finset.mem_filter.mp hs).2
    obtain ⟨i0, hi0⟩ := exists_ne (hβ s).1
    refine dvd_det_of_comb _ (fun r => C (((β s).ofLp r : ℝ) : ℂ)) i0 ((isUnit_iff_ne_zero.mpr (by exact_mod_cast hi0)).map C) _ fun c' => ?_
    by_cases hc' : c' = j
    · subst hc'
      simp only [updateCol_self]
      have h0 : ∑ i, C (((β s).ofLp i : ℝ) : ℂ) * C (v i) = (0 : MvPolynomial (Fin n) ℂ) := by
        have h1 : ∑ i, (((β s).ofLp i : ℝ) : ℂ) * v i = 0 := hv (β s) s.1 s.2.1 (hβ s) hsx
        simp only [← C_mul]; rw [← map_sum, h1, map_zero]
      rw [h0]; exact dvd_zero _
    · simp only [updateCol_ne hc']; exact row_dvd hf s.2.1 (hβ s) c'
  choose q hq using hdvd
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (lf_irr (hβ s).1).ne_zero
  have h1 : ∀ a, ∑ i, Jac f a i * q i = C c * R * C (v a) := fun a => by
    have h2 := congrFun (mulVec_cramer (Jac f) fun i => C (v i)) a
    rw [mulVec, dotProduct] at h2
    simp only [cramer_apply, hq, Pi.smul_apply, smul_eq_mul, hdet, hPR] at h2
    refine mul_left_cancel₀ hP0 ?_
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h2.trans ?_) <;> ring
  have hR0 : c * eval x R ≠ 0 := by
    refine mul_ne_zero hc ?_
    rw [hR, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    rw [map_pow, eval_lf]
    exact pow_ne_zero _ (Finset.mem_filter.mp hs).2
  refine ⟨(c * eval x R)⁻¹ • fun i => eval x (q i), ?_⟩
  funext a
  have h3 := congrArg (eval x) (h1 a)
  rw [map_sum, map_mul, map_mul, eval_C, eval_C] at h3
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have h4 : (evJ f x *ᵥ fun i => eval x (q i)) a = c * eval x R * v a := by
    rw [← h3, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => (RingHom.map_mul (eval x) (Jac f a i) (q i)).symm
  rw [h4, inv_mul_cancel_left₀ hR0]

/-- step 2: `df(x)` maps `Y_x` to `Y_x` -/
theorem maps {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (x : Fin n → ℂ)
    {v : Fin n → ℂ} (hv : v ∈ flatOf W x) : evJ f x *ᵥ v ∈ flatOf W x := fun b g hg hb hbx => by
  refine (fix_iff hb _).mp ?_
  have h1 := jac_equ hf hg x
  rw [(fix_iff hb x).mpr hbx] at h1
  rw [mulVec_mulVec, ← h1, ← mulVec_mulVec, (fix_iff hb v).mpr (hv b g hg hb hbx)]

/-- the pointwise stabilizer of `Y_x` in `W` -/
def ptw (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (x : Fin n → ℂ) : Subgroup W where
  carrier := {g | ∀ v ∈ flatOf W x, NCL.cmat g.1 *ᵥ v = v}
  mul_mem' {g g'} hg hg' v hv := by rw [NCL.cmat_mul, ← mulVec_mulVec, hg' v hv, hg v hv]
  one_mem' v _ := by rw [NCL.cmat_one, one_mulVec]
  inv_mem' {g} hg v hv := by
    have h1 := congrArg (NCL.cmat (g⁻¹).1 *ᵥ ·) (hg v hv)
    beta_reduce at h1
    rwa [mulVec_mulVec, ← NCL.cmat_mul, inv_mul_cancel, NCL.cmat_one, one_mulVec, eq_comm] at h1

/-- step 3: the preimage can be taken in `Y_x` (mean over the pointwise stabilizer) -/
theorem exists_pre_mem [Finite W] {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (hd : DetF W k f) (x : Fin n → ℂ)
    {v : Fin n → ℂ} (hv : v ∈ flatOf W x) : ∃ y ∈ flatOf W x, evJ f x *ᵥ y = v := by
  classical
  obtain ⟨q, hq⟩ := exists_pre hf hd x hv
  letI := Fintype.ofFinite (ptw W x)
  have hN : (Fintype.card (ptw W x) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card (ptw W x) : ℂ)⁻¹ • ∑ g : ptw W x, NCL.cmat g.1.1 *ᵥ q, ?_, ?_⟩
  · refine (flatOf W x).smul_mem _ fun b g hg hb hbx => (fix_iff hb _).mp ?_
    have hgm : (⟨g, hg⟩ : W) ∈ ptw W x := fun u hu => (fix_iff hb u).mpr (hu b g hg hb hbx)
    rw [mulVec_sum]
    refine Eq.trans (Finset.sum_congr rfl fun g' _ => ?_) (Equiv.sum_comp (Equiv.mulLeft (⟨⟨g, hg⟩, hgm⟩ : ptw W x)) fun g' => NCL.cmat g'.1.1 *ᵥ q)
    rw [mulVec_mulVec]
    exact congrArg (· *ᵥ q) (NCL.cmat_mul (⟨g, hg⟩ : W) g'.1).symm
  · have h1 : ∀ g : ptw W x, evJ f x *ᵥ (NCL.cmat g.1.1 *ᵥ q) = v := fun g => by
      have h2 := jac_equ hf g.1.2 x
      rw [g.2 x (self_mem x)] at h2
      rw [mulVec_mulVec, h2, ← mulVec_mulVec, hq, g.2 v hv]
    rw [mulVec_smul, mulVec_sum, Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hN, one_smul]

/-- (a): `df(x)` maps `Y_x` one-to-one onto `Y_x` -/
theorem inj_on [Finite W] {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (hd : DetF W k f) (x : Fin n → ℂ) :
    Set.InjOn (evJ f x).mulVecLin (flatOf W x) :=
  (LinearMap.injOn_iff_surjOn (f := (evJ f x).mulVecLin) fun _ hv => maps hf x hv).mpr fun _ hv => by
    obtain ⟨y, h1, h2⟩ := exists_pre_mem hf hd x hv
    exact ⟨y, h1, h2⟩

/-- (b) -/
theorem zero_of [Finite W] {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (hd : DetF W k f) (x : Fin n → ℂ)
    (h0 : ∀ i, eval x (f i) = 0) : x = 0 := by
  refine inj_on hf hd x (self_mem x) (zero_mem _) ?_
  rw [map_zero]
  funext i
  have h1 := NCL.Dat.euler_eval (hf.hom i) x
  rw [h0, mul_zero, dotProduct_comm] at h1
  exact h1

/-- (c) -/
theorem crit_of [Finite W] {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (hd : DetF W k f) :
    N3LAST.OnlyZero (N3LAST.grad (sqF f)) := by
  intro x hx
  set u : Fin n → ℂ := fun i => eval x (f i) with hu
  have huY : u ∈ flatOf W x := fun b g hg hb hbx => (fix_iff hb _).mp (by
    have h1 := hf.equ g hg x
    rw [(fix_iff hb x).mpr hbx] at h1
    exact h1.symm)
  have hsY : star u ∈ flatOf W x := fun b g hg hb hbx => by
    have h1 := congrArg (starRingEnd ℂ) (huY b g hg hb hbx)
    rw [map_zero, dotProduct, map_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; congr 1; exact (Complex.conj_ofReal _).symm
  obtain ⟨y, -, hy⟩ := exists_pre_mem hf hd x hsY
  have h2 : u ᵥ* evJ f x = 0 := by
    funext j
    have h3 := hx j
    rw [N3LAST.grad, sqF, map_sum, map_sum] at h3
    have h4 : ∀ i, eval x (pderiv j (f i ^ 2)) = 2 * (u i * evJ f x i j) := fun i => by
      rw [pow_two, pderiv_mul, map_add, map_mul, map_mul]
      change eval x (pderiv j (f i)) * eval x (f i) + eval x (f i) * eval x (pderiv j (f i)) = 2 * (eval x (f i) * eval x (pderiv j (f i)))
      ring
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.mul_sum] at h3
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  have h5 : u ⬝ᵥ star u = 0 := by rw [← hy, dotProduct_mulVec, h2, zero_dotProduct]
  have h6 : u = 0 := by
    have h7 : ∑ i, Complex.normSq (u i) = 0 := by
      have h8 : ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum, ← h5]
        exact Finset.sum_congr rfl fun i _ => (Complex.mul_conj (u i)).symm
      exact_mod_cast h8
    funext i
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).mp h7 i (Finset.mem_univ i))
  exact zero_of hf hd x fun i => congrFun h6 i

end FLATFORM

end

section

open MvPolynomial Matrix Module NCCount FLATMAP

open scoped RealInnerProductSpace

namespace FLATFORM

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)}

theorem inv_sq {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) : N3LAST.InvPoly (NCL.matH W) (sqF f) := fun g => N3LAST.poly_ext fun x => by
  rw [N3LAST.pact_eq, N3LAST.eval_lsub]
  have h1 := hf.equ (g⁻¹).1 (g⁻¹).2 x
  have h2 : ∀ y : Fin n → ℂ, eval y (sqF f) = (fun i => eval y (f i)) ⬝ᵥ fun i => eval y (f i) := fun y => by
    rw [sqF, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_pow, pow_two]
  rw [h2, h2]
  change (fun i => eval (NCL.cmat (g⁻¹).1 *ᵥ x) (f i)) ⬝ᵥ (fun i => eval (NCL.cmat (g⁻¹).1 *ᵥ x) (f i)) = _
  rw [h1, NCL.cmat_dot]

theorem hom_sq {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) : (sqF f).IsHomogeneous (2 * k * h + 1 + 1) :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    have h1 := (hf.hom i).pow 2
    rwa [show (k * h + 1) * 2 = 2 * k * h + 1 + 1 by ring] at h1

end FLATFORM

end
