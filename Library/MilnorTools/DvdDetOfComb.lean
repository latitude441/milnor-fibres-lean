/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Noncrossing.InvariantTheory

@[expose] public section

/-!
# Existence of equivariant flat maps of every level

HAND PROOF. Let `W` be a finite irreducible reflection group in `ℝⁿ` with Coxeter number `h`. A flat map of level `k` is an equivariant polynomial map `f`,
homogeneous of degree `k h + 1`, such that the pairing of `f` with each root `b` is divisible by the power `2 k + 1` of the linear form of `b`. (1)
`dvd_det_of_comb`, `row_dvd`: if a combination of the rows is divisible by a power of a linear form, so is the determinant. The linear forms are prime and
pairwise not proportional, so the product of their powers `2 k` divides the Jacobian determinant of `f`. The degrees agree, so the determinant is a constant
times this product. (2) `scalar`, `uniq`: an equivariant linear map is a scalar, so a flat map of given level is unique up to a scalar. (3) `exists_flat`:
induction on `k`. Let `Ξ` be the field dual to the invariant of highest degree, and `δ = det J` for the basic invariants. The map `f'` of level `k + 1` is a
solution of `Ξ f' = δ f`. In the coordinates of the basic invariants this is a linear system, whose matrix has constant determinant different from `0`
(`Mr_det`), because the weights that occur do not vanish; so it can be solved (`Lam_surj`, `exists_seq`). `lift_dvd` and `jac_step` carry the divisibility and
the determinant from level `k` to level `k + 1`. (4) `flatgen`: complex conjugation of the coefficients maps flat maps of level `k` to flat maps of level `k`.
So by (2) a scalar multiple of `f` is real. `unitProof_FLATGEN2` collects existence, the determinant, reality and uniqueness.

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option autoImplicit false

set_option linter.style.haveILetI false

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

/-- The linear form `x ↦ ⟨b, x⟩` of a real vector `b`, as a polynomial with complex coefficients in the coordinates of `V_C`. -/
noncomputable def lf (b : NCL.EV n) : MvPolynomial (Fin n) ℂ := ∑ i, C ((b.ofLp i : ℝ) : ℂ) * X i

/-- The polynomial `b ∘ f = ∑ b_i f_i` of a polynomial map `f = (f_1, ..., f_n)` of `V_C`. -/
noncomputable def pair (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ i, C ((b.ofLp i : ℝ) : ℂ) * f i

/-- The Jacobian matrix `df = (∂f_i/∂x_j)`. -/
noncomputable def Jac (f : Fin n → MvPolynomial (Fin n) ℂ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => pderiv j (f i)

/-- The reflections of `W`. -/
abbrev Refl (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) : Type := {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n // g ∈ W ∧ IsRefl g}

structure Flat (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (h k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop where
  hom : ∀ i, (f i).IsHomogeneous (k * h + 1)
  equ : ∀ g ∈ W, ∀ x : Fin n → ℂ, (fun i => eval (NCL.cmat g *ᵥ x) (f i)) = NCL.cmat g *ᵥ fun i => eval x (f i)
  dvd : ∀ b : NCL.EV n, ∀ g ∈ W, IsReflIn b g → lf b ^ (2 * k + 1) ∣ pair b f

def DetF (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ [Fintype (Refl W)] (β : Refl W → NCL.EV n), (∀ s, IsReflIn (β s) s.1) →
    ∃ c : ℂ, c ≠ 0 ∧ (Jac f).det = C c * ∏ s, lf (β s) ^ (2 * k)

/-- `f` is real on `V`. -/
def RealOn (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop := ∀ (x : Fin n → ℝ) (i : Fin n), (eval (fun j => ((x j : ℝ) : ℂ)) (f i)).im = 0

def UNIT_FLATGEN2 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : W), IsFinIrrRefl W → IsCoxeterElt W c → ∀ k : ℕ,
    ∃ f : Fin n → MvPolynomial (Fin n) ℂ, Flat W (orderOf c) k f ∧ DetF W k f ∧ RealOn f ∧
      ∀ f' : Fin n → MvPolynomial (Fin n) ℂ, Flat W (orderOf c) k f' → ∃ t : ℂ, ∀ i, f' i = C t * f i

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

theorem eval_lf (b : NCL.EV n) (x : Fin n → ℂ) : eval x (lf b) = NCL.cr b.ofLp ⬝ᵥ x := by
  simp [lf, NCL.cr, dotProduct]

theorem lf_hom (b : NCL.EV n) : (lf b).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _

theorem lf_coeff (b : NCL.EV n) (i : Fin n) : (lf b).coeff (Finsupp.single i 1) = ((b.ofLp i : ℝ) : ℂ) := by
  classical
  rw [lf, coeff_sum, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X', if_pos rfl, mul_one]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X', if_neg, mul_zero]
    intro h; exact hj ((Finsupp.single_left_inj one_ne_zero).mp h)
  · simp

theorem exists_ne {b : NCL.EV n} (hb : b ≠ 0) : ∃ i, b.ofLp i ≠ 0 := by
  by_contra h
  push Not at h
  exact hb (by ext i; exact h i)

theorem lf_irr {b : NCL.EV n} (hb : b ≠ 0) : Irreducible (lf b) := by
  obtain ⟨i, hi⟩ := exists_ne hb
  have hi' : ((b.ofLp i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
  have h0 : lf b ≠ 0 := fun h => hi' (by rw [← lf_coeff, h]; rfl)
  refine irreducible_of_totalDegree_eq_one ((lf_hom b).totalDegree h0) fun x hx => ?_
  have := hx (Finsupp.single i 1)
  rw [lf_coeff] at this
  exact isUnit_of_dvd_unit this (isUnit_iff_ne_zero.mpr hi')

theorem lf_dvd {b b' : NCL.EV n} (hb : b ≠ 0) (h : lf b ∣ lf b') : ∃ t : ℝ, b' = t • b := by
  have hbb : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.mpr hb
  refine ⟨⟪b, b'⟫ / ⟪b, b⟫, ?_⟩
  set x := b' - (⟪b, b'⟫ / ⟪b, b⟫) • b with hx
  have h1 : ⟪b, x⟫ = 0 := by
    rw [hx, inner_sub_right, inner_smul_right]; field_simp; ring
  have h2 : ⟪b', x⟫ = 0 := by
    obtain ⟨q, hq⟩ := h
    have h3 := congrArg (eval (NCL.cr x.ofLp)) hq
    rw [map_mul, eval_lf, eval_lf, NCL.cr_dot, NCL.cr_dot, ← NCL.inner_dot, ← NCL.inner_dot, h1] at h3
    simpa using h3
  have h4 : ⟪x, x⟫ = 0 := by
    conv_lhs => rw [hx]
    rw [inner_sub_left, inner_smul_left, h1, h2]; simp
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)

theorem refl_eq {b b' : NCL.EV n} {g g' : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (h : IsReflIn b g) (h' : IsReflIn b' g') (hd : lf b ∣ lf b') : g = g' := by
  obtain ⟨t, rfl⟩ := lf_dvd h.1 hd
  have ht : t ≠ 0 := fun h0 => h'.1 (by rw [h0, zero_smul])
  have hbb : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.mpr h.1
  ext1 x
  rw [h.2, h'.2, inner_smul_left, inner_smul_left, inner_smul_right, smul_smul]
  congr 2
  simp only [conj_trivial]
  field_simp

theorem pw_rel {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (m : ℕ) :
    Pairwise (Function.onFun IsRelPrime fun s => lf (β s) ^ m) := by
  intro s s' hs
  refine IsRelPrime.pow ((lf_irr (hβ s).1).isRelPrime_iff_not_dvd.mpr fun hd => hs ?_)
  exact Subtype.ext (refl_eq (hβ s) (hβ s') hd)

theorem dvd_det_of_comb {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (c : Fin n → R) (i0 : Fin n) (hu : IsUnit (c i0)) (d : R)
    (h : ∀ j, d ∣ ∑ i, c i * M i j) : d ∣ M.det := by
  choose q hq using h
  have h1 := det_updateRow_sum M i0 c
  have h2 : (∑ k, c k • M k) = d • q := by
    funext j; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]; exact hq j
  rw [h2, det_updateRow_smul, smul_eq_mul] at h1
  exact (hu.dvd_mul_left).mp (Dvd.intro _ h1)

theorem pow_dvd_deriv (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) {l q : MvPolynomial (Fin n) ℂ} {m : ℕ}
    (h : l ^ (m + 1) ∣ q) : l ^ m ∣ D q := by
  obtain ⟨r, rfl⟩ := h
  rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
  refine dvd_add ?_ ?_
  · exact Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_succ m)) _
  · rw [smul_eq_mul]
    refine Dvd.dvd.mul_left ⟨((m + 1 : ℕ) : MvPolynomial (Fin n) ℂ) * D l, ?_⟩ _
    rw [nsmul_eq_mul, smul_eq_mul]; ring

theorem pair_jac (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) (j : Fin n) :
    ∑ i, C ((b.ofLp i : ℝ) : ℂ) * Jac f i j = pderiv j (pair b f) := by
  rw [pair, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pderiv_C_mul]; rfl

theorem row_dvd {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f)
    {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (hb : IsReflIn b g) (j : Fin n) :
    lf b ^ (2 * k) ∣ ∑ i, C ((b.ofLp i : ℝ) : ℂ) * Jac f i j := by
  rw [pair_jac]; exact pow_dvd_deriv _ (hf.dvd b g hg hb)

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

noncomputable def dbl : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun i => C 2 * X i

theorem eval_dbl (q : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (dbl q) = eval ((2 : ℂ) • x) q := by
  have : (eval x).comp (dbl (n := n)).toRingHom = eval ((2 : ℂ) • x) := by
    ext s <;> simp [dbl]
  exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →+* ℂ => φ q) this

theorem dbl_hom {q : MvPolynomial (Fin n) ℂ} {e : ℕ} (h : q.IsHomogeneous e) : dbl q = C (2 ^ e) * q := NCL.pext fun x => by
  rw [eval_dbl, NCL.Dat.hom_eval h, map_mul, eval_C]

theorem det_dbl (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (u : ℂ) (h : ∀ i j, dbl (M i j) = C u * M i j) :
    dbl M.det = C (u ^ n) * M.det := by
  have h1 : (dbl (n := n)).toRingHom.mapMatrix M = (C u : MvPolynomial (Fin n) ℂ) • M := by
    ext1 i j; exact h i j
  have h2 := RingHom.map_det (dbl (n := n)).toRingHom M
  rw [h1, det_smul, Fintype.card_fin, ← map_pow] at h2
  exact h2

theorem jac_dbl {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (i j : Fin n) :
    dbl (Jac f i j) = C (2 ^ (k * h)) * Jac f i j :=
  dbl_hom (hf.hom i).pderiv

noncomputable def evJ (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := (eval x).mapMatrix (Jac f)

theorem det_evJ (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : (evJ f x).det = eval x (Jac f).det := (RingHom.map_det _ _).symm

theorem jac_equ {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f)
    {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (x : Fin n → ℂ) : evJ f (NCL.cmat g *ᵥ x) * NCL.cmat g = NCL.cmat g * evJ f x := by
  have h1 : ∀ i, NCL.sub (NCL.cmat g) (f i) = ∑ r, C (NCL.cmat g i r) * f r := fun i => NCL.pext fun y => by
    rw [NCL.eval_sub, map_sum]
    have := congrFun (hf.equ g hg y) i
    simpa [mulVec, dotProduct] using this
  ext i j
  have h2 := congrFun (NCL.Dat.grad_sub (NCL.cmat g) (f i) x) j
  rw [h1] at h2
  simp only [NCL.Dat.grad, map_sum, pderiv_C_mul, map_mul, eval_C, mulVec, dotProduct, transpose_apply] at h2
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun r _ => ?_).trans (h2.symm.trans (Finset.sum_congr rfl fun r _ => ?_))
  · exact mul_comm _ _
  · rfl

theorem scalar {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (hW : IsFinIrrRefl W)
    (hr : ∃ (b : NCL.EV n) (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n), g ∈ W ∧ IsReflIn b g) (m : Matrix (Fin n) (Fin n) ℂ)
    (hc : ∀ g ∈ W, m * NCL.cmat g = NCL.cmat g * m) : ∃ c : ℂ, m = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨b, g, hg, hb⟩ := hr
  have hbb : NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp ≠ 0 := by
    rw [NCL.cr_dot, ← NCL.inner_dot]; exact_mod_cast inner_self_ne_zero.mpr hb.1
  have h1 : NCL.cmat g *ᵥ NCL.cr b.ofLp = -NCL.cr b.ofLp := by
    rw [NCL.creflG hb, mul_div_assoc, div_self hbb, mul_one, two_smul]; abel
  set z := m *ᵥ NCL.cr b.ofLp with hz
  have h2 : NCL.cmat g *ᵥ z = -z := by
    rw [hz, mulVec_mulVec, ← hc g hg, ← mulVec_mulVec, h1, mulVec_neg]
  rw [NCL.creflG hb] at h2
  set lam : ℂ := (NCL.cr b.ofLp ⬝ᵥ z) / (NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp) with hlam
  have h3 : z = lam • NCL.cr b.ofLp := by
    funext i
    have h4 := congrFun h2 i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_div_assoc, ← hlam] at h4 ⊢
    linear_combination h4 / 2
  have cadd : ∀ x y : Fin n → ℝ, NCL.cr (x + y) = NCL.cr x + NCL.cr y := fun x y => by funext i; simp [NCL.cr]
  have csmul : ∀ (t : ℝ) (x : Fin n → ℝ), NCL.cr (t • x) = (t : ℂ) • NCL.cr x := fun t x => by funext i; simp [NCL.cr]
  let E : Submodule ℝ (NCL.EV n) :=
    { carrier := {x | m *ᵥ NCL.cr x.ofLp = lam • NCL.cr x.ofLp}
      add_mem' := fun {x y} hx hy => by
        change m *ᵥ NCL.cr (x.ofLp + y.ofLp) = lam • NCL.cr (x.ofLp + y.ofLp)
        rw [cadd, mulVec_add, hx, hy, smul_add]
      zero_mem' := by
        change m *ᵥ NCL.cr (0 : Fin n → ℝ) = lam • NCL.cr (0 : Fin n → ℝ)
        have : NCL.cr (0 : Fin n → ℝ) = 0 := by funext i; simp [NCL.cr]
        rw [this, mulVec_zero, smul_zero]
      smul_mem' := fun t x hx => by
        change m *ᵥ NCL.cr (t • x.ofLp) = lam • NCL.cr (t • x.ofLp)
        rw [csmul, mulVec_smul, hx, smul_comm] }
  have hE := hW.irr E fun g hg x hx => by
    change m *ᵥ NCL.cr (g x).ofLp = lam • NCL.cr (g x).ofLp
    have h5 : NCL.cr (g x).ofLp = NCL.cmat g *ᵥ NCL.cr x.ofLp := by rw [NCL.cmat_cr, NCL.mat_ofLp]
    rw [h5, mulVec_mulVec, hc g hg, ← mulVec_mulVec, hx, mulVec_smul]
  have hbE : b ∈ E := h3
  rcases hE with hE | hE
  · rw [hE] at hbE; exact absurd ((Submodule.mem_bot ℝ).mp hbE) hb.1
  · refine ⟨lam, Matrix.ext_of_mulVec_single fun i => ?_⟩
    have h6 : (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : NCL.EV n) ∈ E := by rw [hE]; exact Submodule.mem_top
    have h7 : NCL.cr (Pi.single i (1 : ℝ) : Fin n → ℝ) = Pi.single i (1 : ℂ) := by
      funext j; by_cases hj : j = i
      · subst hj; simp [NCL.cr]
      · simp [NCL.cr, Pi.single_eq_of_ne hj]
    have h8 : m *ᵥ NCL.cr (Pi.single i (1 : ℝ) : Fin n → ℝ) = lam • NCL.cr (Pi.single i (1 : ℝ) : Fin n → ℝ) := h6
    rw [h7] at h8
    rw [h8, smul_mulVec, one_mulVec]

theorem finRefl {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (hW : IsFinIrrRefl W) : Finite (Refl W) := by
  haveI := hW.fin
  exact Finite.of_injective (fun s : Refl W => (⟨s.1, s.2.1⟩ : W)) (fun s t h => Subtype.ext (congrArg (fun w : W => w.1) h))

theorem uniq {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (hW : IsFinIrrRefl W) {h k : ℕ} {f f' : Fin n → MvPolynomial (Fin n) ℂ}
    (hf : Flat W h k f) (hd : DetF W k f) (hf' : Flat W h k f')
    (hr : ∃ (b : NCL.EV n) (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n), g ∈ W ∧ IsReflIn b g) :
    ∃ c : ℂ, ∀ i, f' i = C c * f i := by
  classical
  haveI := finRefl hW
  letI := Fintype.ofFinite (Refl W)
  have hex : ∀ s : Refl W, ∃ b, IsReflIn b s.1 := fun s => s.2.2
  choose β hβ using hex
  obtain ⟨c, hc, hdet⟩ := hd β hβ
  have hdvd : ∀ i j, (Jac f).det ∣ ((Jac f).updateCol i fun r => Jac f' r j).det := by
    intro i j
    rw [hdet]
    refine (IsUnit.mul_left_dvd ((isUnit_iff_ne_zero.mpr hc).map C)).mpr ?_
    refine Fintype.prod_dvd_of_isRelPrime (pw_rel β hβ (2 * k)) fun s => ?_
    obtain ⟨i0, hi0⟩ := exists_ne (hβ s).1
    refine dvd_det_of_comb _ (fun r => C (((β s).ofLp r : ℝ) : ℂ)) i0 ?_ _ fun c' => ?_
    · exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hi0)).map C
    · by_cases hc' : c' = i
      · subst hc'; simp only [updateCol_self]; exact row_dvd hf' s.2.1 (hβ s) j
      · simp only [updateCol_ne hc']; exact row_dvd hf s.2.1 (hβ s) c'
  choose M hM using hdvd
  have hJ0 : (Jac f).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (lf_irr (hβ s).1).ne_zero)
  have hJM : ∀ a j, ∑ i, Jac f a i * M i j = Jac f' a j := by
    intro a j
    have h1 := congrFun (mulVec_cramer (Jac f) fun r => Jac f' r j) a
    rw [mulVec, dotProduct] at h1
    simp only [cramer_apply, hM, Pi.smul_apply, smul_eq_mul] at h1
    refine mul_left_cancel₀ hJ0 ?_
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsc : ∀ i j, dbl (M i j) = M i j := by
    intro i j
    have h1 := det_dbl (Jac f) (2 ^ (k * h)) (fun a b => jac_dbl hf a b)
    have h2 := det_dbl ((Jac f).updateCol i fun r => Jac f' r j) (2 ^ (k * h)) (fun a b => by
      by_cases hb : b = i
      · subst hb; simp only [updateCol_self]; exact jac_dbl hf' a j
      · simp only [updateCol_ne hb]; exact jac_dbl hf a b)
    rw [hM, map_mul, h1] at h2
    have hu : (C ((2 ^ (k * h)) ^ n) : MvPolynomial (Fin n) ℂ) * (Jac f).det ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))) hJ0
    refine mul_left_cancel₀ hu ?_
    rw [h2]; ring
  have hconst : ∀ i j, M i j = C ((M i j).coeff 0) := fun i j => by
    have h1 : (M i j).IsHomogeneous 0 := NCL.hom_of_eval fun x => by rw [← eval_dbl, hsc, pow_zero, one_mul]
    exact (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp h1.totalDegree_le)
  set m : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (M i j).coeff 0 with hm
  have hev : ∀ x, evJ f' x = evJ f x * m := by
    intro x; ext a j
    rw [Matrix.mul_apply]
    change eval x (Jac f' a j) = _
    rw [← hJM, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    conv_lhs => rw [hconst i j, eval_C]
    rfl
  have hcomm : ∀ g ∈ W, m * NCL.cmat g = NCL.cmat g * m := by
    intro g hg
    obtain ⟨y, hy⟩ : ∃ y, eval y (Jac f).det ≠ 0 := by
      by_contra hc'; push Not at hc'
      exact hJ0 (NCL.pext fun y => by rw [hc', map_zero])
    have hy' : IsUnit (evJ f y).det := by rw [det_evJ]; exact isUnit_iff_ne_zero.mpr hy
    have hx : NCL.cmat g *ᵥ (NCL.cmat g⁻¹ *ᵥ y) = y := by
      have h0 := NCL.cmat_mul (⟨g, hg⟩ : W) (⟨g, hg⟩ : W)⁻¹
      rw [mul_inv_cancel] at h0
      have h0' : NCL.cmat g * NCL.cmat g⁻¹ = 1 := h0.symm.trans NCL.cmat_one
      rw [mulVec_mulVec, h0', one_mulVec]
    have h1 := jac_equ hf hg (NCL.cmat g⁻¹ *ᵥ y)
    have h2 := jac_equ hf' hg (NCL.cmat g⁻¹ *ᵥ y)
    rw [hx] at h1 h2
    rw [hev, hev, mul_assoc, ← mul_assoc (NCL.cmat g), ← h1, mul_assoc (evJ f y)] at h2
    have h3 := congrArg ((evJ f y)⁻¹ * ·) h2
    simpa only [← mul_assoc, nonsing_inv_mul _ hy', one_mul] using h3
  obtain ⟨lam, hlam⟩ := scalar hW hr m hcomm
  refine ⟨lam, fun i => ?_⟩
  have h1 := (hf.hom i).sum_X_mul_pderiv
  have h2 := (hf'.hom i).sum_X_mul_pderiv
  have h3 : ∀ j, pderiv j (f' i) = C lam * pderiv j (f i) := by
    intro j
    have h4 := hJM i j
    have h5 : ∀ r, M r j = if r = j then C lam else 0 := fun r => by
      rw [hconst r j]
      have : (M r j).coeff 0 = m r j := rfl
      rw [this, hlam, Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp
    simp only [h5, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h4
    change Jac f' i j = C lam * Jac f i j
    rw [← h4, mul_comm]
  have h6 : (k * h + 1) • f' i = (k * h + 1) • (C lam * f i) := by
    rw [← h2, ← mul_smul_comm, ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h3]; ring
  exact smul_right_injective _ (Nat.succ_ne_zero (k * h)) h6

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

theorem dvd_of_vanish {b : NCL.EV n} (hb : b ≠ 0) {q : MvPolynomial (Fin n) ℂ} (h : ∀ x, NCL.cr b.ofLp ⬝ᵥ x = 0 → eval x q = 0) : lf b ∣ q := by
  have hp : Prime (lf b) := (lf_irr hb).prime
  have hP : (Ideal.span {lf b}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h1 : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {lf b})) := fun x hx => by
    have h2 : eval x (lf b) = 0 := hx (lf b) (Ideal.mem_span_singleton_self _)
    rw [eval_lf] at h2
    exact h x h2
  rw [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at h1
  exact Ideal.mem_span_singleton.mp h1

theorem alt_dvd {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : IsReflIn b g) {u : MvPolynomial (Fin n) ℂ}
    (h : ∀ x, eval (NCL.cmat g *ᵥ x) u = -eval x u) : lf b ∣ u := dvd_of_vanish hg.1 fun x hx => by
  have h1 := h x
  rw [NCL.creflG hg, hx, mul_zero, zero_div, zero_smul, sub_zero] at h1
  linear_combination h1 / 2

theorem cr_ne {b : NCL.EV n} (hb : b ≠ 0) : NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp ≠ 0 := by
  rw [NCL.cr_dot, ← NCL.inner_dot]; exact_mod_cast inner_self_ne_zero.mpr hb

theorem fix_iff {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : IsReflIn b g) (u : Fin n → ℂ) :
    NCL.cmat g *ᵥ u = u ↔ NCL.cr b.ofLp ⬝ᵥ u = 0 := by
  have hbb := cr_ne hg.1
  rw [NCL.creflG hg]
  constructor
  · intro h
    have h1 : (2 * (NCL.cr b.ofLp ⬝ᵥ u) / (NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp)) • NCL.cr b.ofLp = 0 := by
      have := congrArg (fun y => u - y) h; simpa using this
    have h2 := congrArg (fun y => NCL.cr b.ofLp ⬝ᵥ y) h1
    simp only [dotProduct_smul, dotProduct_zero, smul_eq_mul] at h2
    rw [div_mul_cancel₀ _ hbb] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro h; rw [h, mul_zero, zero_div, zero_smul, sub_zero]

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1)

include hβ in
theorem generic (s0 : Refl W) : ∃ x : Fin n → ℂ, NCL.cr (β s0).ofLp ⬝ᵥ x = 0 ∧ ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  have h1 : lf (β s0) ∣ ∏ s ∈ Finset.univ.erase s0, lf (β s) := dvd_of_vanish (hβ s0).1 fun x hx => by
    obtain ⟨s, hs, h0⟩ := hc x hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩) (by rw [eval_lf, h0])
  obtain ⟨s, hs, h2⟩ := (lf_irr (hβ s0).1).prime.exists_mem_finset_dvd h1
  exact (Finset.mem_erase.mp hs).1 (Subtype.ext (refl_eq (hβ s0) (hβ s) h2)).symm

variable (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W)

include hρ in
theorem R_eq (g : W) : D.R g = NCL.cmat g.1 := by rw [NCL.Dat.R, hρ]; rfl

include hρ in
theorem act_eq (g : W) (x : Fin n → ℂ) : D.act g x = NCL.cmat g.1 *ᵥ x := by rw [D.act_apply, R_eq D hρ]

include hβ hρ in
theorem Fx_iff (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) (h1 : ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0) (u : Fin n → ℂ) :
    (∀ w, D.act w x = x → D.act w u = u) ↔ NCL.cr (β s0).ofLp ⬝ᵥ u = 0 := by
  constructor
  · intro h
    have h2 := h ⟨s0.1, s0.2.1⟩ (by rw [act_eq D hρ]; exact (fix_iff (hβ s0) x).mpr h0)
    rw [act_eq D hρ] at h2
    exact (fix_iff (hβ s0) u).mp h2
  · intro hu w hw
    have h2 := D.stab x w hw
    refine Subgroup.closure_induction (p := fun w _ => D.act w u = u) ?_ ?_ ?_ ?_ h2
    · rintro s ⟨hs, α, hα, hsα⟩
      have hs' : D.act s x = x := hs
      rw [act_eq D hρ] at hs' ⊢
      have hr : IsRefl s.1 := NCL.isRefl_mat.mpr ⟨α, hα, fun y => by have := hsα y; rw [hρ] at this; exact this⟩
      by_cases hc : (⟨s.1, s.2, hr⟩ : Refl W) = s0
      · have : s.1 = s0.1 := congrArg Subtype.val hc
        rw [this]; exact (fix_iff (hβ s0) u).mpr hu
      · exact absurd ((fix_iff (hβ ⟨s.1, s.2, hr⟩) x).mp hs') (h1 _ hc)
    · exact D.act_one u
    · intro a b _ _ ha hb; rw [D.act_mul, hb, ha]
    · intro a _ ha
      have := D.act_inv_act a u
      rwa [ha] at this

/-- `δ = det J` -/
noncomputable def del : MvPolynomial (Fin n) ℂ := (Jac D.p).det

/-- `X = adj(J) e_n` -/
noncomputable def Xv (i : Fin n) : MvPolynomial (Fin n) ℂ := (Jac D.p).adjugate i D.last

noncomputable def Xi : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) := ∑ s, Xv D s • pderiv s

theorem Xi_apply (q : MvPolynomial (Fin n) ℂ) : Xi D q = ∑ s, Xv D s * pderiv s q := by
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ => φ q)
    (Derivation.coe_sum_linearMap (Finset.univ : Finset (Fin n)) fun s => Xv D s • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)))
  simp only [LinearMap.sum_apply] at h
  exact h

theorem J_eq (x : Fin n → ℂ) : (eval x).mapMatrix (Jac D.p) = D.J x := rfl

theorem eval_del (x : Fin n → ℂ) : eval x (del D) = (D.J x).det := (det_evJ D.p x).symm

theorem eval_Xv (x : Fin n → ℂ) (i : Fin n) : eval x (Xv D i) = (D.J x).adjugate i D.last := by
  have h := congrFun (congrFun (RingHom.map_adjugate (eval x) (Jac D.p)) i) D.last
  rw [J_eq] at h; exact h

theorem JX (j : Fin n) : ∑ s, Xv D s * pderiv s (D.p j) = if j = D.last then del D else 0 := by
  have h := congrFun (congrFun (mul_adjugate (Jac D.p)) j) D.last
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [del, ← h]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem JX_eval (x : Fin n → ℂ) : D.J x *ᵥ (fun i => eval x (Xv D i)) = eval x (del D) • (Pi.single D.last 1 : Fin n → ℂ) := by
  funext j
  have h := congrArg (eval x) (JX D j)
  rw [map_sum] at h
  rw [mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [apply_ite (eval x), map_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_comm]; rfl

theorem Xi_aeval (q : MvPolynomial (Fin n) ℂ) : Xi D (aeval D.p q) = del D * aeval D.p (pderiv D.last q) := by
  rw [Xi_apply]
  simp only [NCBez.pderiv_aeval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ t, ∑ s, Xv D s * (aeval D.p (pderiv t q) * pderiv s (D.p t)) = aeval D.p (pderiv t q) * if t = D.last then del D else 0 := fun t => by
    rw [← JX, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem eval_Xi_lf (b : NCL.EV n) (x : Fin n → ℂ) : eval x (Xi D (lf b)) = NCL.cr b.ofLp ⬝ᵥ fun i => eval x (Xv D i) := by
  have h : ∀ s, pderiv s (lf b) = C ((b.ofLp s : ℝ) : ℂ) := fun s => by
    rw [lf, map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  rw [Xi_apply, map_sum, dotProduct]
  exact Finset.sum_congr rfl fun s _ => by rw [h, map_mul, eval_C, mul_comm]; rfl

end

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace ComplexOrder

namespace FLATMAP

variable {n : ℕ}

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1)
  (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W)

theorem cr_ne' {b : NCL.EV n} (hb : b ≠ 0) : NCL.cr b.ofLp ≠ 0 := fun h => cr_ne hb (by rw [h, zero_dotProduct])

include hβ hρ

theorem J_b (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) : D.J x *ᵥ NCL.cr (β s0).ofLp = 0 := by
  have h2 : D.act ⟨s0.1, s0.2.1⟩ x = x := by rw [act_eq D hρ]; exact (fix_iff (hβ s0) x).mpr h0
  have h3 : ∀ a, NCL.cr (β s0).ofLp ⬝ᵥ ((D.J x)ᵀ *ᵥ a) = 0 := fun a => by
    have := D.grad_fixed x a ⟨s0.1, s0.2.1⟩ h2
    rw [act_eq D hρ] at this
    exact (fix_iff (hβ s0) _).mp this
  funext j
  have := h3 (Pi.single j 1)
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_single, mul_one] at this
  exact this

theorem left_ker (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) (h1 : ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0) :
    ∃ a : Fin n → ℂ, (D.J x)ᵀ *ᵥ a = 0 ∧ a D.last ≠ 0 := by
  have hbb := cr_ne (hβ s0).1
  obtain ⟨T, κ, k1, k2, k3⟩ := D.exists_kap (D.P x)
  have hy : D.P x = D.P x - (0 : ℂ) • D.e := by rw [zero_smul, sub_zero]
  have hfr : finrank ℂ (D.K (D.P x) 0) = 1 := by
    rw [D.K_finrank hy, Fintype.card_fin]
    let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun u => NCL.cr (β s0).ofLp ⬝ᵥ u
        map_add' := fun u v => dotProduct_add _ _ _
        map_smul' := fun c u => dotProduct_smul _ _ _ }
    have hF : D.Fx x = LinearMap.ker φ := by
      ext u; exact Fx_iff β hβ D hρ s0 h0 h1 u
    have hsurj : LinearMap.range φ = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun t => ⟨(t / (NCL.cr (β s0).ofLp ⬝ᵥ NCL.cr (β s0).ofLp)) • NCL.cr (β s0).ofLp, ?_⟩
      change NCL.cr (β s0).ofLp ⬝ᵥ _ = t
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hbb]
    have h2 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, finrank_self, finrank_fin_fun] at h2
    rw [hF]; omega
  have hne : D.K (D.P x) 0 ≠ ⊥ := by intro h; rw [h, finrank_bot] at hfr; exact zero_ne_one hfr
  have h0T := k2 0 hne
  have hk := D.kap_ne k1 k3 h0T hne
  refine ⟨κ 0, (D.K_ker hy _).mp (k1 0 h0T), fun hl => hk ?_⟩
  refine D.K_nondeg (k1 0 h0T) fun b' hb' => ?_
  have h6 : κ 0 ⬝ᵥ (D.eta (D.P x) *ᵥ b') = D.h * b' D.last := D.kap_pair k1 k3 h0T hb'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨κ 0, k1 0 h0T⟩ : D.K (D.P x) 0) (fun h => hk (congrArg Subtype.val h))).mp hfr ⟨b', hb'⟩
  have hc' : b' = c • κ 0 := (congrArg Subtype.val hc).symm
  rw [D.eta_sym, h6, hc', Pi.smul_apply, hl, smul_zero, mul_zero]

theorem X_gen (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) (h1 : ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (fun i => eval x (Xv D i)) = c • NCL.cr (β s0).ofLp := by
  have hbb := cr_ne (hβ s0).1
  have hb0 := cr_ne' (hβ s0).1
  have hJb := J_b β hβ D hρ s0 h0
  have hsb : star (NCL.cr (β s0).ofLp) = NCL.cr (β s0).ofLp := by funext i; simp [NCL.cr]
  have hF := Fx_iff β hβ D hρ s0 h0 h1
  obtain ⟨a, haJ, ha⟩ := left_ker β hβ D hρ s0 h0 h1
  set b := NCL.cr (β s0).ofLp with hb
  have hker : ∀ u, D.J x *ᵥ u = 0 → ∃ t : ℂ, u = t • b := by
    intro u hu
    refine ⟨(b ⬝ᵥ u) / (b ⬝ᵥ b), ?_⟩
    set v := u - ((b ⬝ᵥ u) / (b ⬝ᵥ b)) • b with hv
    have h2 : b ⬝ᵥ v = 0 := by rw [hv, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hbb, sub_self]
    have h3 : b ⬝ᵥ star v = 0 := by
      rw [← hsb, star_dotProduct_star, dotProduct_comm, h2, star_zero]
    obtain ⟨a', ha'⟩ := D.grad_span x (star v) ((hF _).mpr h3)
    have hJv : D.J x *ᵥ v = 0 := by rw [hv, mulVec_sub, mulVec_smul, hu, hJb, smul_zero, sub_zero]
    have h4 : v ⬝ᵥ star v = 0 := by rw [← ha', dotProduct_mulVec, vecMul_transpose, hJv, zero_dotProduct]
    exact sub_eq_zero.mp (dotProduct_self_star_eq_zero.mp h4)
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := Function.ne_iff.mp hb0
  have hadj : (D.J x).adjugate i D.last ≠ 0 := by
    rw [adjugate_apply]
    intro hd
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have h7 : ∀ k, k ≠ D.last → (D.J x *ᵥ u) k = 0 := fun k hk => by
      have := congrFun hu k
      simp only [mulVec, updateRow_ne hk] at this
      exact this
    have h10 : u i = 0 := by
      have := congrFun hu D.last
      simp only [mulVec, updateRow_self, single_dotProduct, one_mul] at this
      exact this
    have h8 : a ⬝ᵥ (D.J x *ᵥ u) = 0 := by rw [dotProduct_mulVec, ← mulVec_transpose, haJ, zero_dotProduct]
    have h9 : (D.J x *ᵥ u) D.last = 0 := by
      rw [dotProduct, Finset.sum_eq_single D.last (fun k _ hk => by rw [h7 k hk, mul_zero]) (by simp)] at h8
      exact (mul_eq_zero.mp h8).resolve_left ha
    have h11 : D.J x *ᵥ u = 0 := funext fun k => by
      by_cases hk : k = D.last
      · rw [hk]; exact h9
      · exact h7 k hk
    obtain ⟨t, ht⟩ := hker u h11
    rw [ht, Pi.smul_apply, smul_eq_mul] at h10
    rw [(mul_eq_zero.mp h10).resolve_right hi, zero_smul] at ht
    exact hu0 ht
  have hdet0 : eval x (del D) = 0 := by rw [eval_del]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨b, hb0, hJb⟩
  obtain ⟨c, hc⟩ := hker _ (by rw [JX_eval, hdet0, zero_smul])
  refine ⟨c, fun h => hadj ?_, hc⟩
  have := congrFun hc i
  rw [h, zero_smul] at this
  rw [← eval_Xv]; exact this

theorem not_dvd_Xi (s0 : Refl W) : ¬ lf (β s0) ∣ Xi D (lf (β s0)) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, h0, h1⟩ := generic β hβ s0
  obtain ⟨c, hc, hX⟩ := X_gen β hβ D hρ s0 h0 h1
  have h2 := congrArg (eval x) hq
  rw [eval_Xi_lf, hX, dotProduct_smul, map_mul, eval_lf, h0, zero_mul, smul_eq_mul] at h2
  exact mul_ne_zero hc (cr_ne (hβ s0).1) h2

theorem lf_dvd_del (s0 : Refl W) : lf (β s0) ∣ del D := dvd_of_vanish (hβ s0).1 fun x h0 => by
  rw [eval_del]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, cr_ne' (hβ s0).1, J_b β hβ D hρ s0 h0⟩

omit [Fintype W] hρ in
theorem prod_dvd {u : MvPolynomial (Fin n) ℂ} (h : ∀ s, lf (β s) ∣ u) : ∏ s, lf (β s) ∣ u :=
  Fintype.prod_dvd_of_isRelPrime (by simpa using pw_rel β hβ 1) h

theorem del_dvd_pow : ∃ m, del D ∣ (∏ s, lf (β s)) ^ m := by
  have h1 : ∏ s, lf (β s) ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {del D})) := fun x hx => by
    have h2 : eval x (del D) = 0 := hx _ (Ideal.mem_span_singleton_self _)
    rw [eval_del] at h2
    have h3 : ¬ ∀ w, D.act w x = x → w = 1 := fun h => D.det_J_ne_zero x h h2
    push Not at h3
    obtain ⟨w, hw, hw1⟩ := h3
    have h4 := D.stab x w hw
    change eval x (∏ s, lf (β s)) = 0
    by_contra h5
    refine hw1 ?_
    refine Subgroup.closure_induction (p := fun w _ => w = 1) ?_ rfl (fun a b _ _ ha hb => by rw [ha, hb, mul_one]) (fun a _ ha => by rw [ha, inv_one]) h4
    rintro s ⟨hs, α, hα, hsα⟩
    have hs' : D.act s x = x := hs
    rw [act_eq D hρ] at hs'
    have hr : IsRefl s.1 := NCL.isRefl_mat.mpr ⟨α, hα, fun y => by have := hsα y; rw [hρ] at this; exact this⟩
    refine absurd ?_ h5
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨s.1, s.2, hr⟩ : Refl W)) (by rw [eval_lf]; exact (fix_iff (hβ ⟨s.1, s.2, hr⟩) x).mp hs')
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨m, hm⟩ := h1
  exact ⟨m, Ideal.mem_span_singleton.mp hm⟩

end

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

theorem refl_unique {b b' : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (h : IsReflIn b g) (h' : IsReflIn b' g) : ∃ t : ℝ, b' = t • b := by
  have hbb' : ⟪b', b'⟫ ≠ 0 := inner_self_ne_zero.mpr h'.1
  have h1 : g b' = -b' := by rw [h'.2, mul_div_assoc, div_self hbb', mul_one, two_smul]; abel
  rw [h.2] at h1
  refine ⟨(2 * ⟪b, b'⟫ / ⟪b, b⟫) / 2, ?_⟩
  ext i
  have h2 := congrArg (fun y : NCL.EV n => y.ofLp i) h1
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h2 ⊢
  linarith

theorem inv_app (w : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (y : NCL.EV n) : w⁻¹ (w y) = y := DFunLike.congr_fun (inv_mul_cancel w) y

theorem inner_inv (w : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (b x : NCL.EV n) : ⟪w⁻¹ b, x⟫ = ⟪b, w x⟫ := by
  have := (w⁻¹).inner_map_map b (w x)
  rwa [inv_app] at this

theorem conj_refl {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (h : IsReflIn b g) (w : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) :
    IsReflIn (w⁻¹ b) (w⁻¹ * g * w) := by
  constructor
  · intro h0; exact h.1 ((w⁻¹).map_eq_zero_iff.mp h0)
  · intro x
    change w⁻¹ (g (w x)) = _
    rw [h.2, map_sub, map_smul, inv_app, inner_inv, (w⁻¹).inner_map_map]

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)}

noncomputable def cj (w : W) (s : Refl W) : Refl W :=
  ⟨w.1⁻¹ * s.1 * w.1, W.mul_mem (W.mul_mem (W.inv_mem w.2) s.2.1) w.2, by obtain ⟨b, hb⟩ := s.2.2; exact ⟨_, conj_refl hb w.1⟩⟩

theorem cj_inj (w : W) : Function.Injective (cj w) := fun s t h => by
  have h1 : w.1⁻¹ * s.1 * w.1 = w.1⁻¹ * t.1 * w.1 := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))

variable [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1)
  (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W)

include hρ in
theorem cr_move (w : W) (b : NCL.EV n) (x : Fin n → ℂ) : NCL.cr b.ofLp ⬝ᵥ (NCL.cmat w.1 *ᵥ x) = NCL.cr (w.1⁻¹ b).ofLp ⬝ᵥ x := by
  have h1 : NCL.cr (w.1⁻¹ b).ofLp = NCL.cmat w.1⁻¹ *ᵥ NCL.cr b.ofLp := by rw [NCL.cmat_cr, NCL.mat_ofLp]
  have h2 : NCL.cmat w.1⁻¹ = (NCL.cmat w.1)ᵀ := by
    have := D.R_inv w
    rwa [R_eq D hρ, R_eq D hρ] at this
  rw [h1, h2, mulVec_transpose, dotProduct_mulVec]

include hβ hρ in
theorem prod_sq_inv (hβ1 : ∀ s, ‖β s‖ = 1) (w : W) (x : Fin n → ℂ) :
    eval (NCL.cmat w.1 *ᵥ x) ((∏ s, lf (β s)) ^ 2) = eval x ((∏ s, lf (β s)) ^ 2) := by
  have hbij : Function.Bijective (cj w) := Finite.injective_iff_bijective.mp (cj_inj w)
  rw [map_pow, map_pow, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← hbij.prod_comp (fun s => eval x (lf (β s)) ^ 2)]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [eval_lf, eval_lf, cr_move D hρ]
  obtain ⟨t, ht⟩ := refl_unique (hβ (cj w s)) (conj_refl (hβ s) w.1)
  have ht2 : t ^ 2 = 1 := by
    have h1 := congrArg norm ht
    rw [(w.1⁻¹).norm_map, norm_smul, hβ1, hβ1, mul_one, Real.norm_eq_abs] at h1
    rw [← sq_abs, ← h1, one_pow]
  have h2 : NCL.cr (t • β (cj w s)).ofLp = (t : ℂ) • NCL.cr (β (cj w s)).ofLp := by funext i; simp [NCL.cr]
  rw [ht, h2, smul_dotProduct, smul_eq_mul, mul_pow]
  have h3 : (t : ℂ) ^ 2 = 1 := by exact_mod_cast ht2
  rw [h3, one_mul]

theorem del_ne : del D ≠ 0 := fun h => D.det_J_ne_zero D.v D.v_reg (by rw [← eval_del, h, map_zero])

include hβ hρ in
theorem not_sq_dvd (hβ1 : ∀ s, ‖β s‖ = 1) (s0 : Refl W) : ¬ lf (β s0) ^ 2 ∣ del D := by
  classical
  intro hsq
  have hp : Prime (lf (β s0)) := (lf_irr (hβ s0).1).prime
  obtain ⟨q, hq⟩ := D.gen ((∏ s, lf (β s)) ^ 2) fun w x => by
    have := prod_sq_inv β hβ D hρ hβ1 w x
    rwa [← R_eq D hρ] at this
  have h1 := Xi_aeval D q
  rw [← hq, Derivation.leibniz_pow, pow_one, nsmul_eq_mul, smul_eq_mul] at h1
  set P' := ∏ s ∈ Finset.univ.erase s0, lf (β s) with hP'
  have hP : ∏ s, lf (β s) = lf (β s0) * P' := (Finset.mul_prod_erase _ _ (Finset.mem_univ s0)).symm
  have hnd : ¬ lf (β s0) ∣ P' := fun h => by
    obtain ⟨s, hs, h2⟩ := hp.exists_mem_finset_dvd h
    exact (Finset.mem_erase.mp hs).1 (Subtype.ext (refl_eq (hβ s0) (hβ s) h2)).symm
  have h3 : lf (β s0) * lf (β s0) ∣ lf (β s0) * (((2 : ℕ) : MvPolynomial (Fin n) ℂ) * (P' * Xi D (∏ s, lf (β s)))) := by
    rw [← pow_two]
    refine (hsq.trans (Dvd.intro _ h1.symm)).trans (dvd_of_eq ?_)
    rw [hP]; ring
  have h4 := (mul_dvd_mul_iff_left hp.ne_zero).mp h3
  have h5 : ¬ lf (β s0) ∣ ((2 : ℕ) : MvPolynomial (Fin n) ℂ) := fun h => by
    have : IsUnit (((2 : ℕ) : MvPolynomial (Fin n) ℂ)) := by
      rw [← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ)]
      exact (isUnit_iff_ne_zero.mpr (by norm_num)).map C
    exact hp.not_unit (isUnit_of_dvd_unit h this)
  have h6 := ((hp.dvd_or_dvd h4).resolve_left h5 |> hp.dvd_or_dvd).resolve_left hnd
  rw [hP, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h6
  have h7 := (dvd_add_right (Dvd.intro _ rfl)).mp h6
  exact ((hp.dvd_or_dvd h7).resolve_left hnd) |> not_dvd_Xi β hβ D hρ s0

include hβ hρ in
/-- `δ = const ∏ b` -/
theorem del_eq (hβ1 : ∀ s, ‖β s‖ = 1) : ∃ c : ℂ, c ≠ 0 ∧ del D = C c * ∏ s, lf (β s) := by
  obtain ⟨q, hq⟩ := prod_dvd β hβ (lf_dvd_del β hβ D hρ)
  have hq0 : q ≠ 0 := fun h => del_ne D (by rw [hq, h, mul_zero])
  have hu : IsUnit q := by
    by_contra hu
    obtain ⟨π, hπ, hπq⟩ := WfDvdMonoid.exists_irreducible_factor hu hq0
    obtain ⟨m, hm⟩ := del_dvd_pow β hβ D hρ
    have h1 : π ∣ (∏ s, lf (β s)) ^ m := (hπq.trans (Dvd.intro_left _ hq.symm)).trans hm
    obtain ⟨s, -, h2⟩ := hπ.prime.exists_mem_finset_dvd (hπ.prime.dvd_of_dvd_pow h1)
    have h3 : lf (β s) ∣ q := ((hπ.dvd_irreducible_iff_associated (lf_irr (hβ s).1)).mp h2).symm.dvd.trans hπq
    refine not_sq_dvd β hβ D hρ hβ1 s ?_
    rw [hq, pow_two]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)) h3
  obtain ⟨r, hr, hqr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨r, hr.ne_zero, by rw [hq, hqr, mul_comm]⟩

end

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

theorem det_refl {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : IsReflIn b g) : (NCL.cmat g).det = -1 := by
  have hbb := cr_ne hg.1
  have h1 : NCL.cmat g = 1 + replicateCol Unit (-(2 / (NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp)) • NCL.cr b.ofLp) * replicateRow Unit (NCL.cr b.ofLp) := by
    ext a i
    have h2 := congrFun (NCL.creflG hg (Pi.single i 1)) a
    rw [mulVec_single_one, dotProduct_single, mul_one] at h2
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, replicateCol_apply, replicateRow_apply, Matrix.one_apply]
    simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2 ⊢
    rw [h2]; ring
  rw [h1, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  field_simp; ring

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

theorem J_act (w : W) (x : Fin n → ℂ) : D.J (D.act w x) = D.J x * (D.R w)ᵀ := by
  ext j s
  have h1 := congrFun (D.grad_inv (D.p j) w (fun x => D.inv w x j) x) s
  rw [Matrix.mul_apply]
  refine h1.trans ?_
  rw [D.act_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

theorem eps_sq (w : W) : (D.R w).det * (D.R w).det = 1 := by
  have := congrArg det (D.R_orth w); rwa [det_mul, det_transpose, det_one] at this

theorem del_act (w : W) (x : Fin n → ℂ) : eval (D.act w x) (del D) = (D.R w).det * eval x (del D) := by
  rw [eval_del, eval_del, J_act, det_mul, det_transpose, mul_comm]

theorem X_act (w : W) (x : Fin n → ℂ) :
    (fun i => eval (D.act w x) (Xv D i)) = (D.R w).det • (D.R w *ᵥ fun i => eval x (Xv D i)) := by
  have h1 : ((D.R w)ᵀ).adjugate = (D.R w).det • D.R w := by
    calc ((D.R w)ᵀ).adjugate = ((D.R w)ᵀ).adjugate * ((D.R w)ᵀ * D.R w) := by rw [D.R_orth, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, det_transpose, smul_mul_assoc, one_mul]
  funext i
  rw [eval_Xv, J_act, adjugate_mul_distrib, h1, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Pi.smul_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [eval_Xv]

theorem eval_Xi (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : eval y (Xi D q) = (fun i => eval y (Xv D i)) ⬝ᵥ NCL.Dat.grad q y := by
  rw [Xi_apply, map_sum, dotProduct]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl

theorem Xi_act (w : W) (x : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    eval (D.act w x) (Xi D q) = (D.R w).det * eval x (Xi D (NCL.sub (D.R w) q)) := by
  rw [eval_Xi, eval_Xi, X_act, NCL.Dat.grad_sub, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec, vecMul_transpose]; rfl

/-- `u_ij = ∑ (∂_s p_i) Ξ(∂_s p_j)` -/
noncomputable def uu (i j : Fin n) : MvPolynomial (Fin n) ℂ := ∑ s, pderiv s (D.p i) * Xi D (pderiv s (D.p j))

theorem eval_uu (y : Fin n → ℂ) (i j : Fin n) :
    eval y (uu D i j) = NCL.Dat.grad (D.p i) y ⬝ᵥ (fun s => eval y (Xi D (pderiv s (D.p j)))) := by
  rw [uu, map_sum, dotProduct]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl

theorem u_act (w : W) (x : Fin n → ℂ) (i j : Fin n) : eval (D.act w x) (uu D i j) = (D.R w).det * eval x (uu D i j) := by
  have h1 : ∀ s, NCL.sub (D.R w) (pderiv s (D.p j)) = ∑ r, (D.R w s r) • pderiv r (D.p j) := fun s => NCL.pext fun y => by
    rw [NCL.eval_sub, map_sum]
    have := congrFun (D.grad_inv (D.p j) w (fun x => D.inv w x j) y) s
    refine this.trans ?_
    rw [D.act_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_eval]; rfl
  have h2 : (fun s => eval (D.act w x) (Xi D (pderiv s (D.p j)))) = (D.R w).det • D.act w (fun s => eval x (Xi D (pderiv s (D.p j)))) := by
    funext s
    rw [Xi_act, h1, map_sum, map_sum, Pi.smul_apply, smul_eq_mul, D.act_apply, mulVec, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [Derivation.map_smul, smul_eval]
  rw [eval_uu, eval_uu, h2, D.grad_inv _ w (fun x => D.inv w x i), dotProduct_smul, D.dot_act, smul_eq_mul]

variable (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W)

include hβ hρ in
theorem exists_Gm (hβ1 : ∀ s, ‖β s‖ = 1) (i j : Fin n) : ∃ G : MvPolynomial (Fin n) ℂ, uu D i j = del D * aeval D.p G := by
  obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
  have h1 : ∀ s, lf (β s) ∣ uu D i j := fun s => alt_dvd (hβ s) fun x => by
    have := u_act D ⟨s.1, s.2.1⟩ x i j
    rw [act_eq D hρ, R_eq D hρ, det_refl (hβ s)] at this
    rw [this]; ring
  have h2 : del D ∣ uu D i j := by
    rw [hdel]; exact (IsUnit.mul_left_dvd ((isUnit_iff_ne_zero.mpr hc).map C)).mpr (prod_dvd β hβ h1)
  obtain ⟨γ, hγ⟩ := h2
  have h3 : ∀ w x, eval (D.act w x) γ = eval x γ := by
    intro w
    have h4 : del D * (NCL.sub (D.R w) γ - γ) = 0 := NCL.pext fun x => by
      have h5 := u_act D w x i j
      rw [hγ, map_mul, map_mul, del_act] at h5
      have h7 : (D.R w).det ≠ 0 := left_ne_zero_of_mul_eq_one (eps_sq D w)
      rw [map_mul, map_sub, NCL.eval_sub, map_zero]
      change eval x (del D) * (eval (D.act w x) γ - eval x γ) = 0
      refine (mul_eq_zero.mp (?_ : (D.R w).det * (eval x (del D) * (eval (D.act w x) γ - eval x γ)) = 0)).resolve_left h7
      linear_combination h5
    have h8 := (mul_eq_zero.mp h4).resolve_left (del_ne D)
    intro x
    have h9 := congrArg (eval x) (sub_eq_zero.mp h8)
    rwa [NCL.eval_sub] at h9
  obtain ⟨q, hq⟩ := D.gen γ h3
  exact ⟨q, by rw [hγ, hq]⟩

theorem wt_lemma (q : MvPolynomial (Fin n) ℂ) (a b : ℕ) (h : ∀ z, (2 : ℂ) ^ a * eval (D.sc 2 z) q = 2 ^ b * eval z q) :
    ∀ m ∈ q.support, a + ∑ k, D.d k * m k = b := by
  intro m hm
  let wt : (Fin n →₀ ℕ) → ℕ := fun m => ∑ k, D.d k * m k
  let g : MvPolynomial (Fin n) ℂ := ∑ m ∈ q.support, monomial m (q.coeff m * ((2 : ℂ) ^ (a + wt m) - 2 ^ b))
  have hg : g = 0 := by
    refine NCL.pext fun z => ?_
    have h1 := h z
    rw [eval_eq', eval_eq', Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, D.sc 2 z k ^ m k = 2 ^ wt m * ∏ k, z k ^ m k := by
      simp only [NCL.Dat.sc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
    rw [this, pow_add]; ring
  have h2 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ (a + wt m) = 2 ^ b := by
    have h0 := mem_support_iff.mp hm
    exact sub_eq_zero.mp ((h2 h0).resolve_left h0)
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)

theorem d_le (k : Fin n) : D.d k ≤ D.h := by
  by_cases hk : k = D.last
  · rw [hk, D.d_last]
  · exact (D.d_lt k hk).le

theorem free_last (q : MvPolynomial (Fin n) ℂ) (i j : Fin n)
    (h : ∀ z, (2 : ℂ) ^ (D.h + 2) * eval (D.sc 2 z) q = 2 ^ (D.d i + D.d j) * eval z q) : pderiv D.last q = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
  obtain ⟨m, hm, hml⟩ := (mem_vars _).mp hv
  have h1 := wt_lemma D q _ _ h m hm
  have h5 : D.d D.last * m D.last ≤ ∑ k, D.d k * m k := Finset.single_le_sum (f := fun k => D.d k * m k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h2 : 1 ≤ m D.last := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hml)
  have h3 : D.h * 1 ≤ D.h * m D.last := Nat.mul_le_mul_left _ h2
  have h6 := d_le D i; have h7 := d_le D j
  rw [D.d_last] at h5
  omega

theorem eta_wt (i j : Fin n) (z : Fin n → ℂ) :
    (2 : ℂ) ^ (D.h + 2) * D.eta (D.sc 2 z) i j = 2 ^ (D.d i + D.d j) * D.eta z i j := by
  have h1 := congrFun (congrFun (D.eta_sc 2 z) i) j
  rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul] at h1
  rw [h1, pow_add]; ring

theorem eval_etap (z : Fin n → ℂ) (i j : Fin n) : eval z (D.etap i j) = D.eta z i j := congrFun (congrFun (D.ev_etap z) i) j

theorem etap_free (i j : Fin n) : pderiv D.last (D.etap i j) = 0 :=
  free_last D _ i j fun z => by rw [eval_etap, eval_etap]; exact eta_wt D i j z

end

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

theorem aux1 {h t dv g m e : ℂ} (h1 : (h * t) * (dv * g) = dv * (m * (t * e))) (ht : t ≠ 0) (hd : dv ≠ 0) : h * g = m * e := by
  refine sub_eq_zero.mp ((mul_eq_zero.mp (?_ : (t * dv) * (h * g - m * e) = 0)).resolve_left (mul_ne_zero ht hd))
  linear_combination h1

theorem aux2 {q r e e' g g' a b : ℂ} (h3 : q * e' = a * b * e) (h4 : q * g' = a * b * g) : q * (r * e' + g') = a * (r * e + g) * b := by
  linear_combination r * h3 + h4

theorem aux3 {q r u u' s : ℂ} (h : q * u' = r * u * r) (hs : s = r * r) : q * u' = s * u := by rw [h, hs]; ring

theorem aux4 {r e g m h : ℂ} (hh : h ≠ 0) (h2 : h * g = m * e) : r * e + g = e * (r + m / h) := by
  field_simp; linear_combination h2

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

/-- the degree of `δ` -/
def Nd : ℕ := ∑ i, (D.d i - 1)

/-- the degree of the components of `X` -/
def Nx : ℕ := ∑ i ∈ Finset.univ.erase D.last, (D.d i - 1)

theorem Nx_eq : Nx D + D.h = Nd D + 1 := by
  have h1 : (D.d D.last - 1) + Nx D = Nd D := Finset.add_sum_erase Finset.univ (fun i => D.d i - 1) (Finset.mem_univ D.last)
  have h2 := D.h_ge
  rw [D.d_last] at h1
  omega

theorem Nd_two : 2 * Nd D = n * D.h := by
  have h1 : Nd D + n = ∑ i, D.d i := by
    have : ∑ i : Fin n, 1 = n := by simp
    calc Nd D + n = ∑ i, (D.d i - 1) + ∑ i : Fin n, 1 := by rw [this]; rfl
      _ = ∑ i, D.d i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by have := D.d_ge i; omega
  have h2 := D.d_sum
  rw [Fintype.card_fin, ← h1, mul_add, mul_add] at h2
  omega

theorem J_two (x : Fin n → ℂ) : D.J ((2 : ℂ) • x) = diagonal (fun j => (2 : ℂ) ^ (D.d j - 1)) * D.J x := by
  ext j s; rw [D.J_smul, diagonal_mul]

theorem del_hom : (del D).IsHomogeneous (Nd D) := NCL.hom_of_eval fun x => by
  rw [eval_del, eval_del, J_two, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]; rfl

theorem Xv_hom (i : Fin n) : (Xv D i).IsHomogeneous (Nx D) := NCL.hom_of_eval fun x => by
  rw [eval_Xv, eval_Xv, J_two, adjugate_mul_distrib, adjugate_diagonal, mul_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]; rfl

theorem Xi_hom {q : MvPolynomial (Fin n) ℂ} {m : ℕ} (h : q.IsHomogeneous (m + 1)) : (Xi D q).IsHomogeneous (Nx D + m) := by
  rw [Xi_apply]
  exact IsHomogeneous.sum _ _ _ fun s _ => (Xv_hom D s).mul (by simpa using h.pderiv)

theorem uu_hom (i j : Fin n) : (uu D i j).IsHomogeneous ((D.d i - 1) + (Nx D + (D.d j - 2))) :=
  IsHomogeneous.sum _ _ _ fun s _ => ((D.hom i).pderiv).mul (Xi_hom D (by
    have h := (D.hom j).pderiv (i := s)
    have h2 := D.d_ge j
    have h3 : D.d j - 1 = (D.d j - 2) + 1 := by omega
    rwa [h3] at h))

theorem X_v (i : Fin n) : ((D.h : ℂ) * D.P D.v D.last) * eval D.v (Xv D i) = eval D.v (del D) * D.v i := by
  have h1 : D.J D.v *ᵥ D.v = ((D.h : ℂ) * D.P D.v D.last) • (Pi.single D.last 1 : Fin n → ℂ) := by
    funext j
    have h2 := NCL.Dat.euler_eval (D.hom j) D.v
    have h3 := congrFun D.P_v j
    rw [dotProduct_comm] at h2
    refine h2.trans ?_
    change (D.d j : ℂ) * D.P D.v j = _
    by_cases hj : j = D.last
    · rw [hj, D.d_last, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [h3, Pi.smul_apply, Pi.smul_apply, NCL.Dat.e, Pi.single_eq_of_ne hj, smul_zero, smul_zero, mul_zero]
  have h4 : D.J D.v *ᵥ (((D.h : ℂ) * D.P D.v D.last) • (fun i => eval D.v (Xv D i)) - eval D.v (del D) • D.v) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, JX_eval, h1, smul_smul, smul_smul, mul_comm, sub_self]
  have h5 := Matrix.eq_zero_of_mulVec_eq_zero (D.det_J_ne_zero D.v D.v_reg) h4
  exact sub_eq_zero.mp (congrFun h5 i)

theorem Xi_v {q : MvPolynomial (Fin n) ℂ} {m : ℕ} (hq : q.IsHomogeneous m) :
    ((D.h : ℂ) * D.P D.v D.last) * eval D.v (Xi D q) = eval D.v (del D) * (m * eval D.v q) := by
  rw [eval_Xi, ← NCL.Dat.euler_eval hq, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, X_v, mul_assoc]

theorem del_v : eval D.v (del D) ≠ 0 := by rw [eval_del]; exact D.det_J_ne_zero D.v D.v_reg

theorem h_ne : (D.h : ℂ) ≠ 0 := by have := D.h_ge; exact_mod_cast (by omega : D.h ≠ 0)

variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))

include hΓ in
theorem Gm_wt (i j : Fin n) (z : Fin n → ℂ) :
    (2 : ℂ) ^ (D.h + 2) * eval (D.sc 2 z) (Γ i j) = 2 ^ (D.d i + D.d j) * eval z (Γ i j) := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [← D.P_smul]
  have h0 : del D * (C ((2 : ℂ) ^ (D.h + 2)) * dbl (aeval D.p (Γ i j)) - C ((2 : ℂ) ^ (D.d i + D.d j)) * aeval D.p (Γ i j)) = 0 := NCL.pext fun y => by
    have h1 := congrArg (eval ((2 : ℂ) • y)) (hΓ i j)
    have h2 := congrArg (eval y) (hΓ i j)
    rw [NCL.Dat.hom_eval (uu_hom D i j), map_mul, NCL.Dat.hom_eval (del_hom D)] at h1
    rw [map_mul] at h2
    rw [map_mul, map_sub, map_mul, map_mul, eval_C, eval_C, eval_dbl, map_zero]
    have h3 : (2 : ℂ) ^ (D.h + 2) * 2 ^ ((D.d i - 1) + (Nx D + (D.d j - 2))) = 2 ^ (Nd D) * 2 ^ (D.d i + D.d j) := by
      rw [← pow_add, ← pow_add]; congr 1
      have := Nx_eq D; have := D.d_ge i; have := D.d_ge j; omega
    refine (mul_eq_zero.mp (?_ : (2 : ℂ) ^ (Nd D) * _ = 0)).resolve_left (pow_ne_zero _ two_ne_zero)
    rw [h2] at h1
    linear_combination (-(2 : ℂ) ^ (D.h + 2)) * h1 + (eval y (del D) * eval y (aeval D.p (Γ i j))) * h3
  have h4 := congrArg (eval x) ((mul_eq_zero.mp h0).resolve_left (del_ne D))
  rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_dbl, map_zero, NCL.eval_aeval, NCL.eval_aeval] at h4
  exact sub_eq_zero.mp h4

include hΓ in
theorem Gm_free (i j : Fin n) : pderiv D.last (Γ i j) = 0 := free_last D _ i j (Gm_wt D hΓ i j)

theorem uu_v (i j : Fin n) :
    ((D.h : ℂ) * D.P D.v D.last) * eval D.v (uu D i j) = eval D.v (del D) * (((D.d j - 1 : ℕ) : ℂ) * D.B (D.P D.v) i j) := by
  have h0 : D.B (D.P D.v) i j = ∑ s, eval D.v (pderiv s (D.p i)) * eval D.v (pderiv s (D.p j)) := by
    rw [D.B_P, Matrix.mul_apply]; rfl
  rw [h0, uu, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 := Xi_v D ((D.hom j).pderiv (i := s))
  rw [map_mul]
  generalize eval D.v (Xi D (pderiv s (D.p j))) = a1 at *
  generalize eval D.v (pderiv s (D.p i)) = a2 at *
  generalize eval D.v (pderiv s (D.p j)) = a3 at *
  generalize eval D.v (del D) = a4 at *
  generalize (D.h : ℂ) * D.P D.v D.last = a5 at *
  generalize ((D.d j - 1 : ℕ) : ℂ) = a6 at *
  linear_combination a2 * h2

omit [Fintype (Refl W)] in
theorem B_v (i j : Fin n) : D.B (D.P D.v) i j = D.P D.v D.last * D.eta 0 i j := by
  have h4 := D.B_line 0 (D.P D.v D.last)
  rw [zero_add, D.B_zero, zero_add, ← D.P_v] at h4
  rw [h4, Matrix.smul_apply, smul_eq_mul]

include hΓ in
theorem Gm_v (i j : Fin n) : (D.h : ℂ) * eval (D.P D.v) (Γ i j) = ((D.d j - 1 : ℕ) : ℂ) * D.eta 0 i j := by
  have h1 := uu_v D i j
  have h2 : eval D.v (uu D i j) = eval D.v (del D) * eval (D.P D.v) (Γ i j) := by
    rw [hΓ, map_mul, NCL.eval_aeval]; rfl
  rw [B_v, h2] at h1
  exact aux1 h1 D.det_eta_ne.2 (del_v D)

/-- `r η + Γ` -/
noncomputable def Mr (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (r : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => C (r : ℂ) * D.etap i j + Γ i j

omit [Fintype (Refl W)] in
theorem Mr_app (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (r : ℕ) (i j : Fin n) : Mr D Γ r i j = C (r : ℂ) * D.etap i j + Γ i j := by
  rw [Mr, Matrix.of_apply]

omit [Fintype (Refl W)] in
theorem Mr_ev (z : Fin n → ℂ) (r : ℕ) (i j : Fin n) : (eval z).mapMatrix (Mr D Γ r) i j = (r : ℂ) * D.eta z i j + eval z (Γ i j) := by
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Mr_app, map_add, map_mul, eval_C]
  have h : eval z (D.etap i j) = D.eta z i j := congrFun (congrFun (D.ev_etap z) i) j
  rw [h]

include hΓ in
theorem Mr_free (r : ℕ) (i j : Fin n) : pderiv D.last (Mr D Γ r i j) = 0 := by
  rw [Mr_app, map_add, pderiv_C_mul, etap_free, Gm_free D hΓ, mul_zero, add_zero]

include hΓ in
theorem Mr_ne (r : ℕ) : eval (D.P D.v) (Mr D Γ r).det ≠ 0 := by
  have h1 : (eval (D.P D.v)).mapMatrix (Mr D Γ r) = D.eta 0 * diagonal (fun j => (r : ℂ) + ((D.d j - 1 : ℕ) : ℂ) / D.h) := by
    ext i j
    rw [mul_diagonal, Mr_ev]
    have h2 := Gm_v D hΓ i j
    have h3 : D.eta (D.P D.v) = D.eta 0 := by
      have := D.eta_line 0 (D.P D.v D.last)
      rwa [zero_add, ← D.P_v] at this
    rw [h3]
    exact aux4 (h_ne D) h2
  rw [RingHom.map_det, h1, det_mul, det_diagonal]
  refine mul_ne_zero D.det_eta_ne.1 (Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_)
  have h5 := congrArg (· * (D.h : ℂ)) h0
  simp only [add_mul, div_mul_cancel₀ _ (h_ne D), zero_mul] at h5
  have h6 : r * D.h + (D.d j - 1) = 0 := by exact_mod_cast h5
  have := D.d_ge j
  omega

include hΓ in
theorem Mr_det (r : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (Mr D Γ r).det = C c := by
  have h1 : ∀ z, (2 : ℂ) ^ (n * (D.h + 2)) * eval (D.sc 2 z) (Mr D Γ r).det = 2 ^ (2 * ∑ k, D.d k) * eval z (Mr D Γ r).det := fun z => by
    have h2 : (2 : ℂ) ^ (D.h + 2) • (eval (D.sc 2 z)).mapMatrix (Mr D Γ r) =
        diagonal (fun k => (2 : ℂ) ^ D.d k) * (eval z).mapMatrix (Mr D Γ r) * diagonal (fun k => (2 : ℂ) ^ D.d k) := by
      ext i j
      rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, Mr_ev, Mr_ev]
      have h3 := eta_wt D i j z
      have h4 := Gm_wt D hΓ i j z
      rw [pow_add (2 : ℂ) (D.d i)] at h3 h4
      exact aux2 h3 h4
    have h5 := congrArg det h2
    rw [det_smul, Fintype.card_fin, det_mul, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum, ← RingHom.map_det (eval (D.sc 2 z)) (Mr D Γ r), ← RingHom.map_det (eval z) (Mr D Γ r)] at h5
    rw [← pow_mul, mul_comm (D.h + 2)] at h5
    exact aux3 h5 (by rw [two_mul, pow_add])
  have h6 := wt_lemma D _ _ _ h1
  have h7 : ∀ m ∈ (Mr D Γ r).det.support, m = 0 := fun m hm => by
    have h8 := h6 m hm
    have h9 := D.d_sum
    rw [Fintype.card_fin] at h9
    have h10 : ∑ k, D.d k * m k = 0 := by omega
    ext k
    have h11 := Finset.sum_eq_zero_iff.mp h10 k (Finset.mem_univ k)
    have := D.d_ge k
    exact (mul_eq_zero.mp h11).resolve_left (by omega)
  have h12 : (Mr D Γ r).det = C ((Mr D Γ r).det.coeff 0) := by
    classical
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · by_contra h13
      exact hm (h7 m (mem_support_iff.mpr h13)).symm
  refine ⟨_, fun h0 => Mr_ne D hΓ r ?_, h12⟩
  rw [h12, h0, map_zero, map_zero]

end

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

theorem seq_aux {α : Type} (a0 : α) (R : α → α → Prop) (h : ∀ a, ∃ b, R a b) : ∃ a : ℕ → α, a 0 = a0 ∧ ∀ k, R (a k) (a (k + 1)) := by
  choose g hg using h
  exact ⟨fun k => Nat.rec a0 (fun _ q => g q) k, rfl, fun k => hg _⟩

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

noncomputable def Lam (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] (Fin n → MvPolynomial (Fin n) ℂ) where
  toFun a := fun i => ∑ j, (D.Bp i j * pderiv D.last (a j) + Γ i j * a j)
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, map_add, mul_add]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Derivation.map_smul, Finset.smul_sum, smul_add, mul_smul_comm]

omit [Fintype (Refl W)] in
theorem Lam_apply (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    Lam D Γ a i = ∑ j, (D.Bp i j * pderiv D.last (a j) + Γ i j * a j) := rfl

omit [Fintype (Refl W)] in
theorem Bp_last (i j : Fin n) : pderiv D.last (D.Bp i j) = D.etap i j := NCL.pext fun z =>
  (D.grad_last z i j).trans (congrFun (congrFun (D.ev_etap z) i) j).symm

noncomputable def B0 (i j : Fin n) : MvPolynomial (Fin n) ℂ := D.Bp i j - X D.last * D.etap i j

theorem B0_free (i j : Fin n) : pderiv D.last (B0 D i j) = 0 := by
  rw [B0, map_sub, Bp_last, Derivation.leibniz, pderiv_X_self, etap_free, smul_zero, zero_add, smul_eq_mul, mul_one, sub_self]

omit [Fintype (Refl W)] in
theorem free_mul {u v : MvPolynomial (Fin n) ℂ} (hu : pderiv D.last u = 0) (hv : pderiv D.last v = 0) : pderiv D.last (u * v) = 0 := by
  rw [Derivation.leibniz, hu, hv, smul_zero, smul_zero, add_zero]

variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))

include hΓ in
theorem solve (r : ℕ) (β : Fin n → MvPolynomial (Fin n) ℂ) (hβ : ∀ i, pderiv D.last (β i) = 0) :
    ∃ α : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (α i) = 0) ∧ Mr D Γ r *ᵥ α = β := by
  obtain ⟨c, hc, hdet⟩ := Mr_det D hΓ r
  have hM : Mr D Γ r *ᵥ ((C c⁻¹ : MvPolynomial (Fin n) ℂ) • ((Mr D Γ r).adjugate *ᵥ β)) = β := by
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, hdet, smul_mulVec, one_mulVec, smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
  refine ⟨_, ?_, hM⟩
  generalize (C c⁻¹ : MvPolynomial (Fin n) ℂ) • ((Mr D Γ r).adjugate *ᵥ β) = α at hM ⊢
  have h1 : Mr D Γ r *ᵥ (fun i => pderiv D.last (α i)) = 0 := by
    funext i
    have h2 := congrArg (pderiv D.last) (congrFun hM i)
    rw [hβ, mulVec, dotProduct, map_sum] at h2
    rw [mulVec, dotProduct, Pi.zero_apply, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Mr_free D hΓ, smul_zero, add_zero, smul_eq_mul]
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; exact C_ne_zero.mpr hc) h1
  exact fun i => congrFun h3 i

omit [Fintype (Refl W)] in
theorem Lam_succ (r : ℕ) (α : Fin n → MvPolynomial (Fin n) ℂ) (hα : ∀ i, pderiv D.last (α i) = 0) (i : Fin n) :
    Lam D Γ (fun j => X D.last ^ (r + 1) * α j) i =
      X D.last ^ (r + 1) * (Mr D Γ (r + 1) *ᵥ α) i + X D.last ^ r * ∑ j, C ((r + 1 : ℕ) : ℂ) * (B0 D i j * α j) := by
  rw [Lam_apply, mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : pderiv D.last (X D.last ^ (r + 1) * α j) = C ((r + 1 : ℕ) : ℂ) * X D.last ^ r * α j := by
    rw [Derivation.leibniz, hα, smul_zero, zero_add, Derivation.leibniz_pow, pderiv_X_self, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_one, map_natCast]
    ring
  have h2 : D.Bp i j = B0 D i j + X D.last * D.etap i j := by rw [B0]; ring
  have h3 : Mr D Γ (r + 1) i j = C ((r + 1 : ℕ) : ℂ) * D.etap i j + Γ i j := Mr_app D Γ (r + 1) i j
  rw [h1, h2, h3]
  ring

omit [Fintype (Refl W)] in
theorem Lam_zero (α : Fin n → MvPolynomial (Fin n) ℂ) (hα : ∀ i, pderiv D.last (α i) = 0) (i : Fin n) :
    Lam D Γ α i = (Mr D Γ 0 *ᵥ α) i := by
  rw [Lam_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : Mr D Γ 0 i j = C ((0 : ℕ) : ℂ) * D.etap i j + Γ i j := Mr_app D Γ 0 i j
  rw [hα, h3, mul_zero, zero_add, Nat.cast_zero, map_zero, zero_mul, zero_add]

include hΓ in
theorem Lam_pow (r : ℕ) : ∀ β : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (β i) = 0) →
    ∃ a, Lam D Γ a = fun i => X D.last ^ r * β i := by
  induction r with
  | zero =>
    intro β hβ
    obtain ⟨α, hα, hM⟩ := solve D hΓ 0 β hβ
    refine ⟨α, funext fun i => ?_⟩
    rw [Lam_zero D α hα, hM, pow_zero, one_mul]
  | succ r ih =>
    intro β hβ
    obtain ⟨α, hα, hM⟩ := solve D hΓ (r + 1) β hβ
    obtain ⟨a', ha'⟩ := ih (fun i => ∑ j, C ((r + 1 : ℕ) : ℂ) * (B0 D i j * α j)) fun i => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => free_mul D pderiv_C (free_mul D (B0_free D i j) (hα j))
    refine ⟨(fun j => X D.last ^ (r + 1) * α j) - a', funext fun i => ?_⟩
    rw [map_sub, Pi.sub_apply, Lam_succ D r α hα, ha', hM, add_sub_cancel_right]

include hΓ in
theorem Lam_surj : Function.Surjective (Lam D Γ) := by
  rw [← LinearMap.range_eq_top]
  have h1 : ∀ i q, (Pi.single i q : Fin n → MvPolynomial (Fin n) ℂ) ∈ LinearMap.range (Lam D Γ) := by
    intro i q
    refine MvPolynomial.induction_on' q (fun m c => ?_) fun p q hp hq => ?_
    · obtain ⟨a, ha⟩ := Lam_pow D hΓ (m D.last) (Pi.single i (monomial (m.erase D.last) c)) (fun k => by
        by_cases hk : k = i
        · subst hk; rw [Pi.single_eq_same, pderiv_monomial, Finsupp.erase_same, Nat.cast_zero, mul_zero, monomial_zero]
        · rw [Pi.single_eq_of_ne hk, map_zero])
      refine ⟨a, ha.trans (funext fun k => ?_)⟩
      by_cases hk : k = i
      · subst hk; rw [Pi.single_eq_same, Pi.single_eq_same, X_pow_eq_monomial, monomial_mul, one_mul, Finsupp.single_add_erase]
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, mul_zero]
    · rw [Pi.single_add]; exact Submodule.add_mem _ hp hq
  rw [eq_top_iff]; intro a _
  rw [← Finset.univ_sum_single a]
  exact Submodule.sum_mem _ fun i _ => h1 i _

include hΓ in
theorem exists_seq : ∃ a : ℕ → Fin n → MvPolynomial (Fin n) ℂ, a 0 = Pi.single D.one 1 ∧ ∀ k i, Lam D Γ (a (k + 1)) i = ∑ j, D.Bp i j * a k j := by
  refine seq_aux (Pi.single D.one 1) (fun a b => ∀ i, Lam D Γ b i = ∑ j, D.Bp i j * a j) fun a => ?_
  obtain ⟨b, hb⟩ := Lam_surj D hΓ (fun i => ∑ j, D.Bp i j * a j)
  exact ⟨b, fun i => congrFun hb i⟩

theorem det_ne : (Jac D.p).det ≠ 0 := del_ne D

attribute [local irreducible] del Xv Xi

theorem uu_def (i j : Fin n) : uu D i j = ∑ s, pderiv s (D.p i) * Xi D (pderiv s (D.p j)) := by rw [uu]

noncomputable def FF (a : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin n) : MvPolynomial (Fin n) ℂ := ∑ j, aeval D.p (a j) * pderiv s (D.p j)

include hΓ in
theorem Xi_FF {a a' : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ i, Lam D Γ a' i = ∑ j, D.Bp i j * a j) (s : Fin n) :
    Xi D (FF D a' s) = del D * FF D a s := by
  have hB : ∀ i j, aeval D.p (D.Bp i j) = ∑ s, pderiv s (D.p i) * pderiv s (D.p j) := fun i j => (D.exists_Bp.choose_spec i j).symm
  have h1 : ∀ s, Xi D (FF D a' s) = ∑ j, (aeval D.p (a' j) * Xi D (pderiv s (D.p j)) + pderiv s (D.p j) * (del D * aeval D.p (pderiv D.last (a' j)))) := fun s => by
    rw [FF, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 := Derivation.leibniz (Xi D) (aeval D.p (a' j)) (pderiv s (D.p j))
    rw [Xi_aeval, smul_eq_mul, smul_eq_mul] at h5
    exact h5
  have T0 : ∀ i j, ∑ s, pderiv s (D.p i) * (aeval D.p (a' j) * Xi D (pderiv s (D.p j)) + pderiv s (D.p j) * (del D * aeval D.p (pderiv D.last (a' j)))) =
      del D * aeval D.p (D.Bp i j * pderiv D.last (a' j) + Γ i j * a' j) := fun i j => by
    have h6 : ∑ s, pderiv s (D.p i) * (aeval D.p (a' j) * Xi D (pderiv s (D.p j)) + pderiv s (D.p j) * (del D * aeval D.p (pderiv D.last (a' j)))) =
        aeval D.p (a' j) * uu D i j + (del D * aeval D.p (pderiv D.last (a' j))) * aeval D.p (D.Bp i j) := by
      rw [uu_def, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      generalize pderiv s (D.p i) = b1
      generalize pderiv s (D.p j) = b2
      generalize Xi D b2 = b3
      generalize del D * aeval D.p (pderiv D.last (a' j)) = b4
      generalize aeval D.p (a' j) = b5
      ring
    rw [h6, hΓ, map_add, map_mul, map_mul]
    generalize del D = b1
    generalize aeval D.p (Γ i j) = b2
    generalize aeval D.p (a' j) = b3
    generalize aeval D.p (D.Bp i j) = b4
    generalize aeval D.p (pderiv D.last (a' j)) = b5
    ring
  have T1 : ∀ i, ∑ s, pderiv s (D.p i) * Xi D (FF D a' s) = del D * aeval D.p (Lam D Γ a' i) := fun i => by
    rw [Lam_apply, map_sum, Finset.mul_sum, ← Finset.sum_congr rfl fun j _ => T0 i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h1, Finset.mul_sum]
  have T2 : ∀ i, ∑ s, pderiv s (D.p i) * FF D a s = aeval D.p (∑ j, D.Bp i j * a j) := fun i => by
    simp only [FF, Finset.mul_sum]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hB, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : Jac D.p *ᵥ (fun s => Xi D (FF D a' s) - del D * FF D a s) = 0 := by
    funext i
    rw [mulVec, dotProduct, Pi.zero_apply]
    have h3 : ∀ s, Jac D.p i s * (Xi D (FF D a' s) - del D * FF D a s) = pderiv s (D.p i) * Xi D (FF D a' s) - del D * (pderiv s (D.p i) * FF D a s) := fun s => by
      have h7 : Jac D.p i s = pderiv s (D.p i) := rfl
      rw [h7, mul_sub, mul_left_comm]
    simp only [h3, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, T1, T2, h, sub_self]
  have h4 := Matrix.eq_zero_of_mulVec_eq_zero (det_ne D) h2
  exact sub_eq_zero.mp (congrFun h4 s)

omit [Fintype (Refl W)] in
theorem FF_act (a : Fin n → MvPolynomial (Fin n) ℂ) (w : W) (x : Fin n → ℂ) (s : Fin n) :
    eval (D.act w x) (FF D a s) = ∑ r, D.R w s r * eval x (FF D a r) := by
  have h1 : ∀ j, eval (D.act w x) (pderiv s (D.p j)) = ∑ r, D.R w s r * eval x (pderiv r (D.p j)) := fun j => by
    refine (congrFun (D.grad_inv (D.p j) w (fun x => D.inv w x j) x) s).trans ?_
    rw [D.act_apply]; rfl
  have h2 : (fun i => eval (D.act w x) (D.p i)) = fun i => eval x (D.p i) := D.P_act w x
  simp only [FF, map_sum, map_mul, NCL.eval_aeval, h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring

theorem FF_zero (s : Fin n) : FF D (Pi.single D.one 1) s = X s := by
  rw [FF, Finset.sum_eq_single D.one]
  · rw [Pi.single_eq_same, map_one, one_mul]
    exact NCL.pext fun x => by rw [eval_X]; exact congrFun (D.grad_one x) s
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem comp_shift (Ψ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) (a b : ℕ)
    (hΨ : ∀ m q, q.IsHomogeneous m → Ψ q = 0 ∨ ∃ m', m' + a = m + b ∧ (Ψ q).IsHomogeneous m') {m m' : ℕ} (h : m' + a = m + b)
    (q : MvPolynomial (Fin n) ℂ) : homogeneousComponent m' (Ψ q) = Ψ (homogeneousComponent m q) := by
  have h1 : ∀ k, homogeneousComponent m' (Ψ (homogeneousComponent k q)) = if k = m then Ψ (homogeneousComponent m q) else 0 := fun k => by
    rcases hΨ k _ (homogeneousComponent_isHomogeneous k q) with h0 | ⟨m'', h2, h3⟩
    · rw [h0, map_zero]; split_ifs with hk
      · rw [← hk, h0]
      · rfl
    · rw [homogeneousComponent_of_mem h3]
      by_cases hk : k = m
      · rw [if_pos hk, if_pos (by omega), hk]
      · rw [if_neg hk, if_neg (by omega)]
  conv_lhs => rw [← sum_homogeneousComponent q, map_sum, map_sum]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h2
  · rfl
  · rw [homogeneousComponent_eq_zero m q (by omega), map_zero]

end

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

theorem dot_refl {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hb : IsReflIn b g) (u : Fin n → ℂ) :
    NCL.cr b.ofLp ⬝ᵥ (NCL.cmat g *ᵥ u) = -(NCL.cr b.ofLp ⬝ᵥ u) := by
  rw [NCL.creflG hb, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (cr_ne hb.1)]; ring

theorem eval_pair (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval x (pair b f) = NCL.cr b.ofLp ⬝ᵥ fun i => eval x (f i) := by
  rw [pair, map_sum, dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]; rfl

theorem fam {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (hb : IsReflIn b g) :
    ∃ (β : Refl W → NCL.EV n) (s0 : Refl W), (∀ s, IsReflIn (β s) s.1) ∧ β s0 = b := by
  classical
  have hex : ∀ s : Refl W, ∃ b, IsReflIn b s.1 := fun s => s.2.2
  choose β hβ using hex
  refine ⟨Function.update β ⟨g, hg, b, hb⟩ b, ⟨g, hg, b, hb⟩, fun s => ?_, Function.update_self _ _ _⟩
  by_cases hs : s = ⟨g, hg, b, hb⟩
  · rw [hs, Function.update_self]; exact hb
  · rw [Function.update_of_ne hs]; exact hβ s

theorem sub_hom (A : Matrix (Fin n) (Fin n) ℂ) {q : MvPolynomial (Fin n) ℂ} {m : ℕ} (h : q.IsHomogeneous m) : (NCL.sub A q).IsHomogeneous m :=
  NCL.hom_of_eval fun x => by rw [NCL.eval_sub, NCL.eval_sub, mulVec_smul, NCL.Dat.hom_eval h]

theorem sub_comp (A : Matrix (Fin n) (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    homogeneousComponent m (NCL.sub A q) = NCL.sub A (homogeneousComponent m q) :=
  comp_shift (aeval (fun i => ∑ j, C (A i j) * X j) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toLinearMap 0 0
    (fun m _ hq => Or.inr ⟨m, rfl, sub_hom A hq⟩) rfl q

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

attribute [local irreducible] del Xv Xi

theorem Xi_comp {m m' : ℕ} (h : m' + D.h = m + Nd D) (q : MvPolynomial (Fin n) ℂ) :
    homogeneousComponent m' (Xi D q) = Xi D (homogeneousComponent m q) :=
  comp_shift (Xi D).toLinearMap D.h (Nd D) (fun m q hq => by
    cases m with
    | zero =>
      left
      have h1 : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq.totalDegree_le)
      have h2 : Xi D q = 0 := by rw [h1, derivation_C]
      exact h2
    | succ m => exact Or.inr ⟨Nx D + m, by have := Nx_eq D; omega, Xi_hom D hq⟩) h q

theorem del_comp (m : ℕ) (q : MvPolynomial (Fin n) ℂ) : homogeneousComponent (m + Nd D) (del D * q) = del D * homogeneousComponent m q :=
  comp_shift (LinearMap.mulLeft ℂ (del D)) 0 (Nd D) (fun m q hq => Or.inr ⟨m + Nd D, rfl, by
    have := (del_hom D).mul hq
    rw [add_comm] at this; exact this⟩) rfl q

theorem lift_dvd {v u : MvPolynomial (Fin n) ℂ} (hv : Prime v) (hX : ¬ v ∣ Xi D v) (h0 : v ∣ u) {M : ℕ} (hM : v ^ M ∣ Xi D u) :
    ∀ m, m ≤ M → v ^ (m + 1) ∣ u := by
  intro m
  induction m with
  | zero => intro _; simpa using h0
  | succ m ih =>
    intro hm
    obtain ⟨q, hq⟩ := ih (by omega)
    have h1 : Xi D (v ^ (m + 1) * q) = v ^ m * (v * Xi D q + ((m + 1 : ℕ) : MvPolynomial (Fin n) ℂ) * (q * Xi D v)) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      generalize Xi D q = b1
      generalize Xi D v = b2
      ring
    have h2 : v ^ m * v ∣ v ^ m * (v * Xi D q + ((m + 1 : ℕ) : MvPolynomial (Fin n) ℂ) * (q * Xi D v)) := by
      rw [← pow_succ, ← h1, ← hq]; exact (pow_dvd_pow v hm).trans hM
    have h3 := (mul_dvd_mul_iff_left (pow_ne_zero m hv.ne_zero)).mp h2
    have h4 := (dvd_add_right (Dvd.intro _ rfl)).mp h3
    have h5 : ¬ v ∣ ((m + 1 : ℕ) : MvPolynomial (Fin n) ℂ) := fun h => by
      have h6 : IsUnit (((m + 1 : ℕ) : MvPolynomial (Fin n) ℂ)) := by
        rw [← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ)]
        exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).map C
      exact hv.not_unit (isUnit_of_dvd_unit h h6)
    have h6 := (hv.dvd_or_dvd ((hv.dvd_or_dvd h4).resolve_left h5)).resolve_right hX
    rw [hq, pow_succ v (m + 1)]
    exact mul_dvd_mul_left _ h6

theorem Xi_pair (b : NCL.EV n) {f f' : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ i, Xi D (f' i) = del D * f i) : Xi D (pair b f') = del D * pair b f := by
  rw [pair, pair, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, h, smul_eq_mul, mul_left_comm]

omit [Fintype W] [Fintype (Refl W)] in
theorem evJ_app (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (a b : Fin n) : evJ f x a b = eval x (pderiv b (f a)) := rfl

theorem aux5 {c0 d J S1 J' m f dd Ξ : ℂ} (h1 : Ξ + S1 = d * J + f * dd) (h2 : c0 * Ξ = d * (m * J')) :
    c0 * d * J = c0 * S1 + J' * (d * m) - (c0 * f) * dd := by linear_combination (-c0) * h1 + h2

theorem jac_step {k : ℕ} {f f' : Fin n → MvPolynomial (Fin n) ℂ} (hf' : ∀ i, (f' i).IsHomogeneous ((k + 1) * D.h + 1))
    (h : ∀ i, Xi D (f' i) = del D * f i) (h0 : (evJ f D.v).det ≠ 0) : (evJ f' D.v).det ≠ 0 := by
  classical
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (D.h : ℂ) * D.P D.v D.last := ⟨_, rfl⟩
  have hc00 : c0 ≠ 0 := by rw [hc0]; exact mul_ne_zero (h_ne D) D.det_eta_ne.2
  have X1 : ∀ {q : MvPolynomial (Fin n) ℂ} {m : ℕ}, q.IsHomogeneous m → c0 * eval D.v (Xi D q) = eval D.v (del D) * (m * eval D.v q) := fun hq => by
    rw [hc0]; exact Xi_v D hq
  have hd0 := del_v D
  have e1 : ∀ i t, eval D.v (Xi D (pderiv t (f' i))) + ∑ r, eval D.v (pderiv r (f' i)) * eval D.v (pderiv t (Xv D r)) =
      eval D.v (del D) * eval D.v (pderiv t (f i)) + eval D.v (f i) * eval D.v (pderiv t (del D)) := fun i t => by
    have h2 : pderiv t (Xi D (f' i)) = Xi D (pderiv t (f' i)) + ∑ r, pderiv r (f' i) * pderiv t (Xv D r) := by
      rw [Xi_apply, Xi_apply, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_comm t r]
    have h3 : pderiv t (Xi D (f' i)) = del D * pderiv t (f i) + f i * pderiv t (del D) := by
      rw [h i, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h4 := congrArg (eval D.v) (h2.symm.trans h3)
    rw [map_add, map_add, map_sum, map_mul, map_mul] at h4
    simp only [map_mul] at h4
    exact h4
  have e2 : ∀ i t, c0 * eval D.v (Xi D (pderiv t (f' i))) = eval D.v (del D) * ((((k + 1) * D.h : ℕ) : ℂ) * eval D.v (pderiv t (f' i))) := fun i t =>
    X1 (by simpa using (hf' i).pderiv (i := t))
  have e3 : ∀ i, c0 * eval D.v (f i) = ∑ r, D.v r * eval D.v (pderiv r (f' i)) := fun i => by
    have h1 := X1 (hf' i)
    rw [h i, map_mul] at h1
    have h2 : c0 * eval D.v (f i) = (((k + 1) * D.h + 1 : ℕ) : ℂ) * eval D.v (f' i) := by
      refine mul_left_cancel₀ hd0 ?_
      rw [← h1, mul_left_comm]
    rw [h2, ← NCL.Dat.euler_eval (hf' i)]; rfl
  generalize eval D.v (del D) = d at *
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r t =>
    c0 * eval D.v (pderiv t (Xv D r)) + (if r = t then d * (((k + 1) * D.h : ℕ) : ℂ) else 0) - D.v r * eval D.v (pderiv t (del D))
  have hA : ∀ r t, A r t = c0 * eval D.v (pderiv t (Xv D r)) + (if r = t then d * (((k + 1) * D.h : ℕ) : ℂ) else 0) - D.v r * eval D.v (pderiv t (del D)) := fun r t => rfl
  have e4 : (c0 * d) • evJ f D.v = evJ f' D.v * A := by
    ext i t
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, evJ_app]
    simp only [evJ_app, hA, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have s1 : ∑ r, eval D.v (pderiv r (f' i)) * (c0 * eval D.v (pderiv t (Xv D r))) = c0 * ∑ r, eval D.v (pderiv r (f' i)) * eval D.v (pderiv t (Xv D r)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
    have s2 : ∑ r, eval D.v (pderiv r (f' i)) * (D.v r * eval D.v (pderiv t (del D))) = (∑ r, D.v r * eval D.v (pderiv r (f' i))) * eval D.v (pderiv t (del D)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, mul_comm (eval D.v (pderiv r (f' i)))]
    rw [s1, s2, ← e3 i]
    exact aux5 (e1 i t) (e2 i t)
  intro hd
  have h5 := congrArg det e4
  rw [det_mul, hd, zero_mul, det_smul, Fintype.card_fin] at h5
  exact (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hc00 hd0)) h0) h5

theorem jac_zero {f : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ s, f s = X s) (x : Fin n → ℂ) : (evJ f x).det ≠ 0 := by
  classical
  have h1 : evJ f x = 1 := by
    ext a b
    rw [evJ_app, h, pderiv_X, Matrix.one_apply, Pi.single_apply]
    split_ifs with h2
    · rw [map_one]
    · rw [map_zero]
  rw [h1, det_one]; exact one_ne_zero

variable (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W)

include hβ hρ in
theorem card_refl (hβ1 : ∀ s, ‖β s‖ = 1) : Fintype.card (Refl W) = Nd D := by
  obtain ⟨c, -, h⟩ := del_eq β hβ D hρ hβ1
  have h1 : (C c * ∏ s, lf (β s)).IsHomogeneous (0 + ∑ s : Refl W, 1) := (isHomogeneous_C _ c).mul (IsHomogeneous.prod _ _ _ fun s _ => lf_hom (β s))
  rw [← h] at h1
  rw [(del_hom D).inj_right h1 (del_ne D)]; simp

include hβ in
theorem detF_aux {k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hcard : Fintype.card (Refl W) = Nd D) (hf : Flat W D.h k f)
    (h0 : (evJ f D.v).det ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ (Jac f).det = C c * ∏ s, lf (β s) ^ (2 * k) := by
  have h1 : ∏ s, lf (β s) ^ (2 * k) ∣ (Jac f).det := Fintype.prod_dvd_of_isRelPrime (pw_rel β hβ (2 * k)) fun s => by
    obtain ⟨i0, hi0⟩ := exists_ne (hβ s).1
    exact dvd_det_of_comb _ (fun r => C (((β s).ofLp r : ℝ) : ℂ)) i0 ((isUnit_iff_ne_zero.mpr (by exact_mod_cast hi0)).map C) _ fun j => row_dvd hf s.2.1 (hβ s) j
  obtain ⟨q, hq⟩ := h1
  have hP0 : ∏ s, lf (β s) ^ (2 * k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (lf_irr (hβ s).1).ne_zero
  have h2 := det_dbl (Jac f) (2 ^ (k * D.h)) (fun a b => jac_dbl hf a b)
  have h3 : dbl (∏ s, lf (β s) ^ (2 * k)) = C ((2 : ℂ) ^ (2 * k * Nd D)) * ∏ s, lf (β s) ^ (2 * k) := by
    refine dbl_hom ?_
    have h7 := IsHomogeneous.prod Finset.univ (fun s => lf (β s) ^ (2 * k)) (fun _ => 1 * (2 * k)) fun s _ => (lf_hom (β s)).pow (2 * k)
    have e : ∑ s : Refl W, 1 * (2 * k) = 2 * k * Nd D := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]; ring
    rwa [e] at h7
  have h4 : ((2 : ℂ) ^ (k * D.h)) ^ n = 2 ^ (2 * k * Nd D) := by
    rw [← pow_mul]; congr 1
    calc k * D.h * n = k * (n * D.h) := by ring
      _ = k * (2 * Nd D) := by rw [Nd_two]
      _ = _ := by ring
  have h5 : dbl q = q := by
    rw [hq, map_mul, h3, h4] at h2
    refine mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero (2 * k * Nd D) (two_ne_zero (α := ℂ)))) hP0) ?_
    rw [h2]; exact (mul_assoc _ _ _).symm
  have h6 : q = C (q.coeff 0) := by
    have h1 : q.IsHomogeneous 0 := NCL.hom_of_eval fun x => by rw [← eval_dbl, h5, pow_zero, one_mul]
    exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h1.totalDegree_le)
  refine ⟨q.coeff 0, fun h => h0 ?_, by rw [hq, ← h6, mul_comm]⟩
  rw [det_evJ, hq, h6, h, map_zero, mul_zero, map_zero]

include hρ in
theorem exists_flat (k : ℕ) : ∃ f, Flat W D.h k f ∧ DetF W k f := by
  classical
  have hex : ∀ s : Refl W, ∃ b : NCL.EV n, IsReflIn b s.1 ∧ ‖b‖ = 1 := fun s => by
    obtain ⟨b, hb⟩ := s.2.2
    have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb.1
    refine ⟨(‖b‖)⁻¹ • b, ⟨smul_ne_zero (inv_ne_zero hb0) hb.1, fun x => ?_⟩, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0]⟩
    have hbb : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.mpr hb.1
    rw [hb.2, inner_smul_left, inner_smul_left, inner_smul_right, smul_smul]
    congr 2
    simp only [conj_trivial]
    field_simp
  choose β1 hβ1 hn1 using hex
  choose G hG using exists_Gm D β1 hβ1 hρ hn1
  obtain ⟨a, a0, ha⟩ := exists_seq D (Γ := Matrix.of G) hG
  let f : ℕ → Fin n → MvPolynomial (Fin n) ℂ := fun k s => homogeneousComponent (k * D.h + 1) (FF D (a k) s)
  have f0 : ∀ s, f 0 s = X s := fun s => by
    change homogeneousComponent (0 * D.h + 1) (FF D (a 0) s) = X s
    rw [a0, FF_zero, homogeneousComponent_of_mem (isHomogeneous_X ℂ s), if_pos (by rw [zero_mul])]
  have fh : ∀ k s, (f k s).IsHomogeneous (k * D.h + 1) := fun k s => homogeneousComponent_isHomogeneous _ _
  have fX : ∀ k s, Xi D (f (k + 1) s) = del D * f k s := fun k s => by
    have h1 := Xi_FF D (Γ := Matrix.of G) hG (ha k) s
    have h2 := Xi_comp D (m := (k + 1) * D.h + 1) (m' := k * D.h + 1 + Nd D) (by ring) (FF D (a (k + 1)) s)
    rw [h1, del_comp] at h2
    exact h2.symm
  have fe : ∀ k, ∀ g ∈ W, ∀ x : Fin n → ℂ, (fun i => eval (NCL.cmat g *ᵥ x) (f k i)) = NCL.cmat g *ᵥ fun i => eval x (f k i) := fun k g hg x => by
    funext s
    have h1 : NCL.sub (D.R ⟨g, hg⟩) (FF D (a k) s) = ∑ r, C (D.R ⟨g, hg⟩ s r) * FF D (a k) r := NCL.pext fun y => by
      rw [NCL.eval_sub, map_sum, ← D.act_apply, FF_act]
      exact Finset.sum_congr rfl fun r _ => by rw [map_mul, eval_C]
    have h2 := congrArg (homogeneousComponent (k * D.h + 1)) h1
    rw [sub_comp, map_sum] at h2
    simp only [homogeneousComponent_C_mul] at h2
    have h3 := congrArg (eval x) h2
    rw [NCL.eval_sub, map_sum, R_eq D hρ] at h3
    refine h3.trans ?_
    rw [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, eval_C]
  have fd : ∀ k, ∀ b : NCL.EV n, ∀ g ∈ W, IsReflIn b g → lf b ^ (2 * k + 1) ∣ pair b (f k) := by
    intro k b g hg hb
    obtain ⟨β, s0, hβ, rfl⟩ := fam hg hb
    induction k with
    | zero =>
      have : pair (β s0) (f 0) = lf (β s0) := by rw [pair, lf]; exact Finset.sum_congr rfl fun i _ => by rw [f0]
      rw [this, mul_zero, zero_add, pow_one]
    | succ k ih =>
      have h1 : lf (β s0) ∣ pair (β s0) (f (k + 1)) := alt_dvd hb fun x => by
        rw [eval_pair, eval_pair, fe (k + 1) g hg x, dot_refl hb]
      have h2 : lf (β s0) ^ (2 * k + 1 + 1) ∣ Xi D (pair (β s0) (f (k + 1))) := by
        rw [Xi_pair D (β s0) (fX k), mul_comm (del D), pow_succ]
        exact mul_dvd_mul ih (lf_dvd_del β hβ D hρ s0)
      have h3 := lift_dvd D (lf_irr (hβ s0).1).prime (not_dvd_Xi β hβ D hρ s0) h1 h2 _ le_rfl
      have h4 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
      rw [h4]; exact h3
  have fj : ∀ k, (evJ (f k) D.v).det ≠ 0 := fun k => by
    induction k with
    | zero => exact jac_zero f0 _
    | succ k ih => exact jac_step D (fh (k + 1)) (fX k) ih
  have hflat : Flat W D.h k (f k) := ⟨fh k, fe k, fd k⟩
  refine ⟨f k, hflat, ?_⟩
  intro inst β hβ
  exact detF_aux D β hβ (card_refl D β1 hβ1 hρ hn1) hflat (fj k)

end

end FLATMAP

end

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

variable {n : ℕ}

noncomputable def cjm : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ := MvPolynomial.map (starRingEnd ℂ)

theorem cjm_C (c : ℂ) : cjm (C c : MvPolynomial (Fin n) ℂ) = C (starRingEnd ℂ c) := MvPolynomial.map_C _ _

theorem cjm_X (i : Fin n) : cjm (X i : MvPolynomial (Fin n) ℂ) = X i := MvPolynomial.map_X _ _

theorem eval_cjm (q : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval (fun i => starRingEnd ℂ (x i)) (cjm q) = starRingEnd ℂ (eval x q) := by
  have h : (eval (fun i => starRingEnd ℂ (x i))).comp (cjm (n := n)) = (starRingEnd ℂ).comp (eval x) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, cjm_C, eval_C, eval_C]
    · rw [RingHom.comp_apply, RingHom.comp_apply, cjm_X, eval_X, eval_X]
  exact RingHom.congr_fun h q

theorem eval_cjm' (q : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    eval y (cjm q) = starRingEnd ℂ (eval (fun i => starRingEnd ℂ (y i)) q) := by
  rw [← eval_cjm]; simp only [Complex.conj_conj]

theorem cjm_cjm (q : MvPolynomial (Fin n) ℂ) : cjm (cjm q) = q := NCL.pext fun y => by
  rw [eval_cjm', eval_cjm']; simp only [Complex.conj_conj]

theorem cjm_lf (b : NCL.EV n) : cjm (lf b) = lf b := by
  rw [lf, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, cjm_C, Complex.conj_ofReal, cjm_X]

theorem cjm_pair (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) : cjm (pair b f) = pair b (fun i => cjm (f i)) := by
  rw [pair, pair, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, cjm_C, Complex.conj_ofReal]

theorem conj_cmat (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (x : Fin n → ℂ) :
    (fun i => starRingEnd ℂ ((NCL.cmat g *ᵥ x) i)) = NCL.cmat g *ᵥ fun i => starRingEnd ℂ (x i) := by
  funext i
  rw [mulVec, dotProduct, map_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : starRingEnd ℂ (NCL.cmat g i j) = NCL.cmat g i j := Complex.conj_ofReal _
  rw [map_mul, h]

theorem flat_cjm {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) :
    Flat W h k (fun i => cjm (f i)) where
  hom i := (hf.hom i).map _
  equ g hg x := by
    have h1 := hf.equ g hg (fun i => starRingEnd ℂ (x i))
    have h3 := congrArg (fun u : Fin n → ℂ => fun i => starRingEnd ℂ (u i)) h1
    simp only [eval_cjm']
    rw [conj_cmat]
    exact h3.trans (conj_cmat g _)
  dvd b g hg hb := by
    have h1 := map_dvd (cjm (n := n)) (hf.dvd b g hg hb)
    rwa [map_pow, cjm_lf, cjm_pair] at h1

theorem flat_smul {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : Flat W h k f) (e : ℂ) :
    Flat W h k (fun i => C e * f i) where
  hom i := by simpa using (isHomogeneous_C (Fin n) e).mul (hf.hom i)
  equ g hg x := by
    have h1 := hf.equ g hg x
    have h3 : (fun i => eval x (C e * f i)) = e • fun i => eval x (f i) := funext fun i => by rw [map_mul, eval_C]; rfl
    have h4 : (fun i => eval (NCL.cmat g *ᵥ x) (C e * f i)) = e • fun i => eval (NCL.cmat g *ᵥ x) (f i) := funext fun i => by rw [map_mul, eval_C]; rfl
    rw [h3, h4, h1, mulVec_smul]
  dvd b g hg hb := by
    have h1 : pair b (fun i => C e * f i) = C e * pair b f := by
      rw [pair, pair, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [h1]; exact (hf.dvd b g hg hb).mul_left _

theorem detF_smul {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hd : DetF W k f) {e : ℂ} (he : e ≠ 0) :
    DetF W k (fun i => C e * f i) := by
  intro inst β hβ
  obtain ⟨c, hc, h⟩ := hd β hβ
  have h1 : Jac (fun i => C e * f i) = (C e : MvPolynomial (Fin n) ℂ) • Jac f := by
    ext1 i j; rw [Matrix.smul_apply, smul_eq_mul]; exact pderiv_C_mul
  refine ⟨e ^ n * c, mul_ne_zero (pow_ne_zero _ he) hc, ?_⟩
  rw [h1, det_smul, Fintype.card_fin, h, map_mul, map_pow, mul_assoc]

/-- FLATGEN (2) -/
theorem flatgen (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : W) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (k : ℕ) :
    ∃ f : Fin n → MvPolynomial (Fin n) ℂ, Flat W (orderOf c) k f ∧ DetF W k f ∧ RealOn f ∧
      ∀ f' : Fin n → MvPolynomial (Fin n) ℂ, Flat W (orderOf c) k f' → ∃ t : ℂ, ∀ i, f' i = C t * f i := by
  classical
  haveI := hW.fin
  letI := Fintype.ofFinite W
  haveI := finRefl hW
  obtain ⟨instR⟩ := nonempty_fintype (Refl W)
  obtain ⟨D, hD1, hρ⟩ := NCL.exists_dat NCL.chevalleyThm NCL.coxeterThm W c (fun y g hg h => NCL.steinbergW hW hc y g hg h) hW hc
  have hh : D.h = orderOf c := by rw [← D.c_ord, hD1]
  have hr : ∃ (b : NCL.EV n) (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n), g ∈ W ∧ IsReflIn b g := by
    obtain ⟨α, s, -, h2, -⟩ := hc
    haveI := hW.nontriv
    have h0 : 0 < finrank ℝ (NCL.EV n) := finrank_pos
    exact ⟨α ⟨0, h0⟩, (s ⟨0, h0⟩).1, (s ⟨0, h0⟩).2, h2 ⟨0, h0⟩⟩
  obtain ⟨f, hf, hd⟩ := exists_flat D hρ k
  rw [hh] at hf
  have hne : ∃ i, f i ≠ 0 := by
    by_contra hc'
    push Not at hc'
    have hex : ∀ s : Refl W, ∃ b, IsReflIn b s.1 := fun s => s.2.2
    choose β hβ using hex
    obtain ⟨c1, hc1, h1⟩ := hd β hβ
    have h2 : Jac f = 0 := by ext1 i j; change pderiv j (f i) = 0; rw [hc' i, map_zero]
    haveI : Nonempty (Fin n) := ⟨D.last⟩
    rw [h2, det_zero] at h1
    exact mul_ne_zero (C_ne_zero.mpr hc1) (Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (lf_irr (hβ s).1).ne_zero) h1.symm
  obtain ⟨t, ht⟩ := uniq hW hf hd (flat_cjm hf) hr
  obtain ⟨i0, hi0⟩ := hne
  have ht1 : starRingEnd ℂ t * t = 1 := by
    have h1 := cjm_cjm (f i0)
    rw [ht, map_mul, cjm_C, ht, ← mul_assoc, ← C_mul] at h1
    have h2 : (C (starRingEnd ℂ t * t) - 1) * f i0 = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    have h3 := (mul_eq_zero.mp h2).resolve_right hi0
    have h4 : (C (starRingEnd ℂ t * t) : MvPolynomial (Fin n) ℂ) = C 1 := by rw [C_1]; exact sub_eq_zero.mp h3
    exact C_injective _ _ h4
  obtain ⟨e, he, het⟩ : ∃ e : ℂ, e ≠ 0 ∧ starRingEnd ℂ e * t = e := by
    by_cases h1 : t = -1
    · exact ⟨Complex.I, Complex.I_ne_zero, by rw [h1, Complex.conj_I]; ring⟩
    · refine ⟨1 + t, fun h2 => h1 (by linear_combination h2), ?_⟩
      rw [map_add, map_one, add_mul, ht1, one_mul, add_comm]
  have hf1 := flat_smul hf e
  have hd1 : DetF W k (fun i => C e * f i) := detF_smul hd he
  refine ⟨fun i => C e * f i, hf1, @hd1, fun x i => ?_, fun f' hf' => uniq hW hf1 @hd1 hf' hr⟩
  have h1 : cjm (C e * f i) = C e * f i := by rw [map_mul, cjm_C, ht, ← mul_assoc, ← C_mul, het]
  have h2 := eval_cjm (C e * f i) (fun j => ((x j : ℝ) : ℂ))
  rw [h1] at h2
  simp only [Complex.conj_ofReal] at h2
  exact Complex.conj_eq_iff_im.mp h2.symm

end FLATMAP

end

namespace FLATMAP

/-- the final theorem -/
theorem unitProof_FLATGEN2 : UNIT_FLATGEN2 := fun _ W c hW hc k => flatgen W c hW hc k

end FLATMAP
