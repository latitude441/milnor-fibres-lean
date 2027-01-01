/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Koszul.Duality

@[expose] public section

/-!
# Invariant forms whose gradient has an isolated zero

HAND PROOF. `W` is a finite irreducible real reflection group with an orthogonal representation, `n` its rank, `α_s` is
the root of the reflection `s` with `1 - s = α_s α_s^T`, and `h₀ n` is twice the number of reflections.
(1) `high_mem`: a homogeneous ideal with the only common zero `0` contains all forms of high degree (Nullstellensatz).
(2) `casimir`: `∑_s ⟨α_s, v⟩ α_s = h₀ v`. The sum of the `1 - s` is symmetric and commutes with `W`. So an eigenspace is
stable, and it is the whole space by irreducibility. The trace gives the eigenvalue.
(3) Let `p` be an invariant polynomial whose partial derivatives are killed by the Dunkl operators with the parameter
`c = t/h₀`. Then, off the mirrors, the derivative of `grad p` in the direction `u` is
`c ∑_s (α_s(u)/α_s(x)) ⟨α_s, grad p(x)⟩ α_s` (`dunkl`). With `u = x` and (2) this is the equation of Euler, so the partial
derivatives of `p` are homogeneous of degree `t` (`fs_homog`).
(4) `fs_isolated`: let `t` be prime to `h₀` and `grad p ≠ 0`. Then `0` is the only zero of `grad p`. Let `x ≠ 0` be a zero.
On a general line through `x` write `grad p = z^a v(z)` with `w = v(0) ≠ 0`; then `a ≥ 1`. The leading term of the
equation of (3) says that `w` is an eigenvector of `T_x = ∑ (1 - s)`, over the mirrors through `x`, for the eigenvalue
`a h₀/t` (`leading`). This rational number is an eigenvalue of an element of the integral group ring, so it is an integer
(`eig_int`). So `t` divides `a h₀`, hence `a`, and `a h₀/t ≥ h₀`. Compare the quadratic form of `T_x` with that of the
full sum, which is `h₀ |·|²`: the real part and the imaginary part of `w` are orthogonal to each root `α_s` with
`α_s(x) ≠ 0`. The space `E` of the real vectors with this property is stable under `W` and is not `0`, so it is the whole
space. So there is no such root, all roots vanish at `x`, and `x = 0` by (2). This is a contradiction.
(5) The last part has definitions (simplices, real polynomials, the level `F = 1`) and the remark that complex conjugation
and linear combinations keep the invariance and, for a real parameter, the equation of the Dunkl operators.

FIDELITY. This is a support file and it states no printed result of the papers. `FeiginSilantyev` is only the definition of
a statement of the literature (M. Feigin and A. Silantyev, "Singular polynomials from orbit spaces", Theorem 4.8 and
Proposition 2.11): the existence of polynomials as in (3). It is not proved here; a theorem that uses it names it as a
hypothesis.
-/

set_option autoImplicit false

set_option linter.style.longLine false

set_option linter.style.haveILetI false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace N3LAST

open MvPolynomial FCKOSZ

abbrev Po (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Only the origin is a common zero. -/
def OnlyZero {n : ℕ} (f : Fin n → Po n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (f i) = 0) → x = 0

theorem high_mem {n : ℕ} (I : Ideal (Po n)) (h : ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → x = 0) :
    ∃ N, ∀ d, N ≤ d → ∀ p : Po n, p.IsHomogeneous d → p ∈ I := by
  have h1 : idealOfVars (Fin n) ℂ ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro x hx
    have h0 : x = 0 := h x fun p hp => by
      have := (mem_zeroLocus_iff.1 hx) p hp
      rwa [aeval_eq_eval] at this
    subst h0; simp
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h1 (fg_idealOfVars _ _)
  refine ⟨N, fun d hd p hp => hN ((mem_pow_idealOfVars_iff N p).2 fun s hs => ?_)⟩
  have h3 : s.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hs)
  rw [h3]; exact hd

theorem homog_scale {n D : ℕ} {p : Po n} (hp : p.IsHomogeneous D) (c : ℂ) (x : Fin n → ℂ) : eval (c • x) p = c ^ D * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∑ i, s i = D := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hs)
  have h2 : ∏ i, (c • x) i ^ s i = c ^ D * ∏ i, x i ^ s i := by
    rw [← h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h2]; ring

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

/-- The projection of the quotient on the degree `d` part. -/
noncomputable def compQ {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (d : ℕ) : (Po n ⧸ I) →ₗ[ℂ] (Po n ⧸ I) :=
  Submodule.mapQ (I.restrictScalars ℂ) (I.restrictScalars ℂ) (homogeneousComponent d) (fun f hf => hI d f hf)

/-- The substitution `X_i ↦ ∑_j M i j X_j` for a matrix `M`: the polynomial `u ↦ p (M u)`. -/
noncomputable def lsub {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin d) K :=
  aeval fun i => ∑ j, C (M i j) * X j

theorem lsub_X {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) (i : Fin n) : lsub M (X i) = ∑ j, C (M i j) * X j := aeval_X _ i

theorem eval_lsub {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) (p : MvPolynomial (Fin n) K) (u : Fin d → K) :
    eval u (lsub M p) = eval (M.mulVec u) p := by
  have : (eval u).comp (lsub M).toRingHom = eval (M.mulVec u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval u (lsub M (C c)) = _
      rw [show lsub M (C c) = C c from (lsub M).commutes c, eval_C, eval_C]
    · intro i
      change eval u (lsub M (X i)) = _
      rw [lsub_X, map_sum, eval_X]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C, eval_X]
  exact RingHom.congr_fun this p

theorem poly_ext {n : ℕ} {p q : Po n} (h : ∀ x, eval x p = eval x q) : p = q := MvPolynomial.funext h

theorem lsub_lsub {n d e : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (N : Matrix (Fin d) (Fin e) ℂ) (p : Po n) : lsub N (lsub M p) = lsub (M * N) p :=
  poly_ext fun x => by rw [eval_lsub, eval_lsub, eval_lsub, Matrix.mulVec_mulVec]

theorem lsub_homog {n d k : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) {p : Po n} (hp : p.IsHomogeneous k) : (lsub M p).IsHomogeneous k := by
  have h := hp.aeval (fun i => ∑ j, C (M i j) * X j : Fin n → Po d) (n := 1) (fun i => by
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    have := (isHomogeneous_C (Fin d) (M i j)).mul (isHomogeneous_X ℂ j)
    rwa [zero_add] at this)
  rwa [one_mul] at h

/-- The gradient. -/
noncomputable def grad {n : ℕ} (p : Po n) : Fin n → Po n := fun i => pderiv i p

theorem grad_homog {n t : ℕ} {p : Po n} (hp : p.IsHomogeneous (t + 1)) (i : Fin n) : (grad p i).IsHomogeneous t := hp.pderiv

theorem pderiv_lsub {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) (p : MvPolynomial (Fin n) K) (j : Fin d) :
    pderiv j (lsub M p) = ∑ i, C (M i j) * lsub M (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show lsub M (C a) = C a from (lsub M).commutes a, pderiv_C]
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv_C, map_zero, mul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, mul_add]
  | mul_X p k hp =>
    have h1 : pderiv j (lsub M (X k)) = C (M k j) := by
      rw [lsub_X, map_sum, Finset.sum_eq_single j]
      · rw [pderiv_C_mul, pderiv_X_self, mul_one]
      · intro i _ hi
        rw [pderiv_C_mul, pderiv_X_of_ne hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [map_mul, pderiv_mul, h1, hp, Finset.sum_mul]
    have h2 : ∀ i, C (M i j) * lsub M (pderiv i (p * X k)) = C (M i j) * lsub M (pderiv i p) * lsub M (X k) + (if i = k then C (M k j) * lsub M p else 0) := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul]
      split_ifs with h
      · subst h; rw [pderiv_X_self, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm h), map_zero]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]
    ring

section Flat

variable {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

/-- The action is orthogonal. -/
def Orth : Prop := ∀ g, ρ g * (ρ g).transpose = 1

/-- `p` is an invariant polynomial. -/
def InvPoly (p : Po n) : Prop := ∀ g, pact ρ g p = p

/-- The fixed space of the subgroup `H`. -/
def fixSp (H : Subgroup G) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ h ∈ H, (ρ h).mulVec v = v}
  add_mem' ha hb h hh := by rw [Matrix.mulVec_add, ha h hh, hb h hh]
  zero_mem' h _ := Matrix.mulVec_zero _
  smul_mem' c v hv h hh := by rw [Matrix.mulVec_smul, hv h hh]

/-- The pointwise stabilizer of `A`. -/
def ptStab (A : Submodule ℝ (Fin n → ℝ)) : Subgroup G where
  carrier := {g | ∀ v ∈ A, (ρ g).mulVec v = v}
  mul_mem' ha hb v hv := by rw [map_mul, ← Matrix.mulVec_mulVec, hb v hv, ha v hv]
  one_mem' v _ := by rw [map_one, Matrix.one_mulVec]
  inv_mem' {g} hg v hv := by
    have h1 := congrArg (ρ g⁻¹).mulVec (hg v hv)
    rwa [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec, eq_comm] at h1

/-- The columns of `B` are an orthonormal basis of `A` (real orthonormal coordinates on `A`). -/
def IsFrame {d : ℕ} (A : Submodule ℝ (Fin n → ℝ)) (B : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  B.transpose * B = 1 ∧ ∀ v, v ∈ A ↔ ∃ u, B.mulVec u = v

/-- The group `N = N_G(P_A)/P_A` of the flat `A`. -/
abbrev ResGrp (A : Submodule ℝ (Fin n → ℝ)) : Type := (Subgroup.normalizer (ptStab ρ A : Set G)) ⧸ (ptStab ρ A).subgroupOf (Subgroup.normalizer (ptStab ρ A : Set G))

/-- The complex matrix of a real matrix. -/
noncomputable abbrev cm {m k : Type*} (M : Matrix m k ℝ) : Matrix m k ℂ := M.map (algebraMap ℝ ℂ)

theorem cm_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (N : Matrix (Fin b) (Fin c) ℝ) : cm (M * N) = cm M * cm N := Matrix.map_mul

theorem cm_one {a : ℕ} : cm (1 : Matrix (Fin a) (Fin a) ℝ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem cm_transpose {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : cm M.transpose = (cm M).transpose := rfl

variable {ρ}

theorem Orth.mul_transpose (h : Orth ρ) (g : G) : cm (ρ g) * (cm (ρ g)).transpose = 1 := by
  rw [← cm_transpose, ← cm_mul, h g, cm_one]

theorem pact_eq (g : G) (p : Po n) : pact ρ g p = lsub (cm (ρ g⁻¹)) p := rfl

theorem InvPoly.eval_eq {p : Po n} (h : InvPoly ρ p) (g : G) (x : Fin n → ℂ) : eval ((cm (ρ g)).mulVec x) p = eval x p := by
  have h1 := congrArg (eval x) (h g⁻¹)
  rwa [pact_eq, inv_inv, eval_lsub] at h1

theorem grad_equiv (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) (g : G) (j : Fin n) :
    pact ρ g (grad p j) = comb (cm (ρ g⁻¹)) (grad p) j := by
  have h1 : grad p = comb (cm (ρ g⁻¹)).transpose (fun k => pact ρ g (grad p k)) := by
    funext i
    have h2 := pderiv_lsub (cm (ρ g⁻¹)) p i
    rw [← pact_eq, hp g] at h2
    exact h2
  have h3 := congrArg (comb (cm (ρ g⁻¹))) h1
  rw [comb_comb, h.mul_transpose, comb_one] at h3
  exact (congrFun h3 j).symm

theorem nz_stable (H : Subgroup G) {g : G} (hg : g ∈ Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G)) {v : Fin n → ℝ} (hv : v ∈ fixSp ρ H) :
    (ρ g).mulVec v ∈ fixSp ρ H := by
  intro h hh
  have h1 : h ∈ ptStab ρ (fixSp ρ H) := fun v hv => hv h hh
  have h2 : g⁻¹ * h * g ∈ ptStab ρ (fixSp ρ H) := by
    have := (Subgroup.mem_normalizer_iff.1 hg (g⁻¹ * h * g)).2
    apply this
    rw [show g * (g⁻¹ * h * g) * g⁻¹ = h by group]; exact h1
  rw [Matrix.mulVec_mulVec, ← map_mul, show h * g = g * (g⁻¹ * h * g) by group, map_mul, ← Matrix.mulVec_mulVec, h2 v hv]

theorem frame_proj {d e : ℕ} {A : Submodule ℝ (Fin n → ℝ)} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame A B) (M : Matrix (Fin n) (Fin e) ℝ)
    (hM : ∀ u, M.mulVec u ∈ A) : B * (B.transpose * M) = M := by
  apply Matrix.mulVec_injective
  funext u
  obtain ⟨v, hv⟩ := (hB.2 _).1 (hM u)
  have h1 : B.transpose.mulVec (B.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hB.1, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv, h1]

theorem nz_frame {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) {g : G}
    (hg : g ∈ Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G)) : B * (B.transpose * (ρ g * B)) = ρ g * B :=
  frame_proj hB _ fun u => by rw [← Matrix.mulVec_mulVec]; exact nz_stable H hg ((hB.2 _).2 ⟨u, rfl⟩)

/-- The action of the normalizer of `P_A` in the coordinates of `A`. -/
def nzHom {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) :
    Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G) →* Matrix (Fin d) (Fin d) ℝ where
  toFun g := B.transpose * (ρ g * B)
  map_one' := by rw [Subgroup.coe_one, map_one, Matrix.one_mul, hB.1]
  map_mul' a b := by
    rw [Subgroup.coe_mul, map_mul, Matrix.mul_assoc, ← nz_frame hB b.2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.transpose B, hB.1, Matrix.one_mul]

/-- The action of `N = N_G(P_A)/P_A` on `A` in the orthonormal coordinates `B`. -/
def flatRep {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) :
    ResGrp ρ (fixSp ρ H) →* Matrix (Fin d) (Fin d) ℝ :=
  QuotientGroup.lift _ (nzHom hB) (by
    intro g hg
    have h1 : ρ g * B = B := by
      apply Matrix.mulVec_injective
      funext v
      rw [← Matrix.mulVec_mulVec]
      exact (Subgroup.mem_subgroupOf.1 hg) _ ((hB.2 _).2 ⟨v, rfl⟩)
    change B.transpose * (ρ g * B) = 1
    rw [h1, hB.1])

/-- The Jacobian ideal. -/
noncomputable def jac (F : Po n) : Ideal (Po n) := Ideal.span (Set.range (grad F))

theorem lsub_smul {d k : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (c : ℂ) {p : Po n} (hp : p.IsHomogeneous k) : lsub (c • M) p = c ^ k • lsub M p := by
  apply poly_ext
  intro x
  rw [eval_lsub, smul_eval, eval_lsub, Matrix.smul_mulVec, homog_scale hp]

theorem jac_stable (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (g : G) (μ : ℂ) :
    jac F ≤ (jac F).comap (lsub (μ • cm (ρ g⁻¹))) := by
  unfold jac
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, lsub_smul _ _ (grad_homog hh i), ← pact_eq, grad_equiv h hF, smul_eq_C_mul]
  refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

/-- The linear map on a quotient given by an algebra map that keeps the ideal. -/
noncomputable def qmap (I : Ideal (Po n)) (φ : Po n →ₐ[ℂ] Po n) (h : I ≤ I.comap φ) : (Po n ⧸ I) →ₗ[ℂ] (Po n ⧸ I) := (Ideal.quotientMapₐ I φ h).toLinearMap

theorem qmap_mk (I : Ideal (Po n)) (φ : Po n →ₐ[ℂ] Po n) (h : I ≤ I.comap φ) (p : Po n) : qmap I φ h (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (φ p) := rfl

/-- The scalar and the substitution by which `(w, μ)` acts. -/
noncomputable def jScal (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (w : G) (μ : ℂ) : ℂ := μ ^ n * (cm (ρ w⁻¹)).det

theorem jScal_mul (a b : G) (μ ν : ℂ) : jScal ρ (a * b) (μ * ν) = jScal ρ a μ * jScal ρ b ν := by
  unfold jScal
  rw [mul_inv_rev, map_mul, cm_mul, Matrix.det_mul]; ring

theorem jSub_mul (a b : G) (μ ν : ℂ) (p : Po n) : lsub (μ • cm (ρ a⁻¹)) (lsub (ν • cm (ρ b⁻¹)) p) = lsub ((μ * ν) • cm (ρ (a * b)⁻¹)) p := by
  rw [lsub_lsub, mul_inv_rev, map_mul, cm_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm ν μ]

theorem jSub_one (p : Po n) : lsub ((1 : ℂ) • cm (ρ (1 : G)⁻¹)) p = p := by
  apply poly_ext; intro x; rw [eval_lsub, one_smul, inv_one, map_one, cm_one, Matrix.one_mulVec]

noncomputable def JRep (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) :
    Representation ℂ (G × rootsOfUnity (t + 1) ℂ) (Po n ⧸ jac F) where
  toFun a := jScal ρ a.1 ((a.2 : ℂˣ) : ℂ) • qmap (jac F) (lsub (((a.2 : ℂˣ) : ℂ) • cm (ρ a.1⁻¹))) (jac_stable h hF hh a.1 _)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.smul_apply, qmap_mk]
    have e : ((((1 : G × rootsOfUnity (t + 1) ℂ).2 : ℂˣ)) : ℂ) = 1 := rfl
    rw [e, Prod.fst_one, jSub_one]
    have e2 : jScal ρ (1 : G) 1 = 1 := by unfold jScal; rw [inv_one, map_one, cm_one, Matrix.det_one, one_pow, one_mul]
    rw [e2, one_smul]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, qmap_mk, qmap_mk, qmap_mk, jSub_mul,
      ← jScal_mul]
    rfl

end Flat

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

theorem td_le {n M : ℕ} {p : Po n} : p.totalDegree ≤ M ↔ ∀ s ∈ p.support, s.degree ≤ M := by
  unfold totalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun s _ => ?_
  rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]

section Deform

variable {n t : ℕ} {f g : Fin n → Po n}

variable (hf : ∀ i, (f i).IsHomogeneous t) (hreg : IsReg f) (hg : ∀ i, ∃ r : Po n, g i = f i + r ∧ r.totalDegree < t)

/-- Polynomials of degree less than `M`. -/
noncomputable def Vlt (n M : ℕ) : Submodule ℂ (Po n) := restrictSupport ℂ {s | s.degree < M}

theorem mem_Vlt {M : ℕ} {p : Po n} : p ∈ Vlt n M ↔ ∀ s ∈ p.support, s.degree < M := by
  unfold Vlt; rw [mem_restrictSupport_iff]; exact Iff.rfl

theorem mem_Vlt_succ {M : ℕ} {p : Po n} : p ∈ Vlt n (M + 1) ↔ p.totalDegree ≤ M := by
  rw [mem_Vlt, td_le]
  exact forall₂_congr fun s _ => Nat.lt_succ_iff

instance (M : ℕ) : FiniteDimensional ℂ (Vlt n M) := by
  have h : Vlt n M ≤ restrictTotalDegree (Fin n) ℂ M := by
    intro p hp
    rw [mem_restrictTotalDegree, ← mem_Vlt_succ]
    rw [mem_Vlt] at hp ⊢
    exact fun s hs => (hp s hs).trans (Nat.lt_succ_self _)
  exact Submodule.finiteDimensional_of_le h

end Deform

end N3LAST

end

section

namespace N3LAST

open MvPolynomial

section Pert

variable {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

variable {ρ}

/-- A finite set that contains the exponents of degree at most `D`. -/
noncomputable def expo (n D : ℕ) : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := Fin n) D).toFinset

end Pert

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

/-- `M` is the orthogonal reflection in the hyperplane orthogonal to `a`, `a · a = 2`. -/
def IsRefl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : Prop := a ⬝ᵥ a = 2 ∧ M = 1 - Matrix.vecMulVec a a

theorem vmv {K : Type} [CommRing K] {n : ℕ} (a b v : Fin n → K) : (Matrix.vecMulVec a b).mulVec v = (b ⬝ᵥ v) • a := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

section Refl

variable {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

/-- The reflections of the group. -/
noncomputable def refs : Finset G := by classical exact Finset.univ.filter fun s => ∃ a, IsRefl (ρ s) a

/-- A normal vector `α_s` of the mirror of `s`, of square length 2. -/
noncomputable def rt (s : G) : Fin n → ℝ := by classical exact if h : ∃ a, IsRefl (ρ s) a then h.choose else 0

/-- `ρ` is the geometric representation of a finite irreducible real reflection group (of rank at least one: there is a reflection). -/
structure ReflRep : Prop where
  orth : Orth ρ
  faithful : Function.Injective ρ
  gen : Subgroup.closure {s : G | ∃ a, IsRefl (ρ s) a} = ⊤
  irred : ∀ A : Submodule ℝ (Fin n → ℝ), (∀ g, ∀ v ∈ A, (ρ g).mulVec v ∈ A) → A = ⊥ ∨ A = ⊤
  nontriv : ∃ s a, IsRefl (ρ s) a

/-- `e` is a basic degree: one of the degrees of a system of algebraically independent homogeneous generators of the invariant ring. -/
def IsBasicDegree (e : ℕ) : Prop := ∃ (θ : Fin n → Po n) (dg : Fin n → ℕ), (∀ i, InvPoly ρ (θ i) ∧ (θ i).IsHomogeneous (dg i) ∧ 1 ≤ dg i) ∧
  AlgebraicIndependent ℂ θ ∧ (∀ p : Po n, InvPoly ρ p → p ∈ Algebra.adjoin ℂ (Set.range θ)) ∧ ∃ i, dg i = e

/-- The linear form `α · x` of a real vector on complex vectors. -/
noncomputable def cdot (a : Fin n → ℝ) (x : Fin n → ℂ) : ℂ := ∑ i, (a i : ℂ) * x i

/-- `q` is killed by the Dunkl operators `∇_u = ∂_u - c ∑_s α_s(u)/α_s(x) (1 - s)`, off the mirrors. -/
def Singular (c : ℂ) (q : Po n) : Prop := ∀ x u : Fin n → ℂ, (∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) →
  ∑ j, u j * eval x (pderiv j q) = c * ∑ s ∈ refs ρ, cdot (rt ρ s) u / cdot (rt ρ s) x * (eval x q - eval ((cm (ρ s)).mulVec x) q)

/-- CITED (Feigin and Silantyev, Singular polynomials from orbit spaces, Theorem 4.8 and Proposition 2.11): for a basic degree `e` and `m ≥ 0`
there is a nonconstant invariant polynomial whose partial derivatives are killed by the Dunkl operators with parameter `(e-1)/h + m`. -/
def FeiginSilantyev (h₀ : ℕ) : Prop := ∀ e m : ℕ, IsBasicDegree ρ e → ∃ p : Po n, InvPoly ρ p ∧ (∀ a : ℂ, p ≠ C a) ∧
  ∀ j, Singular ρ (((e : ℂ) - 1) / h₀ + m) (pderiv j p)

variable {ρ}

theorem mem_refs {s : G} : s ∈ refs ρ ↔ ∃ a, IsRefl (ρ s) a := by
  classical
  unfold refs; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ s)

theorem rt_spec {s : G} (hs : s ∈ refs ρ) : IsRefl (ρ s) (rt ρ s) := by
  classical
  unfold rt
  rw [dif_pos (mem_refs.1 hs)]; exact (mem_refs.1 hs).choose_spec

theorem refl_prop {M : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ} (ha : IsRefl M a) (hb : IsRefl M b) : ∃ k : ℝ, b = k • a := by
  have h1 : Matrix.vecMulVec a a = Matrix.vecMulVec b b := by
    have := ha.2.symm.trans hb.2
    exact sub_right_injective this
  have h2 := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N.mulVec b) h1
  simp only [vmv] at h2
  rw [hb.1] at h2
  refine ⟨(a ⬝ᵥ b) / 2, ?_⟩
  funext i
  have h3 := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at h3 ⊢
  linarith

theorem refl_apply {M : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} (ha : IsRefl M a) (v : Fin n → ℝ) : M.mulVec v = v - (a ⬝ᵥ v) • a := by
  rw [ha.2, Matrix.sub_mulVec, Matrix.one_mulVec, vmv]

theorem Orth.transpose_mul (h : Orth ρ) (g : G) : (ρ g).transpose * ρ g = 1 := mul_eq_one_comm.1 (h g)

theorem Orth.inv_eq (h : Orth ρ) (g : G) : ρ g⁻¹ = (ρ g).transpose := by
  calc ρ g⁻¹ = (ρ g).transpose * ρ g * ρ g⁻¹ := by rw [h.transpose_mul, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]

theorem Orth.dot (h : Orth ρ) (g : G) (v w : Fin n → ℝ) : (ρ g).mulVec v ⬝ᵥ (ρ g).mulVec w = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h.transpose_mul, Matrix.vecMul_one]

theorem Orth.dot' (h : Orth ρ) (g : G) (v w : Fin n → ℝ) : v ⬝ᵥ (ρ g).mulVec w = (ρ g⁻¹).mulVec v ⬝ᵥ w := by
  rw [← h.dot g⁻¹ v, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

theorem refl_conj (h : Orth ρ) {s : G} {a : Fin n → ℝ} (ha : IsRefl (ρ s) a) (g : G) : IsRefl (ρ (g * s * g⁻¹)) ((ρ g).mulVec a) := by
  refine ⟨by rw [h.dot, ha.1], ?_⟩
  rw [map_mul, map_mul, ha.2, h.inv_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h g]
  congr 1
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem refs_conj (h : Orth ρ) {s : G} (hs : s ∈ refs ρ) (g : G) : g * s * g⁻¹ ∈ refs ρ := by
  obtain ⟨a, ha⟩ := mem_refs.1 hs
  exact mem_refs.2 ⟨_, refl_conj h ha g⟩

theorem ReflRep.pos (hr : ReflRep ρ) : 0 < n := by
  obtain ⟨s, a, ha⟩ := hr.nontriv
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h1 := ha.1
    simp [dotProduct] at h1
  · exact h

/-- `∑_s (1 - s) = h₀`, where `n h₀ = 2 (number of reflections)`. -/
theorem casimir (hr : ReflRep ρ) (hn : 0 < n) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) (v : Fin n → ℝ) :
    ∑ s ∈ refs ρ, (rt ρ s ⬝ᵥ v) • rt ρ s = (h₀ : ℝ) • v := by
  classical
  let C0 : Matrix (Fin n) (Fin n) ℝ := ∑ s ∈ refs ρ, Matrix.vecMulVec (rt ρ s) (rt ρ s)
  have hC : ∀ v, C0.mulVec v = ∑ s ∈ refs ρ, (rt ρ s ⬝ᵥ v) • rt ρ s := by
    intro v
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun s _ => by rw [vmv]
  have hC' : C0 = ∑ s ∈ refs ρ, (1 - ρ s) := Finset.sum_congr rfl fun s hs => by
    conv_rhs => rw [(rt_spec hs).2]
    rw [sub_sub_cancel]
  have hsym : C0.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [C0, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hcomm : ∀ g, ρ g * C0 = C0 * ρ g := by
    intro g
    have h1 : ∑ s ∈ refs ρ, ρ g * (1 - ρ s) = ∑ s ∈ refs ρ, (1 - ρ s) * ρ g := by
      refine Finset.sum_bij (fun s _ => g * s * g⁻¹) (fun s hs => refs_conj hr.orth hs g) (fun a _ b _ h => by simpa using h) (fun s hs => ⟨g⁻¹ * s * g, ?_, by group⟩) fun s _ => ?_
      · have := refs_conj hr.orth hs g⁻¹; rwa [inv_inv] at this
      · rw [Matrix.mul_sub, Matrix.sub_mul, ← map_mul, ← map_mul, Matrix.one_mul, Matrix.mul_one]
        congr 2; group
    rw [hC', Finset.mul_sum, Finset.sum_mul, h1]
  haveI : NeZero n := ⟨hn.ne'⟩
  let i0 : Fin n := 0
  let lam := hsym.eigenvalues i0
  let A : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | C0.mulVec v = lam • v}
      add_mem' := fun {a b} ha hb => by
        have ha' : C0.mulVec a = lam • a := ha
        have hb' : C0.mulVec b = lam • b := hb
        change C0.mulVec (a + b) = lam • (a + b)
        rw [Matrix.mulVec_add, ha', hb', smul_add]
      zero_mem' := by change C0.mulVec 0 = lam • 0; rw [Matrix.mulVec_zero, smul_zero]
      smul_mem' := fun c a ha => by
        have ha' : C0.mulVec a = lam • a := ha
        change C0.mulVec (c • a) = lam • c • a
        rw [Matrix.mulVec_smul, ha', smul_comm] }
  have hA : A = ⊤ := by
    refine (hr.irred A fun g v hv => ?_).resolve_left fun h0 => ?_
    · have hv' : C0.mulVec v = lam • v := hv
      change C0.mulVec ((ρ g).mulVec v) = lam • (ρ g).mulVec v
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]
    · have h1 : (⇑(hsym.eigenvectorBasis i0) : Fin n → ℝ) ∈ A := hsym.mulVec_eigenvectorBasis i0
      rw [h0, Submodule.mem_bot] at h1
      have h2 := hsym.eigenvectorBasis.orthonormal.ne_zero i0
      exact h2 (by ext k; exact congrFun h1 k)
  have hall : ∀ v, C0.mulVec v = lam • v := fun v => by have : v ∈ A := by { rw [hA]; trivial }; exact this
  have hdiag : C0 = lam • 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [hall, Matrix.smul_mulVec, Matrix.one_mulVec]
  have ht1 : C0.trace = 2 * (refs ρ).card := by
    simp only [C0, Matrix.trace_sum, Matrix.trace_vecMulVec]
    rw [Finset.sum_congr rfl fun s hs => (rt_spec hs).1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have ht2 : C0.trace = lam * n := by rw [hdiag, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hlam : lam = h₀ := by
    have h1 : (h₀ : ℝ) * n = 2 * (refs ρ).card := by exact_mod_cast hh
    have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_right_cancel₀ h2 (by rw [h1, ← ht1, ht2])
  rw [← hC, hall, hlam]

theorem cdot_re (a : Fin n → ℝ) (x : Fin n → ℂ) : (cdot a x).re = a ⬝ᵥ fun i => (x i).re := by
  unfold cdot; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp

theorem cdot_im (a : Fin n → ℝ) (x : Fin n → ℂ) : (cdot a x).im = a ⬝ᵥ fun i => (x i).im := by
  unfold cdot; rw [Complex.im_sum]; exact Finset.sum_congr rfl fun i _ => by simp

theorem cdot_add (a : Fin n → ℝ) (x y : Fin n → ℂ) (z : ℂ) : cdot a (x + z • y) = cdot a x + z * cdot a y := by
  unfold cdot; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cdot_smul (a : Fin n → ℝ) (x : Fin n → ℂ) (z : ℂ) : cdot a (z • x) = z * cdot a x := by
  unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem casimir_c (hr : ReflRep ρ) (hn : 0 < n) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) (v : Fin n → ℂ) (i : Fin n) :
    ∑ s ∈ refs ρ, cdot (rt ρ s) v * (rt ρ s i : ℂ) = (h₀ : ℂ) * v i := by
  apply Complex.ext
  · have h1 := congrFun (casimir hr hn hh fun i => (v i).re) i
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.natCast_re, Complex.natCast_im, zero_mul, cdot_re]
    exact h1
  · have h1 := congrFun (casimir hr hn hh fun i => (v i).im) i
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [Complex.im_sum]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, cdot_im]
    exact h1

theorem refl_c {s : G} (hs : s ∈ refs ρ) (v : Fin n → ℂ) (i : Fin n) : (cm (ρ s)).mulVec v i = v i - cdot (rt ρ s) v * (rt ρ s i : ℂ) := by
  conv_lhs => rw [(rt_spec hs).2]
  have h1 : cm (1 - Matrix.vecMulVec (rt ρ s) (rt ρ s)) = 1 - Matrix.vecMulVec (fun i => (rt ρ s i : ℂ)) (fun i => (rt ρ s i : ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.one_apply, map_sub, map_mul, Complex.coe_algebraMap]
    split_ifs <;> simp
  rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, vmv]; rfl

/-- The gradient of an invariant polynomial is equivariant. -/
theorem grad_apply (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) (g : G) (x : Fin n → ℂ) (j : Fin n) :
    eval ((cm (ρ g)).mulVec x) (grad p j) = (cm (ρ g)).mulVec (fun i => eval x (grad p i)) j := by
  have h1 := congrArg (eval x) (grad_equiv h hp g⁻¹ j)
  rw [pact_eq, inv_inv, eval_lsub] at h1
  rw [h1]
  unfold comb
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]

/-- The Dunkl equation (20.1) for the gradient of an invariant polynomial. -/
theorem dunkl (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) {c : ℂ} (hs : ∀ j, Singular ρ c (pderiv j p)) (x u : Fin n → ℂ)
    (hx : ∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) (i : Fin n) :
    ∑ j, u j * eval x (pderiv j (grad p i)) = c * ∑ s ∈ refs ρ, cdot (rt ρ s) u / cdot (rt ρ s) x * (cdot (rt ρ s) (fun k => eval x (grad p k)) * (rt ρ s i : ℂ)) := by
  rw [show grad p i = pderiv i p from rfl, hs i x u hx]
  congr 1
  refine Finset.sum_congr rfl fun s hs' => ?_
  congr 1
  rw [show pderiv i p = grad p i from rfl, grad_apply h hp, refl_c hs', sub_sub_cancel]

end Refl

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ Filter Topology

theorem comp_shift {n m : ℕ} (φ : Po n →ₗ[ℂ] Po m) (a : ℕ) (h : ∀ k q, q.IsHomogeneous (k + a) → (φ q).IsHomogeneous k)
    (h0 : ∀ k q, k < a → q.IsHomogeneous k → φ q = 0) (k : ℕ) (p : Po n) : homogeneousComponent k (φ p) = φ (homogeneousComponent (k + a) p) := by
  have hk : ∀ j, homogeneousComponent k (φ (homogeneousComponent j p)) = if j = k + a then φ (homogeneousComponent (k + a) p) else 0 := by
    intro j
    have hj := homogeneousComponent_isHomogeneous j p
    split_ifs with e
    · subst e; exact homogeneousComponent_of_mem (h k _ hj) |>.trans (if_pos rfl)
    · rcases Nat.lt_or_ge j a with h1 | h1
      · rw [h0 j _ h1 hj, map_zero]
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h1
        rw [homogeneousComponent_of_mem (h l _ hj), if_neg]; omega
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun j _ => hk j, Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · rw [homogeneousComponent_eq_zero _ p (by rw [Finset.mem_range] at h1; omega), map_zero]

theorem comp_pderiv {n : ℕ} (i : Fin n) (k : ℕ) (p : Po n) : homogeneousComponent k (pderiv i p) = pderiv i (homogeneousComponent (k + 1) p) :=
  comp_shift (pderiv i).toLinearMap 1 (fun k q hq => hq.pderiv) (fun k q hk hq => by
    obtain rfl : k = 0 := by omega
    have : q.totalDegree = 0 := Nat.le_zero.1 hq.totalDegree_le
    rw [totalDegree_eq_zero_iff_eq_C] at this
    change pderiv i q = 0
    rw [this, pderiv_C]) k p

theorem comp_lsub {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (k : ℕ) (p : Po n) : homogeneousComponent k (lsub M p) = lsub M (homogeneousComponent k p) :=
  comp_shift (lsub M).toLinearMap 0 (fun k q hq => lsub_homog M hq) (fun k q hk _ => absurd hk (Nat.not_lt_zero k)) k p

/-- Euler's equation gives homogeneity. -/
theorem euler_homog {n t : ℕ} {q : Po n} (h : ∑ j, X j * pderiv j q = C (t : ℂ) * q) : q.IsHomogeneous t := by
  have h1 : ∀ k, k ≠ t → homogeneousComponent k q = 0 := by
    intro k hk
    let E : Po n →ₗ[ℂ] Po n := ∑ j, (LinearMap.mulLeft ℂ (X j : Po n)).comp (pderiv j).toLinearMap
    have hE : ∀ p, E p = ∑ j, X j * pderiv j p := fun p => by simp only [E, LinearMap.sum_apply]; rfl
    have hE2 : ∀ (k : ℕ) (p : Po n), p.IsHomogeneous k → E p = C (k : ℂ) * p := fun k p hp => by
      rw [hE, hp.sum_X_mul_pderiv, nsmul_eq_mul, map_natCast]
    have h2 := comp_shift E 0 (fun k p hp => by
      rw [hE2 k p hp]; have := (isHomogeneous_C (Fin n) (k : ℂ)).mul hp; rwa [zero_add] at this) (fun k q hk _ => absurd hk (Nat.not_lt_zero k)) k q
    rw [Nat.add_zero, hE, h, hE2 k _ (homogeneousComponent_isHomogeneous k q), homogeneousComponent_C_mul] at h2
    have h3 : C ((t : ℂ) - k) * homogeneousComponent k q = 0 := by rw [C_sub, sub_mul, sub_eq_zero]; exact h2
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => hk ?_
    rw [C_eq_zero, sub_eq_zero] at h4
    exact_mod_cast h4.symm
  rw [← sum_homogeneousComponent q]
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  by_cases hk : k = t
  · subst hk; exact homogeneousComponent_isHomogeneous _ _
  · rw [h1 k hk]; exact isHomogeneous_zero _ _ _

/-- The polynomial `q` on the line `x + z u`. -/
noncomputable def lineP {n : ℕ} (x u : Fin n → ℂ) (q : Po n) : Polynomial ℂ := aeval (fun j => Polynomial.C (x j) + Polynomial.C (u j) * Polynomial.X) q

theorem eval_lineP {n : ℕ} (x u : Fin n → ℂ) (q : Po n) (z : ℂ) : (lineP x u q).eval z = eval (x + z • u) q := by
  have : (Polynomial.evalRingHom z).comp (aeval (fun j => Polynomial.C (x j) + Polynomial.C (u j) * Polynomial.X) : Po n →ₐ[ℂ] Polynomial ℂ).toRingHom = eval (x + z • u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (lineP x u (C c)).eval z = _
      unfold lineP
      rw [aeval_C, eval_C]; exact Polynomial.eval_C
    · intro j
      change (lineP x u (X j)).eval z = _
      unfold lineP
      rw [aeval_X, eval_X]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact RingHom.congr_fun this q

theorem der_lineP {n : ℕ} (x u : Fin n → ℂ) (q : Po n) : Polynomial.derivative (lineP x u q) = ∑ j, Polynomial.C (u j) * lineP x u (pderiv j q) := by
  classical
  unfold lineP
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Polynomial.algebraMap_eq, Polynomial.derivative_C]
    symm; exact Finset.sum_eq_zero fun j _ => by rw [pderiv_C, map_zero, mul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, aeval_X]
    have h1 : Polynomial.derivative (Polynomial.C (x k) + Polynomial.C (u k) * Polynomial.X) = Polynomial.C (u k) := by simp
    set A := (aeval (fun j => Polynomial.C (x j) + Polynomial.C (u j) * Polynomial.X) : Po n →ₐ[ℂ] Polynomial ℂ) with hA
    have h2 : ∀ j, Polynomial.C (u j) * A (pderiv j (p * X k)) = Polynomial.C (u j) * A (pderiv j p) * (Polynomial.C (x k) + Polynomial.C (u k) * Polynomial.X) + (if j = k then A p * Polynomial.C (u k) else 0) := by
      intro j
      have h3 : A (X k) = Polynomial.C (x k) + Polynomial.C (u k) * Polynomial.X := aeval_X _ k
      rw [pderiv_mul, map_add, map_mul, map_mul, h3]
      split_ifs with hj
      · subst hj; rw [pderiv_X_self, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm hj), map_zero]; ring
    rw [h1, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _), Finset.sum_mul]

/-- The order of vanishing at zero of a nonzero vector of polynomials. -/
theorem vanish_order {n : ℕ} (i0 : Fin n) : ∀ (N : ℕ) (P : Fin n → Polynomial ℂ), P i0 ≠ 0 → (P i0).natDegree ≤ N →
    ∃ (a : ℕ) (v : Fin n → Polynomial ℂ), (∀ i, P i = Polynomial.X ^ a * v i) ∧ ∃ i, (v i).eval 0 ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro P h0 hN
    refine ⟨0, P, fun i => by rw [pow_zero, one_mul], i0, fun h => h0 ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hN] at h ⊢
    rw [Polynomial.eval_C] at h; rw [h, Polynomial.C_0]
  | succ N ih =>
    intro P h0 hN
    by_cases h1 : ∃ i, (P i).eval 0 ≠ 0
    · exact ⟨0, P, fun i => by rw [pow_zero, one_mul], h1⟩
    · push Not at h1
      have h2 : ∀ i, ∃ Q, P i = Polynomial.X * Q := fun i => Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h1 i)
      choose Q hQ using h2
      have h3 : Q i0 ≠ 0 := fun h => h0 (by rw [hQ, h, mul_zero])
      have h4 : (P i0).natDegree = (Q i0).natDegree + 1 := by rw [hQ, Polynomial.natDegree_X_mul h3]
      obtain ⟨a, v, hv, hi⟩ := ih Q h3 (by omega)
      exact ⟨a + 1, v, fun i => by rw [hQ, hv, pow_succ']; ring, hi⟩

section Refl

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- The coefficient function of the reflection `s` on the line `x + z u`, continuous at zero. -/
noncomputable def bet (a : Fin n → ℝ) (x u : Fin n → ℂ) (z : ℂ) : ℂ := by
  classical exact if cdot a x = 0 then 1 else z * cdot a u / (cdot a x + z * cdot a u)

theorem bet_cont (a : Fin n → ℝ) (x u : Fin n → ℂ) : ContinuousAt (bet a x u) 0 := by
  unfold bet
  split_ifs with h
  · exact continuousAt_const
  · refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rwa [zero_mul, add_zero]

theorem bet_zero (a : Fin n → ℝ) (x u : Fin n → ℂ) : bet a x u 0 = (by classical exact if cdot a x = 0 then 1 else 0) := by
  unfold bet
  split_ifs with h
  · rfl
  · rw [zero_mul, zero_div]

theorem bet_eq {a : Fin n → ℝ} {x u : Fin n → ℂ} {z : ℂ} (hz : cdot a (x + z • u) ≠ 0) : z * (cdot a u / cdot a (x + z • u)) = bet a x u z := by
  unfold bet
  rw [cdot_add] at hz ⊢
  split_ifs with h
  · rw [h, zero_add] at hz ⊢
    rw [← mul_div_assoc, div_self hz]
  · rw [mul_div_assoc]

theorem off_mirrors (x u : Fin n → ℂ) (hu : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 → cdot (rt ρ s) u ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ s ∈ refs ρ, cdot (rt ρ s) (x + z • u) ≠ 0 := by
  rw [Filter.eventually_all_finset]
  intro s hs
  by_cases h : cdot (rt ρ s) x = 0
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [cdot_add, h, zero_add]
    exact mul_ne_zero hz (hu s hs h)
  · have h1 : ContinuousAt (fun z : ℂ => cdot (rt ρ s) (x + z • u)) 0 := by
      have : (fun z : ℂ => cdot (rt ρ s) (x + z • u)) = fun z => cdot (rt ρ s) x + z * cdot (rt ρ s) u := funext fun z => cdot_add _ _ _ _
      rw [this]; fun_prop
    exact (h1.eventually_ne (by rw [zero_smul, add_zero]; exact h)).filter_mono nhdsWithin_le_nhds

/-- The leading term of the gradient on a line through a zero is an eigenvector of `T_x = ∑_{s : α_s(x) = 0} (1 - s)`. -/
theorem leading (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) {c : ℂ} (hs : ∀ j, Singular ρ c (pderiv j p)) (x u : Fin n → ℂ)
    (hu : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 → cdot (rt ρ s) u ≠ 0) (a : ℕ) (v : Fin n → Polynomial ℂ)
    (hv : ∀ i, lineP x u (grad p i) = Polynomial.X ^ a * v i) (i : Fin n) :
    (a : ℂ) * (v i).eval 0 = c * ∑ s ∈ refs ρ, bet (rt ρ s) x u 0 * (cdot (rt ρ s) (fun k => (v k).eval 0) * (rt ρ s i : ℂ)) := by
  have hcont : ∀ q : Polynomial ℂ, ContinuousAt (fun z => q.eval z) 0 := fun q => q.continuous.continuousAt
  have hcd : ∀ s, ContinuousAt (fun z => cdot (rt ρ s) (fun k => (v k).eval z)) 0 := fun s => by
    unfold cdot
    exact (continuous_finsetSum _ fun k _ => continuous_const.mul (v k).continuous).continuousAt
  let L : ℂ → ℂ := fun z => (a : ℂ) * (v i).eval z + z * (Polynomial.derivative (v i)).eval z
  let R : ℂ → ℂ := fun z => c * ∑ s ∈ refs ρ, bet (rt ρ s) x u z * (cdot (rt ρ s) (fun k => (v k).eval z) * (rt ρ s i : ℂ))
  have hL : ContinuousAt L 0 := ((continuousAt_const.mul (hcont _)).add (continuousAt_id.mul (hcont _)))
  have hR : ContinuousAt R 0 := by
    refine continuousAt_const.mul ?_
    exact tendsto_finsetSum _ fun s _ => (bet_cont _ x u).mul ((hcd s).mul continuousAt_const)
  have hLR : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z = R z := by
    filter_upwards [off_mirrors (ρ := ρ) x u hu, self_mem_nhdsWithin] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    have h1 := dunkl h hp hs (x + z • u) u hz i
    have h2 : ∑ j, u j * eval (x + z • u) (pderiv j (grad p i)) = (Polynomial.derivative (lineP x u (grad p i))).eval z := by
      rw [der_lineP, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lineP]
    have h3 : ∀ s, cdot (rt ρ s) (fun k => eval (x + z • u) (grad p k)) = z ^ a * cdot (rt ρ s) (fun k => (v k).eval z) := by
      intro s
      rw [← cdot_smul]
      congr 1
      funext k
      rw [← eval_lineP, hv, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]; rfl
    have h4 : z * (Polynomial.derivative (lineP x u (grad p i))).eval z = z ^ a * L z := by
      rw [hv, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, L]
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; simp
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        rw [Nat.add_sub_cancel]; push_cast; ring
    have h5 : z ^ a * L z = z ^ a * R z := by
      rw [← h4, ← h2, h1]
      simp only [R]
      rw [mul_left_comm z, mul_left_comm (z ^ a), Finset.mul_sum (refs ρ) _ z, Finset.mul_sum (refs ρ) _ (z ^ a)]
      congr 1
      refine Finset.sum_congr rfl fun s hs' => ?_
      rw [h3, ← bet_eq (hz s hs')]; ring
    exact mul_left_cancel₀ (pow_ne_zero a hz0) h5
  have h6 := tendsto_nhds_unique_of_eventuallyEq (hL.mono_left nhdsWithin_le_nhds) (hR.mono_left nhdsWithin_le_nhds) hLR
  simp only [L, R, zero_mul, add_zero] at h6
  exact h6

/-- A rational eigenvalue of `∑_{s ∈ S} (1 - s)` is an integer. -/
theorem eig_int (S : Finset G) (v : Fin n → ℂ) (hv : v ≠ 0) (q : ℚ) (h : ∀ i, ∑ s ∈ S, (v i - (cm (ρ s)).mulVec v i) = (q : ℂ) * v i) : ∃ k : ℤ, (k : ℚ) = q := by
  let Φ : MonoidAlgebra ℤ G →ₐ[ℤ] Module.End ℂ (Fin n → ℂ) :=
    (MonoidAlgebra.lift ℤ (Module.End ℂ (Fin n → ℂ)) G ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
      (((algebraMap ℝ ℂ).mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ).toMonoidHom.comp ρ)))
  let τ : MonoidAlgebra ℤ G := ∑ s ∈ S, (1 - MonoidAlgebra.of ℤ G s)
  haveI : Module.Finite ℤ (MonoidAlgebra ℤ G) := inferInstance
  have h1 : IsIntegral ℤ τ := IsIntegral.of_finite ℤ τ
  have h2 : IsIntegral ℤ (Φ τ) := h1.map Φ
  have h3 : Φ τ v = (q : ℂ) • v := by
    funext i
    change _ = (q : ℂ) * v i
    rw [← h i, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sub, map_one, LinearMap.sub_apply]
    change v i - (Φ (MonoidAlgebra.of ℤ G s)) v i = _
    congr 1
    have : Φ (MonoidAlgebra.of ℤ G s) = Matrix.toLinAlgEquiv' (cm (ρ s)) := MonoidAlgebra.lift_of _ _
    rw [this]; rfl
  obtain ⟨P, hP, hP0⟩ := h2
  have h4 : Module.End.HasEigenvector (Φ τ) (q : ℂ) v := ⟨Module.End.mem_eigenspace_iff.2 h3, hv⟩
  have h5 := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℤ ℂ)) h4
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval (Φ τ) P = 0 from hP0, LinearMap.zero_apply] at h5
  have h6 : (P.map (algebraMap ℤ ℂ)).eval (q : ℂ) = 0 := (smul_eq_zero.1 h5.symm).resolve_right hv
  have h7 : IsIntegral ℤ (algebraMap ℚ ℂ q) := ⟨P, hP, by rw [← Polynomial.eval_map]; exact h6⟩
  have h8 : IsIntegral ℤ q := isIntegral_algebraMap_iff.1 h7
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 h8
  exact ⟨k, hk⟩

end Refl

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ Filter Topology

section Refl

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

theorem quad (S : Finset G) (w : Fin n → ℝ) : w ⬝ᵥ (∑ s ∈ S, (rt ρ s ⬝ᵥ w) • rt ρ s) = ∑ s ∈ S, (rt ρ s ⬝ᵥ w) ^ 2 := by
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, dotProduct_comm w, smul_eq_mul, pow_two]

theorem two_le (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) : 2 ≤ h₀ := by
  obtain ⟨s, a, ha⟩ := hr.nontriv
  have hs : s ∈ refs ρ := mem_refs.2 ⟨a, ha⟩
  have h1 : rt ρ s ⬝ᵥ (∑ s' ∈ refs ρ, (rt ρ s' ⬝ᵥ rt ρ s) • rt ρ s') = rt ρ s ⬝ᵥ ((h₀ : ℝ) • rt ρ s) := by rw [casimir hr hr.pos hh]
  rw [quad, dotProduct_smul, (rt_spec hs).1] at h1
  have h2 : (rt ρ s ⬝ᵥ rt ρ s) ^ 2 ≤ ∑ s' ∈ refs ρ, (rt ρ s' ⬝ᵥ rt ρ s) ^ 2 := Finset.single_le_sum (f := fun s' => (rt ρ s' ⬝ᵥ rt ρ s) ^ 2) (fun _ _ => sq_nonneg _) hs
  rw [(rt_spec hs).1, h1, smul_eq_mul] at h2
  have h3 : (2 : ℝ) ≤ h₀ := by linarith
  exact_mod_cast h3

/-- The linear form of a root, as a polynomial. -/
noncomputable def rtP (a : Fin n → ℝ) : Po n := ∑ i, C (a i : ℂ) * X i

theorem eval_rtP (a : Fin n → ℝ) (x : Fin n → ℂ) : eval x (rtP a) = cdot a x := by
  unfold rtP cdot; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, eval_X]

theorem rtP_ne {a : Fin n → ℝ} (h : a ⬝ᵥ a = 2) : rtP a ≠ 0 := by
  intro h0
  have h1 := eval_rtP a (fun i => (a i : ℂ))
  rw [h0, map_zero] at h1
  have h2 : cdot a (fun i => (a i : ℂ)) = ((a ⬝ᵥ a : ℝ) : ℂ) := by
    unfold cdot dotProduct; push_cast; rfl
  rw [h2, h] at h1
  norm_num at h1

theorem mir_ne : ∏ s ∈ refs ρ, rtP (rt ρ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => rtP_ne (rt_spec hs).1

theorem mir_eval {x : Fin n → ℂ} : eval x (∏ s ∈ refs ρ, rtP (rt ρ s)) ≠ 0 ↔ ∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun s _ => by rw [eval_rtP]

theorem fs_homog (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {t : ℕ} {p : Po n} (hp : InvPoly ρ p)
    (hs : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j p)) (i : Fin n) : (grad p i).IsHomogeneous t := by
  have h0 : (h₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := two_le hr hh; omega)
  apply euler_homog
  have h1 : (∏ s ∈ refs ρ, rtP (rt ρ s)) * (∑ j, X j * pderiv j (grad p i) - C (t : ℂ) * grad p i) = 0 := by
    apply poly_ext
    intro x
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro h2
    have h3 := mir_eval.1 h2
    have h4 := dunkl hr.orth hp hs x x h3 i
    have h5 : ∑ s ∈ refs ρ, cdot (rt ρ s) x / cdot (rt ρ s) x * (cdot (rt ρ s) (fun k => eval x (grad p k)) * (rt ρ s i : ℂ)) = (h₀ : ℂ) * eval x (grad p i) := by
      rw [← casimir_c hr hr.pos hh (fun k => eval x (grad p k)) i]
      exact Finset.sum_congr rfl fun s hs' => by rw [div_self (h3 s hs'), one_mul]
    rw [h5, ← mul_assoc, div_mul_cancel₀ _ h0] at h4
    rw [map_sub, map_sum, map_mul, eval_C, sub_eq_zero, ← h4]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_X]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left mir_ne)

/-- The isolation argument of Section 20: it uses only that `t` is prime to `h₀`. -/
theorem fs_isolated (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {t : ℕ} (ht : 1 ≤ t) (hc : t.Coprime h₀) {p : Po n} (hp : InvPoly ρ p)
    (hs : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j p)) (hne : ∃ i, grad p i ≠ 0) : OnlyZero (grad p) := by
  classical
  have h2 := two_le hr hh
  have h0 : (h₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  intro x hx
  by_contra hx0
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨y, hy⟩ : ∃ y, eval y ((∏ s ∈ refs ρ, rtP (rt ρ s)) * grad p i0) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero mir_ne hi0 (MvPolynomial.funext fun y => by rw [h y, map_zero])
  rw [map_mul] at hy
  have hy1 := mir_eval.1 (left_ne_zero_of_mul hy)
  have hy2 := right_ne_zero_of_mul hy
  have hu : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 → cdot (rt ρ s) (y - x) ≠ 0 := by
    intro s hs' h3
    have h4 := cdot_add (rt ρ s) x (y - x) 1
    rw [one_smul, add_sub_cancel, h3, zero_add, one_mul] at h4
    rw [← h4]; exact hy1 s hs'
  have hP0 : lineP x (y - x) (grad p i0) ≠ 0 := by
    intro h3
    have h4 := eval_lineP x (y - x) (grad p i0) 1
    rw [h3, Polynomial.eval_zero, one_smul, add_sub_cancel] at h4
    exact hy2 h4.symm
  obtain ⟨a, v, hv, i1, hi1⟩ := vanish_order i0 _ (fun i => lineP x (y - x) (grad p i)) hP0 le_rfl
  let w : Fin n → ℂ := fun k => (v k).eval 0
  have hw : w ≠ 0 := fun h => hi1 (congrFun h i1)
  have ha : 1 ≤ a := by
    by_contra h3
    obtain rfl : a = 0 := by omega
    have h4 := eval_lineP x (y - x) (grad p i1) 0
    rw [hv, pow_zero, one_mul, zero_smul, add_zero, hx] at h4
    exact hi1 h4
  let Rx := (refs ρ).filter fun s => cdot (rt ρ s) x = 0
  have hlead : ∀ i, ∑ s ∈ Rx, cdot (rt ρ s) w * (rt ρ s i : ℂ) = (((a * h₀ : ℕ) : ℚ) / t : ℚ) * w i := by
    intro i
    have h3 := leading hr.orth hp hs x (y - x) hu a v hv i
    have h4 : ∑ s ∈ refs ρ, bet (rt ρ s) x (y - x) 0 * (cdot (rt ρ s) (fun k => (v k).eval 0) * (rt ρ s i : ℂ)) = ∑ s ∈ Rx, cdot (rt ρ s) w * (rt ρ s i : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [bet_zero]
      split_ifs <;> simp [w]
    rw [h4] at h3
    push_cast
    rw [show w i = (v i).eval 0 from rfl]
    field_simp
    field_simp at h3
    linear_combination -h3
  obtain ⟨k, hk⟩ := eig_int (ρ := ρ) Rx w hw _ (fun i => by
    rw [← hlead i]
    refine Finset.sum_congr rfl fun s hs' => ?_
    rw [refl_c (Finset.mem_filter.1 hs').1, sub_sub_cancel])
  have hta : t ≤ a := by
    have h3 : (k : ℚ) * t = ((a * h₀ : ℕ) : ℚ) := by rw [hk, div_mul_cancel₀]; exact Nat.cast_ne_zero.2 (by omega)
    have h4 : (t : ℤ) ∣ ((a * h₀ : ℕ) : ℤ) := ⟨k, by rw [mul_comm (t : ℤ)]; exact_mod_cast h3.symm⟩
    exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 h4))
  let lam : ℝ := ((a * h₀ : ℕ) : ℝ) / t
  have hlam : (h₀ : ℝ) ≤ lam := by
    have h3 : (0 : ℝ) < t := by exact_mod_cast ht
    rw [le_div_iff₀ h3]
    have : h₀ * t ≤ a * h₀ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hta
    exact_mod_cast this
  let E : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {u | ∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0 → rt ρ s ⬝ᵥ u = 0}
      add_mem' := fun ha hb s h3 h4 => by rw [dotProduct_add, ha s h3 h4, hb s h3 h4, add_zero]
      zero_mem' := fun s _ _ => dotProduct_zero _
      smul_mem' := fun c a ha s h3 h4 => by rw [dotProduct_smul, ha s h3 h4, smul_zero] }
  have key : ∀ u : Fin n → ℝ, (∀ i, ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) * rt ρ s i = lam * u i) → u ∈ E := by
    intro u h3 s hs' h4
    have h5 : ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) ^ 2 = lam * (u ⬝ᵥ u) := by
      rw [← quad, show ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) • rt ρ s = lam • u from funext fun i => by
        rw [Finset.sum_apply]; exact h3 i, dotProduct_smul, smul_eq_mul]
    have h6 : ∑ s ∈ refs ρ, (rt ρ s ⬝ᵥ u) ^ 2 = h₀ * (u ⬝ᵥ u) := by
      rw [← quad, casimir hr hr.pos hh, dotProduct_smul, smul_eq_mul]
    have h7 := Finset.sum_filter_add_sum_filter_not (refs ρ) (fun s => cdot (rt ρ s) x = 0) (fun s => (rt ρ s ⬝ᵥ u) ^ 2)
    have h8 : 0 ≤ u ⬝ᵥ u := by unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h9 : (rt ρ s ⬝ᵥ u) ^ 2 ≤ ∑ s ∈ (refs ρ).filter (fun s => ¬ cdot (rt ρ s) x = 0), (rt ρ s ⬝ᵥ u) ^ 2 :=
      Finset.single_le_sum (f := fun s => (rt ρ s ⬝ᵥ u) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_filter.2 ⟨hs', h4⟩)
    have h10 : (h₀ : ℝ) * (u ⬝ᵥ u) ≤ lam * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right hlam h8
    have h11 : (rt ρ s ⬝ᵥ u) ^ 2 ≤ 0 := by
      rw [h6] at h7
      change ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) ^ 2 + _ = _ at h7
      rw [h5] at h7
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h11 (sq_nonneg _))
  have hre : (fun i => (w i).re) ∈ E := key _ fun i => by
    have h3 := congrArg Complex.re (hlead i)
    rw [Complex.re_sum] at h3
    have h4 : (((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) * w i).re = lam * (w i).re := by
      have : ((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) = ((lam : ℝ) : ℂ) := by simp only [lam]; push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [h4] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun s _ => by rw [Complex.re_mul_ofReal, cdot_re]
  have him : (fun i => (w i).im) ∈ E := key _ fun i => by
    have h3 := congrArg Complex.im (hlead i)
    rw [Complex.im_sum] at h3
    have h4 : (((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) * w i).im = lam * (w i).im := by
      have : ((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) = ((lam : ℝ) : ℂ) := by simp only [lam]; push_cast; rfl
      rw [this, Complex.im_ofReal_mul]
    rw [h4] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun s _ => by rw [Complex.im_mul_ofReal, cdot_im]
  have hstab : ∀ g, ∀ u ∈ E, (ρ g).mulVec u ∈ E := by
    have hgen : ∀ g ∈ Subgroup.closure {s : G | ∃ a, IsRefl (ρ s) a}, ∀ u ∈ E, (ρ g).mulVec u ∈ E := by
      intro g hg
      have hrefl : ∀ s' ∈ refs ρ, ∀ u ∈ E, (ρ s').mulVec u ∈ E := by
        intro s' hs' u hu'
        by_cases h3 : cdot (rt ρ s') x = 0
        · intro s hs'' h4
          rw [hr.orth.dot']
          have h5 := refl_conj hr.orth (rt_spec hs'') s'⁻¹
          have h6 := refs_conj hr.orth hs'' s'⁻¹
          obtain ⟨k1, hk1⟩ := refl_prop (rt_spec h6) h5
          rw [hk1, smul_dotProduct, hu' _ h6 fun h7 => h4 ?_, smul_zero]
          have h8 : cdot ((ρ s'⁻¹).mulVec (rt ρ s)) x = 0 := by
            rw [hk1]
            have : cdot (k1 • rt ρ (s'⁻¹ * s * s'⁻¹⁻¹)) x = k1 * cdot (rt ρ (s'⁻¹ * s * s'⁻¹⁻¹)) x := by
              unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
            rw [this, h7, mul_zero]
          have h9 : cdot (rt ρ s') x = 0 := h3
          have r1 : rt ρ s' ⬝ᵥ (fun i => (x i).re) = 0 := by rw [← cdot_re, h9]; rfl
          have r2 : rt ρ s' ⬝ᵥ (fun i => (x i).im) = 0 := by rw [← cdot_im, h9]; rfl
          apply Complex.ext
          · rw [cdot_re, ← show (ρ s').mulVec (fun i => (x i).re) = fun i => (x i).re by rw [refl_apply (rt_spec hs'), r1, zero_smul, sub_zero], hr.orth.dot', ← cdot_re, h8]
          · rw [cdot_im, ← show (ρ s').mulVec (fun i => (x i).im) = fun i => (x i).im by rw [refl_apply (rt_spec hs'), r2, zero_smul, sub_zero], hr.orth.dot', ← cdot_im, h8]
        · rw [refl_apply (rt_spec hs'), hu' s' hs' h3, zero_smul, sub_zero]; exact hu'
      induction hg using Subgroup.closure_induction'' with
      | mem s hs' => exact hrefl s (mem_refs.2 hs')
      | inv_mem s hs' =>
        obtain ⟨b, hb⟩ := hs'
        refine hrefl s⁻¹ (mem_refs.2 ⟨b, hb.1, ?_⟩)
        rw [hr.orth.inv_eq, hb.2, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec]
      | one => intro u hu'; rw [map_one, Matrix.one_mulVec]; exact hu'
      | mul g1 g2 _ _ h3 h4 => intro u hu'; rw [map_mul, ← Matrix.mulVec_mulVec]; exact h3 _ (h4 _ hu')
    intro g
    exact hgen g (by rw [hr.gen]; trivial)
  have hE : E = ⊤ := by
    refine (hr.irred E hstab).resolve_left fun h3 => hw ?_
    rw [h3, Submodule.mem_bot] at hre him
    funext i
    exact Complex.ext (congrFun hre i) (congrFun him i)
  have hall : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 := by
    intro s hs'
    by_contra h3
    have h4 : rt ρ s ∈ E := by rw [hE]; trivial
    have h5 := h4 s hs' h3
    rw [(rt_spec hs').1] at h5
    norm_num at h5
  apply hx0
  funext i
  have h3 := casimir_c hr hr.pos hh x i
  rw [Finset.sum_eq_zero fun s hs' => by rw [hall s hs', zero_mul]] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h0

end Refl

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

section Fischer

variable {d : ℕ}

theorem co_add (p q : Po d) (s : Fin d →₀ ℕ) : (p + q).coeff s = p.coeff s + q.coeff s := rfl

end Fischer

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ MeasureTheory

open scoped ContDiff

/-- The standard `k`-simplex in barycentric coordinates. -/
def Smx (k : ℕ) : Set (Fin (k + 1) → ℝ) := {b | (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1}

/-- The subquotient `A / (A ∩ B)`. -/
abbrev SQ (V : Type) [AddCommGroup V] [Module ℂ V] (A B : Submodule ℂ V) : Type := A ⧸ B.submoduleOf A

/-- A smooth singular `k`-simplex in `X ⊆ ℂ^d`: a map from the standard simplex (barycentric coordinates `b_0, …, b_k`) to `X` that is the
restriction of a smooth map on `ℝ^(k+1)`. -/
@[ext] structure Smp {d : ℕ} (X : Set (Fin d → ℂ)) (k : ℕ) where
  toFun : Smx k → Fin d → ℂ
  smooth : ∃ g : (Fin (k + 1) → ℝ) → Fin d → ℂ, ContDiff ℝ ∞ g ∧ ∀ b : Smx k, toFun b = g b.1
  mem : ∀ b, toFun b ∈ X

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

variable {d : ℕ}

/-- The polynomial has real coefficients. -/
def RealPoly (p : Po d) : Prop := ∀ s, (p.coeff s).im = 0

section Exist

/-- Exponents of degree `k`. -/
abbrev Ex (d k : ℕ) : Type := {s : Fin d →₀ ℕ // s ∈ expo d k ∧ s.degree = k}

noncomputable instance (k : ℕ) : Fintype (Ex d k) := Fintype.ofInjective (fun s => (⟨s.1, s.2.1⟩ : {s // s ∈ expo d k})) fun a b h => Subtype.ext (by simpa using h)

/-- Complex conjugation of the coefficients. -/
noncomputable def cj : Po d →+* Po d := map (starRingEnd ℂ)

theorem cj_coeff (p : Po d) (s : Fin d →₀ ℕ) : (cj p).coeff s = (starRingEnd ℂ) (p.coeff s) := coeff_map _ _ _

theorem re_im (p : Po d) : ∃ a b : Po d, RealPoly a ∧ RealPoly b ∧ p = a + C Complex.I * b ∧ a = C (1 / 2 : ℂ) * (p + cj p) ∧
    b = C (-Complex.I / 2) * (p - cj p) := by
  refine ⟨_, _, ?_, ?_, ?_, rfl, rfl⟩
  · intro s
    rw [coeff_C_mul, co_add, cj_coeff, Complex.add_conj]
    simp
  · intro s
    rw [coeff_C_mul, show (p - cj p).coeff s = p.coeff s - (cj p).coeff s from rfl, cj_coeff, Complex.sub_conj]
    simp
  · have h1 : (C Complex.I * C (-Complex.I / 2) : Po d) = C (1 / 2) := by
      rw [← C_mul]; congr 1; linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    have h2 : (C (1 / 2) + C (1 / 2) : Po d) = 1 := by rw [← C_add, ← C_1]; norm_num
    linear_combination (-p) * h2 - (p - cj p) * h1

end Exist

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

/-- The affine level `F = 1`. -/
def Lev {d : ℕ} (F : Po d) : Set (Fin d → ℂ) := {x | eval x F = 1}

section Action

variable {G : Type} [Group G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- `(w, μ)` acts on `ℂ^n` by `x ↦ μ w x`. -/
noncomputable def actM (ρ : G →* Matrix (Fin n) (Fin n) ℝ) {t : ℕ} (a : G × rootsOfUnity (t + 1) ℂ) : Matrix (Fin n) (Fin n) ℂ := ((a.2 : ℂˣ) : ℂ) • cm (ρ a.1)

theorem actM_mul {t : ℕ} (a b : G × rootsOfUnity (t + 1) ℂ) : actM ρ (a * b) = actM ρ a * actM ρ b := by
  unfold actM
  rw [Prod.fst_mul, map_mul, cm_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1

end Action

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

open scoped TensorProduct

theorem cj_lsub {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Po n) : cj (lsub (cm B) p) = lsub (cm B) (cj p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    unfold cj
    rw [show lsub (cm B) (C a) = C a from (lsub (cm B)).commutes a, map_C, map_C]
    exact ((lsub (cm B)).commutes _).symm
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    have h1 : cj (X i : Po n) = X i := by unfold cj; exact map_X _ _
    rw [h1, lsub_X, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold cj
    rw [map_X, map_C]
    congr 2
    exact Complex.conj_ofReal _

section Real

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- Complex conjugation of the coordinates. -/
def cjv (x : Fin n → ℂ) : Fin n → ℂ := fun i => (starRingEnd ℂ) (x i)

theorem eval_cj (p : Po n) (x : Fin n → ℂ) : eval x (cj p) = (starRingEnd ℂ) (eval (cjv x) p) := by
  unfold cj
  rw [eval_map]
  have h1 := eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ) (cjv x) p
  have h2 : eval (cjv x) p = eval₂ (RingHom.id ℂ) (cjv x) p := rfl
  rw [h2, h1, RingHom.comp_id]
  congr 1
  funext i; exact (Complex.conj_conj _).symm

theorem cdot_cjv (a : Fin n → ℝ) (x : Fin n → ℂ) : cdot a (cjv x) = (starRingEnd ℂ) (cdot a x) := by
  unfold cdot cjv; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal]

theorem mulVec_cjv {m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℂ) : (cm M).mulVec (cjv x) = cjv ((cm M).mulVec x) := by
  funext i
  unfold cjv
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; congr 1; exact (Complex.conj_ofReal _).symm

theorem singular_cj {c : ℝ} {q : Po n} (h : Singular ρ (c : ℂ) q) : Singular ρ (c : ℂ) (cj q) := by
  intro x u hx
  have h1 := h (cjv x) (cjv u) fun s hs h0 => hx s hs (by rw [cdot_cjv] at h0; exact (map_eq_zero _).1 h0)
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [map_sum, map_mul, Complex.conj_ofReal, map_sum] at h2
  convert h2 using 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    · exact (Complex.conj_conj _).symm
    · rw [← eval_cj]; unfold cj; rw [← pderiv_map]
  · congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_div₀, map_sub, cdot_cjv, cdot_cjv, Complex.conj_conj, Complex.conj_conj, ← eval_cj, mulVec_cjv, ← eval_cj]

theorem singular_comb {c : ℂ} {p q : Po n} (hp : Singular ρ c p) (hq : Singular ρ c q) (a b : ℂ) : Singular ρ c (C a * p + C b * q) := by
  intro x u hx
  have h1 := hp x u hx
  have h2 := hq x u hx
  have e1 : ∑ j, u j * eval x (pderiv j (C a * p + C b * q)) = a * ∑ j, u j * eval x (pderiv j p) + b * ∑ j, u j * eval x (pderiv j q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, map_mul, map_mul, eval_C, eval_C]; ring
  rw [e1, h1, h2, mul_left_comm a, mul_left_comm b, ← mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_add, map_mul, eval_C]; ring

theorem inv_cj {p : Po n} (hp : InvPoly ρ p) : InvPoly ρ (cj p) := fun g => by
  rw [pact_eq, ← cj_lsub, ← pact_eq, hp g]

theorem inv_comb {p q : Po n} (hp : InvPoly ρ p) (hq : InvPoly ρ q) (a b : ℂ) : InvPoly ρ (C a * p + C b * q) := fun g => by
  have hC : ∀ c : ℂ, pact ρ g (C c) = C c := fun c => (pact ρ g).commutes c
  rw [map_add, map_mul, map_mul, hC, hC, hp g, hq g]

end Real

end N3LAST

end
