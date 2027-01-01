/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Strong.EigenSystems
public import Library.MilnorBase.ComplexReflection.Groups
public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

/-!
# The generic form of the strong parking conjecture, and the open set of the reduced systems

HAND PROOF. Let `W` be a finite real reflection group, `c` in `W` of order `h`, and `D = (m+1)h + 1`. (1) `open_only_zero`: let `g_i(v)` be forms whose coefficients are polynomial functions of `v`. By the Nullstellensatz they
have only the common zero `0` if and only if, for some degree `N`, the products of the `g_i(v)` with monomials span all forms of degree `N`. That is the condition that some square matrix of coefficients has a determinant that is
not `0`, so the set of these `v` is Zariski open. (2) `reduced_of_simple`: if the Jacobian determinant of `n` equations in `n` variables is not `0` at each common zero, then it is a unit of the quotient ring. So the differentials
of the coordinates vanish there, the ring is formally unramified over `ℂ`, and it is reduced. With the converse (`NRK1.not_reduced_of_singular`) a system of parameters `θ` has a reduced fixed scheme if and only if each fixed point
is simple (`reduced_iff`). (3) `good_iff`: add a variable `t`. The forms `θ_i - t^(D-1) x_i` and `det(∂θ/∂x - t^(D-1))` have only the zero `0` if and only if `θ` has only the zero `0` and all its fixed points are simple: a zero with
`t = 0` is a zero of `θ`, and a zero with `t ≠ 0` gives, after division by `t`, a fixed point that is not simple. (4) By (1) and (3) the set `R` of the reduced systems is Zariski open (`RR_open`). (5) The fixed sets of two systems in
`R` are in bijection, and the bijection commutes with `W` and with `exp(2πi/((m+1)h))` (`ComplexParking.good_iso`). So one system with a parking bijection gives one for each system in `R` (`iso_all`). (6) The Intermediate form
(`C86.unit_RHOINT`) gives such a system when `W` is irreducible and `c` is a Coxeter element. So the generic form holds (`unit_GSTRONG`), and `R` is open and not empty (`unit_RR_open`).

FIDELITY. This is a support file; it states no numbered result of the paper. `GenericStrong` is the Generic Strong Conjecture of Rhoades (arXiv 1504.06869) for real reflection groups, with `k = m + 1`.
`generic_of_intermediate` is one direction of Theorem 1.2 there, for each finite `W`. "Zariski open" (`ZOpen`) means: the set of the points at which some function of a given set of polynomial functions is not `0`.
-/

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace GSTRONG

section open_sets

variable (E : Type*) [AddCommGroup E] [Module ℂ E]

/-- the polynomial functions on a complex vector space: the algebra of functions that the linear forms generate -/
noncomputable def PolyFun : Subalgebra ℂ (E → ℂ) := Algebra.adjoin ℂ (Set.range fun φ : Module.Dual ℂ E => (φ : E → ℂ))

variable {E}

/-- Zariski open: the points at which some function of a set of polynomial functions is not 0 -/
def ZOpen (U : Set E) : Prop := ∃ S : Set (E → ℂ), (∀ f ∈ S, f ∈ PolyFun E) ∧ U = {v | ∃ f ∈ S, f v ≠ 0}

/-- a family of polynomials whose coefficients are polynomial functions -/
def CP {τ : Type*} (p : E → MvPolynomial τ ℂ) : Prop := ∀ b : τ →₀ ℕ, (fun v => (p v).coeff b) ∈ PolyFun E

variable {τ : Type*}

theorem CP.lin (L : E →ₗ[ℂ] MvPolynomial τ ℂ) : CP fun v => L v := fun b =>
  Algebra.subset_adjoin ⟨(lcoeff ℂ b).comp L, rfl⟩

theorem CP.const (p : MvPolynomial τ ℂ) : CP fun _ : E => p := fun b => (PolyFun E).algebraMap_mem (p.coeff b)

theorem CP.sub {p q : E → MvPolynomial τ ℂ} (hp : CP p) (hq : CP q) : CP fun v => p v - q v := fun b => by
  have h := (PolyFun E).sub_mem (hp b) (hq b)
  convert h using 1
  funext v; simp

theorem CP.sum {ι : Type*} (s : Finset ι) {p : ι → E → MvPolynomial τ ℂ} (hp : ∀ i ∈ s, CP (p i)) : CP fun v => ∑ i ∈ s, p i v := fun b => by
  have h := (PolyFun E).sum_mem (t := s) (f := fun i v => (p i v).coeff b) fun i hi => hp i hi b
  convert h using 1
  funext v; simp [Finset.sum_apply]

theorem CP.mul {p q : E → MvPolynomial τ ℂ} (hp : CP p) (hq : CP q) : CP fun v => p v * q v := fun b => by
  classical
  have h := (PolyFun E).sum_mem (t := Finset.HasAntidiagonal.antidiagonal b) (f := fun x v => (p v).coeff x.1 * (q v).coeff x.2)
    fun x _ => (PolyFun E).mul_mem (hp x.1) (hq x.2)
  convert h using 1
  funext v; simp [coeff_mul, Finset.sum_apply]

theorem CP.prod {ι : Type*} (s : Finset ι) {p : ι → E → MvPolynomial τ ℂ} (hp : ∀ i ∈ s, CP (p i)) : CP fun v => ∏ i ∈ s, p i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CP.const (E := E) (1 : MvPolynomial τ ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem CP.det {κ : Type*} [Fintype κ] [DecidableEq κ] {M : κ → κ → E → MvPolynomial τ ℂ} (h : ∀ i j, CP (M i j)) :
    CP fun v => (Matrix.of fun i j => M i j v).det := by
  simp only [det_apply', of_apply]
  exact CP.sum _ fun s _ => (CP.const _).mul (CP.prod _ fun i _ => h _ _)

theorem PolyFun.det {κ : Type*} [Fintype κ] [DecidableEq κ] {M : κ → κ → E → ℂ} (h : ∀ i j, M i j ∈ PolyFun E) :
    (fun v => (Matrix.of fun i j => M i j v).det) ∈ PolyFun E := by
  have h1 := (PolyFun E).sum_mem (t := (Finset.univ : Finset (Equiv.Perm κ))) (f := fun s v => ((Equiv.Perm.sign s : ℤ) : ℂ) * ∏ i, M (s i) i v)
    fun s _ => (PolyFun E).mul_mem ((PolyFun E).algebraMap_mem ((Equiv.Perm.sign s : ℤ) : ℂ))
      (by simpa [Finset.prod_fn] using (PolyFun E).prod_mem (t := Finset.univ) (f := fun i => M (s i) i) fun i _ => h _ _)
  convert h1 using 1
  funext v; simp [det_apply', Finset.sum_apply]

/-- the exponents of the degree `N` -/
abbrev Idx (τ : Type*) [Fintype τ] [DecidableEq τ] (N : ℕ) := {b : τ →₀ ℕ // b ∈ Finset.finsuppAntidiag (Finset.univ : Finset τ) N}

variable [Fintype τ] [DecidableEq τ]

theorem idx_deg {N : ℕ} {b : τ →₀ ℕ} : b ∈ Finset.finsuppAntidiag (Finset.univ : Finset τ) N ↔ b.degree = N := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]; simp

theorem eval_idx {q : MvPolynomial τ ℂ} {e : ℕ} (hq : q.IsHomogeneous e) {x : τ → ℂ} (h0 : eval x q = 0) (N : ℕ) :
    ∑ b : Idx τ N, eval x (monomial b.1 1) * q.coeff b.1 = 0 := by
  by_cases he : e = N
  · subst he
    rw [Finset.sum_coe_sort (Finset.finsuppAntidiag (Finset.univ : Finset τ) e) (fun b => eval x (monomial b 1) * q.coeff b)]
    rw [← h0, eval_eq]
    symm
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (Finset.sum_subset (fun b hb => ?_) fun b _ hb => ?_)
    · rw [eval_monomial, one_mul, mul_comm]; rfl
    · rw [idx_deg]; by_contra h; exact mem_support_iff.mp hb (hq.coeff_eq_zero h)
    · rw [notMem_support_iff.mp hb, mul_zero]
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [hq.coeff_eq_zero (by rw [idx_deg.mp b.2]; exact fun h => he h.symm), mul_zero]

/-- **the forms `g_i(v)` have only the common zero 0** is an open condition on `v`, if their coefficients are polynomial functions of `v` -/
theorem open_only_zero [Nonempty τ] {ι : Type} [Fintype ι] (g : ι → E → MvPolynomial τ ℂ) (d : ι → ℕ) (hg : ∀ i v, (g i v).IsHomogeneous (d i))
    (hcp : ∀ i, CP (g i)) : ZOpen {v | ∀ x : τ → ℂ, (∀ i, eval x (g i v) = 0) → x = 0} := by
  classical
  let V : (v : E) → ι × (τ →₀ ℕ) → (N : ℕ) → Idx τ N → ℂ := fun v a N b => (monomial a.2 1 * g a.1 v).coeff b.1
  refine ⟨{F | ∃ (N : ℕ) (f : Idx τ N → ι × (τ →₀ ℕ)), F = fun v => (Matrix.of fun b b' => V v (f b') N b).det}, ?_, ?_⟩
  · rintro _ ⟨N, f, rfl⟩
    exact PolyFun.det (M := fun b b' v => V v (f b') N b) fun b b' => (CP.const _).mul (hcp _) b.1
  · ext v
    constructor
    · intro hv
      set J : Ideal (MvPolynomial τ ℂ) := Ideal.span (Set.range fun i => g i v) with hJ
      have hr : ∀ k : τ, ∃ r : ℕ, (X k : MvPolynomial τ ℂ) ^ r ∈ J := fun k => by
        have : (X k : MvPolynomial τ ℂ) ∈ J.radical := by
          rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
          intro y hy
          have : y = 0 := hv y fun i => by
            simpa using MvPolynomial.mem_zeroLocus_iff.mp hy (g i v) (Ideal.subset_span ⟨i, rfl⟩)
          simp [this]
        exact this
      choose r hr using hr
      let N := ∑ k, r k
      have hmem : ∀ b : Idx τ N, (monomial b.1 1 : MvPolynomial τ ℂ) ∈ J := fun b => by
        obtain ⟨k, -, hk⟩ : ∃ k ∈ (Finset.univ : Finset τ), r k ≤ b.1 k :=
          Finset.exists_le_of_sum_le Finset.univ_nonempty (by rw [(Finset.mem_finsuppAntidiag.mp b.2).1])
        have e : (monomial b.1 1 : MvPolynomial τ ℂ) = monomial (b.1 - Finsupp.single k (r k)) 1 * X k ^ r k := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hk)]
        rw [e]; exact J.mul_mem_left _ (hr k)
      let π : MvPolynomial τ ℂ →ₗ[ℂ] (Idx τ N → ℂ) := LinearMap.pi fun b => lcoeff ℂ b.1
      have hπ : ∀ a, π (monomial a.2 1 * g a.1 v) = V v a N := fun a => rfl
      have hs : ∀ p ∈ J, π p ∈ Submodule.span ℂ (Set.range fun a => V v a N) := fun p hp => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
        rw [map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [(c i).as_sum, Finset.sum_mul, map_sum]
        refine Submodule.sum_mem _ fun s _ => ?_
        have : (monomial s ((c i).coeff s) : MvPolynomial τ ℂ) * g i v = (c i).coeff s • (monomial s 1 * g i v) := by
          rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
        rw [this, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, s), hπ (i, s)⟩)
      have htop : Submodule.span ℂ (Set.range fun a => V v a N) = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun ℂ (Idx τ N)).span_eq, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        have : π (monomial b.1 1) = Pi.basisFun ℂ (Idx τ N) b := by
          funext b'
          rw [Pi.basisFun_apply, Pi.single_apply]
          change (monomial b.1 (1 : ℂ)).coeff b'.1 = _
          rw [coeff_monomial]
          exact if_congr ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩ rfl rfl
        rw [← this]; exact hs _ (hmem b)
      obtain ⟨κ, a, -, ha, hli⟩ := exists_linearIndependent' ℂ fun a => V v a N
      let B : Basis κ ℂ (Idx τ N → ℂ) := Basis.mk hli (by rw [ha, htop])
      let e : Idx τ N ≃ κ := (Pi.basisFun ℂ (Idx τ N)).indexEquiv B
      refine ⟨_, ⟨N, a ∘ e, rfl⟩, ?_⟩
      have h1 : LinearIndependent ℂ (Matrix.of fun b b' : Idx τ N => V v ((a ∘ e) b') N b).col := hli.comp e e.injective
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp h1)).ne_zero
    · rintro ⟨_, ⟨N, f, rfl⟩, hdet⟩ x hx
      have h1 : (fun b : Idx τ N => eval x (monomial b.1 1)) = 0 := by
        refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun b' => ?_)
        have hq : (monomial (f b').2 1 * g (f b').1 v).IsHomogeneous ((f b').2.degree + d (f b').1) :=
          (isHomogeneous_monomial _ rfl).mul (hg _ _)
        exact eval_idx hq (by rw [map_mul, hx, mul_zero]) N
      funext k
      have h2 := congrFun h1 ⟨Finsupp.single k N, idx_deg.mpr (by simp)⟩
      simp only [eval_monomial, one_mul, Pi.zero_apply] at h2
      rw [Finsupp.prod_single_index (by simp)] at h2
      by_contra h3
      exact pow_ne_zero N h3 h2

end open_sets

end GSTRONG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace GSTRONG

variable {n : ℕ}

section kaehler

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra (MvPolynomial (Fin n) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A]

/-- the differential of a polynomial in a quotient ring -/
theorem D_poly (f : MvPolynomial (Fin n) ℂ) : KaehlerDifferential.D ℂ A (algebraMap (MvPolynomial (Fin n) ℂ) A f) =
    ∑ j, algebraMap (MvPolynomial (Fin n) ℂ) A (pderiv j f) • KaehlerDifferential.D ℂ A (algebraMap (MvPolynomial (Fin n) ℂ) A (X j)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : algebraMap (MvPolynomial (Fin n) ℂ) A (C a) = algebraMap ℂ A a := by
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) A]; rfl
    rw [this, Derivation.map_algebraMap]; simp
  | add p q hp hq => simp only [map_add, add_smul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp

end kaehler

theorem lin_zero {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {J : Matrix (Fin n) (Fin n) A} {u : A} (hu : u * J.det = 1) {ω : Fin n → N}
    (h : ∀ i, ∑ j, J i j • ω j = 0) (k : Fin n) : ω k = 0 := by
  have h1 : ∑ i, J.adjugate k i • ∑ j, J i j • ω j = 0 := Finset.sum_eq_zero fun i _ => by rw [h, smul_zero]
  simp only [Finset.smul_sum, smul_smul] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, J.adjugate_mul, Matrix.smul_apply, Matrix.one_apply] at h1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm]) (by simp)] at h1
  rw [← one_smul A (ω k), ← hu, mul_smul]
  have : J.det • ω k = 0 := by simpa using h1
  rw [this, smul_zero]

/-- a square system whose zeros are all simple has a reduced quotient ring -/
theorem reduced_of_simple {F : Fin n → MvPolynomial (Fin n) ℂ}
    (h : ∀ x, (∀ i, eval x (F i) = 0) → (Matrix.of fun i j => eval x (pderiv j (F i))).det ≠ 0) :
    IsReduced (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range F)) := by
  classical
  set I := Ideal.span (Set.range F) with hI
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun i j => pderiv j (F i)
  have hev : ∀ x, eval x M.det = (Matrix.of fun i j => eval x (pderiv j (F i))).det := fun x => by rw [RingHom.map_det]; rfl
  have htop : (1 : MvPolynomial (Fin n) ℂ) ∈ I ⊔ Ideal.span {M.det} := by
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ (I ⊔ Ideal.span {M.det}).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      exfalso
      have h2 : ∀ p ∈ I ⊔ Ideal.span {M.det}, eval y p = 0 := fun p hp => by simpa using MvPolynomial.mem_zeroLocus_iff.mp hy p hp
      refine h y (fun i => h2 _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))) ?_
      rw [← hev]; exact h2 _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨k, hk⟩ := h1
    simpa using hk
  let q := algebraMap (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I)
  have hq : ∀ f ∈ I, q f = 0 := fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr hf
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hu : q u * q M.det = 1 := by rw [← map_mul, ← map_one q, ← hab, map_add, hq a ha, zero_add]
  let ω : Fin n → Ω[(MvPolynomial (Fin n) ℂ ⧸ I)⁄ℂ] := fun j => KaehlerDifferential.D ℂ _ (q (X j))
  have hrel : ∀ i, ∑ j, q (M i j) • ω j = 0 := fun i => by
    refine (D_poly (A := MvPolynomial (Fin n) ℂ ⧸ I) (F i)).symm.trans ?_
    change KaehlerDifferential.D ℂ _ (q (F i)) = 0
    rw [hq _ (Ideal.subset_span ⟨i, rfl⟩), map_zero]
  have hω : ∀ k, ω k = 0 := lin_zero (J := M.map q) (u := q u) (by rw [show (M.map q).det = q M.det from (RingHom.map_det q M).symm, hu]) hrel
  have : Subsingleton Ω[(MvPolynomial (Fin n) ℂ ⧸ I)⁄ℂ] := by
    rw [← Submodule.subsingleton_iff (MvPolynomial (Fin n) ℂ ⧸ I), ← subsingleton_iff_bot_eq_top, eq_comm,
      ← KaehlerDifferential.span_range_derivation ℂ (MvPolynomial (Fin n) ℂ ⧸ I), Submodule.span_eq_bot]
    rintro _ ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine (D_poly (A := MvPolynomial (Fin n) ℂ ⧸ I) f).trans (Finset.sum_eq_zero fun j _ => ?_)
    change _ • ω j = 0
    rw [hω, smul_zero]
  have : Algebra.FormallyUnramified ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := ⟨inferInstance⟩
  exact Algebra.FormallyUnramified.isReduced_of_field ℂ (MvPolynomial (Fin n) ℂ ⧸ I)

/-- the forms `θ_i - t^(D-1) x_i` and `det(∂θ/∂x - t^(D-1))`; `t` is the variable `none` -/
noncomputable def GG (D : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) : Option (Fin n) → MvPolynomial (Option (Fin n)) ℂ
  | some i => rename some (θ i) - X none ^ (D - 1) * X (some i)
  | none => (Matrix.of fun i j => rename some (pderiv j (θ i)) - X none ^ (D - 1) * C (if i = j then (1 : ℂ) else 0)).det

/-- the degrees of the forms -/
def dg (n D : ℕ) : Option (Fin n) → ℕ
  | some _ => D
  | none => n * (D - 1)

theorem GG_hom {D : ℕ} (hD : 1 ≤ D) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : ∀ i, (θ i).IsHomogeneous D) (i : Option (Fin n)) :
    (GG D θ i).IsHomogeneous (dg n D i) := by
  have ht : (X none ^ (D - 1) : MvPolynomial (Option (Fin n)) ℂ).IsHomogeneous (D - 1) := by simpa using (isHomogeneous_X ℂ (none : Option (Fin n))).pow (D - 1)
  cases i with
  | some i =>
    refine IsHomogeneous.sub ((hθ i).rename_isHomogeneous) ?_
    have := ht.mul (isHomogeneous_X ℂ (some i))
    rwa [Nat.sub_add_cancel hD] at this
  | none =>
    rw [GG, dg, det_apply']
    refine IsHomogeneous.sum _ _ _ fun s _ => ?_
    have h1 : (∏ i, (Matrix.of fun i j => rename some (pderiv j (θ i)) - X none ^ (D - 1) * C (if i = j then (1 : ℂ) else 0) :
        Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n)) ℂ)) (s i) i).IsHomogeneous (∑ _i : Fin n, (D - 1)) := by
      refine IsHomogeneous.prod _ _ _ fun i _ => ?_
      refine IsHomogeneous.sub ((hθ _).pderiv.rename_isHomogeneous) ?_
      simpa using ht.mul (isHomogeneous_C (Option (Fin n)) (if s i = i then (1 : ℂ) else 0))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 := (isHomogeneous_C (Option (Fin n)) ((Equiv.Perm.sign s : ℤ) : ℂ)).mul h1
    simpa using h2

theorem eval_some (D : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) (y : Option (Fin n) → ℂ) (i : Fin n) :
    eval y (GG D θ (some i)) = eval (fun i => y (some i)) (θ i) - y none ^ (D - 1) * y (some i) := by
  simp only [GG, map_sub, eval_rename, map_mul, map_pow, eval_X]; rfl

theorem eval_none (D : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) (y : Option (Fin n) → ℂ) :
    eval y (GG D θ none) = (Matrix.of fun i j => eval (fun i => y (some i)) (pderiv j (θ i)) - y none ^ (D - 1) * (if i = j then 1 else 0)).det := by
  change eval y (Matrix.det _) = _
  rw [RingHom.map_det]; congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, map_sub, eval_rename, map_mul, map_pow, eval_X, eval_C]; rfl

theorem jac_eq (θ : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (Matrix.of fun i j => eval x (pderiv j (θ i - X i))) = Matrix.of fun i j => eval x (pderiv j (θ i)) - (if i = j then 1 else 0) := by
  ext i j
  simp only [of_apply, map_sub, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem good_iff {D : ℕ} (hD : 2 ≤ D) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : ∀ i, (θ i).IsHomogeneous D) :
    (∀ y, (∀ i, eval y (GG D θ i) = 0) → y = 0) ↔ (∀ x, (∀ i, eval x (θ i) = 0) → x = 0) ∧
      ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx h0 => ?_⟩
    · by_contra hne
      have h1 := h (fun o => o.elim 0 x) fun i => by
        cases i with
        | some i => rw [eval_some]; simp only [Option.elim]; rw [show (fun i => x i) = x from rfl, hx i, zero_pow (by omega)]; simp
        | none =>
          rw [eval_none]
          refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hne, funext fun i => ?_⟩
          have h2 := congrArg (eval x) (hθ i).sum_X_mul_pderiv
          simp only [map_sum, map_mul, eval_X, map_nsmul, hx i, smul_zero] at h2
          simp only [mulVec, dotProduct, of_apply, Option.elim, zero_pow (show D - 1 ≠ 0 by omega), zero_mul, sub_zero, Pi.zero_apply]
          rw [← h2]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      exact hne (funext fun i => congrFun h1 (some i))
    · have h1 := h (fun o => o.elim 1 x) fun i => by
        cases i with
        | some i =>
          have := hx i
          rw [map_sub, eval_X] at this
          rw [eval_some]; simpa using this
        | none =>
          rw [jac_eq] at h0
          rw [eval_none]; simpa using h0
      exact one_ne_zero (congrFun h1 none)
  · rintro ⟨h1, h2⟩ y hy
    by_cases ht : y none = 0
    · have h3 := h1 (fun i => y (some i)) fun i => by
        have := hy (some i)
        rw [eval_some, ht, zero_pow (by omega), zero_mul, sub_zero] at this; exact this
      funext o; cases o with
      | none => exact ht
      | some i => exact congrFun h3 i
    · exfalso
      set t := y none with htdef
      set x : Fin n → ℂ := fun i => y (some i) with hxdef
      have hx : ∀ i, eval x (θ i) = t ^ (D - 1) * x i := fun i => by
        have := hy (some i); rw [eval_some] at this; exact sub_eq_zero.mp this
      have e1 : t ^ D = t ^ (D - 1) * t := by rw [← pow_succ]; congr 1; omega
      have hp : t ^ (D - 1) ≠ 0 := pow_ne_zero _ ht
      refine h2 (t⁻¹ • x) (fun i => ?_) ?_
      · rw [map_sub, eval_X, NCL.Dat.hom_eval (hθ i), hx, inv_pow, e1, Pi.smul_apply, smul_eq_mul]
        field_simp; ring
      · have h3 := hy none
        rw [eval_none] at h3
        rw [jac_eq]
        have e : (Matrix.of fun i j => eval (t⁻¹ • x) (pderiv j (θ i)) - (if i = j then (1 : ℂ) else 0)) =
            (t ^ (D - 1))⁻¹ • (Matrix.of fun i j => eval x (pderiv j (θ i)) - t ^ (D - 1) * (if i = j then 1 else 0)) := by
          ext i j
          rw [Matrix.smul_apply, of_apply, of_apply, NCL.Dat.hom_eval (hθ i).pderiv, inv_pow, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
        rw [e, det_smul]
        exact mul_eq_zero_of_right _ h3

end GSTRONG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace GSTRONG

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- `Hom_W(V*, C[V]_D)`: the `W`-equivariant homogeneous polynomial maps `Θ = (θ_1, ..., θ_n)` of degree `D` (the zero map is one of them) -/
noncomputable def HomW (D : ℕ) : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {θ | (∀ i, (θ i).IsHomogeneous D) ∧
    ∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (C86.cM W w *ᵥ x) (θ i) = ∑ j, C86.cM W w i j * eval x (θ j)}
  add_mem' := fun {a b} ha hb => ⟨fun i => (ha.1 i).add (hb.1 i), fun w x i => by
    simp only [Pi.add_apply, map_add, ha.2, hb.2, mul_add, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun i => isHomogeneous_zero _ _ _, fun w x i => by simp⟩
  smul_mem' := fun a θ h => ⟨fun i => by
      rw [Pi.smul_apply, smul_eq_C_mul]; simpa using (isHomogeneous_C (Fin n) a).mul (h.1 i), fun w x i => by
    simp only [Pi.smul_apply, smul_eval, h.2, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring⟩

/-- the set `R` of the source: `Θ` is a homogeneous system of parameters and the scheme `V^Θ`, cut out by `(Θ - x)`, is reduced -/
def RR (D : ℕ) : Set (HomW W D) :=
  {Θ | (∀ x, (∀ i, eval x (Θ.1 i) = 0) → x = 0) ∧ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal Θ.1)}

/-- an equivariant bijection from `V^Θ` onto the noncrossing parking functions, `k = m + 1`, `ω = exp(2 π i/(k h))` -/
def ParkIso (c : W) (m : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (C86.VT θ) (C86.RPark W c (m + 1)) ∧
    (∀ (w : W), ∀ x ∈ C86.VT θ, C86.cM W w *ᵥ x ∈ C86.VT θ ∧ Φ (C86.cM W w *ᵥ x) = C86.Ract W w (Φ x)) ∧
    (∀ x ∈ C86.VT θ, Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • x ∈ C86.VT θ ∧
      Φ (Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • x) = C86.Rgen W c (Φ x))

/-- **the Generic Strong Conjecture of Rhoades** for `W`, `c`, `k = m + 1` -/
def GenericStrong (c : W) (m : ℕ) : Prop :=
  (∀ Θ ∈ RR W ((m + 1) * orderOf c + 1), ParkIso W c m Θ.1) ∧
    ∃ U : Set (HomW W ((m + 1) * orderOf c + 1)), ZOpen U ∧ U.Nonempty ∧ U ⊆ RR W ((m + 1) * orderOf c + 1)

variable {W}

/-- for a system of parameters, reduced means that each fixed point is simple -/
theorem reduced_iff {D : ℕ} (hD : 2 ≤ D) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : ∀ i, (θ i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0) :
    IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) ↔ ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0 :=
  ⟨fun h _ hx hd => NRK1.not_reduced_of_singular (NRK1.fix_finite hD θ hθ h0) hx hd h, fun h => reduced_of_simple h⟩

theorem mem_RR {D : ℕ} (hD : 2 ≤ D) (Θ : HomW W D) : Θ ∈ RR W D ↔ ∀ y, (∀ i, eval y (GG D Θ.1 i) = 0) → y = 0 := by
  rw [good_iff hD Θ.2.1]
  exact and_congr_right fun h0 => reduced_iff hD Θ.2.1 h0

/-- **`R` itself is Zariski open** in `Hom_W(V*, C[V]_D)` -/
theorem RR_open {D : ℕ} (hD : 2 ≤ D) : ZOpen (RR W D) := by
  have e : RR W D = {Θ | ∀ y, (∀ i, eval y (GG D Θ.1 i) = 0) → y = 0} := Set.ext fun Θ => mem_RR hD Θ
  rw [e]
  refine open_only_zero (fun i (Θ : HomW W D) => GG D Θ.1 i) (dg n D) (fun i Θ => GG_hom (by omega) Θ.2.1 i) fun i => ?_
  have pr : ∀ i, CP fun Θ : HomW W D => rename (some : Fin n → Option (Fin n)) (Θ.1 i) := fun i =>
    CP.lin ((rename (R := ℂ) (some : Fin n → Option (Fin n))).toLinearMap.comp ((LinearMap.proj i).comp (HomW W D).subtype))
  have pd : ∀ i j, CP fun Θ : HomW W D => rename (some : Fin n → Option (Fin n)) (pderiv j (Θ.1 i)) := fun i j =>
    CP.lin ((rename (R := ℂ) (some : Fin n → Option (Fin n))).toLinearMap.comp ((pderiv j).toLinearMap.comp ((LinearMap.proj i).comp (HomW W D).subtype)))
  cases i with
  | some i => exact (pr i).sub (CP.const _)
  | none => exact CP.det fun i j => (pd i j).sub (CP.const _)

variable (W)

/-- `W` as a group of complex matrices -/
noncomputable def cρ : W →* GL (Fin n) ℂ :=
  MonoidHom.toHomUnits { toFun := fun w => NCL.cmat w.1, map_one' := NCL.cmat_one, map_mul' := NCL.cmat_mul }

variable {W}

theorem cρ_coe (w : W) : ((cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = C86.cM W w := (C86.cM_eq w).symm

theorem VT_eq (θ : Fin n → MvPolynomial (Fin n) ℂ) : C86.VT θ = ComplexParking.VT θ := by
  ext x; simp [C86.VT, ComplexParking.VT, sub_eq_zero]

theorem good_of {D : ℕ} {θ : Fin n → MvPolynomial (Fin n) ℂ} (h1 : θ ∈ HomW W D) (h0 : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0)
    (h2 : ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) : ComplexParking.IsGoodMap (cρ W).range D θ where
  hom := h1.1
  zero := h0
  equiv := by
    rintro ⟨_, w, rfl⟩ x
    funext i
    change eval (((cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (θ i) = (((cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun s => eval x (θ s)) i
    rw [cρ_coe, h1.2]; rfl
  simple := fun x hx => h2 x (by rw [VT_eq]; exact hx)

/-- the parking set of one good map is that of each good map -/
theorem iso_all {c : W} (hc : 1 ≤ orderOf c) {m : ℕ} {θ θ' : Fin n → MvPolynomial (Fin n) ℂ}
    (hθ : ComplexParking.IsGoodMap (cρ W).range ((m + 1) * orderOf c + 1) θ) (hθ' : ComplexParking.IsGoodMap (cρ W).range ((m + 1) * orderOf c + 1) θ')
    (h : ParkIso W c m θ) : ParkIso W c m θ' := by
  obtain ⟨Φ, h1, h2, h3⟩ := h
  have hk : 1 ≤ m + 1 := by omega
  obtain ⟨f, f1, f2, f3⟩ := ComplexParking.good_iso hk hc hθ' hθ
  rw [← VT_eq, ← VT_eq] at f1
  rw [← VT_eq] at f2 f3
  have eo : ComplexParking.om (m + 1) (orderOf c) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) := rfl
  have f2' : ∀ w : W, ∀ x ∈ C86.VT θ', f (C86.cM W w *ᵥ x) = C86.cM W w *ᵥ f x := fun w x hx => by
    have := f2 ⟨cρ W w, w, rfl⟩ x hx
    change f (((cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = ((cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ f x at this
    rwa [cρ_coe] at this
  have self : ∀ x ∈ C86.VT θ', (fun s => eval x (θ' s)) = x := fun x hx => by rw [VT_eq] at hx; exact funext hx
  refine ⟨fun x => Φ (f x), h1.comp f1, fun w x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [VT_eq]; intro i
    have := congrFun (hθ'.equiv ⟨cρ W w, w, rfl⟩ x) i
    change eval (((cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (θ' i) = (((cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun s => eval x (θ' s)) i at this
    rwa [cρ_coe, self x hx] at this
  · simp only [f2' w x hx]; exact (h2 w _ (f1.1 hx)).2
  · rw [VT_eq, ← eo]; intro i
    have := congrFun (ComplexParking.good_equiv hk hc hθ' 1 1 x) i
    simp only [zpow_one, ComplexParking.mat_one, one_mulVec] at this
    rw [this, self x hx]
  · rw [← eo]; simp only [f3 x hx]; exact (h3 _ (f1.1 hx)).2

/-- **Theorem 1.2 of Rhoades** (arXiv 1504.06869), one direction, for every finite `W`: the Intermediate form gives the Generic Strong form -/
theorem generic_of_intermediate [Finite W] {c : W} {m : ℕ} (h : C86.Intermediate W c m) : GenericStrong W c m := by
  have hc : 1 ≤ orderOf c := orderOf_pos c
  have hD : 2 ≤ (m + 1) * orderOf c + 1 := by have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) hc; omega
  obtain ⟨θ, a, z, -, e, -, s, i⟩ := h
  have hmem : θ ∈ HomW W ((m + 1) * orderOf c + 1) := ⟨a, e⟩
  refine ⟨fun Θ hΘ => iso_all hc (good_of hmem z s) (good_of Θ.2 hΘ.1 ((reduced_iff hD Θ.2.1 hΘ.1).mp hΘ.2)) i,
    RR W _, RR_open hD, ⟨⟨θ, hmem⟩, z, (reduced_iff hD a z).mpr s⟩, subset_rfl⟩

/-- **the Generic Strong Conjecture of Rhoades holds** for every finite irreducible real reflection group, every Coxeter element and every `k = m + 1` -/
theorem unit_GSTRONG {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ) (hW : NCCount.IsFinIrrRefl W)
    (hc : NCCount.IsCoxeterElt W c) : GenericStrong W c m := by
  have : Finite W := hW.1
  exact generic_of_intermediate (C86.unit_RHOINT _ W c m hW hc)

/-- the set `R` is Zariski open, and it is not empty -/
theorem unit_RR_open {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ) (hW : NCCount.IsFinIrrRefl W)
    (hc : NCCount.IsCoxeterElt W c) : ZOpen (RR W ((m + 1) * orderOf c + 1)) ∧ (RR W ((m + 1) * orderOf c + 1)).Nonempty := by
  have : Finite W := hW.1
  have hc' : 1 ≤ orderOf c := orderOf_pos c
  have hD : 2 ≤ (m + 1) * orderOf c + 1 := by have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) hc'; omega
  obtain ⟨-, U, -, ⟨Θ, hU⟩, hsub⟩ := unit_GSTRONG W c m hW hc
  exact ⟨RR_open hD, Θ, hsub hU⟩

end GSTRONG

end
