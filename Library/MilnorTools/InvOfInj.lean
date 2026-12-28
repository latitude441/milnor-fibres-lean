/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.TkConvex
import Library.MilnorTools.RootDescend

/-!
# The normal form of the flat map of an even level at a flat

HAND PROOF. `Q` is the equivariant flat map of the even level `m`, homogeneous of the degree `(m/2) h + 1`. `z₀` is a point whose mirrors are those of the parabolic group with the components `P j`; `T_j` is the projection to the span of the component `j`, `ν_j = (m/2) h_j`, and `p = ∑ T_j`.
(1) `hom_poly`, `IsQ.poly`, `IsQ.toSys`: `Q` is a polynomial map. It solves the Hessian system with the poles at the mirrors, and `det dQ` is a constant times the product of the `m`-th powers of the roots.
(2) Let `G_i(y, v)` be the coefficient of `t^i` in `Q(y + t v)`. `lead`: if `T G_i = 0` for `1 ≤ i < k`, then `T G_k` solves the system with only the poles through `y`. `Loc.first`: then `T G_k(y, v)` depends on `T v` only. `Loc.low`: with Euler's relation the system gives `(k - 1 - ν) T dG_k = 0`, so `T_j G_i = 0` for `1 ≤ i ≤ ν_j`.
(3) `Good.det0`: the scaled differential `q dQ + ∑ t^(-ν_j) T_j dQ` at `y + t v`, `q = 1 - p`, is a polynomial in `t`. Its determinant is found from (1), since the powers of `t` cancel (`Loc.rank`, `det_At`), and it is not `0` at `t = 0`.
(4) `Good.vf`: so the vector field `(dQ)⁻¹ ∑ (ν_j + 1) T_j Q` is `t v + O(t²)` at `y + t v`, `v` in the image of `p`. `Good.dvd_comp`: the component of `Q` along a local root `b` is divisible by `b^(m+1)`; raise the power step by step, by the order of `Q` along lines at points on the mirror of `b` only. `Good.ND`: then, by Cramer's rule, the field is `N/D` with polynomials and `D(y) ≠ 0`.
(5) `linearize`: a field `N/D` with the expansion in (4) is linear in a chart `Ψ` with `dΨ = 1`. The curves `γ(t) = q σ(t) + t p σ(t)` with `t γ' = (N/D)(γ)` are found from an integral equation for `σ` in the space of continuous functions on `[0,1]`, by the inverse function theorem.
(6) `nf_abs`: along `γ` the vector `t^(-d_j) T_j Q(γ(t))`, `d_j = ν_j + 1`, and `q Q(γ(t))` are constant. The limits at `t = 0` and `t = 1` give `T_j Q(Ψ s) = c_j(q s) F_j(s)`, `F_j` the leading part. With an analytic `d_j`-th root of `c_j` this is `F_j` at a new point, and the map to this point is the normal form `Θ`.
(7) `shape`: the leading part `T_j G_{d_j}` solves the system of the component, is homogeneous and equivariant, and so is a multiple of the flat map `Q'_j` of the component. `lead_ne`: the factor is not `0`. `ex_nc` puts (3) to (7) together.
(8) `lift_uniq`, `nr_uniq`: two normal forms with the same scalars agree near `z₀`. Their difference quotients at points `z₀ + t u'`, `u'` near a regular direction `u`, are near one point where `Q'_j` is injective, so the forms agree on an open set, and they are analytic. Uniqueness gives the equivariance (`nr_equi`) and the reality (`nr_real`).
(9) `c_pos`: at a real point of the closed chamber move in the direction `ρ`; the signs of `Q` and of `Q'_j` on the open chamber show that the factor `c_j` is real and positive, so it has a positive root. `unitProof_NFORM` collects the four parts of `UNIT_NFORM`.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.all false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

namespace NFORM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open POLYM (Rg)

open CLHREAL (wC PR)

open FUSSLINK (pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the degree `d = (m/2) h + 1` of the flat map (`EVEN.deg`) -/
noncomputable def deg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℕ := m / 2 * χ.order + 1

/-- the open chamber (`EVEN.Cham`) -/
def Cham (M : CoxeterMatrix B) : Set (B → ℂ) := {z | ∃ v : B → ℝ, (z = fun i => (v i : ℂ)) ∧ ∀ j, 0 < (pr M (simpleRoot j) z).re}

/-- the sign `ε_j`: `1` at the colour `0`, `(-1)^(m/2)` at the colour `1` (`EVEN.ep`) -/
noncomputable def ep {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (j : B) : ℝ := if χ.colour j then (-1) ^ (m / 2) else 1

/-- **`Q` is the equivariant flat map of the even level `m`** (field for field `EVEN.IsQ` of GOAL-EVEN) -/
structure IsQ (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop where
  ana : ∀ z, AnalyticAt ℂ Q z
  hom : ∀ (c : ℂ) z, Q (c • z) = c ^ deg χ m • Q z
  grow : ∃ δ : ℝ, 0 < δ ∧ ∀ z, δ * ‖z‖ ^ deg χ m ≤ ‖Q z‖
  equi : ∀ (g : W) z, Q (wC cs g z) = wC cs g (Q z)
  real : ∀ z, Q (fun i => (starRingEnd ℂ) (z i)) = fun i => (starRingEnd ℂ) (Q z i)
  inv : ∀ z, (fderiv ℂ Q z).IsInvertible ↔ z ∈ Rg cs
  sol : ∀ z₀ ∈ Rg cs, ∀ f, IsSolm cs χ m f z₀ ↔ ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * Q z i
  chm : ∀ z ∈ Cham M, ∀ j, 0 < ep χ m j * (pr M (simpleRoot j) (Q z)).re

/-- `π` is the orthogonal projection of `V_ℂ` onto the span `V_K` of the simple roots of `K`, written in the basis of these roots: `(α_i, π z) = (α_i, z)` for `i ∈ K` -/
def IsProj (M : CoxeterMatrix B) (K : Set B) (π : (B → ℂ) →L[ℂ] (K → ℂ)) : Prop :=
  ∀ (i : K) z, pr (F13.restrictMatrix M K) (simpleRoot i) (π z) = pr M (simpleRoot i.1) z

open Classical in
/-- the inclusion of `V_K` in `V_ℂ`: extension by zero in the coordinates of the simple roots -/
noncomputable def inc (K : Set B) (v : K → ℂ) : B → ℂ := fun i => if h : i ∈ K then v ⟨i, h⟩ else 0

/-- **THE NORMAL FORM AT `z₀`**: `Θ` is a local chart of `V_ℂ` at `z₀` that carries the flat map `Q` to `id_Y × ∏_j Q'_j`. The group of `z₀` is `W_(I-N)`, with the components `P j`; `Y` = the vectors orthogonal to `α_i`, `i ∉ N`; `π j` = the projection to the span of the component `P j`; `Q' j` = the flat map of the component. -/
structure IsNF (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (N : Finset B) {r : ℕ} (P : Fin r → Set B) (π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)) (Q' : ∀ j, (P j → ℂ) → P j → ℂ)
    (z₀ : B → ℂ) (Θ : (B → ℂ) → B → ℂ) (lam : Fin r → ℂ) : Prop where
  /-- `Θ` is holomorphic near `z₀`, `Θ(z₀) = Q(z₀)`, and `dΘ(z₀)` is invertible -/
  ana : AnalyticAt ℂ Θ z₀
  val : Θ z₀ = Q z₀
  inv : (fderiv ℂ Θ z₀).IsInvertible
  /-- on each component `Q` is the flat map of the component -/
  comp : ∀ j, ∀ᶠ z in 𝓝 z₀, π j (Q z) = Q' j (π j (Θ z))
  /-- along `Y` it is the identity: `(u, Q z) = (u, Θ z)` for each vector `u` of `Y` -/
  flat : ∀ᶠ z in 𝓝 z₀, ∀ u : B →₀ ℝ, (∀ i, i ∉ N → F16.CoxeterMatrix.geometricForm M (simpleRoot i) u = 0) → pr M u (Q z) = pr M u (Θ z)
  /-- `Θ` commutes with the group of `z₀` -/
  equi : ∀ g ∈ F13.parabolic cs {i | i ∉ N}, ∀ᶠ z in 𝓝 z₀, Θ (wC cs g z) = wC cs g (Θ z)
  /-- `dΘ(z₀)` is a scalar, not 0, on the span of each component -/
  der : ∀ j, lam j ≠ 0 ∧ ∀ v : P j → ℂ, fderiv ℂ Θ z₀ (inc (P j) v) = lam j • inc (P j) v

/-- `Θ` commutes near `z₀` with the complex conjugation, and the scalars of `dΘ(z₀)` are positive -/
def IsRealNF (z₀ : B → ℂ) (Θ : (B → ℂ) → B → ℂ) {r : ℕ} (lam : Fin r → ℂ) : Prop :=
  (∀ᶠ z in 𝓝 z₀, Θ (fun i => (starRingEnd ℂ) (z i)) = fun i => (starRingEnd ℂ) (Θ z i)) ∧ ∀ j, 0 < (lam j).re ∧ (lam j).im = 0

end Defs

/-- **THE NORMAL FORM OF THE FLAT MAP OF AN EVEN LEVEL `m` AT A FLAT.** `W` finite irreducible, `m ≥ 2` even, `Q` its flat map; `N` a set of nodes, `P j` the components of its complement; `z₀` a point of `V_ℂ` whose mirrors are exactly those of the roots of `W_(I-N)`. (Each point of `V_ℂ` is of this kind up to `W`.)
(1) The projections `π j` exist. (2) For all flat maps `Q'_j` of the components there is a normal form `Θ` at `z₀`. (3) If `z₀` is a real point of the closed chamber, `Θ` can be taken real, with positive scalars. (4) `Θ` is determined near `z₀` by the scalars. -/
def UNIT_NFORM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m → ∀ Q, IsQ cs χ m Q →
    ∀ (N : Finset B) (r : ℕ) (P : Fin r → Set B), Comps M N P →
      (∃ π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ), ∀ j, IsProj M (P j) (π j)) ∧
      ∀ π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ), (∀ j, IsProj M (P j) (π j)) → ∀ Q' : ∀ j, (P j → ℂ) → P j → ℂ, (∀ j, IsQ (pcs cs (P j)) (pchi χ (P j)) m (Q' j)) →
        ∀ z₀ : B → ℂ, (∀ b ∈ PR cs, pr M b z₀ = 0 ↔ ∀ i ∈ N, b i = 0) →
          (∃ Θ lam, IsNF cs Q N P π Q' z₀ Θ lam) ∧
          ((∀ i, (z₀ i).im = 0) → (∀ i, 0 ≤ (pr M (simpleRoot i) z₀).re) → ∃ Θ lam, IsNF cs Q N P π Q' z₀ Θ lam ∧ IsRealNF z₀ Θ lam) ∧
          ∀ Θ₁ Θ₂ lam, IsNF cs Q N P π Q' z₀ Θ₁ lam → IsNF cs Q N P π Q' z₀ Θ₂ lam → ∀ᶠ z in 𝓝 z₀, Θ₁ z = Θ₂ z

end NFORM

end

set_option linter.all false

section

open Topology Filter Asymptotics MvPolynomial

namespace NFLIN

variable {B : Type} [Fintype B] [DecidableEq B]

/-- a polynomial in one variable that is `O(τ^n)` is divisible by `X^n` -/
theorem dvd_of_O (f : Polynomial ℂ) (n : ℕ) : (fun τ => f.eval τ) =O[𝓝 0] (fun τ : ℂ => τ ^ n) → Polynomial.X ^ n ∣ f := by
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 : (fun τ : ℂ => τ ^ (n + 1)) =O[𝓝 0] fun τ : ℂ => τ ^ n := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [mem_ball_zero_iff] at hτ
      rw [pow_succ, norm_mul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hτ.le
    obtain ⟨g, rfl⟩ := ih (h.trans h1)
    obtain ⟨C, hC⟩ := h.bound
    have h2 : ∀ᶠ τ : ℂ in 𝓝[≠] 0, ‖g.eval τ‖ ≤ C * ‖τ‖ := by
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with τ h3 h4
      have h5 : (0 : ℝ) < ‖τ‖ ^ n := pow_pos (norm_pos_iff.2 h4) _
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, pow_succ] at h3
      nlinarith
    have h3 : Tendsto (fun τ : ℂ => g.eval τ) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' h2 ?_
      have : Tendsto (fun τ : ℂ => C * ‖τ‖) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖)) := (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 : g.eval 0 = 0 := tendsto_nhds_unique ((g.continuous.tendsto 0).mono_left nhdsWithin_le_nhds) h3
    rw [pow_succ]
    refine mul_dvd_mul_left _ (Polynomial.X_dvd_iff.2 ?_)
    rwa [Polynomial.coeff_zero_eq_eval_zero]

/-- the Banach algebra of the continuous functions on `[0,1]` -/
abbrev AA : Type := C(Set.Icc (0 : ℝ) 1, ℂ)

/-- the coordinate -/
def tt : AA := ⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩

/-- a linear map as a list of linear forms -/
noncomputable def lfm (p : (B → ℂ) →L[ℂ] (B → ℂ)) (i : B) : MvPolynomial B ℂ := ∑ j, C (p (Pi.single j 1) i) * X j

theorem eval_lfm (p : (B → ℂ) →L[ℂ] (B → ℂ)) (i : B) (s : B → ℂ) : eval s (lfm p i) = p s i := by
  have h : s = ∑ j, s j • (Pi.single j 1 : B → ℂ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, map_sum]
  simp only [lfm, map_sum, map_mul, eval_C, eval_X, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem ae (s : B → ℂ) (f : MvPolynomial B ℂ) : aeval s f = eval s f := DFunLike.congr_fun (coe_aeval_eq_eval s) f

/-- the substitution `s ↦ q s + τ p s`, `q = 1 - p`, `τ` a new variable -/
noncomputable def sh (p : (B → ℂ) →L[ℂ] (B → ℂ)) : MvPolynomial B ℂ →ₐ[ℂ] Polynomial (MvPolynomial B ℂ) :=
  aeval fun j => Polynomial.C (X j - lfm p j) + Polynomial.X * Polynomial.C (lfm p j)

/-- evaluation at `(τ, c)` in a commutative algebra -/
noncomputable def ev2 {A : Type*} [CommRing A] [Algebra ℂ A] (τ : A) (c : B → A) : Polynomial (MvPolynomial B ℂ) →+* A := Polynomial.eval₂RingHom (aeval c : MvPolynomial B ℂ →ₐ[ℂ] A).toRingHom τ

theorem ev2_sh {A : Type*} [CommRing A] [Algebra ℂ A] (p : (B → ℂ) →L[ℂ] (B → ℂ)) (τ : A) (c : B → A) (f : MvPolynomial B ℂ) :
    ev2 τ c (sh p f) = aeval (fun j => c j - aeval c (lfm p j) + τ * aeval c (lfm p j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [sh, aeval_C, ev2]
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial B ℂ) (Polynomial (MvPolynomial B ℂ)), Polynomial.coe_eval₂RingHom, Polynomial.algebraMap_apply]
    simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, sh, aeval_X, aeval_X]; simp only [ev2, map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; congr 1; simp

theorem ev2_map {A A' : Type*} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (τ : A) (c : B → A) (f : Polynomial (MvPolynomial B ℂ)) :
    φ (ev2 τ c f) = ev2 (φ τ) (fun j => φ (c j)) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | monomial n a =>
    simp only [ev2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow]
    congr 1
    exact (DFunLike.congr_fun (comp_aeval (R := ℂ) (φ := φ) c) a)

theorem ev2_ana {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedCommRing A] [NormedAlgebra ℂ A] {τ : E → A} {c : E → B → A} {x : E} (hτ : AnalyticAt ℂ τ x) (hc : ∀ j, AnalyticAt ℂ (fun y => c y j) x)
    (f : Polynomial (MvPolynomial B ℂ)) : AnalyticAt ℂ (fun y => ev2 (τ y) (c y) f) x := by
  have h : (fun y => ev2 (τ y) (c y) f) = fun y => ∑ i ∈ Finset.range (f.natDegree + 1), aeval (c y) (f.coeff i) * τ y ^ i := by
    funext y; exact Polynomial.eval₂_eq_sum_range _ _
  rw [h]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticAt.aeval_mvPolynomial hc _).mul (hτ.pow i)

/-- `K f (σ) = ∫_0^σ f` -/
noncomputable def Kf (f : AA) : AA := ⟨fun σ => ∫ u in (0 : ℝ)..(σ : ℝ), f (Set.projIcc 0 1 zero_le_one u), by
  have h : Continuous fun u : ℝ => f (Set.projIcc 0 1 zero_le_one u) := f.continuous.comp continuous_projIcc
  exact (intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) 0).comp continuous_subtype_val⟩

theorem Kf_apply (f : AA) (σ : Set.Icc (0 : ℝ) 1) : Kf f σ = ∫ u in (0 : ℝ)..(σ : ℝ), f (Set.projIcc 0 1 zero_le_one u) := rfl

theorem cont_proj (f : AA) : Continuous fun u : ℝ => f (Set.projIcc 0 1 zero_le_one u) := f.continuous.comp continuous_projIcc

noncomputable def KL : AA →L[ℂ] AA := LinearMap.mkContinuous
  { toFun := Kf
    map_add' := fun f g => by
      ext σ
      rw [ContinuousMap.add_apply, Kf_apply, Kf_apply, Kf_apply, ← intervalIntegral.integral_add ((cont_proj f).intervalIntegrable _ _) ((cont_proj g).intervalIntegrable _ _)]
      rfl
    map_smul' := fun a f => by
      ext σ
      rw [ContinuousMap.smul_apply, Kf_apply, Kf_apply, RingHom.id_apply, ← intervalIntegral.integral_smul]
      rfl } 1 fun f => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun σ => ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (σ : ℝ)) (f := fun u => f (Set.projIcc 0 1 zero_le_one u)) (C := ‖f‖) fun u _ => f.norm_coe_le_norm _
    refine h.trans ?_
    rw [sub_zero, abs_of_nonneg σ.2.1]
    exact mul_le_of_le_one_right (norm_nonneg f) σ.2.2

section Main

variable (p : (B → ℂ) →L[ℂ] (B → ℂ)) (N : B → MvPolynomial B ℂ) (D : MvPolynomial B ℂ)

/-- the point `q s + τ p s` -/
def gam (τ : ℂ) (s : B → ℂ) : B → ℂ := s - p s + τ • p s

theorem ev2_shC (τ : ℂ) (s : B → ℂ) (f : MvPolynomial B ℂ) : ev2 τ s (sh p f) = eval (gam p τ s) f := by
  rw [ev2_sh, ae]
  congr 2
  funext j
  rw [ae, eval_lfm]; simp [gam]

/-- the remainder of the vector field after the linear part -/
noncomputable def Tk (k : B) : Polynomial (MvPolynomial B ℂ) := sh p (N k) - Polynomial.X * Polynomial.C (lfm p k) * sh p D

theorem ev2_Tk (τ : ℂ) (s : B → ℂ) (k : B) : ev2 τ s (Tk p N D k) = eval (gam p τ s) (N k) - τ * p s k * eval (gam p τ s) D := by
  have h : ev2 τ s (Polynomial.X * Polynomial.C (lfm p k)) = τ * p s k := by
    rw [map_mul]
    have h1 : aeval s (lfm p k) = p s k := by rw [ae]; exact eval_lfm p k s
    simp only [ev2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [← h1]; rfl
  rw [Tk, map_sub, map_mul, h, ev2_shC, ev2_shC]

theorem Tk_dvd {S : Set (B → ℂ)} (hS : Dense S) (H : ∀ s ∈ S, ∀ k, (fun τ : ℂ => eval (gam p τ s) (N k) - τ * p s k * eval (gam p τ s) D) =O[𝓝 0] fun τ => τ ^ 2) (k : B) :
    ∃ g, Tk p N D k = Polynomial.X ^ 2 * g := by
  refine Polynomial.X_pow_dvd_iff.2 fun d hd => ?_
  refine MvPolynomial.funext fun s => ?_
  rw [map_zero]
  have hc : IsClosed {s : B → ℂ | eval s ((Tk p N D k).coeff d) = 0} := isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  refine (hc.closure_subset_iff.2 ?_ : closure S ⊆ _) (hS s)
  intro s hs
  set f : Polynomial ℂ := (Tk p N D k).map (eval s) with hf
  have he : ∀ τ, f.eval τ = eval (gam p τ s) (N k) - τ * p s k * eval (gam p τ s) D := by
    intro τ
    rw [← ev2_Tk, hf, Polynomial.eval_map]; rfl
  have hO : (fun τ => f.eval τ) =O[𝓝 0] fun τ : ℂ => τ ^ 2 := by simp only [he]; exact H s hs k
  show eval s ((Tk p N D k).coeff d) = 0
  rw [show eval s ((Tk p N D k).coeff d) = f.coeff d by rw [hf, Polynomial.coeff_map]]
  exact Polynomial.X_pow_dvd_iff.1 (dvd_of_O f 2 hO) d hd

/-- the rest of the proof of the linearization: `T = τ² g`, and `g(τ, q s + ε p s) = ε² g(ε τ, s)` -/
theorem g_scale (hp : ∀ x, p (p x) = p x) {k : B} {g : Polynomial (MvPolynomial B ℂ)} (hg : Tk p N D k = Polynomial.X ^ 2 * g) (ε τ : ℂ) (s : B → ℂ) :
    ev2 τ (gam p ε s) g = ε ^ 2 * ev2 (ε * τ) s g := by
  have h1 : ∀ τ (s : B → ℂ), τ ^ 2 * ev2 τ s g = eval (gam p τ s) (N k) - τ * p s k * eval (gam p τ s) D := by
    intro τ s
    rw [← ev2_Tk, hg, map_mul, map_pow]; simp [ev2]
  have hpg : ∀ ε s, p (gam p ε s) = ε • p s := by intro ε s; simp [gam, hp]
  have hgg : ∀ τ, gam p τ (gam p ε s) = gam p (ε * τ) s := by
    intro τ
    have := hpg ε s
    simp only [gam] at this ⊢
    rw [this, smul_smul, mul_comm τ ε]; abel
  have h2 : ∀ τ : ℂ, τ ≠ 0 → ev2 τ (gam p ε s) g = ε ^ 2 * ev2 (ε * τ) s g := by
    intro τ hτ
    have h3 := h1 τ (gam p ε s)
    have h4 := h1 (ε * τ) s
    rw [hgg, hpg] at h3
    have h5 : τ ^ 2 * ev2 τ (gam p ε s) g = τ ^ 2 * (ε ^ 2 * ev2 (ε * τ) s g) := by
      rw [h3, show τ ^ 2 * (ε ^ 2 * ev2 (ε * τ) s g) = (ε * τ) ^ 2 * ev2 (ε * τ) s g by ring, h4]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hτ) h5
  have hc : ∀ s : B → ℂ, Continuous fun τ : ℂ => ev2 τ s g := by
    intro s
    have : (fun τ : ℂ => ev2 τ s g) = fun τ => (g.map (aeval s : MvPolynomial B ℂ →ₐ[ℂ] ℂ).toRingHom).eval τ := by
      funext τ; rw [Polynomial.eval_map]; rfl
    rw [this]; exact Polynomial.continuous _
  by_cases hτ : τ = 0
  · subst hτ
    have h5 : (fun τ : ℂ => ev2 τ (gam p ε s) g) = fun τ => ε ^ 2 * ev2 (ε * τ) s g :=
      Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (hc _) (continuous_const.mul ((hc s).comp (continuous_const.mul continuous_id))) fun τ hτ => h2 τ hτ
    exact congrFun h5 0
  · exact h2 τ hτ

variable (g : B → Polynomial (MvPolynomial B ℂ))

/-- the constant functions -/
noncomputable def cst : (B → ℂ) →L[ℂ] (B → AA) := ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).smulRight (1 : AA)

theorem cst_apply (s : B → ℂ) (i : B) (t : Set.Icc (0 : ℝ) 1) : cst s i t = s i := by simp [cst]

/-- `p` on lists of functions -/
noncomputable def PA (i : B) : (B → AA) →L[ℂ] AA := ∑ j, (p (Pi.single j 1) i) • (ContinuousLinearMap.proj j : (B → AA) →L[ℂ] AA)

theorem PA_apply (i : B) (c : B → AA) (t : Set.Icc (0 : ℝ) 1) : PA p i c t = p (fun j => c j t) i := by
  rw [← eval_lfm]
  simp [PA, lfm, ContinuousLinearMap.sum_apply, ContinuousMap.sum_apply]

/-- the right side before the integral -/
noncomputable def Fi (i : B) : (B → AA) →L[ℂ] AA := (ContinuousLinearMap.mul ℂ AA tt).comp ((ContinuousLinearMap.proj i : (B → AA) →L[ℂ] AA) - PA p i) + PA p i

theorem Fi_apply (i : B) (c : B → AA) (t : Set.Icc (0 : ℝ) 1) : Fi p i c t = ((t : ℝ) : ℂ) * (c i t - p (fun j => c j t) i) + p (fun j => c j t) i := by
  simp only [Fi, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply, PA_apply]
  rfl

noncomputable def VV : (B → AA) →L[ℂ] (B → AA) := ContinuousLinearMap.pi fun i => KL.comp (Fi p i)

noncomputable def Rk (c : B → AA) (k : B) : AA := ev2 tt c (g k) * Ring.inverse (ev2 tt c (sh p D))

noncomputable def Phi (c : B → AA) : B → AA := c - VV p (Rk p D g c)

noncomputable def evt (t : Set.Icc (0 : ℝ) 1) : AA →ₐ[ℂ] ℂ := ContinuousMap.evalAlgHom ℂ ℂ t

theorem ev2_at (t : Set.Icc (0 : ℝ) 1) (c : B → AA) (f : Polynomial (MvPolynomial B ℂ)) : (ev2 tt c f) t = ev2 ((t : ℝ) : ℂ) (fun j => c j t) f := ev2_map (evt t) tt c f

theorem den_unit {y₀ : B → ℂ} (hy : p y₀ = 0) (hD : eval y₀ D ≠ 0) : IsUnit (ev2 tt (cst y₀) (sh p D)) := by
  have h : ev2 tt (cst y₀) (sh p D) = algebraMap ℂ AA (eval y₀ D) := by
    ext t
    rw [ev2_at, show (fun j => cst y₀ j t) = y₀ from funext fun j => cst_apply _ _ _, ev2_shC]
    have : gam p ((t : ℝ) : ℂ) y₀ = y₀ := by simp [gam, hy]
    rw [this]; simp
  rw [h]; exact (IsUnit.mk0 _ hD).map _

variable (hp : ∀ x, p (p x) = p x) (hg : ∀ k, Tk p N D k = Polynomial.X ^ 2 * g k) {y₀ : B → ℂ} (hy : p y₀ = 0) (hD : eval y₀ D ≠ 0)

include hp hg hy

theorem G_zero (k : B) : ev2 tt (cst y₀) (g k) = 0 := by
  ext t
  rw [ev2_at, show (fun j => cst y₀ j t) = y₀ from funext fun j => cst_apply _ _ _]
  have h := g_scale p N D hp (hg k) 0 ((t : ℝ) : ℂ) y₀
  rw [show gam p 0 y₀ = y₀ by simp [gam, hy]] at h
  rw [h]; simp

theorem G_ana (k : B) (c : B → AA) : AnalyticAt ℂ (fun c : B → AA => ev2 tt c (g k)) c :=
  ev2_ana analyticAt_const (fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => AA) j).analyticAt c) _

theorem G_deriv (k : B) : HasFDerivAt (fun c : B → AA => ev2 tt c (g k)) (0 : (B → AA) →L[ℂ] AA) (cst y₀) := by
  have h := (G_ana p N D g hp hg hy k (cst y₀)).differentiableAt.hasFDerivAt
  suffices hs : fderiv ℂ (fun c : B → AA => ev2 tt c (g k)) (cst y₀) = 0 by rw [hs] at h; exact h
  refine ContinuousLinearMap.ext fun w => ?_
  ext t
  rw [ContinuousLinearMap.zero_apply, ContinuousMap.zero_apply]
  have hl : HasDerivAt (fun ε : ℂ => cst y₀ + ε • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (cst y₀)
  have h0 : HasFDerivAt (fun c : B → AA => ev2 tt c (g k)) (fderiv ℂ (fun c : B → AA => ev2 tt c (g k)) (cst y₀)) ((fun ε : ℂ => cst y₀ + ε • w) 0) := by
    have hw : cst y₀ + (0 : ℂ) • w = cst y₀ := by
      funext i; ext u; show cst y₀ i u + (0 : ℂ) * w i u = cst y₀ i u; rw [zero_mul, add_zero]
    show HasFDerivAt _ _ (cst y₀ + (0 : ℂ) • w); rw [hw]; exact h
  have h1 := h0.comp_hasDerivAt (0 : ℂ) hl
  have h2 := ((ContinuousMap.evalCLM ℂ t : AA →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1)
  set wt : B → ℂ := fun j => w j t with hwt
  have h3 : ((ContinuousMap.evalCLM ℂ t : AA →L[ℂ] ℂ) ∘ ((fun c : B → AA => ev2 tt c (g k)) ∘ fun ε : ℂ => cst y₀ + ε • w)) = fun ε : ℂ => ε ^ 2 * ev2 (ε * ((t : ℝ) : ℂ)) (y₀ + ε • (wt - p wt) + p wt) (g k) := by
    funext ε
    show (ev2 tt (cst y₀ + ε • w) (g k)) t = _
    rw [ev2_at, ← g_scale p N D hp (hg k) ε ((t : ℝ) : ℂ)]
    have : gam p ε (y₀ + ε • (wt - p wt) + p wt) = y₀ + ε • wt := by
      simp only [gam, map_add, map_smul, map_sub, hp, hy, sub_self, smul_zero, zero_add, add_zero, smul_sub]; abel
    have h7 : (fun j => (cst y₀ + ε • w) j t) = y₀ + ε • wt := by
      funext j
      simp [cst_apply, hwt]
    rw [this, h7]
  rw [h3] at h2
  have h4 : DifferentiableAt ℂ (fun ε : ℂ => ev2 (ε * ((t : ℝ) : ℂ)) (y₀ + ε • (wt - p wt) + p wt) (g k)) 0 := by
    refine (ev2_ana (by fun_prop) (fun j => ?_) _).differentiableAt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h5 := (((hasDerivAt_id (0 : ℂ)).pow 2).mul h4.hasDerivAt)
  have h6 := h2.unique (h5.congr_of_eventuallyEq (Eventually.of_forall fun ε => by simp))
  simpa using h6

include hD

theorem Rk_ana (k : B) : AnalyticAt ℂ (fun c : B → AA => Rk p D g c k) (cst y₀) := by
  refine (G_ana p N D g hp hg hy k _).mul ?_
  obtain ⟨u, hu⟩ := den_unit p D hy hD
  have h1 : AnalyticAt ℂ (fun c : B → AA => ev2 tt c (sh p D)) (cst y₀) :=
    ev2_ana analyticAt_const (fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => AA) j).analyticAt _) _
  have h2 : AnalyticAt ℂ (Ring.inverse : AA → AA) ((fun c : B → AA => ev2 tt c (sh p D)) (cst y₀)) := by
    show AnalyticAt ℂ Ring.inverse (ev2 tt (cst y₀) (sh p D)); rw [← hu]; exact analyticAt_inverse u
  exact AnalyticAt.comp (g := (Ring.inverse : AA → AA)) (f := fun c : B → AA => ev2 tt c (sh p D)) h2 h1

theorem Rk_deriv : HasFDerivAt (Rk p D g) (0 : (B → AA) →L[ℂ] (B → AA)) (cst y₀) := by
  refine hasFDerivAt_pi'.2 fun k => ?_
  obtain ⟨u, hu⟩ := den_unit p D hy hD
  have h1 : DifferentiableAt ℂ (fun c : B → AA => Ring.inverse (ev2 tt c (sh p D))) (cst y₀) := by
    have h1 : AnalyticAt ℂ (fun c : B → AA => ev2 tt c (sh p D)) (cst y₀) :=
      ev2_ana analyticAt_const (fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => AA) j).analyticAt _) _
    have h2 : AnalyticAt ℂ (Ring.inverse : AA → AA) ((fun c : B → AA => ev2 tt c (sh p D)) (cst y₀)) := by
      show AnalyticAt ℂ Ring.inverse (ev2 tt (cst y₀) (sh p D)); rw [← hu]; exact analyticAt_inverse u
    exact (AnalyticAt.comp (g := (Ring.inverse : AA → AA)) (f := fun c : B → AA => ev2 tt c (sh p D)) h2 h1).differentiableAt
  have h2 := (G_deriv p N D g hp hg hy k).mul h1.hasFDerivAt
  rw [G_zero p N D g hp hg hy k] at h2
  rw [ContinuousLinearMap.comp_zero]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  show (0 : AA) * (fderiv ℂ (fun c : B → AA => Ring.inverse (ev2 tt c (sh p D))) (cst y₀) w) + Ring.inverse (ev2 tt (cst y₀) (sh p D)) * (0 : AA) = 0
  rw [zero_mul, mul_zero, add_zero]

theorem Rk_zero : Rk p D g (cst y₀) = 0 := by
  funext k; rw [Rk, G_zero p N D g hp hg hy k, zero_mul]; rfl

theorem Phi_ana : AnalyticAt ℂ (Phi p D g) (cst y₀) := by
  have h : AnalyticAt ℂ (Rk p D g) (cst y₀) := AnalyticAt.pi fun k => Rk_ana p N D g hp hg hy hD k
  exact analyticAt_id.sub (((VV p).analyticAt _).comp h)

theorem Phi_deriv : HasFDerivAt (Phi p D g) ((ContinuousLinearEquiv.refl ℂ (B → AA) : (B → AA) ≃L[ℂ] (B → AA)) : (B → AA) →L[ℂ] (B → AA)) (cst y₀) := by
  have h := (hasFDerivAt_id (𝕜 := ℂ) (cst y₀)).sub ((VV p).hasFDerivAt.comp (cst y₀) (Rk_deriv p N D g hp hg hy hD))
  rw [ContinuousLinearMap.comp_zero, sub_zero] at h
  exact h

theorem Phi_zero : Phi p D g (cst y₀) = cst y₀ := by rw [Phi, Rk_zero p N D g hp hg hy hD, map_zero, sub_zero]

end Main

theorem VV_apply (p : (B → ℂ) →L[ℂ] (B → ℂ)) (R : B → AA) (i : B) (σ : Set.Icc (0 : ℝ) 1) : VV p R i σ = ∫ u in (0 : ℝ)..(σ : ℝ), Fi p i R (Set.projIcc 0 1 zero_le_one u) := rfl

/-- **THE LINEARIZATION.** `p` a projection of `V`, `N/D` a rational vector field on `V`, `y₀` in the kernel of `p`, `D(y₀) ≠ 0`. If on a dense set of `s` the field at `q s + τ p s` is `τ p s + O(τ²)`, `q = 1 - p`, then there is a chart `Ψ` at `y₀` with `dΨ(y₀) = 1`,
and for `s` near `y₀` the point `Ψ s` is the end `γ(1)` of a curve `γ(t) = q σ(t) + t p σ(t)`, `σ` continuous, `σ(0) = s`, with `t γ'(t) = (N/D)(γ(t))`. -/
theorem linearize (p : (B → ℂ) →L[ℂ] (B → ℂ)) (hp : ∀ x, p (p x) = p x) (N : B → MvPolynomial B ℂ) (D : MvPolynomial B ℂ) {y₀ : B → ℂ} (hy : p y₀ = 0) (hD : eval y₀ D ≠ 0) {S : Set (B → ℂ)} (hS : Dense S)
    (H : ∀ s ∈ S, ∀ k, (fun τ : ℂ => eval (gam p τ s) (N k) - τ * p s k * eval (gam p τ s) D) =O[𝓝 0] fun τ => τ ^ 2) :
    ∃ Ψ : (B → ℂ) → B → ℂ, AnalyticAt ℂ Ψ y₀ ∧ Ψ y₀ = y₀ ∧ HasFDerivAt Ψ (ContinuousLinearMap.id ℂ (B → ℂ)) y₀ ∧ ∀ᶠ s in 𝓝 y₀, ∃ σ : ℝ → B → ℂ, Continuous σ ∧ σ 0 = s ∧ σ 1 = Ψ s ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, eval (gam p t (σ t)) D ≠ 0) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => gam p t (σ t)) ((t : ℂ)⁻¹ • fun k => (eval (gam p t (σ t)) D)⁻¹ * eval (gam p t (σ t)) (N k)) t := by
  choose g hg using Tk_dvd p N D hS H
  have hana := Phi_ana p N D g hp hg hy hD
  have hfd := Phi_deriv p N D g hp hg hy hD
  have hz := Phi_zero p N D g hp hg hy hD
  have hs : HasStrictFDerivAt (Phi p D g) ((ContinuousLinearEquiv.refl ℂ (B → AA) : (B → AA) ≃L[ℂ] (B → AA)) : (B → AA) →L[ℂ] (B → AA)) (cst y₀) := by
    have := hana.hasStrictFDerivAt; rwa [hfd.fderiv] at this
  let e := hs.toOpenPartialHomeomorph (Phi p D g)
  have he : ∀ c, e c = Phi p D g c := fun c => rfl
  have h0 : cst y₀ ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have h1 : e (cst y₀) = cst y₀ := hz
  have hsa : AnalyticAt ℂ e.symm (cst y₀) := by
    have := e.analyticAt_symm' h0 (i := ContinuousLinearEquiv.refl ℂ (B → AA)) hana hfd.fderiv
    rwa [h1] at this
  have h2 : e.symm (cst y₀) = cst y₀ := by conv_lhs => rw [← h1]; exact e.left_inv h0
  have hsd : HasFDerivAt e.symm (ContinuousLinearMap.id ℂ (B → AA)) (cst y₀) := by
    have h3 : cst y₀ ∈ e.target := by rw [← h1]; exact e.map_source h0
    have := e.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℂ (B → AA)) h3 (by rw [h2]; exact hfd)
    exact this
  let EV : (B → AA) →L[ℂ] (B → ℂ) := ContinuousLinearMap.pi fun i => (ContinuousMap.evalCLM ℂ (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1)).comp (ContinuousLinearMap.proj i)
  have hEV : ∀ c i, EV c i = c i ⟨1, zero_le_one, le_rfl⟩ := fun c i => rfl
  have hEc : ∀ s, EV (cst s) = s := fun s => funext fun i => by rw [hEV, cst_apply]
  refine ⟨fun s => EV (e.symm (cst s)), ?_, ?_, ?_, ?_⟩
  · exact (EV.analyticAt _).comp (AnalyticAt.comp (g := e.symm) (f := fun s => cst s) hsa (cst.analyticAt y₀))
  · show EV (e.symm (cst y₀)) = y₀
    rw [h2, hEc]
  · have h3 := EV.hasFDerivAt.comp y₀ (HasFDerivAt.comp y₀ (g := e.symm) (f := fun s => cst s) hsd (cst (B := B)).hasFDerivAt)
    have h4 : EV.comp ((ContinuousLinearMap.id ℂ (B → AA)).comp cst) = ContinuousLinearMap.id ℂ (B → ℂ) := ContinuousLinearMap.ext fun s => hEc s
    rw [h4] at h3; exact h3
  · have h3 : ∀ᶠ s in 𝓝 y₀, cst s ∈ e.target := by
      have : cst y₀ ∈ e.target := by rw [← h1]; exact e.map_source h0
      exact cst.continuous.continuousAt.eventually (e.open_target.mem_nhds this)
    have h4 : ∀ᶠ s in 𝓝 y₀, IsUnit (ev2 tt (e.symm (cst s)) (sh p D)) := by
      have h5 : ContinuousAt (fun s => ev2 tt (e.symm (cst s)) (sh p D)) y₀ := by
        have h6 : AnalyticAt ℂ (fun c : B → AA => ev2 tt c (sh p D)) (e.symm (cst y₀)) :=
          ev2_ana analyticAt_const (fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => AA) j).analyticAt _) _
        exact ContinuousAt.comp (g := fun c : B → AA => ev2 tt c (sh p D)) (f := fun s => e.symm (cst s)) h6.continuousAt (ContinuousAt.comp (g := e.symm) (f := fun s => cst s) hsa.continuousAt cst.continuous.continuousAt)
      refine h5.eventually (Units.isOpen.mem_nhds ?_)
      show IsUnit (ev2 tt (e.symm (cst y₀)) (sh p D))
      rw [h2]; exact den_unit p D hy hD
    filter_upwards [h3, h4] with s hs1 hs2
    set c := e.symm (cst s) with hc
    have h5 : c = cst s + VV p (Rk p D g c) := by
      have h6 : Phi p D g c = cst s := e.right_inv hs1
      rw [← h6, Phi]; abel
    have hσ : ∀ (i : B) (t : Set.Icc (0 : ℝ) 1), c i t = s i + ∫ u in (0 : ℝ)..(t : ℝ), Fi p i (Rk p D g c) (Set.projIcc 0 1 zero_le_one u) := by
      intro i t
      conv_lhs => rw [h5]
      rw [Pi.add_apply, ContinuousMap.add_apply, cst_apply, VV_apply]
    have hDt : ∀ t : Set.Icc (0 : ℝ) 1, eval (gam p ((t : ℝ) : ℂ) (fun i => c i t)) D ≠ 0 := by
      intro t
      rw [← ev2_shC, ← ev2_at]
      exact (hs2.map (evt t)).ne_zero
    refine ⟨fun u i => c i (Set.projIcc 0 1 zero_le_one u), ?_, ?_, ?_, ?_, ?_⟩
    · exact continuous_pi fun i => cont_proj (c i)
    · funext i
      show c i (Set.projIcc 0 1 zero_le_one 0) = s i
      rw [Set.projIcc_left, hσ]; simp
    · funext i
      show c i (Set.projIcc 0 1 zero_le_one 1) = _
      rw [Set.projIcc_right]; rfl
    · intro t ht
      have := hDt ⟨t, ht⟩
      show eval (gam p (t : ℂ) fun i => c i (Set.projIcc 0 1 zero_le_one t)) D ≠ 0
      rw [Set.projIcc_of_mem zero_le_one ht]; exact this
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      set tI : Set.Icc (0 : ℝ) 1 := ⟨t, ht'⟩ with htI
      set v : B → ℂ := fun i => c i tI with hv
      set ρ : B → ℂ := fun k => (Rk p D g c k) tI with hρ
      have hproj : Set.projIcc 0 1 zero_le_one t = tI := Set.projIcc_of_mem zero_le_one ht'
      have hd1 : HasDerivAt (fun u : ℝ => fun i => c i (Set.projIcc 0 1 zero_le_one u)) ((t : ℂ) • (ρ - p ρ) + p ρ) t := by
        refine hasDerivAt_pi.2 fun i => ?_
        have h7 := (intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t) ((cont_proj (Fi p i (Rk p D g c))).intervalIntegrable _ _)
          (cont_proj (Fi p i (Rk p D g c))).stronglyMeasurable.stronglyMeasurableAtFilter (cont_proj (Fi p i (Rk p D g c))).continuousAt).const_add (s i)
        rw [hproj, Fi_apply] at h7
        refine HasDerivAt.congr_of_eventuallyEq h7 ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hu), hσ]
      have hpρ : p ((t : ℂ) • (ρ - p ρ) + p ρ) = p ρ := by simp [hp]
      have hd2 : HasDerivAt (fun u : ℝ => p fun i => c i (Set.projIcc 0 1 zero_le_one u)) (p ρ) t := by
        have := (p.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hd1
        rw [← hpρ]; exact this
      have hd3 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hd4 := (hd1.sub hd2).add (hd3.smul hd2)
      have h8 : (t : ℂ) • (ρ - p ρ) + p ρ - p ρ + ((t : ℂ) • p ρ + (1 : ℂ) • p (fun i => c i (Set.projIcc 0 1 zero_le_one t))) = (t : ℂ)⁻¹ • fun k => (eval (gam p t v) D)⁻¹ * eval (gam p t v) (N k) := by
        rw [hproj]
        have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
        have hDv : eval (gam p t v) D ≠ 0 := hDt tI
        funext k
        have h9 : ρ k = ev2 (t : ℂ) v (g k) * (eval (gam p t v) D)⁻¹ := by
          show (ev2 tt c (g k) * Ring.inverse (ev2 tt c (sh p D))) tI = _
          rw [ContinuousMap.mul_apply, ev2_at]
          congr 1
          have h10 : ev2 tt c (sh p D) tI * Ring.inverse (ev2 tt c (sh p D)) tI = 1 := by
            rw [← ContinuousMap.mul_apply, Ring.mul_inverse_cancel _ hs2]; rfl
          rw [ev2_at, ev2_shC] at h10
          exact eq_inv_of_mul_eq_one_right h10
        have h11 : (t : ℂ) ^ 2 * ev2 (t : ℂ) v (g k) = eval (gam p t v) (N k) - t * p v k * eval (gam p t v) D := by
          rw [← ev2_Tk, hg k, map_mul, map_pow]; simp [ev2]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
        rw [show (t : ℂ) * (ρ k - p ρ k) + p ρ k - p ρ k + ((t : ℂ) * p ρ k + p (fun i => c i tI) k) = t * ρ k + p v k by ring, h9]
        field_simp
        linear_combination h11
      rw [h8] at hd4
      have h12 : (fun i => c i (Set.projIcc 0 1 zero_le_one t)) = v := by rw [hproj]
      rw [show (gam p (t : ℂ) fun i => c i (Set.projIcc 0 1 zero_le_one t)) = gam p t v by rw [h12]]
      exact hd4

end NFLIN

end

set_option linter.all false

set_option maxHeartbeats 2000000

section

open Topology Filter Asymptotics MvPolynomial

namespace NFLIN

variable {B : Type} [Fintype B] [DecidableEq B]

theorem lim2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ 0 t) {a b : E} (h0 : Tendsto φ (𝓝[>] 0) (𝓝 a)) (h1 : Tendsto φ (𝓝[<] 1) (𝓝 b)) : a = b := by
  have hc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t = φ (1 / 2) := fun t ht =>
    (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hd x hx).hasFDerivAt.fderiv]; ext; simp) ht ⟨by norm_num, by norm_num⟩
  have e0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ (1 / 2))) := tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht; exact (hc t ht).symm)
  have e1 : Tendsto φ (𝓝[<] 1) (𝓝 (φ (1 / 2))) := tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht; exact (hc t ht).symm)
  exact (tendsto_nhds_unique h0 e0).trans (tendsto_nhds_unique h1 e1).symm

theorem inv_of_inj {A : (B → ℂ) →L[ℂ] (B → ℂ)} (h : Function.Injective A) : A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap h).toContinuousLinearEquiv, ContinuousLinearMap.ext fun x => rfl⟩

/-- an analytic function that is not 0 at a point has an analytic root with a given value -/
theorem root_ex {c : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hc : AnalyticAt ℂ c z₀) (h0 : c z₀ ≠ 0) {d : ℕ} (hd : d ≠ 0) {l : ℂ} (hl : l ^ d = c z₀) :
    ∃ L : (B → ℂ) → ℂ, AnalyticAt ℂ L z₀ ∧ L z₀ = l ∧ ∀ z, L z ^ d = c z := by
  have h1 : AnalyticAt ℂ (fun z => c z / c z₀) z₀ := hc.div analyticAt_const h0
  refine ⟨fun z => l * (c z / c z₀) ^ ((d : ℂ)⁻¹), analyticAt_const.mul (h1.cpow analyticAt_const (by show c z₀ / c z₀ ∈ _; rw [div_self h0]; exact Complex.one_mem_slitPlane)), ?_, fun z => ?_⟩
  · show l * (c z₀ / c z₀) ^ ((d : ℂ)⁻¹) = l
    rw [div_self h0, Complex.one_cpow, mul_one]
  · rw [mul_pow, hl, Complex.cpow_nat_inv_pow _ hd]; field_simp

/-- **THE ABSTRACT NORMAL FORM.** `Q` a polynomial map, `p = ∑ pj` a sum of projections with products 0, `N/D` a rational field with `dQ (N/D) = ∑ d_j pj Q`. -/
theorem nf_abs {r : ℕ} (P : B → MvPolynomial B ℂ) {Q : (B → ℂ) → B → ℂ} (hQ : ∀ z i, Q z i = eval z (P i)) (pj : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)) (p : (B → ℂ) →L[ℂ] (B → ℂ)) (hps : ∀ x, p x = ∑ j, pj j x)
    (hpp : ∀ j x, pj j (pj j x) = pj j x) (hpo : ∀ i j, i ≠ j → ∀ x, pj i (pj j x) = 0) (d : Fin r → ℕ) (hd : ∀ j, d j ≠ 0) {z₀ : B → ℂ} (hz : p z₀ = 0)
    (F : Fin r → (B → ℂ) → B → ℂ) (hFh : ∀ j (a : ℂ) v, F j (a • v) = a ^ d j • F j v) (hFp : ∀ j v, F j (pj j v) = F j v)
    (N : B → MvPolynomial B ℂ) (D : MvPolynomial B ℂ) (hD : eval z₀ D ≠ 0) (hN : ∀ z, fderiv ℂ Q z (fun k => eval z (N k)) = eval z D • ∑ j, (d j : ℂ) • pj j (Q z))
    {S : Set (B → ℂ)} (hS : Dense S) (H : ∀ s ∈ S, ∀ k, (fun τ : ℂ => eval (gam p τ s) (N k) - τ * p s k * eval (gam p τ s) D) =O[𝓝 0] fun τ => τ ^ 2)
    (c : Fin r → (B → ℂ) → ℂ) (hca : ∀ j, AnalyticAt ℂ (c j) z₀) (hc0 : ∀ j, c j z₀ ≠ 0)
    (R : Fin r → ℂ → (B → ℂ) → (B → ℂ) → B → ℂ) (hRc : ∀ j, Continuous fun x : ℂ × (B → ℂ) × (B → ℂ) => R j x.1 x.2.1 x.2.2)
    (hR : ∀ᶠ y in 𝓝 z₀, p y = 0 → ∀ j, (∀ t v, pj j (Q (y + t • v)) = t ^ d j • R j t y v) ∧ ∀ v, R j 0 y v = c j y • F j v)
    (hinj : ∀ x, p x = 0 → fderiv ℂ Q z₀ x - p (fderiv ℂ Q z₀ x) = 0 → x = 0) (lam : Fin r → ℂ) (hlam : ∀ j, lam j ^ d j = c j z₀) :
    ∃ Θ : (B → ℂ) → B → ℂ, AnalyticAt ℂ Θ z₀ ∧ Θ z₀ = Q z₀ ∧ (fderiv ℂ Θ z₀).IsInvertible ∧ (∀ j, ∀ᶠ z in 𝓝 z₀, pj j (Q z) = F j (Θ z)) ∧ (∀ᶠ z in 𝓝 z₀, Q z - p (Q z) = Θ z - p (Θ z)) ∧
      ∀ j v, fderiv ℂ Θ z₀ (pj j v) = lam j • pj j v := by
  have hQa : ∀ z, AnalyticAt ℂ Q z := fun z => by
    have h : Q = fun z i => eval z (P i) := by funext z i; exact hQ z i
    rw [h]; exact AnalyticAt.pi fun i => (AnalyticOnNhd.eval_mvPolynomial (P i)) z (Set.mem_univ _)
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQa z).continuousAt
  have hjp : ∀ j x, pj j (p x) = pj j x := fun j x => by
    rw [hps, map_sum, Finset.sum_eq_single j (fun i _ hi => hpo j i (Ne.symm hi) x) (fun h => absurd (Finset.mem_univ _) h), hpp]
  have hp2 : ∀ x, p (p x) = p x := fun x => by rw [hps (p x), hps x]; exact Finset.sum_congr rfl fun j _ => by rw [← hps]; exact hjp j x
  have hpj : ∀ j x, p (pj j x) = pj j x := fun j x => by
    rw [hps, Finset.sum_eq_single j (fun i _ hi => hpo i j hi x) (fun h => absurd (Finset.mem_univ _) h), hpp]
  have hjz : ∀ j, pj j z₀ = 0 := fun j => by rw [← hjp, hz, map_zero]
  have hjQ : ∀ j, pj j (Q z₀) = 0 := fun j => by
    have := (hR.self_of_nhds hz j).1 0 0
    rw [zero_smul, add_zero, zero_pow (hd j), zero_smul] at this; exact this
  have hpQ : p (Q z₀) = 0 := by rw [hps]; exact Finset.sum_eq_zero fun j _ => hjQ j
  choose L hLa hL0 hLd using fun j => root_ex (hca j) (hc0 j) (hd j) (hlam j)
  obtain ⟨Ψ, hΨa, hΨ0, hΨd, hΨ⟩ := linearize p hp2 N D hz hD hS H
  have hst : HasStrictFDerivAt Ψ ((ContinuousLinearEquiv.refl ℂ (B → ℂ) : (B → ℂ) ≃L[ℂ] (B → ℂ)) : (B → ℂ) →L[ℂ] (B → ℂ)) z₀ := by
    have h := hΨa.hasStrictFDerivAt; rw [hΨd.fderiv] at h; exact h
  let e := hst.toOpenPartialHomeomorph Ψ
  have h0 : z₀ ∈ e.source := hst.mem_toOpenPartialHomeomorph_source
  have h1 : e z₀ = z₀ := hΨ0
  have hsa : AnalyticAt ℂ e.symm z₀ := by
    have := e.analyticAt_symm' h0 (i := ContinuousLinearEquiv.refl ℂ (B → ℂ)) hΨa hΨd.fderiv
    rwa [h1] at this
  have h2 : e.symm z₀ = z₀ := by conv_lhs => rw [← h1]; exact e.left_inv h0
  have h3 : z₀ ∈ e.target := by rw [← h1]; exact e.map_source h0
  have hsd : HasFDerivAt e.symm (ContinuousLinearMap.id ℂ (B → ℂ)) z₀ :=
    e.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℂ (B → ℂ)) h3 (by rw [h2]; exact hΨd)
  let qq : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.id ℂ _ - p
  have hqq : ∀ x, qq x = x - p x := fun x => rfl
  have hqz : qq z₀ = z₀ := by rw [hqq, hz, sub_zero]
  have hpq : ∀ x, p (qq x) = 0 := fun x => by rw [hqq, map_sub, hp2, sub_self]
  let T : (B → ℂ) → B → ℂ := fun s => qq (Q (qq s)) + ∑ j, L j (qq s) • pj j s
  have hqa : AnalyticAt ℂ (fun s => qq s) z₀ := qq.analyticAt z₀
  have hLq : ∀ j, AnalyticAt ℂ (fun s => L j (qq s)) z₀ := fun j => AnalyticAt.comp (g := L j) (f := fun s => qq s) (by rw [hqz]; exact hLa j) hqa
  have hTa : AnalyticAt ℂ T z₀ := by
    refine ((qq.analyticAt _).comp (AnalyticAt.comp (g := Q) (f := fun s => qq s) (hQa _) hqa)).add ?_
    exact Finset.analyticAt_fun_sum _ fun j _ => (hLq j).smul ((pj j).analyticAt z₀)
  have hTd : HasFDerivAt T (qq.comp ((fderiv ℂ Q z₀).comp qq) + ∑ j, lam j • pj j) z₀ := by
    have a1 : HasFDerivAt (fun s => qq (Q (qq s))) (qq.comp ((fderiv ℂ Q z₀).comp qq)) z₀ := by
      have a2 : HasFDerivAt Q (fderiv ℂ Q z₀) (qq z₀) := by rw [hqz]; exact (hQa z₀).differentiableAt.hasFDerivAt
      exact qq.hasFDerivAt.comp z₀ (a2.comp z₀ qq.hasFDerivAt)
    refine a1.add ?_
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have a3 := (hLq j).differentiableAt.hasFDerivAt.smul (pj j).hasFDerivAt
    refine a3.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, hqz, hL0, hjz, smul_zero, add_zero]
  have hpT : ∀ j s, pj j (T s) = L j (qq s) • pj j s := by
    intro j s
    show pj j (qq (Q (qq s)) + ∑ i, L i (qq s) • pj i s) = _
    rw [map_add, map_sum, hqq, map_sub, hjp, sub_self, zero_add, Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, hpo j i (Ne.symm hi), smul_zero]) (fun h => absurd (Finset.mem_univ _) h), map_smul, hpp]
  have hqT : ∀ s, T s - p (T s) = Q (qq s) - p (Q (qq s)) := by
    intro s
    have : p (T s) = ∑ i, L i (qq s) • pj i s := by rw [hps]; exact Finset.sum_congr rfl fun j _ => hpT j s
    rw [this]; show qq (Q (qq s)) + _ - _ = _; rw [add_sub_cancel_right, hqq]
  have key : ∀ᶠ s in 𝓝 z₀, (∀ j, pj j (Q (Ψ s)) = F j (T s)) ∧ Q (Ψ s) - p (Q (Ψ s)) = T s - p (T s) := by
    have hR2 : ∀ᶠ s in 𝓝 z₀, ∀ᶠ y in 𝓝 (qq s), p y = 0 → ∀ j, (∀ t v, pj j (Q (y + t • v)) = t ^ d j • R j t y v) ∧ ∀ v, R j 0 y v = c j y • F j v := by
      have h5 := hR.eventually_nhds
      have h6 : Tendsto (fun s => qq s) (𝓝 z₀) (𝓝 z₀) := by have := qq.continuous.tendsto z₀; rwa [hqz] at this
      exact h6.eventually h5
    filter_upwards [hΨ, hR2] with s hs hRs
    obtain ⟨σ, σc, σ0, σ1, hDn, hγ⟩ := hs
    set γ : ℝ → B → ℂ := fun t => gam p t (σ t) with hγdef
    have hγe : ∀ t, γ t = qq (σ t) + (t : ℂ) • p (σ t) := fun t => rfl
    have hγc : Continuous γ := by
      have : γ = fun t => qq (σ t) + (t : ℂ) • p (σ t) := funext hγe
      rw [this]; fun_prop
    have hγ1 : γ 1 = Ψ s := by rw [hγe, hqq, σ1]; simp
    have hγ0 : γ 0 = qq s := by rw [hγe, σ0]; simp
    have hQγ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => Q (γ t)) ((t : ℂ)⁻¹ • ∑ j, (d j : ℂ) • pj j (Q (γ t))) t := by
      intro t ht
      have h5 := ((hQa (γ t)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ t ht)
      have h6 : (fderiv ℂ Q (γ t)) ((t : ℂ)⁻¹ • fun k => (eval (γ t) D)⁻¹ * eval (γ t) (N k)) = (t : ℂ)⁻¹ • ∑ j, (d j : ℂ) • pj j (Q (γ t)) := by
        have h7 : (fun k => (eval (γ t) D)⁻¹ * eval (γ t) (N k)) = (eval (γ t) D)⁻¹ • fun k => eval (γ t) (N k) := rfl
        rw [map_smul, h7, map_smul, hN, smul_smul (eval (γ t) D)⁻¹, inv_mul_cancel₀ (hDn t (Set.Ioo_subset_Icc_self ht)), one_smul]
      rw [← h6]; exact h5
    have hpsum : ∀ j x, pj j (∑ i, (d i : ℂ) • pj i x) = (d j : ℂ) • pj j x := by
      intro j x
      rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, hpo j i (Ne.symm hi), smul_zero]) (fun h => absurd (Finset.mem_univ _) h), map_smul, hpp]
    constructor
    · intro j
      have h5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ((t : ℂ) ^ d j)⁻¹ • pj j (Q (γ t))) 0 t := by
        intro t ht
        have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
        have a1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have a2 := (a1.pow (d j)).inv (pow_ne_zero (d j) ht0)
        have a3 := ((pj j).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hQγ t ht)
        have a4 := a2.smul a3
        refine HasDerivAt.congr_deriv a4 ?_
        show ((t : ℂ) ^ d j)⁻¹ • pj j ((t : ℂ)⁻¹ • ∑ i, (d i : ℂ) • pj i (Q (γ t))) + (-((d j : ℂ) * (t : ℂ) ^ (d j - 1) * 1) / ((t : ℂ) ^ d j) ^ 2) • pj j (Q (γ t)) = 0
        rw [map_smul, hpsum, smul_smul, smul_smul, ← add_smul]
        have : ((t : ℂ) ^ d j)⁻¹ * ((t : ℂ)⁻¹ * (d j : ℂ)) + -((d j : ℂ) * (t : ℂ) ^ (d j - 1) * 1) / ((t : ℂ) ^ d j) ^ 2 = 0 := by
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hd j)
          rw [hn, Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ]; field_simp; ring
        rw [← mul_assoc] at this
        exact (congrArg (fun x : ℂ => x • pj j (Q (γ t))) this).trans (zero_smul _ _)
      have h6 : Tendsto (fun t : ℝ => ((t : ℂ) ^ d j)⁻¹ • pj j (Q (γ t))) (𝓝[<] 1) (𝓝 (pj j (Q (Ψ s)))) := by
        have a1 : ContinuousAt (fun t : ℝ => ((t : ℂ) ^ d j)⁻¹ • pj j (Q (γ t))) 1 := by
          have b1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ d j) 1 := (Complex.continuous_ofReal.pow (d j)).continuousAt
          refine ContinuousAt.smul (b1.inv₀ (by simp)) ?_
          exact ((pj j).continuous.comp (hQc.comp hγc)).continuousAt
        have a2 := a1.tendsto
        simp only [Complex.ofReal_one, one_pow, inv_one, one_smul, hγ1] at a2
        exact a2.mono_left nhdsWithin_le_nhds
      have h7 : Tendsto (fun t : ℝ => ((t : ℂ) ^ d j)⁻¹ • pj j (Q (γ t))) (𝓝[>] 0) (𝓝 (R j 0 (qq s) (p s))) := by
        have a1 : Continuous fun t : ℝ => R j t (qq (σ t)) (p (σ t)) :=
          (hRc j).comp ((Complex.continuous_ofReal).prodMk ((qq.continuous.comp σc).prodMk (p.continuous.comp σc)))
        have a2 := a1.tendsto 0
        simp only [Complex.ofReal_zero, σ0] at a2
        refine (a2.mono_left nhdsWithin_le_nhds).congr' ?_
        have a3 : Tendsto (fun t => qq (σ t)) (𝓝 0) (𝓝 (qq s)) := by have := (qq.continuous.comp σc).tendsto 0; rw [Function.comp_apply, σ0] at this; exact this
        filter_upwards [(a3.eventually hRs).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
        have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht0)
        rw [hγe, (ht (hpq _) j).1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht0'), one_smul]
      have h8 := lim2 h5 h7 h6
      rw [← h8, (hRs.self_of_nhds (hpq _) j).2, ← hFp j (T s), hpT, hFh, hLd, ← hFp j (p s), hjp]
    · have h5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => qq (Q (γ t))) 0 t := by
        intro t ht
        have a3 := (qq.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hQγ t ht)
        refine HasDerivAt.congr_deriv a3 ?_
        show qq ((t : ℂ)⁻¹ • ∑ i, (d i : ℂ) • pj i (Q (γ t))) = 0
        rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
        intro i _
        rw [map_smul, hqq, hpj, sub_self, smul_zero]
      have hc2 : Continuous fun t : ℝ => qq (Q (γ t)) := qq.continuous.comp (hQc.comp hγc)
      have h8 := lim2 h5 ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds) ((hc2.tendsto 1).mono_left nhdsWithin_le_nhds)
      rw [hγ0, hγ1] at h8
      rw [hqT, ← hqq, ← hqq, h8]
  have hev : ∀ᶠ z in 𝓝 z₀, (∀ j, pj j (Q z) = F j (T (e.symm z))) ∧ Q z - p (Q z) = T (e.symm z) - p (T (e.symm z)) := by
    have a1 : Tendsto e.symm (𝓝 z₀) (𝓝 z₀) := by have := hsa.continuousAt.tendsto; rwa [h2] at this
    filter_upwards [a1.eventually key, e.open_target.mem_nhds h3] with z hz1 hz2
    have a2 : Ψ (e.symm z) = z := e.right_inv hz2
    rwa [a2] at hz1
  have hΘd : HasFDerivAt (fun z => T (e.symm z)) (qq.comp ((fderiv ℂ Q z₀).comp qq) + ∑ j, lam j • pj j) z₀ := by
    have a1 : HasFDerivAt T (qq.comp ((fderiv ℂ Q z₀).comp qq) + ∑ j, lam j • pj j) (e.symm z₀) := by rw [h2]; exact hTd
    exact a1.comp z₀ hsd
  have hap : ∀ x, (qq.comp ((fderiv ℂ Q z₀).comp qq) + ∑ j, lam j • pj j) x = qq (fderiv ℂ Q z₀ (qq x)) + ∑ j, lam j • pj j x := fun x => by
    simp [ContinuousLinearMap.sum_apply]
  have hl0 : ∀ j, lam j ≠ 0 := fun j h => hc0 j (by rw [← hlam j, h, zero_pow (hd j)])
  refine ⟨fun z => T (e.symm z), AnalyticAt.comp (g := T) (f := e.symm) (by rw [h2]; exact hTa) hsa, ?_, ?_, fun j => hev.mono fun z hz => hz.1 j, hev.mono fun z hz => hz.2, ?_⟩
  · show qq (Q (qq (e.symm z₀))) + ∑ j, L j (qq (e.symm z₀)) • pj j (e.symm z₀) = Q z₀
    rw [h2, hqz, hqq, hpQ, sub_zero, Finset.sum_eq_zero (fun j _ => by rw [hjz, smul_zero]), add_zero]
  · rw [hΘd.fderiv]
    generalize hA : qq.comp ((fderiv ℂ Q z₀).comp qq) + ∑ j, lam j • pj j = A at hap ⊢
    have hin : Function.Injective A := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [hap] at hx
      have a1 : ∀ j, pj j x = 0 := by
        intro j
        have := congrArg (pj j) hx
        rw [map_add, hqq, map_sub, hjp, sub_self, zero_add, map_sum, Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, hpo j i (Ne.symm hi), smul_zero]) (fun h => absurd (Finset.mem_univ _) h), map_smul, hpp, map_zero] at this
        exact (smul_eq_zero.1 this).resolve_left (hl0 j)
      have a2 : p x = 0 := by rw [hps]; exact Finset.sum_eq_zero fun j _ => a1 j
      have a3 : qq x = x := by rw [hqq, a2, sub_zero]
      rw [Finset.sum_eq_zero (fun j _ => by rw [a1, smul_zero]), add_zero, a3] at hx
      exact hinj x a2 hx
    exact inv_of_inj hin
  · intro j v
    rw [hΘd.fderiv, hap, hqq (pj j v), hpj, sub_self, map_zero, map_zero, zero_add, Finset.sum_eq_single j (fun i _ hi => by rw [hpo i j hi, smul_zero]) (fun h => absurd (Finset.mem_univ _) h), hpp]

end NFLIN

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFEXP

variable {B : Type} [Fintype B] [DecidableEq B]

theorem diag_poly' {d : ℕ} (φ : ContinuousMultilinearMap ℂ (fun _ : Fin d => (B → ℂ)) ℂ) : ∃ P : MvPolynomial B ℂ, ∀ z, eval z P = φ fun _ => z := by
  refine ⟨∑ r : Fin d → B, C (φ fun i => Pi.single (r i) 1) * ∏ i, X (r i), fun z => ?_⟩
  have hz : z = ∑ j, z j • (Pi.single j 1 : B → ℂ) := by funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz]
  rw [show (φ fun _ : Fin d => ∑ j, z j • (Pi.single j 1 : B → ℂ)) = ∑ r : Fin d → B, φ fun i => z (r i) • (Pi.single (r i) 1 : B → ℂ) from
    φ.toMultilinearMap.map_sum (fun _ j => z j • (Pi.single j 1 : B → ℂ)), map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (φ fun i => z (r i) • (Pi.single (r i) 1 : B → ℂ)) = (∏ i, z (r i)) • φ fun i => Pi.single (r i) 1 from φ.toMultilinearMap.map_smul_univ _ _]
  simp [mul_comm]

/-- an entire homogeneous function is a polynomial -/
theorem hom_poly {f : (B → ℂ) → ℂ} (ha : AnalyticAt ℂ f 0) {d : ℕ} (hh : ∀ (c : ℂ) z, f (c • z) = c ^ d * f z) : ∃ P : MvPolynomial B ℂ, ∀ z, f z = eval z P := by
  obtain ⟨ps, hps⟩ := ha
  obtain ⟨P, hP⟩ := diag_poly' (ps d)
  refine ⟨P, fun z => ?_⟩
  rw [hP]
  let q1 : FormalMultilinearSeries ℂ ℂ ℂ := fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (ps k fun _ => z)
  let q2 : FormalMultilinearSeries ℂ ℂ ℂ := fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (if k = d then f z else 0)
  have h1 : HasFPowerSeriesAt (fun c : ℂ => f (c • z)) q1 0 := by
    refine hasFPowerSeriesAt_iff.2 ?_
    have h2 := hps.eventually_hasSum
    have h3 : Tendsto (fun c : ℂ => c • z) (𝓝 0) (𝓝 0) := by
      have : Continuous fun c : ℂ => c • z := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h3.eventually h2] with c hc
    rw [zero_add] at hc ⊢
    have h4 : ∀ k, c ^ k • q1.coeff k = ps k fun _ => c • z := fun k => by
      rw [show (ps k fun _ : Fin k => c • z) = (∏ _i : Fin k, c) • ps k fun _ => z from (ps k).toMultilinearMap.map_smul_univ _ _]
      simp [q1, FormalMultilinearSeries.coeff]
    simpa only [h4] using hc
  have h2 : HasFPowerSeriesAt (fun c : ℂ => f (c • z)) q2 0 := by
    refine hasFPowerSeriesAt_iff.2 (Eventually.of_forall fun c => ?_)
    rw [zero_add, hh]
    have h4 : ∀ k, c ^ k • q2.coeff k = if k = d then c ^ d * f z else 0 := fun k => by
      by_cases hk : k = d
      · subst hk; simp [q2, FormalMultilinearSeries.coeff]
      · simp [q2, FormalMultilinearSeries.coeff, hk]
    simp only [h4]; exact hasSum_ite_eq d _
  have h3 := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff d) (h1.eq_formalMultilinearSeries h2)
  simp [q1, q2, FormalMultilinearSeries.coeff] at h3
  exact h3.symm

/-- the substitution `y + t v` -/
noncomputable def dbl : MvPolynomial B ℂ →ₐ[ℂ] Polynomial (MvPolynomial (B ⊕ B) ℂ) := aeval fun k => Polynomial.C (X (Sum.inl k)) + Polynomial.X * Polynomial.C (X (Sum.inr k))

theorem eval_dbl (P : MvPolynomial B ℂ) (y v : B → ℂ) (t : ℂ) : ((dbl P).map (eval (Sum.elim y v))).eval t = eval (y + t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [dbl, aeval_C, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (B ⊕ B) ℂ) (Polynomial (MvPolynomial (B ⊕ B) ℂ)), Polynomial.algebraMap_apply]
    simp
  | add f g hf hg => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf, map_mul, dbl, aeval_X]; simp; exact Or.inl (mul_comm _ _)

/-- the Taylor parts of a polynomial map: the coefficient of `t^i` in `P(y + t v)` -/
noncomputable def G (P : B → MvPolynomial B ℂ) (i : ℕ) (y v : B → ℂ) : B → ℂ := fun k => eval (Sum.elim y v) ((dbl (P k)).coeff i)

/-- a bound for the degrees -/
noncomputable def nn (P : B → MvPolynomial B ℂ) : ℕ := Finset.univ.sup (fun k => (dbl (P k)).natDegree) + 1

section

variable (P : B → MvPolynomial B ℂ)

/-- the polynomial map -/
def Qm (z : B → ℂ) : B → ℂ := fun k => eval z (P k)

theorem expand (y v : B → ℂ) (t : ℂ) : Qm P (y + t • v) = ∑ i ∈ Finset.range (nn P), t ^ i • G P i y v := by
  funext k
  rw [Finset.sum_apply]
  show eval (y + t • v) (P k) = _
  have hn : ((dbl (P k)).map (eval (Sum.elim y v))).natDegree < nn P :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (dbl (P k)).natDegree) (Finset.mem_univ k)))
  rw [← eval_dbl, Polynomial.eval_eq_sum_range' hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map]; simp [G, mul_comm]

theorem G_ge {i : ℕ} (hi : nn P ≤ i) (y v : B → ℂ) : G P i y v = 0 := by
  funext k
  have : (dbl (P k)).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (dbl (P k)).natDegree) (Finset.mem_univ k))) hi)
  simp [G, this]

theorem G_ana (i : ℕ) (x : (B → ℂ) × (B → ℂ)) : AnalyticAt ℂ (fun x : (B → ℂ) × (B → ℂ) => G P i x.1 x.2) x := by
  refine AnalyticAt.pi fun k => ?_
  have h : ∀ j : B ⊕ B, AnalyticAt ℂ (fun x : (B → ℂ) × (B → ℂ) => Sum.elim x.1 x.2 j) x := by
    rintro (j | j)
    · exact (((ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ (B → ℂ) (B → ℂ))).analyticAt x)
    · exact (((ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ (B → ℂ) (B → ℂ))).analyticAt x)
  have := AnalyticAt.aeval_mvPolynomial h ((dbl (P k)).coeff i)
  have e : (fun x : (B → ℂ) × (B → ℂ) => aeval (Sum.elim x.1 x.2) ((dbl (P k)).coeff i)) = fun x => G P i x.1 x.2 k := by
    funext x; exact DFunLike.congr_fun (coe_aeval_eq_eval _) _
  rw [e] at this; exact this

theorem G_anav (i : ℕ) (y v : B → ℂ) : AnalyticAt ℂ (G P i y) v :=
  AnalyticAt.comp (g := fun x : (B → ℂ) × (B → ℂ) => G P i x.1 x.2) (f := fun v => (y, v)) (G_ana P i (y, v)) (analyticAt_const.prod analyticAt_id)

theorem G_anay (i : ℕ) (y v : B → ℂ) : AnalyticAt ℂ (fun y => G P i y v) y :=
  AnalyticAt.comp (g := fun x : (B → ℂ) × (B → ℂ) => G P i x.1 x.2) (f := fun y => (y, v)) (G_ana P i (y, v)) (analyticAt_id.prod analyticAt_const)

theorem G_cont (i : ℕ) : Continuous fun x : (B → ℂ) × (B → ℂ) => G P i x.1 x.2 := continuous_iff_continuousAt.2 fun x => (G_ana P i x).continuousAt

theorem Qm_ana (z : B → ℂ) : AnalyticAt ℂ (Qm P) z := AnalyticAt.pi fun i => (AnalyticOnNhd.eval_mvPolynomial (P i)) z (Set.mem_univ _)

end

/-- a vector valued polynomial in `t` that is 0 has zero coefficients -/
theorem coeffs_zero {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ} {a : ℕ → B → ℂ} (h : ∀ t : ℂ, ∑ i ∈ Finset.range n, t ^ i • a i = 0) {i : ℕ} (hi : i < n) : a i = 0 := by
  funext k
  let f : Polynomial ℂ := ∑ i ∈ Finset.range n, Polynomial.C (a i k) * Polynomial.X ^ i
  have hf : f = 0 := Polynomial.funext fun t => by
    have := congrFun (h t) k
    rw [Finset.sum_apply] at this
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    exact (Finset.sum_congr rfl fun i _ => by simp [mul_comm]).trans this
  have := congrArg (fun f : Polynomial ℂ => f.coeff i) hf
  simpa [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi] using this

theorem coeffs_eq {n : ℕ} {a b : ℕ → B → ℂ} (h : ∀ t : ℂ, ∑ i ∈ Finset.range n, t ^ i • a i = ∑ i ∈ Finset.range n, t ^ i • b i) {i : ℕ} (hi : i < n) : a i = b i := by
  have := coeffs_zero (E := ℂ) (a := fun i => a i - b i) (n := n) (fun t => by simp only [smul_sub, Finset.sum_sub_distrib, h t, sub_self]) hi
  exact sub_eq_zero.1 this

variable (P : B → MvPolynomial B ℂ)

/-- if `Q (y' + t v') = L (Q (y + t v))` for all `t`, then the parts correspond -/
theorem G_map {y v y' v' : B → ℂ} (L : (B → ℂ) →L[ℂ] (B → ℂ)) (h : ∀ t : ℂ, Qm P (y' + t • v') = L (Qm P (y + t • v))) (i : ℕ) : G P i y' v' = L (G P i y v) := by
  by_cases hi : i < nn P
  · refine coeffs_eq (n := nn P) (a := fun i => G P i y' v') (b := fun i => L (G P i y v)) (fun t => ?_) hi
    rw [← expand, h, expand, map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  · rw [G_ge P (not_lt.1 hi), G_ge P (not_lt.1 hi), map_zero]

theorem G_smul (i : ℕ) (y v : B → ℂ) (a : ℂ) : G P i y (a • v) = a ^ i • G P i y v := by
  by_cases hi : i < nn P
  · refine coeffs_eq (n := nn P) (a := fun i => G P i y (a • v)) (b := fun i => a ^ i • G P i y v) (fun t => ?_) hi
    rw [← expand, smul_smul, expand]; exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_pow]
  · rw [G_ge P (not_lt.1 hi), G_ge P (not_lt.1 hi), smul_zero]

theorem Q_sum (y x : B → ℂ) : Qm P (y + x) = ∑ i ∈ Finset.range (nn P), G P i y x := by
  have := expand P y x 1
  simpa using this

theorem G_z (y x : B → ℂ) : G P 0 y x = Qm P y := by
  have h := expand P y x 0
  have hn : 0 < nn P := Nat.succ_pos _
  rw [zero_smul, add_zero, Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, zero_smul]) (fun h => absurd (Finset.mem_range.2 hn) h), pow_zero, one_smul] at h
  exact h.symm

/-- first derivative of a homogeneous function -/
theorem hom_d {f : (B → ℂ) → B → ℂ} (ha : ∀ z, AnalyticAt ℂ f z) {i : ℕ} (hh : ∀ (c : ℂ) z, f (c • z) = c ^ i • f z) (t : ℂ) (x η : B → ℂ) : t • fderiv ℂ f (t • x) η = t ^ i • fderiv ℂ f x η := by
  have h1 : HasFDerivAt (fun x : B → ℂ => t • x) (t • ContinuousLinearMap.id ℂ (B → ℂ)) x := (hasFDerivAt_id x).const_smul t
  have h2 := (HasFDerivAt.comp x (g := f) (f := fun x : B → ℂ => t • x) (ha (t • x)).differentiableAt.hasFDerivAt h1)
  have h3 := (ha x).differentiableAt.hasFDerivAt.const_smul (t ^ i)
  have h4 : (f ∘ fun x : B → ℂ => t • x) = fun x => t ^ i • f x := funext fun x => hh t x
  rw [h4] at h2
  have h5 := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L η) (h2.unique h3)
  simpa using h5

theorem an_d {f : (B → ℂ) → B → ℂ} (ha : ∀ z, AnalyticAt ℂ f z) (η z : B → ℂ) : AnalyticAt ℂ (fun w => fderiv ℂ f w η) z :=
  ((ContinuousLinearMap.apply ℂ (B → ℂ) η).analyticAt _).comp (ha z).fderiv

/-- second derivative of a homogeneous function -/
theorem hom_dd {f : (B → ℂ) → B → ℂ} (ha : ∀ z, AnalyticAt ℂ f z) {i : ℕ} (hh : ∀ (c : ℂ) z, f (c • z) = c ^ i • f z) (t : ℂ) (x ξ η : B → ℂ) :
    t ^ 2 • fderiv ℂ (fun w => fderiv ℂ f w η) (t • x) ξ = t ^ i • fderiv ℂ (fun w => fderiv ℂ f w η) x ξ := by
  have h1 : HasFDerivAt (fun x : B → ℂ => t • x) (t • ContinuousLinearMap.id ℂ (B → ℂ)) x := (hasFDerivAt_id x).const_smul t
  have h2 := (HasFDerivAt.comp x (g := fun w => fderiv ℂ f w η) (f := fun x : B → ℂ => t • x) (an_d ha η (t • x)).differentiableAt.hasFDerivAt h1).const_smul t
  have h3 := (an_d ha η x).differentiableAt.hasFDerivAt.const_smul (t ^ i)
  have h4 : (t • ((fun w => fderiv ℂ f w η) ∘ fun x : B → ℂ => t • x)) = fun x => t ^ i • fderiv ℂ f x η := funext fun x => hom_d ha hh t x η
  rw [h4] at h2
  have h5 := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L ξ) (h2.unique h3)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul] at h5
  rw [pow_two, mul_smul]; exact h5

/-- Euler's relations -/
theorem euler1 {f : (B → ℂ) → B → ℂ} (ha : ∀ z, AnalyticAt ℂ f z) {i : ℕ} (hh : ∀ (c : ℂ) z, f (c • z) = c ^ i • f z) (x : B → ℂ) : fderiv ℂ f x x = (i : ℂ) • f x := by
  have h1 : HasDerivAt (fun c : ℂ => c • x) x 1 := by simpa using (hasDerivAt_id (1 : ℂ)).smul_const x
  have h2 : HasFDerivAt f (fderiv ℂ f x) ((fun c : ℂ => c • x) 1) := by show HasFDerivAt f _ ((1 : ℂ) • x); rw [one_smul]; exact (ha x).differentiableAt.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (1 : ℂ) h1
  have h4 : (f ∘ fun c : ℂ => c • x) = fun c => c ^ i • f x := funext fun c => hh c x
  rw [h4] at h3
  have h5 := (hasDerivAt_pow i (1 : ℂ)).smul_const (f x)
  have := h3.unique h5
  simpa using this

theorem euler2 {f : (B → ℂ) → B → ℂ} (ha : ∀ z, AnalyticAt ℂ f z) {i : ℕ} (hh : ∀ (c : ℂ) z, f (c • z) = c ^ (i + 1) • f z) (x η : B → ℂ) : fderiv ℂ (fun w => fderiv ℂ f w η) x x = (i : ℂ) • fderiv ℂ f x η := by
  refine euler1 (an_d ha η) (i := i) (fun c z => ?_) x
  have hc : ∀ c : ℂ, c ≠ 0 → fderiv ℂ f (c • z) η = c ^ i • fderiv ℂ f z η := by
    intro c hc
    have := hom_d ha hh c z η
    rw [pow_succ, mul_comm, mul_smul] at this
    exact smul_right_injective _ hc this
  by_cases h0 : c = 0
  · have h1 : Continuous fun c : ℂ => fderiv ℂ f (c • z) η := by
      have : Continuous fun w => fderiv ℂ f w η := continuous_iff_continuousAt.2 fun w => (an_d ha η w).continuousAt
      exact this.comp (by fun_prop)
    have h2 : Continuous fun c : ℂ => c ^ i • fderiv ℂ f z η := by fun_prop
    exact congrFun (h1.ext_on (dense_compl_singleton (0 : ℂ)) h2 fun c hc' => hc c hc') c
  · exact hc c h0

theorem DQ_sum (y x η : B → ℂ) : fderiv ℂ (Qm P) (y + x) η = ∑ i ∈ Finset.range (nn P), fderiv ℂ (G P i y) x η := by
  have h1 : HasFDerivAt (fun x => Qm P (y + x)) (fderiv ℂ (Qm P) (y + x)) x := by
    have := HasFDerivAt.comp x (g := Qm P) (f := fun x => y + x) (Qm_ana P (y + x)).differentiableAt.hasFDerivAt ((hasFDerivAt_id x).const_add y)
    simpa using this
  have h2 : HasFDerivAt (fun x => Qm P (y + x)) (∑ i ∈ Finset.range (nn P), fderiv ℂ (G P i y) x) x := by
    rw [show (fun x => Qm P (y + x)) = fun x => ∑ i ∈ Finset.range (nn P), G P i y x from funext (Q_sum P y)]
    exact HasFDerivAt.fun_sum fun i _ => (G_anav P i y x).differentiableAt.hasFDerivAt
  rw [h1.unique h2, ContinuousLinearMap.sum_apply]

theorem DDQ_sum (y x ξ η : B → ℂ) : fderiv ℂ (fun w => fderiv ℂ (Qm P) w η) (y + x) ξ = ∑ i ∈ Finset.range (nn P), fderiv ℂ (fun w => fderiv ℂ (G P i y) w η) x ξ := by
  have h1 : HasFDerivAt (fun x => fderiv ℂ (Qm P) (y + x) η) (fderiv ℂ (fun w => fderiv ℂ (Qm P) w η) (y + x)) x := by
    have := HasFDerivAt.comp x (g := fun w => fderiv ℂ (Qm P) w η) (f := fun x => y + x) (an_d (Qm_ana P) η (y + x)).differentiableAt.hasFDerivAt ((hasFDerivAt_id x).const_add y)
    simpa using this
  have h2 : HasFDerivAt (fun x => fderiv ℂ (Qm P) (y + x) η) (∑ i ∈ Finset.range (nn P), fderiv ℂ (fun w => fderiv ℂ (G P i y) w η) x) x := by
    rw [show (fun x => fderiv ℂ (Qm P) (y + x) η) = fun x => ∑ i ∈ Finset.range (nn P), fderiv ℂ (G P i y) x η from funext fun x => DQ_sum P y x η]
    exact HasFDerivAt.fun_sum fun i _ => (an_d (G_anav P i y) η x).differentiableAt.hasFDerivAt
  rw [h1.unique h2, ContinuousLinearMap.sum_apply]

theorem DG0 (y x η : B → ℂ) : fderiv ℂ (G P 0 y) x η = 0 := by
  rw [show G P 0 y = fun _ => Qm P y from funext fun x => G_z P y x]; simp

/-- **THE LEADING PART OF THE SYSTEM.** `Q` solves near `y + t v`, `t` small, the system with the poles `a_b`; the parts of `T ∘ Q` of the degrees `1, ..., k-1` at `y` are 0. Then the part `F` of the degree `k` solves the system with the poles through `y`. -/
theorem lead {ι : Type} (R : Finset ι) (a : ι → (B → ℂ) →L[ℂ] ℂ) (w : ι → B → ℂ) (μ : ℂ)
    (hsys : ∀ z, (∀ b ∈ R, a b z ≠ 0) → ∀ ξ η, fderiv ℂ (fun x => fderiv ℂ (Qm P) x η) z ξ = ∑ b ∈ R, (μ * (a b ξ * a b η / a b z)) • fderiv ℂ (Qm P) z (w b))
    (T : (B → ℂ) →L[ℂ] (B → ℂ)) (y : B → ℂ) {k : ℕ} (hk : 1 ≤ k) (hk2 : k < nn P) (h0 : ∀ i, 1 ≤ i → i < k → ∀ x, T (G P i y x) = 0)
    [DecidablePred fun b => a b y = 0] {v : B → ℂ} (hv : ∀ b ∈ R, a b y = 0 → a b v ≠ 0) (ξ η : B → ℂ) :
    T (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) v ξ) = ∑ b ∈ R.filter fun b => a b y = 0, (μ * (a b ξ * a b η / a b v)) • T (fderiv ℂ (G P k y) v (w b)) := by
  have hTG : ∀ i, i < k → ∀ x η, T (fderiv ℂ (G P i y) x η) = 0 := by
    intro i hi x η
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [DG0, map_zero]
    · have h1 := T.hasFDerivAt.comp x (G_anav P i y x).differentiableAt.hasFDerivAt
      have h2 : (T ∘ G P i y) = fun _ => 0 := funext fun x => h0 i hp hi x
      rw [h2] at h1
      exact congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L η) (h1.unique (hasFDerivAt_const 0 x))
  have hTGG : ∀ i, i < k → ∀ x ξ η, T (fderiv ℂ (fun w => fderiv ℂ (G P i y) w η) x ξ) = 0 := by
    intro i hi x ξ η
    have h1 := T.hasFDerivAt.comp x (an_d (G_anav P i y) η x).differentiableAt.hasFDerivAt
    have h2 : (T ∘ fun w => fderiv ℂ (G P i y) w η) = fun _ => 0 := funext fun x => hTG i hi x η
    rw [h2] at h1
    exact congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L ξ) (h1.unique (hasFDerivAt_const 0 x))
  let U : (B → ℂ) → ℂ → B → ℂ := fun η t => ∑ i ∈ Finset.range (nn P), if k ≤ i then t ^ (i - k) • T (fderiv ℂ (G P i y) v η) else 0
  let S : ℂ → B → ℂ := fun t => ∑ i ∈ Finset.range (nn P), if k ≤ i then t ^ (i - k) • T (fderiv ℂ (fun w => fderiv ℂ (G P i y) w η) v ξ) else 0
  have hU : ∀ η t, t • T (fderiv ℂ (Qm P) (y + t • v) η) = t ^ k • U η t := by
    intro η t
    rw [DQ_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, hom_d (G_anav P i y) (fun c z => G_smul P i y z c), map_smul]
    split_ifs with h
    · rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]
    · rw [hTG i (not_le.1 h), smul_zero, smul_zero]
  have hSt : ∀ t, t ^ 2 • T (fderiv ℂ (fun x => fderiv ℂ (Qm P) x η) (y + t • v) ξ) = t ^ k • S t := by
    intro t
    rw [DDQ_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, hom_dd (G_anav P i y) (fun c z => G_smul P i y z c), map_smul]
    split_ifs with h
    · rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]
    · rw [hTGG i (not_le.1 h), smul_zero, smul_zero]
  have hUc : ∀ η, Continuous (U η) := fun η => continuous_finsetSum _ fun i _ => by split_ifs <;> fun_prop
  have hSc : Continuous S := continuous_finsetSum _ fun i _ => by split_ifs <;> fun_prop
  have hU0 : ∀ η, U η 0 = T (fderiv ℂ (G P k y) v η) := by
    intro η
    show ∑ i ∈ _, _ = _
    rw [Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_range.2 hk2) h)]
    · simp
    · split_ifs with h
      · rw [zero_pow (by omega), zero_smul]
      · rfl
  have hS0 : S 0 = T (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) v ξ) := by
    show ∑ i ∈ _, _ = _
    rw [Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_range.2 hk2) h)]
    · simp
    · split_ifs with h
      · rw [zero_pow (by omega), zero_smul]
      · rfl
  let g : ι → ℂ → ℂ := fun b t => if a b y = 0 then (a b v)⁻¹ else t / (a b y + t * a b v)
  have hne : ∀ᶠ t : ℂ in 𝓝 0, ∀ b ∈ R, a b y ≠ 0 → a b y + t * a b v ≠ 0 := by
    refine (Finset.eventually_all R).2 fun b _ => ?_
    by_cases h : a b y = 0
    · exact Eventually.of_forall fun t h' => absurd h h'
    · have : ContinuousAt (fun t : ℂ => a b y + t * a b v) 0 := by fun_prop
      filter_upwards [this.eventually_ne (by simpa using h)] with t ht _ using ht
  have hg : ∀ b ∈ R, Tendsto (g b) (𝓝[≠] 0) (𝓝 (if a b y = 0 then (a b v)⁻¹ else 0)) := by
    intro b _
    by_cases h : a b y = 0
    · simp only [g, h, if_true]; exact tendsto_const_nhds
    · simp only [g, h, if_false]
      have : ContinuousAt (fun t : ℂ => t / (a b y + t * a b v)) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h)
      have h2 := this.tendsto
      simp only [zero_div] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  have heq : ∀ᶠ t : ℂ in 𝓝[≠] 0, S t = ∑ b ∈ R, (μ * (a b ξ * a b η)) • g b t • U (w b) t := by
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have ht0 : t ≠ 0 := ht0
    have hz : ∀ b, a b (y + t • v) = a b y + t * a b v := fun b => by rw [map_add, map_smul, smul_eq_mul]
    have hr : ∀ b ∈ R, a b (y + t • v) ≠ 0 := by
      intro b hb
      rw [hz]
      by_cases h : a b y = 0
      · rw [h, zero_add]; exact mul_ne_zero ht0 (hv b hb h)
      · exact ht b hb h
    have h1 := hSt t
    rw [hsys _ hr, map_sum, Finset.smul_sum] at h1
    refine smul_right_injective _ (pow_ne_zero k ht0) ?_
    show t ^ k • S t = t ^ k • _
    rw [← h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h2 : g b t = t / a b (y + t • v) := by
      rw [hz]
      by_cases h : a b y = 0
      · have := hv b hb h
        simp only [g, h, if_true, zero_add]; field_simp
      · simp only [g, h, if_false]
    rw [h2, map_smul, smul_smul, smul_comm (t ^ k), smul_comm (t ^ k), ← hU, smul_smul, smul_smul]
    congr 1
    have := hr b hb
    field_simp
  have hL : Tendsto S (𝓝[≠] 0) (𝓝 (S 0)) := (hSc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRt : Tendsto (fun t => ∑ b ∈ R, (μ * (a b ξ * a b η)) • g b t • U (w b) t) (𝓝[≠] 0) (𝓝 (∑ b ∈ R, (μ * (a b ξ * a b η)) • (if a b y = 0 then (a b v)⁻¹ else 0) • U (w b) 0)) :=
    tendsto_finsetSum _ fun b hb => (((hg b hb).smul (((hUc (w b)).tendsto 0).mono_left nhdsWithin_le_nhds)).const_smul _)
  have h3 := tendsto_nhds_unique (hL.congr' heq) hRt
  rw [← hS0, h3, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [hU0, smul_smul, div_eq_mul_inv, mul_assoc]
  · rw [zero_smul, smul_zero]

end NFEXP

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFEXP

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type}

/-- finitely many hyperplanes: their complement is dense -/
theorem dense_reg (R : Finset ι) (a : ι → (B → ℂ) →L[ℂ] ℂ) (h : ∀ b ∈ R, a b ≠ 0) : Dense {v : B → ℂ | ∀ b ∈ R, a b v ≠ 0} := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert b R hb ih =>
    have h1 : Dense {v : B → ℂ | a b v ≠ 0} := by
      have hu : ∃ u, a b u ≠ 0 := by
        by_contra hc; push_neg at hc
        exact h b (Finset.mem_insert_self _ _) (ContinuousLinearMap.ext hc)
      obtain ⟨u, hu⟩ := hu
      intro v
      by_cases hv : a b v = 0
      · refine mem_closure_of_tendsto (f := fun t : ℂ => v + t • u) (b := 𝓝[≠] 0) ?_ ?_
        · have : Continuous fun t : ℂ => v + t • u := by fun_prop
          have := this.tendsto 0
          simp only [zero_smul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          show a b (v + t • u) ≠ 0
          rw [map_add, map_smul, hv, zero_add]; exact mul_ne_zero ht hu
      · exact subset_closure hv
    have h2 : IsOpen {v : B → ℂ | a b v ≠ 0} := (a b).continuous.isOpen_preimage _ isOpen_ne
    have h3 := h1.inter_of_isOpen_left (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) h2
    refine h3.mono fun v hv b' hb' => ?_
    rcases Finset.mem_insert.1 hb' with rfl | h'
    · exact hv.1
    · exact hv.2 b' h'

/-- a map with zero derivative in the direction `ξ` does not change along `ξ` -/
theorem const_dir {f : (B → ℂ) → B → ℂ} (hf : ∀ z, DifferentiableAt ℂ f z) {ξ : B → ℂ} (h : ∀ z, fderiv ℂ f z ξ = 0) (z : B → ℂ) : f (z + ξ) = f z := by
  have h1 : ∀ t : ℂ, HasDerivAt (fun t : ℂ => f (z + t • ξ)) 0 t := fun t => by
    have a1 : HasDerivAt (fun t : ℂ => z + t • ξ) ξ t := by simpa using ((hasDerivAt_id t).smul_const ξ).const_add z
    have := (hf (z + t • ξ)).hasFDerivAt.comp_hasDerivAt t a1
    rw [h] at this; exact this
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) 1 0
  simpa using h2

/-- the data of one component `T` of the group of `y`: `J` its positive roots, `ν = m h / 2` -/
structure Loc (P : B → MvPolynomial B ℂ) (R : Finset ι) (a : ι → (B → ℂ) →L[ℂ] ℂ) (w : ι → B → ℂ) (m : ℕ) (y : B → ℂ) (J : Finset ι) (T : (B → ℂ) →L[ℂ] (B → ℂ)) (ν : ℕ) : Prop where
  TT : ∀ x, T (T x) = T x
  sub : J ⊆ R
  ay : ∀ b ∈ J, a b y = 0
  n1 : ∀ b ∈ J, a b (w b) = 1
  Tw : ∀ b ∈ J, T (w b) = w b
  aT : ∀ b ∈ J, ∀ x, a b (T x) = a b x
  off : ∀ b ∈ R, a b y = 0 → b ∉ J → ∀ x, a b (T x) = 0
  refl : ∀ b ∈ J, ∀ z, Qm P (z - (2 * a b z) • w b) = Qm P z - (2 * a b (Qm P z)) • w b
  nd : ∀ x, (∀ b ∈ J, a b x = 0) → T x = 0
  cas : ∀ x, ∑ b ∈ J, ((m : ℂ) * a b x) • w b = (ν : ℂ) • T x

variable {P : B → MvPolynomial B ℂ} {R : Finset ι} {a : ι → (B → ℂ) →L[ℂ] ℂ} {w : ι → B → ℂ} {m : ℕ} {y : B → ℂ} {J : Finset ι} {T : (B → ℂ) →L[ℂ] (B → ℂ)} {ν : ℕ}

/-- the reflection -/
noncomputable def sr (a : ι → (B → ℂ) →L[ℂ] ℂ) (w : ι → B → ℂ) (b : ι) : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.id ℂ _ - (2 : ℂ) • (a b).smulRight (w b)

theorem sr_apply (b : ι) (z : B → ℂ) : sr a w b z = z - (2 * a b z) • w b := by simp [sr, smul_smul]

variable (hL : Loc P R a w m y J T ν)

include hL

theorem Loc.G_refl {b : ι} (hb : b ∈ J) (i : ℕ) (v : B → ℂ) : G P i y (sr a w b v) = sr a w b (G P i y v) :=
  G_map P (sr a w b) (fun t => by
    rw [sr_apply, sr_apply, ← hL.refl b hb, map_add, hL.ay b hb, map_smul, zero_add, smul_eq_mul]
    congr 1; rw [smul_sub, smul_smul, add_sub_assoc]; congr 3; ring) i

/-- a vector `x` with `T x` fixed by the reflections has `T x = 0` -/
theorem Loc.fix {x : B → ℂ} (h : ∀ b ∈ J, T (sr a w b x) = T x) : T x = 0 := by
  refine hL.nd x fun b hb => ?_
  have h1 := h b hb
  rw [sr_apply, map_sub, map_smul, hL.Tw b hb, sub_eq_self] at h1
  have h2 : w b ≠ 0 := fun h0 => by have := hL.n1 b hb; rw [h0, map_zero] at this; exact zero_ne_one this
  simpa [h2] using h1

theorem Loc.Q0 : T (Qm P y) = 0 := hL.fix fun b hb => by
  rw [sr_apply, ← hL.refl b hb, hL.ay b hb, mul_zero, zero_smul, sub_zero]

variable (hsys : ∀ z, (∀ b ∈ R, a b z ≠ 0) → ∀ ξ η, fderiv ℂ (fun x => fderiv ℂ (Qm P) x η) z ξ = ∑ b ∈ R, ((m : ℂ) * (a b ξ * a b η / a b z)) • fderiv ℂ (Qm P) z (w b)) (hne : ∀ b ∈ R, a b ≠ 0)

include hsys hne

/-- the first part that is not 0 depends on `T v` only -/
theorem Loc.first {k : ℕ} (hk : 1 ≤ k) (h0 : ∀ i, 1 ≤ i → i < k → ∀ x, T (G P i y x) = 0) (v : B → ℂ) {η : B → ℂ} (hη : T η = 0) : T (fderiv ℂ (G P k y) v η) = 0 := by
  classical
  by_cases hk2 : k < nn P
  swap
  · rw [show G P k y = fun _ => 0 from funext fun x => G_ge P (not_lt.1 hk2) y x]; simp
  have hTd : ∀ η z, HasFDerivAt (fun x => T (fderiv ℂ (G P k y) x η)) (T.comp (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) z)) z := fun η z => T.hasFDerivAt.comp z (an_d (G_anav P k y) η z).differentiableAt.hasFDerivAt
  have h1 : ∀ ξ v, T (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) v (T ξ)) = 0 := by
    intro ξ
    have hc : Continuous fun v => T (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) v (T ξ)) :=
      T.continuous.comp (continuous_iff_continuousAt.2 fun z => (an_d (fun z => an_d (G_anav P k y) η z) (T ξ) z).continuousAt)
    refine congrFun (hc.ext_on (dense_reg R a hne) continuous_const fun v hv => ?_)
    show T _ = 0
    rw [lead P R a w (m : ℂ) hsys T y hk hk2 h0 (fun b hb _ => hv b hb)]
    refine Finset.sum_eq_zero fun b hb => ?_
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    by_cases hJ : b ∈ J
    · rw [← hL.aT b hJ η, hη, map_zero]; simp
    · rw [hL.off b hb1 hb2 hJ]; simp
  refine hL.fix fun b hb => ?_
  have h2 : HasFDerivAt (fun v => G P k y (sr a w b v)) ((fderiv ℂ (G P k y) (sr a w b v)).comp (sr a w b)) v := (G_anav P k y _).differentiableAt.hasFDerivAt.comp v (sr a w b).hasFDerivAt
  have h3 : HasFDerivAt (fun v => G P k y (sr a w b v)) ((sr a w b).comp (fderiv ℂ (G P k y) v)) v := by
    rw [funext (hL.G_refl hb k)]; exact (sr a w b).hasFDerivAt.comp v (G_anav P k y v).differentiableAt.hasFDerivAt
  have h4 := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L η) (h2.unique h3)
  simp only [ContinuousLinearMap.comp_apply] at h4
  rw [← h4, sr_apply (z := η), ← hL.aT b hb η, hη, map_zero, mul_zero, zero_smul, sub_zero, sr_apply]
  have h5 := const_dir (f := fun x => T (fderiv ℂ (G P k y) x η)) (fun z => (hTd η z).differentiableAt) (ξ := -((2 * a b v) • w b))
    (fun z => by rw [(hTd η z).fderiv, ContinuousLinearMap.comp_apply, map_neg, map_neg, neg_eq_zero, map_smul, map_smul, ← hL.Tw b hb, h1, smul_zero]) v
  rw [← sub_eq_add_neg] at h5
  exact h5

theorem Loc.first_T {k : ℕ} (hk : 1 ≤ k) (h0 : ∀ i, 1 ≤ i → i < k → ∀ x, T (G P i y x) = 0) (v : B → ℂ) : T (G P k y v) = T (G P k y (T v)) := by
  have hd : ∀ z, HasFDerivAt (fun x => T (G P k y x)) (T.comp (fderiv ℂ (G P k y) z)) z := fun z => T.hasFDerivAt.comp z (G_anav P k y z).differentiableAt.hasFDerivAt
  have := const_dir (f := fun x => T (G P k y x)) (fun z => (hd z).differentiableAt) (ξ := v - T v)
    (fun z => by rw [(hd z).fderiv]; exact hL.first hsys hne hk h0 z (by rw [map_sub, hL.TT, sub_self])) (T v)
  rw [add_sub_cancel] at this; exact this

/-- **the parts of the degrees `1, ..., ν` are 0** -/
theorem Loc.low : ∀ k, 1 ≤ k → k < ν + 1 → ∀ v, T (G P k y v) = 0 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk hkν v
  have h0 : ∀ i, 1 ≤ i → i < k → ∀ x, T (G P i y x) = 0 := fun i h1 h2 x => ih i h2 h1 (by omega) x
  by_cases hk2 : k < nn P
  swap
  · rw [G_ge P (not_lt.1 hk2), map_zero]
  have hTd : ∀ z, HasFDerivAt (fun x => T (G P k y x)) (T.comp (fderiv ℂ (G P k y) z)) z := fun z => T.hasFDerivAt.comp z (G_anav P k y z).differentiableAt.hasFDerivAt
  have h1 : ∀ η v, T (fderiv ℂ (G P k y) v (T η)) = 0 := by
    intro η
    have hc : Continuous fun v => T (fderiv ℂ (G P k y) v (T η)) := T.continuous.comp (continuous_iff_continuousAt.2 fun z => (an_d (G_anav P k y) (T η) z).continuousAt)
    refine congrFun (hc.ext_on (dense_reg R a hne) continuous_const fun v hv => ?_)
    show T _ = 0
    have e1 := lead P R a w (m : ℂ) hsys T y hk hk2 h0 (fun b hb _ => hv b hb) v (T η)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [euler2 (G_anav P _ y) (fun c z => G_smul P _ y z c), map_smul] at e1
    have e2 : ∑ b ∈ R.filter (fun b => a b y = 0), ((m : ℂ) * (a b v * a b (T η) / a b v)) • T (fderiv ℂ (G P (k' + 1) y) v (w b)) = (ν : ℂ) • T (fderiv ℂ (G P (k' + 1) y) v (T η)) := by
      have e3 : ∑ b ∈ J, ((m : ℂ) * a b (T η)) • T (fderiv ℂ (G P (k' + 1) y) v (w b)) = (ν : ℂ) • T (fderiv ℂ (G P (k' + 1) y) v (T η)) := by
        have := congrArg (fun x => T (fderiv ℂ (G P (k' + 1) y) v x)) (hL.cas (T η))
        simp only [map_sum, map_smul, hL.TT] at this; exact this
      rw [← e3]
      symm
      refine Finset.sum_subset_zero_on_sdiff (fun b hb => Finset.mem_filter.2 ⟨hL.sub hb, hL.ay b hb⟩) (fun b hb => ?_) (fun b hb => ?_)
      · obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
        obtain ⟨hb3, hb4⟩ := Finset.mem_filter.1 hb1
        rw [hL.off b hb3 hb4 hb2]; simp
      · have := hv b (hL.sub hb)
        congr 1; field_simp
    rw [e2, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at e1
    rcases e1 with e1 | e1
    · have : k' = ν := by exact_mod_cast e1
      omega
    · exact e1
  have h2 := const_dir (f := fun x => T (G P k y x)) (fun z => (hTd z).differentiableAt) (ξ := v)
    (fun z => by
      rw [(hTd z).fderiv, ContinuousLinearMap.comp_apply]
      have e : v = T v + (v - T v) := by abel
      rw [e, map_add, map_add, h1, hL.first hsys hne hk h0 z (by rw [map_sub, hL.TT, sub_self]), add_zero]) 0
  rw [zero_add] at h2
  have hz := G_smul P k y (0 : B → ℂ) 0
  rw [zero_smul, zero_pow (by omega), zero_smul] at hz
  rw [h2, hz, map_zero]

end NFEXP

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFEXP

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type}

theorem det_proj (T : (B → ℂ) →ₗ[ℂ] (B → ℂ)) (h : ∀ x, T (T x) = T x) (s : ℂ) : LinearMap.det (LinearMap.id + (s - 1) • T) = s ^ Module.finrank ℂ (LinearMap.range T) := by
  have hp : LinearMap.IsProj (LinearMap.range T) T := ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h x⟩
  let e := (LinearMap.range T).prodEquivOfIsCompl (LinearMap.ker T) hp.isCompl
  have h1 : LinearMap.id + (s - 1) • T = e.toLinearMap ∘ₗ (LinearMap.prodMap (s • LinearMap.id) LinearMap.id) ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    have hu : T u = u := hp.map_id u u.2
    have hv : T v = 0 := v.2
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
    show e (u, v) + (s - 1) • T (e (u, v)) = e (s • u, v)
    have e1 : ∀ u v, e (u, v) = (u : B → ℂ) + v := fun u v => Submodule.coe_prodEquivOfIsCompl' _ _ _ _
    rw [e1, e1, map_add, hu, hv, add_zero, Submodule.coe_smul, sub_smul, one_smul]; abel
  rw [h1, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]

variable {P : B → MvPolynomial B ℂ} {R : Finset ι} {a : ι → (B → ℂ) →L[ℂ] ℂ} {w : ι → B → ℂ} {m : ℕ} {y : B → ℂ}

theorem Loc.rank {J : Finset ι} {T : (B → ℂ) →L[ℂ] (B → ℂ)} {ν : ℕ} (hL : Loc P R a w m y J T ν) : ν * Module.finrank ℂ (LinearMap.range (T : (B → ℂ) →ₗ[ℂ] (B → ℂ))) = m * J.card := by
  have hp : LinearMap.IsProj (LinearMap.range (T : (B → ℂ) →ₗ[ℂ] (B → ℂ))) (T : (B → ℂ) →ₗ[ℂ] (B → ℂ)) := ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hL.TT x⟩
  have h1 : (ν : ℂ) • (T : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = ∑ b ∈ J, (m : ℂ) • ((a b : (B → ℂ) →ₗ[ℂ] ℂ).smulRight (w b)) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    refine (hL.cas x).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
    simp [mul_smul]
  have h2 := congrArg (LinearMap.trace ℂ (B → ℂ)) h1
  rw [map_smul, hp.trace, map_sum] at h2
  have h3 : ∀ b ∈ J, LinearMap.trace ℂ (B → ℂ) ((m : ℂ) • ((a b : (B → ℂ) →ₗ[ℂ] ℂ).smulRight (w b))) = m := fun b hb => by
    rw [map_smul, LinearMap.trace_smulRight]
    simp [hL.n1 b hb]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, smul_eq_mul] at h2
  have h4 : ((ν * Module.finrank ℂ (LinearMap.range (T : (B → ℂ) →ₗ[ℂ] (B → ℂ))) : ℕ) : ℂ) = ((m * J.card : ℕ) : ℂ) := by push_cast; rw [h2, mul_comm]
  exact_mod_cast h4

variable {r : ℕ} {J : Fin r → Finset ι} {T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)} {ν : Fin r → ℕ}

variable (hL : ∀ j, Loc P R a w m y (J j) (T j) (ν j)) (hO : ∀ i j, i ≠ j → ∀ x, T i (T j x) = 0)

/-- `A(t) = q + ∑ t^(ν_j) T_j`, `q = 1 - ∑ T_j` -/
noncomputable def At (T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)) (ν : Fin r → ℕ) (t : ℂ) : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.id ℂ _ + ∑ j, (t ^ ν j - 1) • T j

include hL hO in
theorem det_At (t : ℂ) : LinearMap.det (At T ν t : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = t ^ (∑ j, m * (J j).card) := by
  classical
  have h : ∀ s : Finset (Fin r), LinearMap.det (LinearMap.id + ∑ j ∈ s, (t ^ ν j - 1) • (T j : (B → ℂ) →ₗ[ℂ] (B → ℂ))) = t ^ (∑ j ∈ s, m * (J j).card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have h1 : LinearMap.id + ∑ j ∈ insert k s, (t ^ ν j - 1) • (T j : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = (LinearMap.id + (t ^ ν k - 1) • (T k : (B → ℂ) →ₗ[ℂ] (B → ℂ))) ∘ₗ (LinearMap.id + ∑ j ∈ s, (t ^ ν j - 1) • (T j : (B → ℂ) →ₗ[ℂ] (B → ℂ))) := by
        refine LinearMap.ext fun x => ?_
        rw [Finset.sum_insert hk]
        have h2 : T k (∑ j ∈ s, (t ^ ν j - 1) • T j x) = 0 := by
          rw [map_sum]; exact Finset.sum_eq_zero fun j hj => by rw [map_smul, hO k j (fun h => hk (h ▸ hj)), smul_zero]
        simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe, map_add, h2, smul_zero, add_zero]
        abel
      rw [h1, LinearMap.det_comp, ih, det_proj _ (hL k).TT, ← pow_mul, (hL k).rank, Finset.sum_insert hk, pow_add]
  have h3 : (At T ν t : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = LinearMap.id + ∑ j, (t ^ ν j - 1) • (T j : (B → ℂ) →ₗ[ℂ] (B → ℂ)) := by
    refine LinearMap.ext fun x => ?_
    simp [At, ContinuousLinearMap.sum_apply, LinearMap.sum_apply]
  rw [h3]; exact h _

end NFEXP

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial Asymptotics

namespace NFEXP

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type}

/-- the system of the flat map: the Hessian system, and the formula for the determinant of the differential -/
structure Sys (P : B → MvPolynomial B ℂ) (R : Finset ι) (a : ι → (B → ℂ) →L[ℂ] ℂ) (w : ι → B → ℂ) (m : ℕ) (C : ℂ) : Prop where
  sys : ∀ z, (∀ b ∈ R, a b z ≠ 0) → ∀ ξ η, fderiv ℂ (fun x => fderiv ℂ (Qm P) x η) z ξ = ∑ b ∈ R, ((m : ℂ) * (a b ξ * a b η / a b z)) • fderiv ℂ (Qm P) z (w b)
  ne : ∀ b ∈ R, a b ≠ 0
  C0 : C ≠ 0
  det : ∀ z, (fderiv ℂ (Qm P) z).det = C * ∏ b ∈ R, a b z ^ m

/-- the group of `y` with its components -/
structure Good (P : B → MvPolynomial B ℂ) (R : Finset ι) (a : ι → (B → ℂ) →L[ℂ] ℂ) (w : ι → B → ℂ) (m : ℕ) (y : B → ℂ) {r : ℕ} (J : Fin r → Finset ι) (T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)) (ν : Fin r → ℕ) : Prop where
  loc : ∀ j, Loc P R a w m y (J j) (T j) (ν j)
  ort : ∀ i j, i ≠ j → ∀ x, T i (T j x) = 0
  cov : ∀ b ∈ R, a b y = 0 → ∃ j, b ∈ J j
  pos : ∀ j, ν j ≠ 0

variable {P : B → MvPolynomial B ℂ} {R : Finset ι} {a : ι → (B → ℂ) →L[ℂ] ℂ} {w : ι → B → ℂ} {m : ℕ} {C : ℂ} {y : B → ℂ} {r : ℕ} {J : Fin r → Finset ι} {T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)} {ν : Fin r → ℕ}

theorem inj_of_det {L : (B → ℂ) →L[ℂ] (B → ℂ)} (h : L.det ≠ 0) : Function.Injective L :=
  (LinearMap.equivOfDetNeZero (L : (B → ℂ) →ₗ[ℂ] (B → ℂ)) h).injective

/-- the projection `q = 1 - ∑ T_j` -/
noncomputable def qq (T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)) : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.id ℂ _ - ∑ j, T j

theorem qq_apply (x : B → ℂ) : qq T x = x - ∑ j, T j x := by simp [qq, ContinuousLinearMap.sum_apply]

/-- the scaled differential `q dQ(y+tv) + ∑_j t^(-ν_j) T_j dQ(y+tv)`, as a polynomial in `t` -/
noncomputable def Mt (P : B → MvPolynomial B ℂ) (T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)) (ν : Fin r → ℕ) (y v : B → ℂ) (t : ℂ) : (B → ℂ) →L[ℂ] (B → ℂ) :=
  (qq T).comp (fderiv ℂ (Qm P) (y + t • v)) + ∑ j, ∑ i ∈ Finset.range (nn P), if ν j + 1 ≤ i then t ^ (i - (ν j + 1)) • (T j).comp (fderiv ℂ (G P i y) v) else 0

theorem DQ_cont : Continuous fun z => fderiv ℂ (Qm P) z := continuous_iff_continuousAt.2 fun z => (Qm_ana P z).fderiv.continuousAt

theorem Mt_cont (y v : B → ℂ) : Continuous (Mt P T ν y v) := by
  refine Continuous.add ?_ ?_
  · exact continuous_const.clm_comp (DQ_cont.comp (by fun_prop))
  · refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
    split_ifs
    · fun_prop
    · fun_prop

/-- `Q(y+tv)` through `T_j`: the value is `t^(ν_j+1)` times a polynomial in `t` -/
noncomputable def Rt (P : B → MvPolynomial B ℂ) (T : (B → ℂ) →L[ℂ] (B → ℂ)) (ν : ℕ) (t : ℂ) (y v : B → ℂ) : B → ℂ := ∑ i ∈ Finset.range (nn P), if ν + 1 ≤ i then t ^ (i - (ν + 1)) • T (G P i y v) else 0

theorem Rt_cont (T : (B → ℂ) →L[ℂ] (B → ℂ)) (ν : ℕ) : Continuous fun x : ℂ × (B → ℂ) × (B → ℂ) => Rt P T ν x.1 x.2.1 x.2.2 := by
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact (continuous_fst.pow _).smul (T.continuous.comp ((G_cont P i).comp continuous_snd))
  · fun_prop

theorem Rt_zero (T : (B → ℂ) →L[ℂ] (B → ℂ)) (ν : ℕ) (y v : B → ℂ) : Rt P T ν 0 y v = T (G P (ν + 1) y v) := by
  unfold Rt
  by_cases h : ν + 1 < nn P
  · rw [Finset.sum_eq_single (ν + 1) (fun i _ hi => ?_) (fun h' => absurd (Finset.mem_range.2 h) h')]
    · simp
    · split_ifs with h2
      · rw [zero_pow (by omega), zero_smul]
      · rfl
  · rw [G_ge P (not_lt.1 h), map_zero]
    exact Finset.sum_eq_zero fun i hi => by rw [if_neg]; have := Finset.mem_range.1 hi; omega

variable (hS : Sys P R a w m C)

include hS

/-- the parts `T_j G_i` with `i ≤ ν_j` are 0 -/
theorem Good.low (hG : Good P R a w m y J T ν) (j : Fin r) {i : ℕ} (hi : i < ν j + 1) (v : B → ℂ) : T j (G P i y v) = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [G_z]; exact (hG.loc j).Q0
  · exact (hG.loc j).low hS.sys hS.ne i h hi v

theorem Good.Rt_eq (hG : Good P R a w m y J T ν) (j : Fin r) (t : ℂ) (v : B → ℂ) : T j (Qm P (y + t • v)) = t ^ (ν j + 1) • Rt P (T j) (ν j) t y v := by
  rw [expand, map_sum, Rt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  split_ifs with h
  · rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]
  · rw [hG.low hS j (not_le.1 h), smul_zero, smul_zero]

theorem Good.lowD (hG : Good P R a w m y J T ν) (j : Fin r) {i : ℕ} (hi : i < ν j + 1) (v η : B → ℂ) : T j (fderiv ℂ (G P i y) v η) = 0 := by
  have h1 := (T j).hasFDerivAt.comp v (G_anav P i y v).differentiableAt.hasFDerivAt
  rw [show (T j ∘ G P i y) = fun _ => 0 from funext fun x => hG.low hS j hi x] at h1
  exact congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L η) (h1.unique (hasFDerivAt_const 0 v))

theorem Good.TD (hG : Good P R a w m y J T ν) (j : Fin r) (t : ℂ) (v η : B → ℂ) :
    t • T j (fderiv ℂ (Qm P) (y + t • v) η) = t ^ (ν j + 1) • ∑ i ∈ Finset.range (nn P), (if ν j + 1 ≤ i then t ^ (i - (ν j + 1)) • T j (fderiv ℂ (G P i y) v η) else 0) := by
  rw [DQ_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul, hom_d (G_anav P i y) (fun c z => G_smul P i y z c), map_smul]
  split_ifs with h
  · rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]
  · rw [hG.lowD hS j (not_le.1 h), smul_zero, smul_zero]

/-- `M(t) = q dQ + ∑ t^(-ν_j) T_j dQ` for `t ≠ 0` -/
theorem Good.Mt_ne (hG : Good P R a w m y J T ν) {t : ℂ} (ht : t ≠ 0) (v η : B → ℂ) :
    Mt P T ν y v t η = qq T (fderiv ℂ (Qm P) (y + t • v) η) + ∑ j, (t ^ ν j)⁻¹ • T j (fderiv ℂ (Qm P) (y + t • v) η) := by
  have h : ∀ j, (t ^ ν j)⁻¹ • T j (fderiv ℂ (Qm P) (y + t • v) η) = ∑ i ∈ Finset.range (nn P), (if ν j + 1 ≤ i then t ^ (i - (ν j + 1)) • T j (fderiv ℂ (G P i y) v η) else 0) := by
    intro j
    rw [inv_smul_eq_iff₀ (pow_ne_zero _ ht)]
    refine smul_right_injective _ ht ?_
    show t • _ = t • _
    rw [hG.TD hS j t v η, smul_smul, pow_succ, mul_comm]
  simp only [Mt, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit hS in
theorem Good.Tq (hG : Good P R a w m y J T ν) (j : Fin r) (x : B → ℂ) : T j (qq T x) = 0 := by
  rw [qq_apply, map_sub, map_sum, Finset.sum_eq_single j (fun i _ hi => hG.ort j i (Ne.symm hi) x) (fun h => absurd (Finset.mem_univ _) h), (hG.loc j).TT, sub_self]

omit hS in
theorem Good.Ts (hG : Good P R a w m y J T ν) (j : Fin r) (x : Fin r → B → ℂ) : T j (∑ i, T i (x i)) = T j (x j) := by
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => hG.ort j i (Ne.symm hi) _) (fun h => absurd (Finset.mem_univ _) h), (hG.loc j).TT]

omit hS in
theorem Good.qT (hG : Good P R a w m y J T ν) (j : Fin r) (x : B → ℂ) : qq T (T j x) = 0 := by
  rw [qq_apply, Finset.sum_eq_single j (fun i _ hi => hG.ort i j hi _) (fun h => absurd (Finset.mem_univ _) h), (hG.loc j).TT, sub_self]

theorem Good.At_Mt (hG : Good P R a w m y J T ν) {t : ℂ} (ht : t ≠ 0) (v : B → ℂ) : (At T ν t).comp (Mt P T ν y v t) = fderiv ℂ (Qm P) (y + t • v) := by
  refine ContinuousLinearMap.ext fun η => ?_
  rw [ContinuousLinearMap.comp_apply, hG.Mt_ne hS ht]
  set X := fderiv ℂ (Qm P) (y + t • v) η
  have h1 : ∀ j, T j (qq T X + ∑ j, (t ^ ν j)⁻¹ • T j X) = (t ^ ν j)⁻¹ • T j X := fun j => by
    rw [map_add, hG.Tq, zero_add]
    have := hG.Ts j (fun i => (t ^ ν i)⁻¹ • X)
    simp only [map_smul] at this; exact this
  simp only [At, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, h1]
  rw [add_assoc, ← Finset.sum_add_distrib, qq_apply]
  have h2 : ∀ j, (t ^ ν j)⁻¹ • T j X + (t ^ ν j - 1) • (t ^ ν j)⁻¹ • T j X = T j X := fun j => by
    have := pow_ne_zero (ν j) ht
    rw [smul_smul, ← add_smul]
    convert one_smul ℂ (T j X) using 2; field_simp; ring
  rw [Finset.sum_congr rfl fun j _ => h2 j, sub_add_cancel]

/-- **the scaled differential is invertible at `t = 0`** -/
theorem Good.det0 (hG : Good P R a w m y J T ν) {v : B → ℂ} (hv : ∀ b ∈ R, a b y = 0 → a b v ≠ 0) : (Mt P T ν y v 0).det ≠ 0 := by
  classical
  let R1 := R.filter fun b => a b y = 0
  let R2 := R.filter fun b => ¬ a b y = 0
  have hR1 : R1 = Finset.univ.biUnion J := by
    ext b; simp only [R1, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => hG.cov b h.1 h.2, fun ⟨j, h⟩ => ⟨(hG.loc j).sub h, (hG.loc j).ay b h⟩⟩
  have hdis : ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
    intro i j hij
    refine Finset.disjoint_left.2 fun b h1 h2 => ?_
    have h3 := hG.ort i j hij (w b)
    rw [(hG.loc j).Tw b h2, (hG.loc i).Tw b h1] at h3
    have := (hG.loc i).n1 b h1; rw [h3, map_zero] at this; exact zero_ne_one this
  have hcard : ∑ j, m * (J j).card = m * R1.card := by
    rw [hR1, Finset.card_biUnion fun i _ j _ hij => hdis i j hij, Finset.mul_sum]
  let f : ℂ → ℂ := fun t => C * ((∏ b ∈ R1, a b v ^ m) * ∏ b ∈ R2, (a b y + t * a b v) ^ m)
  have h1 : ∀ t : ℂ, t ≠ 0 → (Mt P T ν y v t).det = f t := by
    intro t ht
    have e1 : (fderiv ℂ (Qm P) (y + t • v)).det = (At T ν t).det * (Mt P T ν y v t).det := by
      rw [← hG.At_Mt hS ht v]
      exact LinearMap.det_comp ((At T ν t : (B → ℂ) →L[ℂ] (B → ℂ)) : (B → ℂ) →ₗ[ℂ] (B → ℂ)) (Mt P T ν y v t : (B → ℂ) →ₗ[ℂ] (B → ℂ))
    have e2 : (At T ν t).det = t ^ (m * R1.card) := by rw [← hcard]; exact det_At hG.loc hG.ort t
    have e3 : ∏ b ∈ R, a b (y + t • v) ^ m = t ^ (m * R1.card) * ((∏ b ∈ R1, a b v ^ m) * ∏ b ∈ R2, (a b y + t * a b v) ^ m) := by
      rw [← Finset.prod_filter_mul_prod_filter_not R (fun b => a b y = 0), ← mul_assoc]
      congr 1
      · rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b hb => ?_
        rw [map_add, (Finset.mem_filter.1 hb).2, zero_add, map_smul, smul_eq_mul, mul_pow]
      · exact Finset.prod_congr rfl fun b _ => by rw [map_add, map_smul, smul_eq_mul]
    rw [hS.det, e2, e3] at e1
    refine mul_left_cancel₀ (pow_ne_zero (m * R1.card) ht) ?_
    rw [← e1]; simp only [f]; ring
  have h2 : (Mt P T ν y v 0).det = f 0 := by
    have c1 : Continuous fun t => (Mt P T ν y v t).det := ContinuousLinearMap.continuous_det.comp (Mt_cont y v)
    have c2 : Continuous f := by
      refine continuous_const.mul (continuous_const.mul (continuous_finsetProd _ fun b _ => ?_)); fun_prop
    exact congrFun (c1.ext_on (dense_compl_singleton (0 : ℂ)) c2 fun t ht => h1 t ht) 0
  rw [h2]
  refine mul_ne_zero hS.C0 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun b hb => pow_ne_zero _ ?_))
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb; exact hv b h3 h4
  · rw [zero_mul, add_zero]; exact (Finset.mem_filter.1 hb).2

omit hS in
theorem Mt_zero (v η : B → ℂ) : Mt P T ν y v 0 η = qq T (fderiv ℂ (Qm P) y η) + ∑ j, T j (fderiv ℂ (G P (ν j + 1) y) v η) := by
  simp only [Mt, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, zero_smul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ν j + 1 < nn P
  · rw [Finset.sum_eq_single (ν j + 1) (fun i _ hi => ?_) (fun h' => absurd (Finset.mem_range.2 h) h')]
    · simp
    · split_ifs with h2
      · rw [zero_pow (by omega)]; simp
      · rfl
  · rw [show G P (ν j + 1) y = fun _ => 0 from funext fun x => G_ge P (not_lt.1 h) y x]
    rw [Finset.sum_eq_zero fun i hi => ?_]
    · simp
    · rw [if_neg]; · rfl
      have := Finset.mem_range.1 hi; omega

theorem Good.inj0 (hG : Good P R a w m y J T ν) {v : B → ℂ} (hv : ∀ b ∈ R, a b y = 0 → a b v ≠ 0) : Function.Injective (Mt P T ν y v 0) := by
  exact inj_of_det (hG.det0 hS hv)

/-- the differential at `y`, seen across the flat, is injective on the flat -/
theorem Good.hinj (hG : Good P R a w m y J T ν) {x : B → ℂ} (h1 : ∑ j, T j x = 0) (h2 : qq T (fderiv ℂ (Qm P) y x) = 0) : x = 0 := by
  obtain ⟨v, hv⟩ := (dense_reg R a hS.ne).nonempty
  have h3 : ∀ j, T j x = 0 := fun j => by have := hG.Ts j (fun _ => x); rw [h1, map_zero] at this; exact this.symm
  refine hG.inj0 hS (v := v) (fun b hb _ => hv b hb) ?_
  rw [map_zero, Mt_zero, h2, zero_add]
  exact Finset.sum_eq_zero fun j _ => (hG.loc j).first hS.sys hS.ne (Nat.succ_pos _) (fun i _ hi x => hG.low hS j hi x) v (h3 j)

omit hS in
/-- the differential at `y` maps a local root to a multiple of it -/
theorem Good.Dw (hG : Good P R a w m y J T ν) {j : Fin r} {b : ι} (hb : b ∈ J j) : fderiv ℂ (Qm P) y (w b) = a b (fderiv ℂ (Qm P) y (w b)) • w b := by
  have hL := hG.loc j
  have hy : sr a w b y = y := by rw [sr_apply, hL.ay b hb, mul_zero, zero_smul, sub_zero]
  have h2 : HasFDerivAt (fun v => Qm P (sr a w b v)) ((fderiv ℂ (Qm P) (sr a w b y)).comp (sr a w b)) y := (Qm_ana P _).differentiableAt.hasFDerivAt.comp y (sr a w b).hasFDerivAt
  have h3 : HasFDerivAt (fun v => Qm P (sr a w b v)) ((sr a w b).comp (fderiv ℂ (Qm P) y)) y := by
    rw [show (fun v => Qm P (sr a w b v)) = fun v => sr a w b (Qm P v) from funext fun v => by rw [sr_apply, hL.refl b hb, sr_apply]]
    exact (sr a w b).hasFDerivAt.comp y (Qm_ana P y).differentiableAt.hasFDerivAt
  have h4 := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L (w b)) (h2.unique h3)
  simp only [ContinuousLinearMap.comp_apply] at h4
  rw [hy, sr_apply, sr_apply, hL.n1 b hb, map_sub, map_smul] at h4
  set u := fderiv ℂ (Qm P) y (w b)
  have h5 : (2 : ℂ) • (a b u • w b) = (2 : ℂ) • u := by
    rw [smul_smul]
    have h6 : u - (2 * 1 : ℂ) • u + (2 * a b u) • w b = u := by rw [h4]; abel
    have h7 : (2 : ℂ) • u = (2 * 1 : ℂ) • u := by rw [mul_one]
    rw [h7, ← sub_eq_zero]
    have h8 := sub_eq_zero.2 h6
    rw [← h8]; abel
  exact (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h5).symm

omit hS in
theorem Good.qw (hG : Good P R a w m y J T ν) {j : Fin r} {b : ι} (hb : b ∈ J j) : qq T (w b) = 0 := by
  have := hG.Tq
  rw [qq_apply, sub_eq_zero, Finset.sum_eq_single j (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h), (hG.loc j).Tw b hb]
  rw [← (hG.loc j).Tw b hb]; exact hG.ort i j hi _

omit hS in
theorem Good.qD (hG : Good P R a w m y J T ν) (j : Fin r) (x : B → ℂ) : qq T (fderiv ℂ (Qm P) y (T j x)) = 0 := by
  have h1 := congrArg (fun x => qq T (fderiv ℂ (Qm P) y x)) ((hG.loc j).cas x)
  simp only [map_smul, map_sum] at h1
  rw [Finset.sum_eq_zero fun b hb => by rw [hG.Dw hb, map_smul, hG.qw hb, smul_zero, smul_zero]] at h1
  have := (smul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hG.pos j)
  exact this

/-- the leading part is not 0 -/
theorem Good.lead_ne (hG : Good P R a w m y J T ν) (j : Fin r) (hj : (J j).Nonempty) : ∃ v, T j (G P (ν j + 1) y v) ≠ 0 := by
  by_contra hc; push_neg at hc
  obtain ⟨b, hb⟩ := hj
  obtain ⟨v, hv⟩ := (dense_reg R a hS.ne).nonempty
  have h0 : w b = 0 := by
    refine hG.inj0 hS (v := v) (fun b hb _ => hv b hb) ?_
    rw [map_zero, Mt_zero, ← (hG.loc j).Tw b hb, hG.qD, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = j
    · subst hi
      have h1 := (T i).hasFDerivAt.comp v (G_anav P (ν i + 1) y v).differentiableAt.hasFDerivAt
      rw [show (T i ∘ G P (ν i + 1) y) = fun _ => 0 from funext fun x => hc x] at h1
      exact congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L _) (h1.unique (hasFDerivAt_const 0 v))
    · exact (hG.loc i).first hS.sys hS.ne (Nat.succ_pos _) (fun k _ hk x => hG.low hS i hk x) v (hG.ort i j hi _)
  have := (hG.loc j).n1 b hb; rw [h0, map_zero] at this; exact zero_ne_one this

omit hS in
/-- Euler along the line -/
theorem euler_line (t : ℂ) (y v : B → ℂ) : t • fderiv ℂ (Qm P) (y + t • v) v = ∑ i ∈ Finset.range (nn P), ((i : ℂ) * t ^ i) • G P i y v := by
  rw [DQ_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hom_d (G_anav P i y) (fun c z => G_smul P i y z c), euler1 (G_anav P i y) (fun c z => G_smul P i y z c), smul_smul, mul_comm]

omit hS in
theorem G_one (y v : B → ℂ) : fderiv ℂ (Qm P) y v = G P 1 y v := by
  have h1 : Continuous fun t : ℂ => fderiv ℂ (Qm P) (y + t • v) v := (DQ_cont.comp (by fun_prop)).clm_apply continuous_const
  have h2 : Continuous fun t : ℂ => ∑ i ∈ Finset.range (nn P), ((i : ℂ) * t ^ (i - 1)) • G P i y v := continuous_finsetSum _ fun i _ => by fun_prop
  have h3 := congrFun (h1.ext_on (dense_compl_singleton (0 : ℂ)) h2 fun t ht => by
    refine smul_right_injective _ (show t ≠ 0 from ht) ?_
    show t • _ = t • _
    rw [euler_line, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with _ | i
    · simp
    · rw [smul_smul, pow_succ, Nat.add_sub_cancel]; ring_nf) 0
  simp only [zero_smul, add_zero] at h3
  rw [h3]
  by_cases h : 1 < nn P
  · rw [Finset.sum_eq_single 1 (fun i _ hi => ?_) (fun h' => absurd (Finset.mem_range.2 h) h')]
    · simp
    · rcases i with _ | _ | i
      · simp
      · exact absurd rfl hi
      · simp
  · rw [G_ge P (not_lt.1 h)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show i = 0 by omega]; simp

/-- **the vector field `(dQ)^{-1} ∑ (ν_j+1) T_j Q` is `t v + O(t^2)` at `y + t v`** -/
theorem Good.vf (hG : Good P R a w m y J T ν) {v : B → ℂ} (hv : ∀ b ∈ R, a b y = 0 → a b v ≠ 0) (hvT : ∑ j, T j v = v) {N : (B → ℂ) → B → ℂ} {D : (B → ℂ) → ℂ} (hNc : Continuous N) (hDc : Continuous D)
    (hN : ∀ z, fderiv ℂ (Qm P) z (N z) = D z • ∑ j, ((ν j + 1 : ℕ) : ℂ) • T j (Qm P z)) :
    (fun t : ℂ => N (y + t • v) - (t * D (y + t • v)) • v) =O[𝓝 0] fun t => t ^ 2 := by
  let g : ℂ → B → ℂ := fun t => D (y + t • v) • ((-∑ i ∈ Finset.range (nn P), if 2 ≤ i then ((i : ℂ) * t ^ (i - 2)) • qq T (G P i y v) else 0) +
    ∑ j, ∑ i ∈ Finset.range (nn P), if ν j + 2 ≤ i then ((((ν j + 1 : ℕ) : ℂ) - i) * t ^ (i - (ν j + 2))) • T j (G P i y v) else 0)
  have hgc : Continuous g := by
    refine (hDc.comp (by fun_prop)).smul (Continuous.add (continuous_finsetSum _ fun i _ => ?_).neg (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_)) <;> split_ifs <;> fun_prop
  let ρ : ℂ → B → ℂ := fun t => N (y + t • v) - (t * D (y + t • v)) • v
  have hρc : Continuous ρ := by
    have h1 : Continuous fun t : ℂ => y + t • v := by fun_prop
    exact (hNc.comp h1).sub ((continuous_id.mul (hDc.comp h1)).smul continuous_const)
  have hq1 : qq T (G P 1 y v) = 0 := by
    rw [← G_one, ← hvT, map_sum, map_sum]; exact Finset.sum_eq_zero fun j _ => hG.qD j v
  have hne : ∀ t : ℂ, t ≠ 0 → Mt P T ν y v t (ρ t) = t ^ 2 • g t := by
    intro t ht
    have e1 : fderiv ℂ (Qm P) (y + t • v) (ρ t) = D (y + t • v) • (∑ j, ((ν j + 1 : ℕ) : ℂ) • T j (Qm P (y + t • v)) - ∑ i ∈ Finset.range (nn P), ((i : ℂ) * t ^ i) • G P i y v) := by
      show fderiv ℂ (Qm P) (y + t • v) (N (y + t • v) - (t * D (y + t • v)) • v) = _
      rw [map_sub, hN, map_smul, mul_comm, mul_smul, euler_line, smul_sub]
    rw [hG.Mt_ne hS ht, e1]
    simp only [map_smul]
    rw [Finset.sum_congr rfl fun j _ => smul_comm ((t ^ ν j)⁻¹) (D (y + t • v)) _, ← Finset.smul_sum, ← smul_add, smul_comm (t ^ 2) (D (y + t • v))]
    congr 1
    rw [smul_add]
    congr 1
    · rw [map_sub, map_sum, Finset.sum_eq_zero fun j _ => ?_, zero_sub, map_sum, smul_neg, Finset.smul_sum]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        split_ifs with h
        · rw [smul_smul]; congr 1
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' h]
        · rcases i with _ | _ | i
          · simp
          · rw [zero_add, hq1, smul_zero, smul_zero]
          · omega
      · rw [map_smul, hG.qT j, smul_zero]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := hG.Ts j (fun i => ((ν i + 1 : ℕ) : ℂ) • Qm P (y + t • v))
      simp only [map_smul] at h1
      rw [map_sub, h1, expand, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, smul_smul, ← sub_smul, smul_smul]
      split_ifs with h
      · rw [smul_smul]; congr 1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        have := pow_ne_zero (ν j) ht
        rw [show ν j + 2 + k - (ν j + 2) = k by omega, show t ^ (ν j + 2 + k) = t ^ ν j * (t ^ 2 * t ^ k) by ring]
        field_simp
      · by_cases h2 : i = ν j + 1
        · subst h2; rw [sub_self, mul_zero, zero_smul, smul_zero]
        · rw [hG.low hS j (by omega), smul_zero, smul_zero]
  have hall : ∀ t : ℂ, Mt P T ν y v t (ρ t) = t ^ 2 • g t := fun t =>
    congrFun (((Mt_cont y v).clm_apply hρc).ext_on (dense_compl_singleton (0 : ℂ)) ((continuous_pow 2).smul hgc) fun t ht => hne t ht) t
  have hinv : (Mt P T ν y v 0).IsInvertible := NFLIN.inv_of_inj (hG.inj0 hS hv)
  have hci : ContinuousAt (fun t => (Mt P T ν y v t).inverse) 0 :=
    ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := Mt P T ν y v) (hinv.contDiffAt_map_inverse (n := 0)).continuousAt (Mt_cont y v).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ρ t = t ^ 2 • (Mt P T ν y v t).inverse (g t) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), (Mt P T ν y v t).det ≠ 0 := (ContinuousLinearMap.continuous_det.comp (Mt_cont y v)).continuousAt.eventually_ne (hG.det0 hS hv)
    filter_upwards [h1] with t ht
    have h2 : (Mt P T ν y v t).IsInvertible := NFLIN.inv_of_inj (inj_of_det ht)
    rw [← map_smul, ← hall t, h2.inverse_apply_eq.2 rfl]
  have h3 : ContinuousAt (fun t => (Mt P T ν y v t).inverse (g t)) 0 := hci.clm_apply hgc.continuousAt
  have h4 : (fun t : ℂ => t ^ 2 • (Mt P T ν y v t).inverse (g t)) =O[𝓝 0] fun t => t ^ 2 := by
    have := (isBigO_refl (fun t : ℂ => t ^ 2) (𝓝 0)).smul (h3.isBigO_one ℂ)
    simpa using this
  exact h4.congr' (hev.mono fun t ht => ht.symm) (Eventually.of_forall fun _ => rfl)

end NFEXP

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFEXP

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type}

/-- the polynomial of a linear form -/
noncomputable def lf (l : (B → ℂ) →L[ℂ] ℂ) : MvPolynomial B ℂ := ∑ i, C (l (Pi.single i 1)) * X i

theorem clm_sum (l : (B → ℂ) →L[ℂ] ℂ) (x : B → ℂ) : l x = ∑ i, l (Pi.single i 1) * x i := by
  have h : x = ∑ i, x i • (Pi.single i 1 : B → ℂ) := by funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem eval_lf (l : (B → ℂ) →L[ℂ] ℂ) (x : B → ℂ) : eval x (lf l) = l x := by rw [clm_sum l x]; simp [lf]

theorem lf_ne {l : (B → ℂ) →L[ℂ] ℂ} (h : l ≠ 0) : ∃ i, l (Pi.single i 1) ≠ 0 := by
  by_contra hc; push_neg at hc
  exact h (ContinuousLinearMap.ext fun x => by rw [clm_sum]; simp [hc])

theorem lf_irr {l : (B → ℂ) →L[ℂ] ℂ} (h : l ≠ 0) : Irreducible (lf l) := by
  obtain ⟨i, hi⟩ := lf_ne h
  have hc : (lf l).coeff (Finsupp.single i 1) = l (Pi.single i 1) := by
    rw [lf, coeff_sum, Finset.sum_eq_single i]
    · rw [coeff_C_mul, coeff_X', if_pos rfl, mul_one]
    · intro j _ hj
      rw [coeff_C_mul, coeff_X', if_neg, mul_zero]
      intro h; exact hj ((Finsupp.single_left_inj one_ne_zero).mp h)
    · simp
  have h0 : lf l ≠ 0 := fun h => hi (by rw [← hc, h]; rfl)
  have hh : (lf l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  refine irreducible_of_totalDegree_eq_one (hh.totalDegree h0) fun x hx => ?_
  have := hx (Finsupp.single i 1)
  rw [hc] at this
  exact isUnit_of_dvd_unit this (isUnit_iff_ne_zero.mpr hi)

theorem dvd_of_vanish {l : (B → ℂ) →L[ℂ] ℂ} (hl : l ≠ 0) {q : MvPolynomial B ℂ} (h : ∀ x, l x = 0 → eval x q = 0) : lf l ∣ q := by
  have hp : Prime (lf l) := (lf_irr hl).prime
  have hP : (Ideal.span {lf l}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h1 : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {lf l})) := fun x hx => by
    have h2 : eval x (lf l) = 0 := hx (lf l) (Ideal.mem_span_singleton_self _)
    rw [eval_lf] at h2
    exact h x h2
  rw [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at h1
  exact Ideal.mem_span_singleton.mp h1

theorem pow_dvd_deriv (D : Derivation ℂ (MvPolynomial B ℂ) (MvPolynomial B ℂ)) {l q : MvPolynomial B ℂ} {m : ℕ}
    (h : l ^ (m + 1) ∣ q) : l ^ m ∣ D q := by
  obtain ⟨r, rfl⟩ := h
  rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
  refine dvd_add ?_ ?_
  · exact Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_succ m)) _
  · rw [smul_eq_mul]
    refine Dvd.dvd.mul_left ⟨((m + 1 : ℕ) : MvPolynomial B ℂ) * D l, ?_⟩ _
    rw [nsmul_eq_mul, smul_eq_mul]; ring

/-- the derivative of a polynomial -/
theorem hasFD (p : MvPolynomial B ℂ) (z : B → ℂ) : HasFDerivAt (fun z => eval z p) (∑ k, eval z (pderiv k p) • (ContinuousLinearMap.proj k : (B → ℂ) →L[ℂ] ℂ)) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : HasFDerivAt (fun _ : B → ℂ => c) (0 : (B → ℂ) →L[ℂ] ℂ) z := hasFDerivAt_const c z
    simp only [eval_C]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    rw [ContinuousLinearMap.sum_apply]
    exact (Finset.sum_eq_zero fun k _ => by rw [pderiv_C, map_zero]; exact zero_mul _).symm
  | add p q hp hq =>
    have h := hp.fun_add hq
    simp only [map_add]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (add_mul _ _ _).symm
  | mul_X p i hp =>
    have h1 : HasFDerivAt (fun z : B → ℂ => z i) (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ) z := (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).hasFDerivAt
    have h2 := hp.mul h1
    simp only [map_mul, eval_X]
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Derivation.leibniz, pderiv_X, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk.symm, hk]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

variable {P : B → MvPolynomial B ℂ} {R : Finset ι} {a : ι → (B → ℂ) →L[ℂ] ℂ} {w : ι → B → ℂ} {m : ℕ} {C' : ℂ} {y : B → ℂ} {r : ℕ} {J : Fin r → Finset ι} {T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)} {ν : Fin r → ℕ}

/-- the Jacobian matrix, with polynomial entries -/
noncomputable def JP (P : B → MvPolynomial B ℂ) : Matrix B B (MvPolynomial B ℂ) := Matrix.of fun i k => pderiv k (P i)

theorem DQ_mat (z η : B → ℂ) : fderiv ℂ (Qm P) z η = ((JP P).map (eval z)).mulVec η := by
  have h : HasFDerivAt (Qm P) (ContinuousLinearMap.pi fun i => ∑ k, eval z (pderiv k (P i)) • (ContinuousLinearMap.proj k : (B → ℂ) →L[ℂ] ℂ)) z := hasFDerivAt_pi.2 fun i => hasFD (P i) z
  rw [h.fderiv]
  funext i
  simp [Matrix.mulVec, dotProduct, JP, ContinuousLinearMap.sum_apply]

theorem DQ_det (z : B → ℂ) : (fderiv ℂ (Qm P) z).det = eval z (JP P).det := by
  have h : (fderiv ℂ (Qm P) z : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = Matrix.toLin' ((JP P).map (eval z)) := LinearMap.ext fun η => by rw [Matrix.toLin'_apply]; exact DQ_mat z η
  show LinearMap.det (fderiv ℂ (Qm P) z : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = _
  rw [h, LinearMap.det_toLin', ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem Rt_cont_t (S : (B → ℂ) →L[ℂ] (B → ℂ)) (l : (B → ℂ) →L[ℂ] ℂ) (n k : ℕ) (y v : B → ℂ) : Continuous fun t : ℂ => t ^ k * l (Rt P S n t y v) := by
  have h : Continuous fun t : ℂ => ((t, y, v) : ℂ × (B → ℂ) × (B → ℂ)) := by fun_prop
  have h2 := (Rt_cont (P := P) S n).comp h
  exact (continuous_pow k).mul (l.continuous.comp h2)

/-- at a point where `g l^k = f` and `f` has the order `n > k` along a line, `g` is 0 -/
theorem step_zero {f g : MvPolynomial B ℂ} {l : (B → ℂ) →L[ℂ] ℂ} {k n : ℕ} (hkn : k < n) (hg : f = lf l ^ k * g) {y u : B → ℂ} (h0 : l y = 0) (hu : l u = 1) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (h : ∀ t : ℂ, eval (y + t • u) f = t ^ n * φ t) : eval y g = 0 := by
  have h3 : ∀ t : ℂ, t ≠ 0 → eval (y + t • u) g = t ^ (n - k) * φ t := by
    intro t ht
    have h4 := h t
    rw [hg, map_mul, map_pow, eval_lf, map_add, h0, map_smul, hu, zero_add, smul_eq_mul, mul_one] at h4
    refine mul_left_cancel₀ (pow_ne_zero k ht) ?_
    rw [h4, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn.le]
  have c1 : Continuous fun t : ℂ => eval (y + t • u) g := (MvPolynomial.continuous_eval g).comp (by fun_prop)
  have h5 := congrFun (c1.ext_on (dense_compl_singleton (0 : ℂ)) ((continuous_pow _).mul hφ) fun t ht => h3 t ht) 0
  simp only [zero_smul, add_zero] at h5
  rw [h5]; show (0 : ℂ) ^ (n - k) * φ 0 = 0
  rw [zero_pow (by omega), zero_mul]

variable (hS : Sys P R a w m C') (hG : Good P R a w m y J T ν) (hm : m ≠ 0) (hprop : ∀ b ∈ R, ∀ b' ∈ R, b ≠ b' → ∃ x, a b x = 0 ∧ a b' x ≠ 0)

include hS hG hm hprop

/-- **the component of `Q` along a local root `b` is divisible by `b^(m+1)`** -/
theorem Good.dvd_comp {j : Fin r} {b : ι} (hb : b ∈ J j) : lf (a b) ^ (m + 1) ∣ ∑ i, C (a b (Pi.single i 1)) * P i := by
  classical
  have hL := hG.loc j
  have hbR := hL.sub hb
  have hev : ∀ z, eval z (∑ i, C (a b (Pi.single i 1)) * P i) = a b (Qm P z) := fun z => by rw [clm_sum]; simp [Qm]
  set f := ∑ i, C (a b (Pi.single i 1)) * P i
  have hpr : Prime (lf (a b)) := (lf_irr (hS.ne b hbR)).prime
  obtain ⟨S, hSd⟩ : ∃ S : (B → ℂ) →L[ℂ] (B → ℂ), S = (a b).smulRight (w b) := ⟨_, rfl⟩
  have hSa : ∀ x, a b (S x) = a b x := fun x => by rw [hSd, ContinuousLinearMap.smulRight_apply, map_smul, hL.n1 b hb, smul_eq_mul, mul_one]
  have hgood : ∀ y', a b y' = 0 → (∀ b' ∈ R, b' ≠ b → a b' y' ≠ 0) → Good P R a w m y' (r := 1) (fun _ => {b}) (fun _ => S) (fun _ => m) := by
    intro y' h0 h1
    subst hSd
    refine ⟨fun _ => ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i j h => absurd (Subsingleton.elim i j) h, fun b' hb' h' => ⟨0, ?_⟩, fun _ => hm⟩
    · simp [hL.n1 b hb]
    · simpa using hbR
    · simpa using h0
    · simpa using hL.n1 b hb
    · simp [hL.n1 b hb]
    · simp [hL.n1 b hb]
    · intro b' hb' h2 h3
      exact absurd h2 (h1 b' hb' (by simpa using h3))
    · intro b' hb' z; rw [Finset.mem_singleton.1 hb']; exact hL.refl b hb z
    · intro x hx; simp [hx b (Finset.mem_singleton_self b)]
    · intro x; simp [mul_smul]
    · by_contra hc; exact h1 b' hb' (by simpa using hc) h'
  have hstep : ∀ k, k ≤ m + 1 → lf (a b) ^ k ∣ f := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨g, hg⟩ := ih (by omega)
      have h1 : lf (a b) ∣ g * ∏ b' ∈ R.erase b, lf (a b') := by
        refine dvd_of_vanish (hS.ne b hbR) fun y' h0 => ?_
        rw [map_mul, map_prod]
        by_cases h2 : ∀ b' ∈ R, b' ≠ b → a b' y' ≠ 0
        · have hG' := hgood y' h0 h2
          rw [step_zero (n := m + 1) (by omega) hg h0 (hL.n1 b hb) (φ := fun t => t ^ 0 * a b (Rt P S m t y' (w b))) (Rt_cont_t S (a b) m 0 y' (w b)) (fun t => ?_), zero_mul]
          have h := congrArg (a b) (hG'.Rt_eq hS 0 t (w b))
          rw [map_smul, hSa, smul_eq_mul] at h
          rw [hev, h, pow_zero, one_mul]
        · push_neg at h2
          obtain ⟨b', h3, h4, h5⟩ := h2
          rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h4, h3⟩) (by rw [eval_lf, h5]), mul_zero]
      have h2 : lf (a b) ∣ g := by
        refine (hpr.dvd_or_dvd h1).resolve_right fun h => ?_
        obtain ⟨b', hb', h3⟩ := hpr.exists_mem_finset_dvd h
        obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hb'
        obtain ⟨x, h6, h7⟩ := hprop b hbR b' h5 (Ne.symm h4)
        obtain ⟨q, hq⟩ := h3
        have := congrArg (eval x) hq
        rw [map_mul, eval_lf, eval_lf, h6, zero_mul] at this
        exact h7 this
      rw [hg, pow_succ]; exact mul_dvd_mul_left _ h2
  exact hstep _ le_rfl

/-- **the vector field `(dQ)^{-1} ∑ (ν_j + 1) T_j Q` has a polynomial numerator, and a denominator that is not 0 at `y`** -/
theorem Good.ND : ∃ (N : B → MvPolynomial B ℂ) (D : MvPolynomial B ℂ), eval y D ≠ 0 ∧ ∀ z, fderiv ℂ (Qm P) z (fun k => eval z (N k)) = eval z D • ∑ j, ((ν j + 1 : ℕ) : ℂ) • T j (Qm P z) := by
  classical
  let R1 := Finset.univ.biUnion J
  have hR1 : ∀ b, b ∈ R1 ↔ b ∈ R ∧ a b y = 0 := by
    intro b; simp only [R1, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => ⟨(hG.loc j).sub h, (hG.loc j).ay b h⟩, fun h => hG.cov b h.1 h.2⟩
  let L : MvPolynomial B ℂ := ∏ b ∈ R1, lf (a b) ^ m
  let D : MvPolynomial B ℂ := C C' * ∏ b ∈ R \ R1, lf (a b) ^ m
  have hdet : (JP P).det = L * D := by
    refine MvPolynomial.funext fun z => ?_
    rw [← DQ_det, hS.det, ← Finset.prod_sdiff (show R1 ⊆ R from fun b hb => ((hR1 b).1 hb).1)]
    simp only [L, D, map_mul, map_prod, map_pow, eval_lf, eval_C]; ring
  let Tm : Fin r → B → B → ℂ := fun j i k => T j (Pi.single k 1) i
  let rhs : B → MvPolynomial B ℂ := fun i => ∑ j, C ((ν j + 1 : ℕ) : ℂ) * ∑ k, C (Tm j i k) * P k
  have hrhs : ∀ z, (fun i => eval z (rhs i)) = ∑ j, ((ν j + 1 : ℕ) : ℂ) • T j (Qm P z) := by
    intro z; funext i
    rw [Finset.sum_apply]
    simp only [rhs, map_sum, map_mul, eval_C, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have := clm_sum ((ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).comp (T j)) (Qm P z)
    exact this.symm
  have hdvd : ∀ k, L ∣ (Matrix.cramer (JP P) rhs) k := by
    intro k
    refine Finset.prod_dvd_of_isRelPrime ?_ fun b hb => ?_
    · intro b hb b' hb' hbb
      have h1 := ((hR1 b).1 hb).1; have h2 := ((hR1 b').1 hb').1
      refine IsRelPrime.pow ((lf_irr (hS.ne b h1)).isRelPrime_iff_not_dvd.mpr fun ⟨q, hq⟩ => ?_)
      obtain ⟨x, h6, h7⟩ := hprop b h1 b' h2 hbb
      have := congrArg (eval x) hq
      rw [map_mul, eval_lf, eval_lf, h6, zero_mul] at this
      exact h7 this
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hb
      have h1 := hG.dvd_comp hS hm hprop hj
      have hbR := ((hR1 b).1 hb).1
      obtain ⟨i0, hi0⟩ := lf_ne (hS.ne b hbR)
      rw [Matrix.cramer_apply]
      set A := (JP P).updateCol k rhs
      have h2 : ∀ k', lf (a b) ^ m ∣ ∑ i, C (a b (Pi.single i 1)) * A i k' := by
        intro k'
        by_cases hk : k' = k
        · subst hk
          have h3 : ∑ i, C (a b (Pi.single i 1)) * A i k' = C ((ν j + 1 : ℕ) : ℂ) * ∑ i, C (a b (Pi.single i 1)) * P i := by
            refine MvPolynomial.funext fun z => ?_
            have h4 : a b (∑ j, ((ν j + 1 : ℕ) : ℂ) • T j (Qm P z)) = ((ν j + 1 : ℕ) : ℂ) * a b (Qm P z) := by
              rw [← (hG.loc j).aT b hj, ← (hG.loc j).aT b hj (Qm P z)]
              have := hG.Ts j (fun i => ((ν i + 1 : ℕ) : ℂ) • Qm P z)
              simp only [map_smul] at this
              rw [this, map_smul, smul_eq_mul]
            rw [← hrhs, clm_sum, clm_sum (a b) (Qm P z)] at h4
            simp only [A, Matrix.updateCol_self, map_sum, map_mul, eval_C]
            exact h4
          rw [h3]; exact Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.le_succ m)).trans h1) _
        · have h3 : ∑ i, C (a b (Pi.single i 1)) * A i k' = pderiv k' (∑ i, C (a b (Pi.single i 1)) * P i) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [pderiv_C_mul]; simp only [A, Matrix.updateCol_ne hk]; rfl
          rw [h3]; exact pow_dvd_deriv _ h1
      choose q hq using h2
      have h3 := Matrix.det_updateRow_sum A i0 (fun i => (C (a b (Pi.single i 1)) : MvPolynomial B ℂ))
      have h4 : (∑ i, (C (a b (Pi.single i 1)) : MvPolynomial B ℂ) • A i) = lf (a b) ^ m • q := by
        funext k'; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]; exact hq k'
      rw [h4, Matrix.det_updateRow_smul, smul_eq_mul] at h3
      have hu : IsUnit (C (a b (Pi.single i0 1)) : MvPolynomial B ℂ) := (isUnit_iff_ne_zero.2 hi0).map C
      exact (hu.dvd_mul_left).mp (Dvd.intro _ h3)
  choose N hN using hdvd
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.2 fun b hb => pow_ne_zero _ (lf_irr (hS.ne b ((hR1 b).1 hb).1)).ne_zero
  have hkey : (JP P).mulVec N = D • rhs := by
    have h1 := Matrix.mulVec_cramer (JP P) rhs
    have h2 : Matrix.cramer (JP P) rhs = L • N := funext fun k => hN k
    rw [h2, Matrix.mulVec_smul, hdet, mul_smul] at h1
    funext i
    have := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ hL0 this
  refine ⟨N, D, ?_, fun z => ?_⟩
  · simp only [D, map_mul, eval_C, map_prod, map_pow, eval_lf]
    refine mul_ne_zero hS.C0 (Finset.prod_ne_zero_iff.2 fun b hb => pow_ne_zero _ fun h => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
    exact h2 ((hR1 b).2 ⟨h1, h⟩)
  · rw [DQ_mat, ← hrhs]
    funext i
    have := congrArg (eval z) (congrFun hkey i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this ⊢
    simpa using this

end NFEXP

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial Asymptotics

namespace NFEXP

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type}

variable {P : B → MvPolynomial B ℂ} {R : Finset ι} {a : ι → (B → ℂ) →L[ℂ] ℂ} {w : ι → B → ℂ} {m : ℕ} {C' : ℂ} {y z₀ : B → ℂ} {r : ℕ} {J : Fin r → Finset ι} {T : Fin r → (B → ℂ) →L[ℂ] (B → ℂ)} {ν : Fin r → ℕ}

/-- the points of the flat with no other mirror have the same group -/
theorem Good.move (hG : Good P R a w m z₀ J T ν) (h1 : ∑ j, T j y = 0) (h2 : ∀ b ∈ R, a b y = 0 → a b z₀ = 0) : Good P R a w m y J T ν := by
  have h3 : ∀ j, T j y = 0 := fun j => by have := hG.Ts j (fun _ => y); rw [h1, map_zero] at this; exact this.symm
  exact ⟨fun j => { hG.loc j with ay := fun b hb => by rw [← (hG.loc j).aT b hb, h3, map_zero], off := fun b hb h => (hG.loc j).off b hb (h2 b hb h) }, hG.ort, fun b hb h => hG.cov b hb (h2 b hb h), hG.pos⟩

theorem Good.near (hG : Good P R a w m z₀ J T ν) : ∀ᶠ y in 𝓝 z₀, ∀ b ∈ R, a b y = 0 → a b z₀ = 0 := by
  refine (Finset.eventually_all R).2 fun b _ => ?_
  by_cases h : a b z₀ = 0
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [(a b).continuous.continuousAt.eventually_ne h] with y hy h2 using absurd h2 hy

theorem Good.T0 (hG : Good P R a w m y J T ν) (j : Fin r) : T j y = 0 :=
  (hG.loc j).nd y (hG.loc j).ay

theorem Good.pjj (hG : Good P R a w m y J T ν) (x : B → ℂ) : ∑ i, T i (∑ j, T j x) = ∑ j, T j x :=
  Finset.sum_congr rfl fun i _ => hG.Ts i (fun _ => x)

variable (hS : Sys P R a w m C') (hG : Good P R a w m z₀ J T ν) (hm : m ≠ 0) (hprop : ∀ b ∈ R, ∀ b' ∈ R, b ≠ b' → ∃ x, a b x = 0 ∧ a b' x ≠ 0)

include hS hG hm hprop

/-- **THE NORMAL FORM, abstract version.** `F j` is the flat map of the component `j`; at each point of the flat near `z₀` the leading part of `T_j Q` is a multiple of `F j`. The factor `c j z₀` is not 0, and for each choice of roots `lam j` of the factors there is a normal form. -/
theorem Good.nf (F : Fin r → (B → ℂ) → B → ℂ) (hFh : ∀ j (a : ℂ) v, F j (a • v) = a ^ (ν j + 1) • F j v) (hFp : ∀ j v, F j (T j v) = F j v) (hJ : ∀ j, (J j).Nonempty)
    (hF : ∀ y, Good P R a w m y J T ν → ∀ j, ∃ c : ℂ, ∀ v, T j (G P (ν j + 1) y v) = c • F j v) :
    ∃ c : Fin r → (B → ℂ) → ℂ, (∀ j, c j z₀ ≠ 0) ∧ (∀ y, Good P R a w m y J T ν → ∀ j v, T j (G P (ν j + 1) y v) = c j y • F j v) ∧ ∀ lam : Fin r → ℂ, (∀ j, lam j ^ (ν j + 1) = c j z₀) →
      ∃ Θ : (B → ℂ) → B → ℂ, AnalyticAt ℂ Θ z₀ ∧ Θ z₀ = Qm P z₀ ∧ (fderiv ℂ Θ z₀).IsInvertible ∧ (∀ j, ∀ᶠ z in 𝓝 z₀, T j (Qm P z) = F j (Θ z)) ∧ (∀ᶠ z in 𝓝 z₀, qq T (Qm P z) = qq T (Θ z)) ∧
      ∀ j v, fderiv ℂ Θ z₀ (T j v) = lam j • T j v := by
  classical
  have h1 : ∀ j, ∃ v k, F j v k ≠ 0 := by
    intro j
    obtain ⟨v, hv⟩ := hG.lead_ne hS j (hJ j)
    obtain ⟨c, hc⟩ := hF z₀ hG j
    by_contra h; push_neg at h
    exact hv (by rw [hc, show F j v = 0 from funext fun k => h v k, smul_zero])
  choose v k hvk using h1
  let c : Fin r → (B → ℂ) → ℂ := fun j y => T j (G P (ν j + 1) y (v j)) (k j) * (F j (v j) (k j))⁻¹
  have hc : ∀ y, Good P R a w m y J T ν → ∀ j x, T j (G P (ν j + 1) y x) = c j y • F j x := by
    intro y hy j x
    obtain ⟨c', hc'⟩ := hF y hy j
    have : c j y = c' := by
      show T j (G P (ν j + 1) y (v j)) (k j) * _ = _
      rw [hc', Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ (hvk j), mul_one]
    rw [this, hc']
  have hc0 : ∀ j, c j z₀ ≠ 0 := by
    intro j h
    obtain ⟨v, hv⟩ := hG.lead_ne hS j (hJ j)
    exact hv (by rw [hc z₀ hG, h, zero_smul])
  have hca : ∀ j, AnalyticAt ℂ (c j) z₀ := fun j =>
    AnalyticAt.mul (((ContinuousLinearMap.proj (k j) : (B → ℂ) →L[ℂ] ℂ).comp (T j)).analyticAt _ |>.comp (G_anay P (ν j + 1) z₀ (v j))) analyticAt_const
  refine ⟨c, hc0, hc, fun lam hlam => ?_⟩
  obtain ⟨N, D, hD, hN⟩ := hG.ND hS hm hprop
  let p : (B → ℂ) →L[ℂ] (B → ℂ) := ∑ j, T j
  have hps : ∀ x, p x = ∑ j, T j x := fun x => by simp [p, ContinuousLinearMap.sum_apply]
  have hpp : ∀ x, p (p x) = p x := fun x => by simp only [hps]; exact hG.pjj x
  have hqp : ∀ x, qq T x = x - p x := fun x => by rw [qq_apply, hps]
  have hz : p z₀ = 0 := by rw [hps]; exact Finset.sum_eq_zero fun j _ => hG.T0 j
  let l : ι → (B → ℂ) →L[ℂ] ℂ := fun b => if a b z₀ = 0 then a b else (a b).comp (qq T)
  have hl : ∀ b ∈ R, l b ≠ 0 := by
    intro b hb
    simp only [l]
    split_ifs with h
    · exact hS.ne b hb
    · intro h0
      have := congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L z₀) h0
      simp only [ContinuousLinearMap.comp_apply, hqp, hz, sub_zero] at this
      exact h this
  have hH : ∀ s ∈ {s : B → ℂ | ∀ b ∈ R, l b s ≠ 0}, ∀ k, (fun τ : ℂ => eval (NFLIN.gam p τ s) (N k) - τ * p s k * eval (NFLIN.gam p τ s) D) =O[𝓝 0] fun τ => τ ^ 2 := by
    intro s hs k
    have hg1 : Good P R a w m (qq T s) J T ν := by
      refine hG.move ?_ fun b hb h => ?_
      · rw [← hps, hqp, map_sub, hpp, sub_self]
      · by_contra hc
        have := hs b hb
        simp only [l, if_neg hc] at this; exact this h
    have h2 := hg1.vf hS (v := p s) (fun b hb h => ?_) (by simp only [hps]; exact hG.pjj s) (N := fun z k => eval z (N k)) (D := fun z => eval z D) (continuous_pi fun k => MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _) hN
    · have h3 := (isBigO_pi.1 h2) k
      refine h3.congr_left fun t => ?_
      have : NFLIN.gam p t s = qq T s + t • p s := by rw [hqp]; rfl
      rw [this]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have h3 : a b z₀ = 0 := by
        by_contra hc
        have := hs b hb
        simp only [l, if_neg hc] at this; exact this h
      have h4 := hs b hb
      simp only [l, if_pos h3] at h4
      rw [hqp, map_sub, sub_eq_zero] at h
      rw [← h]; exact h4
  obtain ⟨Θ, t1, t2, t3, t4, t5, t6⟩ := NFLIN.nf_abs P (Q := Qm P) (fun _ _ => rfl) T p hps (fun j => (hG.loc j).TT) hG.ort (fun j => ν j + 1) (fun j => Nat.succ_ne_zero _) hz F hFh hFp N D hD hN
    (dense_reg R l hl) hH c hca hc0 (fun j => Rt P (T j) (ν j)) (fun j => Rt_cont _ _)
    (by
      filter_upwards [hG.near] with y hy h0 j
      have hg1 := hG.move (by rw [← hps, h0]) hy
      exact ⟨fun t v => hg1.Rt_eq hS j t v, fun v => by rw [Rt_zero]; exact hc y hg1 j v⟩)
    (fun x h1 h2 => hG.hinj hS (by rw [← hps, h1]) (by rw [hqp]; exact h2)) lam hlam
  exact ⟨Θ, t1, t2, t3, t4, t5.mono fun z h => by rw [hqp, hqp]; exact h, t6⟩

end NFEXP

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFORM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open POLYM (Rg)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj pr_ptt ptt_re ptt_im gf_sum rho_ex ptt_tube pr_neg cv_neg pr_sum ne_PR cv_simple)

open FUSSLINK (pcs pchi Comps em)

open NFEXP (Qm G Sys Good Loc lf)

attribute [local instance] FUSSLINK.setFin

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

include cs in
/-- the form is nondegenerate -/
theorem nondeg {z : B → ℂ} (h : ∀ i, pr M (simpleRoot i) z = 0) : z = 0 := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have h1 : ∀ x : B →₀ ℝ, (∀ i, gf (simpleRoot i) x = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have h2 := F16.Glue.geometricForm_pos cs x hne
    rw [gf_sum] at h2
    simp [hx] at h2
  have hx := h1 x fun i => by have := congrArg Complex.re (h i); rwa [ptt_re] at this
  have hy := h1 y fun i => by have := congrArg Complex.im (h i); rwa [ptt_im] at this
  rw [hx, hy]; funext k; simp [ptt, cv]

theorem gf_comm (x y : B →₀ ℝ) : gf x y = gf y x := F16.Glue.geometricForm_comm x y

theorem one_PR {b : B →₀ ℝ} (hb : b ∈ PR cs) : gf b b = 1 := F73.RootApi.form_root_self cs ((mem_PR cs).1 hb).1

/-- the reflection of a positive root, on the complex space -/
theorem wC_refl {b : B →₀ ℝ} (hb : b ∈ PR cs) (z : B → ℂ) : wC cs (rootRefl cs b) z = z - (2 * pr M b z) • cv b := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have h := F73.RootApi.rootRefl_apply cs ((mem_PR cs).1 hb).1
  rw [wC_ptt, h, h, pr_ptt]
  funext k
  simp only [ptt, cv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sub_apply, Finsupp.smul_apply]
  push_cast; ring

theorem prop_PR {b b' : B →₀ ℝ} (hb : b ∈ PR cs) (hb' : b' ∈ PR cs) (hne : b ≠ b') : ∃ x : B → ℂ, pr M b x = 0 ∧ pr M b' x ≠ 0 := by
  refine ⟨cv (b' - (gf b b') • b), ?_, ?_⟩
  · rw [pr_cv, map_sub, map_smul, one_PR cs hb]; simp
  · rw [pr_cv, map_sub, map_smul, one_PR cs hb', gf_comm b' b, smul_eq_mul]
    intro h
    have h1 : (1 : ℝ) - gf b b' * gf b b' = 0 := by exact_mod_cast h
    have h2 : b' - (gf b b') • b = 0 := by
      by_contra hc
      have h3 := F16.Glue.geometricForm_pos cs _ hc
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_PR cs hb, one_PR cs hb', gf_comm b' b, smul_eq_mul] at h3
      nlinarith
    have h4 := sub_eq_zero.1 h2
    have h5 : (gf b b' - 1) * (gf b b' + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · rw [show gf b b' = 1 by linarith, one_smul] at h4; exact hne h4.symm
    · rw [show gf b b' = -1 by linarith, neg_one_smul] at h4
      refine ne_PR cs hb (Finsupp.ext fun i => ?_)
      have h7 := ((mem_PR cs).1 hb).2 i
      have h8 := ((mem_PR cs).1 hb').2 i
      rw [h4, Finsupp.neg_apply] at h8
      show b i = 0; linarith

theorem pr_ne {b : B →₀ ℝ} (hb : b ∈ PR cs) : pr M b ≠ 0 := fun h => by
  have := congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L (cv b)) h
  rw [pr_cv, one_PR cs hb] at this; simp at this

theorem prod_PR (z : B → ℂ) : CLSOL.prodF cs z = ∏ b ∈ PR cs, pr M b z := by
  classical
  unfold CLSOL.prodF
  rw [PR, Finset.prod_filter, ← Finset.prod_coe_sort (aPos cs)]

variable {cs} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

theorem IsQ.poly (hQ : IsQ cs χ m Q) : ∃ P : B → MvPolynomial B ℂ, Q = Qm P := by
  have h : ∀ i, ∃ P : MvPolynomial B ℂ, ∀ z, Q z i = eval z P := fun i =>
    NFEXP.hom_poly (f := fun z => Q z i) (((ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hQ.ana 0)) (d := deg χ m) (fun c z => by rw [hQ.hom]; rfl)
  choose P hP using h
  exact ⟨P, funext fun z => funext fun i => hP i z⟩

theorem IsQ.solc (hQ : IsQ cs χ m Q) (i : B) {z : B → ℂ} (hz : z ∈ Rg cs) : IsSolm cs χ m (fun z => Q z i) z :=
  (hQ.sol z hz _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => by simp [Pi.single_apply]⟩

/-- **the system and the determinant** -/
theorem IsQ.toSys {P : B → MvPolynomial B ℂ} (hQ : IsQ cs χ m (Qm P)) : ∃ C : ℂ, Sys P (PR cs) (fun b => pr M b) cv m C := by
  have hcomp : ∀ i (z : B → ℂ) η, fderiv ℂ (fun z => Qm P z i) z η = fderiv ℂ (Qm P) z η i := fun i z η => by
    have := (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp z (NFEXP.Qm_ana P z).differentiableAt.hasFDerivAt
    exact congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L η) this.fderiv
  have hdet : ∀ z, (fderiv ℂ (Qm P) z).det = (CLSOL.Jm (fun i z => eval z (P i)) z).det := by
    intro z
    have h : (fderiv ℂ (Qm P) z : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = Matrix.toLin' (CLSOL.Jm (fun i z => eval z (P i)) z) := by
      refine LinearMap.pi_ext' fun k => LinearMap.ext_ring (funext fun i => ?_)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply]
      show fderiv ℂ (Qm P) z (Pi.single k 1) i = (CLSOL.Jm (fun i z => eval z (P i)) z).mulVec (Pi.single k 1) i
      rw [Matrix.mulVec_single_one, ← hcomp]; rfl
    show LinearMap.det (fderiv ℂ (Qm P) z : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = _
    rw [h, LinearMap.det_toLin']
  obtain ⟨c, hc⟩ := SOLM.det_const cs χ m OBEDGE.isOpen_tube OBEDGE.convex_tube (OBEDGE.noMirror_tube cs) (p := fun j z => eval z (P j)) fun i z hz => hQ.solc i (POLYM.Rg_tube cs hz)
  obtain ⟨r, hr⟩ := rho_ex cs
  have hz0 : ptt r r ∈ OBEDGE.tube M := ptt_tube hr r
  have hall : ∀ z, (CLSOL.Jm (fun i z => eval z (P i)) z).det = c * CLSOL.prodF cs z ^ m := fun z =>
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Set.univ) (fun z _ => POLYM.Jm_an P z) (fun z _ => analyticAt_const.mul ((POLYM.prodF_an cs z).pow m)) isPreconnected_univ (Set.mem_univ (ptt r r))
        (by filter_upwards [OBEDGE.isOpen_tube.mem_nhds hz0] with y hy using hc y hy) (Set.mem_univ z)
  refine ⟨c, fun z hz ξ η => ?_, fun b hb => pr_ne cs hb, fun h0 => ?_, fun z => ?_⟩
  · have hzR : z ∈ Rg cs := (POLYM.Rg_iff cs).2 hz
    funext i
    have h1 := ((hQ.solc i hzR).2.self_of_nhds).1 ξ η
    have h2 := CLHREAL.sum_PR cs (fun b => (m : ℂ) * (pr M b ξ * pr M b η / pr M b z * fderiv ℂ (fun z => Qm P z i) z (cv b)))
    rw [h2] at h1
    have h3 : fderiv ℂ (fun w => fderiv ℂ (fun z => Qm P z i) w η) z ξ = fderiv ℂ (fun x => fderiv ℂ (Qm P) x η) z ξ i := by
      rw [show (fun w => fderiv ℂ (fun z => Qm P z i) w η) = fun w => fderiv ℂ (Qm P) w η i from funext fun w => hcomp i w η]
      have := (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp z (NFEXP.an_d (NFEXP.Qm_ana P) η z).differentiableAt.hasFDerivAt
      exact congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L ξ) this.fderiv
    rw [← h3, h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [hcomp, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · obtain ⟨e, he⟩ := (hQ.inv (ptt r r)).2 (POLYM.Rg_tube cs hz0)
    have h1 := hall (ptt r r)
    rw [← hdet, h0, zero_mul, ← he] at h1
    exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero h1
  · rw [hdet, hall, prod_PR, Finset.prod_pow]

end A

end NFORM

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFORM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open POLYM (Rg)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj pr_ptt ptt_re ptt_im gf_sum rho_ex ptt_tube pr_neg cv_neg pr_sum ne_PR cv_simple)

open FUSSLINK (pcs pchi Comps em)

open NFEXP (Qm G Sys Good Loc lf)

attribute [local instance] FUSSLINK.setFin

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {K : Set B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

theorem inc_at (v : K → ℂ) (i : K) : inc K v i.1 = v i := by simp [inc]

theorem inc_off (v : K → ℂ) {i : B} (h : i ∉ K) : inc K v i = 0 := by simp [inc, h]

theorem inc_add (v v' : K → ℂ) : inc K (v + v') = inc K v + inc K v' := by
  funext i; by_cases h : i ∈ K <;> simp [inc, h]

theorem inc_smul (c : ℂ) (v : K → ℂ) : inc K (c • v) = c • inc K v := by
  funext i; by_cases h : i ∈ K <;> simp [inc, h]

theorem inc_inj {v v' : K → ℂ} (h : inc K v = inc K v') : v = v' := by
  funext i; rw [← inc_at v i, h, inc_at]

/-- the inclusion as a continuous linear map -/
noncomputable def incL (K : Set B) : (K → ℂ) →L[ℂ] (B → ℂ) := LinearMap.toContinuousLinearMap { toFun := inc K, map_add' := inc_add, map_smul' := inc_smul }

theorem incL_apply (v : K → ℂ) : incL K v = inc K v := rfl

theorem inc_cv (x : K →₀ ℝ) : inc K (cv x) = cv (em K x) := by
  funext i
  by_cases h : i ∈ K
  · have h1 := inc_at (cv x) ⟨i, h⟩
    have h2 := FUSSLINK.em_at x ⟨i, h⟩
    refine h1.trans ?_
    show ((x ⟨i, h⟩ : ℝ) : ℂ) = ((em K x i : ℝ) : ℂ)
    rw [← h2]
  · rw [inc_off _ h]; simp only [cv, FUSSLINK.em_off _ h]; simp

theorem inc_ptt (x y : K →₀ ℝ) : inc K (ptt x y) = ptt (em K x) (em K y) := by
  unfold ptt; rw [inc_add, inc_smul, inc_cv, inc_cv]

theorem pr_inc (x : K →₀ ℝ) (v : K → ℂ) : pr M (em K x) (inc K v) = pr (F13.restrictMatrix M K) x v := by
  obtain ⟨u, u', rfl⟩ := ptt_surj v
  rw [inc_ptt, pr_ptt, pr_ptt, FUSSLINK.em_form, FUSSLINK.em_form]

theorem pr_inc_off {u : B →₀ ℝ} (h : ∀ x : K →₀ ℝ, gf u (em K x) = 0) (v : K → ℂ) : pr M u (inc K v) = 0 := by
  obtain ⟨x, y, rfl⟩ := ptt_surj v
  rw [inc_ptt, pr_ptt, h, h]; simp

theorem prU_add (u v : B →₀ ℝ) (z : B → ℂ) : pr M (u + v) z = pr M u z + pr M v z := by
  rw [pr_sum, pr_sum u, pr_sum v, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply]; push_cast; ring

theorem prU_smul (c : ℝ) (u : B →₀ ℝ) (z : B → ℂ) : pr M (c • u) z = c * pr M u z := by
  rw [pr_sum, pr_sum u, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; ring

theorem proj_pr {π : (B → ℂ) →L[ℂ] (K → ℂ)} (hπ : IsProj M K π) (x : K →₀ ℝ) (z : B → ℂ) : pr (F13.restrictMatrix M K) x (π z) = pr M (em K x) z := by
  induction x using Finsupp.induction_linear with
  | zero => rw [show em K (0 : K →₀ ℝ) = 0 from Finsupp.mapDomain_zero, pr_sum]; rw [pr_sum]; simp
  | add x y hx hy => rw [FUSSLINK.em_add, prU_add, prU_add, hx, hy]
  | single i c =>
    have h : (Finsupp.single i c : K →₀ ℝ) = c • simpleRoot i := by simp [simpleRoot]
    rw [h, FUSSLINK.em_smul, prU_smul, prU_smul, hπ, FUSSLINK.em_simple]

include cs in
theorem proj_inc {π : (B → ℂ) →L[ℂ] (K → ℂ)} (hπ : IsProj M K π) (v : K → ℂ) : π (inc K v) = v := by
  refine sub_eq_zero.1 (nondeg (pcs cs K) fun i => ?_)
  rw [map_sub, hπ, ← pr_inc, FUSSLINK.em_simple, sub_self]

include cs in
/-- **the projections exist** -/
theorem proj_ex (K : Set B) : ∃ π : (B → ℂ) →L[ℂ] (K → ℂ), IsProj M K π := by
  let L : (K → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun i => (pr (F13.restrictMatrix M K) (simpleRoot i)).toLinearMap
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun z hz => nondeg (pcs cs K) fun i => congrFun hz i
  let e := LinearEquiv.ofInjectiveEndo L hL
  let S : (B → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun i => (pr M (simpleRoot i.1)).toLinearMap
  refine ⟨LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ S), fun i z => ?_⟩
  have h : L (e.symm (S z)) = S z := e.apply_symm_apply (S z)
  exact congrFun h i

include cs in
theorem gf_adj {i k : B} (hij : i ≠ k) (h2 : M i k ≠ 2) : gf (simpleRoot i) (simpleRoot k) ≠ 0 := by
  have h0 : M i k ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs i k
  have h1 : M i k ≠ 1 := M.off_diagonal i k hij
  have h3 : (3 : ℝ) ≤ (M i k : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i k)
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hle : Real.pi / (M i k : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
  have hge : 0 ≤ Real.pi / (M i k : ℝ) := div_nonneg Real.pi_pos.le (by linarith)
  have hp := Real.pi_pos
  exact neg_ne_zero.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

include cs in
/-- a linear map that commutes with the simple reflections is a scalar -/
theorem schur (hM : IsIrreducible M) (A : (B → ℂ) →L[ℂ] (B → ℂ)) (h : ∀ i x, A (x - (2 * pr M (simpleRoot i) x) • cv (simpleRoot i)) = A x - (2 * pr M (simpleRoot i) (A x)) • cv (simpleRoot i)) :
    ∃ c : ℂ, ∀ x, A x = c • x := by
  have h1 : ∀ i x, pr M (simpleRoot i) x • A (cv (simpleRoot i)) = pr M (simpleRoot i) (A x) • cv (simpleRoot i) := by
    intro i x
    have := h i x
    rw [map_sub, sub_right_inj, map_smul, mul_smul, mul_smul] at this
    exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) this
  let lam : B → ℂ := fun i => pr M (simpleRoot i) (A (cv (simpleRoot i)))
  have hs : ∀ i, pr M (simpleRoot i) (cv (simpleRoot i)) = 1 := fun i => by rw [pr_cv, F16.Glue.geometricForm_simpleRoot_self]; simp
  have h2 : ∀ i, A (cv (simpleRoot i)) = lam i • cv (simpleRoot i) := fun i => by have := h1 i (cv (simpleRoot i)); rwa [hs, one_smul] at this
  have h3 : ∀ i k, (coxeterGraph M).Adj i k → lam i = lam k := by
    intro i k hik
    obtain ⟨n1, n2⟩ := FUSSLINK.adj_iff.1 hik
    have h4 := congrArg (pr M (simpleRoot i)) (h1 i (cv (simpleRoot k)))
    simp only [h2, map_smul, hs, pr_cv] at h4
    have h5 : ((gf (simpleRoot i) (simpleRoot k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast gf_adj (cs := cs) n1 n2
    simp only [smul_eq_mul, mul_one] at h4
    exact mul_left_cancel₀ h5 (by rw [h4, mul_comm])
  obtain ⟨⟨i0⟩, hc⟩ := hM
  have h6 : ∀ i, lam i = lam i0 := fun i => by
    obtain ⟨p⟩ := hc.preconnected i i0
    induction p with
    | nil => rfl
    | cons e _ ih => rw [h3 _ _ e, ih]
  refine ⟨lam i0, fun x => ?_⟩
  have hx : x = ∑ i, x i • cv (simpleRoot i) := by funext k; simp [cv_simple, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h2, h6, smul_comm]

theorem order_ne (hM : IsIrreducible M) (χ : Bicolouring cs) : χ.order ≠ 0 := by
  intro h
  obtain ⟨i⟩ := hM.1
  have h1 := congrArg (pr M (simpleRoot i)) (CLSOL.casimirC cs χ hM (cv (simpleRoot i)))
  rw [h, map_sum] at h1
  simp only [map_smul, pr_cv, smul_eq_mul, Nat.cast_zero, zero_mul] at h1
  have h2 : ∑ b ∈ CLSOL.RR cs, gf b (simpleRoot i) * gf (simpleRoot i) b = 0 := by exact_mod_cast h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by rw [gf_comm b]; exact mul_self_nonneg _).1 h2 _ (CLSOL.simple_RR cs i)
  rw [F16.Glue.geometricForm_simpleRoot_self] at h3; norm_num at h3

/-- the sum of `m (b, z) b` over the positive roots is `(m/2) h z` -/
theorem cas_pos (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : Even m) (z : B → ℂ) : ∑ b ∈ PR cs, ((m : ℂ) * pr M b z) • cv b = ((m / 2 * χ.order : ℕ) : ℂ) • z := by
  refine (CLHREAL.sum_PR cs (fun b => ((m : ℂ) * pr M b z) • cv b)).symm.trans ((CLSOL.pos_sum cs (fun b => ((m : ℂ) * pr M b z) • cv b) (fun u => by rw [pr_neg, cv_neg]; simp)).trans ?_)
  have := CLSOL.casimirC cs χ hM z
  simp only [mul_smul, ← Finset.smul_sum] at this ⊢
  rw [this, smul_smul, smul_smul]
  obtain ⟨k, rfl⟩ := hm
  rw [show (k + k) / 2 = k by omega]; push_cast
  congr 1; ring

end A

section C

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B}

open Classical in
/-- the positive roots of a component -/
noncomputable def JJ (cs : CoxeterSystem M W) (K : Set B) : Finset (B →₀ ℝ) := (PR (pcs cs K)).image (em K)

theorem mem_JJ {K : Set B} {b : B →₀ ℝ} : b ∈ JJ cs K ↔ ∃ x ∈ PR (pcs cs K), em K x = b := by classical exact Finset.mem_image

theorem JJ_supp {K : Set B} {b : B →₀ ℝ} (hb : b ∈ JJ cs K) {i : B} (hi : i ∉ K) : b i = 0 := by
  obtain ⟨x, _, rfl⟩ := mem_JJ.1 hb; exact FUSSLINK.em_off x hi

theorem mem_JJ' {K : Set B} {b : B →₀ ℝ} : b ∈ JJ cs K ↔ b ∈ PR cs ∧ ∀ i, i ∉ K → b i = 0 := by
  constructor
  · intro hb
    refine ⟨?_, fun i hi => JJ_supp hb hi⟩
    obtain ⟨x, hx, rfl⟩ := mem_JJ.1 hb
    obtain ⟨h1, h2⟩ := (mem_PR _).1 hx
    refine (mem_PR cs).2 ⟨?_, fun i => ?_⟩
    · obtain ⟨g, i, rfl⟩ := h1
      exact ⟨g.1, i.1, by rw [← FUSSLINK.em_simple i, FUSSLINK.rep_em]⟩
    · by_cases h : i ∈ K
      · have := h2 ⟨i, h⟩; rwa [← FUSSLINK.em_at x ⟨i, h⟩] at this
      · rw [FUSSLINK.em_off x h]
  · rintro ⟨hb, hs⟩
    obtain ⟨h1, h2⟩ := (mem_PR cs).1 hb
    obtain ⟨x, hx, rfl⟩ := FUSSLINK.root_descend K h1 hs
    exact mem_JJ.2 ⟨x, (mem_PR _).2 ⟨hx, fun i => by rw [← FUSSLINK.em_at x i]; exact h2 i.1⟩, rfl⟩

variable (hP : Comps M N P) {π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)} (hπ : ∀ j, IsProj M (P j) (π j)) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) (he : Even m) {Q : B → MvPolynomial B ℂ} (hQ : IsQ cs χ m (Qm Q))

/-- the projection to the span of a component, as a map of `V_ℂ` -/
noncomputable def TT (P : Fin r → Set B) (π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)) (j : Fin r) : (B → ℂ) →L[ℂ] (B → ℂ) := (incL (P j)).comp (π j)

theorem TT_apply (j : Fin r) (x : B → ℂ) : TT P π j x = inc (P j) (π j x) := rfl

/-- `ν_j = (m/2) h_j` -/
noncomputable def nu (P : Fin r → Set B) (χ : Bicolouring cs) (m : ℕ) (j : Fin r) : ℕ := m / 2 * (pchi χ (P j)).order

include cs hP hπ in
theorem proj_off {j k : Fin r} (hjk : j ≠ k) (v : P k → ℂ) : π j (inc (P k) v) = 0 := by
  refine nondeg (pcs cs (P j)) fun i => ?_
  rw [hπ j]
  exact pr_inc_off (fun x => hP.orth_simple hjk i.2 x) v

include hP hπ hm he hQ in
/-- **the group of a point `y` whose mirrors are those of the roots without the coordinates in `N`** -/
theorem good {y : B → ℂ} (hy : ∀ b ∈ PR cs, pr M b y = 0 ↔ ∀ i ∈ N, b i = 0) : Good Q (PR cs) (fun b => pr M b) cv m y (fun j => JJ cs (P j)) (TT P π) (nu P χ m) := by
  classical
  have hsub : ∀ j, ∀ b ∈ JJ cs (P j), b ∈ PR cs := fun j b hb => (mem_JJ'.1 hb).1
  refine ⟨fun j => ⟨fun x => ?_, hsub j, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb x => ?_, fun b hb h0 hn x => ?_, fun b hb z => ?_, fun x hx => ?_, fun x => ?_⟩, fun i j hij x => ?_, fun b hb h0 => ?_, fun j => ?_⟩
  · rw [TT_apply, TT_apply, proj_inc (cs := cs) (hπ j)]
  · exact (hy b (hsub j b hb)).2 fun i hi => JJ_supp hb (hP.off hi)
  · rw [pr_cv, one_PR cs (hsub j b hb)]; simp
  · obtain ⟨x, _, rfl⟩ := mem_JJ.1 hb
    rw [TT_apply, ← inc_cv, proj_inc (cs := cs) (hπ j)]
  · obtain ⟨u, _, rfl⟩ := mem_JJ.1 hb
    rw [TT_apply, pr_inc, proj_pr (hπ j)]
  · obtain ⟨k, hk⟩ := hP.one_comp ((mem_PR cs).1 hb).1 ((hy b hb).1 h0)
    have hkb : b ∈ JJ cs (P k) := mem_JJ'.2 ⟨hb, hk⟩
    have hjk : j ≠ k := fun h => hn (h ▸ hkb)
    obtain ⟨u, _, rfl⟩ := mem_JJ.1 hkb
    exact pr_inc_off (fun x => hP.orth (Ne.symm hjk) u x) _
  · have h1 := hQ.equi (rootRefl cs b) z
    rwa [wC_refl cs (hsub j b hb), wC_refl cs (hsub j b hb)] at h1
  · rw [TT_apply, nondeg (pcs cs (P j)) (z := π j x) fun i => ?_]
    · exact (incL (P j)).map_zero
    · rw [hπ j, ← FUSSLINK.em_simple]
      exact hx _ (mem_JJ.2 ⟨_, simple_PR _ i, rfl⟩)
  · have h1 := cas_pos (hP.irr j) (pchi χ (P j)) he (π j x)
    have h2 := congrArg (incL (P j)) h1
    rw [map_sum, map_smul] at h2
    refine Eq.trans ?_ h2
    unfold JJ
    rw [Finset.sum_image fun a _ b _ h => FUSSLINK.em_inj _ h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, incL_apply, inc_cv, proj_pr (hπ j)]
  · rw [TT_apply, TT_apply, proj_off (cs := cs) hP hπ hij]; exact (incL (P i)).map_zero
  · obtain ⟨k, hk⟩ := hP.one_comp ((mem_PR cs).1 hb).1 ((hy b hb).1 h0)
    exact ⟨k, mem_JJ'.2 ⟨hb, hk⟩⟩
  · have h1 := order_ne (hP.irr j) (pchi χ (P j))
    have h2 : m / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := he; omega
    exact Nat.mul_ne_zero h2 h1

end C

end NFORM

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFEXP

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type}

variable {P : B → MvPolynomial B ℂ} {R : Finset ι} {a : ι → (B → ℂ) →L[ℂ] ℂ} {w : ι → B → ℂ} {m : ℕ} {y : B → ℂ} {J : Finset ι} {T : (B → ℂ) →L[ℂ] (B → ℂ)} {ν : ℕ}

/-- the system of the leading part, off the mirrors of the component only -/
theorem Loc.leadT (hL : Loc P R a w m y J T ν) (hsys : ∀ z, (∀ b ∈ R, a b z ≠ 0) → ∀ ξ η, fderiv ℂ (fun x => fderiv ℂ (Qm P) x η) z ξ = ∑ b ∈ R, ((m : ℂ) * (a b ξ * a b η / a b z)) • fderiv ℂ (Qm P) z (w b)) (hne : ∀ b ∈ R, a b ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (h0 : ∀ i, 1 ≤ i → i < k → ∀ x, T (G P i y x) = 0) {z : B → ℂ} (hz : ∀ b ∈ J, a b z ≠ 0) (ξ η : B → ℂ) :
    T (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) z (T ξ)) = ∑ b ∈ J, ((m : ℂ) * (a b ξ * a b η / a b z)) • T (fderiv ℂ (G P k y) z (w b)) := by
  classical
  by_cases hk2 : k < nn P
  swap
  · rw [show G P k y = fun _ => 0 from funext fun x => G_ge P (not_lt.1 hk2) y x]; simp
  have hS := dense_reg R a hne
  have hv : ∀ v ∈ {v : B → ℂ | ∀ b ∈ R, a b v ≠ 0}, T (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) v (T ξ)) = ∑ b ∈ J, ((m : ℂ) * (a b ξ * a b η / a b v)) • T (fderiv ℂ (G P k y) v (w b)) := by
    intro v hv
    rw [lead P R a w (m : ℂ) hsys T y hk hk2 h0 (fun b hb _ => hv b hb)]
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun b hb => Finset.mem_filter.2 ⟨hL.sub hb, hL.ay b hb⟩) (fun b hb => ?_) (fun b hb => by rw [hL.aT b hb])
    obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
    obtain ⟨hb3, hb4⟩ := Finset.mem_filter.1 hb1
    rw [hL.off b hb3 hb4 hb2]; simp
  haveI : (𝓝[{v : B → ℂ | ∀ b ∈ R, a b v ≠ 0}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hS z)
  have c1 : ContinuousAt (fun v => T (fderiv ℂ (fun x => fderiv ℂ (G P k y) x η) v (T ξ))) z := T.continuous.continuousAt.comp (an_d (fun z => an_d (G_anav P k y) η z) (T ξ) z).continuousAt
  have c2 : ContinuousAt (fun v => ∑ b ∈ J, ((m : ℂ) * (a b ξ * a b η / a b v)) • T (fderiv ℂ (G P k y) v (w b))) z := by
    refine tendsto_finsetSum _ fun b hb => ?_
    refine ContinuousAt.smul (f := fun v => (m : ℂ) * (a b ξ * a b η / a b v)) (g := fun v => T (fderiv ℂ (G P k y) v (w b))) ?_ (T.continuous.continuousAt.comp (an_d (G_anav P k y) (w b) z).continuousAt)
    exact continuousAt_const.mul (continuousAt_const.div (a b).continuous.continuousAt (hz b hb))
  exact tendsto_nhds_unique ((c1.mono_left nhdsWithin_le_nhds).congr' (by filter_upwards [self_mem_nhdsWithin] with v h using hv v h)) (c2.mono_left nhdsWithin_le_nhds)

end NFEXP

end

section

open Topology Filter MvPolynomial

namespace NFORM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open POLYM (Rg)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj pr_ptt ptt_re ptt_im gf_sum rho_ex ptt_tube pr_neg cv_neg pr_sum ne_PR cv_simple)

open FUSSLINK (pcs pchi Comps em)

open NFEXP (Qm G Sys Good Loc lf)

attribute [local instance] FUSSLINK.setFin

section C

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B}

variable (hP : Comps M N P) {π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)} (hπ : ∀ j, IsProj M (P j) (π j)) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) (he : Even m) {Q : B → MvPolynomial B ℂ} (hQ : IsQ cs χ m (Qm Q))

variable {Q' : ∀ j, (P j → ℂ) → P j → ℂ} (hQ' : ∀ j, IsQ (pcs cs (P j)) (pchi χ (P j)) m (Q' j))

theorem reg_ex (cs : CoxeterSystem M W) : ∃ v, v ∈ Rg cs := by
  obtain ⟨r, hr⟩ := rho_ex cs
  exact ⟨_, POLYM.Rg_tube cs (ptt_tube hr r)⟩

/-- the leading part, as a map of the span of the component -/
noncomputable def F0 (Q : B → MvPolynomial B ℂ) {K : Set B} (p : (B → ℂ) →L[ℂ] (K → ℂ)) (k : ℕ) (y : B → ℂ) (v : K → ℂ) : K → ℂ := p (G Q k y (inc K v))

section F0

variable {K : Set B} (p : (B → ℂ) →L[ℂ] (K → ℂ)) (k : ℕ) (y : B → ℂ)

theorem F0_d (v : K → ℂ) : HasFDerivAt (F0 Q p k y) (p.comp ((fderiv ℂ (G Q k y) (inc K v)).comp (incL K))) v :=
  p.hasFDerivAt.comp v ((NFEXP.G_anav Q k y (inc K v)).differentiableAt.hasFDerivAt.comp v (incL K).hasFDerivAt)

theorem F0_dd (v η : K → ℂ) : HasFDerivAt (fun w => fderiv ℂ (F0 Q p k y) w η) (p.comp ((fderiv ℂ (fun x => fderiv ℂ (G Q k y) x (inc K η)) (inc K v)).comp (incL K))) v := by
  rw [show (fun w => fderiv ℂ (F0 Q p k y) w η) = fun w => p (fderiv ℂ (G Q k y) (inc K w) (inc K η)) from funext fun w => by rw [(F0_d p k y w).fderiv]; rfl]
  exact p.hasFDerivAt.comp v ((NFEXP.an_d (NFEXP.G_anav Q k y) (inc K η) (inc K v)).differentiableAt.hasFDerivAt.comp v (incL K).hasFDerivAt)

theorem F0_an (v : K → ℂ) : AnalyticAt ℂ (F0 Q p k y) v := (p.analyticAt _).comp ((NFEXP.G_anav Q k y (inc K v)).comp ((incL K).analyticAt v))

end F0

include hP hπ hm he hQ hQ' in
/-- **the leading part is a multiple of the flat map of the component** -/
theorem shape {y : B → ℂ} (hG : Good Q (PR cs) (fun b => pr M b) cv m y (fun j => JJ cs (P j)) (TT P π) (nu P χ m)) (j : Fin r) :
    ∃ c : ℂ, ∀ v, TT P π j (G Q (nu P χ m j + 1) y v) = c • inc (P j) (Q' j (π j v)) := by
  classical
  obtain ⟨C, hS⟩ := hQ.toSys
  have hL := hG.loc j
  set k := nu P χ m j + 1 with hk
  have hlow : ∀ i, 1 ≤ i → i < k → ∀ x, TT P π j (G Q i y x) = 0 := fun i _ hi x => hG.low hS j hi x
  have hpi : ∀ v, π j (inc (P j) v) = v := proj_inc (cs := cs) (hπ j)
  have hTi : ∀ v, TT P π j (inc (P j) v) = inc (P j) v := fun v => by rw [TT_apply, hpi]
  have hpT : ∀ x, π j (TT P π j x) = π j x := fun x => by rw [TT_apply, hpi]
  let F := F0 Q (π j) k y
  have hFd : ∀ v η, fderiv ℂ F v η = π j (fderiv ℂ (G Q k y) (inc (P j) v) (inc (P j) η)) := fun v η => by rw [(F0_d (π j) k y v).fderiv]; rfl
  have hFdd : ∀ v ξ η, fderiv ℂ (fun w => fderiv ℂ F w η) v ξ = π j (fderiv ℂ (fun x => fderiv ℂ (G Q k y) x (inc (P j) η)) (inc (P j) v) (inc (P j) ξ)) := fun v ξ η => by rw [(F0_dd (π j) k y v η).fderiv]; rfl
  have hsol : ∀ i, ∀ v ∈ Rg (pcs cs (P j)), IsSolm (pcs cs (P j)) (pchi χ (P j)) m (fun v => F v i) v := by
    intro i v0 hv0
    refine ⟨((ContinuousLinearMap.proj i : (P j → ℂ) →L[ℂ] ℂ).analyticAt _).comp (F0_an (π j) k y v0), ?_⟩
    filter_upwards [(POLYM.Rg_open (pcs cs (P j))).mem_nhds hv0] with v hv
    have hv' := (POLYM.Rg_iff _).1 hv
    have c1 : ∀ v η, fderiv ℂ (fun v => F v i) v η = fderiv ℂ F v η i := fun v η =>
      congrArg (fun L : (P j → ℂ) →L[ℂ] ℂ => L η) ((ContinuousLinearMap.proj i : (P j → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp v (F0_an (π j) k y v).differentiableAt.hasFDerivAt).fderiv
    have c2 : ∀ ξ η, fderiv ℂ (fun w => fderiv ℂ (fun v => F v i) w η) v ξ = fderiv ℂ (fun w => fderiv ℂ F w η) v ξ i := fun ξ η => by
      rw [show (fun w => fderiv ℂ (fun v => F v i) w η) = fun w => fderiv ℂ F w η i from funext fun w => c1 w η]
      exact congrArg (fun L : (P j → ℂ) →L[ℂ] ℂ => L ξ) ((ContinuousLinearMap.proj i : (P j → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp v (F0_dd (π j) k y v η).differentiableAt.hasFDerivAt).fderiv
    constructor
    · intro ξ η
      refine Eq.trans ?_ (CLHREAL.sum_PR (pcs cs (P j)) (fun x => (m : ℂ) * (pr _ x ξ * pr _ x η / pr _ x v * fderiv ℂ (fun v => F v i) v (cv x)))).symm
      have h1 := hL.leadT hS.sys hS.ne (Nat.succ_pos _) hlow (z := inc (P j) v) (fun b hb => by
        obtain ⟨x, hx, rfl⟩ := mem_JJ.1 hb
        rw [pr_inc]; exact hv' x hx) (inc (P j) ξ) (inc (P j) η)
      have h2 := congrArg (fun x => π j x i) h1
      simp only [hpT, hTi] at h2
      rw [c2, hFdd, h2, JJ, Finset.sum_image fun a _ b _ h => FUSSLINK.em_inj _ h, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, hpT, Pi.smul_apply, smul_eq_mul, pr_inc, pr_inc, pr_inc, c1, hFd, inc_cv, mul_assoc]
    · rw [c1, hFd, NFEXP.euler1 (NFEXP.G_anav Q k y) (fun c z => NFEXP.G_smul Q k y z c), map_smul]
      show (k : ℂ) * F v i = _
      congr 1
      obtain ⟨l, rfl⟩ := he
      rw [hk, nu, show (l + l) / 2 = l by omega]; push_cast; ring
  obtain ⟨v0, hv0⟩ := reg_ex (pcs cs (P j))
  choose c hc using fun i => ((hQ' j).sol v0 hv0 _).1 (hsol i v0 hv0)
  let A : (P j → ℂ) →L[ℂ] (P j → ℂ) := ContinuousLinearMap.pi fun i => ∑ l, c i l • ContinuousLinearMap.proj l
  have hA : ∀ v, F v = A (Q' j v) := fun v =>
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Set.univ) (fun v _ => F0_an (π j) k y v) (fun v _ => (A.analyticAt _).comp ((hQ' j).ana v)) isPreconnected_univ (Set.mem_univ v0)
      (by
        filter_upwards [eventually_all.2 hc] with v hv
        funext i
        refine (hv i).trans ?_
        show _ = A (Q' j v) i
        simp [A, ContinuousLinearMap.sum_apply]) (Set.mem_univ v)
  have hcomm : ∀ i x, A (x - (2 * pr (F13.restrictMatrix M (P j)) (simpleRoot i) x) • cv (simpleRoot i)) = A x - (2 * pr (F13.restrictMatrix M (P j)) (simpleRoot i) (A x)) • cv (simpleRoot i) := by
    intro i
    let s : (P j → ℂ) →L[ℂ] (P j → ℂ) := NFEXP.sr (fun x => pr (F13.restrictMatrix M (P j)) x) cv (simpleRoot i)
    have hs : ∀ x, s x = x - (2 * pr (F13.restrictMatrix M (P j)) (simpleRoot i) x) • cv (simpleRoot i) := fun x => NFEXP.sr_apply _ _
    have h1 : ∀ v, Q' j (s v) = s (Q' j v) := fun v => by
      have := (hQ' j).equi (rootRefl (pcs cs (P j)) (simpleRoot i)) v
      rw [wC_refl _ (simple_PR _ i), wC_refl _ (simple_PR _ i)] at this
      rw [hs, hs]; exact this
    have hb : em (P j) (simpleRoot i) ∈ JJ cs (P j) := mem_JJ.2 ⟨_, simple_PR _ i, rfl⟩
    have h2 : ∀ v, F (s v) = s (F v) := fun v => by
      have h3 := congrArg (π j) (hL.G_refl hb k (inc (P j) v))
      rw [NFEXP.sr_apply, NFEXP.sr_apply, map_sub, map_smul, ← inc_cv, pr_inc, hpi, ← inc_smul, ← proj_pr (hπ j)] at h3
      rw [hs, hs]
      refine Eq.trans ?_ h3
      show π j (G Q k y (inc (P j) (v - _))) = _
      rw [show inc (P j) (v - (2 * pr (F13.restrictMatrix M (P j)) (simpleRoot i) v) • cv (simpleRoot i)) = incL (P j) (v - (2 * pr (F13.restrictMatrix M (P j)) (simpleRoot i) v) • cv (simpleRoot i)) from rfl, map_sub]; rfl
    let L : (P j → ℂ) →L[ℂ] (P j → ℂ) := A.comp s - s.comp A
    have h4 : ∀ v, L (Q' j v) = 0 := fun v => by
      show A (s (Q' j v)) - s (A (Q' j v)) = 0
      rw [← h1, ← hA, ← hA, h2, sub_self]
    obtain ⟨e, he'⟩ := ((hQ' j).inv v0).2 hv0
    have h5 : ∀ x, L x = 0 := fun x => by
      have h6 := L.hasFDerivAt.comp v0 ((hQ' j).ana v0).differentiableAt.hasFDerivAt
      rw [show (L ∘ Q' j) = fun _ => 0 from funext h4] at h6
      have h7 := congrArg (fun L : (P j → ℂ) →L[ℂ] (P j → ℂ) => L (e.symm x)) (h6.unique (hasFDerivAt_const 0 v0))
      rw [← he'] at h7
      simpa using h7
    intro x
    rw [← hs, ← hs]; exact sub_eq_zero.1 (h5 x)
  obtain ⟨c0, hc0⟩ := schur (cs := pcs cs (P j)) (hP.irr j) A hcomm
  refine ⟨c0, fun v => ?_⟩
  rw [hL.first_T hS.sys hS.ne (Nat.succ_pos _) hlow v, TT_apply, ← inc_smul, ← hc0, ← hA]; rfl

/-- the normal form without the equivariance -/
structure IsNC (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (N : Finset B) (P : Fin r → Set B) (π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)) (Q' : ∀ j, (P j → ℂ) → P j → ℂ)
    (z₀ : B → ℂ) (Θ : (B → ℂ) → B → ℂ) (lam : Fin r → ℂ) : Prop where
  ana : AnalyticAt ℂ Θ z₀
  val : Θ z₀ = Q z₀
  inv : (fderiv ℂ Θ z₀).IsInvertible
  comp : ∀ j, ∀ᶠ z in 𝓝 z₀, π j (Q z) = Q' j (π j (Θ z))
  flat : ∀ᶠ z in 𝓝 z₀, ∀ u : B →₀ ℝ, (∀ i, i ∉ N → F16.CoxeterMatrix.geometricForm M (simpleRoot i) u = 0) → pr M u (Q z) = pr M u (Θ z)
  der : ∀ j, lam j ≠ 0 ∧ ∀ v : P j → ℂ, fderiv ℂ Θ z₀ (inc (P j) v) = lam j • inc (P j) v

include hP in
/-- a vector orthogonal to the roots of the components -/
theorem perp_inc {u : B →₀ ℝ} (hu : ∀ i, i ∉ N → gf (simpleRoot i) u = 0) (j : Fin r) (v : P j → ℂ) : pr M u (inc (P j) v) = 0 := by
  refine pr_inc_off (fun x => ?_) v
  rw [gf_comm, gf_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i ∈ P j
  · rw [hu i ((hP.cover i).2 ⟨j, h⟩), mul_zero]
  · rw [FUSSLINK.em_off x h, zero_mul]

include hP hπ hm he hQ hQ' in
/-- **the factors `c_j(z₀)`, and a normal form for each choice of their roots** -/
theorem ex_nc {z₀ : B → ℂ} (hz : ∀ b ∈ PR cs, pr M b z₀ = 0 ↔ ∀ i ∈ N, b i = 0) :
    ∃ c : Fin r → ℂ, (∀ j, c j ≠ 0) ∧ (∀ j v, TT P π j (G Q (nu P χ m j + 1) z₀ v) = c j • inc (P j) (Q' j (π j v))) ∧
      ∀ lam : Fin r → ℂ, (∀ j, lam j ^ (nu P χ m j + 1) = c j) → ∃ Θ, IsNC cs (Qm Q) N P π Q' z₀ Θ lam := by
  classical
  obtain ⟨C, hS⟩ := hQ.toSys
  have hG := good hP hπ hm he hQ hz
  have hpi : ∀ j v, π j (inc (P j) v) = v := fun j => proj_inc (cs := cs) (hπ j)
  obtain ⟨c, h1, h2, h3⟩ := hG.nf hS (by omega) (fun b hb b' hb' h => prop_PR cs hb hb' h) (fun j v => inc (P j) (Q' j (π j v)))
    (fun j a v => by rw [map_smul, (hQ' j).hom, inc_smul]; rfl) (fun j v => by rw [TT_apply, hpi])
    (fun j => by obtain ⟨i⟩ := (hP.irr j).1; exact ⟨_, mem_JJ.2 ⟨_, simple_PR _ i, rfl⟩⟩) (fun y hy j => shape hP hπ hm he hQ hQ' hy j)
  refine ⟨fun j => c j z₀, h1, fun j v => h2 z₀ hG j v, fun lam hlam => ?_⟩
  obtain ⟨Θ, t1, t2, t3, t4, t5, t6⟩ := h3 lam hlam
  refine ⟨Θ, t1, t2, t3, fun j => (t4 j).mono fun z h => inc_inj h, t5.mono fun z h u hu => ?_, fun j => ⟨fun h0 => h1 j ?_, fun v => ?_⟩⟩
  · have hq : ∀ x, pr M u (NFEXP.qq (TT P π) x) = pr M u x := fun x => by
      have h0 : ∑ j, pr M u (TT P π j x) = 0 := Finset.sum_eq_zero fun j _ => perp_inc hP hu j (π j x)
      rw [NFEXP.qq_apply, map_sub, map_sum, h0, sub_zero]
    rw [← hq, h, hq]
  · have h := hlam j
    simp only at h
    rw [← h, h0, zero_pow (Nat.succ_ne_zero _)]
  · have := t6 j (inc (P j) v)
    rwa [TT_apply, hpi] at this

end C

end NFORM

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFORM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open POLYM (Rg)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj pr_ptt ptt_re ptt_im gf_sum rho_ex ptt_tube pr_neg cv_neg pr_sum ne_PR cv_simple)

open FUSSLINK (pcs pchi Comps em)

open NFEXP (Qm G Sys Good Loc lf)

attribute [local instance] FUSSLINK.setFin

section U

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **uniqueness of a lift through a homogeneous map**: two lifts with the same value `p` of the derivative in a direction `u`, where the map is injective near `p`, are equal -/
theorem lift_uniq {f g : E → F} {q : F → F} {d : ℕ} (hq : ∀ (t : ℝ) x, q (t • x) = t ^ d • q x) {z₀ u : E} {p : F} (hinj : ∃ s ∈ 𝓝 p, Set.InjOn q s) (hf : AnalyticAt ℝ f z₀) (hg : AnalyticAt ℝ g z₀) (f0 : f z₀ = 0) (g0 : g z₀ = 0)
    {L L' : E →L[ℝ] F} (hL : HasFDerivAt f L z₀) (hL' : HasFDerivAt g L' z₀) (e : L u = p) (e' : L' u = p) (h : ∀ᶠ z in 𝓝 z₀, q (f z) = q (g z)) : ∀ᶠ z in 𝓝 z₀, f z = g z := by
  obtain ⟨s, hs, hsi⟩ := hinj
  let l : Filter (ℝ × E) := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 u
  have l1 : Tendsto (fun x : ℝ × E => x.1) l (𝓝[≠] 0) := tendsto_fst
  have l1' : Tendsto (fun x : ℝ × E => x.1) l (𝓝 0) := l1.mono_right nhdsWithin_le_nhds
  have l2 : Tendsto (fun x : ℝ × E => x.2) l (𝓝 u) := tendsto_snd
  have hne : ∀ᶠ x in l, x.1 ≠ 0 := l1.eventually self_mem_nhdsWithin
  have hlim : ∀ {f : E → F} {L : E →L[ℝ] F}, HasFDerivAt f L z₀ → f z₀ = 0 → Tendsto (fun x : ℝ × E => x.1⁻¹ • f (z₀ + x.1 • x.2)) l (𝓝 (L u)) := by
    intro f L hL f0
    have hd : Tendsto (fun x : ℝ × E => x.1 • x.2) l (𝓝 0) := by have := l1'.smul l2; rwa [zero_smul] at this
    have hcd : Tendsto (fun x : ℝ × E => x.1⁻¹ • x.1 • x.2) l (𝓝 u) := by
      refine l2.congr' (hne.mono fun x hx => ?_)
      show x.2 = x.1⁻¹ • x.1 • x.2
      rw [smul_smul, inv_mul_cancel₀ hx, one_smul]
    have h1 := (hL.hasFDerivWithinAt (s := Set.univ)).lim hd (Eventually.of_forall fun _ => Set.mem_univ _) hcd
    simpa only [f0, sub_zero] using h1
  have k1 := hlim hL f0
  have k2 := hlim hL' g0
  rw [e] at k1; rw [e'] at k2
  have hz : Tendsto (fun x : ℝ × E => z₀ + x.1 • x.2) l (𝓝 z₀) := by
    have := (tendsto_const_nhds (x := z₀)).add (l1'.smul l2)
    simpa using this
  have hall : ∀ᶠ x in l, f (z₀ + x.1 • x.2) = g (z₀ + x.1 • x.2) := by
    filter_upwards [k1 hs, k2 hs, hz.eventually h, hne] with x h1 h2 h3 h4
    have h5 : q (x.1⁻¹ • f (z₀ + x.1 • x.2)) = q (x.1⁻¹ • g (z₀ + x.1 • x.2)) := by rw [hq, hq, h3]
    exact smul_right_injective _ (inv_ne_zero h4) (hsi h1 h2 h5)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have hz1 : Tendsto (fun t : ℝ => z₀ + t • u) (𝓝[≠] 0) (𝓝 z₀) := by
    have : Continuous fun t : ℝ => z₀ + t • u := by fun_prop
    have := this.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hall.curry.and (hz1.eventually (Metric.ball_mem_nhds z₀ hρ))).and self_mem_nhdsWithin).exists
  have h3 : t ≠ 0 := h3
  have h4 : ∀ᶠ z in 𝓝 (z₀ + t • u), f z = g z := by
    have c : Tendsto (fun z : E => t⁻¹ • (z - z₀)) (𝓝 (z₀ + t • u)) (𝓝 u) := by
      have : Continuous fun z : E => t⁻¹ • (z - z₀) := by fun_prop
      have := this.tendsto (z₀ + t • u)
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h3, one_smul] at this
    refine (c.eventually h1).mono fun z hz => ?_
    rwa [smul_smul, mul_inv_cancel₀ h3, one_smul, add_sub_cancel] at hz
  have h5 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Metric.ball z₀ ρ) (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) (convex_ball z₀ ρ).isPreconnected h2 h4
  filter_upwards [Metric.ball_mem_nhds z₀ hρ] with z hz using h5 hz

end U

section C

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B}

variable {π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} {Q' : ∀ j, (P j → ℂ) → P j → ℂ} {z₀ : B → ℂ} {lam : Fin r → ℂ}

variable (M) in
/-- the properties of a normal form that determine it, over the real numbers -/
structure IsNR (Q : (B → ℂ) → B → ℂ) (N : Finset B) (P : Fin r → Set B) (π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)) (Q' : ∀ j, (P j → ℂ) → P j → ℂ) (z₀ : B → ℂ) (Θ : (B → ℂ) → B → ℂ) (lam : Fin r → ℂ) : Prop where
  ana : AnalyticAt ℝ Θ z₀
  val : Θ z₀ = Q z₀
  comp : ∀ j, ∀ᶠ z in 𝓝 z₀, π j (Q z) = Q' j (π j (Θ z))
  flat : ∀ᶠ z in 𝓝 z₀, ∀ u : B →₀ ℝ, (∀ i, i ∉ N → gf (simpleRoot i) u = 0) → pr M u (Q z) = pr M u (Θ z)
  der : ∃ L : (B → ℂ) →L[ℝ] (B → ℂ), HasFDerivAt Θ L z₀ ∧ ∀ j v, L (inc (P j) v) = lam j • inc (P j) v

theorem IsNC.real {Θ : (B → ℂ) → B → ℂ} (h : IsNC cs Q N P π Q' z₀ Θ lam) : IsNR M Q N P π Q' z₀ Θ lam :=
  ⟨h.ana.restrictScalars, h.val, h.comp, h.flat, _, h.ana.differentiableAt.hasFDerivAt.restrictScalars ℝ, fun j v => (h.der j).2 v⟩

variable (hP : Comps M N P) (hπ : ∀ j, IsProj M (P j) (π j)) (hQ' : ∀ j, IsQ (pcs cs (P j)) (pchi χ (P j)) m (Q' j))

include cs hP hπ in
/-- a vector is known from its components and its products with the flat -/
theorem ext_flat {x : B → ℂ} (h1 : ∀ j, π j x = 0) (h2 : ∀ u : B →₀ ℝ, (∀ i, i ∉ N → gf (simpleRoot i) u = 0) → pr M u x = 0) : x = 0 := by
  have h3 : ∀ i, i ∉ N → pr M (simpleRoot i) x = 0 := fun i hi => by
    obtain ⟨j, hj⟩ := (hP.cover i).1 hi
    rw [← hπ j ⟨i, hj⟩, h1, map_zero]
  obtain ⟨a, b, rfl⟩ := ptt_surj x
  have ha : ∀ i, i ∉ N → gf (simpleRoot i) a = 0 := fun i hi => by have := congrArg Complex.re (h3 i hi); rwa [ptt_re] at this
  have hb : ∀ i, i ∉ N → gf (simpleRoot i) b = 0 := fun i hi => by have := congrArg Complex.im (h3 i hi); rwa [ptt_im] at this
  have h4 := congrArg Complex.re (h2 a ha); rw [ptt_re] at h4
  have h5 := congrArg Complex.im (h2 b hb); rw [ptt_im] at h5
  have z1 : a = 0 := by by_contra hc; exact (F16.Glue.geometricForm_pos cs a hc).ne' h4
  have z2 : b = 0 := by by_contra hc; exact (F16.Glue.geometricForm_pos cs b hc).ne' h5
  rw [z1, z2]; funext k; simp [ptt, cv]

include hP hπ hQ' in
/-- **uniqueness** -/
theorem nr_uniq (hz : ∀ j, π j (Q z₀) = 0) (hlam : ∀ j, lam j ≠ 0) {Θ₁ Θ₂ : (B → ℂ) → B → ℂ} (h₁ : IsNR M Q N P π Q' z₀ Θ₁ lam) (h₂ : IsNR M Q N P π Q' z₀ Θ₂ lam) : ∀ᶠ z in 𝓝 z₀, Θ₁ z = Θ₂ z := by
  have h : ∀ j, ∀ᶠ z in 𝓝 z₀, π j (Θ₁ z) = π j (Θ₂ z) := by
    intro j
    obtain ⟨v, hv⟩ := reg_ex (pcs cs (P j))
    have hv' : lam j • v ∈ Rg (pcs cs (P j)) := (POLYM.Rg_iff _).2 fun b hb => by
      rw [map_smul, smul_eq_mul]; exact mul_ne_zero (hlam j) ((POLYM.Rg_iff _).1 hv b hb)
    obtain ⟨e, he⟩ := ((hQ' j).inv _).2 hv'
    have hst : HasStrictFDerivAt (Q' j) (e : (P j → ℂ) →L[ℂ] (P j → ℂ)) (lam j • v) := by rw [he]; exact ((hQ' j).ana _).hasStrictFDerivAt
    obtain ⟨L₁, a1, a2⟩ := h₁.der
    obtain ⟨L₂, b1, b2⟩ := h₂.der
    have hpr : AnalyticAt ℝ (fun x => π j x) (Q z₀) := ((π j).analyticAt _).restrictScalars
    refine lift_uniq (q := Q' j) (d := deg (pchi χ (P j)) m) (u := inc (P j) v) (p := lam j • v) (L := ((π j).restrictScalars ℝ).comp L₁) (L' := ((π j).restrictScalars ℝ).comp L₂) (fun t x => ?_)
      ⟨_, (hst.toOpenPartialHomeomorph _).open_source.mem_nhds hst.mem_toOpenPartialHomeomorph_source, (hst.toOpenPartialHomeomorph _).injOn⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := (hQ' j).hom (t : ℂ) x
      have e1 : ∀ (c : ℝ) (y : P j → ℂ), c • y = (c : ℂ) • y := fun c y => by funext i; simp
      rw [e1, e1, this]; push_cast; rfl
    · exact AnalyticAt.comp (g := fun x => π j x) (f := Θ₁) (by rw [h₁.val]; exact hpr) h₁.ana
    · exact AnalyticAt.comp (g := fun x => π j x) (f := Θ₂) (by rw [h₂.val]; exact hpr) h₂.ana
    · show π j (Θ₁ z₀) = 0; rw [h₁.val, hz]
    · show π j (Θ₂ z₀) = 0; rw [h₂.val, hz]
    · exact ((π j).restrictScalars ℝ).hasFDerivAt.comp z₀ a1
    · exact ((π j).restrictScalars ℝ).hasFDerivAt.comp z₀ b1
    · show π j (L₁ _) = _; rw [a2, map_smul, proj_inc (cs := cs) (hπ j)]
    · show π j (L₂ _) = _; rw [b2, map_smul, proj_inc (cs := cs) (hπ j)]
    · filter_upwards [h₁.comp j, h₂.comp j] with z k1 k2 using k1.symm.trans k2
  filter_upwards [eventually_all.2 h, h₁.flat, h₂.flat] with z k1 k2 k3
  refine sub_eq_zero.1 (ext_flat (cs := cs) hP hπ (fun j => by rw [map_sub, k1 j, sub_self]) fun u hu => by rw [map_sub, ← k2 u hu, k3 u hu, sub_self])

end C

end NFORM

end

set_option linter.all false

set_option maxHeartbeats 1000000

section

open Topology Filter MvPolynomial

namespace NFORM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open POLYM (Rg)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj pr_ptt ptt_re ptt_im gf_sum rho_ex ptt_tube pr_neg cv_neg pr_sum ne_PR cv_simple)

open FUSSLINK (pcs pchi Comps em)

open NFEXP (Qm G Sys Good Loc lf)

attribute [local instance] FUSSLINK.setFin

section C

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B}

variable {π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} {Q' : ∀ j, (P j → ℂ) → P j → ℂ} {z₀ : B → ℂ} {lam : Fin r → ℂ}

theorem wC_sj_eq (i : B) (z : B → ℂ) : wC cs (cs.simple i) z = z - (2 * pr M (simpleRoot i) z) • cv (simpleRoot i) := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  rw [wC_ptt, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, pr_ptt]
  funext k
  simp only [ptt, cv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sub_apply, Finsupp.smul_apply]
  push_cast; ring

variable (hP : Comps M N P) (hπ : ∀ j, IsProj M (P j) (π j)) (hQ : IsQ cs χ m Q) (hQ' : ∀ j, IsQ (pcs cs (P j)) (pchi χ (P j)) m (Q' j))

include hP hπ in
/-- a simple reflection of the group of the point acts on each component through the group of the component -/
theorem proj_sj {i : B} (hi : i ∉ N) (j : Fin r) : ∃ g : F13.parabolic cs (P j), (∀ x, π j (wC cs (cs.simple i) x) = wC (pcs cs (P j)) g (π j x)) ∧ ∀ v, wC cs (cs.simple i) (inc (P j) v) = inc (P j) (wC (pcs cs (P j)) g v) := by
  by_cases h : i ∈ P j
  · have e1 : cv (simpleRoot i) = inc (P j) (cv (simpleRoot (⟨i, h⟩ : P j))) := by rw [inc_cv, FUSSLINK.em_simple]
    refine ⟨(pcs cs (P j)).simple ⟨i, h⟩, fun x => ?_, fun v => ?_⟩
    · rw [wC_sj_eq, wC_sj_eq, map_sub, map_smul, hπ j ⟨i, h⟩, e1, proj_inc (cs := cs) (hπ j)]
    · rw [wC_sj_eq, wC_sj_eq, e1, ← incL_apply, ← incL_apply, ← incL_apply, map_sub, map_smul]
      have := pr_inc (M := M) (simpleRoot (⟨i, h⟩ : P j)) v
      rw [FUSSLINK.em_simple] at this
      rw [incL_apply, incL_apply, this]
  · obtain ⟨k, hk⟩ := (hP.cover i).1 hi
    have hjk : j ≠ k := fun e => h (e ▸ hk)
    have e1 : cv (simpleRoot i) = inc (P k) (cv (simpleRoot (⟨i, hk⟩ : P k))) := by rw [inc_cv, FUSSLINK.em_simple]
    refine ⟨1, fun x => ?_, fun v => ?_⟩
    · rw [wC_sj_eq, wC_one, map_sub, map_smul, e1, proj_off (cs := cs) hP hπ hjk, smul_zero, sub_zero]
    · rw [wC_sj_eq, wC_one, pr_inc_off (fun x => hP.orth_simple (Ne.symm hjk) hk x) v, mul_zero, zero_smul, sub_zero]

include hP hπ hQ hQ' in
/-- a normal form commutes with the simple reflections of the group of the point -/
theorem nr_sj (hz0 : ∀ i, i ∉ N → pr M (simpleRoot i) z₀ = 0) (hz : ∀ j, π j (Q z₀) = 0) (hlam : ∀ j, lam j ≠ 0) {Θ : (B → ℂ) → B → ℂ} (h : IsNR M Q N P π Q' z₀ Θ lam) {i : B} (hi : i ∉ N) :
    ∀ᶠ z in 𝓝 z₀, Θ (wC cs (cs.simple i) z) = wC cs (cs.simple i) (Θ z) := by
  set s := wC cs (cs.simple i) with hs
  have hss : ∀ z, s (s z) = z := fun z => CLHREAL.wC_sj cs i z
  have hs0 : s z₀ = z₀ := by rw [hs, wC_sj_eq, hz0 i hi, mul_zero, zero_smul, sub_zero]
  have hsc : Tendsto (fun z => s z) (𝓝 z₀) (𝓝 z₀) := by have := s.continuous.tendsto z₀; rwa [hs0] at this
  have hsQ : ∀ z, s (Q (s z)) = Q z := fun z => by rw [hs, ← hQ.equi, ← hs, hss]
  have hN : IsNR M Q N P π Q' z₀ (fun z => s (Θ (s z))) lam := by
    obtain ⟨L, l1, l2⟩ := h.der
    refine ⟨?_, ?_, fun j => ?_, ?_, ((s.restrictScalars ℝ).comp L).comp (s.restrictScalars ℝ), ?_, fun j v => ?_⟩
    · have hsa : ∀ x, AnalyticAt ℝ (fun z => s z) x := fun x => (s.analyticAt x).restrictScalars
      exact (hsa _).comp (AnalyticAt.comp (g := Θ) (f := fun z => s z) (by rw [hs0]; exact h.ana) (hsa z₀))
    · show s (Θ (s z₀)) = _; rw [hs0, h.val]
      have := hsQ z₀; rwa [hs0] at this
    · obtain ⟨g, g1, _⟩ := proj_sj (cs := cs) hP hπ hi j
      filter_upwards [hsc.eventually (h.comp j)] with z hz
      rw [g1, (hQ' j).equi, ← hz, ← g1, hsQ]
    · filter_upwards [hsc.eventually h.flat] with z hz u hu
      have hsu : ∀ x, pr M u (s x) = pr M u x := fun x => by
        rw [hs, wC_sj_eq, map_sub, map_smul, pr_cv, gf_comm, hu i hi]; simp
      rw [hsu, ← hz u hu, ← hsu (Q (s z)), hsQ]
    · have l1' : HasFDerivAt Θ L (s z₀) := by rw [hs0]; exact l1
      exact (s.restrictScalars ℝ).hasFDerivAt.comp z₀ (l1'.comp z₀ (s.restrictScalars ℝ).hasFDerivAt)
    · obtain ⟨g, _, g2⟩ := proj_sj (cs := cs) hP hπ hi j
      show s (L (s (inc (P j) v))) = _
      rw [hs, g2, l2, map_smul, ← g2, ← hs, hss]
  filter_upwards [nr_uniq (cs := cs) hP hπ hQ' hz hlam h hN] with z hz
  rw [hz, hss]

include hP hπ hQ hQ' in
/-- **equivariance** -/
theorem nr_equi (hz0 : ∀ i, i ∉ N → pr M (simpleRoot i) z₀ = 0) (hz : ∀ j, π j (Q z₀) = 0) (hlam : ∀ j, lam j ≠ 0) {Θ : (B → ℂ) → B → ℂ} (h : IsNR M Q N P π Q' z₀ Θ lam) :
    ∀ g ∈ F13.parabolic cs {i | i ∉ N}, ∀ᶠ z in 𝓝 z₀, Θ (wC cs g z) = wC cs g (Θ z) := by
  have key : ∀ g ∈ F13.parabolic cs {i | i ∉ N}, wC cs g z₀ = z₀ ∧ ∀ᶠ z in 𝓝 z₀, Θ (wC cs g z) = wC cs g (Θ z) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ => wC cs g z₀ = z₀ ∧ ∀ᶠ z in 𝓝 z₀, Θ (wC cs g z) = wC cs g (Θ z)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨by rw [wC_sj_eq, hz0 i hi, mul_zero, zero_smul, sub_zero], nr_sj hP hπ hQ hQ' hz0 hz hlam h hi⟩
    · exact ⟨wC_one cs _, Eventually.of_forall fun z => by rw [wC_one, wC_one]⟩
    · rintro a b _ _ ⟨a1, a2⟩ ⟨b1, b2⟩
      have hc : Tendsto (fun z => wC cs b z) (𝓝 z₀) (𝓝 z₀) := by have := (wC cs b).continuous.tendsto z₀; rwa [b1] at this
      refine ⟨by rw [wC_mul, b1, a1], ?_⟩
      filter_upwards [hc.eventually a2, b2] with z h1 h2
      rw [wC_mul, wC_mul, h1, h2]
    · rintro a _ ⟨a1, a2⟩
      have a3 : wC cs a⁻¹ z₀ = z₀ := by conv_lhs => rw [← a1]
                                        exact wC_inv cs a z₀
      have hc : Tendsto (fun z => wC cs a⁻¹ z) (𝓝 z₀) (𝓝 z₀) := by have := (wC cs a⁻¹).continuous.tendsto z₀; rwa [a3] at this
      refine ⟨a3, ?_⟩
      filter_upwards [hc.eventually a2] with z h1
      rw [wC_inv'] at h1
      rw [h1, wC_inv]
  exact fun g hg => (key g hg).2

/-- the conjugation of the coordinates -/
noncomputable def cj (X : Type) [Fintype X] : (X → ℂ) →L[ℝ] (X → ℂ) := ContinuousLinearMap.pi fun i => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

theorem cj_apply {X : Type} [Fintype X] (z : X → ℂ) : cj X z = fun i => (starRingEnd ℂ) (z i) := by funext i; simp [cj]

theorem cj_cj {X : Type} [Fintype X] (z : X → ℂ) : cj X (cj X z) = z := by rw [cj_apply, cj_apply]; funext i; simp

theorem cj_smul {X : Type} [Fintype X] (c : ℂ) (z : X → ℂ) : cj X (c • z) = (starRingEnd ℂ) c • cj X z := by rw [cj_apply, cj_apply]; funext i; simp

theorem pr_cj (u : B →₀ ℝ) (z : B → ℂ) : pr M u (cj B z) = (starRingEnd ℂ) (pr M u z) := by
  rw [cj_apply]; simp only [pr, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal]

theorem inc_cj {K : Set B} (v : K → ℂ) : inc K (cj K v) = cj B (inc K v) := by
  rw [cj_apply, cj_apply]; funext i; by_cases h : i ∈ K <;> simp [inc, h]

include hπ in
theorem proj_cj (cs : CoxeterSystem M W) (j : Fin r) (z : B → ℂ) : π j (cj B z) = cj (P j) (π j z) := by
  refine sub_eq_zero.1 (nondeg (pcs cs (P j)) fun i => ?_)
  rw [map_sub, hπ j, pr_cj, pr_cj, hπ j, sub_self]

include hP hπ hQ hQ' in
/-- **reality** -/
theorem nr_real (hz0 : cj B z₀ = z₀) (hz : ∀ j, π j (Q z₀) = 0) (hlam : ∀ j, lam j ≠ 0) (hlr : ∀ j, (starRingEnd ℂ) (lam j) = lam j) {Θ : (B → ℂ) → B → ℂ} (h : IsNR M Q N P π Q' z₀ Θ lam) :
    ∀ᶠ z in 𝓝 z₀, Θ (cj B z) = cj B (Θ z) := by
  have hc : Tendsto (fun z => cj B z) (𝓝 z₀) (𝓝 z₀) := by have := (cj B).continuous.tendsto z₀; rwa [hz0] at this
  have hQc : ∀ z, cj B (Q (cj B z)) = Q z := fun z => by
    have := hQ.real z
    rw [← cj_apply, ← cj_apply] at this
    rw [this, cj_cj]
  have hN : IsNR M Q N P π Q' z₀ (fun z => cj B (Θ (cj B z))) lam := by
    obtain ⟨L, l1, l2⟩ := h.der
    refine ⟨?_, ?_, fun j => ?_, ?_, ((cj B).comp L).comp (cj B), ?_, fun j v => ?_⟩
    · exact ((cj B).analyticAt _).comp (AnalyticAt.comp (g := Θ) (f := fun z => cj B z) (by rw [hz0]; exact h.ana) ((cj B).analyticAt z₀))
    · show cj B (Θ (cj B z₀)) = _; rw [hz0, h.val]
      have := hQc z₀; rwa [hz0] at this
    · filter_upwards [hc.eventually (h.comp j)] with z hz
      have h1 := (hQ' j).real (π j (Θ (cj B z)))
      rw [← cj_apply, ← cj_apply] at h1
      rw [proj_cj hπ cs, h1, ← hz, ← proj_cj hπ cs, hQc]
    · filter_upwards [hc.eventually h.flat] with z hz u hu
      rw [pr_cj, ← hz u hu, ← pr_cj, hQc]
    · have l1' : HasFDerivAt Θ L (cj B z₀) := by rw [hz0]; exact l1
      exact (cj B).hasFDerivAt.comp z₀ (l1'.comp z₀ (cj B).hasFDerivAt)
    · show cj B (L (cj B (inc (P j) v))) = _
      rw [← inc_cj, l2, cj_smul, hlr, inc_cj, cj_cj]
  filter_upwards [nr_uniq (cs := cs) hP hπ hQ' hz hlam h hN] with z hz
  rw [hz, cj_cj]

include hP hπ hQ' in
/-- **the factors are positive at a real point of the closed chamber** -/
theorem c_pos (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : IsQ cs χ m (Qm q)) (hz : ∀ b ∈ PR cs, pr M b z₀ = 0 ↔ ∀ i ∈ N, b i = 0) (hr : ∀ i, (z₀ i).im = 0) (hch : ∀ i, 0 ≤ (pr M (simpleRoot i) z₀).re)
    {c : Fin r → ℂ} (hc0 : ∀ j, c j ≠ 0) (hc : ∀ j v, TT P π j (G q (nu P χ m j + 1) z₀ v) = c j • inc (P j) (Q' j (π j v))) (j : Fin r) : 0 < (c j).re ∧ (c j).im = 0 := by
  classical
  obtain ⟨C, hS⟩ := hQ.toSys
  have hG := good hP hπ hm he hQ hz
  obtain ⟨ρ, hρ⟩ := rho_ex cs
  obtain ⟨i⟩ := (hP.irr j).1
  let v : B → ℂ := cv ρ
  have hvi : ∀ k, pr M (simpleRoot k) v = 1 := fun k => by rw [pr_cv, hρ]; simp
  have hvc : cj B v = v := by rw [cj_apply]; funext k; simp [v, cv]
  have hzc : cj B z₀ = z₀ := by rw [cj_apply]; funext k; exact Complex.conj_eq_iff_im.2 (hr k)
  set d := nu P χ m j + 1
  let X : ℂ := pr (F13.restrictMatrix M (P j)) (simpleRoot i) (Q' j (π j v))
  have hreal : ∀ {Y : Type} [Fintype Y] (x : Y → ℂ), cj Y x = x → x = fun k => (((x k).re : ℝ) : ℂ) := fun x hx => by
    funext k; have := congrFun hx k; rw [cj_apply] at this; exact (Complex.conj_eq_iff_re.1 this).symm
  have hpc : cj (P j) (π j v) = π j v := by rw [← proj_cj hπ cs, hvc]
  have hX1 : 0 < ep χ m i.1 * X.re := (hQ' j).chm (π j v) ⟨fun k => (π j v k).re, hreal _ hpc, fun k => by rw [hπ j, hvi]; simp⟩ i
  have hX2 : X.im = 0 := by
    have h1 := (hQ' j).real (π j v)
    rw [← cj_apply, ← cj_apply, hpc] at h1
    have h2 := pr_cj (M := F13.restrictMatrix M (P j)) (simpleRoot i) (Q' j (π j v))
    rw [← h1] at h2
    exact Complex.conj_eq_iff_im.1 h2.symm
  let g : ℝ → ℂ := fun t => pr M (simpleRoot i.1) (NFEXP.Rt q (TT P π j) (nu P χ m j) (t : ℂ) z₀ v)
  have hg0 : g 0 = c j * X := by
    show pr M _ (NFEXP.Rt q _ _ ((0 : ℝ) : ℂ) z₀ v) = _
    rw [Complex.ofReal_zero, NFEXP.Rt_zero, hc, map_smul, smul_eq_mul, ← FUSSLINK.em_simple, pr_inc]
  have hgc : Continuous g := by
    have h1 : Continuous fun t : ℝ => (((t : ℂ), z₀, v) : ℂ × (B → ℂ) × (B → ℂ)) := by fun_prop
    exact (pr M (simpleRoot i.1)).continuous.comp ((NFEXP.Rt_cont (P := q) (TT P π j) (nu P χ m j)).comp h1)
  have hg : ∀ t : ℝ, ((t ^ d : ℝ) : ℂ) * g t = pr M (simpleRoot i.1) (Qm q (z₀ + (t : ℂ) • v)) := fun t => by
    have h1 := congrArg (pr M (simpleRoot i.1)) (hG.Rt_eq hS j (t : ℂ) v)
    rw [map_smul, smul_eq_mul, TT_apply, ← FUSSLINK.em_simple, pr_inc, proj_pr (hπ j)] at h1
    rw [← FUSSLINK.em_simple, h1]; push_cast; simp only [g, FUSSLINK.em_simple]; rfl
  have hpt : ∀ t : ℝ, cj B (z₀ + (t : ℂ) • v) = z₀ + (t : ℂ) • v := fun t => by rw [map_add, cj_smul, hzc, hvc, Complex.conj_ofReal]
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ ep χ m i.1 * (g t).re ∧ (g t).im = 0 := by
    intro t ht
    have ht' : 0 < t ^ d := pow_pos ht d
    have h1 := hQ.chm (z₀ + (t : ℂ) • v) ⟨fun k => ((z₀ + (t : ℂ) • v) k).re, hreal _ (hpt t), fun k => by
      rw [map_add, map_smul, hvi, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]; linarith [hch k]⟩ i.1
    rw [← hg, Complex.re_ofReal_mul] at h1
    refine ⟨?_, ?_⟩
    · have h2 : 0 < t ^ d * (ep χ m i.1 * (g t).re) := by linarith [mul_left_comm (ep χ m i.1) (t ^ d) (g t).re]
      exact ((mul_pos_iff_of_pos_left ht').1 h2).le
    · have h3 := hQ.real (z₀ + (t : ℂ) • v)
      rw [← cj_apply, ← cj_apply, hpt] at h3
      have h4 := pr_cj (M := M) (simpleRoot i.1) (Qm q (z₀ + (t : ℂ) • v))
      rw [← h3, ← hg] at h4
      have h5 := Complex.conj_eq_iff_im.1 h4.symm
      rw [Complex.im_ofReal_mul] at h5
      exact (mul_eq_zero.1 h5).resolve_left ht'.ne'
  have hl : Tendsto g (𝓝[>] 0) (𝓝 (c j * X)) := by have := hgc.tendsto 0; rw [hg0] at this; exact this.mono_left nhdsWithin_le_nhds
  have l1 : 0 ≤ ep χ m i.1 * (c j * X).re := by
    have := ((Complex.continuous_re.tendsto _).comp hl).const_mul (ep χ m i.1)
    exact ge_of_tendsto this (by filter_upwards [self_mem_nhdsWithin] with t ht using (hpos t ht).1)
  have l2 : (c j * X).im = 0 := by
    have := (Complex.continuous_im.tendsto _).comp hl
    refine tendsto_nhds_unique this (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using ((hpos t ht).2).symm
  have hXr : X.re ≠ 0 := fun h => by rw [h, mul_zero] at hX1; exact lt_irrefl _ hX1
  rw [Complex.mul_im, hX2, mul_zero, zero_add] at l2
  have him : (c j).im = 0 := (mul_eq_zero.1 l2).resolve_right hXr
  rw [Complex.mul_re, hX2, mul_zero, sub_zero] at l1
  refine ⟨?_, him⟩
  have h1 : 0 ≤ (c j).re := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hX1
    linarith [mul_left_comm (ep χ m i.1) (c j).re X.re]
  exact lt_of_le_of_ne h1 fun h => hc0 j (Complex.ext h.symm him)

end C

/-- **THE NORMAL FORM OF THE FLAT MAP AT A FLAT** -/
theorem unitProof_NFORM : UNIT_NFORM := by
  intro B W _ _ M _ _ cs hM χ m hm he Q hQ N r P hP
  refine ⟨?_, fun π hπ Q' hQ' z₀ hz => ?_⟩
  · choose π hπ using fun j => proj_ex (cs := cs) (P j)
    exact ⟨π, hπ⟩
  obtain ⟨q, rfl⟩ := hQ.poly
  obtain ⟨c, h1, h2, h3⟩ := ex_nc hP hπ hm he hQ hQ' hz
  have hG := good hP hπ hm he hQ hz
  have hz1 : ∀ j, π j (Qm q z₀) = 0 := fun j => by
    have h := (hG.loc j).Q0
    rw [TT_apply] at h
    exact inc_inj (h.trans ((incL (P j)).map_zero).symm)
  have hz0 : ∀ i, i ∉ N → pr M (simpleRoot i) z₀ = 0 := fun i hi => (hz _ (simple_PR cs i)).2 fun k hk => by
    have : i ≠ k := fun h => hi (h ▸ hk)
    simp [simpleRoot, Finsupp.single_apply, this]
  have hfull : ∀ {Θ lam}, IsNC cs (Qm q) N P π Q' z₀ Θ lam → IsNF cs (Qm q) N P π Q' z₀ Θ lam := fun {Θ lam} h =>
    ⟨h.ana, h.val, h.inv, h.comp, h.flat, nr_equi hP hπ hQ hQ' hz0 hz1 (fun j => (h.der j).1) h.real, h.der⟩
  refine ⟨?_, fun hr hch => ?_, fun Θ₁ Θ₂ lam n1 n2 => ?_⟩
  · choose lam hlam using fun j => IsAlgClosed.exists_pow_nat_eq (c j) (Nat.succ_pos (nu P χ m j))
    obtain ⟨Θ, hΘ⟩ := h3 lam hlam
    exact ⟨Θ, lam, hfull hΘ⟩
  · have hc := c_pos hP hπ hQ' hm he hQ hz hr hch h1 h2
    let l : Fin r → ℝ := fun j => (c j).re ^ (((nu P χ m j + 1 : ℕ) : ℝ)⁻¹)
    have hl : ∀ j, 0 < l j := fun j => Real.rpow_pos_of_pos (hc j).1 _
    obtain ⟨Θ, hΘ⟩ := h3 (fun j => (l j : ℂ)) fun j => by
      have : l j ^ (nu P χ m j + 1) = (c j).re := Real.rpow_inv_natCast_pow (hc j).1.le (Nat.succ_ne_zero _)
      rw [← Complex.ofReal_pow, this]
      exact Complex.ext rfl (hc j).2.symm
    refine ⟨Θ, _, hfull hΘ, ?_, fun j => ⟨by simpa using hl j, by simp⟩⟩
    have hzc : cj B z₀ = z₀ := by rw [cj_apply]; funext k; exact Complex.conj_eq_iff_im.2 (hr k)
    filter_upwards [nr_real hP hπ hQ hQ' hzc hz1 (fun j => (hΘ.der j).1) (fun j => Complex.conj_ofReal _) hΘ.real] with z h
    rw [← cj_apply, ← cj_apply]; exact h
  · have t : ∀ {Θ}, IsNF cs (Qm q) N P π Q' z₀ Θ lam → IsNC cs (Qm q) N P π Q' z₀ Θ lam := fun h => ⟨h.ana, h.val, h.inv, h.comp, h.flat, h.der⟩
    exact nr_uniq (cs := cs) hP hπ hQ' hz1 (fun j => (n1.der j).1) (t n1).real (t n2).real

end NFORM

end
