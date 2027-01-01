/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FermatFibBouquet

@[expose] public section

/-!
# Two invariant forms with 0 as the only critical point have equivalent Milnor fibres

HAND PROOF. `Rel Γ F F'` says that a homeomorphism `φ` of the space, real analytic with its inverse off 0, fixes 0, commutes with `Γ` and has `F' ∘ φ = F`. This is an equivalence relation. (1) `rel_near`: let `A`, `B` be `Γ`-invariant and homogeneous of degree `D ≥ 2`, with 0 as the only critical point of `A`. Look for `φ(x) = x + s(x) v(x)` with the field `v(x) = |x|^(2-D) ∇A(x)`, which is homogeneous of degree 1 and commutes with `Γ`. The number `s` must solve `A(x + s v) + t B(x + s v) = A(x)`. At
`t = 0`, `s = 0` the derivative in `s` is `dA_x(v(x)) ≠ 0` (`dvf`), so the implicit function theorem gives an analytic solution near each `x ≠ 0`, unique among the small `s`. The unit sphere is compact, so for all small `t` the solutions exist on the sphere with one bound; the homogeneity carries them to all `x ≠ 0` (`sol_hom`). By uniqueness the local solutions agree and `s(gx) = s(x)`. The map `w = s v` has a derivative of norm at most 1/2 off 0 and `|w(x)| ≤ |x|/2`, so it is a Lipschitz map with the constant 1/2, and
`x ↦ x + w(x)` is a homeomorphism that is analytic with its inverse off 0 (`near_id`). (2) `pencil`: let `P`, `Q` be two such forms. The numbers `z` for which `P + z(Q - P)` has another critical point are finitely many (`bad_fin`). Their complement in the plane is connected and contains 0 and 1. By (1) the relation is locally constant on it, so `P` and `Q` are related, and `φ` maps `{P = 1}` onto `{Q = 1}`.

FIDELITY. The file is a support file for the lemma on pencils of invariant forms (Lemma 2.6). The printed statement is in the folder `MilnorFibres/`.
-/

noncomputable section

open Topology Module Set

open scoped ContDiff ComplexConjugate InnerProductSpace

namespace Z2PENCIL

section Loc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- a real-analytic change of coordinates off `0` that commutes with `Γ` and carries `F` to `F'` -/
def Rel (Γ : Set (E ≃ₗᵢ[ℂ] E)) (F F' : E → ℂ) : Prop :=
  ∃ φ : E ≃ₜ E, φ 0 = 0 ∧ (∀ x, x ≠ 0 → ContDiffAt ℝ ω φ x) ∧ (∀ x, x ≠ 0 → ContDiffAt ℝ ω φ.symm x) ∧ (∀ g ∈ Γ, ∀ x, φ (g x) = g (φ x)) ∧ ∀ x, F' (φ x) = F x

theorem Rel.refl (Γ : Set (E ≃ₗᵢ[ℂ] E)) (F : E → ℂ) : Rel Γ F F := ⟨Homeomorph.refl E, rfl, fun _ _ => contDiffAt_id, fun _ _ => contDiffAt_id, fun _ _ _ => rfl, fun _ => rfl⟩

theorem ne0 {φ : E ≃ₜ E} (h : φ 0 = 0) {x : E} (hx : x ≠ 0) : φ x ≠ 0 := fun h' => hx (φ.injective (h'.trans h.symm))

theorem sy0 {φ : E ≃ₜ E} (h : φ 0 = 0) : φ.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, h]

theorem Rel.symm {Γ : Set (E ≃ₗᵢ[ℂ] E)} {F F' : E → ℂ} (h : Rel Γ F F') : Rel Γ F' F := by
  obtain ⟨φ, h0, h1, h2, h3, h4⟩ := h
  refine ⟨φ.symm, sy0 h0, h2, h1, fun g hg x => ?_, fun x => ?_⟩
  · rw [Homeomorph.symm_apply_eq, h3 g hg, Homeomorph.apply_symm_apply]
  · rw [← h4, Homeomorph.apply_symm_apply]

theorem Rel.trans {Γ : Set (E ≃ₗᵢ[ℂ] E)} {F F' F'' : E → ℂ} (h : Rel Γ F F') (h' : Rel Γ F' F'') : Rel Γ F F'' := by
  obtain ⟨φ, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨ψ, k0, k1, k2, k3, k4⟩ := h'
  refine ⟨φ.trans ψ, ?_, fun x hx => ?_, fun x hx => ?_, fun g hg x => ?_, fun x => ?_⟩
  · show ψ (φ 0) = 0; rw [h0, k0]
  · exact ContDiffAt.comp (g := ψ) (f := φ) x (k1 _ (ne0 h0 hx)) (h1 x hx)
  · exact ContDiffAt.comp (g := φ.symm) (f := ψ.symm) x (h2 _ (ne0 (sy0 k0) hx)) (k2 x hx)
  · show ψ (φ (g x)) = g (ψ (φ x)); rw [h3 g hg, k3 g hg]
  · show F'' (ψ (φ x)) = F x; rw [k4, h4]

/-- the gradient, `dA_x(y) = ⟪∇A x, y⟫` -/
def gr (A : E → ℂ) (x : E) : E := (InnerProductSpace.toDual ℂ E).symm (fderiv ℂ A x)

theorem gr_in (A : E → ℂ) (x y : E) : ⟪gr A x, y⟫_ℂ = fderiv ℂ A x y := InnerProductSpace.toDual_symm_apply

/-- the direction field, homogeneous of degree 1 -/
def vf (D : ℕ) (A : E → ℂ) (x : E) : E := ((‖x‖ ^ (D - 2))⁻¹ : ℝ) • gr A x

variable {D : ℕ} {A B : E → ℂ}

theorem gr_cd (hA : ContDiff ℂ ω A) : ContDiff ℝ ω (gr A) := by
  have h1 : IsBoundedLinearMap ℝ fun l : E →L[ℂ] ℂ => (InnerProductSpace.toDual ℂ E).symm l :=
    { map_add := fun a b => map_add _ a b
      map_smul := fun r a => by
        have e : r • a = (r : ℂ) • a := by ext x; simp
        rw [e, map_smulₛₗ]
        simp
      bound := ⟨1, one_pos, fun a => by rw [LinearIsometryEquiv.norm_map, one_mul]⟩ }
  exact h1.contDiff.comp ((hA.fderiv_right (m := ω) le_rfl).restrict_scalars ℝ)

theorem vf_cd (hA : ContDiff ℂ ω A) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ω (vf D A) x :=
  (((contDiffAt_norm ℂ hx).pow _).inv (pow_ne_zero _ (norm_ne_zero_iff.2 hx))).smul (gr_cd hA).contDiffAt

theorem gr_hom (hA : ContDiff ℂ ω A) (hD : 2 ≤ D) (hom : ∀ (r : ℝ) x, 0 < r → A (r • x) = (r : ℂ) ^ D * A x) {r : ℝ} (hr : 0 < r) (x : E) : gr A (r • x) = r ^ (D - 1) • gr A x := by
  have hd : ∀ y, DifferentiableAt ℂ A y := fun y => hA.differentiable (by simp) y
  have e : ∀ y : E, r • y = (r : ℂ) • y := fun y => by simp
  have h1 : fderiv ℂ (fun y => A ((r : ℂ) • y)) x = (r : ℂ) • fderiv ℂ A ((r : ℂ) • x) := by
    have := ((hd ((r : ℂ) • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℂ) x).const_smul (r : ℂ))).fderiv
    refine this.trans ?_
    ext y; simp
  have h2 : (fun y => A ((r : ℂ) • y)) = fun y => (r : ℂ) ^ D * A y := funext fun y => by rw [← e, hom r y hr]
  rw [h2, fderiv_const_mul (hd x)] at h1
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : fderiv ℂ A ((r : ℂ) • x) = (r : ℂ) ^ (D - 1) • fderiv ℂ A x := by
    refine smul_right_injective _ hr0 ?_
    show (r : ℂ) • _ = (r : ℂ) • _
    rw [← h1, smul_smul, ← pow_succ', show D - 1 + 1 = D by omega]
  unfold gr
  rw [e, h3, map_smulₛₗ]
  have e' : ∀ (r : ℝ) (y : E), r • y = (r : ℂ) • y := fun r y => by simp
  rw [e']; congr 1; simp

theorem vf_hom (hA : ContDiff ℂ ω A) (hD : 2 ≤ D) (hom : ∀ (r : ℝ) x, 0 < r → A (r • x) = (r : ℂ) ^ D * A x) {r : ℝ} (hr : 0 < r) (x : E) : vf D A (r • x) = r • vf D A x := by
  unfold vf
  rw [gr_hom hA hD hom hr, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, smul_smul, smul_smul]
  congr 1
  rw [show D - 1 = D - 2 + 1 by omega, pow_succ, mul_inv]
  have : r ^ (D - 2) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp

theorem vf_eqv (hA : ContDiff ℂ ω A) (g : E ≃ₗᵢ[ℂ] E) (hg : ∀ x, A (g x) = A x) (x : E) : vf D A (g x) = g (vf D A x) := by
  have hd : ∀ y, DifferentiableAt ℂ A y := fun y => hA.differentiable (by simp) y
  have h1 : ∀ y, fderiv ℂ A (g x) (g y) = fderiv ℂ A x y := fun y => by
    have h2 := ((hd (g x)).hasFDerivAt.comp x (g.toContinuousLinearEquiv : E →L[ℂ] E).hasFDerivAt).fderiv
    have h3 : A ∘ g = A := funext hg
    change fderiv ℂ (A ∘ g) x = _ at h2
    rw [h3] at h2
    rw [h2]; rfl
  have h4 : gr A (g x) = g (gr A x) := by
    refine ext_inner_right ℂ fun y => ?_
    obtain ⟨y, rfl⟩ := g.surjective y
    rw [gr_in, h1, g.inner_map_map, gr_in]
  unfold vf
  rw [h4, g.norm_map]
  have e : ∀ (r : ℝ) (y : E), r • y = (r : ℂ) • y := fun r y => by simp
  rw [e, e, map_smul]

theorem dvf (hcrit : ∀ x, fderiv ℂ A x = 0 → x = 0) {x : E} (hx : x ≠ 0) : fderiv ℂ A x (vf D A x) ≠ 0 := by
  unfold vf
  have e : ∀ (r : ℝ) (y : E), r • y = (r : ℂ) • y := fun r y => by simp
  rw [e, map_smul, ← gr_in, smul_eq_mul]
  refine mul_ne_zero ?_ (inner_self_ne_zero.2 fun h => hx (hcrit x ?_))
  · exact_mod_cast inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hx))
  · unfold gr at h; exact (map_eq_zero_iff _ (InnerProductSpace.toDual ℂ E).symm.injective).1 h

/-- the equation for the correction `s` -/
def eqn (D : ℕ) (A B : E → ℂ) (p : (E × ℂ) × ℂ) : ℂ := A (p.1.1 + p.2 • vf D A p.1.1) + p.1.2 * B (p.1.1 + p.2 • vf D A p.1.1) - A p.1.1

theorem eqn_cd (hA : ContDiff ℂ ω A) (hB : ContDiff ℂ ω B) {x : E} (hx : x ≠ 0) (t s : ℂ) : ContDiffAt ℝ ω (eqn D A B) ((x, t), s) := by
  have hv : ContDiffAt ℝ ω (fun p : (E × ℂ) × ℂ => vf D A p.1.1) ((x, t), s) := ContDiffAt.comp (g := vf D A) (f := fun p : (E × ℂ) × ℂ => p.1.1) _ (vf_cd hA hx) (by fun_prop)
  have h1 : ContDiffAt ℝ ω (fun p : (E × ℂ) × ℂ => p.1.1 + p.2 • vf D A p.1.1) ((x, t), s) := (by fun_prop : ContDiffAt ℝ ω (fun p : (E × ℂ) × ℂ => p.1.1) _).add ((by fun_prop : ContDiffAt ℝ ω (fun p : (E × ℂ) × ℂ => p.2) _).smul hv)
  have hA' := hA.restrict_scalars ℝ
  have hB' := hB.restrict_scalars ℝ
  exact ((hA'.contDiffAt.comp _ h1).add ((by fun_prop : ContDiffAt ℝ ω (fun p : (E × ℂ) × ℂ => p.1.2) _).mul (hB'.contDiffAt.comp _ h1))).sub (hA'.contDiffAt.comp _ (by fun_prop))

theorem eqn_0 (x : E) : eqn D A B ((x, 0), 0) = 0 := by simp [eqn]

theorem eqn_inv (hA : ContDiff ℂ ω A) (hB : ContDiff ℂ ω B) (hcrit : ∀ x, fderiv ℂ A x = 0 → x = 0) {x : E} (hx : x ≠ 0) :
    (fderiv ℝ (eqn D A B) ((x, 0), 0) ∘L .inr ℝ (E × ℂ) ℂ).IsInvertible := by
  have h1 : HasFDerivAt (fun s : ℂ => eqn D A B ((x, 0), s)) (fderiv ℝ (eqn D A B) ((x, 0), 0) ∘L .inr ℝ (E × ℂ) ℂ) 0 := by
    have := ((eqn_cd (D := D) hA hB hx 0 0).differentiableAt (by simp)).hasFDerivAt
    exact this.comp (0 : ℂ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (x, (0 : ℂ)) (0 : ℂ))
  have hd : ∀ y, DifferentiableAt ℂ A y := fun y => hA.differentiable (by simp) y
  have h2 : HasDerivAt (fun s : ℂ => eqn D A B ((x, 0), s)) (fderiv ℂ A x (vf D A x)) 0 := by
    have h3 : HasDerivAt (fun s : ℂ => x + s • vf D A x) (vf D A x) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (vf D A x)).const_add x
    have h4 : HasFDerivAt A (fderiv ℂ A x) (x + (0 : ℂ) • vf D A x) := by rw [zero_smul, add_zero]; exact (hd x).hasFDerivAt
    have h5 := (h4.comp_hasDerivAt (0 : ℂ) h3).sub_const (A x)
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [eqn]
  have h6 := h1.unique (h2.hasFDerivAt.restrictScalars ℝ)
  rw [h6]
  have h0 := dvf (D := D) hcrit hx
  refine ⟨((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h0)).restrictScalars ℝ), ?_⟩
  ext s <;> simp

/-- the local solution at one point -/
def Sol (D : ℕ) (A B : E → ℂ) (η : ℝ) (x : E) (t : ℂ) : Prop :=
  ∃ σ : E → ℂ, ContDiffAt ℝ ω σ x ∧ (∀ᶠ y in 𝓝 x, ‖σ y‖ < η ∧ eqn D A B ((y, t), σ y) = 0) ∧ ‖fderiv ℝ (fun y => σ y • vf D A y) x‖ ≤ 1 / 2

theorem sol_ev (hA : ContDiff ℂ ω A) (hB : ContDiff ℂ ω B) (hcrit : ∀ x, fderiv ℂ A x = 0 → x = 0) {η : ℝ} (hη : 0 < η) {x : E} (hx : x ≠ 0) :
    ∀ᶠ p : E × ℂ in 𝓝 (x, 0), Sol D A B η p.1 p.2 := by
  have c := eqn_cd (D := D) hA hB hx 0 0
  have hi := eqn_inv (D := D) hA hB hcrit hx
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  let σ := c.implicitFunction pn hi
  have s0 : σ (x, 0) = 0 := c.implicitFunction_apply_self pn hi
  have s1 : ContDiffAt ℝ ω σ (x, 0) := c.contDiffAt_implicitFunction pn hi
  have s2 : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), eqn D A B (p, σ p) = 0 := by
    have := c.eventually_apply_implicitFunction pn hi
    rwa [eqn_0] at this
  have s3 : ∀ᶠ y in 𝓝 x, σ (y, 0) = 0 := by
    have h := c.eventually_apply_eq_iff_implicitFunction pn hi
    rw [eqn_0] at h
    have h' : Filter.Tendsto (fun y : E => ((y, (0 : ℂ)), (0 : ℂ))) (𝓝 x) (𝓝 ((x, 0), 0)) := (by fun_prop : Continuous fun y : E => ((y, (0 : ℂ)), (0 : ℂ))).tendsto x
    exact (h'.eventually h).mono fun y hy => hy.1 (eqn_0 y)
  have s4 : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ‖σ p‖ < η := s1.continuousAt.norm.eventually_lt continuousAt_const (by rw [s0, norm_zero]; exact hη)
  have s5 : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ ω σ p := s1.eventually (by simp)
  let w : E × ℂ → E := fun p => σ p • vf D A p.1
  have hv : ContDiffAt ℝ ω (fun p : E × ℂ => vf D A p.1) (x, 0) := ContDiffAt.comp (g := vf D A) (f := fun p : E × ℂ => p.1) _ (vf_cd hA hx) contDiffAt_fst
  have w1 : ContDiffAt ℝ ω w (x, 0) := s1.smul hv
  have w2 : ContDiffAt ℝ 1 w (x, 0) := w1.of_le le_top
  have w3 : ∀ p, DifferentiableAt ℝ w p → fderiv ℝ (fun y => w (y, p.2)) p.1 = fderiv ℝ w p ∘L .inl ℝ E ℂ := fun p hp =>
    (HasFDerivAt.comp (g := w) (f := fun y : E => (y, p.2)) p.1 (show HasFDerivAt w (fderiv ℝ w p) (p.1, p.2) from hp.hasFDerivAt) (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv
  have w4 : fderiv ℝ w (x, 0) ∘L .inl ℝ E ℂ = 0 := by
    rw [← w3 (x, 0) (w1.differentiableAt (by simp))]
    have : (fun y => w (y, (0 : ℂ))) =ᶠ[𝓝 x] fun _ => 0 := s3.mono fun y hy => by show σ (y, 0) • _ = _; rw [hy, zero_smul]
    rw [this.fderiv_eq]; simp
  have w5 : ContinuousAt (fun p => ‖fderiv ℝ w p ∘L .inl ℝ E ℂ‖) (x, 0) := by
    have := w2.fderiv_right (m := 0) (by norm_num)
    exact (this.continuousAt.clm_comp continuousAt_const).norm
  have w6 : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ‖fderiv ℝ w p ∘L .inl ℝ E ℂ‖ < 1 / 2 := w5.eventually_lt continuousAt_const (by rw [w4, norm_zero]; norm_num)
  have w7 : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ ω w p := w1.eventually (by simp)
  filter_upwards [(s4.and s2).eventually_nhds, s5, w6, w7] with p h1 h2 h3 h4
  refine ⟨fun y => σ (y, p.2), ContDiffAt.comp p.1 (g := σ) (f := fun y => (y, p.2)) h2 (by fun_prop), ?_, ?_⟩
  · exact (by fun_prop : Continuous fun y : E => (y, p.2)).continuousAt.eventually h1
  · rw [show (fun y => σ (y, p.2) • vf D A y) = fun y => w (y, p.2) from rfl, w3 p (h4.differentiableAt (by simp))]; exact h3.le

theorem uq_ev (hA : ContDiff ℂ ω A) (hB : ContDiff ℂ ω B) (hcrit : ∀ x, fderiv ℂ A x = 0 → x = 0) {x : E} (hx : x ≠ 0) :
    ∀ᶠ p : E × (ℂ × ℂ × ℂ) in 𝓝 (x, (0, 0, 0)), eqn D A B ((p.1, p.2.1), p.2.2.1) = 0 → eqn D A B ((p.1, p.2.1), p.2.2.2) = 0 → p.2.2.1 = p.2.2.2 := by
  have c := eqn_cd (D := D) hA hB hx 0 0
  have hi := eqn_inv (D := D) hA hB hcrit hx
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  have h := c.eventually_apply_eq_iff_implicitFunction pn hi
  rw [eqn_0] at h
  have a1 : Filter.Tendsto (fun p : E × (ℂ × ℂ × ℂ) => ((p.1, p.2.1), p.2.2.1)) (𝓝 (x, (0, 0, 0))) (𝓝 ((x, 0), 0)) := (by fun_prop : Continuous fun p : E × (ℂ × ℂ × ℂ) => ((p.1, p.2.1), p.2.2.1)).tendsto (x, (0, 0, 0))
  have a2 : Filter.Tendsto (fun p : E × (ℂ × ℂ × ℂ) => ((p.1, p.2.1), p.2.2.2)) (𝓝 (x, (0, 0, 0))) (𝓝 ((x, 0), 0)) := (by fun_prop : Continuous fun p : E × (ℂ × ℂ × ℂ) => ((p.1, p.2.1), p.2.2.2)).tendsto (x, (0, 0, 0))
  filter_upwards [a1.eventually h, a2.eventually h] with p h1 h2 e1 e2
  exact (h1.1 e1).symm.trans (h2.1 e2)

theorem eqn_hom (hA : ContDiff ℂ ω A) (hD : 2 ≤ D) (hom : ∀ (r : ℝ) x, 0 < r → A (r • x) = (r : ℂ) ^ D * A x) (homB : ∀ (r : ℝ) x, 0 < r → B (r • x) = (r : ℂ) ^ D * B x)
    {r : ℝ} (hr : 0 < r) (x : E) (t s : ℂ) : eqn D A B ((r • x, t), s) = (r : ℂ) ^ D * eqn D A B ((x, t), s) := by
  unfold eqn
  simp only
  rw [vf_hom hA hD hom hr, smul_comm s r, ← smul_add, hom r _ hr, homB r _ hr, hom r _ hr]; ring

theorem sol_hom (hA : ContDiff ℂ ω A) (hD : 2 ≤ D) (hom : ∀ (r : ℝ) x, 0 < r → A (r • x) = (r : ℂ) ^ D * A x) (homB : ∀ (r : ℝ) x, 0 < r → B (r • x) = (r : ℂ) ^ D * B x)
    {η : ℝ} {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0) {t : ℂ} (h : Sol D A B η x t) : Sol D A B η (r • x) t := by
  obtain ⟨σ, h1, h2, h3⟩ := h
  have hx' : r⁻¹ • r • x = x := inv_smul_smul₀ hr.ne' x
  have hc : Continuous fun y : E => r⁻¹ • y := continuous_const_smul _
  refine ⟨fun y => σ (r⁻¹ • y), ContDiffAt.comp (g := σ) (f := fun y : E => r⁻¹ • y) _ (by rw [hx']; exact h1) (contDiff_const_smul _).contDiffAt, ?_, ?_⟩
  · have h4 : Filter.Tendsto (fun y : E => r⁻¹ • y) (𝓝 (r • x)) (𝓝 x) := by have := hc.tendsto (r • x); rwa [hx'] at this
    filter_upwards [h4.eventually h2] with y hy
    refine ⟨hy.1, ?_⟩
    have := eqn_hom hA hD hom homB hr (r⁻¹ • y) t (σ (r⁻¹ • y))
    rw [smul_inv_smul₀ hr.ne', hy.2, mul_zero] at this
    exact this
  · have hw : DifferentiableAt ℝ (fun y => σ y • vf D A y) x := (h1.smul (vf_cd hA hx)).differentiableAt (by simp)
    have h5 : (fun y => σ (r⁻¹ • y) • vf D A y) = fun y => r • (fun y => σ y • vf D A y) (r⁻¹ • y) := funext fun y => by
      have := vf_hom hA hD hom hr (r⁻¹ • y)
      rw [smul_inv_smul₀ hr.ne'] at this
      simp only [this]; exact smul_comm _ _ _
    have h6 : HasFDerivAt (fun y => r • (fun y => σ y • vf D A y) (r⁻¹ • y)) (r • (fderiv ℝ (fun y => σ y • vf D A y) x ∘L (r⁻¹ • ContinuousLinearMap.id ℝ E))) (r • x) := by
      refine HasFDerivAt.const_smul (HasFDerivAt.comp (g := fun y => σ y • vf D A y) (f := fun y : E => r⁻¹ • y) _ ?_ ((hasFDerivAt_id _).const_smul _)) _
      rw [hx']; exact hw.hasFDerivAt
    rw [h5, h6.fderiv]
    have h7 : r • (fderiv ℝ (fun y => σ y • vf D A y) x ∘L (r⁻¹ • ContinuousLinearMap.id ℝ E)) = fderiv ℝ (fun y => σ y • vf D A y) x := by
      ext y; simp [hr.ne']
    rw [h7]; exact h3

/-- a map `id + w` with `w` a small Lipschitz map, smooth off `0` -/
theorem near_id {w : E → E} (w0 : w 0 = 0) (h1 : ∀ x, x ≠ 0 → ContDiffAt ℝ ω w x) (h2 : ∀ x, x ≠ 0 → ‖fderiv ℝ w x‖ ≤ 1 / 2) (h3 : ∀ x, ‖w x‖ ≤ 1 / 2 * ‖x‖) :
    ∃ φ : E ≃ₜ E, (∀ x, φ x = x + w x) ∧ (∀ x, x ≠ 0 → ContDiffAt ℝ ω φ x) ∧ ∀ x, x ≠ 0 → ContDiffAt ℝ ω φ.symm x := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hL : ∀ x y, ‖w x - w y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y => by
    by_cases h0 : (0 : E) ∈ segment ℝ x y
    · have := dist_add_dist_of_mem_segment h0
      rw [dist_zero_right, dist_zero_left, dist_eq_norm] at this
      rw [← this]
      calc _ ≤ ‖w x‖ + ‖w y‖ := norm_sub_le _ _
        _ ≤ _ := by have := h3 x; have := h3 y; linarith
    · have hs : ∀ z ∈ segment ℝ x y, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f' := fun z => fderiv ℝ w z)
        (fun z hz => ((h1 z (hs z hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (fun z hz => h2 z (hs z hz)) (convex_segment x y) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  have hap : ApproximatesLinearOn (fun x => x + w x) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (1 / 2 : NNReal) := fun x _ y _ => by
    have e : x + w x - (y + w y) - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) = w x - w y := by simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]; abel
    rw [e]; simpa using hL x y
  have hc : Subsingleton E ∨ (1 / 2 : NNReal) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        apply NNReal.eq
        exact ContinuousLinearMap.norm_id
      rw [this, inv_one]; exact NNReal.half_lt_self one_ne_zero
  let φ : E ≃ₜ E := hap.toHomeomorph _ hc
  have hφ : ∀ x, φ x = x + w x := fun x => rfl
  have hcd : ∀ x, x ≠ 0 → ContDiffAt ℝ ω φ x := fun x hx => contDiffAt_id.add (h1 x hx)
  refine ⟨φ, hφ, hcd, fun x hx => ?_⟩
  have hy : φ.symm x ≠ 0 := fun h => hx (by rw [Homeomorph.symm_apply_eq, hφ, w0, add_zero] at h; exact h)
  let u := Units.oneSub (-(fderiv ℝ w (φ.symm x))) (by rw [norm_neg]; exact (h2 _ hy).trans_lt (by norm_num))
  refine OpenPartialHomeomorph.contDiffAt_symm φ.toOpenPartialHomeomorph (f₀' := ContinuousLinearEquiv.ofUnit u) (mem_univ _) ?_ (hcd _ hy)
  have h5 : ((ContinuousLinearEquiv.ofUnit u : E ≃L[ℝ] E) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ w (φ.symm x) := by
    ext y
    show (1 - -(fderiv ℝ w (φ.symm x))) y = _
    simp
  rw [h5]
  exact (hasFDerivAt_id _).add ((h1 _ hy).differentiableAt (by simp)).hasFDerivAt

theorem rel_near (Γ : Set (E ≃ₗᵢ[ℂ] E)) (hA : ContDiff ℂ ω A) (hB : ContDiff ℂ ω B) (hD : 2 ≤ D) (hom : ∀ (r : ℝ) x, 0 < r → A (r • x) = (r : ℂ) ^ D * A x)
    (homB : ∀ (r : ℝ) x, 0 < r → B (r • x) = (r : ℂ) ^ D * B x) (hcrit : ∀ x, fderiv ℂ A x = 0 → x = 0) (iA : ∀ g ∈ Γ, ∀ x, A (g x) = A x) (iB : ∀ g ∈ Γ, ∀ x, B (g x) = B x) :
    ∀ᶠ t : ℂ in 𝓝 0, Rel Γ A fun x => A x + t * B x := by
  have hK : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hK0 : ∀ x ∈ Metric.sphere (0 : E) 1, x ≠ 0 := fun x hx h => by rw [h] at hx; simp at hx
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := vf D A) fun x hx => (vf_cd hA (hK0 x hx)).continuousAt.continuousWithinAt
  have hu : ∀ x : E, x ≠ 0 → ∃ u ∈ Metric.sphere (0 : E) 1, x = ‖x‖ • u := fun x hx => ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx], by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]⟩
  have v0 : vf D A 0 = 0 := by
    have h := vf_hom hA hD hom (two_pos : (0 : ℝ) < 2) 0
    rw [smul_zero, two_smul] at h
    exact left_eq_add.1 h
  have hC' : ∀ x, ‖vf D A x‖ ≤ (|C| + 1) * ‖x‖ := fun x => by
    by_cases hx : x = 0
    · rw [hx, v0]; simp
    · obtain ⟨u, hu1, hu2⟩ := hu x hx
      have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
      conv_lhs => rw [hu2]
      rw [vf_hom hA hD hom hr, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC u hu1).trans (by have := le_abs_self C; linarith)) hr.le
  have h1 : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (0, 0, 0), ∀ x ∈ Metric.sphere (0 : E) 1, eqn D A B ((x, q.1), q.2.1) = 0 → eqn D A B ((x, q.1), q.2.2) = 0 → q.2.1 = q.2.2 :=
    hK.eventually_forall_of_forall_eventually fun x hx => (continuous_swap.tendsto ((0, 0, 0), x)).eventually (uq_ev (D := D) hA hB hcrit (hK0 x hx))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 h1
  have hC1 : 0 < |C| + 1 := by positivity
  let η := min δ (1 / (2 * (|C| + 1)))
  have hη : 0 < η := lt_min hδ (by positivity)
  have hηC : η * (|C| + 1) ≤ 1 / 2 := by
    calc η * (|C| + 1) ≤ 1 / (2 * (|C| + 1)) * (|C| + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hC1.le
      _ = 1 / 2 := by field_simp
  have h2 : ∀ᶠ t : ℂ in 𝓝 0, ∀ x ∈ Metric.sphere (0 : E) 1, Sol D A B η x t :=
    hK.eventually_forall_of_forall_eventually fun x hx => (continuous_swap.tendsto ((0 : ℂ), x)).eventually (sol_ev (D := D) hA hB hcrit hη (hK0 x hx))
  have h3 : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < δ := Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hδ) fun t ht => by simpa using ht
  filter_upwards [h2, h3] with t h2 h3
  have U : ∀ x : E, x ≠ 0 → ∀ s s' : ℂ, ‖s‖ < η → ‖s'‖ < η → eqn D A B ((x, t), s) = 0 → eqn D A B ((x, t), s') = 0 → s = s' := fun x hx s s' hs hs' e e' => by
    obtain ⟨u, hu1, hu2⟩ := hu x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hrD : ((‖x‖ : ℝ) : ℂ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
    rw [hu2, eqn_hom hA hD hom homB hr] at e e'
    refine h1 (y := (t, s, s')) ?_ u hu1 ((mul_eq_zero.1 e).resolve_left hrD) ((mul_eq_zero.1 e').resolve_left hrD)
    rw [show ((0, 0, 0) : ℂ × ℂ × ℂ) = 0 from rfl, dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_lt h3 (max_lt (hs.trans_le (min_le_left _ _)) (hs'.trans_le (min_le_left _ _)))
  have S : ∀ x : E, x ≠ 0 → Sol D A B η x t := fun x hx => by
    obtain ⟨u, hu1, hu2⟩ := hu x hx
    rw [hu2]; exact sol_hom hA hD hom homB (norm_pos_iff.2 hx) (hK0 u hu1) (h2 u hu1)
  have hs : ∀ x : E, ∃ c : ℂ, x ≠ 0 → ‖c‖ < η ∧ eqn D A B ((x, t), c) = 0 := fun x => by
    by_cases hx : x = 0
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨σ, -, h, -⟩ := S x hx
      exact ⟨σ x, fun _ => h.self_of_nhds⟩
  choose s hs using hs
  let w : E → E := fun x => s x • vf D A x
  have w0 : w 0 = 0 := by show _ • vf D A 0 = 0; rw [v0, smul_zero]
  have hloc : ∀ x, x ≠ 0 → ContDiffAt ℝ ω w x ∧ ‖fderiv ℝ w x‖ ≤ 1 / 2 := fun x hx => by
    obtain ⟨σ, k1, k2, k3⟩ := S x hx
    have k4 : w =ᶠ[𝓝 x] fun y => σ y • vf D A y := by
      filter_upwards [k2, isOpen_ne.mem_nhds hx] with y hy hy0
      show s y • _ = _
      rw [U y hy0 _ _ (hs y hy0).1 hy.1 (hs y hy0).2 hy.2]
    exact ⟨(k1.smul (vf_cd hA hx)).congr_of_eventuallyEq k4, by rw [k4.fderiv_eq]; exact k3⟩
  have hwn : ∀ x, ‖w x‖ ≤ 1 / 2 * ‖x‖ := fun x => by
    by_cases hx : x = 0
    · rw [hx, w0]; simp
    · show ‖s x • vf D A x‖ ≤ _
      rw [norm_smul]
      calc ‖s x‖ * ‖vf D A x‖ ≤ η * ((|C| + 1) * ‖x‖) := mul_le_mul (hs x hx).1.le (hC' x) (norm_nonneg _) hη.le
        _ = η * (|C| + 1) * ‖x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hηC (norm_nonneg _)
  obtain ⟨φ, p1, p2, p3⟩ := near_id w0 (fun x hx => (hloc x hx).1) (fun x hx => (hloc x hx).2) hwn
  have hz : ∀ F : E → ℂ, (∀ (r : ℝ) x, 0 < r → F (r • x) = (r : ℂ) ^ D * F x) → F 0 = 0 := fun F hF => by
    have h := hF 2 0 two_pos
    rw [smul_zero] at h
    have h' : ((2 : ℝ) : ℂ) ^ D - 1 ≠ 0 := by
      have : (1 : ℝ) < 2 ^ D := one_lt_pow₀ (by norm_num) (by omega)
      have h4 : ((2 ^ D - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 this).ne'
      push_cast at h4 ⊢; exact h4
    exact (mul_eq_zero.1 (show (((2 : ℝ) : ℂ) ^ D - 1) * F 0 = 0 by linear_combination -h)).resolve_left h'
  have f0 : φ 0 = 0 := by rw [p1, w0, add_zero]
  refine ⟨φ, f0, p2, p3, fun g hg x => ?_, fun x => ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero, f0, map_zero]
    · have hgx : g x ≠ 0 := fun h => hx ((map_eq_zero_iff g g.injective).1 h)
      have e1 : eqn D A B ((g x, t), s x) = 0 := by
        rw [← (hs x hx).2]
        unfold eqn
        simp only
        rw [vf_eqv hA g (iA g hg), ← map_smul, ← map_add, iA g hg, iB g hg, iA g hg]
      have e2 := U _ hgx _ _ (hs _ hgx).1 (hs x hx).1 (hs _ hgx).2 e1
      rw [p1, p1, map_add]
      show _ + s (g x) • _ = _ + g (s x • _)
      rw [e2, vf_eqv hA g (iA g hg), map_smul]
  · by_cases hx : x = 0
    · simp only [hx, f0, hz A hom, hz B homB, mul_zero, add_zero]
    · simp only [p1]
      exact sub_eq_zero.1 (hs x hx).2

end Loc

section Main

open MvPolynomial (eval pderiv C)

variable {N : ℕ}

/-- the function of a polynomial on the Euclidean space `ℂ^N` -/
def fn (P : MvPolynomial (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)) : ℂ := eval x.ofLp P

/-- `0` is the only critical point -/
def OnlyCrit (P : MvPolynomial (Fin N) ℂ) : Prop := ∀ x, fderiv ℂ (fn P) x = 0 ↔ x = 0

theorem fn_cd (P : MvPolynomial (Fin N) ℂ) : ContDiff ℂ ω (fn P) := by
  unfold fn
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (by fun_prop)

theorem fn_fd (P : MvPolynomial (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)) : fderiv ℂ (fn P) x = 0 ↔ ∀ i, eval x.ofLp (pderiv i P) = 0 := by
  let L := EuclideanSpace.equiv (Fin N) ℂ
  have h1 : fderiv ℂ (fn P) x = fderiv ℂ (fun z : Fin N → ℂ => eval z P) (L x) ∘L (L : EuclideanSpace ℂ (Fin N) →L[ℂ] (Fin N → ℂ)) := by
    have := fderiv_comp (𝕜 := ℂ) x (g := fun z : Fin N → ℂ => eval z P) (f := L) ((MILROT.ev_smooth P).differentiable one_ne_zero _) L.differentiableAt
    rwa [L.fderiv] at this
  have h2 : ∀ y, fderiv ℂ (fn P) x y = ∑ i, y i * eval x.ofLp (pderiv i P) := fun y => by
    rw [h1]; exact (MILROT.fd_grad P (L x) (L y)).trans (Finset.sum_congr rfl fun i _ => rfl)
  constructor
  · intro h i
    have h4 := h2 (EuclideanSpace.single i 1)
    rw [h] at h4
    simpa [Pi.single_apply] using h4.symm
  · intro h
    ext y
    rw [h2]; exact Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]

theorem fn_hom {D : ℕ} {P : MvPolynomial (Fin N) ℂ} (h : P.IsHomogeneous D) (r : ℝ) (x : EuclideanSpace ℂ (Fin N)) : fn P (r • x) = (r : ℂ) ^ D * fn P x := by
  have := MILROT.ev_smul h (r : ℂ) x.ofLp
  unfold fn
  rw [← this]
  congr 2

theorem pencil {D : ℕ} (hD : 2 ≤ D) (Γ : Subgroup (EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))) [Finite Γ] {P Q : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous D) (iP : ∀ g ∈ Γ, ∀ x, fn P (g x) = fn P x) (iQ : ∀ g ∈ Γ, ∀ x, fn Q (g x) = fn Q x) (cP : OnlyCrit P) (cQ : OnlyCrit Q) :
    {z : ℂ | ¬ OnlyCrit (P + C z * (Q - P))}.Finite ∧
      ∃ φ : EuclideanSpace ℂ (Fin N) ≃ₜ EuclideanSpace ℂ (Fin N), φ 0 = 0 ∧ ContDiffOn ℝ ω φ {0}ᶜ ∧ ContDiffOn ℝ ω φ.symm {0}ᶜ ∧ (∀ g ∈ Γ, ∀ x, φ (g x) = g (φ x)) ∧
        (∀ x, fn Q (φ x) = fn P x) ∧ φ '' {x | fn P x = 1} = {x | fn Q x = 1} := by
  have cr0 : ∀ {F : MvPolynomial (Fin N) ℂ}, F.IsHomogeneous D → ∀ i, eval (0 : EuclideanSpace ℂ (Fin N)).ofLp (pderiv i F) = 0 := fun {F} hF i => by
    obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
    have h1 : (pderiv i F).IsHomogeneous (k + 1) := hF.pderiv
    have h2 := MILROT.ev_smul h1 (0 : ℂ) (0 : EuclideanSpace ℂ (Fin N)).ofLp
    rw [zero_pow (by omega), zero_mul] at h2
    rwa [show (0 : ℂ) • (0 : EuclideanSpace ℂ (Fin N)).ofLp = (0 : EuclideanSpace ℂ (Fin N)).ofLp from zero_smul ℂ _ ] at h2
  have cr : ∀ {F : MvPolynomial (Fin N) ℂ}, F.IsHomogeneous D → (OnlyCrit F ↔ N3LAST.OnlyZero (N3LAST.grad F)) := fun {F} hF => by
    constructor
    · intro h x hx
      have := (h (WithLp.toLp 2 x)).1 ((fn_fd F _).2 hx)
      exact congrArg WithLp.ofLp this
    · intro h x
      rw [fn_fd]
      exact ⟨fun h1 => (WithLp.ofLp_injective 2) (h x.ofLp h1), fun h1 => by rw [h1]; exact cr0 hF⟩
  have hR : (Q - P).IsHomogeneous D := hQ.sub hP
  have hz : ∀ z, (P + C z * (Q - P)).IsHomogeneous D := fun z => hP.add (by simpa using (MvPolynomial.isHomogeneous_C (Fin N) z).mul hR)
  have hfin : {z : ℂ | ¬ OnlyCrit (P + C z * (Q - P))}.Finite := by
    obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
    have := N3RATL.bad_fin hP hR ((cr hP).1 cP)
    refine this.subset fun z hz' h => hz' ((cr (hz z)).2 h)
  refine ⟨hfin, ?_⟩
  let F : ℂ → EuclideanSpace ℂ (Fin N) → ℂ := fun z => fn (P + C z * (Q - P))
  have hF : ∀ z x, F z x = fn P x + z * fn (Q - P) x := fun z x => by simp [F, fn]
  have iR : ∀ g ∈ (Γ : Set (EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))), ∀ x, fn (Q - P) (g x) = fn (Q - P) x := fun g hg x => by
    have e : ∀ y, fn (Q - P) y = fn Q y - fn P y := fun y => by simp [fn]
    rw [e, e, iP g hg, iQ g hg]
  have hloc : ∀ z, OnlyCrit (P + C z * (Q - P)) → ∀ᶠ z' in 𝓝 z, Rel (Γ : Set _) (F z) (F z') := fun z hz' => by
    have h1 := rel_near (Γ : Set _) (A := F z) (B := fn (Q - P)) (fn_cd _) (fn_cd _) hD (fun r x _ => fn_hom (hz z) r x) (fun r x _ => fn_hom hR r x) (fun x hx => (hz' x).1 hx)
      (fun g hg x => by rw [hF, hF, iP g hg, iR g hg]) iR
    have h2 : Filter.Tendsto (fun z' : ℂ => z' - z) (𝓝 z) (𝓝 0) := by have := (continuous_sub_right z).tendsto z; rwa [sub_self] at this
    filter_upwards [h2.eventually h1] with z' h3
    have e : (fun x => F z x + (z' - z) * fn (Q - P) x) = F z' := funext fun x => by rw [hF, hF]; ring
    rwa [e] at h3
  let S : Set ℂ := {z : ℂ | ¬ OnlyCrit (P + C z * (Q - P))}ᶜ
  have hS : IsPreconnected S := (hfin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
  have m0 : (0 : ℂ) ∈ S := fun h => h (by simpa using cP)
  have m1 : (1 : ℂ) ∈ S := fun h => h (by simpa using cQ)
  have h01 : Rel (Γ : Set _) (F 0) (F 1) := by
    let u : Set ℂ := {z | ∀ᶠ z' in 𝓝 z, Rel (Γ : Set _) (F 0) (F z')}
    let v : Set ℂ := {z | ∀ᶠ z' in 𝓝 z, ¬ Rel (Γ : Set _) (F 0) (F z')}
    have hu : IsOpen u := isOpen_iff_mem_nhds.2 fun z hz => hz.eventually_nhds
    have hv : IsOpen v := isOpen_iff_mem_nhds.2 fun z hz => hz.eventually_nhds
    have hc := isPreconnected_iff_subset_of_disjoint.1 hS u v hu hv (fun z hz => ?_) ?_
    · rcases hc with h | h
      · exact (h m1).self_of_nhds
      · exact absurd (Rel.refl _ _) (h m0).self_of_nhds
    · have h3 := hloc z (not_not.1 hz)
      by_cases h : Rel (Γ : Set _) (F 0) (F z)
      · exact Or.inl (h3.mono fun z' h' => h.trans h')
      · exact Or.inr (h3.mono fun z' h' h'' => h (h''.trans h'.symm))
    · ext z
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun _ h h' => h'.self_of_nhds h.self_of_nhds
  obtain ⟨φ, k0, k1, k2, k3, k4⟩ := h01
  have e0 : F 0 = fn P := funext fun x => by rw [hF, zero_mul, add_zero]
  have e1 : F 1 = fn Q := funext fun x => by rw [hF]; simp [fn]
  rw [e0, e1] at k4
  refine ⟨φ, k0, fun x hx => (k1 x hx).contDiffWithinAt, fun x hx => (k2 x hx).contDiffWithinAt, k3, k4, ?_⟩
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact (k4 y).trans hy
  · exact fun hx => ⟨φ.symm x, by show fn P _ = 1; rw [← k4, Homeomorph.apply_symm_apply]; exact hx, φ.apply_symm_apply x⟩

end Main

end Z2PENCIL

end
