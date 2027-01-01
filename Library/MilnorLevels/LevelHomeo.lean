/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RelNear

@[expose] public section

/-!
# The fibres of two good forms are equivariantly homeomorphic

HAND PROOF. Let `P` and `Q` be good forms of the same degree `D ≥ 2`: homogeneous, invariant under `W`, with the origin as the only critical point. In an orthonormal basis of the invariant Hermitian form, `W` and the group `μ_D` of the
`D`-th roots of unity act by a finite unitary group, and both forms are invariant under it. The theorem on pencils of such forms (`Z2PENCIL.pencil`) gives an equivariant homeomorphism `φ` with `Q ∘ φ = P`. Its restriction is an
equivariant homeomorphism of `{P = 1}` onto `{Q = 1}`.

FIDELITY. This is a support file; it states no printed result.
-/

noncomputable section

open F1 F16

open MvPolynomial (eval pderiv C X aeval)

open Module

namespace CONN

section Homeo

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}

theorem lev_homeo (hD : 2 ≤ D) {P Q : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) (hQ : MILROT.IsGood cs D Q) :
    ∃ e : hP.Lev ≃ₜ hQ.Lev, ∀ (g : MILROT.GG cs D) y, e (g • y) = g • e y := by
  classical
  have hD0 : D ≠ 0 := by omega
  haveI : NeZero D := ⟨hD0⟩
  let G := MILROT.GG cs D
  let N := finrank ℂ (MILROT.Eu G B)
  let E := EuclideanSpace ℂ (Fin N)
  let o : MILROT.Eu G B ≃ₗᵢ[ℂ] E := (stdOrthonormalBasis ℂ (MILROT.Eu G B)).repr
  let L : (B → ℂ) →ₗ[ℂ] E := o.toLinearEquiv.toLinearMap.comp MILROT.euL'
  let K : E →ₗ[ℂ] (B → ℂ) := MILROT.euL.comp o.symm.toLinearEquiv.toLinearMap
  have KL : ∀ z, K (L z) = z := fun z => o.symm_apply_apply z
  have LK : ∀ x, L (K x) = x := fun x => o.apply_symm_apply x
  let τ : G → (E ≃ₗᵢ[ℂ] E) := fun g =>
    { toFun := fun x => L (g • K x)
      map_add' := fun x y => by rw [map_add, smul_add, map_add]
      map_smul' := fun c x => by
        show L (g • K (c • x)) = c • L (g • K x)
        rw [K.map_smul, smul_comm g c, L.map_smul]
      invFun := fun x => L (g⁻¹ • K x)
      left_inv := fun x => by show L (g⁻¹ • K (L (g • K x))) = x; rw [KL, inv_smul_smul, LK]
      right_inv := fun x => by show L (g • K (L (g⁻¹ • K x))) = x; rw [KL, smul_inv_smul, LK]
      norm_map' := fun x => by
        have h1 : ‖o (g • o.symm x)‖ = ‖x‖ := by rw [o.norm_map, N3RATL.UA.nrm, o.symm.norm_map]
        exact h1 }
  have τa : ∀ g x, τ g x = L (g • K x) := fun g x => rfl
  let Γh : G →* (E ≃ₗᵢ[ℂ] E) :=
    { toFun := τ
      map_one' := LinearIsometryEquiv.ext fun x => by rw [τa, one_smul, LK]; rfl
      map_mul' := fun g h => LinearIsometryEquiv.ext fun x => by
        show τ (g * h) x = τ g (τ h x)
        rw [τa, τa, τa, KL, mul_smul] }
  let tr : MvPolynomial B ℂ → MvPolynomial (Fin N) ℂ := fun R => aeval (fun b => ∑ i, C (K (EuclideanSpace.single i 1) b) * X i) R
  have tre : ∀ R x, Z2PENCIL.fn (tr R) x = eval (K x) R := fun R x => by
    unfold Z2PENCIL.fn
    have h1 : ∀ b, K x b = ∑ i, K (EuclideanSpace.single i 1) b * x i := fun b => by
      have h2 : x = ∑ i, x i • (EuclideanSpace.single i (1 : ℂ) : E) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h2, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    show eval x.ofLp (aeval _ R) = _
    have h3 : ∀ f : B → MvPolynomial (Fin N) ℂ, eval x.ofLp (aeval f R) = eval (fun b => eval x.ofLp (f b)) R := fun f => by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p b hp => rw [map_mul, map_mul, hp, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    rw [h3]
    refine congrArg (fun y => eval y R) (funext fun b => ?_)
    rw [h1]; simp
  have trh : ∀ {R : MvPolynomial B ℂ}, R.IsHomogeneous D → (tr R).IsHomogeneous D := fun {R} hR => by
    have h := hR.aeval (fun b => ∑ i, C (K (EuclideanSpace.single i 1) b) * X i : B → MvPolynomial (Fin N) ℂ) (n := 1) fun b => by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin N) (K (EuclideanSpace.single i 1) b)).mul (MvPolynomial.isHomogeneous_X ℂ i)
    rwa [one_mul] at h
  have trc : ∀ {R : MvPolynomial B ℂ}, MILROT.IsGood cs D R → Z2PENCIL.OnlyCrit (tr R) := fun {R} hR x => by
    let Kc : E →L[ℂ] (B → ℂ) := LinearMap.toContinuousLinearMap K
    let Lc : (B → ℂ) →L[ℂ] E := LinearMap.toContinuousLinearMap L
    have h1 : Z2PENCIL.fn (tr R) = (fun z => eval z R) ∘ Kc := funext fun x => tre R x
    have h2 : fderiv ℂ (Z2PENCIL.fn (tr R)) x = (fderiv ℂ (fun z => eval z R) (K x)).comp Kc := by
      rw [h1, fderiv_comp x ((MILROT.ev_smooth R).differentiable one_ne_zero _) Kc.differentiableAt, Kc.fderiv]; rfl
    constructor
    · intro h
      have h3 : K x = 0 := by
        refine (hR.goodF hD0).crit (K x) (ContinuousLinearMap.ext fun y => ?_)
        have := DFunLike.congr_fun (h2.symm.trans h) (L y)
        have h4 : fderiv ℂ (fun z => eval z R) (K x) (K (L y)) = 0 := this
        rwa [KL] at h4
      rw [← LK x, h3, map_zero]
    · rintro rfl
      rw [h2, map_zero]
      have h3 : fderiv ℂ (fun z => eval z R) (0 : B → ℂ) = 0 := ContinuousLinearMap.ext fun y => by
        rw [MILROT.fd_grad]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h4 : (pderiv i R).IsHomogeneous (D - 1) := by
          obtain ⟨k, hk⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
          have := (hk ▸ hR.hom : R.IsHomogeneous (k + 1)).pderiv (i := i)
          rw [hk]; exact this
        have h5 := MILROT.ev_smul h4 (0 : ℂ) (0 : B → ℂ)
        rw [zero_pow (by omega), zero_mul, zero_smul] at h5
        rw [h5, mul_zero]
      rw [h3, ContinuousLinearMap.zero_comp]
  have tri : ∀ {R : MvPolynomial B ℂ}, MILROT.IsGood cs D R → ∀ g ∈ Γh.range, ∀ x, Z2PENCIL.fn (tr R) (g x) = Z2PENCIL.fn (tr R) x := by
    rintro R hR _ ⟨g, rfl⟩ x
    show Z2PENCIL.fn (tr R) (L (g • K x)) = _
    rw [tre, tre, KL]; exact hR.inv' g (K x)
  haveI : Finite Γh.range := Set.finite_range Γh |>.to_subtype
  obtain ⟨-, φ, -, -, -, φg, φQ, -⟩ := Z2PENCIL.pencil hD Γh.range (trh hP.hom) (trh hQ.hom) (tri hP) (tri hQ) (trc hP) (trc hQ)
  have Lc : Continuous L := LinearMap.continuous_of_finiteDimensional _
  have Kc : Continuous K := LinearMap.continuous_of_finiteDimensional _
  have φP : ∀ x, eval (K (φ.symm x)) P = eval (K x) Q := fun x => by rw [← tre, ← tre, ← φQ, φ.apply_symm_apply]
  refine ⟨{ toFun := fun y => ⟨K (φ (L y.1)), ?_⟩, invFun := fun y => ⟨K (φ.symm (L y.1)), ?_⟩, left_inv := fun y => Subtype.ext ?_, right_inv := fun y => Subtype.ext ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, fun g y => Subtype.ext ?_⟩
  · show eval (K (φ (L y.1))) Q = 1
    rw [← tre, φQ, tre, KL]; exact y.2
  · show eval (K (φ.symm (L y.1))) P = 1
    rw [φP, KL]; exact y.2
  · show K (φ.symm (L (K (φ (L y.1))))) = y.1
    rw [LK, φ.symm_apply_apply, KL]
  · show K (φ (L (K (φ.symm (L y.1))))) = y.1
    rw [LK, φ.apply_symm_apply, KL]
  · exact (Kc.comp (φ.continuous.comp (Lc.comp continuous_subtype_val))).subtype_mk _
  · exact (Kc.comp (φ.symm.continuous.comp (Lc.comp continuous_subtype_val))).subtype_mk _
  · show K (φ (L (g • y.1))) = g • K (φ (L y.1))
    have h1 := φg (Γh g) ⟨g, rfl⟩ (L y.1)
    have h2 : φ (L (g • K (L y.1))) = L (g • K (φ (L y.1))) := h1
    rw [KL] at h2
    rw [h2, KL]

end Homeo

end CONN

end
