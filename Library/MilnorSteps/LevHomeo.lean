/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RelNear

@[expose] public section

/-!
# Two good forms have equivariantly homeomorphic level sets

HAND PROOF. Let `P` and `Q` be good forms of the same degree `D ≥ 2` for `G = W × μ_D`. Choose an inner product on `ℂ^B` that `G` keeps, and an orthonormal basis. In these coordinates `G` acts by a finite group of unitary maps, and `P`, `Q` are homogeneous polynomials that this group keeps and that have 0 as the only critical point. The lemma on pencils (`pencil`) gives a homeomorphism `φ` of the space that commutes with the group and has
`Q(φ(x)) = P(x)`. So `φ` maps the level set `P = 1` onto the level set `Q = 1`; its inverse gives the inverse map.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

noncomputable section

open N3REC MILROT Topology Z2PENCIL

open MvPolynomial (eval pderiv)

open scoped ContDiff

namespace PLF5

open F1 F16 F18

section LH

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a unitary map of the invariant inner product -/
def uni (G B : Type) [Group G] [Finite G] [Fintype B] [DistribMulAction G (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)] (g : G) : Eu G B ≃ₗᵢ[ℂ] Eu G B where
  toLinearEquiv := DistribMulAction.toLinearEquiv ℂ (Eu G B) g
  norm_map' x := N3RATL.UA.nrm g x

theorem lev_homeo {D : ℕ} (hD : 2 ≤ D) {P Q : MvPolynomial B ℂ} (hP : IsGood cs D P) (hQ : IsGood cs D Q) :
    ∃ e : hP.Lev ≃ₜ hQ.Lev, ∀ (g : GG cs D) x, e (g • x) = g • e x := by
  have hD0 : D ≠ 0 := by omega
  haveI : NeZero D := ⟨hD0⟩
  let G := GG cs D
  let L : Eu G B ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ (Eu G B))) := (stdOrthonormalBasis ℂ (Eu G B)).repr
  have pol : ∀ {R : MvPolynomial B ℂ}, IsGood cs D R → ∃ R' : MvPolynomial (Fin (Module.finrank ℂ (Eu G B))) ℂ, R'.IsHomogeneous D ∧ (∀ x : Eu G B, fn R' (L x) = evE G R x) ∧ OnlyCrit R' := fun {R} hR => by
    obtain ⟨p, hp, ep⟩ := polF (G := G) hR.hom
    let T : (Fin (Module.finrank ℂ (Eu G B)) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ (Eu G B)) → ℂ) :=
      (N3RATL.crd (Eu G B)).toLinearMap ∘ₗ L.symm.toLinearEquiv.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ (Eu G B)) → ℂ)).symm.toLinearMap
    have e1 : ∀ x : Eu G B, fn (N3LAST.lsub (LinearMap.toMatrix' T) p) (L x) = evE G R x := fun x => by
      show eval (L x).ofLp (N3LAST.lsub (LinearMap.toMatrix' T) p) = _
      rw [N3LAST.eval_lsub, LinearMap.toMatrix'_mulVec, ep]
      refine congrArg (fun y => eval y p) ?_
      show N3RATL.crd (Eu G B) (L.symm (WithLp.toLp 2 (L x).ofLp)) = _
      rw [WithLp.toLp_ofLp, L.symm_apply_apply]
    have h1 := N3LAST.lsub_homog (LinearMap.toMatrix' T) hp
    refine ⟨_, h1, e1, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · by_contra h0
      have h2 : L.symm x ≠ 0 := fun h => h0 (by rw [← L.apply_symm_apply x, h, map_zero])
      refine fdE (hR.goodF hD0) (L.symm x) h2 ?_
      have e2 : evE G R = fn (N3LAST.lsub (LinearMap.toMatrix' T) p) ∘ L := funext fun x => (e1 x).symm
      rw [e2, fderiv_comp _ ((fn_cd _).differentiable (by simp) _) L.differentiableAt, L.apply_symm_apply, hx, ContinuousLinearMap.zero_comp]
    · rintro rfl
      rw [fn_fd]
      intro i
      obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
      have h3 : (pderiv i (N3LAST.lsub (LinearMap.toMatrix' T) p)).IsHomogeneous (k + 1) := h1.pderiv
      have h4 := ev_smul h3 (0 : ℂ) (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ (Eu G B)))).ofLp
      rw [zero_pow (by omega), zero_mul] at h4
      rwa [show (0 : ℂ) • (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ (Eu G B)))).ofLp = (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ (Eu G B)))).ofLp from zero_smul ℂ _] at h4
  obtain ⟨P', p1, p2, p3⟩ := pol hP
  obtain ⟨Q', q1, q2, q3⟩ := pol hQ
  let ρ : G →* (EuclideanSpace ℂ (Fin (Module.finrank ℂ (Eu G B))) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ (Eu G B)))) :=
    { toFun := fun g => L.symm.trans ((uni G B g).trans L)
      map_one' := by
        ext1 x
        show L ((1 : G) • L.symm x) = x
        rw [one_smul, L.apply_symm_apply]
      map_mul' := fun g h => by
        ext1 x
        show L ((g * h) • L.symm x) = L (g • L.symm (L (h • L.symm x)))
        rw [L.symm_apply_apply, mul_smul] }
  have ρL : ∀ g (x : Eu G B), ρ g (L x) = L (g • x) := fun g x => by
    show L (g • L.symm (L x)) = _
    rw [L.symm_apply_apply]
  have inv : ∀ {R : MvPolynomial B ℂ} {R' : MvPolynomial (Fin (Module.finrank ℂ (Eu G B))) ℂ}, IsGood cs D R → (∀ x : Eu G B, fn R' (L x) = evE G R x) → ∀ g ∈ ρ.range, ∀ x, fn R' (g x) = fn R' x := by
    rintro R R' hR h _ ⟨g, rfl⟩ x
    obtain ⟨y, rfl⟩ := L.surjective x
    rw [ρL, h, h]
    exact hR.inv' g y
  haveI : Finite ρ.range := Set.finite_range ρ
  obtain ⟨-, φ, -, -, -, k3, k4, -⟩ := pencil hD ρ.range p1 q1 (inv hP p2) (inv hQ q2) p3 q3
  have c1 : Continuous fun x : B → ℂ => L (euL' (G := G) x) := L.continuous.comp euL'_c
  have c2 : Continuous fun y : EuclideanSpace ℂ (Fin (Module.finrank ℂ (Eu G B))) => euL (G := G) (B := B) (L.symm y) := euL_c.comp L.symm.continuous
  have a1 : ∀ y, eval (euL (G := G) (B := B) (L.symm y)) Q = fn Q' y := fun y => by
    rw [← L.apply_symm_apply y, q2, L.symm_apply_apply]; rfl
  have a2 : ∀ y, eval (euL (G := G) (B := B) (L.symm y)) P = fn P' y := fun y => by
    rw [← L.apply_symm_apply y, p2, L.symm_apply_apply]; rfl
  have m1 : ∀ x : hP.Lev, euL (G := G) (B := B) (L.symm (φ (L (euL' (G := G) x.1)))) ∈ hQ.Lev := fun x => by
    show eval _ Q = 1
    rw [a1, k4, p2]; exact x.2
  have m2 : ∀ x : hQ.Lev, euL (G := G) (B := B) (L.symm (φ.symm (L (euL' (G := G) x.1)))) ∈ hP.Lev := fun x => by
    show eval _ P = 1
    rw [a2, ← k4, φ.apply_symm_apply, q2]; exact x.2
  let e : hP.Lev ≃ₜ hQ.Lev :=
    { toFun := fun x => ⟨euL (G := G) (L.symm (φ (L (euL' (G := G) x.1)))), m1 x⟩
      invFun := fun x => ⟨euL (G := G) (L.symm (φ.symm (L (euL' (G := G) x.1)))), m2 x⟩
      left_inv := fun x => Subtype.ext (by
        show L.symm (φ.symm (L (L.symm (φ (L (euL' (G := G) x.1)))))) = euL' (G := G) x.1
        rw [L.apply_symm_apply, φ.symm_apply_apply, L.symm_apply_apply])
      right_inv := fun x => Subtype.ext (by
        show L.symm (φ (L (L.symm (φ.symm (L (euL' (G := G) x.1)))))) = euL' (G := G) x.1
        rw [L.apply_symm_apply, φ.apply_symm_apply, L.symm_apply_apply])
      continuous_toFun := (c2.comp (φ.continuous.comp (c1.comp continuous_subtype_val))).subtype_mk m1
      continuous_invFun := (c2.comp (φ.symm.continuous.comp (c1.comp continuous_subtype_val))).subtype_mk m2 }
  refine ⟨e, fun g x => Subtype.ext ?_⟩
  show L.symm (φ (L (g • euL' (G := G) x.1))) = g • L.symm (φ (L (euL' (G := G) x.1)))
  rw [← ρL, k3 _ ⟨g, rfl⟩]
  obtain ⟨y, hy⟩ := L.surjective (φ (L (euL' (G := G) x.1)))
  rw [← hy, ρL, L.symm_apply_apply, L.symm_apply_apply]

end LH

end PLF5

end
