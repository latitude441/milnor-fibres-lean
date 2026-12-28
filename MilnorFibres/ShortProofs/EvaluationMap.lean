/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.DimTwo
import MilnorFibres.ShortProofs.LinearModel

/-!
# Proposition A.13, second step: the evaluation map in the form of `V_ℂ`

HAND PROOF

By Lemma A.17 for `X = V` there is a homeomorphism `u` of the fan space `𝓜` onto `ℂ^n` with `u(0) = 0` that is a holomorphic coordinate of `𝓜 ∖ {0}` and carries the action `*` to the scalar multiplication (`Eval`). The coordinates of `u` are the holomorphic functions of weight one, so `u` is the evaluation.

1. For `w ∈ W` the map `u ∘ w ∘ u⁻¹` is holomorphic off `0`, since `w` acts by holomorphic maps, and it commutes with the scalar multiplication, since `w` commutes with `*`. A function that is holomorphic off `0` and of weight one is linear. So `W` acts linearly on `ℂ^n` (`lin_of`).
2. The conjugation of `𝓜` is antiholomorphic and carries `t * z` to `t̄ * z̄`. So `c = u ∘ conj ∘ u⁻¹` is antilinear by the same argument. It is an involution and commutes with `W`. Its fixed space `R` is a real form with `ℂ^n = R + iR`, and `W` acts on `R`.
3. The points of `𝓜` that the conjugation fixes are the points of `V`. So `u` gives a homeomorphism of `V` onto `R` that commutes with `W`. The linear model gives a linear isomorphism `L : V → R` that commutes with `W` and has the same image of the chamber.
4. Let `Λ : V_ℂ → ℂ^n` be the complex linear extension of `L`, and `U = Λ⁻¹ ∘ u`. Then `U` commutes with `W` and the conjugation, `U(t * z) = e^t U(z)`, `U(C) = C`, and `U` defines the same complex structure (`matched`).

FIDELITY STATEMENT

`Eval` is the part of Lemma A.17 for `X = V` that is used. `matched`: if the fan space without `0` has a complex structure for which `W` acts by holomorphic maps and the conjugation by an antiholomorphic map, and `u` is the coordinate of Lemma A.17, then there is a homeomorphism `U` of `𝓜` onto `V_ℂ` that has the same properties as `u`, commutes with `W` and the conjugation, and carries the open chamber onto the open chamber.
This is the first paragraph of the printed proof. Difference: the extension over `0` is part of the Lean statement of Lemma A.17, so it is not proved again. No theorem is cited.
-/

namespace MilnorFibres.EvaluationMap
set_option linter.all false
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5

section A
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "bf" => F16.CoxeterMatrix.geometricForm M
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **Lemma A.17 for `X = V`**: the homeomorphism `u` is a holomorphic coordinate of the fan space without `0`, all charts of the complex structure are the charts that are holomorphic in `u`, and `u` carries the action `*` to the scalar multiplication. -/
structure Eval (χ : Bicolouring cs) (m : ℕ) (ro : ℝ → (V × V) ≃ₜ (V × V)) (𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))) (u : (V × V) ≃ₜ (B → ℂ)) : Prop where
  zero : u 0 = 0
  atl : 𝒜 = At0 u
  star : ∀ t z, u (stA χ m ro t z) = Complex.exp t • u z

variable {χ : Bicolouring cs} {m : ℕ} {st : B → B}

theorem u0_tgt {u : (V × V) ≃ₜ (B → ℂ)} (h0 : u 0 = 0) : (u0 u).target = {0}ᶜ := by
  ext x
  have h1 : x ∈ (u0 u).target ↔ (u0 u).symm x ∈ (u0 u).source := ⟨fun h => (u0 u).map_target h, fun h => by
    have := (u0 u).map_source h
    rwa [show (u0 u) ((u0 u).symm x) = x from u.apply_symm_apply x] at this⟩
  rw [h1, u0_src]
  show ¬ (u.symm x = 0) ↔ ¬ (x = 0)
  rw [← u.injective.eq_iff, Homeomorph.apply_symm_apply, h0]

/-- a map that is holomorphic for the structure is holomorphic in the coordinate `u` -/
theorem coord_diff {u : (V × V) ≃ₜ (B → ℂ)} (h0 : u 0 = 0) {f : V × V → V × V} (hf : ∀ z, f z = 0 → z = 0) {g : (B → ℂ) → (B → ℂ)}
    (h : ContDiffOn ℂ 1 (fun x => g (u (f (u.symm x)))) ((u0 u).target ∩ (u0 u).symm ⁻¹' (f ⁻¹' (u0 u).source))) : ContDiffOn ℂ 1 (fun x => g (u (f (u.symm x)))) {0}ᶜ := by
  refine h.mono fun x hx => ⟨by rw [u0_tgt h0]; exact hx, ?_⟩
  show f (u.symm x) ∈ (u0 u).source
  rw [u0_src]
  intro h1
  have h2 := hf _ h1
  rw [← u.injective.eq_iff, Homeomorph.apply_symm_apply, h0] at h2
  exact hx h2

/-- a map that is holomorphic off `0` and of weight one is linear -/
theorem lin_of {f : (B → ℂ) → (B → ℂ)} (h0 : f 0 = 0) (hd : ContDiffOn ℂ 1 f {0}ᶜ) (hw : ∀ (t : ℂ) x, f (Complex.exp t • x) = Complex.exp t • f x) : ∃ T : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ x, f x = T x := by
  have h1 : ∀ i, ∃ ℓ : (B → ℂ) →ₗ[ℂ] ℂ, ∀ x, f x i = ℓ x := fun i => wt_one (F := fun x => f x i) (by rw [h0]; rfl)
    (fun x hx => (differentiableWithinAt_pi.1 (hd.differentiableOn one_ne_zero x hx)) i) fun t x _ => by rw [hw]; rfl
  choose ℓ hℓ using h1
  exact ⟨LinearMap.pi ℓ, fun x => funext fun i => hℓ i x⟩

theorem wL_smul (w : W) (r : ℝ) (z : V × V) : FUSSRAY.wL cs w (r • z) = r • FUSSRAY.wL cs w z := map_smul _ _ _

theorem at0_trans {u : (V × V) ≃ₜ (B → ℂ)} (ℓ : (B → ℂ) ≃L[ℂ] (B → ℂ)) : At0 (u.trans ℓ.toHomeomorph) = At0 u := by
  have key : ∀ (u : (V × V) ≃ₜ (B → ℂ)) (ℓ : (B → ℂ) ≃L[ℂ] (B → ℂ)), At0 u ⊆ At0 (u.trans ℓ.toHomeomorph) := fun u ℓ c hc => by
    refine ⟨hc.1, ?_, ?_⟩
    · exact hc.2.1.comp (g := fun x => c (u.symm x)) (f := fun x => ℓ.symm x) ℓ.symm.contDiff.contDiffOn fun x hx => hx
    · exact ℓ.contDiff.comp_contDiffOn hc.2.2
  refine Set.Subset.antisymm (fun c hc => ?_) (key u ℓ)
  have h := key _ ℓ.symm hc
  have e : (u.trans ℓ.toHomeomorph).trans ℓ.symm.toHomeomorph = u := by ext x; simp
  rwa [e] at h

theorem exp_cj {ro : ℝ → (V × V) ≃ₜ (V × V)} (t : ℂ) (hR : IsRot cs χ st m ro) (z : V × V) : cjL B (stA χ m ro t z) = stA χ m ro ((starRingEnd ℂ) t) (cjL B z) := by
  have cc : ∀ z : V × V, cjL B (cjL B z) = z := fun z => by unfold cjL; ext <;> simp
  unfold stA
  have h := hR.conj (ka χ m * t.im) (cjL B (Real.exp (ka χ m * t.re) • z))
  rw [cc] at h
  rw [h, map_smul]
  simp

theorem st_W {ro : ℝ → (V × V) ≃ₜ (V × V)} (hR : IsRot cs χ st m ro) (t : ℂ) (w : W) (z : V × V) : FUSSRAY.wL cs w (stA χ m ro t z) = stA χ m ro t (FUSSRAY.wL cs w z) := by
  unfold stA; rw [← hR.grp, wL_smul]

theorem symm_star {ro : ℝ → (V × V) ≃ₜ (V × V)} {𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))} {u : (V × V) ≃ₜ (B → ℂ)} (E : Eval χ m ro 𝒜 u) (t : ℂ) (x : B → ℂ) : u.symm (Complex.exp t • x) = stA χ m ro t (u.symm x) := by
  apply u.injective; rw [Homeomorph.apply_symm_apply, E.star, Homeomorph.apply_symm_apply]

/-- **THE COORDINATE `Ψ` IN THE FORM OF `V_ℂ`.** The coordinate of Lemma A.17 can be changed by a linear map such that it commutes with `W` and with the complex conjugation and carries the open chamber to the open chamber. -/
theorem matched {ro : ℝ → (V × V) ≃ₜ (V × V)} {𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))} {u : (V × V) ≃ₜ (B → ℂ)} (hR : IsRot cs χ st m ro) (E : Eval χ m ro 𝒜 u) (hW : ∀ w, Hol 𝒜 (FUSSRAY.wL cs w)) (hC : AHol 𝒜 (cjL B)) :
    ∃ U : (V × V) ≃ₜ (B → ℂ), Eval χ m ro 𝒜 U ∧ (∀ w z, U (FUSSRAY.wL cs w z) = LINEZ.gC cs w (U z)) ∧ (∀ z, U (cjL B z) = CLBOUND.CJ B (U z)) ∧
      ∀ z : V × V, (z.2 = 0 ∧ ∀ j, 0 < bf (simpleRoot j) z.1) ↔ ∃ v : V, (∀ j, 0 < bf (simpleRoot j) v) ∧ U z = cv v := by
  classical
  have hu0 : u0 u ∈ 𝒜 := E.atl ▸ u0_mem u
  have s0 : u.symm 0 = 0 := by apply u.injective; rw [Homeomorph.apply_symm_apply, E.zero]
  -- `W` acts by linear maps
  have hT : ∀ w : W, ∃ T : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ x, u (FUSSRAY.wL cs w (u.symm x)) = T x := fun w => by
    refine lin_of (by rw [s0, map_zero, E.zero]) (coord_diff (g := id) E.zero (f := FUSSRAY.wL cs w) (fun z h => ?_) (hW w _ hu0 _ hu0)) fun t x => ?_
    · have h1 : (F16.CoxeterSystem.geometricRepresentation cs w z.1, F16.CoxeterSystem.geometricRepresentation cs w z.2) = ((0 : V), (0 : V)) := h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      exact Prod.ext (F16.Glue.geometricRepresentation_apply_injective cs w (h2.trans (map_zero _).symm)) (F16.Glue.geometricRepresentation_apply_injective cs w (h3.trans (map_zero _).symm))
    · rw [symm_star E, st_W hR, E.star]
  choose T hT using hT
  have hTu : ∀ w z, u (FUSSRAY.wL cs w z) = T w (u z) := fun w z => by rw [← hT, Homeomorph.symm_apply_apply]
  -- the conjugation is antilinear
  obtain ⟨K, hK⟩ : ∃ K : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ x, CLBOUND.CJ B (u (cjL B (u.symm x))) = K x := by
    refine lin_of (by rw [s0, map_zero, E.zero, map_zero]) (coord_diff (g := fun x => CLBOUND.CJ B x) E.zero (f := cjL B) (fun z h => ?_) (hC _ hu0 _ hu0)) fun t x => ?_
    · have h1 : (z.1, -z.2) = ((0 : V), (0 : V)) := h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      exact Prod.ext h2 (neg_eq_zero.1 h3)
    · rw [symm_star E, exp_cj t hR, E.star, CLBOUND.CJ_smul, ← Complex.exp_conj, Complex.conj_conj]
  let c : (B → ℂ) →ₗ[ℝ] (B → ℂ) := (CLBOUND.CJ B).toLinearMap ∘ₗ K.restrictScalars ℝ
  have hc : ∀ x, c x = u (cjL B (u.symm x)) := fun x => by show CLBOUND.CJ B (K x) = _; rw [← hK, CLBOUND.CJ_CJ]
  have hcu : ∀ z, c (u z) = u (cjL B z) := fun z => by rw [hc, Homeomorph.symm_apply_apply]
  have cc : ∀ z : V × V, cjL B (cjL B z) = z := fun z => by unfold cjL; ext <;> simp
  have c2 : ∀ x, c (c x) = x := fun x => by rw [hc, hc, Homeomorph.symm_apply_apply, cc, Homeomorph.apply_symm_apply]
  have cI : ∀ (a : ℂ) x, c (a • x) = (starRingEnd ℂ) a • c x := fun a x => by
    show CLBOUND.CJ B (K (a • x)) = _ • CLBOUND.CJ B (K x); rw [map_smul, CLBOUND.CJ_smul]
  have cT : ∀ w x, c (T w x) = T w (c x) := fun w x => by
    obtain ⟨z, rfl⟩ := u.surjective x
    rw [← hTu, hcu, hcu, ← hTu]
    congr 1
    exact Prod.ext rfl (map_neg (F16.CoxeterSystem.geometricRepresentation cs w) z.2).symm
  -- the real form
  let RF : Submodule ℝ (B → ℂ) := LinearMap.ker (c - LinearMap.id)
  have mRF : ∀ x, x ∈ RF ↔ c x = x := fun x => by simp [RF, sub_eq_zero]
  let J : (RF × RF) →ₗ[ℝ] (B → ℂ) := RF.subtype.coprod ((LinearMap.lsmul ℂ (B → ℂ) Complex.I).restrictScalars ℝ ∘ₗ RF.subtype)
  have hJ : ∀ p : RF × RF, J p = p.1.1 + Complex.I • p.2.1 := fun p => rfl
  have Ji : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    rw [hJ] at h
    have h1 := congrArg c h
    rw [map_add, cI, (mRF _).1 a.2, (mRF _).1 b.2, map_zero, Complex.conj_I] at h1
    simp only at h h1
    have h2 : (2 : ℂ) • a.1 = 0 := by
      have : (2 : ℂ) • a.1 = (a.1 + Complex.I • b.1) + (a.1 + -Complex.I • b.1) := by module
      rw [this, h, h1, add_zero]
    have h3 : (2 * Complex.I) • b.1 = 0 := by
      have : (2 * Complex.I) • b.1 = (a.1 + Complex.I • b.1) - (a.1 + -Complex.I • b.1) := by module
      rw [this, h, h1, sub_zero]
    exact Prod.ext (Subtype.ext ((smul_eq_zero.1 h2).resolve_left two_ne_zero)) (Subtype.ext ((smul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)))
  have Js : Function.Surjective J := fun x => by
    refine ⟨⟨⟨(1 / 2 : ℂ) • (x + c x), (mRF _).2 ?_⟩, ⟨(-(Complex.I) / 2 : ℂ) • (x - c x), (mRF _).2 ?_⟩⟩, ?_⟩
    · rw [cI, map_add, c2, add_comm (c x)]; congr 1; rw [map_div₀, map_one, Complex.conj_ofNat]
    · rw [cI, map_sub, c2]; simp only [map_div₀, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofNat]; module
    · rw [hJ]
      show (1 / 2 : ℂ) • (x + c x) + Complex.I • (-(Complex.I) / 2 : ℂ) • (x - c x) = x
      rw [smul_smul, show Complex.I * (-(Complex.I) / 2) = 1 / 2 by rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
      module
  have hd : Module.finrank ℝ RF = Fintype.card B := by
    have h1 := (LinearEquiv.ofBijective J ⟨Ji, Js⟩).finrank_eq
    have h2 : Module.finrank ℝ (RF × RF) = Module.finrank ℝ RF + Module.finrank ℝ RF := Module.finrank_prod
    have h3 : Module.finrank ℝ (B → ℂ) = 2 * Fintype.card B := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (B → ℂ), Complex.finrank_real_complex]; simp
    omega
  -- the action on the real form
  have TRF : ∀ w x, x ∈ RF → T w x ∈ RF := fun w x hx => (mRF _).2 (by rw [cT, (mRF x).1 hx])
  let TR : W → RF →ₗ[ℝ] RF := fun w => ((T w).restrictScalars ℝ).restrict (TRF w)
  have hTR : ∀ w x, ((TR w x : RF) : B → ℂ) = T w x := fun w x => rfl
  -- the homeomorphism of the real parts
  let i₁ : (B → ℝ) → VC cs := fun x => ((x, 0) : (B → ℝ) × (B → ℝ))
  have i₁c : Continuous i₁ := (continuous_id.prodMk continuous_const : Continuous fun x : B → ℝ => ((x, 0) : (B → ℝ) × (B → ℝ)))
  let p₁ : VC cs → (B → ℝ) := fun e => (e : (B → ℝ) × (B → ℝ)).1
  have p₁c : Continuous p₁ := (continuous_fst : Continuous fun e : (B → ℝ) × (B → ℝ) => e.1)
  have fixz : ∀ z : V × V, cjL B z = z ↔ z.2 = 0 := fun z => by
    constructor
    · intro h; have h1 : -z.2 = z.2 := congrArg Prod.snd h
      exact self_eq_neg.1 h1.symm
    · intro h; exact Prod.ext rfl (show -z.2 = z.2 by rw [h, neg_zero])
  have uRF : ∀ z : V × V, u z ∈ RF ↔ z.2 = 0 := fun z => by rw [mRF, hcu, u.injective.eq_iff, fixz]
  let F : (B → ℝ) ≃ₜ RF :=
    { toFun := fun x => ⟨u ((tv cs).symm (i₁ x)), (uRF _).2 (by ext i; rfl)⟩
      invFun := fun y => p₁ (tv cs (u.symm y.1))
      left_inv := fun x => by show p₁ (tv cs (u.symm (u ((tv cs).symm (i₁ x))))) = x; rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
      right_inv := fun y => by
        refine Subtype.ext ?_
        show u ((tv cs).symm (i₁ (p₁ (tv cs (u.symm y.1))))) = y.1
        have h1 : (u.symm y.1).2 = 0 := (uRF _).1 (by rw [Homeomorph.apply_symm_apply]; exact y.2)
        have h2 : i₁ (p₁ (tv cs (u.symm y.1))) = tv cs (u.symm y.1) := by
          refine Prod.ext rfl ?_
          show (0 : B → ℝ) = ⇑(u.symm y.1).2
          rw [h1]; rfl
        rw [h2, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
      continuous_toFun := (u.continuous.comp ((tv cs).symm.continuous.comp i₁c)).subtype_mk _
      continuous_invFun := p₁c.comp ((tv cs).continuous.comp (u.symm.continuous.comp continuous_subtype_val)) }
  have hFv : ∀ v : V, ((F ⇑v : RF) : B → ℂ) = u (v, 0) := fun v => by
    show u ((tv cs).symm (i₁ ⇑v)) = _
    refine congrArg u ?_
    refine Prod.ext (Finsupp.ext fun i => rfl) (Finsupp.ext fun i => rfl)
  obtain ⟨L, L1, L2⟩ := LinearModel.linear_model cs hd TR
    (fun g h x => Subtype.ext (by
      rw [hTR, hTR, hTR]
      obtain ⟨z, hz⟩ := u.surjective x.1
      rw [← hz, ← hTu, ← hTu, ← hTu]
      congr 1
      exact Prod.ext (F16.Glue.geometricRepresentation_mul_apply cs g h _) (F16.Glue.geometricRepresentation_mul_apply cs g h _)))
    (fun x => Subtype.ext (by
      rw [hTR]
      obtain ⟨z, hz⟩ := u.surjective x.1
      rw [← hz, ← hTu]
      congr 1
      exact Prod.ext (F16.Glue.geometricRepresentation_one_apply cs _) (F16.Glue.geometricRepresentation_one_apply cs _))) F
    (fun g v => Subtype.ext (by
      rw [hTR, hFv, hFv, ← hTu]
      congr 1
      exact Prod.ext rfl (map_zero (F16.CoxeterSystem.geometricRepresentation cs g)).symm))
  -- its complexification
  let Λ : (B → ℂ) →ₗ[ℂ] (B → ℂ) := ∑ i, (LinearMap.proj i : (B → ℂ) →ₗ[ℂ] ℂ).smulRight ((L (simpleRoot i) : RF) : B → ℂ)
  have hΛ : ∀ x, Λ x = ∑ i, x i • ((L (simpleRoot i) : RF) : B → ℂ) := fun x => by simp [Λ, LinearMap.sum_apply]
  have Λcv : ∀ v : V, Λ (cv v) = ((L v : RF) : B → ℂ) := fun v => by
    rw [hΛ]
    conv_rhs => rw [LINEZ.sum_simple v]
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Submodule.coe_smul]
    funext k; simp [cv]
  have bas : ∀ x : B → ℂ, x = ∑ i, x i • cv (simpleRoot i) := fun x => by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hj => by simp [cv, simpleRoot, Finsupp.single_apply, hj]) (fun h => absurd (Finset.mem_univ k) h)]
    simp [cv, simpleRoot]
  have ΛT : ∀ w x, Λ (LINEZ.gC cs w x) = T w (Λ x) := fun w x => by
    rw [bas x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LINEZ.gC_cv, Λcv, Λcv, L1, hTR]
  have Λc : ∀ x, Λ (CLBOUND.CJ B x) = c (Λ x) := fun x => by
    rw [hΛ, hΛ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cI, (mRF _).1 (L (simpleRoot i)).2]; rfl
  have Λs : Function.Surjective Λ := fun y => by
    obtain ⟨p, rfl⟩ := Js y
    refine ⟨cv (L.symm p.1) + Complex.I • cv (L.symm p.2), ?_⟩
    rw [map_add, map_smul, Λcv, Λcv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hJ]
  have Λi : Function.Injective Λ := LinearMap.injective_iff_surjective.2 Λs
  let ℓ : (B → ℂ) ≃L[ℂ] (B → ℂ) := (LinearEquiv.ofBijective Λ ⟨Λi, Λs⟩).toContinuousLinearEquiv
  have hℓ : ∀ x, ℓ x = Λ x := fun x => rfl
  let U : (V × V) ≃ₜ (B → ℂ) := u.trans ℓ.symm.toHomeomorph
  have hU : ∀ z, Λ (U z) = u z := fun z => by rw [← hℓ]; exact ℓ.apply_symm_apply _
  refine ⟨U, ⟨Λi (by rw [hU, E.zero, map_zero]), by rw [E.atl]; exact (at0_trans _).symm, fun t z => Λi (by rw [hU, E.star, map_smul, hU])⟩, fun w z => Λi (by rw [hU, ΛT, hU, hTu]), fun z => Λi (by rw [hU, Λc, hU, hcu]), fun z => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨v, h1, h2⟩ => ?_⟩⟩
  · obtain ⟨v, hv⟩ := L.surjective (F ⇑z.1)
    refine ⟨v, (L2 v z.1 hv.symm).2 h2, Λi ?_⟩
    rw [hU, Λcv, hv, hFv]
    congr 1; exact Prod.ext rfl h1
  · have h3 : u z = ((L v : RF) : B → ℂ) := by rw [← hU, h2, Λcv]
    have h4 : z.2 = 0 := (uRF z).1 (by rw [h3]; exact (L v).2)
    refine ⟨h4, (L2 v z.1 (Subtype.ext ?_)).1 h1⟩
    rw [hFv, ← h3]; congr 1; exact Prod.ext rfl h4.symm
end A
end MilnorFibres.EvaluationMap

#print axioms MilnorFibres.EvaluationMap.matched
