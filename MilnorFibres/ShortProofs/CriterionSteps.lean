/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.StrongRetraction
public import Library.MilnorSteps.RelNear

@[expose] public section

/-!
# Theorem 4.1, first steps

HAND PROOF. Let `D = m h + 2` and `κ = D/2`. The homeomorphism `Ψ⁻¹` is the one of the holomorphic
form of the period map; the period cone `K` is the preimage of the first copy of the cone.

(1) `lev_homeo`: write the two good forms in orthonormal coordinates of the space. They are
homogeneous of degree `D`, have a critical point only at `0`, and are invariant under the finite
group `G` of unitary maps. The theorem on pencils of such forms gives a homeomorphism of the space
that commutes with `G` and carries one form to the other. It restricts to the level sets at `1`.

(2) `scale`: `Ψ⁻¹(e^t z) = e^(κ t) Ψ⁻¹(z)`. On the regular set this is the homogeneity of the period
map. This set is dense and both sides are continuous, so the formula is true everywhere.

(3) `radial`: for `x ∈ K` and `|β| < π/D` the projection of `e^(iβ) x` is `cos(κβ)^(1/κ) x`. For `β
≥ 0` the image of the rotation arc is `cos(κβ) a + sin(κβ) ζ a`, where `a` is the image of `x` and
`ζ` the rotation step. Write `a` as a sum over the vertices of a face: the first sum is over the
first copy and the second sum over the second copy, so the first part is `cos(κβ) a` (`rt_one`). For
`β < 0` start the arc at `y = e^(-2πi/D) x`, which is in `K`, and take the second arc from `y`:
there the first part is `sin(κ(β + π/D)) ζ² a_y = cos(κβ) a` (`rt_two`). By (2) the factor `cos(κβ)`
on the image is the factor `cos(κβ)^(1/κ)` on `x`.

(4) `jmap`: send a point of the complex with the weights `x_v` to the `Ψ` image of `∑ x_v r_v`,
where `r_v` is the ray of `v`. This is continuous and commutes with `G`. The representation of a
point of the cone by weights on one face is unique. So two points with images on one ray have
proportional weights, and equal weights because the sums are `1`. Each point of the cone minus the
origin is a positive multiple of an image: divide its weights by their sum and use (2).

FIDELITY. This is a support file with the first steps of the proof of Theorem 4.1. It does not state
the theorem; Step (1) is Lemma 2.6 for the action of `G`.

Theorem 4.1, first steps: the projection on the period cone and the equivalence of the cone with a fibre.
-/
noncomputable section
namespace MilnorFibres.Criterion
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open ODDPLAN (IsPkg IsSt)
open N3REC HXP3T95HT MILROT MilnorFibres.StrongRetraction
open MvPolynomial (eval pderiv)
open Topology

section Pen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- **Lemma 2.6 for the action of `G`**: the levels of two good forms of one degree are `G`-homeomorphic -/
theorem lev_homeo {D : ℕ} (hD : 2 ≤ D) {P Q : MvPolynomial B ℂ} (hP : IsGood cs D P) (hQ : IsGood cs D Q) : ∃ e : hP.Lev ≃ₜ hQ.Lev, ∀ (g : GG cs D) x, e (g • x) = g • e x := by
  haveI : NeZero D := ⟨by omega⟩
  let E := Eu (GG cs D) B
  let ι : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) := (stdOrthonormalBasis ℂ E).repr
  -- a form in orthonormal coordinates
  have key : ∀ {P : MvPolynomial B ℂ}, IsGood cs D P → ∃ p : MvPolynomial (Fin (Module.finrank ℂ E)) ℂ, p.IsHomogeneous D ∧ Z2PENCIL.OnlyCrit p ∧ ∀ y, Z2PENCIL.fn p y = evE (GG cs D) P (ι.symm y) := fun {P} hP => by
    obtain ⟨p, hp, ep⟩ := polF (G := GG cs D) hP.hom
    let K : (Fin (Module.finrank ℂ E) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (N3RATL.crd E).toLinearMap ∘ₗ ι.symm.toLinearEquiv.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ E) → ℂ)).symm.toLinearMap
    obtain ⟨p', h1, h2⟩ : ∃ p' : MvPolynomial (Fin (Module.finrank ℂ E)) ℂ, p'.IsHomogeneous D ∧ ∀ z, eval z p' = eval (K z) p := by
      refine ⟨N3LAST.lsub (LinearMap.toMatrix' K) p, N3LAST.lsub_homog _ hp, fun z => ?_⟩
      rw [N3LAST.eval_lsub, LinearMap.toMatrix'_mulVec]
    have h3 : ∀ y, Z2PENCIL.fn p' y = evE (GG cs D) P (ι.symm y) := fun y => by unfold Z2PENCIL.fn; rw [h2, ep]; rfl
    refine ⟨p', h1, fun y => ⟨fun h => ?_, fun h => ?_⟩, h3⟩
    · by_contra hy
      have h4 : evE (GG cs D) P = Z2PENCIL.fn p' ∘ ι.toContinuousLinearEquiv := funext fun x => by
        rw [Function.comp_apply, h3]; exact congrArg _ (ι.symm_apply_apply x).symm
      refine fdE (hP.goodF (by omega)) (ι.symm y) (fun h0 => hy (by rw [← ι.apply_symm_apply y, h0, map_zero])) ?_
      rw [h4, fderiv_comp (ι.symm y) (((Z2PENCIL.fn_cd p').differentiable (by simp)) _) ι.toContinuousLinearEquiv.differentiableAt]
      have : ι.toContinuousLinearEquiv (ι.symm y) = y := ι.apply_symm_apply y
      rw [this, h, ContinuousLinearMap.zero_comp]
    · subst h
      refine (Z2PENCIL.fn_fd p' 0).2 fun i => ?_
      obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
      have k1 : (pderiv i p').IsHomogeneous (k + 1) := h1.pderiv
      have k2 := MILROT.ev_smul k1 (0 : ℂ) (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ E))).ofLp
      rw [zero_pow (by omega), zero_mul] at k2
      rwa [show (0 : ℂ) • (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ E))).ofLp = (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ E))).ofLp from zero_smul ℂ _] at k2
  obtain ⟨p, p1, p2, p3⟩ := key hP
  obtain ⟨q, q1, q2, q3⟩ := key hQ
  -- the group as unitary maps
  let act : GG cs D →* (E ≃ₗᵢ[ℂ] E) :=
    { toFun := fun g => { toFun := fun x => g • x, invFun := fun x => g⁻¹ • x, map_add' := smul_add g, map_smul' := fun c x => N3RATL.UA.comm g c x, left_inv := inv_smul_smul g, right_inv := smul_inv_smul g, norm_map' := fun x => N3RATL.UA.nrm g x }
      map_one' := LinearIsometryEquiv.ext fun x => by change (1 : GG cs D) • x = x; exact one_smul _ x
      map_mul' := fun g h => LinearIsometryEquiv.ext fun x => mul_smul g h x }
  let act' : GG cs D →* (EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E))) :=
    { toFun := fun g => ι.symm.trans ((act g).trans ι)
      map_one' := LinearIsometryEquiv.ext fun x => by change ι (act 1 (ι.symm x)) = x; rw [map_one]; exact ι.apply_symm_apply x
      map_mul' := fun g h => LinearIsometryEquiv.ext fun x => by
        change ι (act (g * h) (ι.symm x)) = ι (act g (ι.symm (ι (act h (ι.symm x)))))
        rw [map_mul, ι.symm_apply_apply]; rfl }
  have ha : ∀ g x, ι.symm (act' g x) = g • ι.symm x := fun g x => ι.symm_apply_apply _
  have inv : ∀ {P : MvPolynomial B ℂ} (hP : IsGood cs D P) (g : GG cs D) (x : E), evE (GG cs D) P (g • x) = evE (GG cs D) P x := fun hP g x => hP.inv' g x
  haveI : Finite act'.range := Finite.of_surjective act'.rangeRestrict act'.rangeRestrict_surjective
  obtain ⟨-, φ, -, -, -, f3, f4, -⟩ := Z2PENCIL.pencil hD act'.range p1 q1 (by rintro _ ⟨g, rfl⟩ x; rw [p3, p3, ha, inv hP]) (by rintro _ ⟨g, rfl⟩ x; rw [q3, q3, ha, inv hQ]) p2 q2
  let u : E ≃ₜ E := ι.toHomeomorph.trans (φ.trans ι.symm.toHomeomorph)
  have hu : ∀ x, evE (GG cs D) Q (u x) = evE (GG cs D) P x := fun x => by
    change evE (GG cs D) Q (ι.symm (φ (ι x))) = _
    rw [← q3, f4, p3, ι.symm_apply_apply]
  have hg : ∀ (g : GG cs D) x, u (g • x) = g • u x := fun g x => by
    change ι.symm (φ (ι (g • x))) = g • ι.symm (φ (ι x))
    rw [← ha, ← f3 _ ⟨g, rfl⟩]
    congr 2
    change _ = ι (g • ι.symm (ι x)); rw [ι.symm_apply_apply]
  let c1 : E ≃ₜ (B → ℂ) := ⟨⟨euL, euL', fun x => rfl, fun x => rfl⟩, euL_c, euL'_c⟩
  let v : (B → ℂ) ≃ₜ (B → ℂ) := c1.symm.trans (u.trans c1)
  have hv : ∀ x, eval (v x) Q = eval x P := fun x => hu x
  refine ⟨v.subtype fun x => ?_, fun g x => Subtype.ext (hg g x.1)⟩
  change eval x P = 1 ↔ eval (v x) Q = 1
  rw [hv]
end Pen

section Per
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
/-- `Ψ⁻¹` is homogeneous of degree `κ` for the positive scaling -/
theorem scale (t : ℝ) (z : B → ℂ) : Ps Φ' (((Real.exp t : ℝ) : ℂ) • z) = Real.exp (EXTENDM.ka χ m * t) • Ps Φ' z := by
  obtain ⟨Φ, hP, hPer, -, -⟩ := EXTENDM.restr hH
  have hD : Dense (Reg cs) := by
    have h := (EXTENDM.off_dense hM χ).preimage (tv cs).symm.isOpenMap
    have h2 : (tv cs).symm ⁻¹' {z : V × V | ¬ OnMir cs z} = Reg cs := Set.ext fun e => reg_mir e
    rwa [h2] at h
  have h1 : ∀ e : VC cs, Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e := by
    have hc : IsClosed {e : VC cs | Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e} :=
      isClosed_eq (Φ'.continuous.comp (EXTENDM.mvH cs (t : ℂ)).continuous) ((continuous_const_smul (Real.exp (EXTENDM.ka χ m * t))).comp Φ'.continuous)
    have h2 : Reg cs ⊆ {e : VC cs | Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e} := fun e he => by
      have h3 := EXTENDM.dil χ hM hm2 hst hPer ⟨e, he⟩ t
      have h4 : ∀ e : Reg cs, TT Φ 1 e = (toVC cs).symm (Φ' e.1) := fun e => by
        rw [hP]; unfold ENDN.TT; rw [one_smul]; rfl
      rw [h4, h4, ← map_smul] at h3
      exact (toVC cs).symm.injective h3
    intro e
    exact (hc.closure_subset_iff.2 h2) (hD e)
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply, Complex.ofReal_exp, ← vc_mv, Ps_vc, Ps_vc, h1]
  have := EXTENDM.vc_smul (cs := cs) (Real.exp (EXTENDM.ka χ m * t)) ((toVC cs).symm (Φ' e))
  rwa [map_smul, LinearEquiv.apply_symm_apply] at this

include hM hm2 hst in
/-- the first part of a point on an arc from the first copy of the cone to the second one -/
theorem rt_one {a : V × V} (ha : toVC cs a ∈ SETCMP.Cone1 cs χ st m) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) : rt χ st m (c • a + s • ze χ m a) = c • a := by
  obtain ⟨A, hA, lam, hl, h2⟩ := ha
  have h2 := (toVC cs).injective h2
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 hA
  have e3 : c • a + s • ze χ m a = ∑ a ∈ A, (c * lam a) • VIII11M.rv χ m false a + ∑ a ∈ A, (s * lam a) • VIII11M.rv χ m true a := by
    rw [h2]; congr 1
    · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
    · rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ze_1 χ (fcs_vtx χ hA ha), smul_smul]
  rw [e3, rt_sum hM χ hm2 hst ((MP hM χ hm2 hst).self hAF : LK χ st m A A) _ _ (fun a _ => mul_nonneg hc (hl a)) (fun a _ => mul_nonneg hs (hl a)), h2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm

include hM hm2 hst in
/-- the same for the next arc, from the second copy to the rotated first one -/
theorem rt_two {a : V × V} (ha : toVC cs a ∈ SETCMP.Cone1 cs χ st m) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) : rt χ st m (ze χ m (c • a + s • ze χ m a)) = s • ze χ m (ze χ m a) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, lam, hl, h2⟩ := ha
  have h2 := (toVC cs).injective h2
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have hself : LK χ st m A A := (MP hM χ hm2 hst).self hAF
  have hv : ∀ a ∈ A, a ∈ Vtx χ st m := fun a ha => fcs_vtx χ hA ha
  have hL : LK χ st m (A.image (Rm χ st)) A := by
    refine ⟨by rw [Finset.coe_image]; exact fcs_R hM χ hm hst hA, hA, ?_⟩
    intro v hv v' hv'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact lk_R hM χ hm hst (hself.2.2 v' hv' b hb)
  have e1 : ze χ m (ze χ m a) = ∑ a ∈ A.image (Rm χ st), lam (Ri χ st a) • VIII11M.rv χ m false a := by
    rw [h2, map_sum, map_sum, Finset.sum_image fun a ha a' ha' e => by rw [← Ri_R hM χ hst (hv a ha), ← Ri_R hM χ hst (hv a' ha'), e]]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, Ri_R hM χ hst (hv a ha), ze_1 χ (hv a ha), ze_2 hM χ hst (hv a ha)]
  have e2 : ze χ m a = ∑ a ∈ A, lam a • VIII11M.rv χ m true a := by
    rw [h2, map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ze_1 χ (hv a ha)]
  have e3 : ze χ m (c • a + s • ze χ m a) = ∑ a ∈ A.image (Rm χ st), (s * lam (Ri χ st a)) • VIII11M.rv χ m false a + ∑ a ∈ A, (c * lam a) • VIII11M.rv χ m true a := by
    rw [map_add, map_smul, map_smul, add_comm, e1, e2, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
  rw [e3, rt_sum hM χ hm2 hst hL _ _ (fun a _ => mul_nonneg hs (hl _)) (fun a _ => mul_nonneg hc (hl a)), e1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm

include hM hm2 hst hH in
/-- **the projection on rotation arcs**: `ϱ(e^{iβ} x) = (cos κβ)^{1/κ} x` for `x ∈ K`, `|β| < π/D` -/
theorem radial {x : B → ℂ} (hx : x ∈ SETCMP.KC cs χ st m Φ') {β : ℝ} (hβ : |β| < Real.pi / ((m : ℝ) * χ.order + 2)) :
    0 < Real.cos (EXTENDM.ka χ m * β) ∧ MILROT.rr χ st m Φ' (Complex.exp ((β : ℂ) * Complex.I) • x) = (((Real.cos (EXTENDM.ka χ m * β)) ^ (1 / EXTENDM.ka χ m) : ℝ) : ℂ) • x := by
  have hk := EXTENDM.ka_pos χ m
  have hD : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  have hkD : EXTENDM.ka χ m * (Real.pi / ((m : ℝ) * χ.order + 2)) = Real.pi / 2 := by unfold EXTENDM.ka; field_simp
  have hb : |EXTENDM.ka χ m * β| < Real.pi / 2 := by rw [abs_mul, abs_of_pos hk, ← hkD]; exact mul_lt_mul_of_pos_left hβ hk
  have hcos : 0 < Real.cos (EXTENDM.ka χ m * β) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)
  refine ⟨hcos, ?_⟩
  -- it is enough to know the first part
  suffices h : rt χ st m ((kap cs).symm (Ps Φ' (Complex.exp ((β : ℂ) * Complex.I) • x))) = Real.cos (EXTENDM.ka χ m * β) • (kap cs).symm (Ps Φ' x) by
    unfold MILROT.rr
    rw [h, map_smul, LinearEquiv.apply_symm_apply, Homeomorph.symm_apply_eq, Real.rpow_def_of_pos hcos, scale hM χ hm2 hst hH,
      show EXTENDM.ka χ m * (Real.log (Real.cos (EXTENDM.ka χ m * β)) * (1 / EXTENDM.ka χ m)) = Real.log (Real.cos (EXTENDM.ka χ m * β)) by field_simp, Real.exp_log hcos]
  rcases le_or_gt 0 β with h0 | h0
  · have ht : EXTENDM.ka χ m * β ∈ Set.Icc 0 (Real.pi / 2) := ⟨mul_nonneg hk.le h0, (abs_lt.1 hb).2.le⟩
    have e1 := arc hM χ hm2 hst hH hx ht
    rw [mul_div_cancel_left₀ _ hk.ne'] at e1
    rw [e1]
    exact rt_one hM χ hm2 hst ((mem_KC χ hH x).1 hx).2 hcos.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  · -- the arc that ends at `x` starts at `ζ⁻² x`
    let q : ℝ := Real.pi / ((m : ℝ) * χ.order + 2)
    let ζ : ℂ := Complex.exp ((q : ℂ) * Complex.I)
    have hq : 0 < q := by have := Real.pi_pos; positivity
    let y : B → ℂ := Complex.exp (((-(2 * q) : ℝ) : ℂ) * Complex.I) • x
    have hy : y ∈ SETCMP.KC cs χ st m Φ' := KC_root hM χ hm2 hst hH (by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨-1, ?_⟩
      have : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
      simp only [q]; push_cast; field_simp) hx
    have hxy : x = ζ • ζ • y := by
      simp only [ζ, y]; rw [smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
      rw [show (q : ℂ) * Complex.I + (q : ℂ) * Complex.I + ((-(2 * q) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul]
    have ht : EXTENDM.ka χ m * (β + q) ∈ Set.Icc 0 (Real.pi / 2) := by
      have h1 := (abs_lt.1 hβ).1
      refine ⟨mul_nonneg hk.le (by change -q < β at h1; linarith), ?_⟩
      rw [← hkD]; exact mul_le_mul_of_nonneg_left (by change β + q ≤ q; linarith) hk.le
    have e1 := arc hM χ hm2 hst hH hy ht
    rw [mul_div_cancel_left₀ _ hk.ne'] at e1
    have e2 : Complex.exp ((β : ℂ) * Complex.I) • x = ζ • Complex.exp (((β + q : ℝ) : ℂ) * Complex.I) • y := by
      simp only [ζ, y]; rw [smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    have e3 : ∀ z, (kap cs).symm (Ps Φ' (ζ • z)) = ze χ m ((kap cs).symm (Ps Φ' z)) := fun z => by
      rw [← ks_ze]; exact congrArg _ (Ps_eta χ hH z)
    have hs : Real.sin (EXTENDM.ka χ m * (β + q)) = Real.cos (EXTENDM.ka χ m * β) := by
      rw [mul_add, show EXTENDM.ka χ m * q = Real.pi / 2 from hkD, Real.sin_add_pi_div_two]
    rw [e2, e3, e1, rt_two hM χ hm2 hst ((mem_KC χ hH y).1 hy).2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩) (by rw [hs]; exact hcos.le), hs]
    conv_rhs => rw [hxy, e3, e3]

/-- the map `j` from the complex to the cone -/
theorem jmap : letI := vtA hM χ hm2; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩
    ∃ j : C(R (Kx χ m), KK hM χ hm2 hst hH), Eqv (GG cs (m * χ.order + 2)) j ∧ (∀ x, Ps Φ' (j x).1 = ∑ v, x.1 v • rc χ (m := m) (vv v)) ∧
      (∀ x x', ∀ r r' : ℝ, 0 < r → 0 < r' → (r : ℂ) • (j x).1 = (r' : ℂ) • (j x').1 → x = x') ∧ ∀ z : KK hM χ hm2 hst hH, ∃ x, ∃ r : ℝ, 0 < r ∧ (j x).1 = (r : ℂ) • z.1 := by
  letI := vtA hM χ hm2
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  have hk := EXTENDM.ka_pos χ m
  obtain ⟨F, F1, F2, -⟩ := cplx_he (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) (kx_empty hM χ hm2)
    (fun s hs t ht a b a0 b0 a1 b1 e => kx_uq hM χ hm2 hs ht a0 b0 a1 b1 e) (CC hM χ hm2 hst hH) (CC_iff hM χ hm2 hst hH)
  let j : C(R (Kx χ m), KK hM χ hm2 hst hH) := ⟨fun x => ⟨(Ps Φ').symm (F x).1, (F x).2⟩, ((Ps Φ').symm.continuous.comp (continuous_subtype_val.comp F.continuous)).subtype_mk _⟩
  have hj : ∀ x, Ps Φ' (j x).1 = ∑ v, x.1 v • rc χ (m := m) (vv v) := fun x => ((Ps Φ').apply_symm_apply _).trans (F1 x)
  have hsc : ∀ {r : ℝ}, 0 < r → ∀ z, Ps Φ' ((r : ℂ) • z) = Real.exp (EXTENDM.ka χ m * Real.log r) • Ps Φ' z := fun {r} hr z => by
    have := scale hM χ hm2 hst hH (Real.log r) z; rwa [Real.exp_log hr] at this
  refine ⟨j, fun g x => Subtype.ext ?_, hj, fun x x' r r' hr hr' h => ?_, fun z => ?_⟩
  · change (Ps Φ').symm (F (g • x)).1 = g • (Ps Φ').symm (F x).1
    rw [F2 g x]; exact Psi_G χ hH g _
  · have h1 := congrArg (Ps Φ') h
    rw [hsc hr, hsc hr', hj, hj, Finset.smul_sum, Finset.smul_sum] at h1
    simp only [smul_smul] at h1
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    obtain ⟨a', b', s', hs', c'⟩ := mem_co.1 x'.2
    have h2 := kx_uq hM χ hm2 hs hs' (fun v => mul_nonneg (Real.exp_pos _).le (a v)) (fun v => mul_nonneg (Real.exp_pos _).le (a' v)) (fun v hv => by rw [c v hv, mul_zero]) (fun v hv => by rw [c' v hv, mul_zero]) h1
    have h3 : Real.exp (EXTENDM.ka χ m * Real.log r) = Real.exp (EXTENDM.ka χ m * Real.log r') := by
      have := congrArg (fun a : VT χ m → ℝ => ∑ v, a v) h2
      simp only [← Finset.mul_sum] at this
      rwa [b, b', mul_one, mul_one] at this
    refine Subtype.ext (funext fun v => ?_)
    have h4 := congrFun h2 v
    simp only [h3] at h4
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h4
  · have hz : Ps Φ' z.1 ∈ CC hM χ hm2 hst hH := by
      change (Ps Φ').symm (Ps Φ' z.1) ∈ KK hM χ hm2 hst hH; rw [Homeomorph.symm_apply_apply]; exact z.2
    obtain ⟨h1, s, hs, l, hl, e⟩ := (CC_iff hM χ hm2 hst hH _).1 hz
    let l' : VT χ m → ℝ := fun v => if v ∈ s then l v else 0
    have l0 : ∀ v, 0 ≤ l' v := fun v => by change 0 ≤ if v ∈ s then l v else 0; split_ifs with h; exacts [hl v h, le_rfl]
    have l1 : ∀ v, v ∉ s → l' v = 0 := fun v hv => if_neg hv
    have e' : Ps Φ' z.1 = ∑ v, l' v • rc χ (m := m) (vv v) := by
      rw [e]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [l1 v hv, zero_smul])
      change _ = (if v ∈ s then l v else 0) • _
      rw [if_pos hv]
    have lp : 0 < ∑ v, l' v := by
      refine (Finset.sum_nonneg fun v _ => l0 v).lt_of_ne fun h => h1 ?_
      rw [e']
      exact Finset.sum_eq_zero fun v hv => by rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ => l0 v).1 h.symm v hv, zero_smul]
    let x : R (Kx χ m) := ⟨fun v => (∑ v, l' v)⁻¹ * l' v, mem_co.2 ⟨fun v => mul_nonneg (inv_nonneg.2 lp.le) (l0 v), by rw [← Finset.mul_sum, inv_mul_cancel₀ lp.ne'], s, hs, fun v hv => by rw [l1 v hv, mul_zero]⟩⟩
    have lp' := inv_pos.2 lp
    refine ⟨x, Real.exp (Real.log (∑ v, l' v)⁻¹ / EXTENDM.ka χ m), Real.exp_pos _, (Ps Φ').injective ?_⟩
    rw [hj, scale hM χ hm2 hst hH, mul_div_cancel₀ _ hk.ne', Real.exp_log lp', e', Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by change (_ * _) • _ = _; rw [mul_smul]
end Per
end MilnorFibres.Criterion
