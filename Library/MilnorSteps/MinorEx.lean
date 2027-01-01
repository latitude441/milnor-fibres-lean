/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.DvdOfMem
public import Library.MilnorTools.AngOfPos

@[expose] public section

/-!
# An `A₃` point on a free line of a fixed space

HAND PROOF. (1) `IsA3At.trans`: an invertible linear change of coordinates keeps an `A₃` point. (2) `scal_of`: if each vector is an eigenvector of `T`, then `T` is a scalar: for independent `u, v` compare the eigenvalues of `u`, `v` and `u + v`. (3) `minor_ex`: so if `T` is not a scalar, there is a `v` that is no eigenvector, and a `2 × 2` minor `T(x)_i x_l - T(x)_l x_i` is a polynomial that is not 0 at `v` and is 0 at each eigenvector. (4) `form_EH`: let the fixed space
`E^H` have dimension `s ≥ 3`. In coordinates it is a fixed space of a subgroup of `W × μ_D`. The theorem on forms on such spaces, for odd `m ≥ 3`, gives an invariant form of degree `mh + 2` with an `A₃` point outside the zero set of a given polynomial that is not 0. Take for this polynomial the product of the minors in (3) over the elements of `N(H)/H` that are not scalars, and of the restriction of `f`. Then an element that keeps the line of the point is a scalar on
`E^H`, and `f` is not 0 at the point. Carry the form back by (1).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Topology

/-- the `A₃` condition under a linear change of coordinates -/
theorem IsA3At.trans {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] (e : V' ≃L[ℂ] V) {F : V → ℂ} {x : V'} (h : IsA3At F (e x)) : IsA3At (fun y => F (e y)) x := by
  obtain ⟨k, z, j, hk, hk1, h1, h2, h3⟩ := h
  have hd : ∀ i, fderiv ℂ (fun y => z i (e y)) x = (fderiv ℂ (z i) (e x)).comp (e : V' →L[ℂ] V) := fun i => by
    have := fderiv_comp x (h1 i).1.differentiableAt e.differentiableAt
    rw [e.fderiv] at this
    exact this
  refine ⟨k, fun i y => z i (e y), j, hk, by rw [hk1]; exact e.toLinearEquiv.finrank_eq.symm, fun i => ⟨?_, (h1 i).2.1, ?_⟩, ?_, ?_⟩
  · exact (h1 i).1.comp_of_eq (e.analyticAt x) rfl
  · rw [hd]; exact (h1 i).2.2
  · have h4 : (fun i => fderiv ℂ (fun y => z i (e y)) x) = (fun φ : V →L[ℂ] ℂ => φ.comp (e : V' →L[ℂ] V)) ∘ fun i => fderiv ℂ (z i) (e x) := funext hd
    rw [h4]
    let T : (V →L[ℂ] ℂ) →ₗ[ℂ] (V' →L[ℂ] ℂ) := { toFun := fun φ => φ.comp (e : V' →L[ℂ] V), map_add' := fun a b => rfl, map_smul' := fun a b => rfl }
    refine h2.map' T (LinearMap.ker_eq_bot.2 fun a b hab => ?_)
    ext v
    have := congrArg (fun φ : V' →L[ℂ] ℂ => φ (e.symm v)) hab
    change a (e (e.symm v)) = b (e (e.symm v)) at this
    rwa [e.apply_symm_apply] at this
  · exact e.continuous.continuousAt.eventually h3

/-- a linear map with each vector an eigenvector is a scalar -/
theorem scal_of {V : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) (h : ∀ v, ∃ c : ℂ, T v = c • v) : ∃ c : ℂ, ∀ v, T v = c • v := by
  classical
  by_cases h0 : ∀ v : V, v = 0
  · exact ⟨0, fun v => by rw [h0 v, map_zero, smul_zero]⟩
  push Not at h0
  obtain ⟨u, hu⟩ := h0
  obtain ⟨c, hc⟩ := h u
  refine ⟨c, fun v => ?_⟩
  obtain ⟨b, hb⟩ := h v
  by_cases hv : ∃ t : ℂ, v = t • u
  · obtain ⟨t, rfl⟩ := hv
    rw [map_smul, hc, smul_comm]
  · obtain ⟨a, ha⟩ := h (u + v)
    rw [map_add, hc, hb] at ha
    have h1 : (b - a) • v = (a - c) • u := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (b • v), ha, smul_add]
    have h2 : b = a := by
      by_contra hne
      apply hv
      refine ⟨(b - a)⁻¹ * (a - c), ?_⟩
      rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    have h3 : a = c := by
      rw [h2, sub_self, zero_smul] at h1
      exact sub_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_right hu)
    rw [hb, h2, h3]

/-- a polynomial that is 0 at each eigenvector of `T` and is not 0, for `T` not a scalar -/
theorem minor_ex {s : ℕ} (T : (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ)) : ∃ P : PS s, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 → ∀ c : ℂ, T x = c • x → ∃ c' : ℂ, ∀ v, T v = c' • v := by
  classical
  by_cases h : ∃ c' : ℂ, ∀ v, T v = c' • v
  · exact ⟨1, one_ne_zero, fun _ _ _ _ => h⟩
  have h1 : ¬ ∀ v, ∃ c : ℂ, T v = c • v := fun h' => h (scal_of T h')
  push Not at h1
  obtain ⟨v, hv⟩ := h1
  have hv0 : ∃ l, v l ≠ 0 := by
    by_contra hc
    push Not at hc
    have : v = 0 := funext hc
    exact hv 0 (by rw [this, map_zero, smul_zero])
  obtain ⟨l, hl⟩ := hv0
  obtain ⟨i, hi⟩ : ∃ i, T v i ≠ (T v l / v l) * v i := by
    by_contra hc
    push Not at hc
    exact hv _ (funext hc)
  have hev : ∀ x, eval x (res T (X i) * X l - res T (X l) * X i : PS s) = T x i * x l - T x l * x i := fun x => by
    rw [map_sub, map_mul, map_mul, res_ev, res_ev, eval_X, eval_X, eval_X, eval_X]
  refine ⟨res T (X i) * X l - res T (X l) * X i, fun e => ?_, fun x hx c hc => ?_⟩
  · have := hev v
    rw [e, map_zero] at this
    apply hi
    field_simp
    linear_combination -this
  · exact absurd (by rw [hev, hc]; simp only [Pi.smul_apply, smul_eq_mul]; ring) hx

section EHform

open F1 F16 N3RATL N3REC Fr1G3 Fr1M DegM

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- the coordinates at the simple roots are linear over `ℂ` -/
theorem co_smul (c : ℂ) (x : E) : co cs L (c • x) = c • co cs L x := by
  have h : ∀ y : E, c • y = c.re • y + c.im • (Complex.I • y) := fun y => by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul]; rfl
  have h' : ∀ y : B → ℂ, c • y = c.re • y + c.im • (Complex.I • y) := fun y => by
    funext b
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  rw [h, h', map_add, map_smul, map_smul, co_unit L Complex.norm_I]

/-- `co` as a linear map over `ℂ` -/
def cC (cs : CoxeterSystem M W) (L : ROTHOM.VC B ≃ₗ[ℂ] E) : E ≃ₗ[ℂ] (B → ℂ) :=
  { (co cs L) with map_smul' := fun c x => co_smul c x }

theorem cC_G (hL : IsVC (χ := χ) (m := m) L) (g : GD χ m) (x : E) : cC cs L (g • x) = ta g • cC cs L x := co_G hL g x

/-- **the invariant form with an `A₃` point on a free line, for every fixed space of dimension at least 3** -/
theorem form_EH (hI : IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (GD χ m)) (hs : 3 ≤ ds H) :
    ∃ (F : EH E H → ℂ) (x0 : EH E H), (∀ (g : Nq H) p, F (g • p) = F p) ∧ PolF (m * χ.order + 2) F ∧
      (∀ (g : Nq H) (c : ℂ), g • x0 = c • x0 → ∃ c' : ℂ, ∀ p : EH E H, g • p = c' • p) ∧ IsA3At F x0 ∧ f x0.1 ≠ 0 := by
  classical
  have hD0 : m * χ.order + 2 ≠ 0 := by omega
  have hsE : 3 ≤ Module.finrank ℂ (EH E H) := by
    have h1 : dm E H = ds H := dm_eq hL H
    have h2 : Module.finrank ℂ (EH E H) = dm E H := rfl
    omega
  set s := Module.finrank ℂ (EH E H) with hsdef
  let e : EH E H ≃ₗ[ℂ] (Fin s → ℂ) := crd (EH E H)
  let a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ) := (cC cs L).toLinearMap ∘ₗ (EH E H).subtype ∘ₗ e.symm.toLinearMap
  have hae : ∀ x : EH E H, a (e x) = cC cs L x.1 := fun x => by
    change cC cs L (e.symm (e x)).1 = _
    rw [e.symm_apply_apply]
  have ha : Function.Injective a := fun x y h => e.symm.injective (Subtype.ext ((cC cs L).injective h))
  let H' : Subgroup (MILROT.GG cs (m * χ.order + 2)) := Subgroup.closure (ta '' (H : Set (GD χ m)))
  have har : ∀ x, x ∈ FE cs _ H' ↔ ∃ y, a y = x := by
    intro x
    constructor
    · intro hx
      have h1 : (cC cs L).symm x ∈ EH E H := fun g hg => by
        apply (cC cs L).injective
        rw [cC_G hL, LinearEquiv.apply_symm_apply]
        exact hx (ta g) (Subgroup.subset_closure ⟨g, hg, rfl⟩)
      exact ⟨e ⟨_, h1⟩, by rw [hae]; exact (cC cs L).apply_symm_apply x⟩
    · rintro ⟨y, rfl⟩ g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨g, hg, rfl⟩ := hg
        have h1 := (e.symm y).2 g hg
        change ta g • cC cs L (e.symm y).1 = cC cs L (e.symm y).1
        rw [← cC_G hL, h1]
      | one => exact one_smul _ _
      | mul u v _ _ hu hv => rw [mul_smul, hv, hu]
      | inv u _ hu => rw [inv_smul_eq_iff, hu]
  obtain ⟨q, hq, hqf⟩ := rs_pol (H := H) hf
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 : rs H f = fun _ => 0 := funext fun x => by rw [hqf, h0, map_zero]
    obtain ⟨y0, hy0⟩ : ∃ y : Fin s → ℂ, y ≠ 0 := ⟨fun _ => 1, fun e => one_ne_zero (congrFun e ⟨0, by omega⟩)⟩
    refine rs_nd (H := H) hf.isF nd (e.symm y0) (fun h => hy0 ?_) (by rw [h1]; exact fderiv_const_apply _)
    rw [← e.apply_symm_apply y0, h, map_zero]
  let T : Nq H → ((Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ)) := fun g =>
    { toFun := fun y => e (g • e.symm y)
      map_add' := fun x y => by rw [map_add, smul_add, map_add]
      map_smul' := fun c y => by rw [map_smul e.symm, UA.comm, map_smul e]; rfl }
  choose P hP0 hP using fun g => minor_ex (T g)
  haveI : Fintype (Nq H) := Fintype.ofFinite _
  obtain ⟨F, hF, hFi, x, hxG, hA⟩ := form_coord (cs := cs) hI χ hm ho rfl H' hsE a ha har (q * ∏ g, P g) (mul_ne_zero hq0 (Finset.prod_ne_zero_iff.2 fun g _ => hP0 g))
  rw [map_mul, map_prod] at hxG
  have hx1 := left_ne_zero_of_mul hxG
  have hx2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hxG)
  refine ⟨fun p => eval (cC cs L p.1) F, e.symm x, fun g p => ?_, ?_, fun g c hc => ?_, ?_, ?_⟩
  · induction g using QuotientGroup.induction_on with
    | _ n =>
      change eval (cC cs L (n.1 • p.1)) F = _
      rw [cC_G hL, gg_ev hF hFi]
      have h1 : (((Fr1M.ta n.1).2 : ℂˣ) : ℂ) ^ (m * χ.order + 2) = 1 := by
        have := (Fr1M.ta n.1).2.2
        rw [mem_rootsOfUnity] at this
        have h := congrArg Units.val this
        rwa [Units.val_pow_eq_pow_val, Units.val_one] at h
      rw [h1, one_mul]
  · have := PolF.mk' (E := EH E H) (res_hom a hF) e.toLinearMap
    convert this using 2 with p
    rw [res_ev, LinearEquiv.coe_coe, hae]
  · obtain ⟨c', hc'⟩ := hP g x (hx2 g (Finset.mem_univ g)) c (by change e (g • e.symm x) = _; rw [hc, map_smul, e.apply_symm_apply])
    refine ⟨c', fun p => e.injective ?_⟩
    have := hc' (e p)
    change e (g • e.symm (e p)) = _ at this
    rw [e.symm_apply_apply] at this
    rw [this, map_smul]
  · have h1 := IsA3At.trans e.toContinuousLinearEquiv (F := fun y => eval (a y) F) (x := e.symm x) (by change IsA3At _ (e (e.symm x)); rw [e.apply_symm_apply]; exact hA)
    convert h1 using 2 with p
    exact congrArg (fun z => eval z F) (hae p).symm
  · have h1 := hqf (e.symm x)
    change f (e.symm x).1 = eval (e (e.symm x)) q at h1
    rw [h1, e.apply_symm_apply]; exact hx1

end EHform

end PLUF

end
