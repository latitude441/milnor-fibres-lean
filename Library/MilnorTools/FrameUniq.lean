/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameNhds

@[expose] public section

/-!
# Frames of solutions near a regular point

HAND PROOF. A frame at a regular point `e` is a family `g_1, …, g_n` of solutions near `e` whose
derivative at `e` is invertible.

`frame_uniq`: if `∑ c_i g_i = 0` near `e`, then the derivative `∑ c_i dg_i` is `0` at `e`. Evaluate
it at the vector that the derivative of `g` sends to the unit vector `e_j`; this gives `c_j = 0`.
`frame_of_indep`: let `g_1, …, g_n` be members of a real form that are independent over the reals.
Near `e` the real form is the real span of a frame `q`, so `g = N q` with a real matrix `N`. If `det
N = 0`, a real vector `v ≠ 0` has `v N = 0`, and then `∑ v_i g_i = 0`, against the independence. So
`N` is invertible, also over the complex numbers, and the derivative of `g` is `N` times that of
`q`; so `g` is a frame. `sq_eq` identifies the exponential of the given real linear map of `ℂ` with
the map `x + i y ↦ x + i e^(-t) y`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace FLOW1M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ORTHM (IsEdgeBasism IsFramem)

open HREALM (IsRealFormm)

open CLFLOW (IsFld)

open FLOWM (SpanOn)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the real linear map `x + i y ↦ x + i e^(-t) y` of `ℂ` -/
noncomputable def sq (t : ℝ) (v : ℂ) : ℂ := (v.re : ℂ) + Complex.I * Real.exp (-t) * (v.im : ℂ)

end Def

end FLOW1M

namespace FLOW1M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRFUNIQ

open ORTHM (IsEdgeBasism IsFramem)

open HREALM (IsRealFormm)

open CLFLOW (gl IsFld)

open FLOWM (SpanOn IsFlowm)

open Topology Filter

section Frame

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem frame_uniq {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) {c : B → ℂ} (hc : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, c i * g z i = 0) : c = 0 := by
  obtain ⟨E, hE⟩ := h.2
  have h1 : ∀ w, fderiv ℂ (fun z => ∑ i, c i * g z i) (vc cs e.1) w = ∑ i, c i * E w i := fun w => by
    have h2 : HasFDerivAt (fun z => ∑ i, c i * g z i) (∑ i, c i • fderiv ℂ (fun z => g z i) (vc cs e.1)) (vc cs e.1) :=
      HasFDerivAt.fun_sum fun i _ => (h.1 i).1.differentiableAt.hasFDerivAt.const_mul (c i)
    rw [h2.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, ← fd_coord (fun i => (h.1 i).1.differentiableAt) w i, ← hE]; rfl
  funext j
  have h3 := h1 (E.symm (Pi.single j 1))
  have h4 : (fun z => ∑ i, c i * g z i) =ᶠ[𝓝 (vc cs e.1)] fun _ => (0 : ℂ) := hc
  rw [h4.fderiv_eq, ContinuousLinearEquiv.apply_symm_apply] at h3
  simpa [Pi.single_apply] using h3.symm

/-- `n` elements of a real form that are independent over the reals are a frame -/
theorem frame_of_indep (hR : IsRealFormm cs χ m R) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hg : ∀ i, (fun z => g z i) ∈ R e)
    (hi : ∀ c : B → ℝ, (∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, (c i : ℂ) * g z i = 0) → c = 0) : IsFramem cs χ m g e := by
  refine ⟨fun i => FLOWM.mem_sol cs hR (hg i), ?_⟩
  obtain ⟨q, hq, hq2⟩ := hR.1 e
  obtain ⟨N, hN⟩ := CLMAXI.real_mat (g := g) (q := q) fun i => (hq2.self_of_nhds _).1 (hg i)
  have h0 : N.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hv (hi v (hN.mono fun z hz => ?_))
    have h2 : ∑ i, (v i : ℂ) * g z i = ∑ j, ((Matrix.vecMul v N j : ℝ) : ℂ) * q z j := by
      rw [hz]
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hvN]; simp
  set A : Matrix B B ℂ := N.map ((↑) : ℝ → ℂ) with hA
  have hAd : IsUnit A.det := by
    have h3 : A.det = ((N.det : ℝ) : ℂ) := (Complex.ofRealHom.map_det N).symm
    rw [h3, isUnit_iff_ne_zero]; exact_mod_cast h0
  let L : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.equivOfInverse (Matrix.mulVecLin A).toContinuousLinearMap (Matrix.mulVecLin A⁻¹).toContinuousLinearMap
    (fun w => by show A⁻¹.mulVec (A.mulVec w) = w; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAd, Matrix.one_mulVec])
    (fun w => by show A.mulVec (A⁻¹.mulVec w) = w; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAd, Matrix.one_mulVec])
  obtain ⟨E, hE⟩ := hq.2
  have h4 : g =ᶠ[𝓝 (vc cs e.1)] fun z => L (q z) := hN
  have h5 : HasFDerivAt q (E : (B → ℂ) →L[ℂ] (B → ℂ)) (vc cs e.1) := by rw [hE]; exact (ORTHM.frame_an hq).differentiableAt.hasFDerivAt
  refine ⟨E.trans L, ?_⟩
  rw [h4.fderiv_eq]
  exact (HasFDerivAt.fderiv ((L : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp _ h5)).symm

theorem sq_eq (t : ℝ) (v : ℂ) : NormedSpace.exp (gl (t • ((-1 / 2 : ℂ), (1 / 2 : ℂ)))) v = sq t v := by
  rw [← CLFLOW.ct, CLFLOW.exp_Ct]; rfl

end Frame

end FLOW1M
