/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NoMirrorTube
public import Library.MilnorTools.IsSolCongr

@[expose] public section

/-!
# The edge basis of solutions at level `m`

HAND PROOF. A real solution is a continuous function on the closed chamber that satisfies `∂_ξ ∂_η p = Σ_u m (u,ξ)(u,η)/(u,x) ∂_u p` in the open chamber and is homogeneous of degree `(mh+2)/2`. (1) The flat pair of a solution is moved to the Euclidean model, where the extension theorem gives a continuous extension from the open to the closed chamber (`IntSolm.ext`). The real part of a complex solution is a real solution (`bridge`).
(2) `one_c`: a maximum principle. If `p(ω_i) ≤ 0` at all edges, then `p ≤ 0` in the chamber. (3) `two_c`: so a solution is fixed by its values at the edges. `two_e`: solutions with a given gradient at one point exist, so the space of solutions has the dimension of the rank, and the evaluation at the edges is one to one, so it is bijective.
(4) `three_c`: the `j`-th member of the dual basis is 0 on the wall `j` and positive on the rest, and it spans the solutions that are 0 there. (5) `solEx`, `three_complex`: the solutions continue to the tube over the chamber. This gives complex solutions `P_j` that are real on the chamber, and `P_j` is unique up to a factor among the solutions that tend to 0 at the wall `j`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace EDGEM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP SOLM

open OBEDGE (prR oCh cCh re2c tube)

attribute [local instance high] Finset.decidableDforallFinset

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `p` is a REAL SOLUTION of level `m` on the chamber: `p` is continuous on the closed chamber, and on the open chamber it is two times differentiable, `d_ξ d_η p = ∑_u m ((u, ξ) (u, η) / (u, x)) d_u p`
(sum over the positive roots `u`, of length 1) and `d_x p = ((m h + 2) / 2) p`. The values of `p` outside the closed chamber have no role. -/
structure IsRSolm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : (B → ℝ) → ℝ) : Prop where
  cont : ContinuousOn p (cCh M)
  diff : ∀ x ∈ oCh M, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (fderiv ℝ p) x
  sys : ∀ x ∈ oCh M, ∀ ξ η, fderiv ℝ (fun w => fderiv ℝ p w η) x ξ =
    ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℝ) * (prR M u.1 ξ * prR M u.1 η / prR M u.1 x * fderiv ℝ p x u.1) else 0
  euler : ∀ x ∈ oCh M, fderiv ℝ p x x = (((m : ℝ) * (χ.order : ℝ) + 2) / 2) * p x

/-- each complex linear form is the derivative at one real point of the chamber of a solution of level `m` on the tube `C + iV` -/
def SolExm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∃ x₀ ∈ oCh M, ∀ l : (B → ℂ) →L[ℂ] ℂ, ∃ f : (B → ℂ) → ℂ, (∀ z : B → ℂ, (∀ j, 0 < (pr M (simpleRoot j) z).re) → IsSolm cs χ m f z) ∧ fderiv ℂ f (re2c x₀) = l

end Def

/-- **EDGE at the level `m ≥ 1`, with no hypothesis.** `W` finite irreducible, `h` its Coxeter number, `ω_i` the dual basis of the simple roots (the edges of the chamber `C`). -/
def UNIT_EDGEM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
  SolExm cs χ m ∧
  (∀ f : (B → ℂ) → ℂ, (∀ x ∈ oCh M, IsSolm cs χ m f (re2c x)) → ∃ p, IsRSolm cs χ m p ∧ ∀ x ∈ oCh M, p x = (f (re2c x)).re) ∧
  (∀ p q, IsRSolm cs χ m p → IsRSolm cs χ m q → ∀ c d : ℝ, IsRSolm cs χ m fun x => c * p x + d * q x) ∧
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
  (∀ p, IsRSolm cs χ m p → (∀ i, p (ω i) ≤ 0) → ∀ x ∈ cCh M, p x ≤ 0) ∧
  (∀ c : B → ℝ, ∃ p, IsRSolm cs χ m p ∧ (∀ i, p (ω i) = c i) ∧ ∀ q, IsRSolm cs χ m q → (∀ i, q (ω i) = c i) → ∀ x ∈ cCh M, q x = p x) ∧
  (∀ (j : B) (p : (B → ℝ) → ℝ), IsRSolm cs χ m p → (∀ i, p (ω i) = if i = j then 1 else 0) →
    (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → p x = 0) ∧ (∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < p x) ∧
    ∀ q, IsRSolm cs χ m q → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q x = 0) → ∀ x ∈ cCh M, q x = q (ω j) * p x) ∧
  ∀ j : B, ∃ P : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSolm cs χ m P z) ∧
    (∃ p, IsRSolm cs χ m p ∧ (∀ i, p (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ oCh M, P (re2c x) = ((p x : ℝ) : ℂ)) ∧
    ∀ f : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSolm cs χ m f z) → (∀ y ∈ cCh M, prR M (simpleRoot j) y = 0 → Tendsto (fun x => f (re2c x)) (𝓝[oCh M] y) (𝓝 0)) →
      ∃ c : ℂ, ∀ z ∈ tube M, f z = c * P z

end EDGEM

open Topology Filter

open scoped RealInnerProductSpace

namespace EDGEM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open OBEDGE hiding IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

attribute [local instance high] Finset.decidableDforallFinset

section Model

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {m : ℕ}

variable {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y)

include hφ

/-- the conditions of `IsRSolm` on the open chamber only -/
def IntSolm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : (B → ℝ) → ℝ) : Prop := ∀ x ∈ oCh M,
  (DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (fderiv ℝ p) x) ∧
  (∀ ξ η, fderiv ℝ (fun w => fderiv ℝ p w η) x ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℝ) * (prR M u.1 ξ * prR M u.1 η / prR M u.1 x * fderiv ℝ p x u.1) else 0) ∧
  fderiv ℝ p x x = (((m : ℝ) * (χ.order : ℝ) + 2) / 2) * p x

theorem toE {χ : Bicolouring cs} {p : (B → ℝ) → ℝ} (H : IntSolm cs χ m p) :
    (∀ y ∈ Abs.Ch (fun j => φ (simpleRoot j)), HasFDerivAt (fun y => p ((Psi φ).symm y)) (innerSL ℝ (gr φ p y)) y) ∧
    Abs.Sys (fun j => φ (simpleRoot j)) (fun u : PL cs => φ u.1.1) (m : ℝ) (gr φ p) ∧
    ∀ y ∈ Abs.Ch (fun j => φ (simpleRoot j)), ⟪gr φ p y, y⟫ = (1 + (m : ℝ) * ((χ.order : ℝ) / 2)) * p ((Psi φ).symm y) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h := ((H _ ((mem_oCh' hφ).2 hy)).1.1.hasFDerivAt).comp y ((Psi φ).symm : EV B →L[ℝ] (B → ℝ)).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun ξ => by rw [innerSL_apply_apply, inner_gr]; rfl)
  · obtain ⟨⟨-, h2⟩, h3, -⟩ := H _ ((mem_oCh' hφ).2 hy)
    let e := stdOrthonormalBasis ℝ (EV B)
    let D : Fin (Module.finrank ℝ (EV B)) → (EV B →L[ℝ] ℝ) := fun k => (fderiv ℝ (fun w => fderiv ℝ p w ((Psi φ).symm (e k))) ((Psi φ).symm y)).comp ((Psi φ).symm : EV B →L[ℝ] (B → ℝ))
    have hD : ∀ k, HasFDerivAt (fun y => fderiv ℝ p ((Psi φ).symm y) ((Psi φ).symm (e k))) (D k) y := fun k => by
      have h4 : DifferentiableAt ℝ (fun w => fderiv ℝ p w ((Psi φ).symm (e k))) ((Psi φ).symm y) := h2.clm_apply (differentiableAt_const _)
      exact h4.hasFDerivAt.comp y ((Psi φ).symm : EV B →L[ℝ] (B → ℝ)).hasFDerivAt
    have h5 : HasFDerivAt (gr φ p) (∑ k, (D k).smulRight (e k)) y := HasFDerivAt.fun_sum fun k _ => (hD k).smul_const (e k)
    refine h5.congr_fderiv (ContinuousLinearMap.ext fun ξ => Eq.symm ?_)
    rw [Abs.Om_apply, ContinuousLinearMap.sum_apply]
    have h6 : ∀ k, D k ξ = ∑ u : PL cs, ((m : ℝ) * (⟪φ u.1.1, gr φ p y⟫ / ⟪φ u.1.1, y⟫) * ⟪φ u.1.1, ξ⟫) * ⟪e k, φ u.1.1⟫ := fun k => by
      show fderiv ℝ (fun w => fderiv ℝ p w ((Psi φ).symm (e k))) ((Psi φ).symm y) ((Psi φ).symm ξ) = _
      rw [h3, sum_PL cs fun a => (m : ℝ) * (prR M a ((Psi φ).symm ξ) * prR M a ((Psi φ).symm (e k)) / prR M a ((Psi φ).symm y) * fderiv ℝ p ((Psi φ).symm y) a)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [inner_symm hφ, inner_symm hφ, inner_symm hφ, real_inner_comm (gr φ p y), inner_gr, Psi_symm, real_inner_comm (φ u.1.1) (e k)]; ring
    simp only [ContinuousLinearMap.smulRight_apply, h6, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ((m : ℝ) * (⟪φ u.1.1, gr φ p y⟫ / ⟪φ u.1.1, y⟫) * ⟪φ u.1.1, ξ⟫) • φ u.1.1
        = ((m : ℝ) * (⟪φ u.1.1, gr φ p y⟫ / ⟪φ u.1.1, y⟫) * ⟪φ u.1.1, ξ⟫) • ∑ k, ⟪e k, φ u.1.1⟫ • e k := by rw [e.sum_repr']
      _ = _ := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  · rw [inner_gr, (H _ ((mem_oCh' hφ).2 hy)).2.2]; ring

omit hφ in
theorem IsRSolm.int {χ : Bicolouring cs} {p : (B → ℝ) → ℝ} (H : IsRSolm cs χ m p) : IntSolm cs χ m p := fun x hx => ⟨H.diff x hx, H.sys x hx, H.euler x hx⟩

/-- a real solution is a flat pair in the model -/
theorem IsRSolm.flat {χ : Bicolouring cs} {p : (B → ℝ) → ℝ} (H : IsRSolm cs χ m p) :
    Abs.Flat (fun j => φ (simpleRoot j)) (fun u : PL cs => φ u.1.1) (m : ℝ) (1 + (m : ℝ) * ((χ.order : ℝ) / 2)) (fun y => p ((Psi φ).symm y)) (gr φ p) := by
  obtain ⟨h1, h2, h3⟩ := toE cs hφ H.int
  exact ⟨H.cont.comp (Psi φ).symm.continuous.continuousOn fun y hy => (mem_cCh' hφ).2 hy, h1, h2, h3⟩

omit hφ in
/-- a solution on the open chamber keeps its properties under a change of the values outside -/
theorem IntSolm.congr {χ : Bicolouring cs} {p q : (B → ℝ) → ℝ} (ho : IsOpen (oCh M)) (H : IntSolm cs χ m p) (h : ∀ x ∈ oCh M, q x = p x) : IntSolm cs χ m q := fun x hx => by
  have h1 : ∀ x ∈ oCh M, q =ᶠ[𝓝 x] p := fun x hx => by filter_upwards [ho.mem_nhds hx] with y hy using h y hy
  have h2 : ∀ x ∈ oCh M, fderiv ℝ q x = fderiv ℝ p x := fun x hx => (h1 x hx).fderiv_eq
  have h3 : fderiv ℝ q =ᶠ[𝓝 x] fderiv ℝ p := by filter_upwards [ho.mem_nhds hx] with y hy using h2 y hy
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := H x hx
  refine ⟨⟨(h1 x hx).differentiableAt_iff.2 e1, h3.differentiableAt_iff.2 e2⟩, fun ξ η => ?_, by rw [h2 x hx, h x hx]; exact e4⟩
  have h4 : (fun w => fderiv ℝ q w η) =ᶠ[𝓝 x] fun w => fderiv ℝ p w η := h3.mono fun y hy => by simp only [hy]
  rw [h4.fderiv_eq, h2 x hx]; exact e3 ξ η

/-- **a solution on the open chamber extends continuously to the closed chamber** -/
theorem IntSolm.ext (hM : IsIrreducible M) {χ : Bicolouring cs} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p₀ : (B → ℝ) → ℝ} (H : IntSolm cs χ m p₀) :
    ∃ p, IsRSolm cs χ m p ∧ ∀ x ∈ oCh M, p x = p₀ x := by
  obtain ⟨h1, h2, h3⟩ := toE cs hφ H
  obtain ⟨P, hP, hP2⟩ := Abs.ext_flat (frame cs hφ hM χ hω) (Nat.cast_nonneg m) h1 h2 h3
  have h4 : ∀ x ∈ oCh M, P (Psi φ x) = p₀ x := fun x hx => by rw [hP2 _ ((mem_oCh hφ).1 hx), ContinuousLinearEquiv.symm_apply_apply]
  have h5 : IntSolm cs χ m (fun x => P (Psi φ x)) := H.congr cs (isOpen_oCh hφ) h4
  exact ⟨fun x => P (Psi φ x), ⟨hP.cont.comp (Psi φ).continuous.continuousOn fun x hx => (mem_cCh hφ).1 hx, fun x hx => (h5 x hx).1, fun x hx => (h5 x hx).2.1, fun x hx => (h5 x hx).2.2⟩, h4⟩

end Model

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

/-- **the real part of a solution of `IsSol` is a solution on the open chamber** -/
theorem bridge {f : (B → ℂ) → ℂ} (hf : ∀ x ∈ oCh M, IsSolm cs χ m f (re2c x)) :
    IntSolm cs χ m (fun x => (f (re2c x)).re) ∧ ∀ x ∈ oCh M, ∀ η, fderiv ℝ (fun x => (f (re2c x)).re) x η = (fderiv ℂ f (re2c x) (re2c η)).re := by
  have key : ∀ x ∈ oCh M, ∀ᶠ y in 𝓝 x, ∀ η, fderiv ℝ (fun x => (f (re2c x)).re) y η = (fderiv ℂ f (re2c y) (re2c η)).re := fun x hx => by
    have h1 : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f (RC B y) := ((RC B).continuous.tendsto x).eventually (hf x hx).1.eventually_analyticAt
    filter_upwards [h1] with y hy η
    have h2 : HasFDerivAt (fun x => (f (re2c x)).re) (Complex.reCLM.comp (((fderiv ℂ f (re2c y)).restrictScalars ℝ).comp (RC B))) y :=
      Complex.reCLM.hasFDerivAt.comp y ((hy.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp y (RC B).hasFDerivAt)
    rw [h2.fderiv]; rfl
  refine ⟨fun x hx => ?_, fun x hx => (key x hx).self_of_nhds⟩
  obtain ⟨ha, he⟩ := hf x hx
  have hC : ContDiffAt ℝ 2 (fun x => (f (re2c x)).re) x := by
    have h1 : ContDiffAt ℂ 2 f (re2c x) := ha.contDiffAt
    exact Complex.reCLM.contDiff.contDiffAt.comp x ((h1.restrict_scalars ℝ).comp x (RC B).contDiff.contDiffAt)
  refine ⟨⟨hC.differentiableAt (by norm_num), (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)⟩, fun ξ η => ?_, ?_⟩
  · have h1 : (fun w => fderiv ℝ (fun x => (f (re2c x)).re) w η) =ᶠ[𝓝 x] fun w => (fderiv ℂ f (re2c w) (re2c η)).re := (key x hx).mono fun y hy => hy η
    have h2 : HasFDerivAt (fun w => (fderiv ℂ f (re2c w) (re2c η)).re) (Complex.reCLM.comp (((fderiv ℂ (fun z => fderiv ℂ f z (re2c η)) (re2c x)).restrictScalars ℝ).comp (RC B))) x := by
      have h3 : DifferentiableAt ℂ (fun z => fderiv ℂ f z (re2c η)) (re2c x) := ha.fderiv.differentiableAt.clm_apply (differentiableAt_const _)
      exact Complex.reCLM.hasFDerivAt.comp x ((h3.hasFDerivAt.restrictScalars ℝ).comp x (RC B).hasFDerivAt)
    rw [h1.fderiv_eq, h2.fderiv]
    have h4 := he.self_of_nhds.1 (re2c ξ) (re2c η)
    show (fderiv ℂ (fun z => fderiv ℂ f z (re2c η)) (re2c x) (re2c ξ)).re = _
    rw [h4, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [pr_re2c, pr_re2c, pr_re2c, (key x hx).self_of_nhds, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_natCast m, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; rfl
    · rfl
  · rw [(key x hx).self_of_nhds, he.self_of_nhds.2]
    have : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 = ((((m : ℝ) * (χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]

variable {p q : (B → ℝ) → ℝ}

theorem IntSolm.comb (ho : IsOpen (oCh M)) (H : IntSolm cs χ m p) (H' : IntSolm cs χ m q) (c d : ℝ) : IntSolm cs χ m (fun x => c * p x + d * q x) := fun x hx => by
  have h1 : ∀ x ∈ oCh M, fderiv ℝ (fun x => c * p x + d * q x) x = c • fderiv ℝ p x + d • fderiv ℝ q x := fun x hx =>
    (((H x hx).1.1.hasFDerivAt.const_mul c).add ((H' x hx).1.1.hasFDerivAt.const_mul d)).fderiv
  have h2 : fderiv ℝ (fun x => c * p x + d * q x) =ᶠ[𝓝 x] fun x => c • fderiv ℝ p x + d • fderiv ℝ q x := by filter_upwards [ho.mem_nhds hx] with y hy using h1 y hy
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := H x hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := H' x hx
  refine ⟨⟨(a1.const_mul c).add (b1.const_mul d), h2.differentiableAt_iff.2 ((a2.const_smul c).add (b2.const_smul d))⟩, fun ξ η => ?_, ?_⟩
  · have h3 : (fun w => fderiv ℝ (fun x => c * p x + d * q x) w η) =ᶠ[𝓝 x] fun w => c * fderiv ℝ p w η + d * fderiv ℝ q w η := h2.mono fun y hy => by simp only [hy]; rfl
    have h4 := ((a2.clm_apply (differentiableAt_const η)).hasFDerivAt.const_mul c).add ((b2.clm_apply (differentiableAt_const η)).hasFDerivAt.const_mul d)
    rw [h3.fderiv_eq]
    refine (DFunLike.congr_fun h4.fderiv ξ).trans ?_
    show c * fderiv ℝ (fun w => fderiv ℝ p w η) x ξ + d * fderiv ℝ (fun w => fderiv ℝ q w η) x ξ = _
    rw [a3, b3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, h1 x hx]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · show _ = _ * (_ * (c * fderiv ℝ p x u.1 + d * fderiv ℝ q x u.1)); ring
    · ring
  · rw [h1 x hx]
    show c * fderiv ℝ p x x + d * fderiv ℝ q x x = _
    rw [a4, b4]; ring

theorem IsRSolm.comb (ho : IsOpen (oCh M)) (H : IsRSolm cs χ m p) (H' : IsRSolm cs χ m q) (c d : ℝ) : IsRSolm cs χ m (fun x => c * p x + d * q x) := by
  have h := IntSolm.comb cs ho (H.int cs) (H'.int cs) c d
  exact ⟨(H.cont.const_mul c).add (H'.cont.const_mul d), fun x hx => (h x hx).1, fun x hx => (h x hx).2.1, fun x hx => (h x hx).2.2⟩

theorem IsRSolm.zero : IsRSolm cs χ m (fun _ => 0) where
  cont := continuousOn_const
  diff x _ := by
    have : fderiv ℝ (fun _ : B → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun x => fderiv_const_apply 0
    rw [this]; exact ⟨differentiableAt_const _, differentiableAt_const _⟩
  sys x _ ξ η := by simp
  euler x _ := by simp

theorem IsRSolm.sum (ho : IsOpen (oCh M)) {P : B → (B → ℝ) → ℝ} (H : ∀ k, IsRSolm cs χ m (P k)) (c : B → ℝ) (s : Finset B) : IsRSolm cs χ m (fun x => ∑ k ∈ s, c k * P k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRSolm.zero cs
  | insert k s hk ih =>
    have h := IsRSolm.comb cs ho (H k) ih (c k) 1
    simp only [Finset.sum_insert hk]
    simpa only [one_mul] using h

end Bridge

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)

variable {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hm hφ hM hω

theorem kpos : (0 : ℝ) < 1 + (m : ℝ) * ((χ.order : ℝ) / 2) := by positivity

theorem hT (h : 2 ≤ Fintype.card B) : (1 : ℝ) < (m : ℝ) * ((χ.order : ℝ) / 2) := by
  have h1 := order_gt cs hM χ h
  have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

theorem one_c {p : (B → ℝ) → ℝ} (H : IsRSolm cs χ m p) (h : ∀ i, p (ω i) ≤ 0) : ∀ x ∈ cCh M, p x ≤ 0 := fun x hx => by
  have h1 := Abs.edge_one (Nat.cast_pos.2 hm) rfl (kpos cs (m := m) hm hφ hM hω) (hT cs hm hφ hM hω) (frame cs hφ hM χ hω) (H.flat cs hφ) (fun j => by rw [Psi_symm]; exact h j) (Psi φ x) ((mem_cCh hφ).1 hx)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h1

theorem two_c {p q : (B → ℝ) → ℝ} (H : IsRSolm cs χ m p) (H' : IsRSolm cs χ m q) (h : ∀ i, p (ω i) = q (ω i)) : ∀ x ∈ cCh M, p x = q x := fun x hx => by
  have h1 := Abs.edge_uniq (Nat.cast_pos.2 hm) rfl (kpos cs (m := m) hm hφ hM hω) (hT cs hm hφ hM hω) (frame cs hφ hM χ hω) (H.flat cs hφ) (H'.flat cs hφ) (fun j => by rw [Psi_symm]; exact h j) (Psi φ x) ((mem_cCh hφ).1 hx)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h1

theorem three_c {p : (B → ℝ) → ℝ} (H : IsRSolm cs χ m p) {j : B} (h : ∀ i, p (ω i) = if i = j then 1 else 0) :
    (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → p x = 0) ∧ (∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < p x) ∧
    ∀ q, IsRSolm cs χ m q → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q x = 0) → ∀ x ∈ cCh M, q x = q (ω j) * p x := by
  obtain ⟨h1, h2, h3⟩ := Abs.edge_three (Nat.cast_pos.2 hm) rfl (kpos cs (m := m) hm hφ hM hω) (hT cs hm hφ hM hω) (frame cs hφ hM χ hω) (H.flat cs hφ) (j := j)
    (by rw [Psi_symm, h j, if_pos rfl]) (fun k hk => by rw [Psi_symm, h k, if_neg hk])
  refine ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun q H' hq x hx => ?_⟩
  · have := h1 (Psi φ x) ((mem_cCh hφ).1 hx) (by rw [inner_Psi hφ]; exact h0)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  · have := h2 (Psi φ x) ((mem_cCh hφ).1 hx) (by rw [inner_Psi hφ]; exact h0)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  · have := h3 _ _ (H'.flat cs hφ) (fun y hy h0 => hq _ ((mem_cCh' hφ).2 hy) (by rw [inner_symm hφ]; exact h0)) (Psi φ x) ((mem_cCh hφ).1 hx)
    rwa [ContinuousLinearEquiv.symm_apply_apply, Psi_symm] at this

theorem two_e (hS : SolExm cs χ m) (c : B → ℝ) : ∃ p, IsRSolm cs χ m p ∧ ∀ i, p (ω i) = c i := by
  obtain ⟨x₀, hx₀, hS⟩ := hS
  have ho := isOpen_oCh hφ
  have h1 : ∀ k : B, ∃ P, IsRSolm cs χ m P ∧ ∀ η, fderiv ℝ P x₀ η = η k := fun k => by
    obtain ⟨f, hf, hf0⟩ := hS (ContinuousLinearMap.proj k)
    obtain ⟨g1, g2⟩ := bridge cs (χ := χ) (f := f) fun x hx => hf _ fun j => by rw [pr_re2c, Complex.ofReal_re]; exact hx j
    obtain ⟨P, hP, hP2⟩ := g1.ext cs hφ hM hω
    refine ⟨P, hP, fun η => ?_⟩
    have e1 : P =ᶠ[𝓝 x₀] fun x => (f (re2c x)).re := by filter_upwards [ho.mem_nhds hx₀] with y hy using hP2 y hy
    rw [e1.fderiv_eq, g2 x₀ hx₀, hf0]; rfl
  choose P hP hP0 using h1
  let L : (B → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => ∑ k, (P k (ω i)) • LinearMap.proj k
  have hL : ∀ c i, L c i = ∑ k, c k * P k (ω i) := fun c i => by
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun d hd => ?_
    have h2 := IsRSolm.sum cs ho hP d Finset.univ
    have h3 := two_c cs hm hφ hM hω h2 (IsRSolm.zero cs) fun i => by rw [← hL, hd]; rfl
    have h4 : (fun x => ∑ k, d k * P k x) =ᶠ[𝓝 x₀] fun _ => 0 := by filter_upwards [ho.mem_nhds hx₀] with y hy using h3 y fun j => (hy j).le
    have h5 : HasFDerivAt (fun x => ∑ k, d k * P k x) (∑ k, d k • fderiv ℝ (P k) x₀) x₀ := HasFDerivAt.fun_sum fun k _ => ((hP k).diff x₀ hx₀).1.hasFDerivAt.const_mul (d k)
    have h6 : ∑ k, d k • fderiv ℝ (P k) x₀ = 0 := by rw [← h5.fderiv, h4.fderiv_eq, fderiv_const_apply]
    funext i
    have h7 := DFunLike.congr_fun h6 (Pi.single i 1)
    rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single i] at h7
    · rw [ContinuousLinearMap.smul_apply, hP0, Pi.single_eq_same, smul_eq_mul, mul_one] at h7; exact h7
    · intro k _ hk; rw [ContinuousLinearMap.smul_apply, hP0, Pi.single_eq_of_ne hk, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.1 hinj) c
  exact ⟨fun x => ∑ k, d k * P k x, IsRSolm.sum cs ho hP d Finset.univ, fun i => (hL d i).symm.trans (congrFun hd i)⟩

/-- two real solutions with the same gradient at one point of the open chamber are equal -/
theorem grad_uniq {p q : (B → ℝ) → ℝ} (H : IsRSolm cs χ m p) (H' : IsRSolm cs χ m q) {x₀ : B → ℝ} (hx₀ : x₀ ∈ oCh M) (h : ∀ η, fderiv ℝ p x₀ η = fderiv ℝ q x₀ η) :
    ∀ x ∈ cCh M, p x = q x := fun x hx => by
  have h1 := ((H.flat cs hφ).comb (H'.flat cs hφ) 1 (-1))
  have h2 := h1.zero_grad (frame cs hφ hM χ hω) (Nat.cast_nonneg m) (kpos cs (m := m) hm hφ hM hω).ne' ((mem_oCh hφ).1 hx₀) (by
    simp only [gr, ContinuousLinearEquiv.symm_apply_apply, h]; module) (Psi φ x) ((mem_cCh hφ).1 hx)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h2
  linarith

/-- the real part of a solution on the tube, with its boundary values -/
theorem re_ext {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSolm cs χ m f z) :
    ∃ p, IsRSolm cs χ m p ∧ (∀ x ∈ oCh M, p x = (f (re2c x)).re) ∧ ∀ x ∈ oCh M, ∀ η, fderiv ℝ p x η = (fderiv ℂ f (re2c x) (re2c η)).re := by
  obtain ⟨g1, g2⟩ := bridge cs (χ := χ) (f := f) fun x hx => hf _ (re2c_tube.2 hx)
  obtain ⟨p, hp, hp2⟩ := g1.ext cs hφ hM hω
  refine ⟨p, hp, hp2, fun x hx η => ?_⟩
  have e1 : p =ᶠ[𝓝 x] fun x => (f (re2c x)).re := by filter_upwards [(isOpen_oCh hφ).mem_nhds hx] with y hy using hp2 y hy
  rw [e1.fderiv_eq, g2 x hx]

/-- a solution on the tube that is 0 on the open chamber is 0 -/
theorem zero_tube {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSolm cs χ m f z) (h0 : ∀ x ∈ oCh M, f (re2c x) = 0) : ∀ z ∈ tube M, f z = 0 := by
  obtain ⟨x₀, hx₀⟩ := ex_point cs hφ hM hω χ
  have h1 : ∀ c : ℂ, ∀ η : B → ℝ, (c * fderiv ℂ f (re2c x₀) (re2c η)).re = 0 := fun c η => by
    have hc : ∀ z ∈ tube M, IsSolm cs χ m (fun z => c * f z + 0 * f z) z := fun z hz => (SOLM.isSol_lin cs χ m (hf z hz) (hf z hz) c 0).1
    obtain ⟨p, hp, hp1, hp2⟩ := re_ext cs hm hφ hM hω hc
    have h2 := hp2 x₀ hx₀ η
    rw [(SOLM.isSol_lin cs χ m (hf _ (re2c_tube.2 hx₀)) (hf _ (re2c_tube.2 hx₀)) c 0).2] at h2
    have e1 : p =ᶠ[𝓝 x₀] fun _ => 0 := by filter_upwards [(isOpen_oCh hφ).mem_nhds hx₀] with y hy; rw [hp1 y hy, h0 y hy]; simp
    rw [e1.fderiv_eq, fderiv_const_apply] at h2
    simpa using h2.symm
  have h3 : ∀ η : B → ℝ, fderiv ℂ f (re2c x₀) (re2c η) = 0 := fun η => by
    refine Complex.ext (by simpa using h1 1 η) ?_
    have := h1 (-Complex.I) η
    simpa using this
  have h4 : fderiv ℂ f (re2c x₀) = 0 := by
    ext z
    have h5 : z = re2c (fun i => (z i).re) + Complex.I • re2c (fun i => (z i).im) := funext fun i => by
      simp only [re2c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_comm]; exact (Complex.re_add_im _).symm
    rw [h5, map_add, map_smul, h3, h3]; simp
  exact SOLM.sol_uniq cs χ m convex_tube (noMirror_tube cs) (re2c_tube.2 hx₀) hf (fun z _ => SOLM.isSol_zero cs χ m z) (by rw [h4]; simp)

omit hm hφ hω in
theorem solEx (χ : Bicolouring cs) (m : ℕ) : SolExm cs χ m := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  obtain ⟨ω, k, p, hω, -⟩ := CLHALF.ex_forget cs χ hM
  obtain ⟨x₀, hx₀⟩ := ex_point cs hφ hM hω χ
  exact ⟨x₀, hx₀, fun l => SOLM.exist_sol cs χ m hM isOpen_tube convex_tube (noMirror_tube cs) (re2c_tube.2 hx₀) l⟩

theorem three_complex (j : B) : ∃ P : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSolm cs χ m P z) ∧
    (∃ p, IsRSolm cs χ m p ∧ (∀ i, p (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ oCh M, P (re2c x) = ((p x : ℝ) : ℂ)) ∧
    ∀ f : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSolm cs χ m f z) → (∀ y ∈ cCh M, prR M (simpleRoot j) y = 0 → Tendsto (fun x => f (re2c x)) (𝓝[oCh M] y) (𝓝 0)) →
      ∃ c : ℂ, ∀ z ∈ tube M, f z = c * P z := by
  obtain ⟨x₀, hx₀⟩ := ex_point cs hφ hM hω χ
  obtain ⟨p, hp, hpω⟩ := two_e cs hm hφ hM hω (solEx cs hM χ m) fun i => if i = j then 1 else 0
  let l : (B → ℂ) →L[ℂ] ℂ := ∑ i, ((fderiv ℝ p x₀ (Pi.single i 1) : ℝ) : ℂ) • ContinuousLinearMap.proj i
  have hl : ∀ η : B → ℝ, l (re2c η) = ((fderiv ℝ p x₀ η : ℝ) : ℂ) := fun η => by
    have h1 : η = ∑ i, η i • (Pi.single i 1 : B → ℝ) := by funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1, map_sum]
    simp only [l, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, re2c, smul_eq_mul, map_smul]
    push_cast
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨P, hP, hP0⟩ := SOLM.exist_sol cs χ m hM isOpen_tube convex_tube (noMirror_tube cs) (re2c_tube.2 hx₀) l
  have hlin : ∀ (f : (B → ℂ) → ℂ), (∀ z ∈ tube M, IsSolm cs χ m f z) → ∀ z ∈ tube M, IsSolm cs χ m (fun z => -Complex.I * f z + 0 * f z) z := fun f hf z hz => (SOLM.isSol_lin cs χ m (hf z hz) (hf z hz) (-Complex.I) 0).1
  have hPr : ∀ x ∈ oCh M, P (re2c x) = ((p x : ℝ) : ℂ) := fun x hx => by
    obtain ⟨p1, h1, h2, h3⟩ := re_ext cs hm hφ hM hω hP
    obtain ⟨p2, k1, k2, k3⟩ := re_ext cs hm hφ hM hω (hlin P hP)
    have e1 := grad_uniq cs hm hφ hM hω h1 hp hx₀ (fun η => by rw [h3 x₀ hx₀, hP0, hl, Complex.ofReal_re]) x fun j => (hx j).le
    have e2 := grad_uniq cs hm hφ hM hω k1 (IsRSolm.zero cs) hx₀ (fun η => by
      rw [k3 x₀ hx₀, (SOLM.isSol_lin cs χ m (hP _ (re2c_tube.2 hx₀)) (hP _ (re2c_tube.2 hx₀)) (-Complex.I) 0).2, hP0, fderiv_const_apply]
      simp [hl]) x fun j => (hx j).le
    rw [h2 x hx] at e1
    rw [k2 x hx] at e2
    refine Complex.ext (by rw [e1, Complex.ofReal_re]) ?_
    rw [Complex.ofReal_im]
    simpa using e2
  refine ⟨P, hP, ⟨p, hp, hpω, hPr⟩, fun f hf hb => ?_⟩
  have key : ∀ g : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSolm cs χ m g z) → (∀ y ∈ cCh M, prR M (simpleRoot j) y = 0 → Tendsto (fun x => g (re2c x)) (𝓝[oCh M] y) (𝓝 0)) →
      ∃ r : ℝ, ∀ x ∈ oCh M, (g (re2c x)).re = r * p x := fun g hg hgb => by
    obtain ⟨q, h1, h2, -⟩ := re_ext cs hm hφ hM hω hg
    refine ⟨q (ω j), fun x hx => ?_⟩
    rw [← h2 x hx]
    refine (three_c cs hm hφ hM hω hp hpω).2.2 q h1 (fun y hy h0 => ?_) x fun j => (hx j).le
    haveI : (𝓝[oCh M] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_oCh cs hφ hM hω χ]; exact hy)
    have e1 : Tendsto q (𝓝[oCh M] y) (𝓝 (q y)) := ((h1.cont y hy).mono fun x hx j => (hx j).le).tendsto
    have e2 : Tendsto (fun x => (g (re2c x)).re) (𝓝[oCh M] y) (𝓝 0) := (Complex.continuous_re.tendsto 0).comp (hgb y hy h0)
    refine tendsto_nhds_unique e1 (e2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (h2 x hx).symm
  obtain ⟨r, hr⟩ := key f hf hb
  obtain ⟨s, hs⟩ := key _ (hlin f hf) fun y hy h0 => by
    have := (hb y hy h0).const_mul (-Complex.I)
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  refine ⟨(r : ℂ) + (s : ℂ) * Complex.I, fun z hz => ?_⟩
  have h1 := zero_tube cs hm hφ hM hω (f := fun z => 1 * f z + -((r : ℂ) + (s : ℂ) * Complex.I) * P z) (fun z hz => (SOLM.isSol_lin cs χ m (hf z hz) (hP z hz) 1 _).1) (fun x hx => by
    have a1 := hr x hx
    have a2 := hs x hx
    have a3 : (f (re2c x)).im = s * p x := by rw [← a2]; simp
    rw [hPr x hx]
    refine Complex.ext ?_ ?_
    · simp [a1]
    · simp [a3]) z hz
  linear_combination h1

end Final

end EDGEM
