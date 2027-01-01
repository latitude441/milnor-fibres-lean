/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TorusMapMemPiSphere
public import Library.MilnorTools.NrmNonneg
public import Library.MilnorTools.NoMirrorTube

@[expose] public section

/-!
# Solutions of the flat system on convex regions: bounds, boundary values, and the edge basis

HAND PROOF. A solution `f` on an open set has a gradient vector `w` with `df = (w, ·)`; the complex bilinear form is not degenerate, so `w` is unique (`bil_ex`).
(1) `to_flat`, `of_flat`. On an open set with no mirror point, `f` is a solution with gradient `w` exactly if `w` is flat, `d_ξ w = ∑_u ((u,ξ)/(u,z)) (u,w) u` over the positive roots, and `f = (2/(h+2)) (z, w)`. The equation for the second derivatives
of `f` is the equation for `dw`; for the converse use `∑_u (u,ξ)(u,w) = (h/2)(ξ,w)` (`pos_bil`).
(2) `good_Zn`. Let `R` be a region given by the signs of the real parts of `e (b,z)` for the roots `b ∈ P` and of the imaginary parts for `b ∈ Q`, `|e| = 1`, such that each root or its negative is in `P` or in `Q`. `R` is open, convex, and has no
mirror point. Fix a real vector `x₀` with `|(b,x₀)| ≥ δ > 0` for all roots (`reg_ex`). For `x ∈ R` choose two elements of `W` that move `x₀` into the closed chambers of the two real parts of `e x`; this gives a direction `v`, one of a finite
number, such that the ray `x + t v` stays in `R` and `Re((b,v) conj (b,x + t v)) ≥ 0` for all roots (`dir_ex`). So the hermitian norm of `w` does not decrease along the ray (`ray_mono`), and `x + v` is in a compact subset of `R`. So `w` is bounded on
bounded parts (`flat_bdd`), `f` is Lipschitz there, and `f` extends continuously to the closure.
(3) The rotated tubes, the tube over the chamber, its image by a simple reflection and the two half regions `Dj` are such regions (`good_Ue`, `good_tube`, `good_Cj`, `good_Dj`).
(4) `wall`. A point of the wall `(α_j,z) = 0` of the closed tube is a limit of points of `Dj ∩ tube` and of `Dj ∩ s_j(tube)`: the closure of a region given by strict inequalities is given by the weak ones if the region is not empty (`closure_Zn`).
So the boundary values of solutions that agree on the intersections agree on the wall.
(5) `expand`. The real and the imaginary part of the boundary values on the closed real chamber are real solutions. A real solution is fixed by its values at the fundamental weights (`two_c`), and a solution that is `0` on the real chamber is `0` on the
tube (`zero_tube`). So `F = ∑_i F(ω_i) p_i` for the basis `p_i` with `p_i(ω_k) = δ_ik` (`basis_ex`). `BV.conj` says that `conj F(conj z)` is a solution also, so the `p_i` commute with the conjugation.
(6) `wall_zero`. Let `F` be `0` at the real points of the closed wall `j`. For a point `z = x + i y` of the wall and of no other wall, the function `ζ ↦ F(x + ζ y)` is a locally uniform limit of holomorphic functions (move into the tube by `ε x₀` and
use the Lipschitz bound), so it is holomorphic on a convex open set that contains `0` and `i`. It is `0` for small real `ζ`, so it is `0` at `i` (`wall_open`). The other points of the wall are limits of such points.
(7) `frame_tube`. The derivative of `(p_i)` at a point of the tube is injective, because there is a solution with each given derivative at the point and it is a combination of the `p_i`.
`unitProof_CLBOUND` puts the parts together.

FIDELITY. This is a support file. It states no printed result. `W` is a finite irreducible Coxeter group; there is no other hypothesis.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLBOUND

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLSOL LINEZ LOC6Z OBEDGE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `w` is a flat vector on `U`: `w` is holomorphic and `dw = Om w`, that is `d_ξ w = ∑_u ((u, ξ)/(u, z)) (u, w) u`, the sum over the positive roots. (`LOC6Z.SolSrc` without a source.) -/
def IsFlat (cs : CoxeterSystem M W) (w : (B → ℂ) → B → ℂ) (U : Set (B → ℂ)) : Prop :=
  ∀ z ∈ U, DifferentiableAt ℂ w z ∧ ∀ ξ, fderiv ℂ w z ξ = Om cs z ξ (w z)

/-- The region given by the signs of real and imaginary parts: `Re (e (b, z)) > 0` for `b ∈ P` and `Im (e (b, z)) > 0` for `b ∈ Q`. -/
def Zn (M : CoxeterMatrix B) (e : ℂ) (P Q : Set (B →₀ ℝ)) : Set (B → ℂ) :=
  {z | (∀ b ∈ P, 0 < (e * pr M b z).re) ∧ ∀ b ∈ Q, 0 < (e * pr M b z).im}

/-- The set of the plan, A3: `Re (e (b, z)) > 0` for each positive root `b`. -/
def Ue (cs : CoxeterSystem M W) (e : ℂ) : Set (B → ℂ) := {z | ∀ u : Lbl cs, IsNonneg u.1 → 0 < (e * pr M u.1 z).re}

/-- The tube `s_j(C + iV)`; it has the wall `H_j` in common with `C + iV`. -/
def Cj (cs : CoxeterSystem M W) (j : B) : Set (B → ℂ) := {z | gC cs (cs.simple j) z ∈ tube M}

/-- The convex set `D_j^±` of HALF (`s = 1` or `s = -1`): `Re (b, z) > 0` for each positive root `b` that is not `α_j`, and `s Im (α_j, z) > 0`. -/
def Dj (cs : CoxeterSystem M W) (s : ℝ) (j : B) : Set (B → ℂ) :=
  {z | (∀ u : Lbl cs, IsNonneg u.1 → u.1 ≠ simpleRoot j → 0 < (pr M u.1 z).re) ∧ 0 < s * (pr M (simpleRoot j) z).im}

/-- BOUND holds on `R`: `R` is open, convex, and has no mirror points; and each solution `f` on `R` has a bounded gradient on each bounded part of `R`, is Lipschitz there, and extends continuously to the closure of `R`. -/
def Good (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Set (B → ℂ)) : Prop :=
  IsOpen R ∧ Convex ℝ R ∧ NoMirror cs R ∧ ∀ f : (B → ℂ) → ℂ, (∀ z ∈ R, IsSol cs χ f z) →
    (∀ r : ℝ, ∃ C : ℝ, ∀ z ∈ R, ‖z‖ ≤ r → ‖fderiv ℂ f z‖ ≤ C) ∧
    (∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L f (R ∩ Metric.closedBall 0 r)) ∧
    ∃ F : (B → ℂ) → ℂ, ContinuousOn F (closure R) ∧ Set.EqOn F f R

/-- `F` gives the boundary values of the solution `f` on `R`: `F` is continuous on the closure of `R` and equal to `f` on `R`. -/
def BV (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Set (B → ℂ)) (F : (B → ℂ) → ℂ) : Prop :=
  (∀ z ∈ R, IsSol cs χ F z) ∧ ContinuousOn F (closure R)

end Def

def UNIT_CLBOUND : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
  ((∀ l : (B → ℂ) →L[ℂ] ℂ, ∃! w : B → ℂ, bil M w = l) ∧
    ∀ U : Set (B → ℂ), IsOpen U → NoMirror cs U → ∀ (f : (B → ℂ) → ℂ) (w : (B → ℂ) → B → ℂ),
      (∀ z ∈ U, IsSol cs χ f z ∧ HasFDerivAt f (bil M (w z)) z) ↔ IsFlat cs w U ∧ ∀ z ∈ U, f z = 2 / ((χ.order : ℂ) + 2) * bil M z (w z)) ∧
  (∀ (e : ℂ) (P Q : Set (B →₀ ℝ)), ‖e‖ = 1 → P ⊆ roots cs → Q ⊆ roots cs → (∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P ∨ b ∈ Q ∨ -b ∈ Q) → Good cs χ (Zn M e P Q)) ∧
  ((∀ e : ℂ, ‖e‖ = 1 → Good cs χ (Ue cs e)) ∧ Good cs χ (tube M) ∧ (∀ j, Good cs χ (Cj cs j)) ∧ ∀ j, ∀ s : ℝ, s = 1 ∨ s = -1 → Good cs χ (Dj cs s j)) ∧
  (∀ j, ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ F₁ F₂ G : (B → ℂ) → ℂ, BV cs χ (tube M) F₁ → BV cs χ (Cj cs j) F₂ → BV cs χ (Dj cs s j) G → Set.EqOn G F₁ (Dj cs s j ∩ tube M) → Set.EqOn G F₂ (Dj cs s j ∩ Cj cs j) →
    ∀ z, pr M (simpleRoot j) z = 0 → (∀ i, 0 ≤ (pr M (simpleRoot i) z).re) → z ∈ closure (tube M) ∧ z ∈ closure (Cj cs j) ∧ z ∈ closure (Dj cs s j) ∧ F₁ z = G z ∧ F₂ z = G z) ∧
  (closure (tube M) = {z | ∀ j, 0 ≤ (pr M (simpleRoot j) z).re} ∧ SolEx cs χ ∧
    ∀ F, BV cs χ (tube M) F → IsRSol cs χ (fun x => (F (re2c x)).re) ∧ IsRSol cs χ (fun x => (F (re2c x)).im)) ∧
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∃ p : B → (B → ℂ) → ℂ, (∀ j, BV cs χ (tube M) (p j)) ∧
    (∀ i j, p j (cv (ω i)) = if i = j then 1 else 0) ∧
    (∀ F, BV cs χ (tube M) F → ∀ z ∈ closure (tube M), F z = ∑ i, F (cv (ω i)) * p i z) ∧
    (∀ z ∈ tube M, (fderiv ℂ (fun y i => p i y) z).IsInvertible) ∧
    (∀ j, ∀ z ∈ closure (tube M), p j (fun i => (starRingEnd ℂ) (z i)) = (starRingEnd ℂ) (p j z)) ∧
    (∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < (p j (re2c x)).re) ∧
    (∀ j, ∀ z ∈ closure (tube M), pr M (simpleRoot j) z = 0 → p j z = 0) ∧
    ∀ j F, BV cs χ (tube M) F → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0) → ∀ z ∈ closure (tube M), F z = F (cv (ω j)) * p j z

end CLBOUND

namespace CLBOUND

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "bil" => LOC6Z.bil

theorem bil_symm (x y : B → ℂ) : bil M x y = bil M y x := by
  rw [LOC6Z.bil_cv, LOC6Z.bil_cv]
  simp only [pr_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [F16.Glue.geometricForm_comm]; ring

theorem bil_vec (u : B →₀ ℝ) (y : B → ℂ) : bil M (cv u) y = pr M u y := by
  rw [bil_symm, LOC6Z.bil_cv, pr_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CLSOL.pr_cv, F16.Glue.geometricForm_comm, mul_comm]

/-- `x ↦ (x, ·)` -/
noncomputable def bilL (M : CoxeterMatrix B) : (B → ℂ) →ₗ[ℂ] ((B → ℂ) →L[ℂ] ℂ) where
  toFun := bil M
  map_add' x y := ContinuousLinearMap.ext fun η => by
    show bil M (x + y) η = bil M x η + bil M y η
    simp only [LOC6Z.bil_cv, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := ContinuousLinearMap.ext fun η => by
    show bil M (c • x) η = c * bil M x η
    simp only [LOC6Z.bil_cv, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

include cs in
theorem bf_nonneg (x : B →₀ ℝ) : 0 ≤ bf x x := by
  by_cases h : x = 0
  · subst h; simp
  · exact (F16.Glue.geometricForm_pos cs x h).le

include cs in
theorem bil_zero {x : B → ℂ} (h : bil M x = 0) : x = 0 := by
  have h1 : LOC6Z.hr M x x = 0 := by
    have h2 := LOC6Z.bil_re (M := M) x (fun i => (starRingEnd ℂ) (x i))
    simp only [Complex.conj_conj] at h2
    rw [← h2, h]; simp
  obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs x
  rw [LOC6Z.hr_vc] at h1
  have a1 := bf_nonneg cs v.1
  have a2 := bf_nonneg cs v.2
  have b1 : v.1 = 0 := by
    by_contra h0
    linarith [F16.Glue.geometricForm_pos cs v.1 h0]
  have b2 : v.2 = 0 := by
    by_contra h0
    linarith [F16.Glue.geometricForm_pos cs v.2 h0]
  funext i
  have : vc cs (toVC cs v) i = (v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I := rfl
  rw [this, b1, b2]; simp

include cs in
theorem bil_inj : Function.Injective (bilL M) := (injective_iff_map_eq_zero _).2 fun _ h => bil_zero cs h

theorem dual_dim : Module.finrank ℂ (B → ℂ) = Module.finrank ℂ ((B → ℂ) →L[ℂ] ℂ) := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := B → ℂ) (F' := ℂ)).finrank_eq]
  exact (Subspace.dual_finrank_eq (K := ℂ) (V := B → ℂ)).symm

/-- `x ↦ (x, ·)` is an isomorphism onto the dual -/
noncomputable def bilE (cs : CoxeterSystem M W) : (B → ℂ) ≃L[ℂ] ((B → ℂ) →L[ℂ] ℂ) :=
  (LinearEquiv.ofBijective (bilL M) ⟨bil_inj cs, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dual_dim).1 (bil_inj cs)⟩).toContinuousLinearEquiv

theorem bilE_apply (x : B → ℂ) : bilE cs x = bil M x := rfl

include cs in
theorem bil_ex (l : (B → ℂ) →L[ℂ] ℂ) : ∃! w : B → ℂ, bil M w = l :=
  ⟨(bilE cs).symm l, (bilE cs).apply_symm_apply l, fun y hy => by rw [← hy, ← bilE_apply cs, ContinuousLinearEquiv.symm_apply_apply]⟩

theorem Om_bil (z ξ x η : B → ℂ) : bil M (LINEZ.Om cs z ξ x) η =
    ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 η / pr M u.1 z * pr M u.1 x else 0 := by
  classical
  rw [LINEZ.Om_apply]
  show bilL M _ η = _
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [map_smul]
    show _ * bil M (cv u.1) η = _
    rw [bil_vec]; ring
  · rw [map_zero]; rfl

theorem pos_bil (hM : IsIrreducible M) (x y : B → ℂ) :
    (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 x * pr M u.1 y else 0) = (χ.order : ℂ) / 2 * bil M x y := by
  have h1 := CLSOL.pos_sum cs (X := ℂ) (fun b => pr M b x * pr M b y) fun u => by simp only [CLSOL.pr_neg, neg_mul_neg]
  have h2 := congrArg (fun v => bilL M v y) (CLSOL.casimirC cs χ hM x)
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at h2
  have h3 : ∀ b : B →₀ ℝ, bilL M (cv b) y = pr M b y := fun b => bil_vec b y
  simp only [h3] at h2
  rw [h1, h2, smul_eq_mul]
  show _ * (_ * bil M x y) = _
  ring

theorem hh2 : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (χ.order + 1))

theorem to_flat {U : Set (B → ℂ)} (hU : IsOpen U) {f : (B → ℂ) → ℂ} {w : (B → ℂ) → B → ℂ} (H : ∀ z ∈ U, IsSol cs χ f z ∧ HasFDerivAt f (bil M (w z)) z) :
    IsFlat cs w U ∧ ∀ z ∈ U, f z = 2 / ((χ.order : ℂ) + 2) * bil M z (w z) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : w =ᶠ[𝓝 z] fun y => (bilE cs).symm (fderiv ℂ f y) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [(H y hy).2.fderiv, ← bilE_apply cs, ContinuousLinearEquiv.symm_apply_apply]
    have hd : DifferentiableAt ℂ (fderiv ℂ f) z := (H z hz).1.1.fderiv.differentiableAt
    have h2 : DifferentiableAt ℂ w z := h1.differentiableAt_iff.2 (((bilE cs).symm : ((B → ℂ) →L[ℂ] ℂ) →L[ℂ] (B → ℂ)).differentiableAt.comp z hd)
    refine ⟨h2, fun ξ => bil_inj cs (ContinuousLinearMap.ext fun η => ?_)⟩
    show bil M _ η = bil M _ η
    have h3 : (fun y => fderiv ℂ f y η) =ᶠ[𝓝 z] fun y => bil M η (w y) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [(H y hy).2.fderiv, bil_symm]
    have h4 : HasFDerivAt (fun y => bil M η (w y)) ((bil M η).comp (fderiv ℂ w z)) z := (bil M η).hasFDerivAt.comp z h2.hasFDerivAt
    have h5 := (H z hz).1.2.self_of_nhds.1 ξ η
    rw [h3.fderiv_eq, h4.fderiv] at h5
    rw [bil_symm, Om_bil]
    refine h5.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [(H z hz).2.fderiv, bil_symm, bil_vec]
  · have h1 := (H z hz).1.2.self_of_nhds.2
    rw [(H z hz).2.fderiv, bil_symm] at h1
    rw [h1]
    have := hh2 cs χ
    field_simp

theorem of_flat (hM : IsIrreducible M) {U : Set (B → ℂ)} (hU : IsOpen U) (hm : CLSOL.NoMirror cs U) {f : (B → ℂ) → ℂ} {w : (B → ℂ) → B → ℂ} (H : IsFlat cs w U)
    (Hf : ∀ z ∈ U, f z = 2 / ((χ.order : ℂ) + 2) * bil M z (w z)) : ∀ z ∈ U, IsSol cs χ f z ∧ HasFDerivAt f (bil M (w z)) z := by
  have hh := hh2 cs χ
  have hg : ∀ z ∈ U, HasFDerivAt f (bil M (w z)) z := fun z hz => by
    have h1 : f =ᶠ[𝓝 z] fun y => 2 / ((χ.order : ℂ) + 2) * bil M y (w y) := by filter_upwards [hU.mem_nhds hz] with y hy using Hf y hy
    have h2 : HasFDerivAt (fun y => bilE cs y) ((bilE cs : (B → ℂ) →L[ℂ] ((B → ℂ) →L[ℂ] ℂ))) z := (bilE cs).hasFDerivAt
    have h3 := (h2.clm_apply (H z hz).1.hasFDerivAt).const_mul (2 / ((χ.order : ℂ) + 2))
    refine HasFDerivAt.congr_of_eventuallyEq ?_ h1
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
    show 2 / ((χ.order : ℂ) + 2) * (bil M z (fderiv ℂ w z ξ) + bil M ξ (w z)) = bil M (w z) ξ
    rw [(H z hz).2 ξ, bil_symm z, Om_bil]
    have h4 : (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 z / pr M u.1 z * pr M u.1 (w z) else 0) = (χ.order : ℂ) / 2 * bil M ξ (w z) := by
      rw [← pos_bil cs χ hM]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [mul_div_cancel_right₀ _ (hm z hz u hu)]
      · rfl
    rw [h4, bil_symm (w z)]
    field_simp
  intro z hz
  refine ⟨⟨CLSOL.AN.analyticAt_fd (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt) (hU.mem_nhds hz), ?_⟩, hg z hz⟩
  filter_upwards [hU.mem_nhds hz] with y hy
  refine ⟨fun ξ η => ?_, ?_⟩
  · have h3 : (fun y => fderiv ℂ f y η) =ᶠ[𝓝 y] fun y => bil M η (w y) := by
      filter_upwards [hU.mem_nhds hy] with x hx
      rw [(hg x hx).fderiv, bil_symm]
    have h4 : HasFDerivAt (fun y => bil M η (w y)) ((bil M η).comp (fderiv ℂ w y)) y := (bil M η).hasFDerivAt.comp y (H y hy).1.hasFDerivAt
    rw [h3.fderiv_eq, h4.fderiv]
    show bil M η (fderiv ℂ w y ξ) = _
    rw [(H y hy).2, bil_symm, Om_bil]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [(hg y hy).fderiv, bil_symm (w y), bil_vec]
  · rw [(hg y hy).fderiv, bil_symm, Hf y hy]
    field_simp

/-- a solution on `U` has a flat gradient vector -/
theorem grad_ex {U : Set (B → ℂ)} (hU : IsOpen U) {f : (B → ℂ) → ℂ} (H : ∀ z ∈ U, IsSol cs χ f z) :
    ∃ w : (B → ℂ) → B → ℂ, IsFlat cs w U ∧ ∀ z ∈ U, HasFDerivAt f (bil M (w z)) z := by
  have h : ∀ z ∈ U, HasFDerivAt f (bil M ((bilE cs).symm (fderiv ℂ f z))) z := fun z hz => by
    rw [← bilE_apply cs, ContinuousLinearEquiv.apply_symm_apply]; exact (H z hz).1.differentiableAt.hasFDerivAt
  exact ⟨fun z => (bilE cs).symm (fderiv ℂ f z), (to_flat cs χ hU fun z hz => ⟨H z hz, h z hz⟩).1, h⟩

end Bridge

end CLBOUND

namespace CLBOUND

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Bound

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "bil" => LOC6Z.bil

local notation "nrm" => LOC6Z.nrm

theorem roots_fin : (roots cs).Finite := F73.RootApi.roots_finite cs

theorem isOpen_Zn {e : ℂ} {P Q : Set (B →₀ ℝ)} (hP : P.Finite) (hQ : Q.Finite) : IsOpen (Zn M e P Q) := by
  have : Zn M e P Q = (⋂ b ∈ P, {z | 0 < (e * pr M b z).re}) ∩ ⋂ b ∈ Q, {z | 0 < (e * pr M b z).im} := by ext; simp [Zn]
  rw [this]
  exact (hP.isOpen_biInter fun b _ => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul (pr M b).continuous))).inter
    (hQ.isOpen_biInter fun b _ => isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_const.mul (pr M b).continuous)))

theorem pr_comb (e : ℂ) (b : B →₀ ℝ) (x y : B → ℂ) (s t : ℝ) : e * pr M b (s • x + t • y) = (s : ℂ) * (e * pr M b x) + (t : ℂ) * (e * pr M b y) := by
  have : s • x + t • y = (s : ℂ) • x + (t : ℂ) • y := by ext i; simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem comb_pos {a c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ha : 0 < a) (hc : 0 < c) : 0 < s * a + t * c := by
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    rw [← h, this]; linarith
  · have := mul_pos h ha
    have := mul_nonneg ht hc.le
    linarith

theorem convex_Zn (e : ℂ) (P Q : Set (B →₀ ℝ)) : Convex ℝ (Zn M e P Q) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [pr_comb, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact comb_pos hs ht hst (hx.1 b hb) (hy.1 b hb)
  · rw [pr_comb, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact comb_pos hs ht hst (hx.2 b hb) (hy.2 b hb)

theorem noMirror_Zn {e : ℂ} {P Q : Set (B →₀ ℝ)} (hc : ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P ∨ b ∈ Q ∨ -b ∈ Q) : CLSOL.NoMirror cs (Zn M e P Q) := fun z hz u hu h0 => by
  have h1 : pr M (-u.1) z = 0 := by rw [CLSOL.pr_neg, h0, neg_zero]
  rcases hc _ (LINEZ.pos_root cs hu) with h | h | h | h
  · have := hz.1 _ h; rw [h0] at this; simp at this
  · have := hz.1 _ h; rw [h1] at this; simp at this
  · have := hz.2 _ h; rw [h0] at this; simp at this
  · have := hz.2 _ h; rw [h1] at this; simp at this

/-- the closure of a region that is not empty: the weak inequalities -/
theorem closure_Zn {e : ℂ} {P Q : Set (B →₀ ℝ)} {v : B → ℂ} (hv : v ∈ Zn M e P Q) :
    closure (Zn M e P Q) = {z | (∀ b ∈ P, 0 ≤ (e * pr M b z).re) ∧ ∀ b ∈ Q, 0 ≤ (e * pr M b z).im} := by
  refine Set.Subset.antisymm (closure_minimal (fun z hz => ⟨fun b hb => (hz.1 b hb).le, fun b hb => (hz.2 b hb).le⟩) ?_) fun z hz => ?_
  · have : {z | (∀ b ∈ P, 0 ≤ (e * pr M b z).re) ∧ ∀ b ∈ Q, 0 ≤ (e * pr M b z).im} = (⋂ b ∈ P, {z | 0 ≤ (e * pr M b z).re}) ∩ ⋂ b ∈ Q, {z | 0 ≤ (e * pr M b z).im} := by ext; simp
    rw [this]
    exact (isClosed_biInter fun b _ => isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.mul (pr M b).continuous))).inter
      (isClosed_biInter fun b _ => isClosed_le continuous_const (Complex.continuous_im.comp (continuous_const.mul (pr M b).continuous)))
  · have h1 : Tendsto (fun t : ℝ => (1 : ℝ) • z + t • v) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => (1 : ℝ) • z + t • v := continuous_const.add (continuous_id.smul continuous_const)
      exact (this.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ⟨fun b hb => ?_, fun b hb => ?_⟩)
    · rw [pr_comb, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, one_mul]
      exact add_pos_of_nonneg_of_pos (hz.1 b hb) (mul_pos ht (hv.1 b hb))
    · rw [pr_comb, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, one_mul]
      exact add_pos_of_nonneg_of_pos (hz.2 b hb) (mul_pos ht (hv.2 b hb))

/-- LOC-6 step 1 for the regions given by signs -/
theorem dir_ex {x₀ : B →₀ ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ b ∈ roots cs, δ ≤ |bf b x₀|) {e : ℂ} (he : ‖e‖ = 1) {P Q : Set (B →₀ ℝ)} (hP : P ⊆ roots cs) (hQ : Q ⊆ roots cs)
    {x : B → ℂ} (hx : x ∈ Zn M e P Q) :
    ∃ q : W × W, ∀ t : ℝ, 0 ≤ t → x + (t : ℂ) • LOC6Z.dir cs x₀ e q ∈ Zn M e P Q ∧
      (∀ b ∈ P, t * δ ≤ (e * pr M b (x + (t : ℂ) • LOC6Z.dir cs x₀ e q)).re) ∧ (∀ b ∈ Q, t * δ ≤ (e * pr M b (x + (t : ℂ) • LOC6Z.dir cs x₀ e q)).im) ∧
      ∀ b ∈ roots cs, 0 ≤ (pr M b (LOC6Z.dir cs x₀ e q) * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • LOC6Z.dir cs x₀ e q))).re := by
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; exact zero_ne_one he
  obtain ⟨y, hy⟩ := LINEZ.vc_surj cs (e • x)
  obtain ⟨w1, h1⟩ := LOC6Z.chamber cs x₀ y.1
  obtain ⟨w2, h2⟩ := LOC6Z.chamber cs x₀ y.2
  refine ⟨(w1, w2), fun t ht => ?_⟩
  set v := LOC6Z.dir cs x₀ e (w1, w2) with hv
  have p1 : ∀ b, e * pr M b x = (bf b y.1 : ℂ) + (bf b y.2 : ℂ) * Complex.I := fun b => by
    rw [← smul_eq_mul, ← map_smul, ← hy, pr_vc]
  have p2 : ∀ b, e * pr M b v = (bf b (σ w1 x₀) : ℂ) + (bf b (σ w2 x₀) : ℂ) * Complex.I := fun b => by
    rw [hv, LOC6Z.dir, map_smul, smul_eq_mul, mul_inv_cancel_left₀ he0, pr_vc]
  have p3 : ∀ b, e * pr M b (x + (t : ℂ) • v) = ((bf b y.1 + t * bf b (σ w1 x₀) : ℝ) : ℂ) + ((bf b y.2 + t * bf b (σ w2 x₀) : ℝ) : ℂ) * Complex.I := fun b => by
    rw [map_add, map_smul, mul_add, p1, smul_eq_mul, mul_left_comm, p2]; push_cast; ring
  have hre : ∀ a c : ℝ, ((a : ℂ) + (c : ℂ) * Complex.I).re = a := fun a c => by simp
  have him : ∀ a c : ℝ, ((a : ℂ) + (c : ℂ) * Complex.I).im = c := fun a c => by simp
  have hge : ∀ (w' : W), ∀ b ∈ roots cs, δ ≤ |bf b (σ w' x₀)| := fun w' b hb => by
    rw [LOC6Z.act_adj]; exact h0 _ (F16.Glue.geometricRepresentation_mem_roots cs _ hb)
  have key : ∀ (w' : W) (y' : B →₀ ℝ), (∀ b ∈ roots cs, 0 ≤ bf b y' * bf b (σ w' x₀)) → ∀ b ∈ roots cs, 0 < bf b y' → t * δ ≤ t * bf b (σ w' x₀) := fun w' y' h b hb h3 => by
    have h5 : 0 ≤ bf b (σ w' x₀) := nonneg_of_mul_nonneg_right (h b hb) h3
    have h6 := hge w' b hb
    rw [abs_of_nonneg h5] at h6
    exact mul_le_mul_of_nonneg_left h6 ht
  have hPp : ∀ b ∈ P, 0 < bf b y.1 ∧ t * δ ≤ t * bf b (σ w1 x₀) := fun b hb => by
    have h3 := hx.1 b hb
    rw [p1, hre] at h3
    exact ⟨h3, key w1 y.1 h1 b (hP hb) h3⟩
  have hQp : ∀ b ∈ Q, 0 < bf b y.2 ∧ t * δ ≤ t * bf b (σ w2 x₀) := fun b hb => by
    have h3 := hx.2 b hb
    rw [p1, him] at h3
    exact ⟨h3, key w2 y.2 h2 b (hQ hb) h3⟩
  have h7 := mul_nonneg ht hδ.le
  refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rw [p3, hre]; linarith [(hPp b hb).1, (hPp b hb).2]
  · rw [p3, him]; linarith [(hQp b hb).1, (hQp b hb).2]
  · rw [p3, hre]; linarith [(hPp b hb).1, (hPp b hb).2]
  · rw [p3, him]; linarith [(hQp b hb).1, (hQp b hb).2]
  · have a1 : pr M b v * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • v)) = (e * pr M b v) * (starRingEnd ℂ) (e * pr M b (x + (t : ℂ) • v)) := by
      have : e * (starRingEnd ℂ) e = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
      rw [map_mul]
      linear_combination -(pr M b v * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • v))) * this
    rw [a1, p2, p3]
    have b1 := h1 b hb
    have b2 := h2 b hb
    simp [Complex.mul_re]
    nlinarith [mul_nonneg ht (sq_nonneg (bf b (σ w1 x₀))), mul_nonneg ht (sq_nonneg (bf b (σ w2 x₀)))]

/-- the norm of a flat vector does not decrease along the ray -/
theorem ray_mono {w : (B → ℂ) → B → ℂ} {R : Set (B → ℂ)} (hw : IsFlat cs w R) {x v : B → ℂ} (hs : ∀ t : ℝ, 0 ≤ t → x + (t : ℂ) • v ∈ R)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ b ∈ roots cs, 0 ≤ (pr M b v * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • v))).re) : nrm M (w x) ≤ nrm M (w (x + v)) := by
  let γ : ℝ → B → ℂ := fun t => w (x + (t : ℂ) • v)
  have hγ : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (LINEZ.Om cs (x + (t : ℂ) • v) v (γ t)) t := fun t ht => by
    obtain ⟨h1, h2⟩ := hw _ (hs t ht)
    rw [← h2 v]
    have h3 : HasDerivAt (fun t : ℝ => x + (t : ℂ) • v) v t := by
      have h4 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      simpa using (h4.smul_const v).const_add x
    exact (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h3
  have h1 : MonotoneOn (fun t => LOC6Z.hr M (γ t) (γ t)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (LOC6Z.hr_deriv (hγ t ht.1)).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (LOC6Z.hr_deriv (hγ t ht.1.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(LOC6Z.hr_deriv (hγ t ht.1.le)).deriv]
      exact mul_nonneg zero_le_two (LOC6Z.Om_nonneg cs (hv t ht.1.le) _)
  have h2 := h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h3 : γ 0 = w x := by simp [γ]
  have h4 : γ 1 = w (x + v) := by simp [γ]
  simp only [h3, h4] at h2
  exact Real.sqrt_le_sqrt h2

/-- **the bound**: a flat vector on a region given by signs is bounded on bounded parts -/
theorem flat_bdd {x₀ : B →₀ ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ b ∈ roots cs, δ ≤ |bf b x₀|) {e : ℂ} (he : ‖e‖ = 1) {P Q : Set (B →₀ ℝ)} (hP : P ⊆ roots cs) (hQ : Q ⊆ roots cs)
    {w : (B → ℂ) → B → ℂ} (hw : IsFlat cs w (Zn M e P Q)) (r : ℝ) : ∃ C : ℝ, ∀ x ∈ Zn M e P Q, ‖x‖ ≤ r → nrm M (w x) ≤ C := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ q, ‖LOC6Z.dir cs x₀ e q‖ ≤ c := by
    obtain ⟨q, hq⟩ := Finite.exists_max fun q => ‖LOC6Z.dir cs x₀ e q‖
    exact ⟨_, hq⟩
  let K : Set (B → ℂ) := {z | (∀ b ∈ P, δ ≤ (e * pr M b z).re) ∧ ∀ b ∈ Q, δ ≤ (e * pr M b z).im} ∩ Metric.closedBall 0 (r + c)
  have hK : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_left ?_
    have : {z | (∀ b ∈ P, δ ≤ (e * pr M b z).re) ∧ ∀ b ∈ Q, δ ≤ (e * pr M b z).im} = (⋂ b ∈ P, {z | δ ≤ (e * pr M b z).re}) ∩ ⋂ b ∈ Q, {z | δ ≤ (e * pr M b z).im} := by ext; simp
    rw [this]
    exact (isClosed_biInter fun b _ => isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.mul (pr M b).continuous))).inter
      (isClosed_biInter fun b _ => isClosed_le continuous_const (Complex.continuous_im.comp (continuous_const.mul (pr M b).continuous)))
  have hKR : K ⊆ Zn M e P Q := fun z hz => ⟨fun b hb => hδ.trans_le (hz.1.1 b hb), fun b hb => hδ.trans_le (hz.1.2 b hb)⟩
  have hwc : ContinuousOn w K := fun z hz => (hw z (hKR hz)).1.continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (LOC6Z.nrm_cont (M := M) |>.comp_continuousOn hwc)
  refine ⟨A, fun x hx hxr => ?_⟩
  obtain ⟨q, hq⟩ := dir_ex cs hδ h0 he hP hQ hx
  refine (ray_mono cs hw (fun t ht => (hq t ht).1) fun t ht => (hq t ht).2.2.2).trans ((le_abs_self _).trans (hA _ ⟨?_, ?_⟩))
  · have h4 := hq 1 zero_le_one
    have h5 : x + ((1 : ℝ) : ℂ) • LOC6Z.dir cs x₀ e q = x + LOC6Z.dir cs x₀ e q := by simp
    rw [h5, one_mul] at h4
    exact ⟨h4.2.1, h4.2.2.1⟩
  · rw [mem_closedBall_zero_iff]; exact norm_add_le_of_le hxr (hc q)

include χ in
/-- a real vector on no mirror, with a lower bound -/
theorem reg_ex (hM : IsIrreducible M) : ∃ (x₀ : B →₀ ℝ) (δ : ℝ), 0 < δ ∧ (∀ b ∈ roots cs, δ ≤ |bf b x₀|) ∧ (∀ b ∈ roots cs, IsNonneg b → 0 < bf b x₀) ∧ ∀ i, bf (simpleRoot i) x₀ = 1 := by
  obtain ⟨ω, -, -, hω, -⟩ := CLHALF.ex_forget cs χ hM
  let x₀ : B →₀ ℝ := ∑ j, ω j
  have h1 : ∀ i, bf (simpleRoot i) x₀ = 1 := fun i => by
    rw [map_sum, Finset.sum_eq_single i, hω i i, ite_eq_left rfl]
    · intro j _ hj; rw [hω j i, ite_eq_right (Ne.symm hj)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∀ b ∈ roots cs, IsNonneg b → 0 < bf b x₀ := fun b hb hn => by
    have h3 : bf b x₀ = ∑ i, b i := by
      rw [F16.Glue.geometricForm_comm, form_sum x₀ b]
      exact Finset.sum_congr rfl fun i _ => by rw [F16.Glue.geometricForm_comm, h1, one_mul]
    rw [h3]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hn i) fun h4 => ?_
    have h5 : b = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i).1 h4.symm i (Finset.mem_univ i)
    have h6 := F73.RootApi.form_root_self cs hb
    rw [h5] at h6; simp at h6
  have h3 : ∀ b ∈ roots cs, 0 < |bf b x₀| := fun b hb => by
    rcases (F73.Bridge.root_nonneg_or_nonpos cs hb).1 with h | h
    · exact abs_pos.2 (h2 b hb h).ne'
    · have h4 : -b ∈ roots cs := (CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs ((CLSOL.mem_RR cs).2 hb))
      have h5 := h2 (-b) h4 fun i => by simpa using h i
      rw [map_neg, LinearMap.neg_apply] at h5
      exact abs_pos.2 (by linarith : bf b x₀ < 0).ne
  obtain ⟨δ, hδ, h4⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ roots cs, δ ≤ |bf b x₀| := by
    rcases (roots cs).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun b hb => by rw [h] at hb; exact absurd hb (Set.notMem_empty _)⟩
    · obtain ⟨b, hb, h5⟩ := Set.exists_min_image (roots cs) (fun b => |bf b x₀|) (roots_fin cs) h
      exact ⟨_, h3 b hb, h5⟩
  exact ⟨x₀, δ, hδ, h4, h2, h1⟩

/-- **BOUND on a region given by signs** -/
theorem good_Zn (hM : IsIrreducible M) {e : ℂ} (he : ‖e‖ = 1) {P Q : Set (B →₀ ℝ)} (hP : P ⊆ roots cs) (hQ : Q ⊆ roots cs) (hc : ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P ∨ b ∈ Q ∨ -b ∈ Q) :
    Good cs χ (Zn M e P Q) := by
  have hO : IsOpen (Zn M e P Q) := isOpen_Zn ((roots_fin cs).subset hP) ((roots_fin cs).subset hQ)
  refine ⟨hO, convex_Zn e P Q, noMirror_Zn cs hc, fun f hf => ?_⟩
  obtain ⟨w, hw, hg⟩ := grad_ex cs χ hO hf
  obtain ⟨x₀, δ, hδ, h0, -, -⟩ := reg_ex cs χ hM
  obtain ⟨c, hc0, hc⟩ := LOC6Z.nrm_le (M := M)
  have h1 : ∀ r : ℝ, ∃ C : ℝ, ∀ z ∈ Zn M e P Q, ‖z‖ ≤ r → ‖fderiv ℂ f z‖ ≤ C := fun r => by
    obtain ⟨C, hC⟩ := flat_bdd cs hδ h0 he hP hQ hw r
    refine ⟨2 * max C 0 * c, fun z hz hr => ?_⟩
    rw [(hg z hz).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => (LOC6Z.bil_bound cs _ _).trans ?_
    have h2 := (hC z hz hr).trans (le_max_left C 0)
    have h3 := hc fun i => (starRingEnd ℂ) (η i)
    have h4 : ‖fun i => (starRingEnd ℂ) (η i)‖ = ‖η‖ := by simp [Pi.norm_def]
    rw [h4] at h3
    calc _ ≤ 2 * max C 0 * (c * ‖η‖) := mul_le_mul (by linarith) h3 (LOC6Z.nrm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : ∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L f (Zn M e P Q ∩ Metric.closedBall 0 r) := fun r => by
    obtain ⟨C, hC⟩ := h1 r
    refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℂ) (fun x hx => (hg x hx.1).hasFDerivWithinAt) (fun x hx => ?_) ((convex_Zn e P Q).inter (convex_closedBall _ _))⟩
    have h3 := hC x hx.1 (mem_closedBall_zero_iff.1 hx.2)
    rw [(hg x hx.1).fderiv] at h3
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact h3.trans (Real.le_coe_toNNReal C)
  exact ⟨h1, h2, LOC6Z.extends_cl h2 fun x hx => (hg x hx).continuousAt.continuousWithinAt⟩

end Bound

end CLBOUND

namespace CLBOUND

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

section Regions

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- the positive roots as a set -/
def PR (cs : CoxeterSystem M W) : Set (B →₀ ℝ) := {b | b ∈ roots cs ∧ IsNonneg b}

theorem PR_lbl {b : B →₀ ℝ} (hb : b ∈ PR cs) : ∃ u : Lbl cs, u.1 = b ∧ IsNonneg u.1 := ⟨⟨b, (F16.CpfApi.mem_aPos cs b).2 (Or.inl hb)⟩, rfl, hb.2⟩

theorem lbl_PR {u : Lbl cs} (hu : IsNonneg u.1) : u.1 ∈ PR cs := ⟨LINEZ.pos_root cs hu, hu⟩

theorem simple_PR (i : B) : simpleRoot i ∈ PR cs := ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => by
  by_cases h : i = j
  · subst h; simp [simpleRoot]
  · simp [simpleRoot, h]⟩

theorem neg_root {b : B →₀ ℝ} (hb : b ∈ roots cs) : -b ∈ roots cs := (CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs ((CLSOL.mem_RR cs).2 hb))

theorem PR_or {b : B →₀ ℝ} (hb : b ∈ roots cs) : b ∈ PR cs ∨ -b ∈ PR cs := by
  rcases (F73.Bridge.root_nonneg_or_nonpos cs hb).1 with h | h
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨neg_root cs hb, fun i => by simpa using h i⟩

theorem pr_sum (b : B →₀ ℝ) (z : B → ℂ) : pr M b z = ∑ j, ((b j : ℝ) : ℂ) * pr M (simpleRoot j) z := by
  simp only [CLFOLDOPP.pr_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F73.RootApi.form_eq_sum]; push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pr_sum_re (b : B →₀ ℝ) (z : B → ℂ) : (pr M b z).re = ∑ j, b j * (pr M (simpleRoot j) z).re := by
  rw [pr_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

theorem pr_smulr (c : ℝ) (b : B →₀ ℝ) (z : B → ℂ) : pr M (c • b) z = (c : ℂ) * pr M b z := by
  rw [pr_apply, pr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; push_cast; ring

include cs in
theorem simple_one (j : B) : bf (simpleRoot j) (simpleRoot j) = 1 := F73.RootApi.form_root_self cs (F16.Glue.simpleRoot_mem_roots cs j)

theorem sj_apply (j : B) (y : B →₀ ℝ) : σ (cs.simple j) y = y - (2 * bf (simpleRoot j) y) • simpleRoot j := by
  rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply]

theorem sj_PR {j : B} {b : B →₀ ℝ} (hb : b ∈ PR cs) (hne : b ≠ simpleRoot j) : σ (cs.simple j) b ∈ PR cs := by
  have h1 : σ (cs.simple j) b ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs _ hb.1
  refine (PR_or cs h1).resolve_right fun h2 => hne ?_
  have h3 : ∀ i, i ≠ j → b i = 0 := fun i hi => by
    have h4 := h2.2 i
    rw [sj_apply] at h4
    simp [simpleRoot, Ne.symm hi] at h4
    exact le_antisymm h4 (hb.2 i)
  have h5 : b = b j • simpleRoot j := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [simpleRoot]
    · rw [h3 i hi]; simp [simpleRoot, Ne.symm hi]
  have h6 := F73.RootApi.form_root_self cs hb.1
  rw [h5] at h6
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, simple_one cs, mul_one] at h6
  have h7 : b j = 1 := by
    have h8 := hb.2 j
    have h9 : (b j - 1) * (b j + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h9 with h | h <;> linarith
  rw [h5, h7, one_smul]

theorem sj_inv (j : B) (y : B →₀ ℝ) : σ (cs.simple j) (σ (cs.simple j) y) = y := by
  have := LINEZ.sg_inv cs (cs.simple j) y
  rwa [cs.inv_simple] at this

theorem pr_sj (j : B) (u : B →₀ ℝ) (z : B → ℂ) : pr M u (LINEZ.gC cs (cs.simple j) z) = pr M (σ (cs.simple j) u) z := by
  have := LINEZ.pr_gC cs (cs.simple j) (σ (cs.simple j) u) z
  rwa [sj_inv] at this

/-- `s_j` fixes the points of its complex wall -/
theorem wall_fix (j : B) {z : B → ℂ} (h0 : pr M (simpleRoot j) z = 0) : LINEZ.gC cs (cs.simple j) z = z := by
  obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
  rw [pr_vc] at h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  rw [LINEZ.gC_vc, smul_toVC]
  congr 2
  exact Prod.ext (by show σ (cs.simple j) v.1 = v.1; rw [sj_apply, h1]; simp) (by show σ (cs.simple j) v.2 = v.2; rw [sj_apply, h2]; simp)

theorem Ue_eq (e : ℂ) : Ue cs e = Zn M e (PR cs) ∅ := by
  ext z
  refine ⟨fun h => ⟨fun b hb => ?_, fun b hb => absurd hb (Set.notMem_empty _)⟩, fun h u hu => h.1 _ (lbl_PR cs hu)⟩
  obtain ⟨u, rfl, hu⟩ := PR_lbl cs hb
  exact h u hu

theorem re_pos {b : B →₀ ℝ} (hb : b ∈ PR cs) {z : B → ℂ} (hz : ∀ j, 0 < (pr M (simpleRoot j) z).re) : 0 < (pr M b z).re := by
  rw [pr_sum_re]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_nonneg (hb.2 j) (hz j).le) fun h => ?_
  have h4 : b = 0 := Finsupp.ext fun j =>
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hb.2 j) (hz j).le).1 h.symm j (Finset.mem_univ j))).resolve_right (hz j).ne'
  have h6 := F73.RootApi.form_root_self cs hb.1
  rw [h4] at h6; simp at h6

theorem re_nonneg {b : B →₀ ℝ} (hb : b ∈ PR cs) {z : B → ℂ} (hz : ∀ j, 0 ≤ (pr M (simpleRoot j) z).re) : 0 ≤ (pr M b z).re := by
  rw [pr_sum_re]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hb.2 j) (hz j)

theorem tube_eq : tube M = Zn M 1 (PR cs) ∅ := by
  ext z
  refine ⟨fun h => ⟨fun b hb => by rw [one_mul]; exact re_pos cs hb h, fun b hb => absurd hb (Set.notMem_empty _)⟩, fun h j => ?_⟩
  have := h.1 _ (simple_PR cs j)
  rwa [one_mul] at this

theorem Cj_eq (j : B) : Cj cs j = Zn M 1 (σ (cs.simple j) '' PR cs) ∅ := by
  ext z
  show LINEZ.gC cs (cs.simple j) z ∈ tube M ↔ _
  rw [tube_eq cs]
  refine ⟨fun h => ⟨?_, fun b hb => absurd hb (Set.notMem_empty _)⟩, fun h => ⟨fun b hb => ?_, fun b hb => absurd hb (Set.notMem_empty _)⟩⟩
  · rintro _ ⟨b, hb, rfl⟩
    have := h.1 b hb
    rwa [pr_sj] at this
  · rw [pr_sj]; exact h.1 _ ⟨b, hb, rfl⟩

theorem Dj_eq (s : ℝ) (j : B) : Dj cs s j = Zn M 1 (PR cs \ {simpleRoot j}) {s • simpleRoot j} := by
  ext z
  refine ⟨fun h => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun h => ⟨fun u hu hne => ?_, ?_⟩⟩
  · obtain ⟨u, rfl, hu⟩ := PR_lbl cs hb.1
    rw [one_mul]; exact h.1 u hu fun h' => hb.2 h'
  · rw [Set.mem_singleton_iff.1 hb, one_mul, pr_smulr, Complex.im_ofReal_mul]; exact h.2
  · have := h.1 _ ⟨lbl_PR cs hu, fun h' => hne h'⟩
    rwa [one_mul] at this
  · have := h.2 _ (Set.mem_singleton _)
    rwa [one_mul, pr_smulr, Complex.im_ofReal_mul] at this

theorem Zn_inter (e : ℂ) (P Q P' Q' : Set (B →₀ ℝ)) : Zn M e P Q ∩ Zn M e P' Q' = Zn M e (P ∪ P') (Q ∪ Q') := by
  ext z
  refine ⟨fun h => ⟨fun b hb => hb.elim (h.1.1 b) (h.2.1 b), fun b hb => hb.elim (h.1.2 b) (h.2.2 b)⟩, fun h => ⟨⟨fun b hb => h.1 b (Or.inl hb), fun b hb => h.2 b (Or.inl hb)⟩, fun b hb => h.1 b (Or.inr hb), fun b hb => h.2 b (Or.inr hb)⟩⟩

theorem good_Ue (hM : IsIrreducible M) {e : ℂ} (he : ‖e‖ = 1) : Good cs χ (Ue cs e) := by
  rw [Ue_eq]
  exact good_Zn cs χ hM he (fun b hb => hb.1) (Set.empty_subset _) fun b hb => (PR_or cs hb).elim Or.inl fun h => Or.inr (Or.inl h)

theorem good_tube (hM : IsIrreducible M) : Good cs χ (tube M) := by
  rw [tube_eq cs]
  exact good_Zn cs χ hM (by simp) (fun b hb => hb.1) (Set.empty_subset _) fun b hb => (PR_or cs hb).elim Or.inl fun h => Or.inr (Or.inl h)

theorem good_Cj (hM : IsIrreducible M) (j : B) : Good cs χ (Cj cs j) := by
  rw [Cj_eq]
  refine good_Zn cs χ hM (by simp) ?_ (Set.empty_subset _) fun b hb => ?_
  · rintro _ ⟨b, hb, rfl⟩; exact F16.Glue.geometricRepresentation_mem_roots cs _ hb.1
  · rcases PR_or cs (F16.Glue.geometricRepresentation_mem_roots cs (cs.simple j) hb) with h | h
    · exact Or.inl ⟨_, h, sj_inv cs j b⟩
    · exact Or.inr (Or.inl ⟨_, h, by rw [map_neg, sj_inv]⟩)

theorem s_root {s : ℝ} (hs : s = 1 ∨ s = -1) (j : B) : s • simpleRoot j ∈ roots cs := by
  rcases hs with rfl | rfl
  · rw [one_smul]; exact F16.Glue.simpleRoot_mem_roots cs j
  · rw [neg_one_smul]; exact neg_root cs (F16.Glue.simpleRoot_mem_roots cs j)

theorem good_Dj (hM : IsIrreducible M) (j : B) {s : ℝ} (hs : s = 1 ∨ s = -1) : Good cs χ (Dj cs s j) := by
  rw [Dj_eq]
  refine good_Zn cs χ hM (by simp) (fun b hb => hb.1.1) (fun b hb => by rw [Set.mem_singleton_iff.1 hb]; exact s_root cs hs j) ?_
  have key : simpleRoot j ∈ ({s • simpleRoot j} : Set (B →₀ ℝ)) ∨ -simpleRoot j ∈ ({s • simpleRoot j} : Set (B →₀ ℝ)) := by
    rcases hs with rfl | rfl
    · left; simp
    · right; simp
  intro b hb
  rcases PR_or cs hb with h | h
  · by_cases h' : b = simpleRoot j
    · subst h'; exact Or.inr (Or.inr key)
    · exact Or.inl ⟨h, h'⟩
  · by_cases h' : -b = simpleRoot j
    · have h2 : b = -simpleRoot j := by rw [← h', neg_neg]
      rw [h2, neg_neg]; exact Or.inr (Or.inr key.symm)
    · exact Or.inr (Or.inl ⟨h, h'⟩)

theorem cv_re (u v : B →₀ ℝ) : (pr M u (cv v)).re = bf u v := by rw [CLSOL.pr_cv, Complex.ofReal_re]

include cs χ in
theorem closure_tube (hM : IsIrreducible M) : closure (tube M) = {z | ∀ j, 0 ≤ (pr M (simpleRoot j) z).re} := by
  obtain ⟨x₀, -, -, -, -, h1⟩ := reg_ex cs χ hM
  have h2 : tube M = Zn M 1 (Set.range simpleRoot) ∅ := by ext z; simp [Zn, tube]
  have h3 : (cv x₀ : B → ℂ) ∈ Zn M 1 (Set.range simpleRoot) ∅ := by
    rw [← h2]; intro j; rw [cv_re, h1]; exact one_pos
  rw [h2, closure_Zn h3]
  ext z; simp

include χ in
theorem closure_Dj_tube (hM : IsIrreducible M) (j : B) {s : ℝ} (hs : s = 1 ∨ s = -1) {z : B → ℂ} (h0 : pr M (simpleRoot j) z = 0) (hz : ∀ i, 0 ≤ (pr M (simpleRoot i) z).re) :
    z ∈ closure (Dj cs s j ∩ tube M) ∧ z ∈ closure (Dj cs s j ∩ Cj cs j) := by
  obtain ⟨x₀, -, -, -, h2, h1⟩ := reg_ex cs χ hM
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have p1 : ∀ (b x : B →₀ ℝ), pr M b (cv x + (Complex.I * s) • cv (simpleRoot j)) = (bf b x : ℂ) + (s * bf b (simpleRoot j) : ℝ) * Complex.I := fun b x => by
    rw [map_add, map_smul, CLSOL.pr_cv, CLSOL.pr_cv, smul_eq_mul]; push_cast; ring
  have hre : ∀ a c : ℝ, ((a : ℂ) + (c : ℂ) * Complex.I).re = a := fun a c => by simp
  have him : ∀ a c : ℝ, ((a : ℂ) + (c : ℂ) * Complex.I).im = c := fun a c => by simp
  have hw : ∀ b ∈ PR cs, 0 ≤ (pr M b z).re := fun b hb => re_nonneg cs hb hz
  constructor
  · rw [Dj_eq, tube_eq cs, Zn_inter]
    rw [closure_Zn (v := cv x₀ + (Complex.I * s) • cv (simpleRoot j))]
    · refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rw [one_mul]; exact hw b (hb.elim (fun h => h.1) id)
      · rw [Set.union_empty, Set.mem_singleton_iff] at hb
        rw [hb, one_mul, pr_smulr, h0]; simp
    · refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · have hb' : b ∈ PR cs := hb.elim (fun h => h.1) id
        rw [one_mul, p1, hre]; exact h2 b hb'.1 hb'.2
      · rw [Set.union_empty, Set.mem_singleton_iff] at hb
        rw [hb, one_mul, p1, him, map_smul, LinearMap.smul_apply, simple_one cs, smul_eq_mul, mul_one, hss]; exact one_pos
  · rw [Dj_eq, Cj_eq, Zn_inter]
    rw [closure_Zn (v := cv (σ (cs.simple j) x₀) + (Complex.I * s) • cv (simpleRoot j))]
    · refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rw [one_mul]
        rcases hb with h | ⟨b, h, rfl⟩
        · exact hw b h.1
        · have h3 := pr_sj cs j b z
          rw [← h3, wall_fix cs j h0]; exact hw b h
      · rw [Set.union_empty, Set.mem_singleton_iff] at hb
        rw [hb, one_mul, pr_smulr, h0]; simp
    · have h5 : ∀ b ∈ PR cs, 0 < bf (σ (cs.simple j) b) (σ (cs.simple j) x₀) := fun b hb => by
        rw [F16.Glue.geometricForm_geometricRepresentation]; exact h2 b hb.1 hb.2
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rw [one_mul, p1, hre]
        rcases hb with h | ⟨b, h, rfl⟩
        · have := h5 _ (sj_PR cs h.1 fun h' => h.2 h')
          rwa [sj_inv] at this
        · exact h5 b h
      · rw [Set.union_empty, Set.mem_singleton_iff] at hb
        rw [hb, one_mul, p1, him, map_smul, LinearMap.smul_apply, simple_one cs, smul_eq_mul, mul_one, hss]; exact one_pos

/-- **the wall** -/
theorem wall (hM : IsIrreducible M) (j : B) {s : ℝ} (hs : s = 1 ∨ s = -1) {F₁ F₂ G : (B → ℂ) → ℂ} (h1 : BV cs χ (tube M) F₁) (h2 : BV cs χ (Cj cs j) F₂) (hG : BV cs χ (Dj cs s j) G)
    (e1 : Set.EqOn G F₁ (Dj cs s j ∩ tube M)) (e2 : Set.EqOn G F₂ (Dj cs s j ∩ Cj cs j)) {z : B → ℂ} (h0 : pr M (simpleRoot j) z = 0) (hz : ∀ i, 0 ≤ (pr M (simpleRoot i) z).re) :
    z ∈ closure (tube M) ∧ z ∈ closure (Cj cs j) ∧ z ∈ closure (Dj cs s j) ∧ F₁ z = G z ∧ F₂ z = G z := by
  obtain ⟨c1, c2⟩ := closure_Dj_tube cs χ hM j hs h0 hz
  have key : ∀ {R : Set (B → ℂ)} {F : (B → ℂ) → ℂ}, ContinuousOn F (closure R) → Set.EqOn G F (Dj cs s j ∩ R) → z ∈ closure (Dj cs s j ∩ R) → F z = G z := fun {R F} hF he hc =>
    (he.of_subset_closure (hG.2.mono (closure_mono Set.inter_subset_left)) (hF.mono (closure_mono Set.inter_subset_right)) subset_closure le_rfl hc).symm
  exact ⟨closure_mono Set.inter_subset_right c1, closure_mono Set.inter_subset_right c2, closure_mono Set.inter_subset_left c1, key h1.2 e1 c1, key h2.2 e2 c2⟩

end Regions

end CLBOUND

namespace CLBOUND

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

section Edge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem BV.lin {R : Set (B → ℂ)} {F G : (B → ℂ) → ℂ} (hF : BV cs χ R F) (hG : BV cs χ R G) (a b : ℂ) : BV cs χ R (fun z => a * F z + b * G z) :=
  ⟨fun z hz => (CLSOL.isSol_lin cs χ (hF.1 z hz) (hG.1 z hz) a b).1, (hF.2.const_smul a).add (hG.2.const_smul b)⟩

theorem BV.zero (R : Set (B → ℂ)) : BV cs χ R (fun _ => 0) := ⟨fun z _ => CLSOL.isSol_zero cs χ z, continuousOn_const⟩

theorem BV.sum {R : Set (B → ℂ)} {p : B → (B → ℂ) → ℂ} (hp : ∀ i, BV cs χ R (p i)) (c : B → ℂ) (s : Finset B) : BV cs χ R (fun z => ∑ i ∈ s, c i * p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BV.zero cs χ R
  | insert k s hk ih =>
    have h := BV.lin cs χ (hp k) ih (c k) 1
    simp only [Finset.sum_insert hk]
    simpa only [one_mul] using h

/-- a solution on a region where BOUND holds has boundary values -/
theorem BV.ex {R : Set (B → ℂ)} (hR : Good cs χ R) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ R, IsSol cs χ f z) : ∃ F, BV cs χ R F ∧ Set.EqOn F f R := by
  obtain ⟨-, -, F, h1, h2⟩ := hR.2.2.2 f hf
  exact ⟨F, ⟨fun z hz => CLSOL.isSol_congr cs χ (by filter_upwards [hR.1.mem_nhds hz] with y hy using (h2 hy).symm) (hf z hz), h1⟩, h2⟩

include cs χ in
theorem re2c_cl (hM : IsIrreducible M) {x : B → ℝ} (hx : x ∈ cCh M) : re2c x ∈ closure (tube M) := by
  rw [closure_tube cs χ hM]; intro j; rw [pr_re2c, Complex.ofReal_re]; exact hx j

theorem bv_re (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) : IsRSol cs χ (fun x => (F (re2c x)).re) := by
  have h1 := (bridge cs (χ := χ) (f := F) fun x hx => h.1 _ (re2c_tube.2 hx)).1
  exact ⟨Complex.continuous_re.comp_continuousOn (h.2.comp (RC B).continuous.continuousOn fun x hx => re2c_cl cs χ hM hx), fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2.1, fun x hx => (h1 x hx).2.2⟩

theorem bv_im (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) : IsRSol cs χ (fun x => (F (re2c x)).im) := by
  have h1 := bv_re cs χ hM (BV.lin cs χ h h (-Complex.I) 0)
  have h2 : (fun x : B → ℝ => (-Complex.I * F (re2c x) + 0 * F (re2c x)).re) = fun x => (F (re2c x)).im := funext fun x => by simp
  rwa [h2] at h1

/-- boundary values that are 0 on the open tube are 0 on the closure -/
theorem eq_cl {R : Set (B → ℂ)} {F G : (B → ℂ) → ℂ} (hF : ContinuousOn F (closure R)) (hG : ContinuousOn G (closure R)) (h : Set.EqOn F G R) : Set.EqOn F G (closure R) :=
  h.of_subset_closure hF hG subset_closure le_rfl

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

theorem wt_val (hω : IsFundamentalWeights M ω) (i k : B) : bf (simpleRoot i) (ω k) = if i = k then 1 else 0 := by
  exact hω k i

theorem wt_cl (hω : IsFundamentalWeights M ω) (k : B) : ((ω k : B →₀ ℝ) : B → ℝ) ∈ cCh M := fun i => by
  rw [prR_coe, wt_val hω]; split_ifs <;> norm_num

theorem cv_re2c (v : B →₀ ℝ) : cv v = re2c (v : B → ℝ) := rfl

/-- a solution that is 0 at the edges is 0 -/
theorem zero_edges (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) (h0 : ∀ i, F (cv (ω i)) = 0) : ∀ z ∈ closure (tube M), F z = 0 := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := two_c cs hφ hM hω (bv_re cs χ hM h) (IsRSol.zero cs) fun i => by rw [← cv_re2c, h0]; rfl
  have h2 := two_c cs hφ hM hω (bv_im cs χ hM h) (IsRSol.zero cs) fun i => by rw [← cv_re2c, h0]; rfl
  have h3 := zero_tube cs hφ hM hω h.1 fun x hx => Complex.ext (h1 x fun j => (hx j).le) (h2 x fun j => (hx j).le)
  exact fun z hz => eq_cl h.2 continuousOn_const (G := fun _ => 0) h3 hz

/-- each solution is the combination of the edge basis -/
theorem expand (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : ∀ j, BV cs χ (tube M) (p j)) (hd : ∀ i j, p j (cv (ω i)) = if i = j then 1 else 0)
    {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) : ∀ z ∈ closure (tube M), F z = ∑ i, F (cv (ω i)) * p i z := fun z hz => by
  have h1 := zero_edges cs χ hM hω (BV.lin cs χ h (BV.sum cs χ hp (fun i => F (cv (ω i))) Finset.univ) 1 (-1)) (fun k => by
    simp only [hd]; simp) z hz
  linear_combination h1

/-- `z ↦ conj z`, real linear -/
noncomputable def CJ (B : Type) [Fintype B] : (B → ℂ) →L[ℝ] (B → ℂ) := ContinuousLinearMap.pi fun i => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

theorem CJ_apply (z : B → ℂ) : CJ B z = fun i => (starRingEnd ℂ) (z i) := rfl

theorem CJ_CJ (z : B → ℂ) : CJ B (CJ B z) = z := funext fun i => Complex.conj_conj _

theorem CJ_smul (c : ℂ) (z : B → ℂ) : CJ B (c • z) = (starRingEnd ℂ) c • CJ B z := funext fun i => (map_mul (starRingEnd ℂ) c (z i) : (starRingEnd ℂ) (c * z i) = _)

/-- `conj ∘ T ∘ conj` -/
noncomputable def conjL (T : (B → ℂ) →L[ℂ] (B → ℂ)) : (B → ℂ) →L[ℂ] (B → ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun ξ => CJ B (T (CJ B ξ))
    map_add' := fun x y => by simp only [map_add]
    map_smul' := fun c x => by rw [CJ_smul, map_smul, CJ_smul, Complex.conj_conj]; rfl }

theorem conj_deriv {w : (B → ℂ) → B → ℂ} {T : (B → ℂ) →L[ℂ] (B → ℂ)} {z : B → ℂ} (h : HasFDerivAt w T (CJ B z)) : HasFDerivAt (fun z => CJ B (w (CJ B z))) (conjL T) z :=
  hasFDerivAt_of_restrictScalars ℝ ((CJ B).hasFDerivAt.comp z ((h.restrictScalars ℝ).comp z (CJ B).hasFDerivAt)) (ContinuousLinearMap.ext fun ξ => rfl)

theorem pr_conj (b : B →₀ ℝ) (z : B → ℂ) : pr M b (CJ B z) = (starRingEnd ℂ) (pr M b z) := by
  rw [pr_apply, pr_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal]; rfl

theorem bil_conj (x y : B → ℂ) : LOC6Z.bil M (CJ B x) (CJ B y) = (starRingEnd ℂ) (LOC6Z.bil M x y) := by
  rw [LOC6Z.bil_cv, LOC6Z.bil_cv, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, pr_conj]; rfl

theorem Om_conj (z ξ x : B → ℂ) : LINEZ.Om cs (CJ B z) (CJ B ξ) (CJ B x) = CJ B (LINEZ.Om cs z ξ x) := by
  classical
  rw [LINEZ.Om_apply, LINEZ.Om_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [CJ_smul, map_mul, map_mul, map_inv₀, pr_conj, pr_conj, pr_conj]
    congr 1
    exact funext fun i => (Complex.conj_ofReal _).symm
  · rw [map_zero]

theorem CJ_tube {z : B → ℂ} (hz : z ∈ tube M) : CJ B z ∈ tube M := fun j => by rw [pr_conj, Complex.conj_re]; exact hz j

theorem BV.conj (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) : BV cs χ (tube M) (fun z => (starRingEnd ℂ) (F (CJ B z))) := by
  obtain ⟨hO, -, hm, -⟩ := good_tube cs χ hM
  obtain ⟨w, hw, hg⟩ := grad_ex cs χ hO h.1
  have h2 := (to_flat cs χ hO fun z hz => ⟨h.1 z hz, hg z hz⟩).2
  constructor
  · refine fun z hz => (of_flat cs χ hM hO hm (w := fun z => CJ B (w (CJ B z))) (fun z hz => ?_) (fun z hz => ?_) z hz).1
    · obtain ⟨a1, a2⟩ := hw _ (CJ_tube hz)
      have a3 := conj_deriv a1.hasFDerivAt
      refine ⟨a3.differentiableAt, fun ξ => ?_⟩
      rw [a3.fderiv]
      show CJ B (fderiv ℂ w (CJ B z) (CJ B ξ)) = _
      rw [a2, ← Om_conj, CJ_CJ, CJ_CJ]
    · rw [h2 _ (CJ_tube hz), map_mul, ← bil_conj, CJ_CJ]
      congr 1
      have h3 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
      rw [map_div₀, map_add, map_natCast, h3]
  · refine Complex.continuous_conj.comp_continuousOn (h.2.comp (CJ B).continuous.continuousOn fun z hz => ?_)
    rw [closure_tube cs χ hM] at hz ⊢
    intro j; rw [pr_conj, Complex.conj_re]; exact hz j

end Edge

end CLBOUND

namespace CLBOUND

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

section Wall

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- a Lipschitz bound goes over to the closure -/
theorem lip_cl {V : Type*} [PseudoMetricSpace V] {f : V → ℂ} {R : Set V} {L : NNReal} (h : LipschitzOnWith L f R) (hc : ContinuousOn f (closure R)) {x y : V} (hx : x ∈ closure R) (hy : y ∈ closure R) :
    dist (f x) (f y) ≤ L * dist x y :=
   (LipschitzOnWith.closure hc h).dist_le_mul _ hx _ hy

/-- the family of points in the proof of the complex wall -/
noncomputable def ell (x y : B → ℝ) (v : B →₀ ℝ) (ε : ℝ) (ζ : ℂ) : B → ℂ := re2c x + ζ • re2c y + (ε : ℂ) • cv v

theorem ell_pr (x y : B → ℝ) (v : B →₀ ℝ) (ε : ℝ) (ζ : ℂ) (b : B →₀ ℝ) : pr M b (ell x y v ε ζ) = ((prR M b x : ℝ) : ℂ) + ζ * ((prR M b y : ℝ) : ℂ) + ((ε * bf b v : ℝ) : ℂ) := by
  rw [ell, map_add, map_add, map_smul, map_smul, pr_re2c, pr_re2c, CLSOL.pr_cv, smul_eq_mul, smul_eq_mul]; push_cast; ring

theorem ell_re (x y : B → ℝ) (v : B →₀ ℝ) (ε : ℝ) (ζ : ℂ) (b : B →₀ ℝ) : (pr M b (ell x y v ε ζ)).re = prR M b x + ζ.re * prR M b y + ε * bf b v := by
  rw [ell_pr]; simp

/-- **the boundary values of a solution that is 0 at the real points of the closed wall are 0 on the complex wall**; first at the points on no other wall -/
theorem wall_open (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) {j : B} (hr : ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0)
    {z : B → ℂ} (hj : pr M (simpleRoot j) z = 0) (hz : ∀ i, i ≠ j → 0 < (pr M (simpleRoot i) z).re) : F z = 0 := by
  obtain ⟨x₀, -, -, -, -, hx₀⟩ := reg_ex cs χ hM
  obtain ⟨hO, -, -, hG⟩ := good_tube cs χ hM
  obtain ⟨-, hL, -⟩ := hG F h.1
  let x : B → ℝ := fun i => (z i).re
  let y : B → ℝ := fun i => (z i).im
  have hzl : ell x y x₀ 0 Complex.I = z := funext fun i => by
    show ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) + ((0 : ℝ) : ℂ) * _ = z i
    rw [Complex.ofReal_zero, zero_mul, add_zero, mul_comm]; exact Complex.re_add_im _
  have hxy : ∀ b, pr M b z = ((prR M b x : ℝ) : ℂ) + Complex.I * ((prR M b y : ℝ) : ℂ) := fun b => by
    conv_lhs => rw [← hzl]
    rw [ell_pr]; simp
  have hx : ∀ b, (pr M b z).re = prR M b x := fun b => by rw [hxy]; simp
  have hy : ∀ b, (pr M b z).im = prR M b y := fun b => by rw [hxy]; simp
  have hxj : prR M (simpleRoot j) x = 0 := by rw [← hx, hj]; rfl
  have hyj : prR M (simpleRoot j) y = 0 := by rw [← hy, hj]; rfl
  let S : Set ℂ := {ζ | ∀ i, i ≠ j → 0 < prR M (simpleRoot i) x + ζ.re * prR M (simpleRoot i) y}
  have hSO : IsOpen S := by
    have : S = ⋂ i, {ζ : ℂ | i ≠ j → 0 < prR M (simpleRoot i) x + ζ.re * prR M (simpleRoot i) y} := by ext; simp [S]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i = j
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, true_implies]
      exact isOpen_lt continuous_const (continuous_const.add (Complex.continuous_re.mul continuous_const))
  have hSc : Convex ℝ S := fun a ha b hb s t hs ht hst i hi => by
    have h1 := comb_pos hs ht hst (ha i hi) (hb i hi)
    have h2 : (s • a + t • b).re = s * a.re + t * b.re := by simp
    rw [h2]
    have : prR M (simpleRoot i) x = (s + t) * prR M (simpleRoot i) x := by rw [hst, one_mul]
    rw [this]; linarith
  have h0S : (0 : ℂ) ∈ S := fun i hi => by rw [Complex.zero_re, zero_mul, add_zero, ← hx]; exact hz i hi
  have hIS : Complex.I ∈ S := fun i hi => by rw [Complex.I_re, zero_mul, add_zero, ← hx]; exact hz i hi
  have hT : ∀ ζ ∈ S, ∀ ε : ℝ, 0 < ε → ell x y x₀ ε ζ ∈ tube M := fun ζ hζ ε hε i => by
    rw [ell_re, hx₀, mul_one]
    by_cases hi : i = j
    · subst hi; rw [hxj, hyj]; linarith
    · linarith [hζ i hi]
  have hT0 : ∀ ζ ∈ S, ell x y x₀ 0 ζ ∈ closure (tube M) := fun ζ hζ => by
    rw [closure_tube cs χ hM]
    intro i
    rw [ell_re, zero_mul, add_zero]
    by_cases hi : i = j
    · subst hi; rw [hxj, hyj]; simp
    · exact (hζ i hi).le
  let φ : ℝ → ℂ → ℂ := fun ε ζ => F (ell x y x₀ ε ζ)
  have hφ : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ (φ ε) S := fun ε hε ζ hζ => by
    have h1 : DifferentiableAt ℂ (ell x y x₀ ε) ζ := ((differentiableAt_const _).add (differentiableAt_id.smul_const _)).add (differentiableAt_const _)
    exact (DifferentiableAt.comp ζ (h.1 _ (hT ζ hζ ε hε)).1.differentiableAt h1).differentiableWithinAt
  have hlim : TendstoLocallyUniformlyOn φ (φ 0) (𝓝[>] 0) S := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun η hη ζ₀ hζ₀ => ?_
    let r : ℝ := ‖re2c x‖ + (‖ζ₀‖ + 1) * ‖re2c y‖ + ‖(cv x₀ : B → ℂ)‖ + 1
    obtain ⟨L, hL⟩ := hL r
    refine ⟨S ∩ Metric.ball ζ₀ 1, inter_mem_nhdsWithin S (Metric.ball_mem_nhds ζ₀ one_pos), ?_⟩
    have hN : 0 < (L : ℝ) * ‖(cv x₀ : B → ℂ)‖ + 1 := by positivity
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min 1 (η / ((L : ℝ) * ‖(cv x₀ : B → ℂ)‖ + 1)) := nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos (div_pos hη hN)))
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) ζ hζ
    have hball : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ell x y x₀ ε ζ ∈ Metric.ball (0 : B → ℂ) r := fun ε h0 h1 => by
      rw [mem_ball_zero_iff]
      have a1 : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
        have := norm_sub_norm_le ζ ζ₀
        have h2 := (mem_ball_iff_norm.1 hζ.2).le
        linarith
      have a2 : ‖ell x y x₀ ε ζ‖ ≤ ‖re2c x‖ + ‖ζ‖ * ‖re2c y‖ + ε * ‖(cv x₀ : B → ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_smul_le _ _))) ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      have a3 := mul_le_mul_of_nonneg_right a1 (norm_nonneg (re2c y))
      have a4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (cv x₀ : B → ℂ))
      show _ < ‖re2c x‖ + (‖ζ₀‖ + 1) * ‖re2c y‖ + ‖(cv x₀ : B → ℂ)‖ + 1
      linarith
    have hcl : closure (tube M) ∩ Metric.ball (0 : B → ℂ) r ⊆ closure (tube M ∩ Metric.closedBall 0 r) := fun q hq =>
      closure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall) (by
        have := Metric.isOpen_ball.inter_closure (t := tube M) ⟨hq.2, hq.1⟩
        rwa [Set.inter_comm] at this)
    have h2 := lip_cl hL (h.2.mono (closure_mono Set.inter_subset_left)) (hcl ⟨hT0 ζ hζ.1, hball 0 le_rfl zero_le_one⟩)
      (hcl ⟨subset_closure (hT ζ hζ.1 ε hε0), hball ε hε0.le (hε.le.trans (min_le_left _ _))⟩)
    have h3 : dist (ell x y x₀ 0 ζ) (ell x y x₀ ε ζ) = ε * ‖(cv x₀ : B → ℂ)‖ := by
      have : ell x y x₀ 0 ζ - ell x y x₀ ε ζ = -((ε : ℂ) • (cv x₀ : B → ℂ)) := by simp only [ell, Complex.ofReal_zero, zero_smul]; abel
      rw [dist_eq_norm, this, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    rw [h3] at h2
    refine lt_of_le_of_lt h2 ?_
    have h4 := (lt_div_iff₀ hN).1 (hε.trans_le (min_le_right _ _))
    nlinarith
  have hd : DifferentiableOn ℂ (φ 0) S := hlim.differentiableOn (by filter_upwards [self_mem_nhdsWithin] with ε hε using hφ ε hε) hSO
  have hfr : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), φ 0 ζ = 0 := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds) ?_
      exact eventually_nhdsWithin_of_forall fun t ht => by simpa using ht
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ S := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).eventually (hSO.mem_nhds h0S)
    filter_upwards [nhdsWithin_le_nhds h2] with t ht
    have h3 : ell x y x₀ 0 (t : ℂ) = re2c (x + t • y) := funext fun i => by simp [ell, re2c]
    show F (ell x y x₀ 0 (t : ℂ)) = 0
    rw [h3]
    have h4 : ∀ b, prR M b (x + t • y) = prR M b x + t * prR M b y := fun b => by rw [map_add, map_smul, smul_eq_mul]
    refine hr _ (fun i => ?_) (by rw [h4, hxj, hyj]; simp)
    rw [h4]
    by_cases hi : i = j
    · subst hi; rw [hxj, hyj]; simp
    · have := ht i hi
      rw [Complex.ofReal_re] at this; exact this.le
  have h5 := (hd.analyticOnNhd hSO).eqOn_zero_of_preconnected_of_frequently_eq_zero hSc.isPreconnected h0S hfr hIS
  have h6 : F (ell x y x₀ 0 Complex.I) = 0 := h5
  rwa [hzl] at h6

theorem wall_zero (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) {j : B} (hr : ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0) :
    ∀ z ∈ closure (tube M), pr M (simpleRoot j) z = 0 → F z = 0 := by
  intro z hz hj
  have hz' := hz
  rw [closure_tube cs χ hM] at hz'
  let v : B →₀ ℝ := ∑ k ∈ Finset.univ.erase j, ω k
  have hv : ∀ i, bf (simpleRoot i) v = if i = j then 0 else 1 := fun i => by
    rw [map_sum]
    simp only [wt_val hω, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hi : i = j <;> simp [hi]
  have h1 : ∀ t : ℝ, ∀ i, pr M (simpleRoot i) (z + (t : ℂ) • cv v) = pr M (simpleRoot i) z + ((t * if i = j then 0 else 1 : ℝ) : ℂ) := fun t i => by
    rw [map_add, map_smul, CLSOL.pr_cv, hv, smul_eq_mul]; push_cast; rfl
  have h2 : ∀ t : ℝ, 0 < t → F (z + (t : ℂ) • cv v) = 0 := fun t ht =>
    wall_open cs χ hM h hr (by rw [h1, hj]; simp) fun i hi => by rw [h1, Complex.add_re, Complex.ofReal_re, ite_eq_right hi, mul_one]; linarith [hz' i]
  have h3 : ∀ t : ℝ, 0 < t → z + (t : ℂ) • cv v ∈ closure (tube M) := fun t ht => by
    rw [closure_tube cs χ hM]; intro i
    rw [h1, Complex.add_re, Complex.ofReal_re]
    have : 0 ≤ t * if i = j then (0 : ℝ) else 1 := by split_ifs <;> simp [ht.le]
    linarith [hz' i]
  have h4 : Tendsto (fun t : ℝ => z + (t : ℂ) • (cv v : B → ℂ)) (𝓝[>] 0) (𝓝[closure (tube M)] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (eventually_nhdsWithin_of_forall h3)
    have : Continuous fun t : ℝ => z + (t : ℂ) • (cv v : B → ℂ) := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    exact (this.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds
  have h5 : Tendsto (fun t : ℝ => F (z + (t : ℂ) • (cv v : B → ℂ))) (𝓝[>] 0) (𝓝 (F z)) := (h.2 z hz).tendsto.comp h4
  refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht using (h2 t ht).symm

/-- a frame at each point of the tube -/
theorem frame_tube (hM : IsIrreducible M) {p : B → (B → ℂ) → ℂ} (hp : ∀ j, BV cs χ (tube M) (p j)) (he : ∀ F, BV cs χ (tube M) F → ∃ c : B → ℂ, ∀ z ∈ closure (tube M), F z = ∑ i, c i * p i z)
    {z : B → ℂ} (hz : z ∈ tube M) : (fderiv ℂ (fun y i => p i y) z).IsInvertible := by
  have hR := good_tube cs χ hM
  have hd : ∀ i, DifferentiableAt ℂ (p i) z := fun i => ((hp i).1 z hz).1.differentiableAt
  have h1 : Function.Injective (fderiv ℂ (fun y i => p i y) z) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => funext fun k => ?_
    have h2 : ∀ i, fderiv ℂ (p i) z v = 0 := fun i => by
      rw [← fd_coord (G := fun y i => p i y) hd v i, hv]; rfl
    obtain ⟨f, hf, hf0⟩ := CLSOL.exist_sol cs χ hM hR.1 hR.2.1 hR.2.2.1 hz (ContinuousLinearMap.proj k)
    obtain ⟨F, hF, hFe⟩ := BV.ex cs χ hR hf
    obtain ⟨c, hc⟩ := he F hF
    have h3 : f =ᶠ[𝓝 z] fun y => ∑ i, c i * p i y := by
      filter_upwards [hR.1.mem_nhds hz] with y hy
      rw [← hFe hy, hc y (subset_closure hy)]
    have h4 : HasFDerivAt (fun y => ∑ i, c i * p i y) (∑ i, c i • fderiv ℂ (p i) z) z := HasFDerivAt.fun_sum fun i _ => (hd i).hasFDerivAt.const_mul (c i)
    have h5 := DFunLike.congr_fun hf0 v
    rw [h3.fderiv_eq, h4.fderiv, sum_apply] at h5
    refine h5.symm.trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [smul_apply, h2, smul_zero]
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℂ (fun y i => p i y) z).toLinearMap h1).toContinuousLinearEquiv
  exact ⟨e, ContinuousLinearMap.ext fun w => rfl⟩

/-- the edge basis: the boundary values on the closed chamber are the real solutions `p_j` of EDGE -/
theorem basis_ex (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : ∃ p : B → (B → ℂ) → ℂ, (∀ j, BV cs χ (tube M) (p j)) ∧
    ∀ j, ∃ q : (B → ℝ) → ℝ, IsRSol cs χ q ∧ (∀ i, q (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ cCh M, p j (re2c x) = ((q x : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 : ∀ j, ∃ F, BV cs χ (tube M) F ∧ ∃ q : (B → ℝ) → ℝ, IsRSol cs χ q ∧ (∀ i, q (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ cCh M, F (re2c x) = ((q x : ℝ) : ℂ) := fun j => by
    obtain ⟨P, hP, ⟨q, hq, hq1, hq2⟩, -⟩ := three_complex cs hφ hM hω χ j
    obtain ⟨F, hF, hFe⟩ := BV.ex cs χ (good_tube cs χ hM) hP
    refine ⟨F, hF, q, hq, hq1, ?_⟩
    have h2 : Set.EqOn (fun x => F (re2c x)) (fun x => ((q x : ℝ) : ℂ)) (oCh M) := fun x hx => by
      show F (re2c x) = _
      rw [hFe (re2c_tube.2 hx), hq2 x hx]
    exact h2.of_subset_closure (t := cCh M) (hF.2.comp (RC B).continuous.continuousOn fun x hx => re2c_cl cs χ hM hx) (Complex.continuous_ofReal.comp_continuousOn hq.cont)
      (fun x hx j => (hx j).le) (closure_oCh cs hφ hM hω χ).ge
  choose p hp hq using h1
  exact ⟨p, hp, hq⟩

end Wall

theorem unitProof_CLBOUND : UNIT_CLBOUND := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨⟨bil_ex cs, fun U hU hm f w => ⟨to_flat cs χ hU, fun h => of_flat cs χ hM hU hm h.1 h.2⟩⟩, fun e P Q he hP hQ hc => good_Zn cs χ hM he hP hQ hc,
    ⟨fun e he => good_Ue cs χ hM he, good_tube cs χ hM, good_Cj cs χ hM, fun j s hs => good_Dj cs χ hM j hs⟩,
    fun j s hs F₁ F₂ G h1 h2 hG e1 e2 z h0 hz => wall cs χ hM j hs h1 h2 hG e1 e2 h0 hz,
    ⟨closure_tube cs χ hM, solEx cs hM χ, fun F h => ⟨bv_re cs χ hM h, bv_im cs χ hM h⟩⟩, fun ω hω => ?_⟩
  obtain ⟨φ, hφ⟩ := ex_model cs
  obtain ⟨p, hp, hq⟩ := basis_ex cs χ hM hω
  have hd : ∀ i j, p j (cv (ω i)) = if i = j then 1 else 0 := fun i j => by
    obtain ⟨q, -, h1, h2⟩ := hq j
    rw [cv_re2c, h2 _ (wt_cl hω i), h1]; split_ifs <;> simp
  have hx := fun F (hF : BV cs χ (tube M) F) => expand cs χ hM hω hp hd hF
  have hw : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → p j (re2c x) = 0 := fun j x hx h0 => by
    obtain ⟨q, hq0, h1, h2⟩ := hq j
    rw [h2 x hx, (three_c cs hφ hM hω hq0 h1).1 x hx h0, Complex.ofReal_zero]
  refine ⟨p, hp, hd, hx, fun z hz => frame_tube cs χ hM hp (fun F hF => ⟨_, hx F hF⟩) hz, fun j z hz => ?_, fun j x hx h0 => ?_, fun j => wall_zero cs χ hM hω (hp j) (hw j), fun j F hF h0 z hz => ?_⟩
  · have h1 := hx _ (BV.conj cs χ hM (hp j)) z hz
    have h2 : ∀ i, (starRingEnd ℂ) (p j (CJ B (cv (ω i)))) = if i = j then 1 else 0 := fun i => by
      have : CJ B (cv (ω i)) = cv (ω i) := funext fun k => Complex.conj_ofReal _
      rw [this, hd]; split_ifs <;> simp
    simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    rw [← h1, Complex.conj_conj]; rfl
  · obtain ⟨q, hq0, h1, h2⟩ := hq j
    rw [h2 x hx, Complex.ofReal_re]
    exact (three_c cs hφ hM hω hq0 h1).2.1 x hx h0
  · rw [hx F hF z hz, Finset.sum_eq_single j]
    · intro i _ hi
      rw [cv_re2c, h0 _ (wt_cl hω i) (by rw [prR_coe, wt_val hω, ite_eq_right (Ne.symm hi)]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h

end CLBOUND
