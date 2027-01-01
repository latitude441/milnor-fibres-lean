/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.Gradients

@[expose] public section

/-!
# Remark 2.7: the gradient of a good form is a `W`-equivariant polynomial map

PRINTED TEXT (Remark 2.7). "The gradient of a good form is a $W$-equivariant polynomial map [...]. Here the gradient $\nabla P$ is taken for the bilinear form $\ip\cdot\cdot$, so its fixed points are the critical points of $P(x)-\frac12\ip xx$."

HAND PROOF. Let `S` be the matrix of the bilinear form in the simple roots. It is positive definite over `ℝ`, so a complex vector `z = x + i y` with `S z = 0` has `S x = S y = 0` and is `0`. So `S` is invertible over `ℂ`, and the form is not degenerate on `V_ℂ`.
The gradient is by definition the vector `∇P(x)` with `⟨∇P(x), v⟩ = dP_x(v)` for all `v`. It is unique, and its coordinates are the polynomials `∑_j (S⁻¹)_ij ∂_j P`, homogeneous of degree `D - 1`.
Equivariance: `P ∘ w = P` gives `dP_(wx)(wv) = dP_x(v)`. So `⟨∇P(wx), wv⟩ = ⟨∇P(x), v⟩ = ⟨w ∇P(x), wv⟩` for all `v`, and `∇P(wx) = w ∇P(x)`.
Its zeros are the critical points of `P`, so only `0`. The differential of `P(x) - ½⟨x,x⟩` at `x` is `v ↦ ⟨∇P(x) - x, v⟩`, and it is `0` if and only if `∇P(x) = x`.

FIDELITY. `cs` is any Coxeter system of a finite group `W` (it can be reducible), `V_ℂ = B → ℂ` in the coordinates of the simple roots, `LINEZ.gC cs w` is the action of `w`, `IsGood cs D P` is the definition of a good form for the degree `D`, here for each `D ≥ 2`. `bl M x y` is the bilinear form `⟨x, y⟩` on `V_ℂ`, for roots of length `1`;
for roots of length `√2`, as in the paper, the form is multiplied by 2 and the gradient by `1/2`, which changes no clause. The gradient is not defined by a formula, but by its property: the first two clauses say that the polynomial map `g` has this property and is the only map with it.

AI reader verdicts:
- `MilnorFibres.GradientMap.gradient_map`: WEAKER than the whole of Remark 2.7; the clauses that it names are there without loss. Missing: the equivariant diffeomorphism of the Milnor fibres, and the example of type B_2. The missing parts are in `MilnorFibres.Gradients.good_diffeo` and `MilnorFibres.Gradients.gradient_remark`.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.GradientMap
open F1 F16 CLFOLDOPP EVEN
open MvPolynomial (eval pderiv C)
open CLHREAL (ptt ptt_surj)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the matrix of the bilinear form in the simple roots, over `ℂ` -/
def Sm (M : CoxeterMatrix B) : Matrix B B ℂ := fun i j => ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ)

/-- the bilinear form `⟨x, y⟩` on `V_ℂ` -/
def bl (M : CoxeterMatrix B) (x y : B → ℂ) : ℂ := ∑ i, ∑ j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * x i * y j

theorem Sm_symm (i j : B) : Sm M i j = Sm M j i := by
  unfold Sm; rw [F16.Glue.geometricForm_comm]
theorem Sm_mul (x : B → ℂ) (i : B) : (Sm M).mulVec x i = CLFOLDOPP.pr M (simpleRoot i) x := by rw [CLFOLDOPP.pr_apply]; rfl
theorem bl_eq (x y : B → ℂ) : bl M x y = ∑ j, (Sm M).mulVec x j * y j := by
  unfold bl; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Sm_symm j i]; rfl

/-- the form is not degenerate on `V_ℂ` -/
theorem Sm_inj (cs : CoxeterSystem M W) {z : B → ℂ} (h : (Sm M).mulVec z = 0) : z = 0 := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have h1 : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = 0 ∧ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0 := fun i => by
    have h2 := congrFun h i
    rw [Sm_mul, BLT.pr_ptt] at h2
    have a := congrArg Complex.re h2; have b := congrArg Complex.im h2
    simp at a b; exact ⟨a, b⟩
  have key : ∀ u : B →₀ ℝ, (∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) u = 0) → u = 0 := fun u hu => by
    by_contra hne
    refine (F16.Glue.geometricForm_pos cs u hne).ne' ?_
    rw [CLFOLDOPP.form_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [F16.Glue.geometricForm_comm, hu, zero_mul]
  rw [key x fun i => (h1 i).1, key y fun i => (h1 i).2]
  funext i; simp [ptt, CLFOLDOPP.cv]

theorem Sm_det (cs : CoxeterSystem M W) : IsUnit (Sm M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  have h : (Sm M).mulVec x = (Sm M).mulVec y := h
  exact sub_eq_zero.1 (Sm_inj cs (by rw [Matrix.mulVec_sub, h, sub_self]))

theorem bl_ext (cs : CoxeterSystem M W) {x y : B → ℂ} (h : ∀ v, bl M x v = bl M y v) : x = y := by
  refine sub_eq_zero.1 (Sm_inj cs (funext fun i => ?_))
  have := h (Pi.single i 1)
  rw [bl_eq, bl_eq] at this
  simpa [Pi.single_apply, Matrix.mulVec_sub, sub_eq_zero] using this

theorem bl_pr (u : B →₀ ℝ) (y : B → ℂ) : bl M (cv u) y = CLFOLDOPP.pr M u y := by
  rw [CLFOLDOPP.pr_apply]
  unfold bl; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]; congr 1
  rw [F16.Glue.geometricForm_comm, CLFOLDOPP.form_sum]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [F16.Glue.geometricForm_comm]; rfl
theorem bl_add (x x' y : B → ℂ) : bl M (x + x') y = bl M x y + bl M x' y := by
  simp only [bl_eq, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem bl_smul (c : ℂ) (x y : B → ℂ) : bl M (c • x) y = c * bl M x y := by
  simp only [bl_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem bl_comm (x y : B → ℂ) : bl M x y = bl M y x := by
  unfold bl; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [F16.Glue.geometricForm_comm]; ring

theorem wC_gC (cs : CoxeterSystem M W) (w : W) (z : B → ℂ) : EVEN.wC cs w z = LINEZ.gC cs w z := by simp [LINEZ.gC, EVEN.wC]

/-- the form is invariant -/
theorem bl_inv (cs : CoxeterSystem M W) (w : W) (x y : B → ℂ) : bl M (LINEZ.gC cs w x) (LINEZ.gC cs w y) = bl M x y := by
  have h : ∀ u : B →₀ ℝ, bl M (LINEZ.gC cs w (cv u)) (LINEZ.gC cs w y) = bl M (cv u) y := fun u => by
    rw [LINEZ.gC_cv, bl_pr, bl_pr, ← wC_gC, BLT.pr_wC, F16.Glue.geometricRepresentation_inv_apply_apply]
  obtain ⟨a, b, rfl⟩ := ptt_surj x
  simp only [ptt, map_add, map_smul, bl_add, bl_smul, h]

/-- the gradient: the coordinates are `∑_j (S⁻¹)_ij ∂_j P` -/
def gr (M : CoxeterMatrix B) (P : MvPolynomial B ℂ) (i : B) : MvPolynomial B ℂ := ∑ j, C ((Sm M)⁻¹ i j) * pderiv j P

theorem gr_spec (cs : CoxeterSystem M W) (P : MvPolynomial B ℂ) (x : B → ℂ) : (Sm M).mulVec (fun i => eval x (gr M P i)) = fun j => eval x (pderiv j P) := by
  have e : (fun i => eval x (gr M P i)) = ((Sm M)⁻¹).mulVec fun j => eval x (pderiv j P) := by
    funext i; simp [gr, Matrix.mulVec, dotProduct]
  rw [e, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Sm_det cs), Matrix.one_mulVec]

theorem gr_bl (cs : CoxeterSystem M W) (P : MvPolynomial B ℂ) (x v : B → ℂ) : bl M (fun i => eval x (gr M P i)) v = fderiv ℂ (fun z : B → ℂ => eval z P) x v := by
  rw [bl_eq, gr_spec cs, MILROT.fd_grad]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem bl_diff (x v : B → ℂ) : HasFDerivAt (𝕜 := ℂ) (fun z : B → ℂ => bl M z z) (∑ j, ((2 : ℂ) * (Sm M).mulVec x j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j) x := by
  have hp : ∀ i, HasFDerivAt (𝕜 := ℂ) (fun z : B → ℂ => z i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) i) x := fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) i).hasFDerivAt
  have h : HasFDerivAt (𝕜 := ℂ) (fun z : B → ℂ => bl M z z) (∑ i, ∑ j, Sm M i j • (x i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j + x j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) i)) x := by
    have e : (fun z : B → ℂ => bl M z z) = fun z => ∑ i, ∑ j, Sm M i j * (z i * z j) := by
      funext z; unfold bl Sm; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ((hp i).mul (hp j)).const_mul _
  refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ i, ∑ j, Sm M i j * (x i * y j) = ∑ j, (Sm M).mulVec x j * y j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Sm_symm j i]; ring
  have e2 : ∑ i, ∑ j, Sm M i j * (x j * y i) = ∑ j, (Sm M).mulVec x j * y j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Remark 2.7, the gradient of a good form.** Hand proof and fidelity: the head of the file. -/
theorem gradient_map (cs : CoxeterSystem M W) {D : ℕ} (hD : 2 ≤ D) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
    ∃ g : B → MvPolynomial B ℂ,
      -- `g` is the gradient for the bilinear form, and it is the only map with this property
      (∀ x v : B → ℂ, bl M (fun i => eval x (g i)) v = fderiv ℂ (fun z : B → ℂ => eval z P) x v) ∧
      (∀ f : (B → ℂ) → B → ℂ, (∀ x v : B → ℂ, bl M (f x) v = fderiv ℂ (fun z : B → ℂ => eval z P) x v) → f = fun x i => eval x (g i)) ∧
      -- it is a polynomial map, homogeneous of degree `D - 1`, and it is `W`-equivariant
      (∀ i, (g i).IsHomogeneous (D - 1)) ∧
      (∀ (w : W) (x : B → ℂ), (fun i => eval (LINEZ.gC cs w x) (g i)) = LINEZ.gC cs w fun i => eval x (g i)) ∧
      -- it is zero only at the origin
      (∀ x : B → ℂ, (∀ i, eval x (g i) = 0) ↔ x = 0) ∧
      -- its fixed points are the critical points of `P(x) - ½⟨x, x⟩`
      (∀ x : B → ℂ, (fun i => eval x (g i)) = x ↔ fderiv ℂ (fun z : B → ℂ => eval z P - 1 / 2 * bl M z z) x = 0) := by
  have hb := gr_bl cs P
  have hom : ∀ i, (gr M P i).IsHomogeneous (D - 1) := fun i => by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    have := (MvPolynomial.isHomogeneous_C B ((Sm M)⁻¹ i j)).mul (hP.hom.pderiv (i := j))
    rwa [zero_add] at this
  refine ⟨gr M P, hb, fun f hf => funext fun x => bl_ext cs fun v => (hf x v).trans (hb x v).symm, hom, fun w x => bl_ext cs fun v => ?_, fun x => ⟨fun h => ?_, ?_⟩, fun x => ?_⟩
  · -- equivariance
    obtain ⟨v, rfl⟩ : ∃ v', v = LINEZ.gC cs w v' := ⟨LINEZ.gC cs w⁻¹ v, by rw [LINEZ.gC_inv']⟩
    rw [bl_inv, hb, hb]
    have e : (fun z : B → ℂ => eval z P) = (fun z => eval z P) ∘ LINEZ.gC cs w := funext fun z => (hP.inv w z).symm
    have hd : DifferentiableAt ℂ (fun z : B → ℂ => eval z P) (LINEZ.gC cs w x) := (MILROT.ev_smooth P).differentiable one_ne_zero _
    conv_rhs => rw [e, fderiv_comp x hd (LINEZ.gC cs w).differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  · refine hP.crit x fun i => ?_
    have h1 := congrFun (gr_spec cs P x) i
    rw [← h1, show (fun i => eval x (gr M P i)) = 0 from funext h, Matrix.mulVec_zero]; rfl
  · rintro rfl i
    have := MILROT.ev_smul (hom i) (0 : ℂ) 0
    rwa [zero_smul, zero_pow (by omega), zero_mul] at this
  · have hd : HasFDerivAt (𝕜 := ℂ) (fun z : B → ℂ => eval z P) (fderiv ℂ (fun z : B → ℂ => eval z P) x) x := ((MILROT.ev_smooth P).differentiable one_ne_zero x).hasFDerivAt
    have h2 := hd.fun_sub ((bl_diff (M := M) x x).const_mul (1 / 2 : ℂ))
    have h3 : ∀ v, fderiv ℂ (fun z : B → ℂ => eval z P - 1 / 2 * bl M z z) x v = bl M (fun i => eval x (gr M P i)) v - bl M x v := fun v => by
      rw [h2.fderiv, hb, bl_eq x v]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    constructor
    · intro h; refine ContinuousLinearMap.ext fun v => ?_
      rw [h3, h, sub_self]; rfl
    · intro h; refine bl_ext cs fun v => sub_eq_zero.1 ?_
      rw [← h3, h]; rfl

end MilnorFibres.GradientMap
end
