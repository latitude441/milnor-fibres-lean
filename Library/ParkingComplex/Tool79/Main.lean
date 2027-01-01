/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The determinant of the rays of a facet in the doubled space

HAND PROOF. Let `V` have the basis `b_i`. In `V ⊕ V` a vector `y` with the phase `θ` gives the ray
`(cos θ · y, sin θ · y)`.

(1) `rays_det`: take the rays of `b_i` with the phases `α_i` and the rays of `y_j = ∑_i Y_ij b_i`
with the phases `β_j`. In the doubled basis their matrix has the blocks `diag(cos α_i)`, `(cos β_j
Y_ij)`, `diag(sin α_i)`, `(sin β_j Y_ij)`. Multiply on the left by the matrix that rotates the two
copies of each `b_i` by `-α_i`; it is a direct sum of rotations of planes, so its determinant is
`1`. The addition formulas give the blocks `1`, `(cos(β_j - α_i) Y_ij)`, `0`, `(sin(β_j - α_i)
Y_ij)`. So the determinant is `det(sin(β_j - α_i) Y_ij)`.

(2) `prod_det_map`, `prod_det_basis`: the matrix of `g ⊕ g`, and that of a change of the basis on
both copies, has two equal diagonal blocks and zero blocks elsewhere, so the determinant is a
square.

(3) `det_update_eq` is Cramer's rule: if `w = ∑ c_k f_k`, then the determinant with `w` in the place
of `f_u` is `c_u` times the old one, because the terms with `k ≠ u` have two equal columns. So if
the two determinants have opposite signs, then `c_u det² < 0` and `c_u < 0`
(`coord_neg_of_det_mul_neg`).

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT79

section Rays

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def rayOf (θ : ℝ) (y : V) : V × V :=
  (Real.cos θ • y, Real.sin θ • y)

private lemma ite_true_of {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : P) :
    @ite α P _inst x y = x := by
  cases _inst with
  | isFalse hnp => exact absurd h hnp
  | isTrue _ => rfl

private lemma ite_false_of_not {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : ¬ P) :
    @ite α P _inst x y = y := by
  cases _inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private noncomputable def rotMat {ι : Type*} [DecidableEq ι] (α : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i => Real.cos (α i))
    (Matrix.diagonal fun i => Real.sin (α i))
    (Matrix.diagonal fun i => -Real.sin (α i))
    (Matrix.diagonal fun i => Real.cos (α i))

private lemma det_rotMat {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) :
    (rotMat α).det = 1 := by
  let e : (Fin 2 × ι) ≃ (ι ⊕ ι) :=
    { toFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := Sum.elim (fun i => (0, i)) (fun i => (1, i))
      left_inv := by
        rintro ⟨⟨_ | _ | k, hk⟩, i⟩
        · rfl
        · rfl
        · omega
      right_inv := by
        rintro (i | i) <;> rfl }
  let B : ι → Matrix (Fin 2) (Fin 2) ℝ := fun i r c =>
    if r = 0 then (if c = 0 then Real.cos (α i) else Real.sin (α i))
    else (if c = 0 then -Real.sin (α i) else Real.cos (α i))
  have hr : ∀ r : Fin 2, r = 0 ∨ r = 1 := by
    rintro ⟨_ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hsub : (rotMat α).submatrix e e = Matrix.blockDiagonal B := by
    ext ⟨r, i⟩ ⟨c, j⟩
    rcases hr r with rfl | rfl <;> rcases hr c with rfl | rfl <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e (rotMat α), hsub, Matrix.det_blockDiagonal]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Matrix.det_fin_two]
  calc
    B i 0 0 * B i 1 1 - B i 0 1 * B i 1 0
        = Real.cos (α i) ^ 2 + Real.sin (α i) ^ 2 := by dsimp [B]; ring
    _ = 1 := Real.cos_sq_add_sin_sq (α i)

private lemma repr_smul_basis_eq_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (f : ι → ℝ) (i j : ι) :
    b.repr (f j • b j) i = Matrix.diagonal f i j := by
  rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_true_of (rfl : i = i), ite_true_of (rfl : i = i), mul_one]
  · have hji : j ≠ i := fun h => hij h.symm
    rw [ite_false_of_not hji, ite_false_of_not hij, mul_zero]

private lemma finsupp_univ_sum_apply {ι : Type*} [Fintype ι] (f : ι → ι →₀ ℝ) (i : ι) :
    (∑ x, f x) i = ∑ x, f x i :=
  map_sum (Finsupp.applyAddHom i) f Finset.univ

private lemma repr_smul_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (c : ℝ) (g : ι → ℝ) (i : ι) :
    b.repr (c • ∑ k, g k • b k) i = c * g i := by
  rw [map_smul, map_sum, Finsupp.smul_apply, smul_eq_mul, finsupp_univ_sum_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
  · intro k _ hki
    rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      ite_false_of_not hki, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- (ID), THE DETERMINANT IDENTITY: in the doubled basis `b ⊕ b` the determinant of the `2n` rays of a facet is the
determinant of the sine form `N[i, j] = sin(β_j - α_i) Y[i, j]` (X+ rays `e^(iα_i) b_i`, X- rays `e^(iβ_j) y_j`,
`y_j = ∑_i Y[i, j] b_i`). -/
theorem rays_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (α β : ι → ℝ) (Y : ι → ι → ℝ) :
    (b.prod b).det (Sum.elim (fun i => rayOf (α i) (b i)) (fun j => rayOf (β j) (∑ i, Y i j • b i))) =
      Matrix.det (Matrix.of fun i j => Real.sin (β j - α i) * Y i j) := by
  let F : ι ⊕ ι → V × V :=
    Sum.elim (fun i => rayOf (α i) (b i)) (fun j => rayOf (β j) (∑ i, Y i j • b i))
  have hmat : (b.prod b).toMatrix F =
      Matrix.fromBlocks
        (Matrix.diagonal fun i => Real.cos (α i))
        (Matrix.of fun i j => Real.cos (β j) * Y i j)
        (Matrix.diagonal fun i => Real.sin (α i))
        (Matrix.of fun i j => Real.sin (β j) * Y i j) := by
    ext (i | i) (j | j)
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Matrix.fromBlocks_apply₁₁]
      exact repr_smul_basis_eq_diag b (fun k => Real.cos (α k)) i j
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply]
      exact repr_smul_sum_basis b (Real.cos (β j)) (fun k => Y k j) i
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₁]
      exact repr_smul_basis_eq_diag b (fun k => Real.sin (α k)) i j
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
      exact repr_smul_sum_basis b (Real.sin (β j)) (fun k => Y k j) i
  have hmul : rotMat α * (b.prod b).toMatrix F =
      Matrix.fromBlocks
        (1 : Matrix ι ι ℝ)
        (Matrix.of fun i j => Real.cos (β j - α i) * Y i j)
        (0 : Matrix ι ι ℝ)
        (Matrix.of fun i j => Real.sin (β j - α i) * Y i j) := by
    rw [rotMat, hmat, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_true_of (rfl : i = i), ite_true_of (rfl : i = i), ite_true_of (rfl : i = i)]
        calc
          Real.cos (α i) * Real.cos (α i) + Real.sin (α i) * Real.sin (α i)
              = Real.cos (α i) ^ 2 + Real.sin (α i) ^ 2 := by ring
          _ = 1 := Real.cos_sq_add_sin_sq (α i)
      · rw [ite_false_of_not hij, ite_false_of_not hij, ite_false_of_not hij]
        ring
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.of_apply, Real.cos_sub]
      ring
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_true_of (rfl : i = i), ite_true_of (rfl : i = i)]
        ring
      · rw [ite_false_of_not hij, ite_false_of_not hij]
        ring
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.of_apply, Real.sin_sub]
      ring
  change (b.prod b).det F = _
  calc
    (b.prod b).det F
        = 1 * ((b.prod b).toMatrix F).det := by rw [Module.Basis.det_apply, one_mul]
    _ = (rotMat α).det * ((b.prod b).toMatrix F).det := by rw [det_rotMat α]
    _ = (rotMat α * (b.prod b).toMatrix F).det := (Matrix.det_mul _ _).symm
    _ = (Matrix.fromBlocks
          (1 : Matrix ι ι ℝ)
          (Matrix.of fun i j => Real.cos (β j - α i) * Y i j)
          (0 : Matrix ι ι ℝ)
          (Matrix.of fun i j => Real.sin (β j - α i) * Y i j)).det := by rw [hmul]
    _ = (Matrix.of fun i j => Real.sin (β j - α i) * Y i j).det := by
          rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- THE `W`-ACTION ON BOTH COPIES: `det(g ⊕ g) = det(g)²`, so it does not change the sign of a facet determinant. -/
theorem prod_det_map {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (g : V →ₗ[ℝ] V)
    (F : ι ⊕ ι → V × V) :
    (b.prod b).det ((LinearMap.prodMap g g) ∘ F) = LinearMap.det g ^ 2 * (b.prod b).det F := by
  rw [Module.Basis.det_comp, ← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b,
    LinearMap.toMatrix_prodMap, Matrix.det_fromBlocks_zero₂₁, sq]

/-- A CHANGE OF THE DOUBLED BASIS multiplies by a square: `det_(b ⊕ b)(b' ⊕ b') = det_b(b')²`. -/
theorem prod_det_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b b' : Module.Basis ι ℝ V) :
    (b.prod b).det (b'.prod b') = b.det b' ^ 2 := by
  have hmat : (b.prod b).toMatrix (b'.prod b') =
      Matrix.fromBlocks (b.toMatrix b') 0 0 (b.toMatrix b') := by
    ext (i | i) (j | j)
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_apply_inl_fst,
        Matrix.fromBlocks_apply₁₁, Module.Basis.toMatrix_apply]
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_apply_inr_fst,
        map_zero, Finsupp.zero_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Module.Basis.prod_apply_inl_snd,
        map_zero, Finsupp.zero_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Module.Basis.prod_apply_inr_snd,
        Matrix.fromBlocks_apply₂₂, Module.Basis.toMatrix_apply]
  rw [Module.Basis.det_apply, Module.Basis.det_apply, hmat, Matrix.det_fromBlocks_zero₂₁, sq]

end Rays

section Cramer

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- CRAMER: replacing `f u` by `w = ∑ c_k f_k` multiplies every determinant by `c u`. -/
theorem det_update_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ)
    (c : κ → ℝ) (w : U) (hw : w = ∑ k, c k • f k) :
    e.det (Function.update f u w) = c u * e.det f := by
  rw [hw, e.det.map_update_sum, Finset.sum_eq_single u]
  · rw [e.det.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro k _ hku
    rw [e.det.map_update_smul, e.det.map_update_self _ hku.symm, smul_zero]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- OPPOSITE SIGNS AT A RIDGE: if the two determinants have opposite signs, the new vector has a NEGATIVE coordinate
on the vector it replaces. -/
theorem coord_neg_of_det_mul_neg {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ)
    (c : κ → ℝ) (w : U) (hw : w = ∑ k, c k • f k) (hneg : e.det f * e.det (Function.update f u w) < 0) :
    c u < 0 := by
  rw [det_update_eq e f u c w hw] at hneg
  rcases lt_or_ge (c u) 0 with hlt | hge
  · exact hlt
  · have hnn : 0 ≤ e.det f * (c u * e.det f) := by
      calc
        0 ≤ c u * (e.det f * e.det f) := mul_nonneg hge (mul_self_nonneg (e.det f))
        _ = e.det f * (c u * e.det f) := by ring
    exact absurd hneg (not_lt_of_ge hnn)

end Cramer

end HXT79
