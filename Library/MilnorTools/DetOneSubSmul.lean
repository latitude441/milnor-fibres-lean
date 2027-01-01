/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RfReflOfNotMem
public import Library.MilnorTools.TwistedSwapRescaled
public import Library.ParkingComplex.Step79.Kit
public import Library.ParkingComplex.Step76.OneSheet
public import Library.ParkingComplex.Step80.Opt77

@[expose] public section

/-!
# The determinant of the weighted window matrix as a characteristic polynomial

HAND PROOF. (1) `gallery_identity` (linear algebra). Let two block matrices be inverse to one another, with nilpotent corner blocks `A` and `B`, and let the
transfer matrix `T(w) = g + w c (1 - w A)⁻¹ a` have the entries `G_ij w^(E_ij - 1)`. Then `T(w⁻¹)` and the transfer matrix of the inverse at `w` are inverse to
one another (`T_mul_T`). This gives a formula for `det (T(w⁻¹) - w² T(w))` (`det_core`), with the factor `det ((1 + w²) - w (A + B))`. For `x = w + w⁻¹` the
differences of powers are Chebyshev values (`S_eval`). So the determinant of the matrix `G`, weighted by Chebyshev values at `x`, is `det G` times the
characteristic polynomial of `A + B` at `x`; both sides are polynomials in `x`, so it holds for all `x`. (2) For two clusters let the space be that of the cut
vectors, a finite-dimensional space of periodic sequences. The shifts up and down on it are unique and nilpotent, and they satisfy the block relations. So (1)
applies with `U + D` in place of `A + B`. (3) `eig_bound`: the seeds of an eigenvector of `U + D` grow under `U + D` at most like `r` times the power `r` of `2
cos(π/(h + 1))` (`seed_bound`), and so each complex eigenvalue has absolute value at most `2 cos(π/(h + 1))`. (4) The bound is reached for a cluster and its
rotation: there the window matrix is `-1`, and the weighted matrix is `0` at `x = 2 cos(π/(h + 1))`. `unitProof_FANCHAR` collects these statements.

FIDELITY. Support file. It states no printed result of the paper.
-/

namespace FANCHAR

open F1 F16 F74

open HXT41 (levIdx)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `a` lists a cluster (each label once), with the nodes as index set. -/
def Lists (χ : Bicolouring cs) (a : B → B →₀ ℝ) : Prop := Function.Injective a ∧ IsCluster χ (Finset.univ.image a)

/-- The root of the lift number `m` of the label `v`: `(-γ)^m v`, with the Coxeter element `γ` of the bipartite sequence. -/
noncomputable def lft (χ : Bicolouring cs) (m : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) v

/-- The time of the lift number `m` of the label `v`: the level of `v` plus `m (h + 2)`. -/
noncomputable def time (χ : Bicolouring cs) (v : B →₀ ℝ) (m : ℤ) : ℤ := (levIdx χ v : ℤ) + m * ((χ.order : ℤ) + 2)

/-- The number of the lift of the label `v` that has its time in the window `[T - h, T + 1]`, where `T` is the level of the label `w`. -/
noncomputable def num (χ : Bicolouring cs) (v w : B →₀ ℝ) : ℤ :=
  if (levIdx χ v : ℤ) < levIdx χ w - χ.order then 1 else if (levIdx χ v : ℤ) ≤ levIdx χ w + 1 then 0 else -1

/-- `G` is the matrix of the coefficients `G_ab` of the roots of `a'` in the lifts of `a` in their windows. -/
def IsWindow (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : Prop := ∀ j, a' j = ∑ i, G i j • lft χ (num χ (a i) (a' j)) (a i)

/-- The time difference `E_ab = t_b + 1 - t_a`. -/
noncomputable def Eab (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (i j : B) : ℤ := (levIdx χ (a' j) : ℤ) + 1 - time χ (a i) (num χ (a i) (a' j))

/-- The space `H`: the real vector space with a basis indexed by all lifts `(i, m)` of the labels of `a`. -/
def HH (B : Type) : Type := (B × ℤ) →₀ ℝ

noncomputable instance (B : Type) : AddCommGroup (HH B) := inferInstanceAs (AddCommGroup ((B × ℤ) →₀ ℝ))

noncomputable instance (B : Type) : Module ℝ (HH B) := inferInstanceAs (Module ℝ ((B × ℤ) →₀ ℝ))

/-- The basis vector of the lift number `m` of the label `a i`. -/
noncomputable def eA (p : B × ℤ) : HH B := (Finsupp.single p 1 : (B × ℤ) →₀ ℝ)

/-- The vector of the lift number `m` of the label `a' j`: the combination of the basis vectors with the coefficients `G_ab`. -/
noncomputable def eB (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (p : B × ℤ) : HH B := ∑ i, G i p.1 • eA (i, p.2 + num χ (a i) (a' p.1))

/-- The shift of `H`: each lift goes to the next lift of the same label. -/
noncomputable def shft (B : Type) : HH B →ₗ[ℝ] HH B :=
  (Finsupp.lmapDomain ℝ ℝ fun p => (p.1, p.2 + 1) : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] ((B × ℤ) →₀ ℝ))

/-- The span of the vectors of the lifts of `a` with a time in `S`. -/
noncomputable def spA (χ : Bicolouring cs) (a : B → B →₀ ℝ) (S : Set ℤ) : Submodule ℝ (HH B) := Submodule.span ℝ (eA '' {p | time χ (a p.1) p.2 ∈ S})

/-- The span of the vectors of the lifts of `a'` with a time in `S`. -/
noncomputable def spB (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (S : Set ℤ) : Submodule ℝ (HH B) :=
  Submodule.span ℝ (eB χ a a' G '' {p | time χ (a' p.1) p.2 ∈ S})

/-- The cut space at `s`: the vectors that need only lifts of `a` before `s`, and only lifts of `a'` from `s` on. -/
noncomputable def cut (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) : Submodule ℝ (HH B) := spA χ a (Set.Iio s) ⊓ spB χ a a' G (Set.Ici s)

/-- The space of the cut vectors modulo the shift, as the space of the sequences `w` with `w s` in the cut space at `s` and `w (s + h + 2) = shift (w s)`. -/
def cutSeq (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : Submodule ℝ (ℤ → HH B) where
  carrier := {w | (∀ s, w s ∈ cut χ a a' G s) ∧ ∀ s, w (s + ((χ.order : ℤ) + 2)) = shft B (w s)}
  add_mem' := fun {v w} hv hw => ⟨fun s => add_mem (hv.1 s) (hw.1 s), fun s => by rw [Pi.add_apply, Pi.add_apply, map_add, hv.2, hw.2]⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun s => by simp⟩
  smul_mem' := fun r w hw => ⟨fun s => Submodule.smul_mem _ r (hw.1 s), fun s => by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hw.2]⟩

/-- `U` is the operator "up": its value at `s` is the projection of the value at `s - 1` to the cut space at `s`, along the span of the lifts of `a'` before
`s` and the lifts of `a` from `s` on. -/
def IsUp (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (U : Module.End ℝ (cutSeq χ a a' G)) : Prop :=
  ∀ w s, w.1 (s - 1) - (U w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)

/-- `D` is the operator "down": its value at `s` is the projection of the value at `s + 1` to the cut space at `s`. -/
def IsDn (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (D : Module.End ℝ (cutSeq χ a a' G)) : Prop :=
  ∀ w s, w.1 (s + 1) - (D w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)

/-- The matrix `([E_ab]_m G_ab)`, where `[k]_m = S_{k-1}(m)` with the rescaled Chebyshev polynomials of the second kind, so `[k]_{2 cos θ} = sin(kθ)/sin θ`. -/
noncomputable def brM (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (m : ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => (Polynomial.Chebyshev.S ℝ (Eab χ a a' i j - 1)).eval m * G i j

end Defs

def UNIT_FANCHAR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → (∃! G : Matrix B B ℝ, IsWindow χ a a' G) ∧ ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ((∃ (K : B → B → ℝ) (n : B → B → ℤ), (∀ i j, K j i ≠ 0 → (levIdx χ (a i) : ℤ) ≤ time χ (a' j) (n i j) ∧ time χ (a' j) (n i j) ≤ levIdx χ (a i) + χ.order) ∧
          (∀ i, a i = ∑ j, K j i • lft χ (n i j) (a' j)) ∧ ∀ i m, eA (i, m) = ∑ j, K j i • eB χ a a' G (j, m + n i j)) ∧
        LinearIndependent ℝ (eB χ a a' G) ∧ Submodule.span ℝ (Set.range (eB χ a a' G)) = ⊤) ∧
      (Module.Finite ℝ (cutSeq χ a a' G) ∧ (∃! U, IsUp χ a a' G U) ∧ ∃! D, IsDn χ a a' G D) ∧
      ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D →
        (∀ m : ℝ, (brM χ a a' G m).det = G.det * LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D))) ∧
        ∀ z : ℂ, Module.End.HasEigenvalue ((U + D).baseChange ℂ) z → ‖z‖ ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) ∧
    ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (U D : Module.End ℝ (cutSeq χ a a' G)), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
      IsUp χ a a' G U ∧ IsDn χ a a' G D ∧ Module.End.HasEigenvalue (U + D) (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)))

end FANCHAR

namespace FANGAL

open Matrix

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- the transfer matrix -/
noncomputable def T (A : Matrix κ κ ℝ) (a : Matrix κ ι ℝ) (c : Matrix ι κ ℝ) (g : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  g + w • (c * (1 - w • A)⁻¹ * a)

theorem det_one_sub_smul {A : Matrix κ κ ℝ} (hA : IsNilpotent A) (w : ℝ) : (1 - w • A).det = 1 := by
  have h : IsNilpotent (w • A) := by
    obtain ⟨n, hn⟩ := hA
    exact ⟨n, by rw [smul_pow, hn, smul_zero]⟩
  have h2 : (w • A).charpoly = Polynomial.X ^ Fintype.card κ :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have h3 := congrArg (Polynomial.eval 1) h2
  rw [Matrix.eval_charpoly] at h3
  simpa using h3

section Id

variable {A B : Matrix κ κ ℝ} {a b : Matrix κ ι ℝ} {c d : Matrix ι κ ℝ} {g e : Matrix ι ι ℝ}

theorem blocks (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) :
    (A * B + a * d = 1 ∧ A * b + a * e = 0 ∧ c * B + g * d = 0 ∧ c * b + g * e = 1) ∧
    (B * A + b * c = 1 ∧ B * a + b * g = 0 ∧ d * A + e * c = 0 ∧ d * a + e * g = 1) := by
  have hQ' : fromBlocks B b d e * fromBlocks A a c g = 1 := _root_.mul_eq_one_comm.mp hQ
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hQ hQ'
  exact ⟨hQ, hQ'⟩

theorem det_T (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B)
    {w : ℝ} (hw : w ≠ 0) :
    (T A a c g w).det = (-w) ^ Fintype.card κ * (fromBlocks A a c g).det := by
  obtain ⟨-, h1, h2, -, -⟩ := blocks hQ
  have hu : IsUnit (1 - w • A) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_one_sub_smul hA]; exact isUnit_one
  let _ := hu.invertible
  have e1 : (fromBlocks (1 - w • A) (-(w • a)) c g).det = (T A a c g w).det := by
    rw [Matrix.det_fromBlocks₁₁, det_one_sub_smul hA, one_mul, Matrix.invOf_eq_nonsing_inv]
    congr 1
    simp only [T, Matrix.mul_neg, Matrix.mul_smul, sub_neg_eq_add]
  have e2 : fromBlocks (1 - w • A) (-(w • a)) c g = fromBlocks (B - w • 1) b 0 1 * fromBlocks A a c g := by
    rw [fromBlocks_multiply]
    congr 1
    · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← h1]; abel
    · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_add_eq_add_sub, h2, zero_sub]
    · simp
    · simp
  have e3 : (B - w • (1 : Matrix κ κ ℝ)).det = (-w) ^ Fintype.card κ := by
    have : B - w • (1 : Matrix κ κ ℝ) = (-w) • (1 - w⁻¹ • B) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hw, neg_smul, neg_smul, one_smul]; abel
    rw [this, Matrix.det_smul, det_one_sub_smul hB, mul_one]
  rw [← e1, e2, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, e3]

/-- `(g + u c R a) (e + w d S b) = 1 - c (R + S - 1 - u w R S + (R - 1)(S - 1)) b`, `R = (1 - u A)⁻¹`, `S = (1 - w B)⁻¹`. -/
theorem T_mul_T (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B) (u w : ℝ) :
    T A a c g u * T B b d e w =
      1 - c * ((1 - u * w) • ((1 - u • A)⁻¹ * (1 - w • B)⁻¹)) * b := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := blocks hQ
  have hR : (1 - u • A)⁻¹ * (1 - u • A) = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [det_one_sub_smul hA]; exact isUnit_one)
  have hS : (1 - w • B) * (1 - w • B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_one_sub_smul hB]; exact isUnit_one)
  unfold T
  set R := (1 - u • A)⁻¹ with hRd
  set S := (1 - w • B)⁻¹ with hSd
  have hR' : u • (R * A) = R - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hR
    rw [← hR]; abel
  have hS' : w • (B * S) = S - 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hS
    rw [← hS]; abel
  have t1 : g * e = 1 - c * b := by rw [← h4]; abel
  have t2 : g * d = -(c * B) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
  have t3 : a * e = -(A * b) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
  have t4 : a * d = 1 - A * B := by rw [← h1]; abel
  have s2 : g * (w • (d * S * b)) = -(c * (S - 1) * b) := by
    rw [← hS']
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
    rw [t2]; simp only [Matrix.neg_mul, Matrix.mul_assoc, smul_neg]
  have s3 : u • (c * R * a) * e = -(c * (R - 1) * b) := by
    rw [← hR']
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [t3]; simp only [Matrix.mul_neg, smul_neg]
  have s4 : u • (c * R * a) * (w • (d * S * b)) = c * ((u * w) • (R * S) - (R - 1) * (S - 1)) * b := by
    have : u • (c * R * a) * (w • (d * S * b)) = (u * w) • (c * (R * (a * d) * S) * b) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]
      rw [mul_comm]
    rw [this, t4, ← hR', ← hS']
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub, smul_smul]
    rw [mul_comm w u]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, s2, s3, s4, t1]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, sub_smul, one_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  abel

theorem det_core (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B)
    {w : ℝ} (hw : w ≠ 0) :
    (T A a c g w⁻¹ - w ^ 2 • T A a c g w).det =
      (1 - w ^ 2) ^ Fintype.card ι * ((1 + w ^ 2) • (1 : Matrix κ κ ℝ) - w • (A + B)).det * (T A a c g w⁻¹).det := by
  obtain ⟨-, h1, -, -, -⟩ := blocks hQ
  have k1 : T A a c g w⁻¹ * T B b d e w = 1 := by
    rw [T_mul_T hQ hA hB, inv_mul_cancel₀ hw]; simp
  have k1' := _root_.mul_eq_one_comm.mp k1
  have k2 := T_mul_T hQ hA hB w w
  set R := (1 - w • A)⁻¹ with hRd
  set S := (1 - w • B)⁻¹ with hSd
  have k3 : T A a c g w⁻¹ - w ^ 2 • T A a c g w =
      ((1 - w ^ 2) • (1 + w ^ 2 • (c * (R * S) * b))) * T A a c g w⁻¹ := by
    have : (1 - w ^ 2) • (1 + w ^ 2 • (c * (R * S) * b)) = 1 - w ^ 2 • (T A a c g w * T B b d e w) := by
      have q : c * ((1 - w * w) • (R * S)) * b = (1 - w * w) • (c * (R * S) * b) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [k2, q]
      generalize c * (R * S) * b = X
      module
    rw [this, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, k1', Matrix.mul_one]
  have hR : (1 - w • A) * R = 1 := Matrix.mul_nonsing_inv _ (by rw [det_one_sub_smul hA]; exact isUnit_one)
  have hS : (1 - w • B) * S = 1 := Matrix.mul_nonsing_inv _ (by rw [det_one_sub_smul hB]; exact isUnit_one)
  have k4 : (1 + w ^ 2 • (c * (R * S) * b)).det = ((1 + w ^ 2) • (1 : Matrix κ κ ℝ) - w • (A + B)).det := by
    have e1 : (1 + w ^ 2 • (c * (R * S) * b)).det = (1 + (w ^ 2 • (S * b * c)) * R).det := by
      have : w ^ 2 • (c * (R * S) * b) = (c * R) * (w ^ 2 • (S * b)) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
      rw [this, Matrix.det_one_add_mul_comm]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have e2 : (1 - w • B) * (1 + (w ^ 2 • (S * b * c)) * R) * (1 - w • A) = (1 + w ^ 2) • (1 : Matrix κ κ ℝ) - w • (A + B) := by
      have hR2 : R * (1 - w • A) = 1 := _root_.mul_eq_one_comm.mp hR
      have : (1 - w • B) * (1 + (w ^ 2 • (S * b * c)) * R) * (1 - w • A) =
          (1 - w • B) * (1 - w • A) + w ^ 2 • (((1 - w • B) * S) * (b * c) * (R * (1 - w • A))) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [this, hS, hR2, Matrix.one_mul, Matrix.mul_one]
      have hbc : b * c = 1 - B * A := by rw [← h1]; abel
      rw [hbc]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul,
        add_smul, one_smul, smul_add, ← pow_two]
      abel
    have e3 := congrArg Matrix.det e2
    rw [Matrix.det_mul, Matrix.det_mul, det_one_sub_smul hA, det_one_sub_smul hB, one_mul, mul_one] at e3
    rw [e1, e3]
  rw [k3, Matrix.det_mul, Matrix.det_smul, k4]

/-- The Chebyshev value: `[e]_{w + w⁻¹} (w - w⁻¹) = w^e - w^{-e}`. -/
theorem S_eval {w : ℝ} (hw : w ≠ 0) (e : ℤ) :
    (Polynomial.Chebyshev.S ℝ (e - 1)).eval (w + w⁻¹) * (w - w⁻¹) = w ^ e - w ^ (-e) := by
  have key : ∀ n : ℕ, (Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1)).eval (w + w⁻¹) * (w - w⁻¹) = w ^ n - (w⁻¹) ^ n ∧
      (Polynomial.Chebyshev.S ℝ ((n : ℤ))).eval (w + w⁻¹) * (w - w⁻¹) = w ^ (n + 1) - (w⁻¹) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have h := Polynomial.Chebyshev.S_add_one ℝ (n : ℤ)
      push_cast
      rw [h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_mul, mul_assoc, ih.1, ih.2]
      have hi : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
      have p1 : w⁻¹ * w ^ (n + 1) = w ^ n := by rw [pow_succ']; rw [← mul_assoc, mul_comm w⁻¹ w, hi, one_mul]
      have p2 : w * w⁻¹ ^ (n + 1) = w⁻¹ ^ n := by rw [pow_succ']; rw [← mul_assoc, hi, one_mul]
      have : (w + w⁻¹) * (w ^ (n + 1) - w⁻¹ ^ (n + 1)) =
          w * w ^ (n + 1) + w⁻¹ * w ^ (n + 1) - w * w⁻¹ ^ (n + 1) - w⁻¹ * w⁻¹ ^ (n + 1) := by ring
      rw [this, p1, p2, pow_succ' w (n + 1), pow_succ' w⁻¹ (n + 1)]; ring
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · rw [(key n).1]; simp
  · have h := Polynomial.Chebyshev.S_neg_sub_one ℝ (n : ℤ)
    rw [h, Polynomial.eval_neg, neg_mul, (key n).1]; simp

/-- the weighted matrix `G o [E]_x` -/
noncomputable def galleryMatrix (G : Matrix ι ι ℝ) (E : ι → ι → ℤ) (x : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (Polynomial.Chebyshev.S ℝ (E i j - 1)).eval x * G i j

/-- **The gallery determinant identity**, matrix form. -/
theorem gallery_identity (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (G : Matrix ι ι ℝ) (E : ι → ι → ℤ)
    (hG : ∀ w : ℝ, w ≠ 0 → ∀ i j, T A a c g w i j = G i j * w ^ (E i j - 1)) (x : ℝ) :
    (galleryMatrix G E x).det = G.det * (A + B).charpoly.eval x := by
  have hG1 : T A a c g 1 = G := by ext i j; simp [hG 1 one_ne_zero i j]
  have main : ∀ w : ℝ, 0 < w → w < 1 → (galleryMatrix G E (w + w⁻¹)).det = G.det * (A + B).charpoly.eval (w + w⁻¹) := by
    intro w h0 h1
    have hw : w ≠ 0 := h0.ne'
    have hz : (1 - w ^ 2) ≠ 0 := by nlinarith
    have m1 : T A a c g w⁻¹ - w ^ 2 • T A a c g w = (1 - w ^ 2) • galleryMatrix G E (w + w⁻¹) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hG _ (inv_ne_zero hw), hG _ hw, smul_eq_mul, smul_eq_mul]
      simp only [galleryMatrix, Matrix.of_apply]
      have s := S_eval hw (E i j)
      have q1 : (w⁻¹) ^ (E i j - 1) = w * w ^ (-(E i j)) := by
        rw [_root_.inv_zpow, ← _root_.zpow_neg, ← zpow_one_add₀ hw]; congr 1; ring
      have q2 : w ^ 2 * w ^ (E i j - 1) = w * w ^ (E i j) := by
        rw [← zpow_natCast, ← zpow_add₀ hw, ← zpow_one_add₀ hw]; congr 1; push_cast; ring
      have q3 : (1 - w ^ 2) = -(w * (w - w⁻¹)) := by field_simp; ring
      calc G i j * w⁻¹ ^ (E i j - 1) - w ^ 2 * (G i j * w ^ (E i j - 1))
          = G i j * (w⁻¹ ^ (E i j - 1) - w ^ 2 * w ^ (E i j - 1)) := by ring
        _ = -(w * (w ^ (E i j) - w ^ (-(E i j)))) * G i j := by rw [q1, q2]; ring
        _ = _ := by rw [← s, q3]; ring
    have m2 := det_core hQ hA hB hw
    rw [m1, Matrix.det_smul, det_T hQ hA hB (inv_ne_zero hw)] at m2
    have m3 := det_T hQ hA hB one_ne_zero
    rw [hG1] at m3
    have m4 : ((1 + w ^ 2) • (1 : Matrix κ κ ℝ) - w • (A + B)).det = w ^ Fintype.card κ * (A + B).charpoly.eval (w + w⁻¹) := by
      rw [Matrix.eval_charpoly, ← Matrix.det_smul]
      congr 1
      rw [smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul]
      congr 2
      field_simp; ring
    rw [m4] at m2
    have m5 := mul_left_cancel₀ (pow_ne_zero _ hz) (m2.trans (mul_assoc _ _ _))
    rw [m5, m3]
    have : w ^ Fintype.card κ * (-w⁻¹) ^ Fintype.card κ = (-1) ^ Fintype.card κ := by
      rw [← mul_pow]; congr 1; field_simp
    calc _ = (w ^ Fintype.card κ * (-w⁻¹) ^ Fintype.card κ) * (fromBlocks A a c g).det * (A + B).charpoly.eval (w + w⁻¹) := by ring
      _ = _ := by rw [this]
  let P : Polynomial ℝ := (Matrix.of fun i j => Polynomial.Chebyshev.S ℝ (E i j - 1) * Polynomial.C (G i j) : Matrix ι ι (Polynomial ℝ)).det
  have hP : ∀ y, P.eval y = (galleryMatrix G E y).det := by
    intro y
    change Polynomial.evalRingHom y (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [galleryMatrix]
  have hinf : Set.Infinite {y : ℝ | P.eval y = (Polynomial.C G.det * (A + B).charpoly).eval y} := by
    have hinj : Set.InjOn (fun w : ℝ => w + w⁻¹) (Set.Ioo 0 1) := by
      intro u hu v hv huv
      have hu0 : u ≠ 0 := hu.1.ne'
      have hv0 : v ≠ 0 := hv.1.ne'
      have h2 : (u - v) * (u * v - 1) = 0 := by
        have : u + u⁻¹ = v + v⁻¹ := huv
        field_simp at this
        linarith
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · nlinarith [hu.1, hu.2, hv.1, hv.2, mul_pos hu.1 hv.1]
    refine ((Set.Ioo_infinite (zero_lt_one' ℝ)).image hinj).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_ofPred_eq, hP, Polynomial.eval_mul, Polynomial.eval_C]
    exact main w hw.1 hw.2
  have := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  rw [← hP, this, Polynomial.eval_mul, Polynomial.eval_C]

end Id

end FANGAL

namespace FANCHAR

open Module

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

section Abs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]

/-- the time of a lift -/
def tm (α : ι → ℤ) (L : ℤ) (p : ι × ℤ) : ℤ := α p.1 + p.2 * L

open Classical in
/-- the projection to the part with times in `S` -/
noncomputable def tr (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) (S : ℤ → Prop) : H →ₗ[ℝ] H :=
  b.constr ℝ fun p => if S (τ p) then b p else 0

open Classical in
theorem repr_tr (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) (S : ℤ → Prop) (w : H) (p : ι × ℤ) :
    b.repr (tr b τ S w) p = if S (τ p) then b.repr w p else 0 := by
  have : (Finsupp.lapply p ∘ₗ b.repr.toLinearMap ∘ₗ tr b τ S : H →ₗ[ℝ] ℝ) = (if S (τ p) then (1 : ℝ) else 0) • (Finsupp.lapply p ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun q => ?_
    simp only [LinearMap.comp_apply, tr, Basis.constr_basis, LinearMap.smul_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, smul_eq_mul]
    by_cases hq : S (τ q)
    · rw [ite_eq_left hq]
      by_cases hpq : q = p
      · subst hpq; simp [hq]
      · simp [Finsupp.single_apply, hpq]
    · rw [ite_eq_right hq]
      by_cases hpq : q = p
      · subst hpq; simp [hq]
      · simp [Finsupp.single_apply, hpq]
  have h := LinearMap.congr_fun this w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, smul_eq_mul] at h
  rw [h]; split_ifs <;> simp

/-- the support of `w` in the basis `b` has times in `S` -/
def Sup (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) (S : ℤ → Prop) (w : H) : Prop := ∀ p, b.repr w p ≠ 0 → S (τ p)

theorem Sup.add {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {v w : H} (hv : Sup b τ S v) (hw : Sup b τ S w) : Sup b τ S (v + w) := by
  intro p hp
  by_contra h
  have h1 : b.repr v p = 0 := by_contra fun h' => h (hv p h')
  have h2 : b.repr w p = 0 := by_contra fun h' => h (hw p h')
  exact hp (by rw [map_add, Finsupp.add_apply, h1, h2, add_zero])

theorem Sup.smul {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {v : H} (r : ℝ) (hv : Sup b τ S v) : Sup b τ S (r • v) := by
  intro p hp
  exact hv p fun h => hp (by rw [map_smul, Finsupp.smul_apply, h, smul_zero])

theorem Sup.sub {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {v w : H} (hv : Sup b τ S v) (hw : Sup b τ S w) : Sup b τ S (v - w) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w]; exact hv.add (hw.smul _)

theorem Sup.zero {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} : Sup b τ S (0 : H) := fun p hp => absurd (by simp) hp

theorem Sup.mono {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S S' : ℤ → Prop} {v : H} (hv : Sup b τ S v) (h : ∀ t, S t → S' t) : Sup b τ S' v :=
  fun p hp => h _ (hv p hp)

theorem sup_tr (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) (S : ℤ → Prop) (w : H) : Sup b τ S (tr b τ S w) := by
  intro p hp
  by_contra h
  exact hp (by rw [repr_tr, ite_eq_right h])

theorem tr_eq_self {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {w : H} (hw : Sup b τ S w) : tr b τ S w = w := by
  apply b.repr.injective; ext p
  rw [repr_tr]
  by_cases h : S (τ p)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; by_contra h'; exact h (hw p (Ne.symm h'))

theorem tr_eq_zero {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {w : H} (hw : Sup b τ (fun t => ¬ S t) w) : tr b τ S w = 0 := by
  apply b.repr.injective; ext p
  rw [repr_tr, map_zero, Finsupp.zero_apply]
  by_cases h : S (τ p)
  · rw [ite_eq_left h]; by_contra h'; exact hw p h' h
  · rw [ite_eq_right h]

/-- change of basis: the support condition moves along the expansions of the basis vectors -/
theorem Sup.trans {b b' : Basis (ι × ℤ) ℝ H} {τ τ' : ι × ℤ → ℤ} {S S' : ℤ → Prop} {w : H} (hw : Sup b τ S w)
    (h : ∀ q, S (τ q) → Sup b' τ' S' (b q)) : Sup b' τ' S' w := by
  intro p hp
  rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at hp
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hne
  exact h q (hw q (Finsupp.mem_support_iff.1 hq)) p (right_ne_zero_of_mul hne)

/-- the data: two bases with times, the shift, and the ranges of the times in the expansions -/
structure Dat (bA bB : Basis (ι × ℤ) ℝ H) (α β : ι → ℤ) (h : ℕ) (sh : H →ₗ[ℝ] H) : Prop where
  shA : ∀ i m, sh (bA (i, m)) = bA (i, m + 1)
  shB : ∀ i m, sh (bB (i, m)) = bB (i, m + 1)
  a0 : ∀ i, 0 ≤ α i
  a1 : ∀ i, α i < h + 2
  BA : ∀ q, Sup bA (tm α (h + 2)) (fun t => t ≤ tm β (h + 2) q ∧ tm β (h + 2) q - h ≤ t) (bB q)
  AB : ∀ p, Sup bB (tm β (h + 2)) (fun t => tm α (h + 2) p ≤ t ∧ t ≤ tm α (h + 2) p + h) (bA p)

variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H}

theorem repr_sh {b : Basis (ι × ℤ) ℝ H} (hs : ∀ i m, sh (b (i, m)) = b (i, m + 1)) (w : H) (i : ι) (m : ℤ) :
    b.repr (sh w) (i, m + 1) = b.repr w (i, m) := by
  have : (Finsupp.lapply (i, m + 1) ∘ₗ b.repr.toLinearMap ∘ₗ sh : H →ₗ[ℝ] ℝ) = Finsupp.lapply (i, m) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun q => ?_
    obtain ⟨j, n⟩ := q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, hs, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, add_left_inj]
  exact LinearMap.congr_fun this w

theorem sh_inj {b : Basis (ι × ℤ) ℝ H} (hs : ∀ i m, sh (b (i, m)) = b (i, m + 1)) {w : H} (hw : sh w = 0) : w = 0 := by
  apply b.repr.injective; ext ⟨i, m⟩
  rw [← repr_sh hs, hw]; simp

theorem tm_succ (α : ι → ℤ) (L : ℤ) (i : ι) (m : ℤ) : tm α L (i, m + 1) = tm α L (i, m) + L := by unfold tm; ring

theorem tr_sh {b : Basis (ι × ℤ) ℝ H} {L : ℤ} {γ : ι → ℤ} (hs : ∀ i m, sh (b (i, m)) = b (i, m + 1)) {S S' : ℤ → Prop} (w : H)
    (hS : ∀ t, S t ↔ S' (t + L)) : tr b (tm γ L) S' (sh w) = sh (tr b (tm γ L) S w) := by
  apply b.repr.injective; ext ⟨i, m⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by ring⟩
  rw [repr_tr, repr_sh hs, repr_sh hs, repr_tr, tm_succ]
  by_cases h : S (tm γ L (i, m))
  · rw [ite_eq_left h, ite_eq_left ((hS _).1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hS _).2 h'))]

/-- the cut space at `s`: no `A`-times from `s` on, no `B`-times before `s` -/
def InV (bA bB : Basis (ι × ℤ) ℝ H) (α β : ι → ℤ) (h : ℕ) (s : ℤ) (w : H) : Prop :=
  Sup bA (tm α (h + 2)) (fun t => t < s) w ∧ Sup bB (tm β (h + 2)) (fun t => s ≤ t) w

/-- the periodic sequences of elements of the cut spaces -/
def VV (bA bB : Basis (ι × ℤ) ℝ H) (α β : ι → ℤ) (h : ℕ) (sh : H →ₗ[ℝ] H) : Submodule ℝ (ℤ → H) where
  carrier := {w | (∀ s, InV bA bB α β h s (w s)) ∧ ∀ s, w (s + (h + 2)) = sh (w s)}
  add_mem' := fun {v w} hv hw => ⟨fun s => ⟨(hv.1 s).1.add (hw.1 s).1, (hv.1 s).2.add (hw.1 s).2⟩, fun s => by
    rw [Pi.add_apply, Pi.add_apply, map_add, hv.2, hw.2]⟩
  zero_mem' := ⟨fun s => ⟨Sup.zero, Sup.zero⟩, fun s => by simp⟩
  smul_mem' := fun r w hw => ⟨fun s => ⟨(hw.1 s).1.smul r, (hw.1 s).2.smul r⟩, fun s => by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hw.2]⟩

variable (hd : Dat bA bB α β h sh)

local notation "τA" => tm α ((h : ℤ) + 2)

local notation "τB" => tm β ((h : ℤ) + 2)

include hd in
theorem B_lt {s : ℤ} {w : H} (hw : Sup bB τB (fun t => t < s) w) : Sup bA τA (fun t => t < s) w :=
  hw.trans fun q hq => (hd.BA q).mono fun t ht => by linarith [ht.1]

include hd in
theorem B_ge {s : ℤ} {w : H} (hw : Sup bB τB (fun t => s ≤ t) w) : Sup bA τA (fun t => s - h ≤ t) w :=
  hw.trans fun q hq => (hd.BA q).mono fun t ht => by linarith [ht.2]

include hd in
theorem A_ge {s : ℤ} {w : H} (hw : Sup bA τA (fun t => s ≤ t) w) : Sup bB τB (fun t => s ≤ t) w :=
  hw.trans fun q hq => (hd.AB q).mono fun t ht => by linarith [ht.1]

include hd in
theorem A_lt {s : ℤ} {w : H} (hw : Sup bA τA (fun t => t < s) w) : Sup bB τB (fun t => t < s + h) w :=
  hw.trans fun q hq => (hd.AB q).mono fun t ht => by linarith [ht.2]

theorem tr_split (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) {S S1 S2 : ℤ → Prop} (w : H) (h1 : ∀ t, S t ↔ S1 t ∨ S2 t) (h2 : ∀ t, S1 t → ¬ S2 t) :
    tr b τ S w = tr b τ S1 w + tr b τ S2 w := by
  apply b.repr.injective; ext p
  rw [map_add, Finsupp.add_apply, repr_tr, repr_tr, repr_tr]
  by_cases a1 : S1 (τ p)
  · rw [ite_eq_left a1, ite_eq_right (h2 _ a1), ite_eq_left ((h1 _).2 (Or.inl a1)), add_zero]
  · by_cases a2 : S2 (τ p)
    · rw [ite_eq_right a1, ite_eq_left a2, ite_eq_left ((h1 _).2 (Or.inr a2)), zero_add]
    · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right (fun h => ((h1 _).1 h).elim a1 a2), zero_add]

theorem tr_true (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) {S : ℤ → Prop} (w : H) :
    w = tr b τ S w + tr b τ (fun t => ¬ S t) w := by
  conv_lhs => rw [← tr_eq_self (b := b) (τ := τ) (S := fun _ => True) (w := w) (fun _ _ => trivial)]
  exact tr_split b τ w (fun t => by tauto) (fun t h h' => h' h)

/-- the down operator -/
noncomputable def Dn : VV bA bB α β h sh →ₗ[ℝ] VV bA bB α β h sh where
  toFun w := ⟨fun s => tr bA τA (fun t => t < s) (w.1 (s + 1)), by
    refine ⟨fun s => ⟨sup_tr _ _ _ _, ?_⟩, fun s => ?_⟩ <;> beta_reduce
    · have e := tr_true bA τA (S := fun t => t < s) (w.1 (s + 1))
      rw [show tr bA τA (fun t => t < s) (w.1 (s + 1)) = w.1 (s + 1) - tr bA τA (fun t => ¬ t < s) (w.1 (s + 1)) from eq_sub_of_add_eq e.symm]
      refine ((w.2.1 (s + 1)).2.mono fun t ht => by linarith).sub (A_ge hd ((sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht))
    · rw [show s + ((h : ℤ) + 2) + 1 = (s + 1) + (h + 2) by ring, w.2.2]
      exact tr_sh hd.shA _ fun t => by constructor <;> intro <;> linarith⟩
  map_add' v w := by ext s; simp
  map_smul' r w := by ext s; simp

/-- the up operator -/
noncomputable def Up : VV bA bB α β h sh →ₗ[ℝ] VV bA bB α β h sh where
  toFun w := ⟨fun s => tr bB τB (fun t => s ≤ t) (w.1 (s - 1)), by
    refine ⟨fun s => ⟨?_, sup_tr _ _ _ _⟩, fun s => ?_⟩ <;> beta_reduce
    · have e := tr_true bB τB (S := fun t => s ≤ t) (w.1 (s - 1))
      rw [show tr bB τB (fun t => s ≤ t) (w.1 (s - 1)) = w.1 (s - 1) - tr bB τB (fun t => ¬ s ≤ t) (w.1 (s - 1)) from eq_sub_of_add_eq e.symm]
      refine ((w.2.1 (s - 1)).1.mono fun t ht => by linarith).sub (B_lt hd ((sup_tr _ _ _ _).mono fun t ht => not_le.1 ht))
    · rw [show s + ((h : ℤ) + 2) - 1 = (s - 1) + (h + 2) by ring, w.2.2]
      exact tr_sh hd.shB _ fun t => by constructor <;> intro <;> linarith⟩
  map_add' v w := by ext s; simp
  map_smul' r w := by ext s; simp

theorem Dn_apply (w : VV bA bB α β h sh) (s : ℤ) : (Dn hd w).1 s = tr bA τA (fun t => t < s) (w.1 (s + 1)) := rfl

theorem Up_apply (w : VV bA bB α β h sh) (s : ℤ) : (Up hd w).1 s = tr bB τB (fun t => s ≤ t) (w.1 (s - 1)) := rfl

theorem tr_tr (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) {S S' : ℤ → Prop} (hS : ∀ t, S t → S' t) (w : H) : tr b τ S (tr b τ S' w) = tr b τ S w := by
  apply b.repr.injective; ext p
  rw [repr_tr, repr_tr, repr_tr]
  by_cases a : S (τ p)
  · rw [ite_eq_left a, ite_eq_left a, ite_eq_left (hS _ a)]
  · rw [ite_eq_right a, ite_eq_right a]

theorem Dn_pow (k : ℕ) (w : VV bA bB α β h sh) (s : ℤ) : ((Dn hd ^ (k + 1)) w).1 s = tr bA τA (fun t => t < s) (w.1 (s + (k + 1))) := by
  induction k generalizing s with
  | zero => simp [Dn_apply]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Dn_apply, ih, tr_tr _ _ fun t ht => by linarith]
    congr 2; push_cast; ring

theorem Up_pow (k : ℕ) (w : VV bA bB α β h sh) (s : ℤ) : ((Up hd ^ (k + 1)) w).1 s = tr bB τB (fun t => s ≤ t) (w.1 (s - (k + 1))) := by
  induction k generalizing s with
  | zero => simp [Up_apply]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Up_apply, ih, tr_tr _ _ fun t ht => by linarith]
    congr 2; push_cast; ring

theorem Dn_nil : IsNilpotent (Dn hd) := by
  refine ⟨h + 1, LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)⟩
  rw [Dn_pow]
  exact tr_eq_zero ((B_ge hd (w.2.1 _).2).mono fun t ht => by simp only [not_lt]; linarith)

theorem Up_nil : IsNilpotent (Up hd) := by
  refine ⟨h + 1, LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)⟩
  rw [Up_pow]
  exact tr_eq_zero ((A_lt hd (w.2.1 _).1).mono fun t ht => by simp only [not_le]; linarith)

/-- one label of each time `s`, with the coefficients `y` -/
noncomputable def ins (b : Basis (ι × ℤ) ℝ H) (γ : ι → ℤ) (L : ℤ) (s : ℤ) : (ι → ℝ) →ₗ[ℝ] H where
  toFun y := ∑ j, if L ∣ s - γ j then y j • b (j, (s - γ j) / L) else 0
  map_add' y z := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Pi.add_apply, add_smul]
    · rw [add_zero]
  map_smul' r y := by
    rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    · rw [smul_zero]

theorem ins_apply (b : Basis (ι × ℤ) ℝ H) (γ : ι → ℤ) (L : ℤ) (s : ℤ) (y : ι → ℝ) :
    ins b γ L s y = ∑ j, if L ∣ s - γ j then y j • b (j, (s - γ j) / L) else 0 := rfl

theorem repr_ins (b : Basis (ι × ℤ) ℝ H) (γ : ι → ℤ) {L : ℤ} (hL : 0 < L) (s : ℤ) (y : ι → ℝ) (i : ι) (m : ℤ) :
    b.repr (ins b γ L s y) (i, m) = if tm γ L (i, m) = s then y i else 0 := by
  rw [ins_apply, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · unfold tm
    by_cases hdv : L ∣ s - γ i
    · rw [ite_eq_left hdv, map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply]
      obtain ⟨k, hk⟩ := hdv
      have hk' : (s - γ i) / L = k := by rw [hk, Int.mul_ediv_cancel_left _ hL.ne']
      rw [hk']
      by_cases hkm : k = m
      · subst hkm; rw [ite_eq_left rfl, ite_eq_left (by linarith [mul_comm L k])]; simp
      · rw [ite_eq_right (fun h => hkm (Prod.mk.inj h).2), ite_eq_right, smul_zero]
        intro h'
        exact hkm (mul_left_cancel₀ hL.ne' (by linarith [mul_comm L m]))
    · rw [ite_eq_right hdv, ite_eq_right, map_zero, Finsupp.zero_apply]
      intro h'; exact hdv ⟨m, by linarith [mul_comm L m]⟩
  · intro j _ hj
    split_ifs
    · rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hj (Prod.mk.inj h).1), smul_zero]
    · simp
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sup_ins (b : Basis (ι × ℤ) ℝ H) (γ : ι → ℤ) {L : ℤ} (hL : 0 < L) (s : ℤ) (y : ι → ℝ) : Sup b (tm γ L) (fun t => t = s) (ins b γ L s y) := by
  rintro ⟨i, m⟩ hp
  rw [repr_ins b γ hL] at hp
  by_contra h; exact hp (ite_eq_right h)

theorem ins_sh {b : Basis (ι × ℤ) ℝ H} (hs : ∀ i m, sh (b (i, m)) = b (i, m + 1)) (γ : ι → ℤ) {L : ℤ} (hL : 0 < L) (s : ℤ) (y : ι → ℝ) :
    ins b γ L (s + L) y = sh (ins b γ L s y) := by
  apply b.repr.injective; ext ⟨i, m⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by ring⟩
  rw [repr_ins b γ hL, repr_sh hs, repr_ins b γ hL, tm_succ]
  simp only [add_left_inj]

theorem Lp (h : ℕ) : (0 : ℤ) < (h : ℤ) + 2 := by positivity

/-- column labels to cut vectors -/
noncomputable def aL : (ι → ℝ) →ₗ[ℝ] VV bA bB α β h sh where
  toFun y := ⟨fun s => tr bA τA (fun t => t < s) (ins bB β (h + 2) s y), by
    refine ⟨fun s => ⟨sup_tr _ _ _ _, ?_⟩, fun s => ?_⟩ <;> beta_reduce
    · have e := tr_true bA τA (S := fun t => t < s) (ins bB β (h + 2) s y)
      rw [show tr bA τA (fun t => t < s) (ins bB β (h + 2) s y) = ins bB β (h + 2) s y - tr bA τA (fun t => ¬ t < s) (ins bB β (h + 2) s y) from eq_sub_of_add_eq e.symm]
      refine ((sup_ins bB β (Lp h) s y).mono fun t ht => by simp only [ht, le_refl]).sub (A_ge hd ((sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht))
    · rw [ins_sh hd.shB β (Lp h)]
      exact tr_sh hd.shA _ fun t => by constructor <;> intro <;> linarith⟩
  map_add' v w := by ext s; simp
  map_smul' r w := by ext s; simp

/-- row labels to cut vectors -/
noncomputable def bL : (ι → ℝ) →ₗ[ℝ] VV bA bB α β h sh where
  toFun x := ⟨fun s => tr bB τB (fun t => s ≤ t) (ins bA α (h + 2) (s - 1) x), by
    refine ⟨fun s => ⟨?_, sup_tr _ _ _ _⟩, fun s => ?_⟩ <;> beta_reduce
    · have e := tr_true bB τB (S := fun t => s ≤ t) (ins bA α (h + 2) (s - 1) x)
      rw [show tr bB τB (fun t => s ≤ t) (ins bA α (h + 2) (s - 1) x) = ins bA α (h + 2) (s - 1) x - tr bB τB (fun t => ¬ s ≤ t) (ins bA α (h + 2) (s - 1) x) from eq_sub_of_add_eq e.symm]
      refine ((sup_ins bA α (Lp h) (s - 1) x).mono fun t ht => by simp only [ht]; linarith).sub (B_lt hd ((sup_tr _ _ _ _).mono fun t ht => not_le.1 ht))
    · rw [show s + ((h : ℤ) + 2) - 1 = (s - 1) + (h + 2) by ring, ins_sh hd.shA α (Lp h)]
      exact tr_sh hd.shB _ fun t => by constructor <;> intro <;> linarith⟩
  map_add' v w := by ext s; simp
  map_smul' r w := by ext s; simp

noncomputable def cL : VV bA bB α β h sh →ₗ[ℝ] (ι → ℝ) where
  toFun w i := bA.repr (w.1 (α i + 1)) (i, 0)
  map_add' v w := by ext i; simp
  map_smul' r w := by ext i; simp

noncomputable def dL : VV bA bB α β h sh →ₗ[ℝ] (ι → ℝ) where
  toFun w j := bB.repr (w.1 (β j)) (j, 0)
  map_add' v w := by ext i; simp
  map_smul' r w := by ext i; simp

noncomputable def gL (bA bB : Basis (ι × ℤ) ℝ H) (α β : ι → ℤ) (h : ℕ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun y i := bA.repr (ins bB β (h + 2) (α i) y) (i, 0)
  map_add' v w := by ext i; simp
  map_smul' r w := by ext i; simp

noncomputable def eL (bA bB : Basis (ι × ℤ) ℝ H) (α β : ι → ℤ) (h : ℕ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x j := bB.repr (ins bA α (h + 2) (β j) x) (j, 0)
  map_add' v w := by ext i; simp
  map_smul' r w := by ext i; simp

/-- the coefficient of a lift does not depend on the lift -/
theorem repr_per {b : Basis (ι × ℤ) ℝ H} (hs : ∀ i m, sh (b (i, m)) = b (i, m + 1)) {w : ℤ → H} (hw : ∀ s, w (s + ((h : ℤ) + 2)) = sh (w s)) (s : ℤ) (i : ι) (m : ℤ) :
    b.repr (w (s + m * (h + 2))) (i, m) = b.repr (w s) (i, 0) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show s + ((n : ℤ) + 1) * ((h : ℤ) + 2) = (s + n * (h + 2)) + (h + 2) by ring, hw, repr_sh hs, ih]
  | pred n ih =>
    have e : s + -(n : ℤ) * ((h : ℤ) + 2) = (s + (-(n : ℤ) - 1) * (h + 2)) + (h + 2) := by ring
    have r := repr_sh hs (w (s + (-(n : ℤ) - 1) * (h + 2))) i (-(n : ℤ) - 1)
    rw [sub_add_cancel] at r
    rw [e, hw, r] at ih
    exact ih

theorem ins_d (hd : Dat bA bB α β h sh) (w : VV bA bB α β h sh) (s : ℤ) : ins bB β (h + 2) s (dL w) = tr bB τB (fun t => t = s) (w.1 s) := by
  apply bB.repr.injective; ext ⟨j, m⟩
  rw [repr_ins bB β (Lp h), repr_tr]
  split_ifs with hj
  · change bB.repr (w.1 (β j)) (j, 0) = _
    rw [← hj, ← repr_per hd.shB w.2.2 (β j) j m]; rfl
  · rfl

theorem ins_e (hd : Dat bA bB α β h sh) (x : ι → ℝ) (s : ℤ) : ins bB β (h + 2) s (eL bA bB α β h x) = tr bB τB (fun t => t = s) (ins bA α (h + 2) s x) := by
  apply bB.repr.injective; ext ⟨j, m⟩
  rw [repr_ins bB β (Lp h), repr_tr]
  split_ifs with hj
  · change bB.repr (ins bA α (h + 2) (β j) x) (j, 0) = _
    rw [← hj, ← repr_per (w := fun s => ins bA α (h + 2) s x) hd.shB (fun s => ins_sh hd.shA α (Lp h) s x) (β j) j m]; rfl
  · rfl

theorem split_ge (s : ℤ) {w : H} (hw : Sup bB τB (fun t => s ≤ t) w) : tr bB τB (fun t => s + 1 ≤ t) w + tr bB τB (fun t => t = s) w = w := by
  rw [← tr_split bB τB (S := fun t => s ≤ t) w (fun t => by constructor <;> intro h <;> omega) (fun t h h' => by omega), tr_eq_self hw]

theorem R1 (w : VV bA bB α β h sh) : Dn hd (Up hd w) + aL hd (dL w) = w := by
  refine Subtype.ext (funext fun s => ?_)
  change tr bA τA (fun t => t < s) (tr bB τB (fun t => s + 1 ≤ t) (w.1 (s + 1 - 1))) + tr bA τA (fun t => t < s) (ins bB β (h + 2) s (dL w)) = _
  rw [ins_d hd, add_sub_cancel_right, ← map_add, split_ge s (w.2.1 s).2, tr_eq_self (w.2.1 s).1]

theorem R2 (x : ι → ℝ) : Dn hd (bL hd x) + aL hd (eL bA bB α β h x) = 0 := by
  refine Subtype.ext (funext fun s => ?_)
  change tr bA τA (fun t => t < s) (tr bB τB (fun t => s + 1 ≤ t) (ins bA α (h + 2) (s + 1 - 1) x)) + tr bA τA (fun t => t < s) (ins bB β (h + 2) s (eL bA bB α β h x)) = 0
  rw [ins_e hd, add_sub_cancel_right, ← map_add, split_ge s (A_ge hd ((sup_ins bA α (Lp h) s x).mono fun t ht => ht.ge))]
  exact tr_eq_zero ((sup_ins bA α (Lp h) s x).mono fun t ht => by simp only [ht, lt_irrefl, not_false_iff])

theorem R3 (w : VV bA bB α β h sh) : cL (Up hd w) + gL bA bB α β h (dL w) = 0 := by
  funext i
  change bA.repr (tr bB τB (fun t => α i + 1 ≤ t) (w.1 (α i + 1 - 1))) (i, 0) + bA.repr (ins bB β (h + 2) (α i) (dL w)) (i, 0) = 0
  rw [ins_d hd, add_sub_cancel_right, ← Finsupp.add_apply, ← map_add, split_ge _ (w.2.1 _).2]
  by_contra hne
  have := (w.2.1 (α i)).1 _ hne
  simp [tm] at this

theorem R4 (x : ι → ℝ) : cL (bL hd x) + gL bA bB α β h (eL bA bB α β h x) = x := by
  funext i
  change bA.repr (tr bB τB (fun t => α i + 1 ≤ t) (ins bA α (h + 2) (α i + 1 - 1) x)) (i, 0) + bA.repr (ins bB β (h + 2) (α i) (eL bA bB α β h x)) (i, 0) = x i
  rw [ins_e hd, add_sub_cancel_right, ← Finsupp.add_apply, ← map_add, split_ge _ (A_ge hd ((sup_ins bA α (Lp h) _ x).mono fun t ht => ht.ge)),
    repr_ins bA α (Lp h), ite_eq_left (by simp [tm])]

/-- a periodic sequence that vanishes on one period vanishes -/
theorem per_zero {b : Basis (ι × ℤ) ℝ H} (hs : ∀ i m, sh (b (i, m)) = b (i, m + 1)) {w : ℤ → H} (hw : ∀ s, w (s + ((h : ℤ) + 2)) = sh (w s))
    (h0 : ∀ s : ℤ, 0 ≤ s → s < h + 2 → w s = 0) : w = 0 := by
  have key : ∀ (q : ℤ) (r : ℤ), 0 ≤ r → r < h + 2 → w (r + q * (h + 2)) = 0 := by
    intro q r hr0 hr1
    induction q using Int.induction_on with
    | zero => simpa using h0 r hr0 hr1
    | succ n ih => rw [show r + ((n : ℤ) + 1) * ((h : ℤ) + 2) = (r + n * (h + 2)) + (h + 2) by ring, hw, ih, map_zero]
    | pred n ih =>
      refine sh_inj hs ?_
      rw [← hw, ← ih]; congr 1; ring
  funext s
  have h1 := Int.emod_nonneg s (Lp h).ne'
  have h2 := Int.emod_lt_of_pos s (Lp h)
  have h3 := Int.mul_ediv_add_emod s ((h : ℤ) + 2)
  have := key (s / (h + 2)) (s % (h + 2)) h1 h2
  rwa [show s % ((h : ℤ) + 2) + s / ((h : ℤ) + 2) * ((h : ℤ) + 2) = s by linarith [mul_comm ((h : ℤ) + 2) (s / (h + 2))]] at this

include hd in
theorem fin : Module.Finite ℝ (VV bA bB α β h sh) := by
  let Φ : VV bA bB α β h sh →ₗ[ℝ] (Fin (h + 2) → ι → Fin 2 → ℝ) :=
    { toFun := fun w s i k => bA.repr (w.1 (s : ℕ)) (i, (k : ℕ) - 1)
      map_add' := fun v w => by ext s i k; simp
      map_smul' := fun r w => by ext s i k; simp }
  refine Module.Finite.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun w hw => Subtype.ext ?_)
  refine per_zero hd.shA w.2.2 fun s h0 h1 => ?_
  apply bA.repr.injective; ext ⟨i, m⟩
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  have e1 := (w.2.1 s).1 _ hne
  have e2 := B_ge hd (w.2.1 s).2 _ hne
  have a0 := hd.a0 i
  have a1 := hd.a1 i
  simp only [tm] at e1 e2
  have m0 : m < 1 := by
    by_contra h; rw [not_lt] at h; nlinarith
  have m1 : -2 < m := by
    by_contra h; rw [not_lt] at h; nlinarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hz := congrFun (congrFun (congrFun hw ⟨n, by omega⟩) i)
  rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl
  · exact hne (by simpa [Φ] using hz 1)
  · exact hne (by simpa [Φ] using hz 0)

end Abs

end FANCHAR

namespace FANCHAR

open Module

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

section Tr

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]

variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

local notation "τA" => tm α ((h : ℤ) + 2)

local notation "τB" => tm β ((h : ℤ) + 2)

theorem divmod {L u d k : ℤ} (hL : 0 < L) (e : u = d * L + k) (h0 : 0 ≤ k) (h1 : k < L) : u / L = d ∧ u % L = k :=
  (Int.ediv_emod_unique hL).mpr ⟨by rw [e]; ring, h0, h1⟩

/-- the power series `(1 - w Dn)⁻¹` of a column label -/
noncomputable def ser (w : ℝ) (j : ι) : VV bA bB α β h sh :=
  ⟨fun s => w ^ ((β j - s) % ((h : ℤ) + 2)).toNat • tr bA τA (fun t => t < s) (bB (j, -((β j - s) / ((h : ℤ) + 2)))), by
    refine ⟨fun s => ⟨(sup_tr _ _ _ _).smul _, ?_⟩, fun s => ?_⟩ <;> beta_reduce
    · refine Sup.smul _ ?_
      have hs : Sup bB τB (fun t => s ≤ t) (bB (j, -((β j - s) / ((h : ℤ) + 2)))) := by
        intro p hp
        rw [Basis.repr_self, Finsupp.single_apply] at hp
        split_ifs at hp with h'
        · rw [← h']
          have h1 := Int.emod_nonneg (β j - s) (Lp h).ne'
          have h3 := Int.mul_ediv_add_emod (β j - s) ((h : ℤ) + 2)
          unfold tm; dsimp only; linarith [mul_comm ((h : ℤ) + 2) ((β j - s) / (h + 2))]
        · exact absurd rfl hp
      have e := tr_true bA τA (S := fun t => t < s) (bB (j, -((β j - s) / ((h : ℤ) + 2))))
      rw [show tr bA τA (fun t => t < s) (bB (j, -((β j - s) / ((h : ℤ) + 2)))) = bB (j, -((β j - s) / ((h : ℤ) + 2))) - tr bA τA (fun t => ¬ t < s) (bB (j, -((β j - s) / ((h : ℤ) + 2)))) from eq_sub_of_add_eq e.symm]
      exact hs.sub (A_ge hd ((sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht))
    · have h1 := Int.emod_nonneg (β j - s) (Lp h).ne'
      have h2 := Int.emod_lt_of_pos (β j - s) (Lp h)
      have h3 := Int.mul_ediv_add_emod (β j - s) ((h : ℤ) + 2)
      obtain ⟨e1, e2⟩ := divmod (u := β j - (s + (h + 2))) (d := (β j - s) / (h + 2) - 1) (Lp h) (by linarith [mul_comm ((h : ℤ) + 2) ((β j - s) / (h + 2))]) h1 h2
      rw [e1, e2, map_smul, show -((β j - s) / ((h : ℤ) + 2) - 1) = -((β j - s) / ((h : ℤ) + 2)) + 1 by ring, ← hd.shB]
      congr 1
      exact tr_sh hd.shA _ fun t => by constructor <;> intro <;> linarith⟩

theorem ins_single (b : Basis (ι × ℤ) ℝ H) (γ : ι → ℤ) (L s : ℤ) (j : ι) :
    ins b γ L s (Pi.single j 1) = if L ∣ s - γ j then b (j, (s - γ j) / L) else 0 := by
  rw [ins_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_smul, ite_self]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem ser_eq (w : ℝ) (j : ι) : ser hd w j - w • Dn hd (ser hd w j) = aL hd (Pi.single j 1) := by
  refine Subtype.ext (funext fun s => ?_)
  change w ^ ((β j - s) % ((h : ℤ) + 2)).toNat • tr bA τA (fun t => t < s) (bB (j, -((β j - s) / ((h : ℤ) + 2)))) -
    w • tr bA τA (fun t => t < s) (w ^ ((β j - (s + 1)) % ((h : ℤ) + 2)).toNat • tr bA τA (fun t => t < s + 1) (bB (j, -((β j - (s + 1)) / ((h : ℤ) + 2))))) =
    tr bA τA (fun t => t < s) (ins bB β (h + 2) s (Pi.single j 1))
  have h1 := Int.emod_nonneg (β j - s) (Lp h).ne'
  have h2 := Int.emod_lt_of_pos (β j - s) (Lp h)
  have h3 := Int.mul_ediv_add_emod (β j - s) ((h : ℤ) + 2)
  set d := (β j - s) / ((h : ℤ) + 2)
  set k := (β j - s) % ((h : ℤ) + 2)
  rw [ins_single]
  rcases eq_or_lt_of_le h1 with h0 | h0
  · obtain ⟨e1, e2⟩ := divmod (u := β j - (s + 1)) (d := d - 1) (k := h + 1) (Lp h) (by linarith [mul_comm ((h : ℤ) + 2) d]) (by positivity) (by linarith)
    have hdv : ((h : ℤ) + 2) ∣ s - β j := ⟨-d, by linarith⟩
    have e3 : (s - β j) / ((h : ℤ) + 2) = -d := (divmod (k := 0) (Lp h) (by linarith [mul_comm ((h : ℤ) + 2) d]) le_rfl (Lp h)).1
    rw [e1, e2, ite_eq_left hdv, e3, ← h0]
    have hz : tr bA τA (fun t => t < s + 1) (bB (j, -(d - 1))) = 0 := by
      refine tr_eq_zero ((hd.BA (j, -(d - 1))).mono fun t ht => ?_)
      have := ht.2
      simp only [tm] at this
      simp only [not_lt]
      linarith [mul_comm ((h : ℤ) + 2) d]
    rw [hz]; simp
  · obtain ⟨e1, e2⟩ := divmod (u := β j - (s + 1)) (d := d) (k := k - 1) (Lp h) (by linarith [mul_comm ((h : ℤ) + 2) d]) (by linarith) (by linarith)
    have hdv : ¬ ((h : ℤ) + 2) ∣ s - β j := by
      rintro ⟨c, hc⟩
      have : k = (β j - s) % ((h : ℤ) + 2) := rfl
      rw [show β j - s = (h + 2) * (-c) by linarith, Int.mul_emod_right] at this
      omega
    rw [e1, e2, ite_eq_right hdv, map_zero, map_smul, smul_smul, tr_tr _ _ (fun t ht => by linarith), ← pow_succ',
      show (k - 1).toNat + 1 = k.toNat by omega, sub_self]

variable {G : Matrix ι ι ℝ} {κ : ι → ι → ℤ}

/-- the transfer coefficient -/
theorem coef (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) {w : ℝ} (hw : w ≠ 0) (i j : ι) :
    gL bA bB α β h (Pi.single j 1) i + w * cL (ser hd w j) i = G i j * w ^ (β j + 1 - (α i + κ i j * ((h : ℤ) + 2)) - 1) := by
  change bA.repr (ins bB β (h + 2) (α i) (Pi.single j 1)) (i, 0) +
    w * bA.repr (w ^ ((β j - (α i + 1)) % ((h : ℤ) + 2)).toNat • tr bA τA (fun t => t < α i + 1) (bB (j, -((β j - (α i + 1)) / ((h : ℤ) + 2))))) (i, 0) = _
  have hr : bA.repr (if ((h : ℤ) + 2) ∣ α i - β j then bB (j, (α i - β j) / ((h : ℤ) + 2)) else 0) (i, 0) =
      if ((h : ℤ) + 2) ∣ α i - β j then (if (0 : ℤ) = (α i - β j) / ((h : ℤ) + 2) + κ i j then G i j else 0) else 0 := by
    split_ifs <;> simp_all
  rw [ins_single, hr, map_smul, Finsupp.smul_apply, repr_tr, ite_eq_left (show tm α ((h : ℤ) + 2) (i, 0) < α i + 1 by simp [tm]), smul_eq_mul, hG]
  by_cases h0 : G i j = 0
  · rw [h0]; simp
  have hb := hd.BA (j, 0) (i, κ i j) (by rw [hG]; simpa using h0)
  simp only [tm, zero_mul, add_zero] at hb
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = β j - α i - κ i j * ((h : ℤ) + 2) := ⟨(β j - α i - κ i j * ((h : ℤ) + 2)).toNat, by rw [Int.toNat_of_nonneg]; linarith [hb.1]⟩
  have hDh : (D : ℤ) ≤ h := by rw [hD]; linarith [hb.2]
  rw [show β j + 1 - (α i + κ i j * ((h : ℤ) + 2)) - 1 = (D : ℤ) by rw [hD]; ring, zpow_natCast]
  rcases Nat.eq_zero_or_pos D with rfl | hpos
  · obtain ⟨e1, e2⟩ := divmod (u := β j - (α i + 1)) (d := κ i j - 1) (k := h + 1) (Lp h) (by push_cast at hD; linarith) (by positivity) (by linarith)
    have e3 := (divmod (u := α i - β j) (d := -κ i j) (k := 0) (Lp h) (by push_cast at hD; linarith) le_rfl (Lp h)).1
    rw [e1, e2, ite_eq_left ⟨-κ i j, by push_cast at hD; linarith [mul_comm ((h : ℤ) + 2) (κ i j)]⟩, e3, ite_eq_left (by ring), ite_eq_right (by omega)]
    simp
  · obtain ⟨e1, e2⟩ := divmod (u := β j - (α i + 1)) (d := κ i j) (k := D - 1) (Lp h) (by linarith) (by omega) (by linarith)
    have hdv : ¬ ((h : ℤ) + 2) ∣ α i - β j := by
      intro hc
      have : ((h : ℤ) + 2) ∣ (D : ℤ) := by
        rw [hD, show β j - α i - κ i j * ((h : ℤ) + 2) = -(α i - β j) - κ i j * (h + 2) by ring]
        exact dvd_sub (dvd_neg.2 hc) (Dvd.intro_left _ rfl)
      have := Int.le_of_dvd (by omega) this
      linarith
    rw [e1, e2, ite_eq_right hdv, ite_eq_left (by ring), zero_add, show ((D : ℤ) - 1).toNat = D - 1 by omega]
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

include hd in
/-- THE DETERMINANT IDENTITY in the abstract form -/
theorem det_id [Module.Finite ℝ (VV bA bB α β h sh)] (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) (x : ℝ) :
    (FANGAL.galleryMatrix G (fun i j => β j + 1 - (α i + κ i j * ((h : ℤ) + 2))) x).det = G.det * (LinearMap.charpoly (Dn hd + Up hd)).eval x := by
  let bv := Module.finBasis ℝ (VV bA bB α β h sh)
  let bs := Pi.basisFun ℝ ι
  have hQ : Matrix.fromBlocks (LinearMap.toMatrix bv bv (Dn hd)) (LinearMap.toMatrix bs bv (aL hd)) (LinearMap.toMatrix bv bs cL) (LinearMap.toMatrix bs bs (gL bA bB α β h)) *
      Matrix.fromBlocks (LinearMap.toMatrix bv bv (Up hd)) (LinearMap.toMatrix bs bv (bL hd)) (LinearMap.toMatrix bv bs dL) (LinearMap.toMatrix bs bs (eL bA bB α β h)) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [← LinearMap.toMatrix_comp, ← map_add]
    congr 1
    · rw [show Dn hd ∘ₗ Up hd + aL hd ∘ₗ dL = LinearMap.id from LinearMap.ext (R1 hd), LinearMap.toMatrix_id]
    · rw [show Dn hd ∘ₗ bL hd + aL hd ∘ₗ eL bA bB α β h = 0 from LinearMap.ext (R2 hd), map_zero]
    · rw [show cL ∘ₗ Up hd + gL bA bB α β h ∘ₗ dL = 0 from LinearMap.ext (R3 hd), map_zero]
    · rw [show cL ∘ₗ bL hd + gL bA bB α β h ∘ₗ eL bA bB α β h = LinearMap.id from LinearMap.ext (R4 hd), LinearMap.toMatrix_id]
  have hnil : ∀ f : VV bA bB α β h sh →ₗ[ℝ] VV bA bB α β h sh, IsNilpotent f → IsNilpotent (LinearMap.toMatrix bv bv f) := fun f hf => by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, by rw [LinearMap.toMatrix_pow, hn, map_zero]⟩
  have hA := hnil _ (Dn_nil hd)
  have key := FANGAL.gallery_identity hQ hA (hnil _ (Up_nil hd)) G (fun i j => β j + 1 - (α i + κ i j * ((h : ℤ) + 2))) (fun w hw i j => ?_) x
  · rw [key, ← map_add, LinearMap.charpoly_toMatrix]
  · let S : (ι → ℝ) →ₗ[ℝ] VV bA bB α β h sh := bs.constr ℝ fun j => ser hd w j
    have hS : (1 - w • LinearMap.toMatrix bv bv (Dn hd)) * LinearMap.toMatrix bs bv S = LinearMap.toMatrix bs bv (aL hd) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← LinearMap.toMatrix_comp, ← map_smul, ← map_sub]
      congr 1
      refine bs.ext fun j => ?_
      have := ser_eq hd w j
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, S, Basis.constr_basis]
      rw [this, Pi.basisFun_apply]
    have hu : IsUnit (1 - w • LinearMap.toMatrix bv bv (Dn hd)).det := by rw [FANGAL.det_one_sub_smul hA]; exact isUnit_one
    have hS' : (1 - w • LinearMap.toMatrix bv bv (Dn hd))⁻¹ * LinearMap.toMatrix bs bv (aL hd) = LinearMap.toMatrix bs bv S := by
      rw [← hS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    unfold FANGAL.T
    rw [Matrix.mul_assoc, hS', ← LinearMap.toMatrix_comp, Matrix.add_apply, Matrix.smul_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_repr, LinearMap.comp_apply, smul_eq_mul]
    rw [show S (bs j) = ser hd w j from Basis.constr_basis _ _ _ _, show (bs j : ι → ℝ) = Pi.single j 1 from Pi.basisFun_apply _ _ _]
    exact coef hd hG hw i j

end Tr

end FANCHAR

namespace FANCHAR

open Module SGAL

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

section Lin

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]

theorem Sup.ext_lin {U : Type} [AddCommGroup U] [Module ℝ U] {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {w : H} (hw : Sup b τ S w)
    {f g : H →ₗ[ℝ] U} (h : ∀ q, S (τ q) → f (b q) = g (b q)) : f w = g w := by
  rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun q hq => by rw [map_smul, map_smul, h q (hw q (Finsupp.mem_support_iff.1 hq))]

open Classical in
theorem tr_basis (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) (S : ℤ → Prop) (q : ι × ℤ) : tr b τ S (b q) = if S (τ q) then b q else 0 := by
  unfold tr; rw [Basis.constr_basis]

end Lin

section Grow

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V} [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]

variable {T : Deck G} {lev : V → ℤ} {a b : ι → V} {Gm : Matrix ι ι ℝ} (hP : Gal.Pair T lev a b Gm)

variable {H : Type} [AddCommGroup H] [Module ℝ H] {bA bB : Basis (ι × ℤ) ℝ H} {sh : H →ₗ[ℝ] H}

variable (hd : Dat bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh)

variable (ρ : H →ₗ[ℝ] V) (hρA : ∀ i m, ρ (bA (i, m)) = T.f m (a i)) (hρB : ∀ j m, ρ (bB (j, m)) = T.f m (b j))

local notation "CC" => CL T (Finset.univ.image a) lev

local notation "DD" => CL T (Finset.univ.image b) lev

local notation "τA" => tm (fun i => lev (a i)) ((G.h : ℤ) + 2)

local notation "τB" => tm (fun j => lev (b j)) ((G.h : ℤ) + 2)

include hP in
theorem mA (q : ι × ℤ) : T.f q.2 (a q.1) ∈ CC (τA q) := hP.memA.mpr ⟨q.1, q.2, rfl, rfl⟩

include hP in
theorem mB (q : ι × ℤ) : T.f q.2 (b q.1) ∈ DD (τB q) := hP.memB.mpr ⟨q.1, q.2, rfl, rfl⟩

include hP hρA in
/-- removal of the last time on the side of `C` -/
theorem rho_dn (s : ℤ) {w : H} (hw : Sup bA τA (fun t => s - G.h - 1 ≤ t ∧ t ≤ s) w) : ρ (tr bA τA (fun t => t < s) w) = G.pc CC s (ρ w) := by
  have hC := Gal.clu_CL T hP.hA
  refine hw.ext_lin (f := ρ ∘ₗ tr bA τA (fun t => t < s)) (g := G.pc CC s ∘ₗ ρ) fun q hq => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tr_basis, hρA q.1 q.2]
  have hm := mA hP q
  rw [Gal.pc_apply]
  rcases eq_or_lt_of_le hq.2 with h | h
  · rw [ite_eq_right (by rw [h]; exact lt_irrefl _), map_zero, Finset.sum_eq_single (T.f q.2 (a q.1))]
    · rw [G.wt_self (hC.sub _ hm), one_smul, sub_self]
    · intro v hv hne
      rw [G.wt_orth (hC.sub _ hv) (h ▸ hC.sub _ hm) hne, zero_smul]
    · intro h'; exact absurd (h ▸ hm) h'
  · rw [ite_eq_left h, hρA q.1 q.2, Finset.sum_eq_zero, sub_zero]
    intro v hv
    rw [hC.van _ _ _ _ hm hv h (by linarith [hq.1]), zero_smul]

include hP hρB in
/-- removal of the first time on the side of `D` -/
theorem rho_up (s : ℤ) {w : H} (hw : Sup bB τB (fun t => s ≤ t ∧ t ≤ s + G.h + 1) w) : ρ (tr bB τB (fun t => s + 1 ≤ t) w) = G.pd DD s (ρ w) := by
  have hD := Gal.clu_CL T hP.hB
  refine hw.ext_lin (f := ρ ∘ₗ tr bB τB (fun t => s + 1 ≤ t)) (g := G.pd DD s ∘ₗ ρ) fun q hq => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tr_basis, hρB q.1 q.2]
  have hm := mB hP q
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [ite_eq_right (by rw [← h]; linarith), map_zero, Gal.pd_mem hD (h ▸ hm)]
  · rw [ite_eq_left (by linarith), hρB q.1 q.2, Gal.pd_apply, Finset.sum_eq_zero, add_zero]
    intro v hv
    have := hD.van _ _ _ _ hm (hD.deck _ _ hv) (by linarith [hq.2]) (by linarith)
    rw [G.X_deck, neg_eq_zero] at this
    rw [this, zero_smul]

local notation "VVV" => VV bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh

/-- the sequence of vectors -/
def rs (w : VVV) : ℤ → V := fun s => ρ (w.1 s)

include hP hρA in
theorem rs_dn (w : VVV) : rs ρ (Dn hd w) = G.opA CC (rs ρ w) := by
  funext s
  rw [Gal.opA_apply]
  change ρ (tr bA τA (fun t => t < s) (w.1 (s + 1))) = _
  refine rho_dn hP ρ hρA s fun p hp => ⟨?_, ?_⟩
  · have := B_ge hd (w.2.1 (s + 1)).2 p hp; linarith
  · have := (w.2.1 (s + 1)).1 p hp; linarith

include hP hρB in
theorem rs_up (w : VVV) : rs ρ (Up hd w) = G.opB DD (rs ρ w) := by
  funext s
  rw [Gal.opB_apply]
  change ρ (tr bB τB (fun t => s ≤ t) (w.1 (s - 1))) = _
  have := rho_up hP ρ hρB (s - 1) (w := w.1 (s - 1)) fun p hp => ⟨(w.2.1 (s - 1)).2 p hp, ?_⟩
  · rw [sub_add_cancel] at this; exact this
  · have := A_lt hd (w.2.1 (s - 1)).1 p hp; linarith

include hP hρA hρB in
theorem rs_pow (r : ℕ) (w : VVV) : rs ρ (((Dn hd + Up hd) ^ r) w) = (G.opM CC DD 1 ^ r) (rs ρ w) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    funext s
    have h1 := congrFun (rs_dn hP hd ρ hρA (((Dn hd + Up hd) ^ r) w)) s
    have h2 := congrFun (rs_up hP hd ρ hρB (((Dn hd + Up hd) ^ r) w)) s
    rw [Gal.opM_apply, one_smul]
    rw [Gal.opA_apply] at h1
    rw [Gal.opB_apply] at h2
    rw [← h1, ← h2]
    simp [rs]

theorem opA_local (C : ℤ → Finset V) : ∀ (k : ℕ) (t : ℤ) (x y : ℤ → V), x (t + k) = y (t + k) →
    ((G.opA C : Module.End ℝ (ℤ → V)) ^ k) x t = ((G.opA C : Module.End ℝ (ℤ → V)) ^ k) y t := by
  intro k
  induction k with
  | zero => intro t x y h; simpa using h
  | succ k ih =>
    intro t x y h
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, Gal.opA_apply, Gal.opA_apply, ih (t + 1) x y (by push_cast at h; rw [show t + 1 + (k : ℤ) = t + (k + 1) by ring]; exact h)]

variable {f : ℤ → ℤ → V → ℝ} {m0 δ Δ : ℝ}

include hP in
/-- a sequence of seeds grows at most like `r m0^r` -/
theorem seed_bound (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (x : ℤ → V)
    (hx : ∀ s, x s = 0 ∨ x s ∈ Gal.Ed CC DD s) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℕ) (t : ℤ), |ψ ((G.opM CC DD 1 ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ k) x) t)| ≤ K * (2 * r + (2 * k + 1 : ℕ)) * m0 ^ r := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hδ := hc.δpos
  have hm0 := hc.m0_nonneg
  set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
  have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hKb : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha => Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
  refine ⟨Kψ / δ * (m0 ^ k * |Δ|), by positivity, fun r t => ?_⟩
  let I : Finset ℤ := Finset.Ico (t - r - k) (t + r + k + 1)
  let y : ℤ → V := ∑ τ ∈ I, Pi.single τ (x τ)
  have hy : ∀ u, t - r - k ≤ u → u ≤ t + r + k → y u = x u := by
    intro u h1 h2
    simp only [y, Finset.sum_apply]
    rw [Finset.sum_eq_single u]
    · rw [Pi.single_eq_same]
    · intro v _ hv; rw [Pi.single_eq_of_ne hv.symm]
    · intro h; exact absurd (Finset.mem_Ico.2 ⟨h1, by linarith⟩) h
  have hyT : G.TG CC DD f y (∑ τ ∈ I, |Δ|) := by
    refine Gal.TG.sum _ _ _ fun τ _ => ?_
    rcases hx τ with h | h
    · rw [h, Pi.single_zero]; exact Gal.TG.mono _ _ _ Gal.TG.zero (abs_nonneg _)
    · exact Gal.TG.mono _ _ _ (Gal.tg_seed (f := f) hC hD h) ((hc.hi τ τ _ (hD.sub _ (Gal.mem_Ed.mp h).1) le_rfl (by have := G.two_le; omega)).trans (le_abs_self _))
  have hloc : (G.opM CC DD 1 ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ k) x) t = (G.opM CC DD 1 ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ k) y) t :=
    Gal.local_pow 1 r t _ _ fun u h1 h2 => opA_local _ k u x y (hy _ (by linarith) (by linarith)).symm
  rw [hloc]
  have hb := ((hyT.opA_pow hcov hC hD hc k).opM hcov hC hD hc zero_le_one le_rfl r).bound hc hKb hKψ0 t
  refine hb.trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico, show t + r + k + 1 - (t - r - k) = ((2 * r + (2 * k + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast; ring

/-- the space of the slowly growing elements -/
def Slow (m0 : ℝ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) : Submodule ℝ VVV where
  carrier := {w | ∃ (K : ℝ) (L : ℕ), 0 ≤ K ∧ ∀ r : ℕ, |ψ (rs ρ (((Dn hd + Up hd) ^ r) w) t)| ≤ K * (2 * r + L) * |m0| ^ r}
  zero_mem' := ⟨0, 0, le_rfl, fun r => by simp [rs]⟩
  add_mem' := by
    rintro v w ⟨K, L, hK, h⟩ ⟨K', L', hK', h'⟩
    refine ⟨K + K', L + L', add_nonneg hK hK', fun r => ?_⟩
    have e : ψ (rs ρ (((Dn hd + Up hd) ^ r) (v + w)) t) = ψ (rs ρ (((Dn hd + Up hd) ^ r) v) t) + ψ (rs ρ (((Dn hd + Up hd) ^ r) w) t) := by simp [rs]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (h r) (h' r)).trans ?_)
    have p := pow_nonneg (abs_nonneg m0) r
    have q1 : 0 ≤ K * L' * |m0| ^ r := by positivity
    have q2 : 0 ≤ K' * L * |m0| ^ r := by positivity
    push_cast; nlinarith
  smul_mem' := by
    rintro c w ⟨K, L, hK, h⟩
    refine ⟨|c| * K, L, by positivity, fun r => ?_⟩
    have e : ψ (rs ρ (((Dn hd + Up hd) ^ r) (c • w)) t) = c * ψ (rs ρ (((Dn hd + Up hd) ^ r) w) t) := by simp [rs]
    rw [e, abs_mul]
    calc _ ≤ |c| * (K * (2 * r + L) * |m0| ^ r) := mul_le_mul_of_nonneg_left (h r) (abs_nonneg c)
      _ = _ := by ring

include hP hρA hρB in
theorem slow_seed (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) (k : ℕ) (j : ι) :
    (Dn hd ^ k) (aL hd (Pi.single j 1)) ∈ Slow hd ρ m0 ψ t := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hs : ∀ s, rs ρ (aL hd (Pi.single j 1)) s = 0 ∨ rs ρ (aL hd (Pi.single j 1)) s ∈ Gal.Ed CC DD s := by
    intro s
    change ρ (tr bA τA (fun t => t < s) (ins bB (fun j => lev (b j)) (G.h + 2) s (Pi.single j 1))) = 0 ∨ ρ (tr bA τA (fun t => t < s) (ins bB (fun j => lev (b j)) (G.h + 2) s (Pi.single j 1))) ∈ _
    rw [ins_single]
    split_ifs with hdv
    · obtain ⟨m, hm⟩ := hdv
      have e : (s - lev (b j)) / ((G.h : ℤ) + 2) = m := by rw [hm, Int.mul_ediv_cancel_left _ (Lp G.h).ne']
      have hts : s = lev (b j) + m * (G.h + 2) := by linarith [mul_comm ((G.h : ℤ) + 2) m]
      rw [e]
      have hmem : T.f m (b j) ∈ DD s := hP.memB.mpr ⟨j, m, hts, rfl⟩
      rw [rho_dn hP ρ hρA s fun p hp => ?_, hρB]
      · by_cases hin : T.f m (b j) ∈ CC s
        · left
          rw [Gal.pc_apply, Finset.sum_eq_single _ (fun v hv hne => by rw [G.wt_orth (hC.sub _ hv) (hD.sub _ hmem) hne, zero_smul]) (fun h => absurd hin h),
            G.wt_self (hD.sub _ hmem), one_smul, sub_self]
        · right
          rw [Gal.pc_apply, Finset.sum_eq_zero, sub_zero]
          · exact Gal.mem_Ed.mpr ⟨hmem, hin⟩
          · intro v hv
            rw [G.wt_orth (hC.sub _ hv) (hD.sub _ hmem) (fun h => hin (h ▸ hv)), zero_smul]
      · have := hd.BA (j, m) p hp
        simp only [tm] at this ⊢
        constructor <;> linarith [this.1, this.2]
    · left; rw [map_zero, map_zero]
  obtain ⟨K, hK, h⟩ := seed_bound hP hcov hc Φ hΦ ψ _ hs k
  refine ⟨K, 2 * k + 1, hK, fun r => ?_⟩
  have e : rs ρ ((Dn hd ^ k) (aL hd (Pi.single j 1))) = ((G.opA CC : Module.End ℝ (ℤ → V)) ^ k) (rs ρ (aL hd (Pi.single j 1))) := by
    clear h
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, rs_dn hP hd ρ hρA, ih]
  rw [rs_pow hP hd ρ hρA hρB, e, abs_of_nonneg hc.m0_nonneg]
  exact h r t

include hP hρA hρB in
/-- every element grows slowly -/
theorem slow_all (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) (w : VVV) :
    w ∈ Slow hd ρ m0 ψ t := by
  have h1 : ∀ (k : ℕ) (y : ι → ℝ), (Dn hd ^ k) (aL hd y) ∈ Slow hd ρ m0 ψ t := by
    intro k y
    rw [show y = ∑ j, y j • (Pi.single j 1 : ι → ℝ) by
      funext i; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ (slow_seed hP hd ρ hρA hρB hcov hc Φ hΦ ψ t k j)
  have h2 : ∀ n : ℕ, ∀ w : VVV, w - (Dn hd ^ n) ((Up hd ^ n) w) ∈ Slow hd ρ m0 ψ t := by
    intro n w
    induction n with
    | zero => simp
    | succ n ih =>
      have e := R1 hd ((Up hd ^ n) w)
      have : w - (Dn hd ^ (n + 1)) ((Up hd ^ (n + 1)) w) = (w - (Dn hd ^ n) ((Up hd ^ n) w)) + (Dn hd ^ n) (aL hd (dL ((Up hd ^ n) w))) := by
        rw [pow_succ, pow_succ' (Up hd), Module.End.mul_apply, Module.End.mul_apply]
        conv_rhs => rw [show aL hd (dL ((Up hd ^ n) w)) = (Up hd ^ n) w - Dn hd (Up hd ((Up hd ^ n) w)) from eq_sub_of_add_eq' e]
        rw [map_sub]; abel
      rw [this]; exact Submodule.add_mem _ ih (h1 n _)
  obtain ⟨n, hn⟩ := Up_nil hd
  have := h2 n w
  rwa [hn, LinearMap.zero_apply, map_zero, sub_zero] at this

include hP hd hρA in
/-- the vectors determine the element -/
theorem rs_inj (w : VVV) (hw : rs ρ w = 0) : w = 0 := by
  have hC := Gal.clu_CL T hP.hA
  have top : ∀ w : VVV, rs ρ w = 0 → ∀ (s : ℤ) (p : ι × ℤ), τA p = s - 1 → bA.repr (w.1 s) p = 0 := by
    intro w hw s p hp
    have hm := mA hP p
    have key := Sup.ext_lin (b := bA) (τ := τA) (w := w.1 s) (S := fun t => s - G.h ≤ t ∧ t < s) (fun q hq => ⟨B_ge hd (w.2.1 s).2 q hq, (w.2.1 s).1 q hq⟩)
      (f := (Finsupp.lapply p ∘ₗ bA.repr.toLinearMap : H →ₗ[ℝ] ℝ)) (g := G.B (G.X (T.f p.2 (a p.1))) ∘ₗ ρ) fun q hq => ?_
    · have h0 : ρ (w.1 s) = 0 := congrFun hw s
      have : bA.repr (w.1 s) p = G.B (G.X (T.f p.2 (a p.1))) (ρ (w.1 s)) := key
      rw [this, h0, map_zero]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hρA q.1 q.2]
      change bA.repr (bA q) p = _
      rw [Basis.repr_self, Finsupp.single_apply]
      have hq' := mA hP q
      by_cases hqp : q = p
      · subst hqp; rw [ite_eq_left rfl, G.wt_self (hC.sub _ hm)]
      · rw [ite_eq_right hqp]
        rcases lt_or_eq_of_le (show τA q ≤ τA p by linarith [hq.2]) with h | h
        · rw [hC.van _ _ _ _ hq' hm h (by linarith [hq.1])]
        · rw [G.wt_orth (hC.sub _ hm) (h ▸ hC.sub _ hq')]
          intro h'
          apply hqp
          have hk : q.2 = p.2 := by
            have q1 := (Int.ediv_emod_unique (Lpos G) (a := τA q) (r := lev (a q.1)) (q := q.2)).mpr ⟨by simp only [tm]; ring, hP.a0 _, hP.a1 _⟩
            have q2 := (Int.ediv_emod_unique (Lpos G) (a := τA p) (r := lev (a p.1)) (q := p.2)).mpr ⟨by simp only [tm]; ring, hP.a0 _, hP.a1 _⟩
            rw [← q1.1, ← q2.1, h]
          rw [hk] at h'
          exact Prod.ext (hP.ainj (T.inj _ h')).symm hk
  have hpow : ∀ k : ℕ, rs ρ ((Dn hd ^ k) w) = 0 := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [pow_succ', Module.End.mul_apply, rs_dn hP hd ρ hρA, ih, map_zero]
  refine Subtype.ext (funext fun s => ?_)
  apply bA.repr.injective; ext p
  rw [show ((0 : VVV).1 s) = 0 from rfl, map_zero, Finsupp.zero_apply]
  by_contra hne
  have h1 := (w.2.1 s).1 p hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = s - 1 - τA p := ⟨(s - 1 - τA p).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have h2 := top _ (hpow k) (s - k) p (by rw [hk]; ring)
  rcases Nat.eq_zero_or_pos k with rfl | hkp
  · simp at h2; exact hne h2
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Dn_pow, repr_tr, ite_eq_left (by linarith)] at h2
    refine hne ?_
    rw [← h2]; congr 2; push_cast; ring

include hP hρA hρB in
/-- THE BOUND for all complex eigenvalues -/
theorem eig_bound [Module.Finite ℝ VVV] (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (z : ℂ)
    (hz : ((LinearMap.charpoly (Dn hd + Up hd)).map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ ≤ m0 := by
  by_contra hlt
  rw [not_le] at hlt
  let bv := Module.finBasis ℝ VVV
  set A := LinearMap.toMatrix bv bv (Dn hd + Up hd) with hA
  have h1 : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z := by
    rw [Matrix.charpoly_map, hA, LinearMap.charpoly_toMatrix]; exact hz
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at h1
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  rw [Matrix.sub_mulVec, sub_eq_zero] at hx
  have hx' : ∀ i, z * x i = ∑ j, (A i j : ℂ) * x j := by
    intro i
    have := congrFun hx i
    simpa [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply] using this
  let u : VVV := ∑ i, (x i).re • bv i
  let v : VVV := ∑ i, (x i).im • bv i
  have hrep : ∀ (y : Fin (finrank ℝ VVV) → ℝ), (Dn hd + Up hd) (∑ i, y i • bv i) = ∑ i, (∑ j, A i j * y j) • bv i := by
    intro y
    apply bv.repr.injective
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr bv bv (Dn hd + Up hd) (∑ i, y i • bv i)) i
    rw [← this, Basis.repr_sum_self, Basis.repr_sum_self]
    rfl
  have hu : (Dn hd + Up hd) u = z.re • u - z.im • v := by
    rw [hrep, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg Complex.re (hx' i)
    rw [Complex.mul_re, Complex.re_sum] at this
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
    rw [← this]; module
  have hv : (Dn hd + Up hd) v = z.im • u + z.re • v := by
    rw [hrep, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg Complex.im (hx' i)
    rw [Complex.mul_im, Complex.im_sum] at this
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
    rw [← this]; module
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t : ℤ), ψ (rs ρ u t) = 0 ∧ ψ (rs ρ v t) = 0 := by
    intro ψ t
    let F : ℕ → ℂ := fun r => (ψ (rs ρ (((Dn hd + Up hd) ^ r) u) t) : ℂ) + (ψ (rs ρ (((Dn hd + Up hd) ^ r) v) t) : ℂ) * Complex.I
    have hF : ∀ r, F r = z ^ r * F 0 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have e1 : ((Dn hd + Up hd) ^ (r + 1)) u = z.re • ((Dn hd + Up hd) ^ r) u - z.im • ((Dn hd + Up hd) ^ r) v := by
          rw [pow_succ, Module.End.mul_apply, hu, map_sub, map_smul, map_smul]
        have e2 : ((Dn hd + Up hd) ^ (r + 1)) v = z.im • ((Dn hd + Up hd) ^ r) u + z.re • ((Dn hd + Up hd) ^ r) v := by
          rw [pow_succ, Module.End.mul_apply, hv, map_add, map_smul, map_smul]
        have e3 : F (r + 1) = z * F r := by
          simp only [F, e1, e2]
          have r1 : ∀ c d : ℝ, ∀ p q : VVV, ψ (rs ρ (c • p - d • q) t) = c * ψ (rs ρ p t) - d * ψ (rs ρ q t) := fun c d p q => by simp [rs]
          have r2 : ∀ c d : ℝ, ∀ p q : VVV, ψ (rs ρ (c • p + d • q) t) = c * ψ (rs ρ p t) + d * ψ (rs ρ q t) := fun c d p q => by simp [rs]
          rw [r1, r2]
          conv_rhs => rw [← Complex.re_add_im z]
          push_cast
          linear_combination (-(z.im : ℂ) * (ψ (rs ρ (((Dn hd + Up hd) ^ r) v) t) : ℂ)) * Complex.I_sq
        rw [e3, ih]; ring
    obtain ⟨K, L, hK, h⟩ := slow_all hP hd ρ hρA hρB hcov hc Φ hΦ ψ t u
    obtain ⟨K', L', hK', h'⟩ := slow_all hP hd ρ hρA hρB hcov hc Φ hΦ ψ t v
    rw [abs_of_nonneg hc.m0_nonneg] at h h'
    have hF0 : ‖F 0‖ = 0 := by
      refine Gal.growth_zero (K := K + K') (L + L') hc.m0_nonneg hlt (norm_nonneg _) fun r => ?_
      rw [← norm_pow, mul_comm, ← norm_mul, ← hF r]
      have p := pow_nonneg hc.m0_nonneg r
      have q1 : 0 ≤ K * L' * m0 ^ r := by positivity
      have q2 : 0 ≤ K' * L * m0 ^ r := by positivity
      calc ‖F r‖ ≤ |ψ (rs ρ (((Dn hd + Up hd) ^ r) u) t)| + |ψ (rs ρ (((Dn hd + Up hd) ^ r) v) t)| := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]; exact le_rfl
        _ ≤ K * (2 * r + L) * m0 ^ r + K' * (2 * r + L') * m0 ^ r := add_le_add (h r) (h' r)
        _ ≤ _ := by push_cast; nlinarith
    have h0 := norm_eq_zero.1 hF0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [F] at hre him
    exact ⟨hre, him⟩
  have hC := Gal.clu_CL T hP.hA
  have hu0 : u = 0 := rs_inj hP hd ρ hρA u (funext fun t => hC.span 0 _ fun s _ _ a _ => (key (G.B (G.X a)) t).1)
  have hv0 : v = 0 := rs_inj hP hd ρ hρA v (funext fun t => hC.span 0 _ fun s _ _ a _ => (key (G.B (G.X a)) t).2)
  apply hx0
  funext i
  have e1 : (x i).re = 0 := by
    have := bv.repr_sum_self (fun i => (x i).re)
    have h3 := congrFun this i
    change bv.repr u i = _ at h3
    rw [← h3, hu0]; simp
  have e2 : (x i).im = 0 := by
    have := bv.repr_sum_self (fun i => (x i).im)
    have h3 := congrFun this i
    change bv.repr v i = _ at h3
    rw [← h3, hv0]; simp
  exact Complex.ext e1 e2

end Grow

end FANCHAR

namespace FANCHAR

open Module

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

open LaurentPolynomial in
theorem laurent_swap {B : Type} [Fintype B] [DecidableEq B] (G K : B → B → ℝ) (κ σ : B → B → ℤ)
    (h : ∀ b j n, (∑ i, if σ i b + κ i j = n then K i b * G i j else 0) = if b = j ∧ n = 0 then 1 else 0) :
    ∀ i' i n, (∑ j, if κ i' j + σ i j = n then G i' j * K i j else 0) = if i' = i ∧ n = 0 then 1 else 0 := by
  classical
  let P : Matrix B B ℝ[T;T⁻¹] := Matrix.of fun b i => AddMonoidAlgebra.single (σ i b) (K i b)
  let Q : Matrix B B ℝ[T;T⁻¹] := Matrix.of fun i j => AddMonoidAlgebra.single (κ i j) (G i j)
  have one : ∀ (i j : B) (n : ℤ), ((1 : Matrix B B ℝ[T;T⁻¹]) i j).coeff n = if i = j ∧ n = 0 then (1 : ℝ) else 0 := by
    intro i j n
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn, Ne.symm hn]
    · rw [Matrix.one_apply_ne hij]; simp [hij]
  have sgl : ∀ (a n : ℤ) (r : ℝ), (AddMonoidAlgebra.single a r : ℝ[T;T⁻¹]).coeff n = if a = n then r else 0 := fun a n r => Finsupp.single_apply
  have hPQ : P * Q = 1 := by
    ext b j n
    rw [one, ← h b j n, Matrix.mul_apply]
    simp only [P, Q, Matrix.of_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sgl]
  have hQP := mul_eq_one_comm.mp hPQ
  intro i' i n
  rw [← one i' i n, ← hQP, Matrix.mul_apply]
  simp only [P, Q, Matrix.of_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sgl]

theorem det_gen {X : Type} [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X] (f : Module.End ℝ X) (m : ℝ) :
    LinearMap.det (m • (1 : Module.End ℝ X) - f) = (LinearMap.charpoly f).eval m := by
  rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one]

theorem eig_gen {X : Type} [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X] (f : Module.End ℝ X) (z : ℂ) (h : Module.End.HasEigenvalue (f.baseChange ℂ) z) :
    ((LinearMap.charpoly f).map (algebraMap ℝ ℂ)).IsRoot z := by
  rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange] at h

section Bas

variable {B : Type} [Fintype B] [DecidableEq B]

/-- the map that sends the vector `(j, m)` to `∑ G i j (i, m + κ i j)` -/
noncomputable def sub (G : B → B → ℝ) (κ : B → B → ℤ) : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] ((B × ℤ) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun p : B × ℤ => ∑ i, G i p.1 • (Finsupp.single (i, p.2 + κ i p.1) 1 : ((B × ℤ) →₀ ℝ))

theorem sub_single (G : B → B → ℝ) (κ : B → B → ℤ) (j : B) (m : ℤ) :
    sub G κ (Finsupp.single (j, m) 1) = ∑ i, G i j • (Finsupp.single (i, m + κ i j) 1 : ((B × ℤ) →₀ ℝ)) := by
  unfold sub; rw [Finsupp.linearCombination_single, one_smul]

theorem sub_sub (G K : B → B → ℝ) (κ σ : B → B → ℤ)
    (h : ∀ b j n, (∑ i, if σ i b + κ i j = n then K i b * G i j else 0) = if b = j ∧ n = 0 then 1 else 0) :
    sub (fun b i => K i b) (fun b i => σ i b) ∘ₗ sub G κ = LinearMap.id := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨j, m⟩ := p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  rw [sub_single, map_sum]
  ext ⟨b, n⟩
  rw [Finsupp.finsetSum_apply]
  have h2 := h b j (n - m)
  have e : ∀ i, (sub (fun b i => K i b) (fun b i => σ i b) (G i j • Finsupp.single (i, m + κ i j) 1)) (b, n) = if σ i b + κ i j = n - m then K i b * G i j else 0 := by
    intro i
    rw [map_smul, sub_single, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
    · rw [Finsupp.smul_apply, Finsupp.single_apply]
      by_cases hc : σ i b + κ i j = n - m
      · rw [ite_eq_left hc, ite_eq_left (by rw [Prod.mk.injEq]; exact ⟨rfl, by linarith⟩)]; simp [mul_comm]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (by have := (Prod.mk.inj h').2; linarith))]; simp
    · intro b' _ hne
      rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right (fun h' => hne (Prod.mk.inj h').1), smul_zero]
    · intro h'; exact absurd (Finset.mem_univ b) h'
  rw [Finset.sum_congr rfl fun i _ => e i, h2, Finsupp.single_apply]
  by_cases hc : b = j ∧ n - m = 0
  · rw [ite_eq_left hc, ite_eq_left (by rw [Prod.mk.injEq]; exact ⟨hc.1.symm, by linarith [hc.2]⟩)]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨(Prod.mk.inj h').1.symm, by have := (Prod.mk.inj h').2; linarith⟩)]

theorem mem_sp {H : Type} [AddCommGroup H] [Module ℝ H] {b : Basis (B × ℤ) ℝ H} {τ : B × ℤ → ℤ} {S : Set ℤ} {w : H} :
    w ∈ Submodule.span ℝ (b '' {p | τ p ∈ S}) ↔ Sup b τ (fun t => t ∈ S) w := by
  rw [Basis.mem_span_image]
  exact ⟨fun h p hp => h (Finsupp.mem_support_iff.2 hp), fun h p hp => h p (Finsupp.mem_support_iff.1 hp)⟩

theorem shft_eA (p : B × ℤ) : shft B (eA p) = eA (p.1, p.2 + 1) := by
  change (Finsupp.lmapDomain ℝ ℝ fun p : B × ℤ => (p.1, p.2 + 1)) (Finsupp.single p 1) = (Finsupp.single (p.1, p.2 + 1) 1 : (B × ℤ) →₀ ℝ)
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end Bas

section Main

open F1 F16 F74

open HXT41 (levIdx)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem levl_eq {v : B →₀ ℝ} (hv : v ∈ aPos cs) : LFNBT.levl χ v = levIdx χ v := by
  obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ hv
  have hm : sInf {i : ℕ | i ≤ χ.order + 1 ∧ v ∈ lev χ i} ∈ {i : ℕ | i ≤ χ.order + 1 ∧ v ∈ lev χ i} := Nat.sInf_mem ⟨_, h1, h2⟩
  exact (F79.Base.levEq cs hM χ hm.1 hm.2).symm

theorem mem_ap {a : B → B →₀ ℝ} (ha : Lists χ a) (i : B) : a i ∈ aPos cs :=
  HXT80.mem_aPos_of_isCluster ha.2 (Finset.mem_image_of_mem a (Finset.mem_univ i))

include hM in
theorem pr {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') :
    ∃ G : Matrix B B ℝ, SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (levIdx χ v : ℤ)) a a' G ∧ IsWindow χ a a' G ∧
      (∀ θ : ℝ, 0 < θ → θ < Real.pi / ((χ.order : ℝ) + 1) → SignType.sign (Matrix.of fun i j => Real.sin ((F79.elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) * θ) * G i j).det = SignType.sign G.det) ∧
      ∀ G', IsWindow χ a a' G' → G' = G := by
  obtain ⟨G, hG⟩ := F79.Kit.exists_window F80.Opt77.hx77 cs hM χ a a' ha.1 ha.2
  have hP : SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (levIdx χ v : ℤ)) a a' G := by
    refine ⟨ha.1, ha'.1, SGINST.base_of_cluster cs χ hM ha.2, SGINST.base_of_cluster cs χ hM ha'.2, fun j => ?_⟩
    conv_lhs => rw [hG j]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold F79.winLift
    by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
    · rw [ite_eq_left h, ite_eq_left (show (levIdx χ (a i) : ℤ) ≤ levIdx χ (a' j) + 1 by exact_mod_cast h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ (levIdx χ (a i) : ℤ) ≤ levIdx χ (a' j) + 1 by exact_mod_cast h), SGINST.deck_neg_one]
  have hw : IsWindow χ a a' G := fun j => hP.exp' j
  refine ⟨G, hP, hw, fun θ h0 h1 => SGINST.signAngle cs χ hM h0 h1 a a' ha.1 ha'.1 ha.2 ha'.2 G hG, fun G' hG' => ?_⟩
  have hC := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hP.hA
  ext i j
  have hs : (0 : B →₀ ℝ) = ∑ i, (G' i j - G i j) • (SGINST.deck cs χ hM).f (0 + SGAL.Gal.kap (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (a i) (a' j)) (a i) := by
    simp only [sub_smul, Finset.sum_sub_distrib, zero_add]
    have e1 := hG' j
    have e2 := hP.exp' j
    exact (sub_eq_zero.2 (e1.symm.trans e2)).symm
  have := SGAL.Gal.coef_zero hC _ (hP.lift_inj j 0)
    (fun i => (levIdx χ (a i) : ℤ) + SGAL.Gal.kap (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (a i) (a' j) * ((SGINST.gal cs χ hM).h + 2))
    (fun i' => hP.memA.mpr ⟨i', _, by rw [zero_add], rfl⟩) ((levIdx χ (a' j) : ℤ) - (SGINST.gal cs χ hM).h) (fun i' => (hP.time i' j).1)
    (fun i' => by have := (hP.time i' j).2; omega) _ hs ((levIdx χ (a' j) : ℤ) - (SGINST.gal cs χ hM).h) (fun _ _ => map_zero _) i (hP.time i j).1
  linarith [this]

include hM in
/-- the forward expansions and the graded swap, with the nodes as indices -/
theorem fwd {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ}
    (hP : SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (levIdx χ v : ℤ)) a a' G) (hG : IsWindow χ a a' G) :
    ∃ (K : B → B → ℝ) (σ : B → B → ℤ), (∀ i j, K i j ≠ 0 → (levIdx χ (a i) : ℤ) ≤ time χ (a' j) (σ i j) ∧ time χ (a' j) (σ i j) ≤ levIdx χ (a i) + χ.order) ∧
      (∀ i, a i = ∑ j, K i j • lft χ (σ i j) (a' j)) ∧
      ∀ b j n, (∑ i, if σ i b + num χ (a i) (a' j) = n then K i b * G i j else 0) = if b = j ∧ n = 0 then 1 else 0 := by
  classical
  have hne : Nonempty B := hM.1
  set C := Finset.univ.image a with hCd
  set D := Finset.univ.image a' with hDd
  have hiA : ∀ i, Function.invFun a (a i) = i := Function.leftInverse_invFun ha.1
  have hiD : ∀ i, Function.invFun a' (a' i) = i := Function.leftInverse_invFun ha'.1
  have hRD := L87Swap.rotate_cluster χ hM (D := D) ha'.2
  obtain ⟨z', G', hG'⟩ := L87Swap.pairMatrix_exists χ hM hRD ha.2
  obtain ⟨s, hs, hF⟩ := L87Swap.forward_of_rotated χ hM ha'.2 hG'
  have hlv : ∀ i, LFNBT.levl χ (a i) = levIdx χ (a i) := fun i => levl_eq cs χ hM (mem_ap cs χ ha i)
  have hlv' : ∀ i, LFNBT.levl χ (a' i) = levIdx χ (a' i) := fun i => levl_eq cs χ hM (mem_ap cs χ ha' i)
  have hpm : L87Swap.IsPairMatrix χ C D (fun x y => num χ x y) (fun x y => G (Function.invFun a x) (Function.invFun a' y)) := by
    constructor
    · intro y hy x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      unfold LFNBT.InWindow LFNBT.time
      rw [hlv, hlv']
      exact hP.time i j
    · intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [hCd, Finset.sum_image ha.1.injOn]
      simp only [hiA, hiD]
      exact hG j
  refine ⟨fun i j => -G' (Rphi χ (a' j)) (a i), fun i j => s (a i) (a' j), fun i j h0 => ?_, fun i => ?_, fun b j n => ?_⟩
  · have hi : a i ∈ C := Finset.mem_image_of_mem a (Finset.mem_univ i)
    have hj : a' j ∈ D := Finset.mem_image_of_mem a' (Finset.mem_univ j)
    have h1 := hF.window (a i) hi (a' j) hj
    have h2 := hs (a i) hi (a' j) hj
    unfold LFNBT.time at h1
    rw [hlv, hlv'] at h1
    refine ⟨h1.1, ?_⟩
    by_contra hlt
    unfold time at hlt
    beta_reduce at hlt
    have h3 : LFNBT.time χ (Rphi χ (a' j)) (z' (Rphi χ (a' j)) (a i)) = (LFNBT.levl χ (a i) : ℤ) + 1 := by
      have : LFNBT.time χ (a' j) (s (a i) (a' j)) = (levIdx χ (a' j) : ℤ) + s (a i) (a' j) * ((χ.order : ℤ) + 2) := by unfold LFNBT.time; rw [hlv']
      rw [this] at h2
      rw [hlv]; omega
    have h4 := (LFNBTAux.bt B W M cs χ hM _ C hRD ha.2 (a i) hi (fun x => z' x (a i)) (fun x hx => hG'.window (a i) hi x hx) (fun x => G' x (a i))
      (hG'.column (a i) hi) (Rphi χ (a' j)) (Finset.mem_image_of_mem _ hj)).1 (by unfold LFNBT.elapsed; omega)
    exact h0 (by simp only [h4, neg_zero])
  · have := hF.row (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
    rw [Finset.sum_image ha'.1.injOn] at this
    exact this
  · have := L87Swap.graded_swap χ hM ha.2 ha'.2 hpm hF (a' b) (Finset.mem_image_of_mem a' (Finset.mem_univ b)) (a' j) (Finset.mem_image_of_mem a' (Finset.mem_univ j)) n 0
    rw [Finset.sum_image ha.1.injOn] at this
    simp only [hiA, hiD, add_zero, ha'.1.eq_iff] at this
    exact this

/-- the abstract conclusion for a space of sequences and its up and down operators -/
theorem concl {H : Type} [AddCommGroup H] [Module ℝ H] {ι : Type} [Fintype ι] [DecidableEq ι] {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H}
    (hd : Dat bA bB α β h sh) (w : VV bA bB α β h sh) (s : ℤ) :
    (Sup bB (tm β (h + 2)) (fun t => t < s) (w.1 (s - 1) - (Up hd w).1 s)) ∧ (Sup bA (tm α (h + 2)) (fun t => s ≤ t) (w.1 (s + 1) - (Dn hd w).1 s)) := by
  constructor
  · rw [Up_apply]
    have e := tr_true bB (tm β (h + 2)) (S := fun t => s ≤ t) (w.1 (s - 1))
    rw [show w.1 (s - 1) - tr bB (tm β (h + 2)) (fun t => s ≤ t) (w.1 (s - 1)) = tr bB (tm β (h + 2)) (fun t => ¬ s ≤ t) (w.1 (s - 1)) from sub_eq_of_eq_add' e]
    exact (sup_tr _ _ _ _).mono fun t ht => not_le.1 ht
  · rw [Dn_apply]
    have e := tr_true bA (tm α (h + 2)) (S := fun t => t < s) (w.1 (s + 1))
    rw [show w.1 (s + 1) - tr bA (tm α (h + 2)) (fun t => t < s) (w.1 (s + 1)) = tr bA (tm α (h + 2)) (fun t => ¬ t < s) (w.1 (s + 1)) from sub_eq_of_eq_add' e]
    exact (sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht

theorem Sup.disj {ι H : Type} [AddCommGroup H] [Module ℝ H] {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {w : H} (h1 : Sup b τ S w) (h2 : Sup b τ (fun t => ¬ S t) w) : w = 0 := by
  apply b.repr.injective; ext p
  rw [map_zero, Finsupp.zero_apply]
  by_contra h; exact h2 p h (h1 p h)

set_option maxHeartbeats 800000 in
include hM in
theorem pair_main {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
      ((∃ (K : B → B → ℝ) (n : B → B → ℤ), (∀ i j, K j i ≠ 0 → (levIdx χ (a i) : ℤ) ≤ time χ (a' j) (n i j) ∧ time χ (a' j) (n i j) ≤ levIdx χ (a i) + χ.order) ∧
          (∀ i, a i = ∑ j, K j i • lft χ (n i j) (a' j)) ∧ ∀ i m, eA (i, m) = ∑ j, K j i • eB χ a a' G (j, m + n i j)) ∧
        LinearIndependent ℝ (eB χ a a' G) ∧ Submodule.span ℝ (Set.range (eB χ a a' G)) = ⊤) ∧
      (Module.Finite ℝ (cutSeq χ a a' G) ∧ (∃! U, IsUp χ a a' G U) ∧ ∃! D, IsDn χ a a' G D) ∧
      ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D →
        (∀ m : ℝ, (brM χ a a' G m).det = G.det * LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D))) ∧
        ∀ z : ℂ, Module.End.HasEigenvalue ((U + D).baseChange ℂ) z → ‖z‖ ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) := by
  obtain ⟨G0, hP, hw, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := fwd cs χ hM ha ha' hP hG
  have hGK := laurent_swap G K (fun i j => num χ (a i) (a' j)) σ hKG
  let κ : B → B → ℤ := fun i j => num χ (a i) (a' j)
  let e : HH B ≃ₗ[ℝ] HH B := (LinearEquiv.ofLinearMap (sub G κ) (sub (fun b i => K i b) (fun b i => σ i b))
    (sub_sub (fun b i => K i b) (fun j i => G i j) (fun b i => σ i b) (fun j i => κ i j) (fun i' i n => by
      rw [← hGK i' i n]))
    (sub_sub G K κ σ hKG) : ((B × ℤ) →₀ ℝ) ≃ₗ[ℝ] ((B × ℤ) →₀ ℝ))
  let bA : Basis (B × ℤ) ℝ (HH B) := (Finsupp.basisSingleOne : Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ))
  let bB : Basis (B × ℤ) ℝ (HH B) := bA.map e
  have hA : ∀ p, bA p = eA p := fun p => congrFun (Finsupp.coe_basisSingleOne (R := ℝ) (ι := B × ℤ)) p
  have hB : ∀ p, bB p = eB χ a a' G p := fun p => by
    rw [Basis.map_apply, hA]; exact sub_single G κ p.1 p.2
  have hAB : ∀ i m, eA (i, m) = ∑ j, K i j • eB χ a a' G (j, m + σ i j) := fun i m => by
    have h1 : e.symm (eA (i, m)) = ∑ j, K i j • eA (j, m + σ i j) := sub_single (fun b i => K i b) (fun b i => σ i b) i m
    rw [← e.apply_symm_apply (eA (i, m)), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hA, ← hB]; rfl
  have hd : Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    refine ⟨fun i m => ?_, fun j m => ?_, fun i => by positivity, fun i => ?_, fun q p hp => ?_, fun q p hp => ?_⟩
    · rw [hA, hA, shft_eA]
    · rw [hB, hB]; unfold eB; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, shft_eA]
      simp only [add_right_comm]
    · have := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1; omega
    · obtain ⟨j, m⟩ := q
      rw [hB, eB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply] at hi
      split_ifs at hi with h1
      · subst h1
        have hg : G i j ≠ 0 := fun h => hi (by rw [h]; simp)
        have t1 : (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧ (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := hP.time i j
        have t2 : ¬ (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) = 0 := fun h =>
          hg (hP.G_late (by change (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) ≤ 1; omega) (Or.inl h))
        have t3 : (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) := by omega
        simp only [tm]
        constructor <;> linarith [t1.1]
      · simp at hi
    · obtain ⟨i, m⟩ := q
      rw [hA, hAB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hB, Basis.repr_self, Finsupp.single_apply] at hj
      split_ifs at hj with h1
      · subst h1
        have hk : K i j ≠ 0 := fun h => hj (by rw [h]; simp)
        have := hKt i j hk
        simp only [time] at this
        simp only [tm]
        constructor <;> linarith [this.1, this.2]
      · simp at hj
  have hsA : ∀ S w, w ∈ spA χ a S ↔ Sup bA (tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spA
    rw [show (eA : B × ℤ → HH B) = bA from funext fun p => (hA p).symm]; rfl
  have hsB : ∀ S w, w ∈ spB χ a a' G S ↔ Sup bB (tm (fun j => (levIdx χ (a' j) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spB
    rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]; rfl
  have hcut : cutSeq χ a a' G = VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    ext w
    refine and_congr (forall_congr' fun s => ?_) Iff.rfl
    unfold cut; rw [Submodule.mem_inf, hsA, hsB]; rfl
  refine ⟨⟨⟨fun j i => K i j, σ, hKt, hKx, hAB⟩, ?_, ?_⟩, ?_⟩
  · rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]; exact bB.linearIndependent
  · rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]; exact bB.span_eq
  have hz : ∀ s x, InV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order s x → x ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s) → x = 0 := by
    intro s x hx hx2
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx2
    rw [hsB] at hy; rw [hsA] at hz
    have z0 : z = 0 := by
      refine Sup.disj (b := bA) (S := fun t => t ∈ Set.Ici s) hz ?_
      have := hx.1.sub (B_lt hd hy)
      rw [add_sub_cancel_left] at this
      exact this.mono fun t ht => by simpa using ht
    subst z0
    rw [add_zero] at hx ⊢
    exact Sup.disj (b := bB) (S := fun t => t ∈ Set.Iio s) hy (hx.2.mono fun t ht => by simpa using ht)
  unfold IsUp IsDn
  rw [hcut]
  have hfin : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)) := fin hd
  have upu : ∀ U : Module.End ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)),
      (∀ w s, w.1 (s - 1) - (U w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) → U = Up hd := by
    intro U hU
    refine LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)
    have h1 := Submodule.sub_mem _ (Submodule.mem_sup_left ((hsB (Set.Iio s) _).2 (concl hd w s).1) : _ ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) (hU w s)
    rw [sub_sub_sub_cancel_left] at h1
    exact sub_eq_zero.1 (hz s _ ⟨((U w).2.1 s).1.sub ((Up hd w).2.1 s).1, ((U w).2.1 s).2.sub ((Up hd w).2.1 s).2⟩ h1)
  have dnu : ∀ U : Module.End ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)),
      (∀ w s, w.1 (s + 1) - (U w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) → U = Dn hd := by
    intro U hU
    refine LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)
    have h1 := Submodule.sub_mem _ (Submodule.mem_sup_right ((hsA (Set.Ici s) _).2 (concl hd w s).2) : _ ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) (hU w s)
    rw [sub_sub_sub_cancel_left] at h1
    exact sub_eq_zero.1 (hz s _ ⟨((U w).2.1 s).1.sub ((Dn hd w).2.1 s).1, ((U w).2.1 s).2.sub ((Dn hd w).2.1 s).2⟩ h1)
  refine ⟨⟨hfin, ⟨Up hd, fun w s => Submodule.mem_sup_left ((hsB (Set.Iio s) _).2 (concl hd w s).1), upu⟩,
    ⟨Dn hd, fun w s => Submodule.mem_sup_right ((hsA (Set.Ici s) _).2 (concl hd w s).2), dnu⟩⟩, fun U D hU hD => ?_⟩
  obtain rfl := upu U hU
  obtain rfl := dnu D hD
  constructor
  · intro m
    have key := det_id hd (G := G) (κ := κ) (fun i j m m' => ?_) m
    · rw [add_comm (Up hd)]; exact key.trans (congrArg (G.det * ·) (det_gen (Dn hd + Up hd) m).symm)
    · rw [hB, eB, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply]
        by_cases hc : m' = m + κ i j
        · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]; simp
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Prod.mk.inj h).2.symm)]; simp
      · intro i' _ hne
        rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hne (Prod.mk.inj h).1), smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
  · intro z hzz
    rw [add_comm (Up hd)] at hzz
    replace hzz := eig_gen (Dn hd + Up hd) z hzz
    obtain ⟨v, δ, Δ, hc⟩ := SGINST.clock cs χ hM
    obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
    let ρ : HH B →ₗ[ℝ] (B →₀ ℝ) := bA.constr ℝ fun p : B × ℤ => (SGINST.deck cs χ hM).f p.2 (a p.1)
    have hρA : ∀ i m, ρ (bA (i, m)) = (SGINST.deck cs χ hM).f m (a i) := fun i m => by
      exact bA.constr_basis ℝ _ (i, m)
    have hρB : ∀ j m, ρ (bB (j, m)) = (SGINST.deck cs χ hM).f m (a' j) := fun j m => by
      rw [hB, hP.lift_exp j m]; unfold eB; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← hA, hρA]; rfl
    haveI : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) (SGINST.gal cs χ hM).h (shft B)) := hfin
    exact eig_bound hP hd ρ hρA hρB (SGINST.cov cs χ hM) hc Φ hΦ z hzz

end Main

end FANCHAR

namespace FANCHAR

open F1 F16 F74

open HXT41 (levIdx)

section Sharp

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem exists_list {D : Finset (B →₀ ℝ)} (hC : IsCluster χ D) : ∃ a, Lists χ a ∧ Finset.univ.image a = D := by
  have hc : D.card = Fintype.card B := ((F76.OneSheet.isCluster_iff cs χ D).mp hC).2
  let e : B ≃ D := (Fintype.equivOfCardEq (by simp [hc]))
  have : Finset.univ.image (fun i => (e i : B →₀ ℝ)) = D := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
  exact ⟨fun i => (e i : B →₀ ℝ), ⟨fun i j h => e.injective (Subtype.ext h), by rw [this]; exact hC⟩, this⟩

theorem exists_cluster : ∃ D : Finset (B →₀ ℝ), IsCluster χ D := by
  have h0 : (∅ : Finset (B →₀ ℝ)) ∈ gammaC χ := by simp [gammaC]
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image (gammaC χ) Finset.card ⟨∅, h0⟩
  exact ⟨D, hD, fun D' hD' h => Finset.eq_of_subset_of_card_le h (hmax D' hD')⟩

variable (hM : IsIrreducible M)

include hM in
theorem lev_R {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    levIdx χ b ≤ χ.order + 1 ∧
    ((levIdx χ b < χ.order ∧ levIdx χ (Rphi χ b) = levIdx χ b + 2 ∧
        Rphi χ b = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) b) ∨
      (χ.order ≤ levIdx χ b ∧ levIdx χ (Rphi χ b) = levIdx χ b - χ.order ∧ Rphi χ b = -b)) := by
  have hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := HXT41.levIdx_spec cs hM χ
  have hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs hM χ
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have htop := F44.top_levels cs χ hL
  obtain ⟨h1, h2⟩ := hSPEC hb
  have h3 : Rphi χ b ∈ lev χ ((levIdx χ b + 2) % (χ.order + 2)) := by
    rw [← hL.2.2 _ h1]; exact ⟨b, h2, rfl⟩
  have h4 := hLEV (by have := Nat.mod_lt (levIdx χ b + 2) (show 0 < χ.order + 2 by omega); omega) h3
  refine ⟨h1, ?_⟩
  have hiff : ((∃ i, χ.colour i = false ∧ b = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ b = -simpleRoot i) ↔ χ.order ≤ levIdx χ b := by
    constructor
    · rintro (h | h)
      · have : b ∈ lev χ χ.order := by rw [htop.1]; exact h
        rw [hLEV (by omega) this]
      · have : b ∈ lev χ (χ.order + 1) := by rw [htop.2]; exact h
        rw [hLEV (by omega) this]; omega
    · intro h
      rcases (show levIdx χ b = χ.order ∨ levIdx χ b = χ.order + 1 by omega) with e | e
      · rw [e, htop.1] at h2; exact Or.inl h2
      · rw [e, htop.2] at h2; exact Or.inr h2
  by_cases h : levIdx χ b < χ.order
  · refine Or.inl ⟨h, by rw [h4, Nat.mod_eq_of_lt (by omega)], ?_⟩
    have hn : ¬ ((∃ i, χ.colour i = false ∧ b = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ b = -simpleRoot i) := fun h' => absurd (hiff.1 h') (by omega)
    unfold Rphi
    rw [ite_eq_right fun h' => hn (Or.inl h'), ite_eq_right fun h' => hn (Or.inr h')]
  · refine Or.inr ⟨by omega, ?_, ?_⟩
    · rw [h4, show levIdx χ b + 2 = (levIdx χ b - χ.order) + (χ.order + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · unfold Rphi
      rcases hiff.2 (by omega) with h' | h'
      · rw [ite_eq_left h']
      · by_cases h'' : ∃ i, χ.colour i = false ∧ b = simpleRoot i
        · rw [ite_eq_left h'']
        · rw [ite_eq_right h'', ite_eq_left h']

include hM in
theorem lists_R {b : B → B →₀ ℝ} (hb : Lists χ b) : Lists χ (fun j => Rphi χ (b j)) := by
  have hbij := F47.Shared.rphi_bijOn cs χ
  have hmem : ∀ j, b j ∈ aPos cs := fun j => by
    have := hb.2.1
    rw [F44.Bridge.mem_gammaC_iff] at this
    exact this.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hinj : Function.Injective fun j => Rphi χ (b j) := fun i j h => hb.1 (hbij.injOn (hmem i) (hmem j) h)
  refine ⟨hinj, (F76.OneSheet.isCluster_iff cs χ _).mpr ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩⟩
  have hg := hb.2.1
  rw [F44.Bridge.mem_gammaC_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    exact hbij.mapsTo (hmem j)
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    have hij : b i ≠ b j := fun h => hxy (by simp only [h])
    exact (F44.Bridge.compat_rphi cs hM χ (hmem i) (hmem j) hij).2 (hg.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij)

include hM in
theorem num_R {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    lft χ (num χ (Rphi χ b) b) (Rphi χ b) = -b ∧ time χ (Rphi χ b) (num χ (Rphi χ b) b) = (levIdx χ b : ℤ) - χ.order := by
  obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := lev_R cs χ hM hb
  · have hn : num χ (Rphi χ b) b = -1 := by
      unfold num
      rw [ite_eq_right (by rw [h3]; push_cast; omega), ite_eq_right (by rw [h3]; push_cast; omega)]
    rw [hn]
    constructor
    · unfold lft
      rw [h4, ← Module.End.mul_apply, ← map_mul, zpow_neg_one, zpow_neg_one, inv_mul_cancel, map_one, Module.End.one_apply]; norm_num
    · unfold time; rw [h3]; push_cast; ring
  · have hn : num χ (Rphi χ b) b = 0 := by
      unfold num
      rw [ite_eq_right (by rw [h3]; omega), ite_eq_left (by rw [h3]; omega)]
    rw [hn]
    constructor
    · unfold lft
      rw [h4, zpow_zero, zpow_zero, map_one, one_smul, Module.End.one_apply]
    · unfold time; rw [h3]; push_cast [h2]; ring

end Sharp

theorem eig_det {X : Type} [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X] (f : Module.End ℝ X) (m : ℝ)
    (h : LinearMap.det (m • (1 : Module.End ℝ X) - f) = 0) : Module.End.HasEigenvalue f m := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def, ← det_gen]; exact h

theorem unitProof_FANCHAR : UNIT_FANCHAR := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨fun a a' ha ha' => ⟨?_, fun G hG => pair_main cs χ hM ha ha' hG⟩, ?_⟩
  · obtain ⟨G, -, hG, -, hu⟩ := pr cs χ hM ha ha'
    exact ⟨G, hG, hu⟩
  · obtain ⟨D, hD⟩ := exists_cluster cs χ
    obtain ⟨b, hb, -⟩ := exists_list cs χ hD
    have hW : IsWindow χ (fun j => Rphi χ (b j)) b (-1) := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [(num_R cs χ hM (mem_ap cs χ hb j)).1]; simp
      · intro i _ hij; simp [Matrix.one_apply_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    obtain ⟨-, ⟨hf, ⟨U, hU, -⟩, ⟨D', hD', -⟩⟩, hmain⟩ := pair_main cs χ hM (lists_R cs χ hM hb) hb hW
    refine ⟨_, b, -1, U, D', lists_R cs χ hM hb, hb, hW, hU, hD', ?_⟩
    have hdet := (hmain U D' hU hD').1 (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)))
    have hS : (Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) = 0 := by
      have h1 := Polynomial.Chebyshev.S_two_mul_real_cos (Real.pi / ((χ.order : ℝ) + 1)) (χ.order : ℤ)
      have h2 : 0 < Real.sin (Real.pi / ((χ.order : ℝ) + 1)) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM
        exact div_lt_self Real.pi_pos (by linarith)
      rw [show (((χ.order : ℤ) : ℝ) + 1) * (Real.pi / ((χ.order : ℝ) + 1)) = Real.pi by push_cast; field_simp, Real.sin_pi] at h1
      exact (mul_eq_zero.1 h1).resolve_right h2.ne'
    have hB0 : brM χ (fun j => Rphi χ (b j)) b (-1) (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) = 0 := by
      ext i j
      unfold brM Eab
      rw [Matrix.of_apply, Matrix.neg_apply, Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij
        rw [(num_R cs χ hM (mem_ap cs χ hb i)).2, show (levIdx χ (b i) : ℤ) + 1 - (levIdx χ (b i) - χ.order) - 1 = χ.order by ring, hS, zero_mul]
      · rw [Matrix.one_apply_ne hij]; simp
    have : Nonempty B := hM.1
    rw [hB0, Matrix.det_zero, Matrix.det_neg, Matrix.det_one, mul_one] at hdet
    exact eig_det _ _ ((mul_eq_zero.1 hdet.symm).resolve_left (pow_ne_zero _ (by norm_num)))

end FANCHAR
