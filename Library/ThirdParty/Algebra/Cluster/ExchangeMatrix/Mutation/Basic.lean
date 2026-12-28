/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Cluster.ExchangeMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Cluster/ExchangeMatrix/Mutation/Basic.lean). -/

public section

open Matrix

namespace TauCeti

variable {I I' K K' I₁ I₂ K₁ K₂ R S : Type*}

section matrixMutation

variable [Ring R] [LinearOrder R] [DecidableEq I] [DecidableEq K] {row : K ↪ I} {B : Matrix I K R}
  {k : K}

/-- The *mutation* in direction `k` of a matrix `B` over a linearly ordered ring, whose columns
are indexed by the mutable indices `K` and whose rows are indexed by `I`, along the embedding
`row : K ↪ I` of the mutable indices: row `row k` and column `k` change sign, and every other
entry `B i j` gains `(B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻`. Exchange matrices
have integer entries; the full matrices of weighted ice quivers have rational ones. -/
def matrixMutation (row : K ↪ I) (B : Matrix I K R) (k : K) : Matrix I K R :=
  of fun i j ↦ if i = row k ∨ j = k then -B i j
    else B i j + (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻

/-- The entries of a mutated matrix. -/
theorem matrixMutation_apply (i : I) (j : K) :
    matrixMutation row B k i j = if i = row k ∨ j = k then -B i j
      else B i j + (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻ :=
  (rfl)

/-- Mutation in direction `k` negates the row `row k`. -/
@[simp]
theorem matrixMutation_apply_row (j : K) : matrixMutation row B k (row k) j = -B (row k) j := by
  simp [matrixMutation_apply]

/-- Mutation in direction `k` negates the column `k`. -/
@[simp]
theorem matrixMutation_apply_col (i : I) : matrixMutation row B k i k = -B i k := by
  simp [matrixMutation_apply]

/-- The entries of a mutated matrix away from the row and the column of the direction. -/
theorem matrixMutation_apply_of_ne {i : I} {j : K} (hi : i ≠ row k) (hj : j ≠ k) :
    matrixMutation row B k i j =
      B i j + (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻ := by
  simp [matrixMutation_apply, hi, hj]

/-- Mutation in direction `k` fixes every row, other than `row k`, whose entry in column `k`
vanishes. -/
theorem matrixMutation_apply_of_apply_col_eq_zero {i : I} (hi : i ≠ row k) (h : B i k = 0)
    (j : K) : matrixMutation row B k i j = B i j := by
  obtain rfl | hj := eq_or_ne j k
  · simp [h]
  · simp [matrixMutation_apply_of_ne hi hj, h]

/-- Mutation in direction `k` fixes every column, other than `k`, whose entry in row `row k`
vanishes. -/
theorem matrixMutation_apply_of_apply_row_eq_zero {j : K} (hj : j ≠ k) (h : B (row k) j = 0)
    (i : I) : matrixMutation row B k i j = B i j := by
  obtain rfl | hi := eq_or_ne i (row k)
  · simp [h]
  · simp [matrixMutation_apply_of_ne hi hj, h]

/-- Mutating twice in the same direction gives back the original matrix. -/
@[simp]
theorem matrixMutation_matrixMutation (row : K ↪ I) (B : Matrix I K R) (k : K) :
    matrixMutation row (matrixMutation row B k) k = B := by
  ext i j
  by_cases hi : i = row k
  · simp [hi]
  by_cases hj : j = k
  · simp [hj]
  simp only [matrixMutation_apply_of_ne hi hj, matrixMutation_apply_row,
    matrixMutation_apply_col, posPart_neg, negPart_neg]
  abel

/-- Mutation commutes with negation of the matrix. -/
@[simp]
theorem matrixMutation_neg (row : K ↪ I) (B : Matrix I K R) (k : K) :
    matrixMutation row (-B) k = -matrixMutation row B k := by
  ext i j
  by_cases hi : i = row k
  · simp [hi]
  by_cases hj : j = k
  · simp [hj]
  simp only [matrixMutation_apply_of_ne hi hj, Matrix.neg_apply, posPart_neg, negPart_neg]
  abel

/-- Mutation commutes with injective restriction and relabelling of the rows and columns, along
maps compatible with the mutable embeddings. -/
theorem matrixMutation_submatrix [DecidableEq I'] [DecidableEq K'] {row' : K' ↪ I'}
    {f : I' → I} {g : K' → K} (hf : Function.Injective f)
    (h : ∀ k, f (row' k) = row (g k)) (B : Matrix I K R) (k : K') :
    matrixMutation row' (B.submatrix f g) k = (matrixMutation row B (g k)).submatrix f g := by
  have hg : Function.Injective g := fun _ _ hk ↦
    row'.injective (hf (by rw [h, h, hk]))
  ext i j
  have hi : i = row' k ↔ f i = row (g k) := by rw [← h, hf.eq_iff]
  simp only [matrixMutation_apply, submatrix_apply, h, hi, hg.eq_iff]

/-- Mutation commutes with passage to the principal block: the principal block of the mutated
matrix is the mutation of the principal block as a square matrix. -/
theorem matrixMutation_refl_submatrix_row (row : K ↪ I) (B : Matrix I K R) (k : K) :
    matrixMutation (Function.Embedding.refl K) (B.submatrix row id) k =
      (matrixMutation row B k).submatrix row id :=
  matrixMutation_submatrix row.injective (fun _ ↦ rfl) B k

/-- A row vanishes after matrix mutation exactly when it vanished before mutation. -/
@[simp]
theorem matrixMutation_row_eq_zero_iff (row : K ↪ I) (B : Matrix I K R) (k : K) (i : I) :
    (∀ l, matrixMutation row B k i l = 0) ↔ ∀ l, B i l = 0 := by
  have hz (C : Matrix I K R) (h : ∀ l, C i l = 0) :
      ∀ l, matrixMutation row C k i l = 0 := by
    intro l
    simp [matrixMutation_apply, h]
  exact ⟨fun h ↦ by simpa using hz (matrixMutation row B k) h, hz B⟩

/-- No finite sequence of matrix mutations creates or removes a nonzero row. -/
@[simp]
theorem foldl_matrixMutation_row_eq_zero_iff (row : K ↪ I) (B : Matrix I K R)
    (w : List K) (i : I) :
    (∀ l, w.foldl (matrixMutation row) B i l = 0) ↔ ∀ l, B i l = 0 := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    simpa only [List.foldl_cons] using
      (ih (matrixMutation row B k)).trans (matrixMutation_row_eq_zero_iff row B k i)

end matrixMutation

section fromBlocks

variable [Ring R] [LinearOrder R] [DecidableEq I₁] [DecidableEq I₂] [DecidableEq K₁]
  [DecidableEq K₂] (row₁ : K₁ ↪ I₁) (row₂ : K₂ ↪ I₂) (B₁ : Matrix I₁ K₁ R) (B₂ : Matrix I₂ K₂ R)

/-- Mutating a block diagonal matrix in a direction of the first block mutates the first block
and fixes the second. -/
@[simp]
theorem matrixMutation_fromBlocks_inl (k : K₁) :
    matrixMutation (row₁.sumMap row₂) (fromBlocks B₁ 0 0 B₂) (Sum.inl k) =
      fromBlocks (matrixMutation row₁ B₁ k) 0 0 B₂ := by
  ext (i | i) (j | j)
  · simp [matrixMutation_apply]
  · rw [matrixMutation_apply_of_apply_row_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp

/-- Mutating a block diagonal matrix in a direction of the second block mutates the second block
and fixes the first. -/
@[simp]
theorem matrixMutation_fromBlocks_inr (k : K₂) :
    matrixMutation (row₁.sumMap row₂) (fromBlocks B₁ 0 0 B₂) (Sum.inr k) =
      fromBlocks B₁ 0 0 (matrixMutation row₂ B₂ k) := by
  ext (i | i) (j | j)
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_row_eq_zero (by simp) (by simp)]
    simp
  · simp [matrixMutation_apply]

end fromBlocks

section square

variable [Ring R] [LinearOrder R] [DecidableEq K] {B : Matrix K K R} {k : K}

/-- Mutation of a square matrix in direction `k` negates the row `k`. This is
`TauCeti.matrixMutation_apply_row` along `Function.Embedding.refl K`, in the form `simp` can
use: there the row index is `k` itself and no longer has the shape `row k`. -/
@[simp]
theorem matrixMutation_refl_apply_row (B : Matrix K K R) (k j : K) :
    matrixMutation (Function.Embedding.refl K) B k k j = -B k j :=
  matrixMutation_apply_row j

/-- The entries of a mutated square matrix away from the row and the column of the direction.
This is `TauCeti.matrixMutation_apply_of_ne` along `Function.Embedding.refl K`, stated with the
row index `k` itself. -/
theorem matrixMutation_refl_apply_of_ne {i j : K} (hi : i ≠ k) (hj : j ≠ k) :
    matrixMutation (Function.Embedding.refl K) B k i j =
      B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ :=
  matrixMutation_apply_of_ne hi hj

end square

section skewSymmetrizer

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq K] {B : Matrix K K R}
  {s : K → R}

/-- A skew-symmetrizer of a square matrix is a skew-symmetrizer of each of its mutations. -/
protected theorem _root_.Matrix.IsSkewSymmetrizer.matrixMutation (h : B.IsSkewSymmetrizer s)
    (k : K) : (matrixMutation (Function.Embedding.refl K) B k).IsSkewSymmetrizer s where
  pos := h.pos
  mul_apply i j := by
    obtain rfl | hi := eq_or_ne i k
    · rw [matrixMutation_refl_apply_row, matrixMutation_apply_col]
      linear_combination -h.mul_apply i j
    obtain rfl | hj := eq_or_ne j k
    · rw [matrixMutation_refl_apply_row, matrixMutation_apply_col]
      linear_combination -h.mul_apply i j
    rw [matrixMutation_refl_apply_of_ne hi hj, matrixMutation_refl_apply_of_ne hj hi]
    linear_combination h.mul_apply i j + (B k j)⁺ * h.mul_posPart i k -
      (B k j)⁻ * h.mul_negPart i k + (B k i)⁻ * h.mul_posPart k j -
      (B k i)⁺ * h.mul_negPart k j

end skewSymmetrizer

namespace ExchangeMatrix

variable [DecidableEq I] [DecidableEq K] {row : K ↪ I} (B : ExchangeMatrix row)

/-- The *mutation* of an exchange matrix in direction `k`: the underlying matrix is mutated and
the symmetrizer is kept. -/
def mutation (k : K) : ExchangeMatrix row where
  matrix := matrixMutation row B.matrix k
  symmetrizer := B.symmetrizer
  isSkewSymmetrizer := by
    rw [← matrixMutation_refl_submatrix_row]
    exact B.isSkewSymmetrizer.matrixMutation k

@[simp]
theorem mutation_matrix (k : K) : (B.mutation k).matrix = matrixMutation row B.matrix k :=
  (rfl)

@[simp]
theorem mutation_symmetrizer (k : K) : (B.mutation k).symmetrizer = B.symmetrizer :=
  (rfl)

/-- Taking the underlying matrix commutes with a finite sequence of mutations. -/
@[simp]
theorem foldl_mutation_matrix (w : List K) :
    (w.foldl (fun C k ↦ C.mutation k) B).matrix = w.foldl (matrixMutation row) B.matrix :=
  (List.foldl_hom (fun C : ExchangeMatrix row ↦ C.matrix)
    (l := w) (init := B) (fun _ _ ↦ rfl)).symm

/-- Finite mutation sequences retain the chosen principal symmetrizer. -/
@[simp]
theorem foldl_mutation_symmetrizer (w : List K) :
    (w.foldl (fun C k ↦ C.mutation k) B).symmetrizer = B.symmetrizer := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih => simpa only [List.foldl_cons, mutation_symmetrizer] using ih (B.mutation k)

/-- Mutating an exchange matrix twice in the same direction gives back the original exchange
matrix. -/
@[simp]
theorem mutation_mutation (k : K) : (B.mutation k).mutation k = B := by
  ext : 1 <;> simp

/-- Mutation of exchange matrices commutes with injective restriction and relabelling of the
rows and columns. -/
theorem submatrix_mutation [DecidableEq I'] [DecidableEq K'] {row' : K' ↪ I'} {f : I' → I}
    {g : K' → K} (hf : Function.Injective f)
    (h : ∀ k, f (row' k) = row (g k)) (k : K') :
    (B.mutation (g k)).submatrix f g h = (B.submatrix f g h).mutation k := by
  ext : 1
  · simp [matrixMutation_submatrix hf h]
  · simp

/-- Mutation commutes with passage to the principal block. -/
@[simp]
theorem principal_mutation (k : K) : (B.mutation k).principal = B.principal.mutation k := by
  ext : 1 <;> simp [matrixMutation_refl_submatrix_row]

section sum

variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq K₁] [DecidableEq K₂] {row₁ : K₁ ↪ I₁}
  {row₂ : K₂ ↪ I₂} (B₁ : ExchangeMatrix row₁) (B₂ : ExchangeMatrix row₂)

/-- Mutating a block diagonal sum in a direction of the first summand mutates the first summand
and fixes the second. -/
@[simp]
theorem mutation_sum_inl (k : K₁) : (B₁.sum B₂).mutation (Sum.inl k) = (B₁.mutation k).sum B₂ := by
  ext : 1 <;> simp

/-- Mutating a block diagonal sum in a direction of the second summand mutates the second
summand and fixes the first. -/
@[simp]
theorem mutation_sum_inr (k : K₂) : (B₁.sum B₂).mutation (Sum.inr k) = B₁.sum (B₂.mutation k) := by
  ext : 1 <;> simp

end sum

section FrozenExtension

variable {J F : Type*} [DecidableEq J] [DecidableEq F]

/-- Mutation commutes with extending the frozen boundary by zero: original rows mutate as
before, and added frozen rows remain zero. -/
@[simp] theorem mutation_extendFrozen
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (e : J ↪ F) (k : K) :
    (B.extendFrozen e).mutation k = (B.mutation k).extendFrozen e := by
  classical
  ext : 1
  · ext (i | f) j
    · simp [mutation_matrix, matrixMutation_apply]
    · by_cases hf : f ∈ Set.range e
      · obtain ⟨f, rfl⟩ := hf
        simp [mutation_matrix, matrixMutation_apply]
      · simp [mutation_matrix, matrixMutation_apply, hf]
  · simp

end FrozenExtension

section Amalgamation

variable {A F : Type*} {M L : A → Type*} [DecidableEq A]
  [DecidableEq F] [∀ a, DecidableEq (M a)]

variable (e : ∀ a, L a ↪ F)
  (Bs : ∀ a, ExchangeMatrix (Function.Embedding.inl : M a ↪ M a ⊕ L a))

/-- Mutation replaces the selected factor by its mutation, leaves every other factor's
columns unchanged, and retains one row per common frozen vertex. -/
@[simp] theorem mutation_amalgamate (a : A) [DecidableEq (L a)] (k : M a) :
    (amalgamate e Bs).mutation ⟨a, k⟩ =
      amalgamate e (Function.update Bs a ((Bs a).mutation k)) := by
  have hf : Function.Injective (Sum.map (Sigma.mk (β := M) a) (id : F → F)) :=
    (sigma_mk_injective (β := M)).sumMap Function.injective_id
  have hr : ((amalgamate e Bs).mutation ⟨a, k⟩).submatrix
      (Sum.map (Sigma.mk a) id) (Sigma.mk a) (fun _ ↦ by simp) =
        ((Bs a).mutation k).extendFrozen (e a) := by
    rw [(amalgamate e Bs).submatrix_mutation hf (fun _ ↦ by simp),
      submatrix_amalgamate_all_frozen, mutation_extendFrozen]
  have hc {b : A} (j : M b) (hba : b ≠ a) (i : (Σ a, M a) ⊕ F) :
      ((amalgamate e Bs).mutation ⟨a, k⟩).matrix i ⟨b, j⟩ =
        (amalgamate e Bs).matrix i ⟨b, j⟩ := by
    simpa only [mutation_matrix] using matrixMutation_apply_of_apply_row_eq_zero
      (row := Function.Embedding.inl) (B := (amalgamate e Bs).matrix) (k := ⟨a, k⟩)
      (j := ⟨b, j⟩) (fun h ↦ hba (congrArg Sigma.fst h))
      (amalgamate_matrix_ne e Bs k j hba.symm) i
  apply (eq_amalgamate_iff e (Function.update Bs a ((Bs a).mutation k)) _).2
  constructor
  · intro b
    by_cases hba : b = a
    · subst b
      simpa using hr
    · rw [Function.update_of_ne hba]
      calc
        _ = (amalgamate e Bs).submatrix (Sum.map (Sigma.mk b) id) (Sigma.mk b)
            (fun _ ↦ by simp) := by
          ext : 1
          · ext r j
            simpa only [submatrix_matrix, Matrix.submatrix_apply] using
              hc j hba (Sum.map (Sigma.mk b) id r)
          · funext j
            simp
        _ = _ := submatrix_amalgamate_all_frozen e Bs b
  · intro b c hbc i j
    by_cases hca : c = a
    · subst c
      rw [mutation_matrix, matrixMutation_apply_of_apply_col_eq_zero
        (row := Function.Embedding.inl) (B := (amalgamate e Bs).matrix) (k := ⟨a, k⟩)
        (fun h ↦ hbc (congrArg Sigma.fst (Sum.inl_injective h)))
        (amalgamate_matrix_ne e Bs i k hbc) ⟨a, j⟩]
      exact amalgamate_matrix_ne e Bs i j hbc
    · rw [hc j hca]
      exact amalgamate_matrix_ne e Bs i j hbc

end Amalgamation

end ExchangeMatrix

end TauCeti
