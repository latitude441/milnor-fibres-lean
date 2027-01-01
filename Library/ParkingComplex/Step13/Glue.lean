/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step13.Basic
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step7.Main
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.Bridge
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.MilnorBase.CoxeterGroups.ParabolicCosets

@[expose] public section

/-!
# Roots and parabolic subgroups: the statements that the next files use

HAND PROOF. The file repeats, for its own copies of the definitions, statements on the geometric
representation that are proved in other files: the Gram matrix `B(α_i, α_j) = -cos(π/m_ij)`, the
formula `s_i v = v - 2 B(α_i, v) α_i`, the bijection between positive roots and reflections, the
sign of the root `w α_i` when `ℓ(w s_i) < ℓ(w)`, the faithfulness of the representation, the reduced
words in a parabolic subgroup, and the properties of the longest element `w₀(K)` and of the map `i ↦
i'` with `w₀ s_i w₀ = s_(i')`.

The new statements are short. The Coxeter graph has the edge `{i, j}` exactly when `i ≠ j` and `m_ij
≠ 2`; the graph of the restricted matrix is the induced subgraph, so `K` is connected exactly when
the restricted matrix is irreducible. On an edge `B(α_i, α_j) ≤ -1/2`, because `cos(π/m) ≥ 1/2` for
`m ≥ 3` and `cos 0 = 1` for `m = ∞`. Each vector is the sum of its coordinates times the simple
roots.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F13

open Real

section F9Defs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

def positiveRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonneg β}

def IsRootReflection (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) : Prop :=
  ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β ∧
    t = w * cs.simple i * w⁻¹

def IsIrreducible (M : CoxeterMatrix B) : Prop :=
  Nonempty B ∧ (coxeterGraph M).Connected

def IsLongest (cs : CoxeterSystem M W) (K : Set B) (u : W) : Prop :=
  u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u

def IsNonpos (v : B →₀ ℝ) : Prop :=
  ∀ i, v i ≤ 0

end F9Defs

namespace Glue

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem prod_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF9 χ).prod b := rfl

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F9.Glue.geometricForm_single_single (M := M) i j a b

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F9.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F9.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F9.Glue.geometricRepresentation_one_apply cs v

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F9.Glue.simpleRoot_mem_roots cs i

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F9.Glue.simple_mem_parabolic cs hi

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F9.Glue.parabolic_le_iff cs

theorem existsUnique_isLongest [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    ∃! u : W, IsLongest cs K u :=
  F9.Glue.existsUnique_isLongest cs K

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F9.Glue.nonpos_of_length_gt cs w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F9.Glue.geometricRepresentation_injective cs

theorem rootReflection_bijective (cs : CoxeterSystem M W) :
    (∀ β ∈ positiveRoots cs, ∃! t : W, IsRootReflection cs β t) ∧
      ∀ t : W, cs.IsReflection t → ∃! β : B →₀ ℝ, β ∈ positiveRoots cs ∧ IsRootReflection cs β t :=
  F9.Glue.rootReflection_bijective cs

end F8Lemmas

section F2Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_isReduced_wordProd_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hw

end F2Lemmas

section F7F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K ∈ parabolic cs K ∧
      (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
      cs.length (longest cs K) =
        Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
      longest cs K * longest cs K = 1 ∧
      (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K) :=
  F7.longest_spec cs K hK

theorem opp_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    (∀ i ∈ K, opp cs K i ∈ K ∧
        longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
      (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
      (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j) :=
  F7.opp_spec cs K hK

end F7F9Lemmas

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A parabolic subgroup of a finite Coxeter group is finite. -/
theorem finite_parabolic [Finite W] (cs : CoxeterSystem M W) (K : Set B) : Finite (parabolic cs K) :=
  inferInstance

/-- `w₀(K)` satisfies `IsLongest cs K` (`W_K` finite). -/
theorem isLongest_longest (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    IsLongest cs K (longest cs K) :=
  ⟨(longest_spec cs K hK).1, (longest_spec cs K hK).2.1⟩

/-- `w₀(K)² = 1` (`W_K` finite). -/
theorem longest_mul_self (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K * longest cs K = 1 :=
  (longest_spec cs K hK).2.2.2.2.1

/-- `w₀(K)⁻¹ = w₀(K)` (`W_K` finite). -/
theorem longest_inv (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    (longest cs K)⁻¹ = longest cs K :=
  inv_eq_of_mul_eq_one_right (longest_mul_self cs K hK)

/-- Adjacency in the Coxeter graph: `i ≠ j` and `M i j ≠ 2`. -/
theorem coxeterGraph_adj_iff (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  unfold coxeterGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, h⟩
    · exact ⟨hij, by rw [M.symmetric]; exact h⟩
  · rintro ⟨hij, h⟩
    exact ⟨hij, Or.inl h⟩

/-- The Coxeter graph of the restricted matrix is the induced subgraph. -/
theorem coxeterGraph_restrict (M : CoxeterMatrix B) (K : Set B) :
    coxeterGraph (restrictMatrix M K) = (coxeterGraph M).induce K := by
  ext i j
  simp only [coxeterGraph, SimpleGraph.fromRel_adj, SimpleGraph.comap_adj,
    Function.Embedding.subtype_apply, ne_eq, Subtype.ext_iff]
  rfl

/-- `K` is connected iff the restricted matrix is irreducible. -/
theorem isConnectedOn_iff_isIrreducible (M : CoxeterMatrix B) (K : Finset B) :
    IsConnectedOn M K ↔ IsIrreducible (restrictMatrix M (K : Set B)) := by
  unfold IsConnectedOn IsIrreducible
  rw [coxeterGraph_restrict]
  exact ⟨fun h => ⟨h.nonempty, h⟩, fun h => h.2⟩

end New

section FormHelpers

variable {B : Type*} {M : CoxeterMatrix B}

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2` (`cos (π / m) ≥ 1/2` for `m ≥ 3`, `cos 0 = 1`). -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -(1 / 2) := by
  rw [geometricForm_simpleRoot_simpleRoot, neg_le_neg_iff]
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · rw [h0]; norm_num
  · have hm : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i j)
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact div_nonneg Real.pi_pos.le (by linarith)
    · linarith [Real.pi_pos, show π / 3 ≤ π by linarith [Real.pi_pos]]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm

/-- Every `v : B →₀ ℝ` is `∑_{i ∈ supp v} v i • α_i`. -/
theorem eq_sum_simpleRoot (v : B →₀ ℝ) : v = ∑ i ∈ v.support, v i • simpleRoot i := by
  conv_lhs => rw [← Finsupp.sum_single v]
  simp [Finsupp.sum, simpleRoot, Finsupp.smul_single]

end FormHelpers

end Glue

end F13
