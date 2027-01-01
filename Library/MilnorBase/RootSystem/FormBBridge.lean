/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step11.Defs
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step2.Main
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

/-!
# The facts on root systems in a third set of names

HAND PROOF. As in `FormABridge.lean`, the definitions of this namespace have the same text as those of the earlier one. The first lemmas say that the two versions are equal by definition, with an induction on the length for the alternating product. Then each theorem on the form, the roots, the parabolic subgroups, the positive definite form and the colouring of the nodes is quoted from the earlier version.
In the same way the last lemmas quote that an isomorphism of simplicial complexes can be inverted and composed, and that it keeps the homology and the Cohen-Macaulay property. `lemma0_fix` quotes that the product of all simple reflections, one colour after the other, fixes only the zero vector.

FIDELITY. This is a support file and it states no printed result.
-/

namespace F16

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F9.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F9 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F9.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F9 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F9.parabolic cs J := rfl

theorem longest_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F9.longest cs K := rfl

theorem altProd_eq_F9 {G : Type*} [Monoid G] (x y : G) (k : ℕ) : altProd x y k = F9.altProd x y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [altProd, F9.altProd, ih]

theorem simpleRoot_eq_F9 (i : B) : simpleRoot i = F9.simpleRoot i := rfl

theorem isIrreducible_iff_F9 (M : CoxeterMatrix B) : IsIrreducible M ↔ F9.IsIrreducible M := Iff.rfl

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

theorem awWord_iff_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.AWWord ↔ (toF9 χ).AWWord := by
  unfold Bicolouring.AWWord F9.Bicolouring.AWWord
  simp only [altProd_eq_F9]
  exact Iff.rfl

end Bridges

section BridgesF11

theorem simpIso_iff_F11 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) : SimpIso X Y ↔ F11.SimpIso X Y := Iff.rfl

end BridgesF11

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F9.Glue.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F9.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F9.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F9.Glue.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F9.Glue.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F9.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F9.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F9.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F9.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F9.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F9.Glue.geometricRepresentation_apply_injective cs w

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- Every root has `B(β, β) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F9.Glue.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F9.Glue.simpleRoot_apply_self i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F9.Glue.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F9.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F9.Glue.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F9.Glue.geometricRepresentation_mem_roots cs w hβ

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F9.Glue.simple_injective cs

/-- `orderOf (s_i s_j) = M i j`. -/
theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F9.Glue.orderOf_simple_mul_simple cs i j

theorem orderOf_simple (cs : CoxeterSystem M W) (i : B) : orderOf (cs.simple i) = 2 :=
  F9.Glue.orderOf_simple cs i

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F9.Glue.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F9.Glue.simple_mem_parabolic cs hi

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F9.Glue.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F9.Glue.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F9.Glue.parabolic_le_iff cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F9.Glue.mem_parabolic_iff_exists_wordProd_eq cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F9.Glue.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F9.Glue.nonneg_of_length_lt cs w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F9.Glue.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F9.Glue.conj_eq_of_root_eq cs h

theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_conj_apply cs w i v

theorem rootReflection_bijective (cs : CoxeterSystem M W) :
    (∀ β ∈ positiveRoots cs, ∃! t : W, IsRootReflection cs β t) ∧
      ∀ t : W, cs.IsReflection t → ∃! β : B →₀ ℝ, β ∈ positiveRoots cs ∧ IsRootReflection cs β t :=
  F9.Glue.rootReflection_bijective cs

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F9.Glue.geometricForm_pos cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F9.Glue.coxeterMatrix_ne_zero cs i j

theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F9.Glue.coxeterGraph_isAcyclic cs

theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F9.Glue.exists_bipartition cs

end F8Lemmas

section F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) : v = 0 :=
  F9.lemma0_fix cs (toF9 χ) v hv

/-- Two distinct nodes of one colour have `M i j = 2`. -/
theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F9.Glue.coxeterMatrix_eq_two_of_colour_eq (toF9 χ) hij h

/-- Distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F9.Glue.colour_ne_of_adj (toF9 χ) h

end F9Lemmas

open F1

section SI

variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]

theorem simpIso_symm (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) : SimpIso Y X :=
  F11.simpIso_symm X Y h

theorem simpIso_trans (X : Finset (Finset V)) (Y : Finset (Finset W)) (Z : Finset (Finset U))
    (h₁ : SimpIso X Y) (h₂ : SimpIso Y Z) : SimpIso X Z :=
  F11.simpIso_trans X Y Z h₁ h₂

theorem simpIso_homIso (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) : HomIso X Y :=
  F11.simpIso_homIso X Y h

theorem simpIso_isCM (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) : IsCM X ↔ IsCM Y :=
  F11.simpIso_isCM X Y h

end SI

end Glue

end F16
