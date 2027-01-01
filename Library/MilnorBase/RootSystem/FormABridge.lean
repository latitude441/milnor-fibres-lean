/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormA
public import Library.ParkingComplex.Step7.Main
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.Bridge
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

/-!
# The facts on root systems in a second set of names

HAND PROOF. The definitions of the geometric form, the representation, the roots, the chambers and the parabolic subgroups occur in the library in more than one namespace, with the same text. The first lemmas of this file say that the two versions are equal by definition; for the alternating product and the condition on the word of the longest element this is an induction on the length of the product.
So each theorem on root systems from `Bridge.lean` and `Main.lean` holds for the second version, and the file states it there. The proof is the quotation. The last part has a few short additions. The longest element `w₀` has each simple reflection as a right descent, and `w₀² = 1`. If two nodes have the same colour in a colouring of the nodes in which the simple reflections of one colour commute, then
`(s_i s_j)² = 1`, so `M_ij` divides `2` and is `2`. So their simple roots are orthogonal, and neighbours in the Coxeter graph have different colours.

FIDELITY. This is a support file and it states no printed result.
-/

namespace F9

open Real

section F8Defs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def IsLongest (cs : CoxeterSystem M W) (K : Set B) (u : W) : Prop :=
  u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u

def IsNonpos (v : B →₀ ℝ) : Prop :=
  ∀ i, v i ≤ 0

def negativeRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonpos β}

end F8Defs

section Chambers

variable {B : Type*}

def closedChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) x}

def openChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x}

def wallIndices (M : CoxeterMatrix B) (x : B →₀ ℝ) : Set B :=
  {i | CoxeterMatrix.geometricForm M (simpleRoot i) x = 0}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Chambers

def supportGraph {n : Type*} (N : Matrix n n ℝ) : SimpleGraph n :=
  SimpleGraph.fromRel fun i j => N i j ≠ 0

namespace Glue

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F8 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F8.parabolic cs J := rfl

theorem simpleRoot_eq_F8 (i : B) : simpleRoot i = F8.simpleRoot i := rfl

theorem altProd_eq_F7 {G : Type*} [Monoid G] (x y : G) (k : ℕ) : altProd x y k = F7.altProd x y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [altProd, F7.altProd, ih]

@[simp] theorem altProd_zero {G : Type*} [Monoid G] (x y : G) : altProd x y 0 = 1 := rfl

theorem altProd_succ {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (k + 1) = x * altProd y x k := rfl

def toF7 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F7.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem awWord_iff_F7 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.AWWord ↔ (toF7 χ).AWWord := by
  unfold Bicolouring.AWWord F7.Bicolouring.AWWord
  rw [altProd_eq_F7, altProd_eq_F7]
  exact Iff.rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F8.Bridge.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F8.Bridge.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F8.Bridge.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F8.Bridge.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F8.Bridge.geometricRepresentation_apply_injective cs w

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.Bridge.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- Every root has `B(β, β) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F8.Bridge.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F8.Bridge.simpleRoot_apply_self i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F8.Bridge.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F8.Bridge.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F8.Bridge.geometricRepresentation_mem_roots cs w hβ

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F8.Bridge.simple_injective cs

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F8.Bridge.orderOf_simple_mul_simple cs i j

theorem orderOf_simple (cs : CoxeterSystem M W) (i : B) : orderOf (cs.simple i) = 2 :=
  F2.CoxGeom.CoxeterSystem.orderOf_simple cs i

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F8.Bridge.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F8.Bridge.simple_mem_parabolic cs hi

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F8.Bridge.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F8.Bridge.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F8.Bridge.parabolic_le_iff cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F8.Bridge.mem_parabolic_iff_exists_wordProd_eq cs

theorem existsUnique_isLongest [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    ∃! u : W, IsLongest cs K u :=
  F8.Bridge.existsUnique_isLongest cs K

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β) :=
  F8.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F8.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F8.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F8.nonpos_of_length_gt cs w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F8.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F8.conj_eq_of_root_eq cs h

theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.geometricRepresentation_conj_apply cs w i v

theorem rootReflection_bijective (cs : CoxeterSystem M W) :
    (∀ β ∈ positiveRoots cs, ∃! t : W, IsRootReflection cs β t) ∧
      ∀ t : W, cs.IsReflection t → ∃! β : B →₀ ℝ, β ∈ positiveRoots cs ∧ IsRootReflection cs β t :=
  F8.rootReflection_bijective cs

theorem longest_roots [Finite W] (cs : CoxeterSystem M W) (w₀ : W) (hw₀ : IsLongest cs Set.univ w₀) :
    (fun β => CoxeterSystem.geometricRepresentation cs w₀ β) '' positiveRoots cs = negativeRoots cs ∧
      ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j :=
  F8.longest_roots cs w₀ hw₀

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F8.geometricForm_pos cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F8.coxeterMatrix_ne_zero cs i j

theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F8.coxeterGraph_isAcyclic cs

theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F8.exists_bipartition cs

theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M :=
  F8.exists_mem_closedChamber cs x

theorem eq_of_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F8.eq_of_mem_closedChamber cs hx hwx

theorem fix_iff_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ closedChamber M) (w : W) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (wallIndices M x) :=
  F8.fix_iff_mem_parabolic cs hx w

theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ openChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ openChamber M) : w = 1 :=
  F8.eq_one_of_mem_openChamber cs hx hwx

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F8.exists_isFundamentalWeights cs

theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F8.fixer_fundamentalWeights cs hω T w

theorem longest_openChamber [Finite W] (cs : CoxeterSystem M W) (w₀ : W)
    (hw₀ : IsLongest cs Set.univ w₀) :
    (fun x => CoxeterSystem.geometricRepresentation cs w₀ x) '' openChamber M =
      {y | -y ∈ openChamber M} :=
  F8.longest_openChamber cs w₀ hw₀

theorem perronFrobenius_symm {n : Type*} [Fintype n] [Nonempty n] (N : Matrix n n ℝ)
    (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j) (hirr : (supportGraph N).Connected) :
    ∃ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
      (∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ) ∧
      ∀ u : n → ℝ, N.mulVec u = μ • u → ∃ c : ℝ, u = c • v :=
  F8.perronFrobenius_symm N hsymm hnn hirr

end F8Lemmas

section F7Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
      cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
      longest cs Set.univ * longest cs Set.univ = 1 ∧
      (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
      (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ) :=
  F7.longest_univ_spec cs

theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) :=
  F7.opp_univ_spec cs

theorem cc_of_awWord [Fintype B] [Nonempty B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hAW : χ.AWWord) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F7.cc_of_awWord cs (toF7 χ) ((awWord_iff_F7 χ).1 hAW)

end F7Lemmas

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem isLongest_longest [Finite W] (cs : CoxeterSystem M W) :
    IsLongest cs Set.univ (longest cs Set.univ) := by
  unfold IsLongest
  refine ⟨?_, fun s _ => ?_⟩
  · rw [parabolic_univ cs]
    exact Subgroup.mem_top _
  · have h := (longest_univ_spec cs).1 (cs.simple s)
    rw [cs.length_simple] at h
    omega

/-- `w₀² = 1`. -/
theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) :
    longest cs Set.univ * longest cs Set.univ = 1 :=
  (longest_univ_spec cs).2.2.1

/-- `w₀⁻¹ = w₀`. -/
theorem longest_inv [Finite W] (cs : CoxeterSystem M W) :
    (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  inv_eq_of_mul_eq_one_right (longest_mul_self cs)

theorem longest_roots_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs =
        negativeRoots cs ∧
      ∀ i : B, ∃ j : B,
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot j :=
  longest_roots cs _ (isLongest_longest cs)

theorem longest_openChamber_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun x => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) x) '' openChamber M =
      {y | -y ∈ openChamber M} :=
  longest_openChamber cs _ (isLongest_longest cs)

/-- Two distinct nodes of one colour have `M i j = 2` (their simple reflections commute). -/
theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [(χ.comm i j h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd : M i j ∣ 2 := by
    rw [← orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact absurd h1 (M.off_diagonal i j hij)
  · exact h1

/-- Distinct simple roots of one colour are orthogonal: `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, coxeterMatrix_eq_two_of_colour_eq χ hij h]
  simp [Real.cos_pi_div_two]

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j := by
  intro hc
  have hij : i ≠ j := (coxeterGraph M).ne_of_adj h
  have h2 := coxeterMatrix_eq_two_of_colour_eq χ hij hc
  rcases (SimpleGraph.fromRel_adj _ i j).mp h with ⟨-, h' | h'⟩
  · exact h' h2
  · exact h' (by rw [M.symmetric]; exact h2)

end New

end Glue

end F9
