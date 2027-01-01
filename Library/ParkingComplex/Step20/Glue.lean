/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step16.MainOpt
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step9.Bic
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

/-!
# Roots, the Coxeter element and diagram automorphisms: the statements that this folder uses

HAND PROOF. Most statements repeat, for the definitions of this folder, statements of other files:
the Gram matrix, the formula for `s_i v`, the signs of roots and lengths, the action of the longest
element `w₀` on the simple roots, the fundamental weights and their stabilizers, and the relation
between the parity of `h` and the colours of `i` and `i'`.

The new statements: `x_a = y` exactly when `y - c y = a`, because `1 - c` is injective. A
permutation `θ` of the simple roots acts on the space by permuting the coordinates. The word made of
all letters of one colour has the product `c_e`, so by induction the alternating word of `k` colour
classes has the product `c_e c_(-e) c_e ⋯` with `k` factors. For an irreducible group and `k = h`
this product is `w₀` for both choices of the first colour (`wordProd_awList_order`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F20

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF16 {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F16.Glue.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F16.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F16.Glue.geometricForm_simpleRoot_self (M := M) i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F16.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F16.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F16.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F16.Glue.geometricRepresentation_apply_injective cs w

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F16.Glue.simpleRoot_apply_self i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F16.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F16.Glue.root_ne_zero cs hβ

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F9.Glue.root_nonneg_or_nonpos cs

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F16.Glue.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ l, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) l ≤ 0 :=
  F9.Glue.nonpos_of_length_gt cs w i h

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F16.Glue.conj_eq_of_root_eq cs h

/-- `w₀⁻¹ = w₀`. -/
theorem longest_inv [Finite W] (cs : CoxeterSystem M W) :
    (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  F9.Glue.longest_inv cs

theorem longest_roots_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs =
        {β | β ∈ roots cs ∧ ∀ i, β i ≤ 0} ∧
      ∀ i : B, ∃ j : B,
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot j :=
  F9.Glue.longest_roots_univ cs

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F9.Glue.exists_isFundamentalWeights cs

theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F9.Glue.fixer_fundamentalWeights cs hω T w

end F8Lemmas

section F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) :=
  F9.longest_simpleRoot cs i

theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j :=
  F9.opp_univ_involutive cs

theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F9.lemmaCC cs hirr (F16.Glue.toF9 (toF16 χ))

theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    F9.altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
      F9.altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ :=
  F9.lemmaAW_word cs hirr (F16.Glue.toF9 (toF16 χ))

/-- Distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF16 χ) hij h

theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 (toF16 χ)) b v

/-- A class product is an involution: `c_b c_b = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' cs (F16.Glue.toF9 (toF16 χ)) b

end F9Lemmas

section F16Lemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i :=
  F16.mem_aPos cs a

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  F16.one_sub_cox_bijective cs (toF16 χ)

/-- `x_a - c x_a = a`. -/
theorem xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (one_sub_cox_bijective cs χ).2 a

/-- `x_a = y` iff `y - c y = a` (`1 - σ(c)` is injective). -/
theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a := by
  constructor
  · rintro rfl
    exact xv_sub cs χ a
  · intro h
    apply (one_sub_cox_bijective cs χ).1.1
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [xv_sub cs χ a, h]

end F16Lemmas

section NewLemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `θ α_i = α_{θ i}`. -/
theorem thetaV_simpleRoot (θ : Equiv.Perm B) (i : B) : thetaV θ (simpleRoot i) = simpleRoot (θ i) := by
  unfold thetaV simpleRoot
  exact Finsupp.domLCongr_single θ i 1

/-- `(θ v) (θ i) = v i`. -/
theorem thetaV_apply (θ : Equiv.Perm B) (v : B →₀ ℝ) (i : B) : thetaV θ v (θ i) = v i := by
  unfold thetaV
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]

/-- The word `classList χ e` is a word for the class product: `wordProd (classList χ e) = c_e`. -/
theorem wordProd_classList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    cs.wordProd (classList χ e) = χ.prod e := by
  have key : ∀ (X : Multiset W) (l : List W) (hX : X = (l : Multiset W))
      (comm : {x | x ∈ X}.Pairwise Commute), X.noncommProd comm = l.prod := by
    intro X l hX comm
    subst hX
    exact Multiset.noncommProd_coe l comm
  unfold classList Bicolouring.prod Finset.noncommProd
  exact (key _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _).symm

/-- The alternating colour-class word of `k` factors starting with the colour `e` is a word for the
alternating product `c_e c_{!e} c_e ⋯` (`k` factors). -/
theorem wordProd_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    cs.wordProd (awList χ e k) = F9.altProd (χ.prod e) (χ.prod (!e)) k := by
  induction k generalizing e with
  | zero =>
    simp only [awList, CoxeterSystem.wordProd_nil]
    rfl
  | succ k ih =>
    simp only [awList, CoxeterSystem.wordProd_append, wordProd_classList, ih, F9.Glue.altProd_succ,
      Bool.not_not]

/-- AW-WORD in word form: for irreducible finite `W`, each alternating colour-class word of `h` factors is a
word for `w₀`. -/
theorem wordProd_awList_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) : cs.wordProd (awList χ e χ.order) = longest cs Set.univ := by
  rw [wordProd_awList]
  cases e
  · exact (lemmaAW_word cs hirr χ).2
  · exact (lemmaAW_word cs hirr χ).1

end NewLemmas

end Glue

end F20
