/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Basic
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.Main

@[expose] public section

/-!
# Roots and colour classes: the statements that this folder uses

HAND PROOF. Most statements repeat earlier files for the definitions of this folder: positive
definite form, finite set of positive roots, `ℓ(w)` is the number of the positive roots that `w⁻¹`
sends to negative roots, `w₀² = 1`, `w₀` sends all positive roots to negative roots, and the
alternating product of `h` colour classes is `w₀`.

The new statements: `s_j α_i = α_i` for `j ≠ i` of the same colour, as the roots are orthogonal; so
the class product `c_e` sends `α_i` to `-α_i` for `i` of colour `e`. The inverse of an alternating
product `x y x ⋯` of two involutions is the alternating product in the reversed order. A product
over a finite set of commuting elements is the product of a list of these elements.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_eq_F16 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F16.longest cs K := rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

/-- Membership in `Φ⁺`, unfolded. -/
theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

/-- `σ(w) α_i` is a root (by definition of `roots`). -/
theorem apply_simpleRoot_mem_roots (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs := ⟨w, i, rfl⟩

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem order_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF16 χ).order := rfl

end Bridges

section NonRfl

/-- A `Finset.noncommProd` is the `List.prod` of the images of `toList` (`Multiset.noncommProd_coe`). -/
theorem noncommProd_eq_prod_toList {α β : Type*} [Monoid β] (s : Finset α) (f : α → β) (comm) :
    s.noncommProd f comm = (s.toList.map f).prod := by
  have key : ∀ (m : Multiset β) (h : {x | x ∈ m}.Pairwise Commute), m = ↑(s.toList.map f) →
      m.noncommProd h = (s.toList.map f).prod := by
    intro m h e
    subst e
    exact Multiset.noncommProd_coe _ _
  exact key _ _ (by rw [← Finset.coe_toList s]; rfl)

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem hc {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ i j, i ≠ j → χ.colour i = χ.colour j → M i j = 2 :=
  fun _ _ hij h => F9.Glue.coxeterMatrix_eq_two_of_colour_eq (toF9 χ) hij h

/-- Distinct simple roots of one colour are orthogonal: `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F9.Glue.colour_ne_of_adj (toF9 χ) h

theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    χ.prod e * χ.prod e = 1 :=
  F9.Bic.prod_mul_self' cs (toF9 χ) e

theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (toF9 χ) e v

end NonRfl

section NonRflType

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (B2) `c_e` is the product of the class list: `χ.prod e = cs.wordProd (classList χ e)`. -/
theorem prod_eq_wordProd_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    χ.prod e = cs.wordProd (classList χ e) := by
  unfold Bicolouring.prod classList
  exact noncommProd_eq_prod_toList _ _ _

theorem prod_eq_tElt [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    χ.prod e = F19.tElt cs χ.colour e :=
  prod_eq_wordProd_classList χ e

theorem tauC_eq_tau [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    tauC χ e = F19.tau cs χ.colour e := by
  funext a
  unfold tauC F19.tau
  rw [prod_eq_tElt cs χ e]
  rfl

theorem fzDC_eq_fzD [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    fzDC χ = F19.fzD cs χ.colour := by
  funext a b
  unfold fzDC F19.fzD
  rw [tauC_eq_tau cs χ true]
  rfl

open Classical in
theorem coe_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    (↑(aPos cs) : Set (B →₀ ℝ)) = F19.aprRoots cs := by
  let _ : Fintype W := Fintype.ofFinite W
  ext β
  constructor
  · intro h
    have h' : β ∈ aPos cs := h
    unfold aPos at h'
    rcases Finset.mem_union.mp h' with h1 | h2
    · obtain ⟨hi, hnn⟩ := Finset.mem_filter.mp h1
      obtain ⟨⟨w, i⟩, _, rfl⟩ := Finset.mem_image.mp hi
      exact Or.inl ⟨⟨w, i, rfl⟩, hnn⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact Or.inr ⟨i, rfl⟩
  · rintro (⟨⟨w, i, rfl⟩, hnn⟩ | ⟨i, rfl⟩)
    · show _ ∈ aPos cs
      unfold aPos
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (w, i)), hnn⟩)
    · show _ ∈ aPos cs
      unfold aPos
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- (B3) membership form. -/
theorem mem_aprRoots_of_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {β : B →₀ ℝ}
    (h : β ∈ aPos cs) : β ∈ F19.aprRoots cs := by
  rw [← coe_aPos cs]
  exact Finset.mem_coe.2 h

end NonRflType

section Words

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem nodup_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    (classList χ e).Nodup :=
  Finset.nodup_toList _

theorem length_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    (classList χ e).length = (Finset.univ.filter (fun i => χ.colour i = e)).card :=
  Finset.length_toList _

theorem awList_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    awList χ e 0 = [] := rfl

theorem awList_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    awList χ e (k + 1) = classList χ e ++ awList χ (!e) k := rfl

/-- The product of the alternating word: `wordProd (awList χ e k) = c_e c_{!e} c_e ⋯` (`k` factors). -/
theorem wordProd_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    cs.wordProd (awList χ e k) = F9.altProd (χ.prod e) (χ.prod (!e)) k := by
  induction k generalizing e with
  | zero => rw [awList_zero, CoxeterSystem.wordProd_nil]; rfl
  | succ k ih =>
    rw [awList_succ, CoxeterSystem.wordProd_append, ih (!e), Bool.not_not, ← prod_eq_wordProd_classList]
    rfl

end Words

section Restated

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F19.Glue.geometricForm_simpleRoot_self (M := M) i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F19.Glue.geometricRepresentation_simple_apply cs i v

/-- (I) `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F19.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F19.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F19.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F19.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F19.Glue.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F19.Glue.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F8.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ l, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) l ≤ 0 :=
  F8.nonpos_of_length_gt cs w i h

/-- (SP) `σ(s_i)` maps `Φ⁺ \ {α_i}` into `Φ⁺ \ {α_i}`. -/
theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F19.Glue.simple_apply_mem_positiveRoots cs i hβ hne

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F19.Glue.simpleRoot_mem_positiveRoots cs i

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F19.Glue.form_eq_sum (M := M) v x

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F19.Glue.geometricForm_pos cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F19.Glue.coxeterMatrix_ne_zero cs i j

theorem positiveRoots_finite [Finite W] (cs : CoxeterSystem M W) : (positiveRoots cs).Finite :=
  F19.Supp.positiveRoots_finite cs

theorem inversionSet_finite_ncard (cs : CoxeterSystem M W) (w : W) :
    {β | β ∈ positiveRoots cs ∧ ∀ i, CoxeterSystem.geometricRepresentation cs w⁻¹ β i ≤ 0}.Finite ∧
      {β | β ∈ positiveRoots cs ∧ ∀ i, CoxeterSystem.geometricRepresentation cs w⁻¹ β i ≤ 0}.ncard =
        cs.length w :=
  F8.inversionRoots_finite_ncard cs w

theorem longest_inv [Finite W] (cs : CoxeterSystem M W) : (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  F9.Glue.longest_inv cs

theorem longest_roots_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs =
        {β | β ∈ roots cs ∧ ∀ i, β i ≤ 0} ∧
      ∀ i : B, ∃ j : B,
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot j :=
  F9.Glue.longest_roots_univ cs

theorem altProd_order_eq_longest [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    F9.altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
      F9.altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ :=
  F9.lemmaAW_word cs hirr (toF9 χ)

/-- One step of SAMECOL: `σ(s_j) α_i = α_i` for `j ≠ i` of the same colour. -/
theorem simple_apply_simpleRoot_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : j ≠ i) (h : χ.colour j = χ.colour i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot i) = simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij h, mul_zero,
    zero_smul, sub_zero]

/-- PROD-NEG: `σ(c_e) α_i = -α_i` for `i` of colour `e` (`prod_apply`; the other simple roots of colour `e` are
orthogonal to `α_i`). -/
theorem prod_apply_simpleRoot_of_colour_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot i) = -simpleRoot i := by
  rw [prod_apply, Finset.sum_eq_single i]
  · rw [geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro j hj hji
    rw [geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji ((Finset.mem_filter.mp hj).2.trans hi.symm), mul_zero,
      zero_smul]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h

end Restated

section AltProd

/-- The inverse of an alternating product of two involutions: `(x y x ⋯)⁻¹ = ⋯ x y x` (`k` factors), i.e. the
alternating product of `k` factors starting with the LAST factor (`y` for even `k`, `x` for odd `k`). -/
theorem altProd_inv {G : Type*} [Group G] (x y : G) (hx : x * x = 1) (hy : y * y = 1) (k : ℕ) :
    (F9.altProd x y k)⁻¹ = F9.altProd (if Even k then y else x) (if Even k then x else y) k := by
  induction k generalizing x y with
  | zero => exact inv_one
  | succ k ih =>
    show (x * F9.altProd y x k)⁻¹ = _
    rw [mul_inv_rev, ih y x hy hx, inv_eq_of_mul_eq_one_right hx]
    rcases Nat.even_or_odd k with hk | hk
    · have h1 : ¬ Even (k + 1) := fun h => (Nat.even_add_one.mp h) hk
      rw [if_pos hk, if_pos hk, if_neg h1, if_neg h1, F9.Word.altProd_succ_right, if_pos hk]
    · have h0 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      have h1 : Even (k + 1) := Nat.even_add_one.mpr h0
      rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, F9.Word.altProd_succ_right, if_neg h0]

end AltProd

end Glue

end F26
