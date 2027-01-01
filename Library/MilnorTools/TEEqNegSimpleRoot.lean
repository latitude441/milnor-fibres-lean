/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Library.MilnorBase.RootSystem.FormB
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Mathlib.Tactic
public import Library.MilnorTools.TradeReflEqFpp

@[expose] public section

/-!
# Transport of the roots and of the colour products along a bijection of the nodes

HAND PROOF. Let `e : B ≃ B'` be a bijection of the nodes. It gives the linear isomorphism `E` with `E α_i = α_(e i)` (`tE`).
(1) `form_tE`: the canonical form of the renamed Coxeter matrix has the same values, by linearity and by its values on the simple roots.
(2) `rep_simple_tE`, `rep_tE`: so `E` commutes with each simple reflection, and by induction on a word it commutes with each element of `W`.
(3) `mem_roots_tE`, `isNonneg_tE`, `mem_positiveRoots_tE`, `mem_aPos_tE`: so `E` maps the roots onto the roots. It only renames the coefficients, so it keeps the sign. It maps the positive roots, and the positive roots with the negatives of the simple roots, onto the same sets.
(4) `prod_reindexCol`: the product of the simple reflections of one colour is the same element of `W` for the renamed colouring, because the two lists of factors are the same up to the names.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace RELABELAux

open F1 F16 UCore

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Linear

variable {B B' : Type}

/-- N0: the transport `E`. -/
noncomputable def tE (e : B ≃ B') : (B →₀ ℝ) ≃ₗ[ℝ] (B' →₀ ℝ) := Finsupp.domLCongr e

theorem tE_single (e : B ≃ B') (i : B) (r : ℝ) : tE e (Finsupp.single i r) = Finsupp.single (e i) r :=
  Finsupp.domLCongr_single e i r

theorem tE_apply (e : B ≃ B') (v : B →₀ ℝ) (i' : B') : tE e v i' = v (e.symm i') := rfl

theorem tE_simpleRoot (e : B ≃ B') (i : B) : tE e (simpleRoot i) = simpleRoot (e i) := tE_single e i 1

theorem tE_eq_simpleRoot (e : B ≃ B') (a : B →₀ ℝ) (i : B) : tE e a = simpleRoot (e i) ↔ a = simpleRoot i := by
  rw [← tE_simpleRoot]
  exact (tE e).injective.eq_iff

theorem tE_eq_neg_simpleRoot (e : B ≃ B') (a : B →₀ ℝ) (i : B) :
    tE e a = -simpleRoot (e i) ↔ a = -simpleRoot i := by
  rw [← tE_simpleRoot, ← map_neg]
  exact (tE e).injective.eq_iff

theorem ex_tE {e : B ≃ B'} {p q : B → Prop} {p' q' : B' → Prop} (hp : ∀ i, p' (e i) ↔ p i)
    (hq : ∀ i, q' (e i) ↔ q i) : (∃ i', p' i' ∧ q' i') ↔ ∃ i, p i ∧ q i := by
  constructor
  · rintro ⟨i', h1, h2⟩
    refine ⟨e.symm i', (hp _).mp ?_, (hq _).mp ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact h1
    · rw [Equiv.apply_symm_apply]
      exact h2
  · rintro ⟨i, h1, h2⟩
    exact ⟨e i, (hp i).mpr h1, (hq i).mpr h2⟩

/-- N1: the canonical form at a simple root. -/
theorem form_tE (M : CoxeterMatrix B) (e : B ≃ B') (i : B) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm (M.reindex e) (simpleRoot (e i)) (tE e v) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j r =>
    rw [tE_single]
    simp [F16.CoxeterMatrix.geometricForm, simpleRoot, CoxeterMatrix.reindex_apply]

end Linear

section Rep

variable {B B' W : Type} [Group W] {M : CoxeterMatrix B}

/-- N2: the simple reflections. -/
theorem rep_simple_tE (cs : CoxeterSystem M W) (e : B ≃ B') (i : B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation (cs.reindex e) (cs.simple i) (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) := by
  have hs : (cs.reindex e).simple (e i) = cs.simple i := by
    rw [CoxeterSystem.reindex_simple, Equiv.symm_apply_apply]
  have h := F16.Glue.geometricRepresentation_simple_apply (cs.reindex e) (e i) (tE e v)
  rw [hs] at h
  rw [h, F16.Glue.geometricRepresentation_simple_apply cs i v, form_tE]
  simp only [map_sub, map_smul, tE_simpleRoot]

/-- N3: the geometric representation. -/
theorem rep_tE (cs : CoxeterSystem M W) (e : B ≃ B') (u : W) :
    ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs u v) := by
  refine cs.simple_induction_left (p := fun u => ∀ v : B →₀ ℝ,
    F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs u v)) u ?_ ?_
  · intro v
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · intro u0 i ih v
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ih]
    exact rep_simple_tE cs e i _

/-- N4: roots. -/
theorem mem_roots_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ roots (cs.reindex e) ↔ a ∈ roots cs := by
  constructor
  · rintro ⟨u, i', h⟩
    refine ⟨u, e.symm i', (tE e).injective ?_⟩
    rw [← rep_tE, tE_simpleRoot, Equiv.apply_symm_apply]
    exact h
  · rintro ⟨u, i, rfl⟩
    exact ⟨u, e i, by rw [← tE_simpleRoot, rep_tE]⟩

omit [Group W] in
/-- N4: non-negativity. -/
theorem isNonneg_tE (e : B ≃ B') (a : B →₀ ℝ) : IsNonneg (tE e a) ↔ IsNonneg a := by
  constructor
  · intro h i
    have h2 := h (e i)
    rwa [tE_apply, Equiv.symm_apply_apply] at h2
  · intro h i'
    rw [tE_apply]
    exact h _

/-- N4: positive roots. -/
theorem mem_positiveRoots_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ positiveRoots (cs.reindex e) ↔ a ∈ positiveRoots cs := by
  show (tE e a ∈ roots (cs.reindex e) ∧ IsNonneg (tE e a)) ↔ (a ∈ roots cs ∧ IsNonneg a)
  exact and_congr (mem_roots_tE cs e a) (isNonneg_tE e a)

end Rep

section Sys

variable {B B' W : Type} [Fintype B] [Fintype B'] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- N4: the almost positive roots. -/
theorem mem_aPos_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ aPos (cs.reindex e) ↔ a ∈ aPos cs := by
  rw [F44.Bridge.mem_aPos, F44.Bridge.mem_aPos]
  refine or_congr (mem_positiveRoots_tE cs e a) ?_
  constructor
  · rintro ⟨i', h⟩
    exact ⟨e.symm i', (tE_eq_neg_simpleRoot e a _).mp (by rw [Equiv.apply_symm_apply]; exact h)⟩
  · rintro ⟨i, h⟩
    exact ⟨e i, (tE_eq_neg_simpleRoot e a i).mpr h⟩

omit [Fintype B] [Fintype B'] [Finite W] in
theorem col_tE {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') (b : Bool) (i : B) :
    (reindexCol χ e).colour (e i) = b ↔ χ.colour i = b := by
  show χ.colour (e.symm (e i)) = b ↔ χ.colour i = b
  rw [Equiv.symm_apply_apply]

omit [Fintype B] [Fintype B'] [Finite W] in
theorem multiset_noncommProd_congr {α : Type*} [Monoid α] {m1 m2 : Multiset α} (h : m1 = m2)
    (c1 : {x | x ∈ m1}.Pairwise Commute) (c2 : {x | x ∈ m2}.Pairwise Commute) :
    m1.noncommProd c1 = m2.noncommProd c2 := by
  subst h
  rfl

/-- N5: the colour products. -/
theorem prod_reindexCol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (b : Bool) :
    (reindexCol χ e).prod b = χ.prod b := by
  have hS : (Finset.univ.filter fun i' : B' => (reindexCol χ e).colour i' = b) =
      (Finset.univ.filter fun i : B => χ.colour i = b).map e.toEmbedding := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      exact ⟨e.symm i', h, e.apply_symm_apply i'⟩
    · rintro ⟨i, h, rfl⟩
      exact (col_tE χ e b i).mpr h
  unfold Bicolouring.prod Finset.noncommProd
  apply multiset_noncommProd_congr
  rw [hS, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  show (cs.reindex e).simple (e i) = cs.simple i
  rw [CoxeterSystem.reindex_simple, Equiv.symm_apply_apply]

end Sys

end RELABELAux
