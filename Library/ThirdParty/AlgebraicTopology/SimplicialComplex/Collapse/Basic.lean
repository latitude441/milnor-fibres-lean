/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.ElementaryCollapse
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/Basic.lean). -/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- The one-vertex complex at `v`.  Its unique face is `{v}`. -/
def point (v : ι) : _root_.PreAbstractSimplicialComplex ι where
  faces := {{v}}
  isRelLowerSet_faces := by
    rintro σ rfl
    refine ⟨Finset.singleton_nonempty v, fun τ hτσ hτ => ?_⟩
    obtain ⟨w, hw⟩ := hτ
    have hwv : w = v := Finset.mem_singleton.mp (hτσ hw)
    subst w
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hw, fun w hw =>
      Finset.mem_singleton.mp (hτσ hw)⟩

@[simp]
theorem mem_point {v : ι} {σ : Finset ι} : σ ∈ point v ↔ σ = {v} := Iff.rfl

/-- A singleton is a face of `point v` exactly when it is the singleton at `v`. -/
theorem singleton_mem_point {v w : ι} : {w} ∈ point v ↔ w = v := by
  rw [mem_point, Finset.singleton_inj]

/-- The one-vertex complex at `v` is a subcomplex of `K` exactly when `{v}` is a face of `K`. -/
theorem point_le_iff {v : ι} {K : _root_.PreAbstractSimplicialComplex ι} :
    point v ≤ K ↔ ({v} : Finset ι) ∈ K :=
  Set.singleton_subset_iff

/-- The one-vertex complex at `v` is nonempty. -/
theorem point_ne_bot (v : ι) : point v ≠ ⊥ := by
  intro h
  have : ({v} : Finset ι) ∈ (⊥ : _root_.PreAbstractSimplicialComplex ι) :=
    h ▸ (mem_point.mpr rfl : ({v} : Finset ι) ∈ point v)
  exact this.elim

/-- Two one-vertex complexes are equal exactly when their vertices are equal. -/
@[simp]
theorem point_inj {v w : ι} : point v = point w ↔ v = w := by
  constructor
  · intro h
    have : ({v} : Finset ι) ∈ point w := h ▸ (mem_point.mpr rfl : ({v} : Finset ι) ∈ point v)
    exact singleton_mem_point.mp this
  · exact fun h => h ▸ rfl

/-- The abstract simplex spanned by a single vertex is the one-vertex complex at that vertex. -/
@[simp]
theorem simplex_singleton (v : ι) : simplex {v} = point v := by
  refine SetLike.ext fun σ => ?_
  rw [mem_simplex, mem_point, Finset.subset_singleton_iff]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · exact absurd rfl hne.ne_empty
    · rfl
  · rintro rfl
    exact ⟨Finset.singleton_nonempty v, Or.inr rfl⟩

/-- `K` collapses to `L` when a finite, possibly empty, sequence of elementary collapses takes
`K` to `L`. -/
def CollapsesTo (K L : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  Relation.ReflTransGen ElementaryCollapsesTo K L

namespace CollapsesTo

variable {K L P : _root_.PreAbstractSimplicialComplex ι}

/-- Every complex collapses to itself by the empty sequence. -/
@[refl]
theorem refl (K : _root_.PreAbstractSimplicialComplex ι) : CollapsesTo K K :=
  Relation.ReflTransGen.refl

/-- An elementary collapse is a collapse of length one. -/
theorem single (h : ElementaryCollapsesTo K L) : CollapsesTo K L :=
  Relation.ReflTransGen.single h

/-- Collapse is transitive by concatenating finite collapse sequences. -/
@[trans]
theorem trans (hKL : CollapsesTo K L) (hLP : CollapsesTo L P) : CollapsesTo K P :=
  Relation.ReflTransGen.trans hKL hLP

/-- Prepending an elementary collapse to a collapse sequence gives a collapse. -/
theorem head (hKL : ElementaryCollapsesTo K L) (hLP : CollapsesTo L P) : CollapsesTo K P :=
  Relation.ReflTransGen.head hKL hLP

/-- Prove a property of collapse sequences by treating the empty sequence, a single
elementary collapse, and concatenation. -/
@[elab_as_elim]
theorem trans_induction_on
    {motive : ∀ {K L : _root_.PreAbstractSimplicialComplex ι}, CollapsesTo K L → Prop}
    (h : CollapsesTo K L) (refl : ∀ K, motive (CollapsesTo.refl K))
    (single : ∀ {K L} (h : ElementaryCollapsesTo K L), motive (CollapsesTo.single h))
    (trans : ∀ {K L P} (hKL : CollapsesTo K L) (hLP : CollapsesTo L P),
      motive hKL → motive hLP → motive (hKL.trans hLP)) : motive h :=
  Relation.ReflTransGen.trans_induction_on h refl single trans

/-- The endpoint of a collapse is a subcomplex of its starting complex. -/
theorem le (h : CollapsesTo K L) : L ≤ K := by
  induction h with
  | refl => exact le_rfl
  | tail _ hLP ih => exact hLP.le.trans ih

end CollapsesTo

/-- A simplicial complex is collapsible when it collapses to a one-vertex complex. -/
def Collapsible (K : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  ∃ v : ι, CollapsesTo K (point v)

/-- A complex is collapsible exactly when it admits a collapse sequence to some one-vertex
complex. -/
theorem collapsible_iff {K : _root_.PreAbstractSimplicialComplex ι} :
    Collapsible K ↔ ∃ v : ι, CollapsesTo K (point v) :=
  (Iff.rfl)

end PreAbstractSimplicialComplex
