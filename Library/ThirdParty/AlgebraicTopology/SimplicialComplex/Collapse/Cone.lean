/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.FaceCount
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.IsCone
public import Mathlib.Data.Fintype.Powerset
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ENat.Lattice
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Maps
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.LinkStar
public import Mathlib.Order.Preorder.Finite

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/Cone.lean). -/

public section

namespace PreAbstractSimplicialComplex

section IsCone

variable {ι : Type*} [DecidableEq ι] {K : _root_.PreAbstractSimplicialComplex ι}
  {v : ι} {σ : Finset ι}

/-- In a cone, a face `σ` missing the apex and maximal with that property is a free face, with
`insert v σ` as its unique proper coface.
Maximality is used twice: a coface of `σ` missing the apex is `σ` itself, and a coface `ω`
containing the apex has `ω.erase v` a coface of `σ` missing the apex, hence equal to `σ`. -/
private theorem IsCone.isFreePair (h : IsCone K v)
    (hmax : Maximal (fun τ : Finset ι => τ ∈ K ∧ v ∉ τ) σ) :
    IsFreePair K σ (insert v σ) where
  lower_mem := hmax.prop.1
  upper_mem := h.insert_mem hmax.prop.1
  lower_ssubset_upper := Finset.ssubset_insert hmax.prop.2
  eq_lower_or_eq_upper ω hω hσω := by
    by_cases hvω : v ∈ ω
    · refine Or.inr ?_
      have hsub : σ ⊆ ω.erase v := Finset.subset_erase.mpr ⟨hσω, hmax.prop.2⟩
      have hmem : ω.erase v ∈ K :=
        (K.isRelLowerSet_faces hω).2 (Finset.erase_subset _ _)
          (((K.isRelLowerSet_faces hmax.prop.1).1).mono hsub)
      rw [← hmax.eq_of_ge ⟨hmem, Finset.notMem_erase _ _⟩ hsub, Finset.insert_erase hvω]
    · exact Or.inl (hmax.eq_of_ge ⟨hω, hvω⟩ hσω)

/-- A cone with apex `v` that is not the one-vertex complex at `v` has a face missing `v`. -/
theorem IsCone.exists_notMem_of_ne_point (h : IsCone K v) (hne : K ≠ point v) :
    ∃ σ ∈ K, v ∉ σ := by
  by_contra hcon
  have hall : ∀ ⦃τ : Finset ι⦄, τ ∈ K → v ∈ τ := fun τ hτ =>
    not_not.mp fun hv => hcon ⟨τ, hτ, hv⟩
  refine hne (le_antisymm (fun σ hσ => ?_) (point_le_iff.mpr h.apex_mem))
  refine mem_point.mpr (Finset.eq_singleton_iff_unique_mem.mpr ⟨hall hσ, fun w hw => ?_⟩)
  have hwK : ({w} : Finset ι) ∈ K := singleton_mem_of_mem hσ hw
  exact (Finset.mem_singleton.mp (hall hwK)).symm

/-- The collapse of a finite cone to its apex, by induction on a bound for the face count: each
elementary collapse removes a maximal apex-free face together with its unique coface, and leaves
a cone with the same apex. -/
private theorem collapsesTo_point_aux (v : ι) :
    ∀ (n : ℕ) (K : _root_.PreAbstractSimplicialComplex ι), K.faces.Finite →
      K.faces.ncard ≤ n → IsCone K v → CollapsesTo K (point v) := by
  intro n
  induction n with
  | zero =>
    intro K hfin hcard h
    have hempty : K.faces = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    have hmem : ({v} : Finset ι) ∈ K.faces := h.apex_mem
    rw [hempty] at hmem
    exact absurd hmem (Set.notMem_empty _)
  | succ n ih =>
    intro K hfin hcard h
    rcases eq_or_ne K (point v) with rfl | hne
    · exact CollapsesTo.refl _
    obtain ⟨σ₀, hσ₀, hv₀⟩ := h.exists_notMem_of_ne_point hne
    obtain ⟨σ, hmax⟩ := (hfin.sep (v ∉ ·)).exists_maximal ⟨σ₀, hσ₀, hv₀⟩
    have hcollapse : ElementaryCollapsesTo K (deletion K σ) :=
      ElementaryCollapsesTo.of_isFreePair (h.isFreePair hmax) rfl
    have hlt := hcollapse.ncard_faces_lt hfin
    exact CollapsesTo.head hcollapse
      (ih _ (hfin.subset deletion_le) (by omega)
        (isCone_deletion h (K.isRelLowerSet_faces hmax.prop.1).1 hmax.prop.2))

/-- **A finite cone collapses to its apex** (Rourke--Sanderson, *Introduction to
Piecewise-Linear Topology*, Chapter 3). -/
theorem IsCone.collapsesTo_point (h : IsCone K v) (hfin : K.faces.Finite) :
    CollapsesTo K (point v) :=
  collapsesTo_point_aux v _ K hfin le_rfl h

end IsCone

section Simplex

variable {ι : Type*} {v : ι} {V : Finset ι}

/-- An abstract simplex collapses to any of its vertices. -/
theorem collapsesTo_point_simplex (hv : v ∈ V) : CollapsesTo (simplex V) (point v) := by
  classical
  exact (isCone_simplex hv).collapsesTo_point (finite_faces_simplex V)

end Simplex

end PreAbstractSimplicialComplex
