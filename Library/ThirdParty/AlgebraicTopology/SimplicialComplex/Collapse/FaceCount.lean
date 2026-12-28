/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import Mathlib.Data.Set.Card

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/FaceCount.lean). -/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*}
  {K L : _root_.PreAbstractSimplicialComplex ι}

namespace ElementaryCollapsesTo

/-- An elementary collapse removes exactly two faces. -/
theorem encard_faces_add_two (h : ElementaryCollapsesTo K L) :
    L.faces.encard + 2 = K.faces.encard := by
  obtain ⟨σ, τ, hfree, hστ, hmem⟩ := h.exists_pair
  have hpair : ({σ, τ} : Set (Finset ι)) ⊆ K.faces := by
    rw [Set.pair_subset_iff]
    exact ⟨hfree.lower_mem, hfree.upper_mem⟩
  have hfaces : L.faces = K.faces \ {σ, τ} := by
    ext ω
    change (ω ∈ L ↔ ω ∈ K ∧ ω ∉ ({σ, τ} : Set (Finset ι)))
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hmem ω
  rw [hfaces]
  calc
    (K.faces \ {σ, τ}).encard + 2 =
        (K.faces \ {σ, τ}).encard + ({σ, τ} : Set (Finset ι)).encard := by
          rw [Set.encard_pair hστ.ne]
    _ = K.faces.encard := Set.encard_sdiff_add_encard_of_subset hpair

/-- An elementary collapse of a finite complex removes exactly two faces. -/
theorem ncard_faces_add_two (h : ElementaryCollapsesTo K L) (hK : K.faces.Finite) :
    Set.ncard L.faces + 2 = Set.ncard K.faces := by
  have hL : L.faces.Finite := hK.subset h.le
  rw [← ENat.natCast_inj]
  simpa only [← hK.cast_ncard_eq, ← hL.cast_ncard_eq, Nat.cast_add, Nat.cast_ofNat] using
    h.encard_faces_add_two

/-- An elementary collapse strictly decreases the number of faces of a finite complex. -/
theorem ncard_faces_lt (h : ElementaryCollapsesTo K L) (hK : K.faces.Finite) :
    Set.ncard L.faces < Set.ncard K.faces := by
  have hcount := h.ncard_faces_add_two hK
  omega

end ElementaryCollapsesTo

end PreAbstractSimplicialComplex
