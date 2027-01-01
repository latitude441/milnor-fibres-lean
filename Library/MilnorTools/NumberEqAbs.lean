/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Cell
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.Cone
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.Deformation
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.FaceCount
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.Geometry
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.ElementaryCollapse
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.IsCone
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.LinkStar
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Maps
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Pure
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.CharacteristicMap
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Finite
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Map
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import all Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
import all Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.Shellability
import all Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import Mathlib
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.RankOfShelling
public import Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.ShellableHomotopy

@[expose] public section

/-!
# A shellable complex is homotopy equivalent to a wedge of spheres

HAND PROOF. `complexOf K` is the simplicial complex of a finite family `K` of finite sets, on the vertices that occur, and `Realization K` is its geometric realization.
(1) Two empty spaces are homotopy equivalent, and the realization of the family `{∅}` is empty, because a point of the realization has a vertex in its support.
(2) `spanning_count`: in a shelling, a facet is a spanning facet when its restriction set is the whole facet. The two definitions of the restriction set agree, so the two counts of the spanning facets are equal.
(3) `wedge_from_shelling`: restrict a shelling of `K`, of dimension `d ≥ 0`, to the vertices that occur. It is a shelling order in the sense of the library theorem on shellable complexes, and the complex that its facets generate is `complexOf K`. This theorem gives a homotopy equivalence with a wedge of spheres of dimension `d`; the number of the spheres is the top `h`-number,
which is the number of the spanning facets, and by (2) this is the number for the given shelling.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P7C55S

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The abstract simplicial complex of the family `K`, on the vertices that occur in `K`: a nonempty finite set of
vertices is a face when it lies in a member of `K`. (For a complex `K` these are the nonempty members of `K`.) -/
def complexOf {V : Type} [DecidableEq V] (K : Finset (Finset V)) :
    AbstractSimplicialComplex {v // v ∈ K.biUnion id} :=
  ⟨{ faces := {s | s.Nonempty ∧ ∃ σ ∈ K, ∀ v ∈ s, v.1 ∈ σ}
     isRelLowerSet_faces := fun _ ⟨hs, σ, hσ, h⟩ =>
       ⟨hs, fun _ hts ht => ⟨ht, σ, hσ, fun v hv => h v (hts hv)⟩⟩ },
   fun v => by
     obtain ⟨σ, hσ, hv⟩ := Finset.mem_biUnion.mp v.2
     exact ⟨Finset.singleton_nonempty v, σ, hσ, fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hv⟩⟩

/-- The geometric realization of `K` (the empty space when `K` has no vertex). -/
abbrev Realization {V : Type} [DecidableEq V] (K : Finset (Finset V)) : Type :=
  (complexOf K).Realization

/-- The wedge of `k` spheres of dimension `d`, as an object of `TopCat`; in dimension `d < 0` it is the empty space
(the sphere of dimension `-1`). -/
noncomputable def sphereWedgeTop (d : ℤ) (k : ℕ) : TopCat.{0} :=
  if d < 0 then TopCat.of Empty else TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin k) => d.toNat)

/-- The wedge of `k` spheres of dimension `d` as a space. -/
abbrev SphereWedge (d : ℤ) (k : ℕ) : Type := ↥(sphereWedgeTop d k)

end P7C55S

namespace HXP7C55SAux

open Finset F1 F16 F18 P7C55S

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem empty_homotopyEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty X] [IsEmpty Y] : Nonempty (ContinuousMap.HomotopyEquiv X Y) := by
  let f : C(X, Y) := ⟨fun x => isEmptyElim x, continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩
  let g : C(Y, X) := ⟨fun y => isEmptyElim y, continuous_iff_continuousAt.mpr fun y => isEmptyElim y⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · rw [show g.comp f = ContinuousMap.id X from DFunLike.ext _ _ fun x => isEmptyElim x]
  · rw [show f.comp g = ContinuousMap.id Y from DFunLike.ext _ _ fun y => isEmptyElim y]

/-- The realization of the complex with the empty face only is empty. -/
theorem realization_empty {V : Type} [DecidableEq V] : IsEmpty (Realization ({∅} : Finset (Finset V))) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨v, hv⟩, σ, hσ, h⟩ := AbstractSimplicialComplex.support_mem _ x
  rw [Finset.mem_singleton] at hσ
  subst hσ
  exact absurd (h v hv) (Finset.notMem_empty _)

theorem spanning_count {V : Type} [DecidableEq V] {t : ℕ} {C : Fin t → Finset V}
    (hsh : LCTRE.IsShelling C) :
    PaperLib.PreAbstractSimplicialComplex.spanningFacetCount C = LCTRE.Nsph C := by
  rw [PaperLib.PreAbstractSimplicialComplex.spanningFacetCount_def, LCTRE.Nsph]
  apply congrArg Finset.card
  ext i
  rw [PaperLib.PreAbstractSimplicialComplex.mem_spanningFacets_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrest : PreAbstractSimplicialComplex.restrictionSet C i = HXTREAux.restriction C i := by
    ext x
    simp only [PreAbstractSimplicialComplex.restrictionSet, HXTREAux.restriction, Finset.mem_filter,
      ← Finset.coe_erase, Finset.coe_subset]
  rw [PaperLib.PreAbstractSimplicialComplex.IsSpanningFacet, hrest]
  have hleast := HXTREAux.restriction_isLeast hsh i
  constructor
  · rintro h
    rwa [h] at hleast
  · exact fun h => hleast.unique h

/-- A shellable complex of dimension at least zero, through the library theorem
`AbstractSimplicialComplex.IsShellable.exists_realizationHomotopyEquivSphereWedge`. -/
theorem wedge_from_shelling {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (t : ℕ) (C : ℕ → Finset V) (hS : SHL.IsShelling K t C) (hd : 0 ≤ F1.dim K) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization K)
      (SphereWedge (F1.dim K) (LCTRE.Nsph (fun i : Fin t => C i)))) := by
  let _ : DecidableEq ↥(K.biUnion id) := fun a b => LinearOrder.toDecidableEq a b
  let D : Fin t → Finset {v // v ∈ K.biUnion id} := fun i => (C i).subtype (· ∈ K.biUnion id)
  obtain ⟨hSR, hCount⟩ := HXSPHKAux.restr_shelling K t C hS
  have hdim : F1.dim (HXSPHKAux.vrestr K) = F1.dim K := by
    rw [← HXSPHKAux.dim_map (HXSPHKAux.vemb K) (HXSPHKAux.vrestr K), HXSPHKAux.restr_image]
  obtain ⟨_, hcard, _, hsh⟩ := HXLTJAux.tre_hyps (HXSPHKAux.vrestr K) t _ hSR
  have horder : PreAbstractSimplicialComplex.IsShellingOrder (F1.dim K).toNat D := by
    apply PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
    constructor
    · intro i
      have hi := hcard i
      change ((D i).card : ℤ) = F1.dim (HXSPHKAux.vrestr K) + 1 at hi
      rw [hdim] at hi
      omega
    · intro i j hij
      obtain ⟨_, k, hk, hsub, x, hx, he⟩ := hSR.2.2.2 i j (Fin.lt_def.mp hij) j.isLt
      refine ⟨⟨k, hk.trans j.isLt⟩, x, hk, hx, ?_, he⟩
      exact fun v hv => Finset.mem_inter.mpr ⟨hsub hv, (Finset.mem_inter.mp hv).2⟩
  have hfaces : (complexOf K).toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets D := by
    apply PreAbstractSimplicialComplex.ext
    ext s
    change (s.Nonempty ∧ ∃ σ ∈ K, ∀ v ∈ s, v.1 ∈ σ) ↔ s.Nonempty ∧ ∃ i, s ⊆ D i
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨σ, hσ, hs⟩
      obtain ⟨i, hi, hsub⟩ := (hS.2.1 σ).mp hσ
      exact ⟨⟨i, hi⟩, fun v hv => Finset.mem_subtype.mpr (hsub (hs v hv))⟩
    · rintro ⟨i, hi⟩
      exact ⟨C i, (hS.2.1 _).mpr ⟨i, i.isLt, subset_rfl⟩, fun v hv => Finset.mem_subtype.mp (hi hv)⟩
  have hvertices : Nonempty {v // v ∈ K.biUnion id} := by
    have hcard₀ := hS.2.2.1 0 hS.1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (C 0).card by omega)
    exact ⟨⟨v, Finset.mem_biUnion.mpr ⟨C 0, (hS.2.1 _).mpr ⟨0, hS.1, subset_rfl⟩, hv⟩⟩⟩
  have hcount : PaperLib.PreAbstractSimplicialComplex.spanningFacetCount D =
      LCTRE.Nsph (fun i : Fin t => C i) := (spanning_count (C := D) hsh).trans hCount
  have hshell : (complexOf K).IsShellable (F1.dim K).toNat :=
    AbstractSimplicialComplex.isShellable_iff.mpr ⟨t, D, horder, hfaces⟩
  obtain ⟨β, hβ, hwedge⟩ :=
    PaperLib.AbstractSimplicialComplex.IsShellable.exists_realizationHomotopyEquivSphereWedge hshell
  have hβN : β = LCTRE.Nsph (fun i : Fin t => C i) := by
    rw [hfaces, PaperLib.PreAbstractSimplicialComplex.IsShellingOrder.hNumber_top_eq_spanningFacetCount hS.1 horder,
      hcount] at hβ
    exact_mod_cast hβ.symm
  subst hβN
  unfold SphereWedge sphereWedgeTop
  rw [ite_eq_right (not_lt.mpr hd)]
  exact hwedge

end HXP7C55SAux
