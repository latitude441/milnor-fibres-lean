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
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.GrpCancelInv
public import Library.ParkingComplex.Step56.Rot
public import Library.MilnorTools.TradeReflEqFpp
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step6.RelChain
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step6.Main
public import Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import Library.ThirdParty.Topology.Homotopy.Extension.Collapse
public import Library.ThirdParty.Topology.Homotopy.Extension.CWComplex
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

@[expose] public section

/-!
# A shellable complex is a wedge of spheres, and its realization in coordinates

HAND PROOF. `wedge_from_shelling`: let `K` be a finite complex of dimension `d ≥ 0` with a shelling.
Then the geometric realization of `K` is homotopy equivalent to a wedge of spheres of dimension `d`,
one for each facet that the shelling adds along its whole boundary. The topological part is the
general theorem on shellable complexes, proved in another library file. The proof here changes the
shelling into the form of that theorem: restrict the vertex set to the vertices of `K`, show that
the ordered facets satisfy the shelling condition there and give all nonempty faces of `K`, and show
that the two counts of the facets with the full boundary agree (`spanning_count`). The number of
spheres is the last entry of the `h`-vector, which is this count.

`realHomeo`: the realization of `K` is homeomorphic to the set of the points `t` with coordinates `≥
0`, support in a face and sum `1`. The coordinate map is continuous and injective, and its image is
this set (`crd_range`); as the realization of a finite complex is compact, it is a homeomorphism. So
the coordinate model is compact (`R_compact`).

The file also defines the reduced homology over a field, the order complex of an interval of a poset
and the poset of the nonempty faces.

FIDELITY. This is a support file. The theorem on shellable complexes is classical; here `K` is a
finite set of finite sets that contains the empty face, and the spheres are counted by the facets of
the given shelling. The file states no numbered result of the folder `MilnorFibres/`.
-/

namespace P3T95H

open F1 F16 F18

open scoped ContinuousMap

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

open Classical in
/-- The order complex of the open interval `(x, y)` of the poset `P` with a new least element and a new greatest element added:
the finite sets of elements strictly between `x` and `y` that are chains (the empty chain included). -/
noncomputable def ordInt (P : Type) [PartialOrder P] [Fintype P] (x y : WithBot (WithTop P)) :
    Finset (Finset (WithBot (WithTop P))) :=
  Finset.univ.filter fun s => IsChain (· ≤ ·) (s : Set (WithBot (WithTop P))) ∧ ∀ z ∈ s, x < z ∧ z < y

/-- The chain space `C~_n(Δ; K)`: coefficients in the field `K` on the `n`-faces. -/
abbrev ChainsK (K : Type*) [Field K] {V : Type*} (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  (faces Δ n) → K

def bdK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ChainsK K Δ m →ₗ[K] ChainsK K Δ n :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → K)).mulVecLin

abbrev homologyK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (bdK K Δ n (n - 1)) ⧸
    (LinearMap.range (bdK K Δ (n + 1) n)).comap (LinearMap.ker (bdK K Δ n (n - 1))).subtype

end P3T95H

namespace HXP3T95HW

open Finset F1 F16 F18 P3T95H

attribute [local instance high] Finset.decidableDforallFinset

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

/-- The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1. -/
def Coord {A : Type} (Δ : Finset (Finset A)) : Set (A → ℝ) :=
  {t | (∀ a, 0 ≤ t a) ∧ ∃ s ∈ Δ, (∀ a, a ∉ s → t a = 0) ∧ ∑ a ∈ s, t a = 1}

end HXP3T95HW

namespace HXP3T95HT

open Finset F1 Topology

open scoped ContinuousMap

variable {V : Type} [DecidableEq V]

/-- The realization in coordinates. -/
abbrev R {V : Type} (K : Finset (Finset V)) : Type := ↥(HXP3T95HW.Coord K)

theorem mem_R_iff {K : Finset (Finset V)} (hK : IsComplex K) (t : V → ℝ) :
    t ∈ HXP3T95HW.Coord K ↔ (∀ a, 0 ≤ t a) ∧ ∃ s ∈ K, (∀ a, t a ≠ 0 ↔ a ∈ s) ∧ ∑ a ∈ s, t a = 1 := by
  constructor
  · rintro ⟨h0, s, hs, hz, h1⟩
    refine ⟨h0, s.filter (fun a => t a ≠ 0), hK.2 s hs _ (Finset.filter_subset _ _), fun a => ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨fun h => ⟨by by_contra h'; exact h (hz a h'), h⟩, fun h => h.2⟩
    · rw [Finset.sum_filter_ne_zero, h1]
  · rintro ⟨h0, s, hs, hz, h1⟩
    exact ⟨h0, s, hs, fun a ha => by by_contra h; exact ha ((hz a).1 h), h1⟩

/-- The coordinates of a point of the library realization, extended by zero. -/
noncomputable def crd (K : Finset (Finset V)) (x : P3T95H.Realization K) : V → ℝ :=
  fun v => if h : v ∈ K.biUnion id then x.val ⟨v, h⟩ else 0

theorem crd_cont (K : Finset (Finset V)) : Continuous (crd K) := by
  refine continuous_pi fun v => ?_
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp only [h, dite_true]
    exact (continuous_apply (⟨v, h⟩ : {v // v ∈ K.biUnion id})).comp
      (AbstractSimplicialComplex.continuous_realization_coe (P3T95H.complexOf K))
  · simp only [h, dite_false]
    exact continuous_const

theorem crd_inj (K : Finset (Finset V)) : Function.Injective (crd K) := by
  intro x y h
  refine Subtype.ext (Finsupp.ext fun v => ?_)
  have := congrFun h v.1
  simpa [crd, v.2] using this

theorem crd_supp (K : Finset (Finset V)) (x : P3T95H.Realization K) (v : V) :
    crd K x v ≠ 0 ↔ ∃ h : v ∈ K.biUnion id, (⟨v, h⟩ : {v // v ∈ K.biUnion id}) ∈ x.val.support := by
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp [h]
  · simp [h]

theorem crd_range {K : Finset (Finset V)} (hK : IsComplex K) : Set.range (crd K) = HXP3T95HW.Coord K := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨-, σ, hσ, h⟩ := AbstractSimplicialComplex.support_mem _ x
    refine ⟨fun a => ?_, σ, hσ, fun a ha => ?_, ?_⟩
    · unfold crd
      split_ifs with ha
      · exact AbstractSimplicialComplex.Realization.nonneg _ x _
      · exact le_rfl
    · by_contra hne
      obtain ⟨h1, h2⟩ := (crd_supp K x a).1 hne
      exact ha (h _ h2)
    · have e1 : ∑ v ∈ σ.subtype (· ∈ K.biUnion id), x.val v = 1 := by
        rw [← AbstractSimplicialComplex.Realization.sum_eq_one _ x]
        exact (Finsupp.sum_of_support_subset x.val (s := σ.subtype (· ∈ K.biUnion id))
          (fun v hv => Finset.mem_subtype.2 (h v hv)) (fun _ r => r) (fun _ _ => rfl)).symm
      have e2 := Finset.sum_subtype_of_mem (s := σ) (p := (· ∈ K.biUnion id)) (crd K x)
        (fun a ha => Finset.mem_biUnion.2 ⟨σ, hσ, ha⟩)
      rw [← e2, ← e1]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [crd, v.2, dite_true]
  · intro ht
    obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hK t).1 ht
    let f : {v // v ∈ K.biUnion id} →₀ ℝ := Finsupp.equivFunOnFinite.symm fun w => t w.1
    have hfs : f.support = s.subtype (· ∈ K.biUnion id) := by
      ext w
      simp [f, hz]
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at h1
    have hface : s.subtype (· ∈ K.biUnion id) ∈ P3T95H.complexOf K := by
      refine ⟨?_, s, hs, fun v hv => Finset.mem_subtype.1 hv⟩
      obtain ⟨a, ha⟩ := hne
      exact ⟨⟨a, Finset.mem_biUnion.2 ⟨s, hs, ha⟩⟩, Finset.mem_subtype.2 ha⟩
    have hf : f ∈ (AbstractSimplicialComplex.standardGeometricComplex (P3T95H.complexOf K)).space := by
      refine AbstractSimplicialComplex.mem_realization_iff.2 ⟨_, hface, ?_⟩
      have e2 := Finset.sum_subtype_of_mem (s := s) (p := (· ∈ K.biUnion id)) t
        (fun a ha => Finset.mem_biUnion.2 ⟨s, hs, ha⟩)
      have e3 : f.sum (fun _ r => r) = 1 := by
        rw [Finsupp.sum, hfs, ← h1, ← e2]
        rfl
      have := (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := s.subtype (· ∈ K.biUnion id)) (x := f)).2
        ⟨fun w => h0 w.1, e3, hfs.le⟩
      convert this using 2
      ext w
      simp
    refine ⟨⟨f, hf⟩, funext fun v => ?_⟩
    unfold crd
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_biUnion.2 ⟨s, hs, (hz v).1 (Ne.symm hne)⟩)

/-- The library realization of a finite complex is the coordinate model. -/
noncomputable def realHomeo {K : Finset (Finset V)} (hK : IsComplex K) : P3T95H.Realization K ≃ₜ R K :=
  ((crd_cont K).isClosedEmbedding (crd_inj K)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (crd_range hK))

theorem R_compact {K : Finset (Finset V)} (hK : IsComplex K) : CompactSpace (R K) :=
  (realHomeo hK).compactSpace

end HXP3T95HT

namespace HXP3T95HC

open Finset F1 HXP3T95HT P3T95H

open scoped ContinuousMap

section Poset

variable {V : Type} [DecidableEq V]

/-- The poset of the nonempty faces. -/
abbrev FP (L : Finset (Finset V)) : Type := {s : Finset V // s ∈ L ∧ s.Nonempty}

noncomputable instance (L : Finset (Finset V)) : Fintype (FP L) :=
  Fintype.subtype (L.filter fun s => s.Nonempty) (by simp)

end Poset

end HXP3T95HC
