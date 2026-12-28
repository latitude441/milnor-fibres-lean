/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Excision
public import Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Excision.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti Topology

universe u

namespace TopPair

variable (k : Type u) [Ring k] (P : TopPair.{u})

/-- The **connecting morphism** `Hₙ(X, A) ⟶ Hₘ(A)` of the long exact sequence of a pair in cubical
homology, for `m + 1 = n`. -/
def cubicalHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (P.cubicalChainComplex k).homology n ⟶
      ((normalizedCubicalChainComplex k).obj P.snd).homology m :=
  (shortExact_cubicalChainComplexShortComplex k P).δ n m h

/-- The map to relative homology followed by the connecting morphism is zero. -/
@[reassoc (attr := simp)]
theorem comp_cubicalHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map)) n ≫
      P.cubicalHomologyδ k n m h = 0 :=
  (shortExact_cubicalChainComplexShortComplex k P).comp_δ n m h

/-- Exactness at the relative cubical homology. -/
theorem cubicalHomology_exact_relative (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map)) n)
      (P.cubicalHomologyδ k n m h)
      (P.comp_cubicalHomologyδ k n m h)).Exact :=
  (shortExact_cubicalChainComplexShortComplex k P).homology_exact₃ n m h

/-- **The connecting morphisms of cubical and singular homology correspond** under the comparison
isomorphisms. -/
theorem singularCubicalHomologyIso_hom_cubicalHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (singularCubicalHomologyIso k P n).hom ≫ P.cubicalHomologyδ k n m h =
      (P.shortExact_singularChainComplexShortComplex (ModuleCat.of k k)).δ n m h ≫
        (TauCeti.singularCubicalHomologyIso k P.snd m).hom := by
  rw [singularCubicalHomologyIso_hom, TauCeti.singularCubicalHomologyIso_hom,
    ← singularToCubicalShortComplex_τ₁, ← singularToCubicalShortComplex_τ₃]
  exact (HomologicalComplex.HomologySequence.δ_naturality (singularToCubicalShortComplex k P)
    (P.shortExact_singularChainComplexShortComplex _)
    (shortExact_cubicalChainComplexShortComplex k P) n m h).symm

/-- **Relative cubical classes lift to chains with a prescribed boundary.** Let `c` be a class of
`Hₘ₊₁(X, A)` and `z` an `m`-cycle of `A` representing the image of `c` under the connecting
morphism. Then some normalized cubical `(m + 1)`-chain `s` of `X` has boundary exactly the image
of `z` in `X`, and is a relative cycle representing `c`.
Applied to a compact manifold `M` with boundary, `c = [M, ∂M]` and a fundamental cycle `z` of
`∂M`, this produces a fundamental chain of `M` relative to its boundary whose boundary is `z`. -/
theorem exists_boundary_eq_of_cubicalHomologyδ_eq (m : ℕ)
    (c : (P.cubicalChainComplex k).homology (m + 1))
    (z : ((normalizedCubicalChainComplex k).obj P.snd).cycles m)
    (hz : (P.cubicalHomologyδ k (m + 1) m).hom c =
      (((normalizedCubicalChainComplex k).obj P.snd).homologyπ m).hom z) :
    ∃ (s : NormalizedCubicalChain P.fst k (m + 1)) (r : (P.cubicalChainComplex k).cycles (m + 1)),
      NormalizedCubicalChain.boundary P.fst k m s =
          NormalizedCubicalChain.map k P.map.hom m
            ((((normalizedCubicalChainComplex k).obj P.snd).iCycles m).hom z) ∧
        ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f (m + 1)).hom s =
          ((P.cubicalChainComplex k).iCycles (m + 1)).hom r ∧
        ((P.cubicalChainComplex k).homologyπ (m + 1)).hom r = c := by
  obtain ⟨s, r, hs, hr, rfl⟩ :=
    (shortExact_cubicalChainComplexShortComplex k P).moduleCat_exists_d_eq_of_δ_eq (m + 1) m
      rfl c z hz
  refine ⟨normalizedCubicalChainComplexXEquiv P.fst (m + 1) s, r, ?_, ?_, rfl⟩
  · rw [← normalizedCubicalChainComplexXEquiv_d_apply, normalizedCubicalChainComplexXEquiv_apply]
    exact hs.trans (normalizedCubicalChainComplex_map_f_apply P.map m _)
  · rw [normalizedCubicalChainComplexXEquiv_apply]
    exact hr

variable {k P} in
/-- **The connecting morphism on a representative.** If a chain `s` of `X` represents a relative
class `μ` of `Hₙ₊₁(X, A)`, and `w` is an `n`-cycle of `A` whose image in `X` is the boundary of
`s`, then the connecting morphism sends `μ` to the class of `w`. -/
theorem IsCubicalRepresentative.cubicalHomologyδ_eq {n : ℕ}
    {s : NormalizedCubicalChain P.fst k (n + 1)} {μ : (P.cubicalChainComplex k).homology (n + 1)}
    (hs : P.IsCubicalRepresentative k s μ)
    (w : ((normalizedCubicalChainComplex k).obj P.snd).cycles n)
    (hw : NormalizedCubicalChain.map k P.map.hom n
        ((((normalizedCubicalChainComplex k).obj P.snd).iCycles n).hom w) =
      NormalizedCubicalChain.boundary P.fst k n s) :
    (P.cubicalHomologyδ k (n + 1) n).hom μ =
      (((normalizedCubicalChainComplex k).obj P.snd).homologyπ n).hom w := by
  obtain ⟨r, hr, rfl⟩ := (isCubicalRepresentative_iff _ _).1 hs
  exact (shortExact_cubicalChainComplexShortComplex k P).moduleCat_δ_homologyπ (n + 1) n rfl r
    ((normalizedCubicalChainComplexXEquiv P.fst (n + 1)).symm s) hr w
    ((normalizedCubicalChainComplex_map_f_apply P.map n _).trans
      (hw.trans (normalizedCubicalChainComplex_obj_d_apply P.fst n s).symm))

variable {P} in
/-- **The connecting morphism of a relative cube is its boundary.** For a singular cube `c` of `X`
sending the boundary of the cube into `A`, the connecting morphism `Hₘ₊₁(X, A) ⟶ Hₘ(A)` sends the
class of `c` to the class of its boundary, read in `A`. -/
theorem cubicalHomologyδ_homologyπ_cubicalCycleOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    (P.cubicalHomologyδ k (m + 1) m).hom
        (((P.cubicalChainComplex k).homologyπ (m + 1)).hom (cubicalCycleOfCube k c hc)) =
      (((normalizedCubicalChainComplex k).obj P.snd).homologyπ m).hom
        (cubicalBoundaryCycleOfCube k c hc) :=
  IsCubicalRepresentative.cubicalHomologyδ_eq (s := NormalizedCubicalChain.ofCube P.fst k c)
    ((isCubicalRepresentative_iff _ _).2 ⟨cubicalCycleOfCube k c hc, by
      rw [iCycles_cubicalCycleOfCube, cubicalChainOfCube_def,
        normalizedCubicalChainComplexXEquiv_symm_apply], rfl⟩) _
    (by rw [iCycles_cubicalBoundaryCycleOfCube, map_cubicalBoundaryChainOfCube])

/-- If the ambient space of a pair is contractible, the connecting morphism `Hₙ(X, A) ⟶ Hₘ(A)` of
cubical homology, `m + 1 = n`, is an isomorphism for `m ≠ 0`: its neighbours `Hₙ(X)` and `Hₘ(X)` in
the long exact sequence vanish. -/
theorem isIso_cubicalHomologyδ_of_contractibleSpace_of_ne_zero [ContractibleSpace P.fst]
    {n m : ℕ} (h : m + 1 = n) (hm : m ≠ 0) : IsIso (P.cubicalHomologyδ k n m h) := by
  have hX (n : ℕ) (hn : n ≠ 0) :
      IsZero (((normalizedCubicalChainComplex k).obj P.fst).homology n) :=
    (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) P.fst hn).of_iso
      (TauCeti.singularCubicalHomologyIso k P.fst n).symm
  exact (shortExact_cubicalChainComplexShortComplex k P).isIso_δ n m h (hX n (by lia)) (hX m hm)

/-- If the ambient space of a pair is contractible, the connecting morphism
`Hₘ₊₂(X, A) ⟶ Hₘ₊₁(A)` of cubical homology is an isomorphism. -/
instance isIso_cubicalHomologyδ_of_contractibleSpace [ContractibleSpace P.fst] (m : ℕ) :
    IsIso (P.cubicalHomologyδ k (m + 2) (m + 1)) :=
  isIso_cubicalHomologyδ_of_contractibleSpace_of_ne_zero k P rfl m.succ_ne_zero

variable {k}

end TopPair
