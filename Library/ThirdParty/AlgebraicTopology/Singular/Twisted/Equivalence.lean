/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Functoriality

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Twisted/Equivalence.lean). -/

public section

noncomputable section

open CategoryTheory

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {P Q : TopPair.{v}}
  (L : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- A map of pairs whose two components are homotopy equivalences induces a quasi-isomorphism of
relative singular chains with local coefficients. No compatibility of the inverses is needed. -/
theorem quasiIso_relativeTwistedChainComplexMap (f : P ⟶ Q)
    (e : ContinuousMap.HomotopyEquiv P.fst Q.fst)
    (eSub : ContinuousMap.HomotopyEquiv P.snd Q.snd)
    (he : e.toFun = (TopPair.Hom.fst f).hom)
    (heSub : eSub.toFun = (TopPair.Hom.snd f).hom) :
    QuasiIso (TopPair.twistedChainComplexMap f L) := by
  have hAmbient : QuasiIso (LocalCoefficientSystem.twistedChainComplexMap
      (TopPair.Hom.fst f) L) := by
    have h := e.quasiIso_twistedChainComplexMap L
    rw [he, TopCat.ofHom_hom] at h
    exact h
  have hSubspace : QuasiIso (LocalCoefficientSystem.twistedChainComplexMap
      (TopPair.Hom.snd f) (Q.subspaceSystem L)) := by
    have h := eSub.quasiIso_twistedChainComplexMap (Q.subspaceSystem L)
    rw [heSub, TopCat.ofHom_hom] at h
    exact h
  exact TopPair.quasiIso_twistedChainComplexMap_of_quasiIso f L

/-- A map of pairs whose components are homotopy equivalences induces isomorphisms on relative
singular homology with local coefficients in every degree, including degree zero. -/
theorem isIso_relativeTwistedHomologyMap (f : P ⟶ Q)
    (e : ContinuousMap.HomotopyEquiv P.fst Q.fst)
    (eSub : ContinuousMap.HomotopyEquiv P.snd Q.snd)
    (he : e.toFun = (TopPair.Hom.fst f).hom)
    (heSub : eSub.toFun = (TopPair.Hom.snd f).hom) (n : ℕ) :
    IsIso (TopPair.twistedHomologyMap f L n) := by
  have := L.quasiIso_relativeTwistedChainComplexMap f e eSub he heSub
  infer_instance

/-- A homotopy inverse of a map of pairs makes its induced relative twisted homology map an
isomorphism, with the source system pulled back along its ambient component. -/
theorem isIso_relativeTwistedHomologyMap_of_homotopyInverse (f : P ⟶ Q) (g : Q ⟶ P)
    (H : TopPair.Homotopic (f ≫ g) (𝟙 P))
    (K : TopPair.Homotopic (g ≫ f) (𝟙 Q)) (n : ℕ) :
    IsIso (TopPair.twistedHomologyMap f L n) := by
  let e : ContinuousMap.HomotopyEquiv P.fst Q.fst :=
    { toFun := (TopPair.Hom.fst f).hom
      invFun := (TopPair.Hom.fst g).hom
      left_inv := ⟨H.some.fst⟩
      right_inv := ⟨K.some.fst⟩ }
  let eSub : ContinuousMap.HomotopyEquiv P.snd Q.snd :=
    { toFun := (TopPair.Hom.snd f).hom
      invFun := (TopPair.Hom.snd g).hom
      left_inv := ⟨H.some.snd⟩
      right_inv := ⟨K.some.snd⟩ }
  exact L.isIso_relativeTwistedHomologyMap f e eSub rfl rfl n

/-- An isomorphism of pairs induces isomorphisms on relative singular homology with local
coefficients, with the source system pulled back along its ambient component. -/
instance isIso_relativeTwistedHomologyMap_of_isIso (f : P ⟶ Q) [IsIso f] (n : ℕ) :
    IsIso (TopPair.twistedHomologyMap f L n) :=
  L.isIso_relativeTwistedHomologyMap_of_homotopyInverse f (inv f)
    ⟨IsIso.hom_inv_id f ▸ TopPair.Homotopy.refl _⟩ ⟨IsIso.inv_hom_id f ▸ TopPair.Homotopy.refl _⟩ n

end TauCeti.LocalCoefficientSystem
