/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Basic
public import Library.ParkingComplex.Tool120.Main
public import Library.ParkingComplex.Tool121.Main
public import Library.ParkingComplex.Tool122.Main
public import Library.ParkingComplex.Tool123.Main
public import Library.ParkingComplex.Tool124.Main

@[expose] public section

/-!
# Exchange of a position and compatible sets, in one notation

HAND PROOF. Some earlier files have their own copies of the definitions of the elements `g_k`, the roots at the positions of the word, and the words
and products of the remaining letters. The file proves that the copies are equal, by induction on `k` for `g_k` and then by replacing equal parts, and
translates the statements in both directions. With this it restates five groups of theorems: if the removal of a position gives a reduced word of the
longest element, a second position has the same property; the same for sets of roots; three comparisons of products in the Bruhat order; a set of
roots whose complement is a reduced word of the longest element is compatible; and the positions of a cluster have this property.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81.PlugN1

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx120 : HX120 := by
  exact @HXT120.ridge_delta

theorem gLev_eq121 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (k : ℕ) : HXT121.gLev χ k = F81.gLev χ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show HXT121.gLev χ k * χ.prod (decide (k % 2 = 1)) = F81.gLev χ k * χ.prod (decide (k % 2 = 1))
    rw [ih]

theorem posRoot_eq121 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT121.posRoot cs χ = F81.posRoot cs χ := by
  funext k t
  delta HXT121.posRoot F81.posRoot
  rw [gLev_eq121 χ k]

theorem keptWord_eq121 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT121.keptWord cs χ = F81.keptWord cs χ := by
  funext C i j
  delta HXT121.keptWord HXT121.keptLetters
  rw [posRoot_eq121]
  rfl

theorem deltaFacet_eq121 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT121.DeltaFacet cs χ = F81.DeltaFacet cs χ := by
  funext D
  delta HXT121.DeltaFacet
  rw [keptWord_eq121]
  rfl

theorem typeLev_to121 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.TypeLev cs χ) : HXT121.TypeLev cs χ := by
  delta HXT121.TypeLev
  rw [posRoot_eq121]
  exact h

theorem ridgeDeltaRoots_of121 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : HXT121.RidgeDeltaRoots cs χ) : F81.RidgeDeltaRoots cs χ := by
  delta F81.RidgeDeltaRoots
  rw [← deltaFacet_eq121]
  exact h

theorem gLev_eq122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (k : ℕ) : HXT122.gLev χ k = F81.gLev χ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show HXT122.gLev χ k * χ.prod (decide (k % 2 = 1)) = F81.gLev χ k * χ.prod (decide (k % 2 = 1))
    rw [ih]

theorem posRoot_eq122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT122.posRoot cs χ = F81.posRoot cs χ := by
  funext k t
  delta HXT122.posRoot F81.posRoot
  rw [gLev_eq122 χ k]

theorem keptWord_eq122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT122.keptWord cs χ = F81.keptWord cs χ := by
  funext C i j
  delta HXT122.keptWord HXT122.keptLetters
  rw [posRoot_eq122]
  rfl

theorem keptProd_eq122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT122.keptProd cs χ = F81.keptProd cs χ := by
  funext C i j
  delta HXT122.keptProd
  rw [keptWord_eq122]
  rfl

theorem deltaFacet_eq122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT122.DeltaFacet cs χ = F81.DeltaFacet cs χ := by
  funext D
  delta HXT122.DeltaFacet
  rw [keptWord_eq122]
  rfl

theorem keptLeTpRho_of122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : HXT122.KeptLeTpRho cs χ) : F81.KeptLeTpRho cs χ := by
  delta F81.KeptLeTpRho
  rw [← posRoot_eq122, ← keptProd_eq122]
  exact h

theorem rhoLeKeptFacet_of122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : HXT122.RhoLeKeptFacet cs χ) : F81.RhoLeKeptFacet cs χ := by
  delta F81.RhoLeKeptFacet
  rw [← deltaFacet_eq122, ← keptProd_eq122]
  exact h

theorem rhoTqLeKept_of122 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : HXT122.RhoTqLeKept cs χ) : F81.RhoTqLeKept cs χ := by
  delta F81.RhoTqLeKept
  rw [← deltaFacet_eq122, ← posRoot_eq122, ← keptProd_eq122]
  exact h

theorem gLev_eq123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (k : ℕ) : HXT123.gLev χ k = F81.gLev χ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show HXT123.gLev χ k * χ.prod (decide (k % 2 = 1)) = F81.gLev χ k * χ.prod (decide (k % 2 = 1))
    rw [ih]

theorem posRoot_eq123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT123.posRoot cs χ = F81.posRoot cs χ := by
  funext k t
  delta HXT123.posRoot F81.posRoot
  rw [gLev_eq123 χ k]

theorem keptWord_eq123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT123.keptWord cs χ = F81.keptWord cs χ := by
  funext C i j
  delta HXT123.keptWord HXT123.keptLetters
  rw [posRoot_eq123]
  rfl

theorem keptProd_eq123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT123.keptProd cs χ = F81.keptProd cs χ := by
  funext C i j
  delta HXT123.keptProd
  rw [keptWord_eq123]
  rfl

theorem deltaFacet_eq123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT123.DeltaFacet cs χ = F81.DeltaFacet cs χ := by
  funext D
  delta HXT123.DeltaFacet
  rw [keptWord_eq123]
  rfl

theorem typeLev_to123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.TypeLev cs χ) : HXT123.TypeLev cs χ := by
  delta HXT123.TypeLev
  rw [posRoot_eq123]
  exact h

theorem typeEuler_to123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (h : F81.TypeEuler cs χ ω) : HXT123.TypeEuler cs χ ω := by
  delta HXT123.TypeEuler
  rw [posRoot_eq123]
  exact h

theorem intervalUpper_to123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.IntervalUpper cs χ) : HXT123.IntervalUpper cs χ := by
  delta HXT123.IntervalUpper
  rw [keptProd_eq123]
  exact h

theorem keptLeTpRho_to123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.KeptLeTpRho cs χ) : HXT123.KeptLeTpRho cs χ := by
  delta HXT123.KeptLeTpRho
  rw [posRoot_eq123, keptProd_eq123]
  exact h

theorem rhoLeKeptFacet_to123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.RhoLeKeptFacet cs χ) : HXT123.RhoLeKeptFacet cs χ := by
  delta HXT123.RhoLeKeptFacet
  rw [deltaFacet_eq123, keptProd_eq123]
  exact h

theorem rhoTqLeKept_to123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.RhoTqLeKept cs χ) : HXT123.RhoTqLeKept cs χ := by
  delta HXT123.RhoTqLeKept
  rw [deltaFacet_eq123, posRoot_eq123, keptProd_eq123]
  exact h

theorem facetCompat_of123 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : HXT123.FacetCompat cs χ) : F81.FacetCompat cs χ := by
  delta F81.FacetCompat
  rw [← deltaFacet_eq123]
  exact h

theorem gLev_eq124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (k : ℕ) : HXT124.gLev χ k = F81.gLev χ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show HXT124.gLev χ k * χ.prod (decide (k % 2 = 1)) = F81.gLev χ k * χ.prod (decide (k % 2 = 1))
    rw [ih]

theorem posRoot_eq124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT124.posRoot cs χ = F81.posRoot cs χ := by
  funext k t
  delta HXT124.posRoot F81.posRoot
  rw [gLev_eq124 χ k]

theorem keptWord_eq124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT124.keptWord cs χ = F81.keptWord cs χ := by
  funext C i j
  delta HXT124.keptWord HXT124.keptLetters
  rw [posRoot_eq124]
  rfl

theorem deltaFacet_eq124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : HXT124.DeltaFacet cs χ = F81.DeltaFacet cs χ := by
  funext D
  delta HXT124.DeltaFacet
  rw [keptWord_eq124]
  rfl

theorem typeLev_to124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.TypeLev cs χ) : HXT124.TypeLev cs χ := by
  delta HXT124.TypeLev
  rw [posRoot_eq124]
  exact h

theorem facetCompat_to124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.FacetCompat cs χ) : HXT124.FacetCompat cs χ := by
  delta HXT124.FacetCompat
  rw [deltaFacet_eq124]
  exact h

theorem ridgeDeltaRoots_to124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : F81.RidgeDeltaRoots cs χ) : HXT124.RidgeDeltaRoots cs χ := by
  delta HXT124.RidgeDeltaRoots
  rw [deltaFacet_eq124]
  exact h

theorem clusterIsFacet_of124 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (h : HXT124.ClusterIsFacet cs χ) : F81.ClusterIsFacet cs χ := by
  delta F81.ClusterIsFacet
  rw [← keptWord_eq124]
  exact h

theorem hx121 : HX121 := by
  intro B W _ M _ _ cs hM χ hLev hRD
  exact ridgeDeltaRoots_of121 cs χ (HXT121.ridgeDelta_roots cs hM χ (typeLev_to121 cs χ hLev) hRD)

theorem hx122 : HX122 := by
  delta HX122 T122_kept_le_tp_rho T122_rho_le_kept_facet T122_rho_tq_le_kept
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro B W _ M _ _ cs χ
    exact keptLeTpRho_of122 cs χ (HXT122.kept_le_tp_rho cs χ)
  · intro B W _ M _ _ cs χ
    exact rhoLeKeptFacet_of122 cs χ (HXT122.rho_le_kept_facet cs χ)
  · intro B W _ M _ _ cs χ
    exact rhoTqLeKept_of122 cs χ (HXT122.rho_tq_le_kept cs χ)

theorem hx123 : HX123 := by
  intro B W _ M _ _ _ cs hM χ ω hω hN3 hInv hW0 hMono hUniq hN4 hLev hEu hEI hUp hCv hB1 hB4 hB2
  exact facetCompat_of123 cs χ (HXT123.facetCompat cs hM χ ω hω hN3 hInv hW0 hMono hUniq hN4
    (typeLev_to123 cs χ hLev) (typeEuler_to123 cs χ ω hEu) hEI (intervalUpper_to123 cs χ hUp) hCv
    (keptLeTpRho_to123 cs χ hB1) (rhoLeKeptFacet_to123 cs χ hB4) (rhoTqLeKept_to123 cs χ hB2))

theorem hx124 : HX124 := by
  intro B W _ M _ _ cs hM χ hN3 hLev hFC hRR
  exact clusterIsFacet_of124 cs χ (HXT124.clusterIsFacet cs hM χ hN3 (typeLev_to124 cs χ hLev)
    (facetCompat_to124 cs χ hFC) (ridgeDeltaRoots_to124 cs χ hRR))

end F81.PlugN1
