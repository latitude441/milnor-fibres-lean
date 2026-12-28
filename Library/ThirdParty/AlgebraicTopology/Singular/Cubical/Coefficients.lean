/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Normalized

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Cubical/Coefficients.lean). -/

public section

noncomputable section

open Finsupp

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace CubicalChain

section Semiring

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

variable (X) in
/-- Change of coefficients on unnormalized cubical chains along a semiring homomorphism
`φ : R →+* S`. -/
def mapRingHom (φ : R →+* S) (n : ℕ) :
    CubicalChain X R n →ₛₗ[φ] CubicalChain X S n :=
  Finsupp.mapRange.linearMap φ.toSemilinearMap

/-- `CubicalChain.mapRingHom` acts by applying `φ` to the coefficient of each singular cube. -/
@[simp]
theorem mapRingHom_apply (φ : R →+* S) {n : ℕ} (g : CubicalChain X R n) (c : SingularCube X n) :
    mapRingHom X φ n g c = φ (g c) := by
  simp [mapRingHom]

/-- `CubicalChain.mapRingHom` sends a single cube with coefficient `a` to one with `φ a`. -/
@[simp]
theorem mapRingHom_single (φ : R →+* S) {n : ℕ} (c : SingularCube X n) (a : R) :
    mapRingHom X φ n (single c a) = single c (φ a) := by
  simp [mapRingHom]

/-- Change of coefficients along the identity ring homomorphism is the identity map. -/
@[simp]
theorem mapRingHom_id (n : ℕ) :
    mapRingHom X (RingHom.id R) n = LinearMap.id :=
  Finsupp.mapRange.linearMap_id

/-- Change of coefficients preserves degenerate unnormalized chains. -/
theorem mapRingHom_mem_degenerate (φ : R →+* S) {n : ℕ} {g : CubicalChain X R n}
    (hg : g ∈ degenerate X R n) : mapRingHom X φ n g ∈ degenerate X S n := by
  rw [mem_degenerate_iff] at hg ⊢
  intro c hc
  rw [mapRingHom_apply, hg c hc, map_zero]

/-- An injective semiring homomorphism reflects degenerate unnormalized chains. -/
theorem mapRingHom_mem_degenerate_iff (φ : R →+* S) (hφ : Function.Injective φ) {n : ℕ}
    (g : CubicalChain X R n) :
    mapRingHom X φ n g ∈ degenerate X S n ↔ g ∈ degenerate X R n := by
  refine ⟨fun hg ↦ ?_, mapRingHom_mem_degenerate φ⟩
  rw [mem_degenerate_iff] at hg ⊢
  intro c hc
  exact hφ (by rw [← mapRingHom_apply, hg c hc, map_zero])

variable (X) in
/-- Semilinear equivalence of unnormalized cubical chains induced by a semiring isomorphism. -/
def ringEquiv (e : R ≃+* S) (n : ℕ) :
    haveI := RingHomInvPair.of_ringEquiv e
    haveI := RingHomInvPair.symm (↑e : R →+* S) (e.symm : S →+* R)
    CubicalChain X R n ≃ₛₗ[(↑e : R →+* S)] CubicalChain X S n :=
  haveI := RingHomInvPair.of_ringEquiv e
  haveI := RingHomInvPair.symm (↑e : R →+* S) (e.symm : S →+* R)
  Finsupp.mapRange.linearEquiv e.toSemilinearEquiv

/-- Forward evaluation of `CubicalChain.ringEquiv` applies `CubicalChain.mapRingHom`. -/
@[simp]
theorem ringEquiv_apply (e : R ≃+* S) {n : ℕ} (g : CubicalChain X R n) :
    ringEquiv X e n g = mapRingHom X (↑e : R →+* S) n g :=
  (rfl)

/-- Inverse evaluation of `CubicalChain.ringEquiv` applies `CubicalChain.mapRingHom` to `e.symm`. -/
@[simp]
theorem ringEquiv_symm_apply (e : R ≃+* S) {n : ℕ} (g : CubicalChain X S n) :
    haveI := RingHomInvPair.of_ringEquiv e
    haveI := RingHomInvPair.symm (↑e : R →+* S) (e.symm : S →+* R)
    (ringEquiv X e n).symm g = mapRingHom X (e.symm : S →+* R) n g :=
  (rfl)

end Semiring

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- Change of coefficients commutes with the cubical boundary operator. -/
theorem mapRingHom_boundary (φ : R →+* S) {n : ℕ} (g : CubicalChain X R (n + 1)) :
    mapRingHom X φ n (boundary X R R n g) = boundary X S S n (mapRingHom X φ (n + 1) g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single c r =>
    simp only [boundary_single, mapRingHom_single, map_sum, map_zsmul, map_sub]

end Ring

end CubicalChain

namespace NormalizedCubicalChain

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

variable (X) in
/-- Change of coefficients on normalized cubical chains along a ring homomorphism `φ : R →+* S`. -/
def mapRingHom (φ : R →+* S) (n : ℕ) :
    NormalizedCubicalChain X R n →ₛₗ[φ] NormalizedCubicalChain X S n :=
  Submodule.mapQ _ _ (CubicalChain.mapRingHom X φ n)
    fun _ hg ↦ CubicalChain.mapRingHom_mem_degenerate φ hg

/-- `NormalizedCubicalChain.mapRingHom` lifts `CubicalChain.mapRingHom` on quotient classes. -/
@[simp]
theorem mapRingHom_mk (φ : R →+* S) {n : ℕ} (g : CubicalChain X R n) :
    mapRingHom X φ n (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (CubicalChain.mapRingHom X φ n g) :=
  Submodule.mapQ_apply _ _ _ g

/-- Change of coefficients sends the fundamental chain of a singular cube to itself over `S`. -/
@[simp]
theorem mapRingHom_ofCube (φ : R →+* S) {n : ℕ} (c : SingularCube X n) :
    mapRingHom X φ n (ofCube X R c) = ofCube X S c := by
  rw [ofCube_def, ofCube_def, mapRingHom_mk, CubicalChain.mapRingHom_single, map_one]

/-- Change of coefficients along the identity ring homomorphism is the identity on normalized
chains. -/
@[simp]
theorem mapRingHom_id (n : ℕ) :
    mapRingHom X (RingHom.id R) n = LinearMap.id := by
  unfold mapRingHom
  simp only [CubicalChain.mapRingHom_id, Submodule.mapQ_id]

/-- Change of coefficients on normalized cubical chains commutes with the boundary operator. -/
theorem mapRingHom_boundary (φ : R →+* S) {n : ℕ} (g : NormalizedCubicalChain X R (n + 1)) :
    mapRingHom X φ n (boundary X R n g) = boundary X S n (mapRingHom X φ (n + 1) g) := by
  induction g using Submodule.Quotient.induction_on with
  | H g =>
    rw [boundary_mk, mapRingHom_mk, mapRingHom_mk, boundary_mk, CubicalChain.mapRingHom_boundary]

/-- Change of coefficients carries the `R`-span of a set of cubes into its `S`-span. -/
theorem mapRingHom_mem_span_ofCube (φ : R →+* S) {n : ℕ} {A : Set (SingularCube X n)}
    {g : NormalizedCubicalChain X R n} (hg : g ∈ Submodule.span R (ofCube X R '' A)) :
    mapRingHom X φ n g ∈ Submodule.span S (ofCube X S '' A) :=
  ((Submodule.image_span_subset (mapRingHom X φ n) (ofCube X R '' A)
    (Submodule.span S (ofCube X S '' A))).2 <| by
      rintro _ ⟨c, hc, rfl⟩
      rw [mapRingHom_ofCube]
      exact Submodule.subset_span ⟨c, hc, rfl⟩) ⟨g, hg, rfl⟩

/-- **Change of coefficients on `0`-chains**: read as formal combinations of points, the `0`-chain
`φ a` has at each point the image under `φ` of the coefficient of `a`. -/
@[simp]
theorem zeroEquiv_mapRingHom (φ : R →+* S) (a : NormalizedCubicalChain X R 0) :
    zeroEquiv X S (mapRingHom X φ 0 a) = Finsupp.mapRange φ (map_zero φ) (zeroEquiv X R a) := by
  obtain ⟨g, rfl⟩ := (zeroEquiv X R).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => rw [map_add, map_add, map_add, hg, hg', Finsupp.mapRange_add (map_add φ)]
  | single x r => simp [zeroEquiv_symm_single]

variable (X) in
/-- Semilinear equivalence of normalized cubical chains induced by a ring isomorphism
`e : R ≃+* S`. -/
def ringEquiv (e : R ≃+* S) (n : ℕ) :
    haveI := RingHomInvPair.of_ringEquiv e
    haveI := RingHomInvPair.symm (↑e : R →+* S) (e.symm : S →+* R)
    NormalizedCubicalChain X R n ≃ₛₗ[(↑e : R →+* S)] NormalizedCubicalChain X S n :=
  haveI := RingHomInvPair.of_ringEquiv e
  haveI := RingHomInvPair.symm (↑e : R →+* S) (e.symm : S →+* R)
  Submodule.Quotient.equiv _ _ (CubicalChain.ringEquiv X e n) <| by
    ext g
    rw [Submodule.mem_map_equiv, CubicalChain.ringEquiv_symm_apply]
    exact CubicalChain.mapRingHom_mem_degenerate_iff (e.symm : S →+* R) e.symm.injective g

/-- Forward evaluation of `NormalizedCubicalChain.ringEquiv` applies `mapRingHom`. -/
@[simp]
theorem ringEquiv_apply (e : R ≃+* S) {n : ℕ} (g : NormalizedCubicalChain X R n) :
    ringEquiv X e n g = mapRingHom X (↑e : R →+* S) n g := by
  induction g using Submodule.Quotient.induction_on with
  | H g => rfl

/-- Inverse evaluation of `NormalizedCubicalChain.ringEquiv` applies `mapRingHom` to `e.symm`. -/
@[simp]
theorem ringEquiv_symm_apply (e : R ≃+* S) {n : ℕ} (g : NormalizedCubicalChain X S n) :
    haveI := RingHomInvPair.of_ringEquiv e
    haveI := RingHomInvPair.symm (↑e : R →+* S) (e.symm : S →+* R)
    (ringEquiv X e n).symm g = mapRingHom X (e.symm : S →+* R) n g := by
  induction g using Submodule.Quotient.induction_on with
  | H g => rfl

end NormalizedCubicalChain

end TauCeti

end
