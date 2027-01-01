/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import Library.ThirdParty.AlgebraicTopology.Sphere.Equator
public import Library.ThirdParty.AlgebraicTopology.Sphere.Puncture
public import Library.ThirdParty.AlgebraicTopology.Sphere.Zero
public import Library.ThirdParty.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Library.ThirdParty.AlgebraicTopology.Disk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Library.ThirdParty.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.NoncommRing
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Cast.Lemmas
public import Library.ThirdParty.LinearAlgebra.Matrix.OneSubVecMulVec
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Library.ThirdParty.Analysis.Normed.Module.BallParts.Homeomorph
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Library.ThirdParty.Analysis.InnerProductSpace.OrthogonalLast

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Sphere.lean). -/

public section

noncomputable section

open CategoryTheory Limits Metric Module

universe w v u

namespace TauCeti

local instance {E : Type*} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

section Normed

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : sphere (0 : E) 1)

/-- **The Mayer–Vietoris isomorphism of a sphere.** The reduced Mayer–Vietoris connecting
morphism `Hₖ₊₁(S) ⟶ H_redₖ(S ∖ {p, -p})` of the cover of the unit sphere `S` by the complements of
`p` and `-p` is an isomorphism in every degree, since both complements are contractible. -/
theorem isIso_reducedMayerVietorisδ_sphere (k : ℕ) :
    IsIso (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) k) :=
  have := contractibleSpace_sphere_compl_singleton p
  have := contractibleSpace_sphere_compl_singleton (-p)
  inferInstance

/-- **Reduced homology of the zero-sphere.**  For a point `p` of the unit sphere of a
one-dimensional real normed space, the reduced homology of the sphere in degree zero is one copy
of the coefficient object, generated by the class `[-p] - [p]`
(`TauCeti.reducedSingularHomologySphereZeroIso_inv_ι`). -/
def reducedSingularHomologySphereZeroIso (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (sphere (0 : E) 1)) ≅ R :=
  haveI := zerothHomotopySphereUnique h p
  reducedSingularHomology₀Iso R (X := TopCat.of (sphere (0 : E) 1)) p ≪≫ coproductUniqueIso _

/-- The generator of the reduced homology of the zero-sphere `{p, -p}` is the class
`[-p] - [p]`. -/
@[reassoc]
lemma reducedSingularHomologySphereZeroIso_inv_ι (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    (reducedSingularHomologySphereZeroIso R h p).inv ≫
        (reducedSingularHomologyι R 0).app (TopCat.of (sphere (0 : E) 1)) =
      singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) (-p) -
        singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) p := by
  have := zerothHomotopySphereUnique h p
  simp only [reducedSingularHomologySphereZeroIso, Iso.trans_inv, Category.assoc,
    coproductUniqueIso_inv, zerothHomotopySphereUnique_default]
  exact ι_reducedSingularHomology₀Iso_inv_ι R (X := TopCat.of (sphere (0 : E) 1)) p (-p) _

/-- The unit spheres of two finite-dimensional real normed spaces of the same dimension have
isomorphic reduced homology, through the homeomorphism `TauCeti.sphereHomeomorphOfFinrankEq`.
This transports the computations of this file from inner product spaces to normed spaces. -/
def reducedSingularHomologySphereIsoOfFinrankEq [FiniteDimensional ℝ E] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : finrank ℝ E = finrank ℝ F) (k : ℕ) :
    (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : F) 1)) :=
  (reducedSingularHomologyFunctor R k).mapIso (TopCat.isoOfHomeo (sphereHomeomorphOfFinrankEq hEF))

/-- `TauCeti.reducedSingularHomologySphereIsoOfFinrankEq` is the map induced by
`TauCeti.sphereHomeomorphOfFinrankEq`. -/
@[simp]
lemma reducedSingularHomologySphereIsoOfFinrankEq_hom [FiniteDimensional ℝ E] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : finrank ℝ E = finrank ℝ F) (k : ℕ) :
    (reducedSingularHomologySphereIsoOfFinrankEq R hEF k).hom =
      (reducedSingularHomologyFunctor R k).map
        (TopCat.ofHom (sphereHomeomorphOfFinrankEq hEF : C(sphere (0 : E) 1, sphere (0 : F) 1))) :=
  (rfl)

end Normed

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

private abbrev singularHomologyFunctor_obj_eq_toSSetHomology (n : ℕ) (X : TopCat.{w}) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X =
      (TopCat.toSSet.obj X).homology R n := rfl

private lemma singularHomologyFunctor_obj_eq_toSSetHomology_hom_comp
    (n : ℕ) (X : TopCat.{w}) {Y : C}
    (f : (TopCat.toSSet.obj X).homology R n ⟶ Y) :
    (eqToIso (singularHomologyFunctor_obj_eq_toSSetHomology R n X)).hom ≫ f = f := by
  change 𝟙 _ ≫ f = f
  exact Category.id_comp f

/-- **The suspension isomorphism for the homology of spheres.** For a point `p` of the unit
sphere `S` of a real inner product space `E`, the reduced homology of `S` in degree `k + 1` is
isomorphic to the reduced homology in degree `k` of the equator, the unit sphere of
`(ℝ ∙ p)ᗮ`. It is the Mayer–Vietoris connecting morphism of the cover of `S` by the complements of
`p` and `-p`, followed by the homotopy equivalence `TauCeti.equatorHomotopyEquiv` of
`S ∖ {p, -p}` with the equator. -/
def reducedSingularHomologySphereSuccIso (k : ℕ) :
    (reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) :=
  (reducedSingularHomologySuccIso R k).app _ ≪≫
    eqToIso (singularHomologyFunctor_obj_eq_toSSetHomology R (k + 1) _) ≪≫
    @asIso _ _ _ _ (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) k)
      (isIso_reducedMayerVietorisδ_sphere R p k) ≪≫
    (equatorHomotopyEquiv p).reducedSingularHomologyIso R k

/-- The suspension isomorphism is the identification of reduced with ordinary homology in positive
degrees, followed by the reduced Mayer–Vietoris connecting morphism of the cover by the complements
of `p` and `-p`, and by the map induced by radial projection of the orthogonal projection onto
`(ℝ ∙ p)ᗮ`. -/
@[simp]
lemma reducedSingularHomologySphereSuccIso_hom (k : ℕ) :
    (reducedSingularHomologySphereSuccIso R p k).hom =
      (reducedSingularHomologyι R (k + 1)).app _ ≫
        TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) k ≫
        (reducedSingularHomologyFunctor R k).map (TopCat.ofHom (equatorHomotopyEquiv p).toFun) := by
  simp only [reducedSingularHomologySphereSuccIso, Iso.trans_hom, Iso.app_hom,
    reducedSingularHomologySuccIso_hom, ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom]
  simp only [singularHomologyFunctor_obj_eq_toSSetHomology_hom_comp, asIso_hom]
  rfl

section Dimension

/-- **The reduced homology of a sphere vanishes outside its dimension.**  For a real inner product
space `E` of dimension `n + 1`, the reduced singular homology of its unit sphere vanishes in every
degree `k ≠ n`. -/
theorem isZero_reducedSingularHomologyFunctor_sphere_of_ne {n k : ℕ} (h : finrank ℝ E = n + 1)
    (hk : k ≠ n) :
    IsZero ((reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : E) 1))) := by
  induction n generalizing E k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
    obtain ⟨p⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0).mpr zero_le_one).coe_sort
    have : Fact (finrank ℝ E = 0 + 1) := ⟨h⟩
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 0
    have hE : finrank ℝ (ℝ ∙ (p : E))ᗮ = 0 :=
      Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)
    have : Subsingleton (ℝ ∙ (p : E))ᗮ := Module.finrank_zero_iff.mp hE
    have : IsEmpty (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) :=
      Set.isEmpty_coe_sort.mpr (sphere_eq_empty_of_subsingleton one_ne_zero)
    exact (isZero_reducedSingularHomologyFunctor_of_isEmpty R
      (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) k).of_iso
      (reducedSingularHomologySphereSuccIso R p k)
  | succ n ih =>
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
    obtain ⟨p⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0).mpr zero_le_one).coe_sort
    have : Fact (finrank ℝ E = (n + 1) + 1) := ⟨h⟩
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (n + 1)
    cases k with
    | zero =>
      have : PathConnectedSpace (sphere (0 : E) 1) :=
        isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
          rw [← Module.finrank_eq_rank, h]
          exact_mod_cast (by omega : 1 < n + 1 + 1)) 0 zero_le_one)
      exact isZero_reducedSingularHomologyFunctor_zero R (TopCat.of (sphere (0 : E) 1))
    | succ k =>
      exact (ih (Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p))
        (fun hkn ↦ hk (by omega))).of_iso (reducedSingularHomologySphereSuccIso R p k)

/-- The recursion behind `TauCeti.reducedSingularHomologySphereIso`, with the space as an explicit
argument so that it can vary along the induction on the dimension. -/
private def reducedSingularHomologySphereIsoAux :
    (n : ℕ) → (E : Type w) → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] →
      OrthonormalBasis (Fin (n + 1)) ℝ E →
      ((reducedSingularHomologyFunctor R n).obj (TopCat.of (sphere (0 : E) 1)) ≅ R)
  | 0, _, _, _, b =>
    reducedSingularHomologySphereZeroIso R (by simp [finrank_eq_card_basis b.toBasis])
      ⟨b 0, by simp⟩
  | n + 1, _, _, _, b =>
    reducedSingularHomologySphereSuccIso R ⟨b (Fin.last _), by simp⟩ n ≪≫
      reducedSingularHomologySphereIsoAux n _ b.orthogonalLast

/-- **The reduced homology of a sphere in its dimension.**  An orthonormal basis `b` of a real
inner product space `E`, indexed by `Fin (n + 1)`, determines an isomorphism between the reduced
singular homology of the unit sphere of `E` in degree `n` and one copy of the coefficient object,
that is, a generator of `H_redₙ(Sⁿ)`.
In degree zero the sphere is `{b 0, -b 0}` and the generator is the class `[-b 0] - [b 0]`
(`TauCeti.reducedSingularHomologySphereIso_inv_ι`).  In positive degree the isomorphism is the
suspension isomorphism `TauCeti.reducedSingularHomologySphereSuccIso` at the last basis vector,
followed by the isomorphism for the equator determined by the remaining basis vectors
`b.orthogonalLast` (`TauCeti.reducedSingularHomologySphereIso_succ`).  Linear isometries matching
two bases carry one generator to the other
(`TauCeti.reducedSingularHomologySphereIso_hom_naturality`). -/
def reducedSingularHomologySphereIso {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of (sphere (0 : E) 1)) ≅ R :=
  reducedSingularHomologySphereIsoAux R n E b

/-- In degree zero, `TauCeti.reducedSingularHomologySphereIso` is the zero-sphere isomorphism
`TauCeti.reducedSingularHomologySphereZeroIso` at the basis vector `b 0`. -/
@[simp]
lemma reducedSingularHomologySphereIso_zero (b : OrthonormalBasis (Fin 1) ℝ E) :
    reducedSingularHomologySphereIso R b =
      reducedSingularHomologySphereZeroIso R (by simp [finrank_eq_card_basis b.toBasis])
        ⟨b 0, by simp⟩ :=
  (rfl)

/-- In degree `n + 1`, `TauCeti.reducedSingularHomologySphereIso` is the suspension isomorphism at
the last basis vector, followed by the isomorphism for the equator determined by the remaining
basis vectors. -/
@[simp]
lemma reducedSingularHomologySphereIso_succ {n : ℕ} (b : OrthonormalBasis (Fin (n + 2)) ℝ E) :
    reducedSingularHomologySphereIso R b =
      reducedSingularHomologySphereSuccIso R ⟨b (Fin.last _), by simp⟩ n ≪≫
        reducedSingularHomologySphereIso R b.orthogonalLast :=
  (rfl)

/-- **The generator of the reduced homology of the zero-sphere** determined by an orthonormal basis
`b` of a one-dimensional space is the class `[-b 0] - [b 0]`. -/
@[reassoc]
lemma reducedSingularHomologySphereIso_inv_ι (b : OrthonormalBasis (Fin 1) ℝ E) :
    (reducedSingularHomologySphereIso R b).inv ≫
        (reducedSingularHomologyι R 0).app (TopCat.of (sphere (0 : E) 1)) =
      singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) (-⟨b 0, by simp⟩) -
        singularHomology₀Section R (X := TopCat.of (sphere (0 : E) 1)) ⟨b 0, by simp⟩ :=
  reducedSingularHomologySphereZeroIso_inv_ι R _ _

end Dimension

section TopCatSphere

/-- **The reduced homology of `TopCat.sphere n` vanishes outside degree `n`.** -/
theorem isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne {n k : ℕ} (hk : k ≠ n) :
    IsZero ((reducedSingularHomologyFunctor R k).obj (TopCat.sphere.{w} n)) :=
  (isZero_reducedSingularHomologyFunctor_sphere_of_ne R (finrank_euclideanSpace_ulift_fin (n + 1))
    hk).of_iso ((diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.reducedSingularHomologyIso R k)

/-- **The standard generator of the reduced homology of `TopCat.sphere n`.**  The reduced
homology of `TopCat.sphere n` in degree `n` is one copy of the coefficient object, through the
homeomorphism `TauCeti.diskBoundaryHomeomorph` with the unit sphere of
`EuclideanSpace ℝ (ULift (Fin (n + 1)))` and the generator
`TauCeti.reducedSingularHomologySphereIso` determined by the standard basis of that space, in its
order.  The generator involves no choices: by `TauCeti.reducedSingularHomologySphereIso_succ` it
is obtained from the class `[-e₀] - [e₀]` of the zero-sphere by suspending successively at the
last standard basis vector. -/
def reducedSingularHomologyTopCatSphereIso (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.sphere.{w} n) ≅ R :=
  (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.reducedSingularHomologyIso R n ≪≫
    reducedSingularHomologySphereIso R
      ((EuclideanSpace.basisFun (ULift.{w} (Fin (n + 1))) ℝ).reindex Equiv.ulift)

/-- The standard generator of `H_redₙ(TopCat.sphere n)` is the map induced by the homeomorphism
`TauCeti.diskBoundaryHomeomorph` with the unit sphere of `EuclideanSpace ℝ (ULift (Fin (n + 1)))`,
followed by the generator `TauCeti.reducedSingularHomologySphereIso` of that sphere determined by
its standard basis. -/
@[simp]
lemma reducedSingularHomologyTopCatSphereIso_hom (n : ℕ) :
    (reducedSingularHomologyTopCatSphereIso R n).hom =
      (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.toFun) ≫
        (reducedSingularHomologySphereIso R
          ((EuclideanSpace.basisFun (ULift.{w} (Fin (n + 1))) ℝ).reindex Equiv.ulift)).hom :=
  (Iso.trans_hom _ _).trans
    (congrArg (· ≫ _) (ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom R _ n))

end TopCatSphere

end TauCeti

namespace ModuleCat

open TauCeti AlgebraicTopology

section Free

variable {k : Type w} [Ring k] (M : ModuleCat.{w} k)

/-- The reduced singular homology of a sphere with coefficients in a free module is free. -/
instance free_reducedSingularHomology_sphere [Module.Free k M] (d q : ℕ) :
    Module.Free k ((reducedSingularHomologyFunctor M q).obj (TopCat.sphere.{w} d)) := by
  by_cases h : q = d
  · subst h
    exact .of_equiv (reducedSingularHomologyTopCatSphereIso M q).symm.toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne M (n := d) h)
    infer_instance

/-- The reduced singular homology of a sphere with coefficients in a finitely generated module is
finitely generated. -/
instance finite_reducedSingularHomology_sphere [Module.Finite k M] (d q : ℕ) :
    Module.Finite k ((reducedSingularHomologyFunctor M q).obj (TopCat.sphere.{w} d)) := by
  by_cases h : q = d
  · subst h
    exact .equiv (reducedSingularHomologyTopCatSphereIso M q).symm.toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne M (n := d) h)
    infer_instance

/-- The reduced homology of the sphere `Sᵈ` has the rank of the coefficients in degree `d` and
vanishes in every other degree. -/
@[simp]
theorem finrank_reducedSingularHomology_sphere [StrongRankCondition k] (d q : ℕ) :
    Module.finrank k ((reducedSingularHomologyFunctor M q).obj (TopCat.sphere.{w} d)) =
      if q = d then Module.finrank k M else 0 := by
  split_ifs with h
  · subst h
    exact (reducedSingularHomologyTopCatSphereIso M q).toLinearEquiv.finrank_eq
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne M (n := d) h)
    exact Module.finrank_zero_of_subsingleton

/-- The singular homology of a sphere with coefficients in a free module is free. -/
instance free_singularHomology_sphere [Module.Free k M] (d q : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj
      (TopCat.sphere.{w} d)) :=
  free_singularHomology_of_free_reducedSingularHomology M q

/-- The singular homology of a sphere with coefficients in a finitely generated module is finitely
generated. -/
instance finite_singularHomology_sphere [Module.Finite k M] (d q : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj
      (TopCat.sphere.{w} d)) :=
  finite_singularHomology_of_finite_reducedSingularHomology M q

/-- **The homology of a sphere.**  With coefficients in a free module `M` of finite rank,
`H_q(Sᵈ; M)` has rank `rank M` in degree `d`, plus `rank M` in degree zero; so it has rank
`rank M` in degrees `0` and `d` for `d > 0`, rank `2 rank M` in degree `0` for `d = 0`, and
vanishes in every other degree. -/
@[simp]
theorem finrank_singularHomology_sphere [StrongRankCondition k] [Module.Free k M]
    [Module.Finite k M] (d q : ℕ) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj
      (TopCat.sphere.{w} d)) =
      (if q = d then Module.finrank k M else 0) + if q = 0 then Module.finrank k M else 0 := by
  rw [finrank_singularHomology_eq_finrank_reducedSingularHomology_add,
    finrank_reducedSingularHomology_sphere]

end Free

end ModuleCat
