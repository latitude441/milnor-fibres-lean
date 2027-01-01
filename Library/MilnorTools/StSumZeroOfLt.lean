/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Algebra.BigOperators.AlternatingSum
import all Library.ThirdParty.Algebra.BigOperators.Finset.PartialSum
import all Library.ThirdParty.Algebra.Category.ModuleCat.AB
import all Library.ThirdParty.Algebra.Category.ModuleCat.Colimits
import all Library.ThirdParty.Algebra.Category.ModuleCat.FilteredColimits
import all Library.ThirdParty.Algebra.Category.ModuleCat.ULift
import all Library.ThirdParty.Algebra.Group.ZMultiples
import all Library.ThirdParty.Algebra.Homology.AcyclicModels
import all Library.ThirdParty.Algebra.Homology.Boundaries
import all Library.ThirdParty.Algebra.Homology.ComplexShape.Basic
import all Library.ThirdParty.Algebra.Homology.Ext.Basic
import all Library.ThirdParty.Algebra.Homology.Ext.Presentation
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.Basic
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.Biprod
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.Projective.Dimension
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.ZeroDifferential
import all Library.ThirdParty.Algebra.Homology.HomologySequenceBiprod
import all Library.ThirdParty.Algebra.Homology.Homotopy
import all Library.ThirdParty.Algebra.Homology.Kronecker
import all Library.ThirdParty.Algebra.Homology.LinearYoneda
import all Library.ThirdParty.Algebra.Homology.ModuleCat.Basic
import all Library.ThirdParty.Algebra.Homology.ModuleCat.Cokernel
import all Library.ThirdParty.Algebra.Homology.ModuleCat.QuasiIso
import all Library.ThirdParty.Algebra.Homology.PrincipalIdealRing
import all Library.ThirdParty.Algebra.Homology.ShortComplex.Colimit
import all Library.ThirdParty.Algebra.Homology.ShortComplex.FunctorEquivalence
import all Library.ThirdParty.Algebra.Homology.ShortComplex.ModuleCat
import all Library.ThirdParty.Algebra.Homology.ShortComplex.PreservesHomology
import all Library.ThirdParty.Algebra.Homology.ShortComplex.ShortExact
import all Library.ThirdParty.Algebra.Homology.Split
import all Library.ThirdParty.Algebra.Homology.UniversalCoefficient.Basic
import all Library.ThirdParty.Algebra.Module.Equiv.SpanSingleton
import all Library.ThirdParty.AlgebraicTopology.Cellular.Chains
import all Library.ThirdParty.AlgebraicTopology.Cellular.CharacteristicMap
import all Library.ThirdParty.AlgebraicTopology.Cellular.Comparison
import all Library.ThirdParty.AlgebraicTopology.Cellular.Coproduct
import all Library.ThirdParty.AlgebraicTopology.Cellular.Homology
import all Library.ThirdParty.AlgebraicTopology.Cellular.SkeletonNeighborhood
import all Library.ThirdParty.AlgebraicTopology.Cohomology.Basic
import all Library.ThirdParty.AlgebraicTopology.Cohomology.HomotopyInvariance
import all Library.ThirdParty.AlgebraicTopology.Cohomology.Kronecker
import all Library.ThirdParty.AlgebraicTopology.Cohomology.Relative
import all Library.ThirdParty.AlgebraicTopology.Cohomology.UniversalCoefficient
import all Library.ThirdParty.AlgebraicTopology.Cohomology.UniversalCoefficientParts.Field
import all Library.ThirdParty.AlgebraicTopology.Disk
import all Library.ThirdParty.AlgebraicTopology.FundamentalGroup.Basic
import all Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Basic
import all Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Basic
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Relative
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Isomorphism
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Relative
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.BasepointChange
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Basic
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Compression
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Disk
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Exact
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Group
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Hurewicz
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Pair.Class
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Pair.Homotopy
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Skeleton
import all Library.ThirdParty.AlgebraicTopology.Homotopy.Whitehead
import all Library.ThirdParty.AlgebraicTopology.LocalCoefficient
import all Library.ThirdParty.AlgebraicTopology.SimplicialObject.ChainHomotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Fiber
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.DeformationRetract
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Excision
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Relative.Class
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Restrict
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Zero
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.InternalHom
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Restrict
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.StdSimplex
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.TopAdj
import all Library.ThirdParty.AlgebraicTopology.Singular.Additivity
import all Library.ThirdParty.AlgebraicTopology.Singular.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import all Library.ThirdParty.AlgebraicTopology.Singular.Coefficients.ULift
import all Library.ThirdParty.AlgebraicTopology.Singular.Contractible
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Augment
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Based.Deformation
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Based.HomotopyClass
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Based.Retraction
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.ChainComplex
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Chains
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Coefficients
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.CoherentHomotopy
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Excision
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Models
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Pair
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Compression.Deformation
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Compression.Relative
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Compression.Retraction
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Cone
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Deformation
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Normalization
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Normalized
import all Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Prism
import all Library.ThirdParty.AlgebraicTopology.Singular.DirectedUnion
import all Library.ThirdParty.AlgebraicTopology.Singular.DiskSphere
import all Library.ThirdParty.AlgebraicTopology.Singular.Empty
import all Library.ThirdParty.AlgebraicTopology.Singular.Excision
import all Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
import all Library.ThirdParty.AlgebraicTopology.Singular.IntervalGenerator
import all Library.ThirdParty.AlgebraicTopology.Singular.LocalHomology.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Reduced
import all Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Contractible
import all Library.ThirdParty.AlgebraicTopology.Singular.Reduced
import all Library.ThirdParty.AlgebraicTopology.Singular.ReducedRelative
import all Library.ThirdParty.AlgebraicTopology.Singular.Relative
import all Library.ThirdParty.AlgebraicTopology.Singular.Sphere
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.AffineChain
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Homotopy
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Chains
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Relative
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Subcomplex
import all Library.ThirdParty.AlgebraicTopology.Singular.Subspace
import all Library.ThirdParty.AlgebraicTopology.Singular.Triple
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Equivalence
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Excision
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Functoriality
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Relative
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Small.Chains
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Small.Relative
import all Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Subdivision
import all Library.ThirdParty.AlgebraicTopology.Sphere.CubeQuotient
import all Library.ThirdParty.AlgebraicTopology.Sphere.Equator
import all Library.ThirdParty.AlgebraicTopology.Sphere.HomotopyGroup
import all Library.ThirdParty.AlgebraicTopology.Sphere.Puncture
import all Library.ThirdParty.AlgebraicTopology.Sphere.Zero
import all Library.ThirdParty.AlgebraicTopology.TopologicalSimplex
import all Library.ThirdParty.Analysis.Complex.Circle
import all Library.ThirdParty.Analysis.Convex.RadialPush
import all Library.ThirdParty.Analysis.Convex.StdSimplex
import all Library.ThirdParty.Analysis.InnerProductSpace.OrthogonalLast
import all Library.ThirdParty.Analysis.Normed.Affine.Centroid
import all Library.ThirdParty.Analysis.Normed.Group.BallSphere
import all Library.ThirdParty.Analysis.Normed.Module.Ball
import all Library.ThirdParty.Analysis.Normed.Module.BallParts.Homeomorph
import all Library.ThirdParty.Analysis.Normed.Module.BallParts.Radial.Push
import all Library.ThirdParty.Analysis.Normed.Module.BallParts.Retraction
import all Library.ThirdParty.Analysis.Normed.Module.FiniteDimension
import all Library.ThirdParty.Analysis.Normed.Module.Normalize
import all Library.ThirdParty.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
import all Library.ThirdParty.CategoryTheory.Abelian.Projective.Dimension
import all Library.ThirdParty.CategoryTheory.EqToHom
import all Library.ThirdParty.CategoryTheory.Exact.KernelCokernelPair
import all Library.ThirdParty.CategoryTheory.Groupoid.SingleObj
import all Library.ThirdParty.CategoryTheory.Limits.Shapes.Products
import all Library.ThirdParty.CategoryTheory.Limits.Shapes.ZeroMorphisms
import all Library.ThirdParty.CategoryTheory.Linear.HomCokernel.Basic
import all Library.ThirdParty.CategoryTheory.Linear.Yoneda
import all Library.ThirdParty.CategoryTheory.ObjectProperty
import all Library.ThirdParty.CategoryTheory.Preadditive.Projective.Basic
import all Library.ThirdParty.Compat437
import all Library.ThirdParty.Compat437CW
import all Library.ThirdParty.Compat437Comp
import all Library.ThirdParty.Compat437Sph
import all Library.ThirdParty.Data.Fin.Basic
import all Library.ThirdParty.Data.Fin.FaceSwap
import all Library.ThirdParty.Data.Fin.Tuple.Basic
import all Library.ThirdParty.Data.Set.Lattice
import all Library.ThirdParty.Extra.AlgebraicTopology.Homotopy.Basic
import all Library.ThirdParty.Extra.AlgebraicTopology.Homotopy.RelativeHurewicz.CapMap
import all Library.ThirdParty.Extra.AlgebraicTopology.Homotopy.RelativeHurewicz.FaceRelation
import all Library.ThirdParty.Extra.AlgebraicTopology.Homotopy.RelativeHurewicz.Theorem
import all Library.ThirdParty.Extra.AlgebraicTopology.Homotopy.RelativePairConcat
import all Library.ThirdParty.Extra.AlgebraicTopology.SingularHomology.WedgeSum
import all Library.ThirdParty.Extra.AlgebraicTopology.Sphere.BouquetCohomology
import all Library.ThirdParty.Extra.Bouq
import all Library.ThirdParty.Extra.HomWh
import all Library.ThirdParty.Extra.HurWh
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Barycenter
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Defs
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Dist
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Topology
import all Library.ThirdParty.LinearAlgebra.AffineSpace.Centroid
import all Library.ThirdParty.LinearAlgebra.Dual.Basis
import all Library.ThirdParty.LinearAlgebra.Dual.FiniteProjective
import all Library.ThirdParty.LinearAlgebra.End.LocallyNilpotent
import all Library.ThirdParty.LinearAlgebra.FreeModule.PID
import all Library.ThirdParty.LinearAlgebra.Graded.LinearMap
import all Library.ThirdParty.LinearAlgebra.Matrix.OneSubVecMulVec
import all Library.ThirdParty.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic
import all Library.ThirdParty.Topology.CWComplex.Classical.CWType
import all Library.ThirdParty.Topology.CWComplex.Classical.CompactSupport
import all Library.ThirdParty.Topology.CWComplex.Classical.Compression
import all Library.ThirdParty.Topology.CWComplex.Classical.Cylinder
import all Library.ThirdParty.Topology.CWComplex.Classical.FiniteCWType
import all Library.ThirdParty.Topology.CWComplex.Classical.OpenCells
import all Library.ThirdParty.Topology.CWComplex.Classical.Quotient
import all Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Basic
import all Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.CellDeformation
import all Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Colimit
import all Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Compression
import all Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Homotopy
import all Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Induction
import all Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Neighborhood
import all Library.ThirdParty.Topology.CWComplex.Classical.Sphere.Basic
import all Library.ThirdParty.Topology.CWComplex.Classical.Subcomplex
import all Library.ThirdParty.Topology.Category.BasedTopPair
import all Library.ThirdParty.Topology.Category.TopCat.Action
import all Library.ThirdParty.Topology.Category.TopCat.Fiber
import all Library.ThirdParty.Topology.Category.TopCat.Subspace
import all Library.ThirdParty.Topology.Category.TopPair
import all Library.ThirdParty.Topology.Category.TopTriple
import all Library.ThirdParty.Topology.Closure
import all Library.ThirdParty.Topology.Compactification.OnePoint.UnitBall
import all Library.ThirdParty.Topology.ContinuousMap.RestrictPreimage
import all Library.ThirdParty.Topology.Homotopy.AvoidPoint
import all Library.ThirdParty.Topology.Homotopy.Contractible
import all Library.ThirdParty.Topology.Homotopy.Cube.Basic
import all Library.ThirdParty.Topology.Homotopy.Cube.Concatenation
import all Library.ThirdParty.Topology.Homotopy.Cube.OpenBox
import all Library.ThirdParty.Topology.Homotopy.Cube.Radius
import all Library.ThirdParty.Topology.Homotopy.Extension.Ball
import all Library.ThirdParty.Topology.Homotopy.Extension.Basic
import all Library.ThirdParty.Topology.Homotopy.Extension.CWComplex
import all Library.ThirdParty.Topology.Homotopy.Extension.Cube
import all Library.ThirdParty.Topology.Homotopy.GenLoop.Homeomorph
import all Library.ThirdParty.Topology.Homotopy.GenLoop.Homotopic
import all Library.ThirdParty.Topology.Homotopy.GenLoop.Loop
import all Library.ThirdParty.Topology.Homotopy.GenLoop.Map
import all Library.ThirdParty.Topology.Homotopy.Homotopic.Rel
import all Library.ThirdParty.Topology.Homotopy.Homotopic.With
import all Library.ThirdParty.Topology.Homotopy.HomotopyEquiv
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.BasepointChange
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Basic
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Collar
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Homeomorph
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Homotopy
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.LoopSpace
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Map
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.TransAt
import all Library.ThirdParty.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import all Library.ThirdParty.Topology.Homotopy.MappingCylinder
import all Library.ThirdParty.Topology.Homotopy.PuncturedStarConvex
import all Library.ThirdParty.Topology.JordanCurve.Basic
import all Library.ThirdParty.Topology.LocallyConnected
import all Library.ThirdParty.Topology.MetricSpace.Isometry.Basic
import all Library.ThirdParty.Topology.PathComponent
import all Library.ThirdParty.Topology.PiCurry
import all Library.ThirdParty.Topology.Sets.FinTwo
import all Library.ThirdParty.Topology.UnitInterval.Contractible
import all Library.ThirdParty.Topology.WedgeSum
public import Library.MilnorTools.OneMemOfInjective
public import Mathlib
public import Library.ThirdParty.AlgebraicTopology.Cellular.Comparison
public import Library.ThirdParty.AlgebraicTopology.Singular.DiskSphere
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Disk
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Whitehead
public import Library.ThirdParty.Topology.Homotopy.Extension.Ball
public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Compression
public import Library.MilnorTools.FreeOfReduction
public import Library.ThirdParty.Extra.Bouq

@[expose] public section

/-!
# Tools for the extension of an equivariant map over free cells: stable isomorphism and cellular homology

HAND PROOF. `N` is a finite group that acts on CW complexes `X`, `Y` and permutes the relative cells freely.
(1) Algebra. A module is stably free if its sum with some `R^a` is some `R^b`. The kernel of a surjection between stably free modules is stably free, because the surjection splits (`StFree.ker`). So the cycles of a complex of stably free modules that is exact up to the degree `p` are stably free (`stfree_cycles`). `stable_iso`: let `f` be a chain map that induces isomorphisms in homology up to the degree `p`, with the conditions `h2`, `h3` in the degree `p + 1`. The mapping cone is exact up to the degree `p`, so its cycles `Z` are stably free. The map `K_Y ⊕ C_X → Z` is onto with the kernel `K_X`. It splits, so `K_X` and `K_Y` are isomorphic after the addition of free modules, by an isomorphism that extends `f`.
(2) Relative homology of pairs of subsets of a space, with the exact sequence of a triple, naturality and homotopy invariance (`ex_in`, `ex_tot`, `ex_out`, `hm_bd`, `hm_homotopy`), from the library. The homology of consecutive skeleta is free on the classes of the cells (`cell_hom_ext`, `cell_lift`) and 0 in the other degrees (`rel_zero`).
(3) `hur`: if the homotopy groups below the degree `n + 2` are trivial, each class in this degree is the image of the class of the disk under a map that is constant on the boundary (Hurewicz). `mod_cell`: such a map can be added to a given map of a disk, by a change on the inner half of the disk. The boundary values stay, and the class changes by the class of the added map (`half_split`, `split_map`).
(4) Equivariance. The group permutes the classes of the cells (`smul_cl`), so the chain groups are free `ℤ[N]`-modules of finite rank (`chain_free`). A map chosen on one cell of each orbit extends to an equivariant map (`exists_rep`, `spread`, `ext_step`). `CellAct.ext_map`: an equivariant map on the base extends to a cellular equivariant map as long as spheres bound disks in `Y` (`sph_ext`, `sph_ext_sk`).
(5) The skeleta have homology only in the expected degrees (`sk_zero_of`, `top_zero`), and the chain groups have no torsion (`chain_tf`). So the top homology is a primitive subgroup of the top chain group (`jj_prim`). `five` is the five lemma for the map of the pairs (space, base). `chain_inj`, `chain_sur`, `top_two`, `top_three` move this to the cellular chains; these are the hypotheses of `stable_iso`.
(6) `cancel_tw` is the cancellation of free modules for a kernel twisted by a sign character. It has Jacobinski's cancellation theorem as a hypothesis. `wf_of_equiv` gives the homotopy groups and the homology of a wedge of `q`-spheres, `q ≥ 2`.

FIDELITY. This is a support file. It states no printed result of the paper. Jacobinski's theorem is not proved here; it is the named hypothesis `JacobinskiSFC` of `cancel_tw`.
-/

section

open Finset Equiv

open scoped MonoidAlgebra

namespace N3LAT

open N3CANC N3ID

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section Bound

variable {r p n k : ℕ} [NeZero r] {hp : p ∣ r}

/-- the group `G(r,p,n)`: weights one -/
abbrev Grpn (r p n : ℕ) (hp : p ∣ r) : Type := WMon r p n hp fun _ => (1 : ℤ)

/-- positions -/
def Pos (n : ℕ) : Type := Fin n

instance : MulAction (Grpn r p n hp) (Pos n) where
  smul g i := pm g i
  one_smul i := rfl
  mul_smul g h i := rfl

/-- letters: a position with a phase -/
def Let (r n : ℕ) : Type := Fin n × ZMod r

instance : MulAction (Grpn r p n hp) (Let r n) where
  smul g x := (pm g x.1, ph g (pm g x.1) + x.2)
  one_smul x := Prod.ext rfl (zero_add _)
  mul_smul g h x := by
    refine Prod.ext rfl ?_
    change ph (g * h) (pm g (pm h x.1)) + x.2 = ph g (pm g (pm h x.1)) + (ph h (pm h x.1) + x.2)
    rw [ph_mul, Equiv.symm_apply_apply, add_assoc]

variable [Fintype (Grpn r p n hp)]

end Bound

end N3LAT

end

section

namespace N3LAT

open Function

universe u

variable {R : Type u} [Ring R]

/-- `M` is stably free of finite rank. -/
def StFree (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∃ a b : ℕ, Nonempty ((M × (Fin a → R)) ≃ₗ[R] (Fin b → R))

variable {M M' A B C : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- `R^a × R^b = R^(a+b)`. -/
noncomputable def finAdd (R : Type u) [Ring R] (a b : ℕ) : ((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R R).symm.trans (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)

theorem StFree.of_equiv (e : M ≃ₗ[R] M') (h : StFree R M) : StFree R M' := by
  obtain ⟨a, b, ⟨f⟩⟩ := h
  exact ⟨a, b, ⟨(LinearEquiv.prodCongr e.symm (LinearEquiv.refl R _)).trans f⟩⟩

theorem StFree.pi (n : ℕ) : StFree R (Fin n → R) := ⟨0, n + 0, ⟨finAdd R n 0⟩⟩

theorem StFree.prod (h : StFree R M) (h' : StFree R M') : StFree R (M × M') := by
  obtain ⟨a, b, ⟨f⟩⟩ := h; obtain ⟨a', b', ⟨f'⟩⟩ := h'
  exact ⟨a + a', b + b', ⟨(LinearEquiv.prodCongr (LinearEquiv.refl R _) (finAdd R a a').symm).trans
    ((LinearEquiv.prodProdProdComm R M M' _ _).trans ((LinearEquiv.prodCongr f f').trans (finAdd R b b')))⟩⟩

theorem StFree.projective (h : StFree R M) : Module.Projective R M := by
  obtain ⟨a, b, ⟨f⟩⟩ := h
  have : Module.Projective R (M × (Fin a → R)) := Module.Projective.of_equiv f.symm
  exact Module.Projective.of_split (LinearMap.inl R M (Fin a → R)) (LinearMap.fst R M (Fin a → R)) (by ext; rfl)

theorem split_of_surj [Module.Projective R C] (g : B →ₗ[R] C) (hg : Surjective g) :
    ∃ e : (LinearMap.ker g × C) ≃ₗ[R] B, ∀ k : LinearMap.ker g, e (k, 0) = k := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g (LinearMap.id : C →ₗ[R] C) hg
  have hs' : ∀ c, g (s c) = c := fun c => LinearMap.congr_fun hs c
  refine ⟨LinearEquiv.ofBijective ((LinearMap.ker g).subtype.coprod s) ⟨?_, fun b => ?_⟩, fun k => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨k, c⟩ h
    have h' : (k : B) + s c = 0 := h
    have hc : c = 0 := by
      have := congrArg g h'
      rwa [map_add, k.2, hs', zero_add, map_zero] at this
    subst hc
    rw [map_zero, add_zero] at h'
    exact Prod.ext (Subtype.ext h') rfl
  · refine ⟨(⟨b - s (g b), by rw [LinearMap.mem_ker, map_sub, hs', sub_self]⟩, g b), ?_⟩
    change (b - s (g b)) + s (g b) = b
    abel
  · change (k : B) + s 0 = k
    rw [map_zero, add_zero]

theorem StFree.ker (g : B →ₗ[R] C) (hg : Surjective g) (hB : StFree R B) (hC : StFree R C) : StFree R (LinearMap.ker g) := by
  have := hC.projective
  obtain ⟨e, -⟩ := split_of_surj g hg
  obtain ⟨a, b, ⟨f⟩⟩ := hC; obtain ⟨c, d, ⟨h⟩⟩ := hB
  refine ⟨b + c, d + a, ⟨?_⟩⟩
  let K := LinearMap.ker g
  let e1 : (K × (Fin (b + c) → R)) ≃ₗ[R] (K × ((Fin b → R) × (Fin c → R))) := LinearEquiv.prodCongr (LinearEquiv.refl R K) (finAdd R b c).symm
  let e2 : (K × ((Fin b → R) × (Fin c → R))) ≃ₗ[R] (K × ((C × (Fin a → R)) × (Fin c → R))) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R K) (LinearEquiv.prodCongr f.symm (LinearEquiv.refl R (Fin c → R)))
  let e3 : (K × ((C × (Fin a → R)) × (Fin c → R))) ≃ₗ[R] (K × (C × ((Fin a → R) × (Fin c → R)))) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R K) (LinearEquiv.prodAssoc R C (Fin a → R) (Fin c → R))
  let e4 : (K × (C × ((Fin a → R) × (Fin c → R)))) ≃ₗ[R] ((K × C) × ((Fin a → R) × (Fin c → R))) := (LinearEquiv.prodAssoc R K C _).symm
  let e5 : ((K × C) × ((Fin a → R) × (Fin c → R))) ≃ₗ[R] (B × ((Fin c → R) × (Fin a → R))) := LinearEquiv.prodCongr e (LinearEquiv.prodComm R _ _)
  let e6 : (B × ((Fin c → R) × (Fin a → R))) ≃ₗ[R] ((B × (Fin c → R)) × (Fin a → R)) := (LinearEquiv.prodAssoc R B _ _).symm
  let e7 : ((B × (Fin c → R)) × (Fin a → R)) ≃ₗ[R] ((Fin d → R) × (Fin a → R)) := LinearEquiv.prodCongr h (LinearEquiv.refl R (Fin a → R))
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (finAdd R d a)))))))

theorem stfree_cycles (E : ℕ → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] (D : ∀ i, E (i + 1) →ₗ[R] E i) (p : ℕ)
    (hE : ∀ i ≤ p + 1, StFree R (E i)) (h0 : Surjective (D 0)) (hz : ∀ i, i + 1 ≤ p → ∀ x, D i (D (i + 1) x) = 0)
    (hex : ∀ i, i + 1 ≤ p → ∀ x, D i x = 0 → ∃ y, D (i + 1) y = x) : ∀ i ≤ p, StFree R (LinearMap.ker (D i)) := by
  intro i
  induction i with
  | zero => intro _; exact StFree.ker (D 0) h0 (hE 1 (by omega)) (hE 0 (by omega))
  | succ i ih =>
    intro hi
    let g : E (i + 2) →ₗ[R] LinearMap.ker (D i) := LinearMap.codRestrict _ (D (i + 1)) (fun x => hz i hi x)
    have hg : Surjective g := fun x => by
      obtain ⟨y, hy⟩ := hex i hi x.1 x.2
      exact ⟨y, Subtype.ext hy⟩
    have h := StFree.ker g hg (hE (i + 2) (by omega)) (ih (by omega))
    refine h.of_equiv (LinearEquiv.ofEq _ _ ?_)
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The shifted sequence, zero in degree 0. -/
def Sh (C : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | i + 1 => C i

variable (CX CY : ℕ → Type u) [∀ i, AddCommGroup (CX i)] [∀ i, Module R (CX i)] [∀ i, AddCommGroup (CY i)] [∀ i, Module R (CY i)]

instance instShG : ∀ i, AddCommGroup (Sh CX i)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | i + 1 => inferInstanceAs (AddCommGroup (CX i))

instance instShM : ∀ i, Module R (Sh CX i)
  | 0 => { smul := fun _ _ => PUnit.unit, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl, smul_zero := fun _ => rfl,
           smul_add := fun _ _ _ => rfl, add_smul := fun _ _ _ => rfl, zero_smul := fun _ => rfl }
  | i + 1 => inferInstanceAs (Module R (CX i))

variable {CX CY}

/-- `x` is a cycle (no condition in degree 0). -/
def Cycl (d : ∀ i, CX (i + 1) →ₗ[R] CX i) : ∀ i, CX i → Prop
  | 0, _ => True
  | i + 1, x => d i x = 0

/-- The differential of the cone: `(v, a) ↦ (d v + f a, - d a)`. -/
def coneD (dX : ∀ i, CX (i + 1) →ₗ[R] CX i) (dY : ∀ i, CY (i + 1) →ₗ[R] CY i) (f : ∀ i, CX i →ₗ[R] CY i) :
    ∀ i, (CY (i + 1) × Sh CX (i + 1)) →ₗ[R] (CY i × Sh CX i)
  | 0 => LinearMap.prod ((dY 0).coprod (f 0 : Sh CX 1 →ₗ[R] CY 0)) 0
  | i + 1 => LinearMap.prod ((dY (i + 1)).coprod (f (i + 1) : Sh CX (i + 2) →ₗ[R] CY (i + 1)))
      (-((dX i : Sh CX (i + 2) →ₗ[R] Sh CX (i + 1)).comp (LinearMap.snd R _ _)))

theorem coneD_eq_zero (dX : ∀ i, CX (i + 1) →ₗ[R] CX i) (dY : ∀ i, CY (i + 1) →ₗ[R] CY i) (f : ∀ i, CX i →ₗ[R] CY i) :
    ∀ i (v : CY (i + 1)) (a : CX i), coneD dX dY f i (v, a) = 0 ↔ Cycl dX i a ∧ dY i v + f i a = 0
  | 0, v, a => by
      change ((dY 0 v + f 0 a : CY 0), (0 : Sh CX 0)) = 0 ↔ True ∧ _
      rw [Prod.mk_eq_zero]; simp
  | i + 1, v, a => by
      change ((dY (i + 1) v + f (i + 1) a : CY (i + 1)), (-(dX i a) : CX i)) = 0 ↔ dX i a = 0 ∧ _
      rw [Prod.mk_eq_zero, neg_eq_zero, and_comm]

theorem StFree.sh (h : ∀ i, StFree R (CX i)) : ∀ i, StFree R (Sh CX i)
  | 0 => by
      have : Subsingleton (Sh CX 0) := inferInstanceAs (Subsingleton PUnit)
      exact ⟨0, 0, ⟨0⟩⟩
  | i + 1 => h i

theorem stable_iso (p : ℕ) (dX : ∀ i, CX (i + 1) →ₗ[R] CX i) (dY : ∀ i, CY (i + 1) →ₗ[R] CY i) (f : ∀ i, CX i →ₗ[R] CY i)
    (hc : ∀ i x, f i (dX i x) = dY i (f (i + 1) x)) (hX : ∀ i, StFree R (CX i)) (hY : ∀ i, StFree R (CY i))
    (hdX : ∀ i x, dX i (dX (i + 1) x) = 0) (hdY : ∀ i x, dY i (dY (i + 1) x) = 0)
    (hinj : ∀ i ≤ p, ∀ a : CX i, Cycl dX i a → (∃ b, f i a = dY i b) → ∃ c, dX i c = a)
    (hsur : ∀ i ≤ p, ∀ b : CY i, Cycl dY i b → ∃ a, Cycl dX i a ∧ ∃ c, b = f i a + dY i c)
    {KX KY : Type u} [AddCommGroup KX] [Module R KX] [AddCommGroup KY] [Module R KY]
    (jX : KX →ₗ[R] CX (p + 1)) (jY : KY →ₗ[R] CY (p + 1)) (fK : KX →ₗ[R] KY) (hjX : Injective jX) (hjY : Injective jY)
    (hf : ∀ x, jY (fK x) = f (p + 1) (jX x)) (hzX : ∀ x, dX p (jX x) = 0) (hzY : ∀ x, dY p (jY x) = 0)
    (h2 : ∀ z, dX p z = 0 → (∃ y, f (p + 1) z = jY y) → ∃ x, jX x = z)
    (h3 : ∀ y, dY p y = 0 → ∃ z, dX p z = 0 ∧ ∃ k, y = f (p + 1) z + jY k) :
    ∃ (b c : ℕ) (Φ : (KX × (Fin b → R)) ≃ₗ[R] (KY × (Fin c → R))), ∀ x, (Φ (x, 0)).1 = fK x := by
  have hW : StFree R (LinearMap.ker (coneD dX dY f p)) := by
    refine stfree_cycles (fun i => CY i × Sh CX i) (coneD dX dY f) p (fun i _ => (hY i).prod (StFree.sh hX i)) ?_ ?_ ?_ p le_rfl
    · rintro ⟨b, t⟩
      obtain ⟨a, -, c, h⟩ := hsur 0 (Nat.zero_le _) b trivial
      refine ⟨(c, a), ?_⟩
      change ((dY 0 c + f 0 a : CY 0), (0 : Sh CX 0)) = (b, t)
      exact Prod.ext (by rw [h, add_comm]) (Subsingleton.elim (α := PUnit) _ _)
    · rintro i - ⟨v, a⟩
      change CX (i + 1) at a
      change coneD dX dY f i ((dY (i + 1) v + f (i + 1) a : CY (i + 1)), (-(dX i a) : CX i)) = 0
      rw [coneD_eq_zero]
      refine ⟨?_, by rw [map_add, hdY, map_neg, hc]; abel⟩
      cases i with
      | zero => trivial
      | succ i => change dX i (-(dX (i + 1) a)) = 0; rw [map_neg, hdX, neg_zero]
    · rintro i hi ⟨v, a⟩ h
      change CX i at a
      obtain ⟨h1, h2'⟩ := (coneD_eq_zero dX dY f i v a).1 h
      obtain ⟨c, hc'⟩ := hinj i (by omega) a h1 ⟨-v, by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right h2').symm⟩
      obtain ⟨a', ha', c', h'⟩ := hsur (i + 1) hi (v + f (i + 1) c) (by
        change dY i _ = 0; rw [map_add, ← hc, hc', h2'])
      refine ⟨(c', a' - c), ?_⟩
      change ((dY (i + 1) c' + f (i + 1) (a' - c) : CY (i + 1)), (-(dX i (a' - c)) : CX i)) = (v, a)
      refine Prod.ext ?_ ?_
      · change dY (i + 1) c' + f (i + 1) (a' - c) = v
        rw [map_sub, eq_sub_of_add_eq h']; abel
      · change -(dX i (a' - c)) = a
        rw [map_sub, show dX i a' = 0 from ha', hc', zero_sub, neg_neg]
  let ψ : (KY × CX (p + 1)) →ₗ[R] LinearMap.ker (coneD dX dY f p) :=
    LinearMap.codRestrict _ (LinearMap.prod (jY.coprod (f (p + 1))) (-((dX p).comp (LinearMap.snd R _ _)) : _ →ₗ[R] Sh CX (p + 1)))
      (fun yu => by
        obtain ⟨y, u⟩ := yu
        rw [LinearMap.mem_ker]
        change coneD dX dY f p ((jY y + f (p + 1) u : CY (p + 1)), (-(dX p u) : CX p)) = 0
        rw [coneD_eq_zero]
        refine ⟨?_, by rw [map_add, hzY, map_neg, hc]; abel⟩
        cases p with
        | zero => trivial
        | succ i => change dX i (-(dX (i + 1) u)) = 0; rw [map_neg, hdX, neg_zero])
  have hψ : ∀ y u, (ψ (y, u)).1 = ((jY y + f (p + 1) u : CY (p + 1)), (-(dX p u) : CX p)) := fun _ _ => rfl
  have hψs : Surjective ψ := by
    rintro ⟨⟨v, a⟩, h⟩
    change CX p at a
    obtain ⟨h1, h2'⟩ := (coneD_eq_zero dX dY f p v a).1 h
    obtain ⟨c, hc'⟩ := hinj p le_rfl a h1 ⟨-v, by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right h2').symm⟩
    obtain ⟨z, hz, k, hk⟩ := h3 (v + f (p + 1) c) (by rw [map_add, ← hc, hc', h2'])
    refine ⟨(k, z - c), Subtype.ext ?_⟩
    rw [hψ]
    refine Prod.ext ?_ ?_
    · change jY k + f (p + 1) (z - c) = v
      rw [map_sub, eq_sub_of_add_eq hk]; abel
    · change -(dX p (z - c)) = a
      rw [map_sub, hz, hc', zero_sub, neg_neg]
  let κ : KX ≃ₗ[R] LinearMap.ker ψ := LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (LinearMap.prod fK (-jX)) (fun x => by
      rw [LinearMap.mem_ker]; refine Subtype.ext ?_
      change (ψ (fK x, -jX x)).1 = 0
      rw [hψ, hf, map_neg, map_neg, hzX, neg_zero, neg_zero, add_neg_cancel]; rfl)) (by
    refine ⟨fun x x' h => ?_, ?_⟩
    · have h1 := congrArg (fun t : LinearMap.ker ψ => (t : KY × CX (p + 1)).2) h
      have h2 : -jX x = -jX x' := h1
      exact hjX (neg_injective h2)
    · rintro ⟨⟨y, u⟩, h⟩
      have h1 := congrArg Subtype.val (LinearMap.mem_ker.1 h)
      rw [hψ] at h1
      have h1a : jY y + f (p + 1) u = 0 := congrArg Prod.fst h1
      have h1b : -(dX p u) = 0 := congrArg Prod.snd h1
      obtain ⟨x, hx⟩ := h2 u (neg_eq_zero.1 h1b) ⟨-y, by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right h1a).symm⟩
      refine ⟨-x, Subtype.ext (Prod.ext (hjY ?_) ?_)⟩
      · change jY (fK (-x)) = jY y
        rw [hf, map_neg, map_neg, hx]; exact neg_eq_of_add_eq_zero_left h1a
      · change -jX (-x) = u
        rw [map_neg, neg_neg, hx])
  have := hW.projective
  obtain ⟨e, he⟩ := split_of_surj ψ hψs
  obtain ⟨a, b, ⟨w⟩⟩ := hW
  obtain ⟨a', b', ⟨w'⟩⟩ := hX (p + 1)
  let t : ((LinearMap.ker (coneD dX dY f p) × (Fin a → R)) × (Fin a' → R)) ≃ₗ[R] (Fin (b + a') → R) :=
    (LinearEquiv.prodCongr w (LinearEquiv.refl R _)).trans (finAdd R b a')
  let e1 : (KX × LinearMap.ker (coneD dX dY f p)) ≃ₗ[R] (KY × CX (p + 1)) := (LinearEquiv.prodCongr κ (LinearEquiv.refl R _)).trans e
  have he1 : ∀ x, (e1 (x, 0)).1 = fK x := fun x => by
    change (e (κ x, 0)).1 = _
    rw [he]; rfl
  let Φ : (KX × (Fin (b + a') → R)) ≃ₗ[R] (KY × (Fin (b' + a) → R)) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl R KX) t.symm).trans <|
    (LinearEquiv.prodCongr (LinearEquiv.refl R KX) (LinearEquiv.prodAssoc R _ _ _)).trans <|
    (LinearEquiv.prodAssoc R KX _ _).symm.trans <|
    (LinearEquiv.prodCongr e1 (LinearEquiv.prodComm R _ _)).trans <|
    (LinearEquiv.prodAssoc R KY _ _).trans <|
    LinearEquiv.prodCongr (LinearEquiv.refl R KY) ((LinearEquiv.prodAssoc R _ _ _).symm.trans
      ((LinearEquiv.prodCongr w' (LinearEquiv.refl R _)).trans (finAdd R b' a)))
  refine ⟨b + a', b' + a, Φ, fun x => ?_⟩
  have h0 : t.symm 0 = 0 := map_zero _
  change (e1 (x, (t.symm 0).1.1)).1 = _
  rw [h0]; exact he1 x

end N3LAT

end

section

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function

abbrev Rz : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- `H_k(B, A; ℤ)` for subsets `A ⊆ B` of a space. -/
def Hp (k : ℕ) {A B : Set X} (h : A ⊆ B) : Type := ((TopPair.ofInclusion (X := TopCat.of X) h).singularHomology Rz k : ModuleCat.{0} ℤ)

noncomputable instance (k : ℕ) {A B : Set X} (h : A ⊆ B) : AddCommGroup (Hp k h) :=
  inferInstanceAs (AddCommGroup ((TopPair.ofInclusion (X := TopCat.of X) h).singularHomology Rz k : ModuleCat.{0} ℤ))

/-- An element of a `ModuleCat` hom as an additive map. -/
noncomputable def ah {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : M →+ N := f.hom.toAddMonoidHom

theorem ah_comp {M N P : ModuleCat.{0} ℤ} (f : M ⟶ N) (g : N ⟶ P) (x : M) : ah (f ≫ g) x = ah g (ah f x) := rfl

/-- The map of pairs given by a map, continuous on `B`, with `f(B) ⊆ B'`, `f(A) ⊆ A'`. -/
def pm {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (f : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B') (hA : MapsTo f A A') :
    TopPair.ofInclusion (X := TopCat.of X) h ⟶ TopPair.ofInclusion (X := TopCat.of Y) h' :=
  TopPair.ofInclusionMap h h' ⟨hB.restrict, hc.mapsToRestrict hB⟩ (fun _ hx => hA hx)

/-- The induced map in homology. -/
noncomputable def hm (k : ℕ) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (f : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B')
    (hA : MapsTo f A A') : Hp k h →+ Hp k h' :=
  ah (TopPair.singularHomologyMap (pm h h' f hc hB hA) Rz k)

theorem hm_comp (k : ℕ) {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z} {h : A ⊆ B} {h' : A' ⊆ B'} {h'' : A'' ⊆ B''}
    (f : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B') (hA : MapsTo f A A')
    (g : Y → Z) (hc' : ContinuousOn g B') (hB' : MapsTo g B' B'') (hA' : MapsTo g A' A'')
    (fg : X → Z) (hc'' : ContinuousOn fg B) (hB'' : MapsTo fg B B'') (hA'' : MapsTo fg A A'') (hfg : ∀ x ∈ B, fg x = g (f x)) (x : Hp k h) :
    hm k h' h'' g hc' hB' hA' (hm k h h' f hc hB hA x) = hm k h h'' fg hc'' hB'' hA'' x := by
  have e : pm h h'' fg hc'' hB'' hA'' = pm h h' f hc hB hA ≫ pm h' h'' g hc' hB' hA' := by
    apply TopPair.hom_ext_of_fst
    ext y
    exact Subtype.ext (hfg y.1 y.2)
  unfold hm
  rw [e, TopPair.singularHomologyMap_comp]; rfl

theorem hm_congr (k : ℕ) {A B : Set X} {A' B' : Set Y} {h : A ⊆ B} {h' : A' ⊆ B'} (f f' : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B')
    (hA : MapsTo f A A') (hc' : ContinuousOn f' B) (hB' : MapsTo f' B B') (hA' : MapsTo f' A A') (he : ∀ x ∈ B, f x = f' x) (x : Hp k h) :
    hm k h h' f hc hB hA x = hm k h h' f' hc' hB' hA' x := by
  have e : pm h h' f hc hB hA = pm h h' f' hc' hB' hA' := by
    apply TopPair.hom_ext_of_fst
    ext y
    exact Subtype.ext (he y.1 y.2)
  unfold hm; rw [e]

theorem hm_id (k : ℕ) {A B : Set X} {h h' : A ⊆ B} (f : X → X) (hc : ContinuousOn f B) (hB : MapsTo f B B) (hA : MapsTo f A A) (he : ∀ x ∈ B, f x = x)
    (x : Hp k h) : hm k h h' f hc hB hA x = x := by
  have e : pm h h' f hc hB hA = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    ext y
    exact Subtype.ext (he y.1 y.2)
  unfold hm; rw [e, TopPair.singularHomologyMap_id]; rfl

/-- Inclusion of pairs. -/
noncomputable def ic (k : ℕ) {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hB : B ⊆ B') (hA : A ⊆ A') : Hp k h →+ Hp k h' :=
  hm k h h' id continuousOn_id (fun _ hx => hB hx) (fun _ hx => hA hx)

theorem ic_ic (k : ℕ) {A B A' B' A'' B'' : Set X} {h : A ⊆ B} {h' : A' ⊆ B'} {h'' : A'' ⊆ B''} (hB : B ⊆ B') (hA : A ⊆ A') (hB' : B' ⊆ B'') (hA' : A' ⊆ A'')
    (x : Hp k h) : ic k h' h'' hB' hA' (ic k h h' hB hA x) = ic k h h'' (hB.trans hB') (hA.trans hA') x :=
  hm_comp k _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) x

theorem ic_self (k : ℕ) {A B : Set X} {h h' : A ⊆ B} (hB : B ⊆ B) (hA : A ⊆ A) (x : Hp k h) : ic k h h' hB hA x = x :=
  hm_id k _ _ _ _ (fun _ _ => rfl) x

/-- The boundary map of the triple `A ⊆ B ⊆ C`. -/
noncomputable def bd (k : ℕ) {A B C : Set X} (h : A ⊆ B) (h' : B ⊆ C) : Hp (k + 1) h' →+ Hp k h :=
  ah ((TopTriple.ofInclusions (X := TopCat.of X) h h').singularHomologyδ Rz (k + 1) k rfl)

section exact

variable (k : ℕ) {A B C : Set X} (h : A ⊆ B) (h' : B ⊆ C)

theorem pm_inner : pm h (h.trans h') id continuousOn_id (fun _ hx => h' hx) (fun _ hx => hx) =
    TopTriple.innerToTotal.app (TopTriple.ofInclusions (X := TopCat.of X) h h') := by
  apply TopPair.hom_ext_of_fst; ext y; rfl

theorem pm_outer : pm (h.trans h') h' id continuousOn_id (fun _ hx => hx) (fun _ hx => h hx) =
    TopTriple.totalToOuter.app (TopTriple.ofInclusions (X := TopCat.of X) h h') := by
  apply TopPair.hom_ext_of_fst; ext y; rfl

theorem ex_in (z : Hp k h) : ic k h (h.trans h') h' subset_rfl z = 0 ↔ ∃ w : Hp (k + 1) h', bd k h h' w = z := by
  have := (ShortComplex.ab_exact_iff_function_exact _).1
    ((TopTriple.singularHomology_exact_inner (TopTriple.ofInclusions (X := TopCat.of X) h h') Rz (k + 1) k rfl).map (forget₂ (ModuleCat ℤ) Ab)) z
  unfold ic hm
  rw [pm_inner]
  exact this

theorem ex_tot (z : Hp k (h.trans h')) : ic k (h.trans h') h' subset_rfl h z = 0 ↔ ∃ w : Hp k h, ic k h (h.trans h') h' subset_rfl w = z := by
  have := (ShortComplex.ab_exact_iff_function_exact _).1
    ((TopTriple.singularHomology_exact_total (TopTriple.ofInclusions (X := TopCat.of X) h h') Rz k).map (forget₂ (ModuleCat ℤ) Ab)) z
  unfold ic hm
  rw [pm_outer, pm_inner]
  exact this

theorem ex_out (z : Hp (k + 1) h') : bd k h h' z = 0 ↔ ∃ w : Hp (k + 1) (h.trans h'), ic (k + 1) (h.trans h') h' subset_rfl h w = z := by
  have := (ShortComplex.ab_exact_iff_function_exact _).1
    ((TopTriple.singularHomology_exact_outer (TopTriple.ofInclusions (X := TopCat.of X) h h') Rz (k + 1) k rfl).map (forget₂ (ModuleCat ℤ) Ab)) z
  unfold ic hm
  rw [pm_outer]
  exact this

theorem out_zero (z : Hp 0 h') : ∃ w : Hp 0 (h.trans h'), ic 0 (h.trans h') h' subset_rfl h w = z := by
  unfold ic hm
  rw [pm_outer]
  have : Epi (TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions (X := TopCat.of X) h h')) Rz 0) := by infer_instance
  exact (ModuleCat.epi_iff_surjective _).1 this z

end exact

/-- Naturality of the boundary map. -/
theorem hm_bd (k : ℕ) {A B C : Set X} {A' B' C' : Set Y} (h : A ⊆ B) (h' : B ⊆ C) (g : A' ⊆ B') (g' : B' ⊆ C') (f : X → Y) (hc : ContinuousOn f C)
    (hC : MapsTo f C C') (hB : MapsTo f B B') (hA : MapsTo f A A') (z : Hp (k + 1) h') :
    hm k h g f (hc.mono h') hB hA (bd k h h' z) = bd k g g' (hm (k + 1) h' g' f hc hC hB z) := by
  let φ : TopTriple.ofInclusions (X := TopCat.of X) h h' ⟶ TopTriple.ofInclusions (X := TopCat.of Y) g g' :=
    TopTriple.homMk (TopCat.ofHom ⟨hA.restrict, (hc.mono (h.trans h')).mapsToRestrict hA⟩) (TopCat.ofHom ⟨hB.restrict, (hc.mono h').mapsToRestrict hB⟩)
      (TopCat.ofHom ⟨hC.restrict, hc.mapsToRestrict hC⟩) rfl rfl
  have e := TopTriple.singularHomologyδ_naturality φ Rz (k + 1) k rfl
  have e1 : TopTriple.innerPair.map φ = pm h g f (hc.mono h') hB hA := by apply TopPair.hom_ext_of_fst; ext y; rfl
  have e2 : TopTriple.outerPair.map φ = pm h' g' f hc hC hB := by apply TopPair.hom_ext_of_fst; ext y; rfl
  rw [e1, e2] at e
  exact congrArg (fun t => ah t z) e

theorem sub_of_isZero {k : ℕ} {A B : Set X} {h : A ⊆ B} (H : Limits.IsZero ((TopPair.ofInclusion (X := TopCat.of X) h).singularHomology Rz k)) :
    ∀ z : Hp k h, z = 0 := by
  intro z
  have := ModuleCat.subsingleton_of_isZero H
  exact Subsingleton.elim (α := ((TopPair.ofInclusion (X := TopCat.of X) h).singularHomology Rz k : ModuleCat.{0} ℤ)) z 0

/-- A homotopy of maps of pairs gives the same map. -/
theorem hm_homotopy (k : ℕ) {A B : Set X} {A' B' : Set Y} {h : A ⊆ B} {h' : A' ⊆ B'} (f f' : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B')
    (hA : MapsTo f A A') (hc' : ContinuousOn f' B) (hB' : MapsTo f' B B') (hA' : MapsTo f' A A') (F : unitInterval × X → Y)
    (hF : ContinuousOn F (univ ×ˢ B)) (h0 : ∀ x ∈ B, F (0, x) = f x) (h1 : ∀ x ∈ B, F (1, x) = f' x)
    (hFB : ∀ t, ∀ x ∈ B, F (t, x) ∈ B') (hFA : ∀ t, ∀ x ∈ A, F (t, x) ∈ A') (x : Hp k h) :
    hm k h h' f hc hB hA x = hm k h h' f' hc' hB' hA' x := by
  let G : (⟨hB.restrict, hc.mapsToRestrict hB⟩ : C(B, B')).Homotopy ⟨hB'.restrict, hc'.mapsToRestrict hB'⟩ :=
    { toFun := fun p => ⟨F (p.1, p.2.1), hFB p.1 _ p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hF.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, p.2.2⟩)
      map_zero_left := fun y => Subtype.ext (h0 y.1 y.2)
      map_one_left := fun y => Subtype.ext (h1 y.1 y.2) }
  have e := (TopPair.ofInclusionHomotopy (hst := h) (hst' := h') (X := TopCat.of X) (Y := TopCat.of Y) G (fun t y hy => hFA t _ hy)).congr_singularHomologyMap Rz k
  exact congrArg (fun t => ah t x) e

end N3LAT

end

section

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex

theorem hsb (n : ℕ) : sphere (0 : Fin n → ℝ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall

def mkh {M N : ModuleCat.{0} ℤ} (φ : M →+ N) : M ⟶ N := ModuleCat.ofHom
  { toFun := φ, map_add' := map_add φ, map_smul' := fun n x => by simpa using map_intCast_smul φ ℤ ℤ n x }

/-- one disk pair in the form of sets -/
def projPair (n : ℕ) : sigmaDiskPair Unit n ⟶ TopPair.ofInclusion (X := TopCat.of (Fin n → ℝ)) (hsb n) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p => p.2, continuous_sigma fun _ => continuous_id⟩)
    (TopCat.ofHom ⟨fun p => ⟨p.1.2.1, mem_sphere_zero_iff_norm.2 p.2⟩,
      (continuous_subtype_val.comp ((continuous_sigma fun _ => continuous_id : Continuous fun p : (Σ _ : Unit, closedBall (0 : Fin n → ℝ) 1) => p.2).comp continuous_subtype_val)).subtype_mk _⟩) (by ext; rfl)

/-- the disk pair of the library mapped onto (closed ball, sphere) of `Fin n → ℝ` -/
noncomputable def qPair (n : ℕ) : diskBoundaryPair.{0} n ⟶ TopPair.ofInclusion (X := TopCat.of (Fin n → ℝ)) (hsb n) :=
  TopPair.sigmaι (fun _ : Unit => diskBoundaryPair.{0} n) () ≫ (sigmaDiskBoundaryPairIso Unit n).hom ≫ projPair n

/-- the generator of the homology of the library disk pair -/
noncomputable def u0 (n : ℕ) : ((diskBoundaryPair.{0} n).singularHomology Rz n : ModuleCat.{0} ℤ) := (singularHomologyDiskBoundaryPairIso Rz n).inv.hom (1 : ℤ)

/-- the class of the disk in `H_n(D^n, S^{n-1})` -/
noncomputable def u (n : ℕ) : Hp n (hsb n) := ah (TopPair.singularHomologyMap (qPair n) Rz n) (u0 n)

section cells

variable {X : Type} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

variable (C) in
/-- the `n`-th step of the filtration by skeleta: base and cells of dimension `< n` -/
abbrev Sk (n : ℕ) : Set X := (skeletonLT C (n : ℕ∞) : Set X)

variable (C) in
theorem sk_succ (n : ℕ) : Sk C n ⊆ Sk C (n + 1) := skeletonLT_subset_skeletonLT_succ C n

theorem cell_ball (n : ℕ) (j : cell C n) : MapsTo (map n j) (closedBall 0 1) (Sk C (n + 1)) := fun _ hy =>
  map_mem_skeletonLT_succ j (mem_closedBall_zero_iff.1 hy)

theorem cell_sph (n : ℕ) (j : cell C n) : MapsTo (map n j) (sphere 0 1) (Sk C n) := fun y hy =>
  cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩

/-- the class of a cell -/
noncomputable def cl (n : ℕ) (j : cell C n) : Hp n (sk_succ C n) := hm n (hsb n) (sk_succ C n) (map n j) (continuousOn n j) (cell_ball n j) (cell_sph n j) (u n)

theorem pair_fac (n : ℕ) (j : cell C n) : TopPair.sigmaι (fun _ ↦ diskBoundaryPair.{0} n) j ≫ (sigmaDiskBoundaryPairIso (cell C n) n).hom ≫ characteristicPairMap C n =
    qPair n ≫ pm (hsb n) (sk_succ C n) (map n j) (continuousOn n j) (cell_ball n j) (cell_sph n j) := by
  apply TopPair.hom_ext_of_fst
  ext y
  apply Subtype.ext
  rfl

theorem ah_iso_apply (n : ℕ) (j : cell C n) : cl n j = ah (cellularChainGroupIso C Rz n).inv (ah (Limits.Sigma.ι (fun _ : cell C n ↦ Rz) j) (1 : ℤ)) := by
  have h := ι_cellularChainGroupIso_inv C Rz n j
  rw [pair_fac, TopPair.singularHomologyMap_comp] at h
  exact (congrArg (fun t => ah t (1 : ℤ)) h).symm

theorem cell_hom_ext (n : ℕ) {G : Type} [AddCommGroup G] (φ ψ : Hp n (sk_succ C n) →+ G) (h : ∀ j : cell C n, φ (cl n j) = ψ (cl n j)) : φ = ψ := by
  let φ' : cellularChainGroup C Rz n ⟶ ModuleCat.of ℤ G := mkh (M := cellularChainGroup C Rz n) (N := ModuleCat.of ℤ G) φ
  let ψ' : cellularChainGroup C Rz n ⟶ ModuleCat.of ℤ G := mkh (M := cellularChainGroup C Rz n) (N := ModuleCat.of ℤ G) ψ
  have e : (cellularChainGroupIso C Rz n).inv ≫ φ' = (cellularChainGroupIso C Rz n).inv ≫ ψ' := by
    apply Limits.Sigma.hom_ext
    intro j
    ext
    have := h j
    rw [ah_iso_apply] at this
    exact this
  have e' : φ' = ψ' := (cancel_epi _).1 e
  exact AddMonoidHom.ext fun x => congrArg (fun t => ah t x) e'

theorem cell_lift (n : ℕ) {G : Type} [AddCommGroup G] (a : cell C n → G) : ∃ φ : Hp n (sk_succ C n) →+ G, ∀ j : cell C n, φ (cl n j) = a j := by
  let d : (∐ fun _ : cell C n ↦ Rz) ⟶ ModuleCat.of ℤ G := Limits.Sigma.desc fun j => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ G (a j))
  refine ⟨ah ((cellularChainGroupIso C Rz n).hom ≫ d), fun j => ?_⟩
  have e : Limits.Sigma.ι (fun _ : cell C n ↦ Rz) j ≫ (cellularChainGroupIso C Rz n).inv ≫ (cellularChainGroupIso C Rz n).hom ≫ d =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ G (a j)) := by
    rw [Iso.inv_hom_id_assoc, Limits.Sigma.ι_comp_desc]
  rw [ah_iso_apply]
  have e' := congrArg (fun t => ah t (1 : ℤ)) e
  have e1 : ah (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ G (a j))) (1 : ℤ) = a j := one_smul ℤ (a j)
  rw [ah_comp, ah_comp, e1] at e'
  exact e'

theorem rel_zero (n k : ℕ) (hk : k ≠ n) (z : Hp k (sk_succ C n)) : z = 0 := by
  refine sub_of_isZero ?_ z
  refine Limits.IsZero.of_iso (isZero_singularHomology_sigmaDiskPair_of_ne Rz (cell C n) hk) ?_
  exact (asIso ((sigmaDiskPair (cell C n) n).singularHomologyMap (characteristicPairMap C n) Rz k)).symm

end cells

section hur

variable {Y : Type} [TopologicalSpace Y]

/-- **Hurewicz, surjectivity with disks.** -/
theorem hur (n : ℕ) (y : Y) (hY : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y y)) (c : Hp (n + 2) (subset_univ ({y} : Set Y))) :
    ∃ (ψ : (Fin (n + 2) → ℝ) → Y) (hc : ContinuousOn ψ (closedBall 0 1)) (hs : ∀ x ∈ sphere (0 : Fin (n + 2) → ℝ) 1, ψ x = y),
      hm (n + 2) (hsb _) (subset_univ ({y} : Set Y)) ψ hc (mapsTo_univ _ _) hs (u (n + 2)) = c := by
  classical
  let R := Rz
  let J := (TopPair.ofInclusionIsoOfSubset (X := TopCat.of Y) (subset_univ ({y} : Set Y)) (fun x => mem_univ x) (s₀ := {y}) (fun x => Iff.rfl))
  let I := singularHomologyIsoOfSubsetSingleton Rz (n + 1) y
  obtain ⟨a, ha⟩ := (HomotopyGroup.bijective_hurewicz hY).2 (ah I.inv (ah (TopPair.singularHomologyMap J.hom Rz (n + 2)) c))
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  let ψ : (Fin (n + 2) → ℝ) → Y := fun x => if h : x ∈ closedBall (0 : Fin (n + 2) → ℝ) 1 then p ((cubeHomeomorphClosedBall (Fin (n + 2))).symm ⟨x, h⟩) else y
  have hψ : ∀ x : closedBall (0 : Fin (n + 2) → ℝ) 1, ψ x = p ((cubeHomeomorphClosedBall (Fin (n + 2))).symm x) := fun x => dite_eq_left x.2
  have hc : ContinuousOn ψ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (p.1.continuous.comp (cubeHomeomorphClosedBall (Fin (n + 2))).symm.continuous).congr fun x => ?_
    exact (hψ x).symm
  have hs : ∀ x ∈ sphere (0 : Fin (n + 2) → ℝ) 1, ψ x = y := by
    intro x hx
    rw [hψ ⟨x, sphere_subset_closedBall hx⟩]
    refine p.2 _ ((norm_cubeHomeomorphClosedBall_eq_one_iff _).1 ?_)
    rw [Homeomorph.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 hx
  refine ⟨ψ, hc, hs, ?_⟩
  have e1 : qPair (n + 2) ≫ pm (hsb _) (subset_univ ({y} : Set Y)) ψ hc (mapsTo_univ _ _) hs ≫ J.hom =
      diskBoundaryPairToCube.{0} (n + 2) ≫ GenLoop.toCubeBoundaryPairHom p := by
    apply TopPair.hom_ext_of_fst
    ext z
    exact hψ (diskHomeomorphClosedBall (n + 2) z)
  have e2 := congrArg (fun t => ah t (u0 (n + 2))) (congrArg (fun t => TopPair.singularHomologyMap t Rz (n + 2)) e1)
  simp only [TopPair.singularHomologyMap_comp] at e2
  have e3 := congrArg (fun t => ah t (1 : ℤ)) (GenLoop.hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom Rz p)
  rw [singularHomologyCubeBoundaryPairIso_inv] at e3
  have e4 : ah I.hom (ah I.inv (ah (TopPair.singularHomologyMap J.hom Rz (n + 2)) c)) = ah (TopPair.singularHomologyMap J.hom Rz (n + 2)) c := by
    rw [← ah_comp, I.inv_hom_id]; rfl
  have e5 : ah (TopPair.singularHomologyMap J.hom Rz (n + 2)) (hm (n + 2) (hsb _) (subset_univ ({y} : Set Y)) ψ hc (mapsTo_univ _ _) hs (u (n + 2))) =
      ah (TopPair.singularHomologyMap J.hom Rz (n + 2)) c := by
    refine Eq.trans e2 (Eq.trans e3.symm ?_)
    refine Eq.trans ?_ e4
    exact congrArg (ah I.hom) ha
  have e6 : TopPair.singularHomologyMap J.hom Rz (n + 2) ≫ TopPair.singularHomologyMap J.inv Rz (n + 2) = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, J.hom_inv_id, TopPair.singularHomologyMap_id]
  have e7 := congrArg (ah (TopPair.singularHomologyMap J.inv Rz (n + 2))) e5
  have e8 : ∀ t, ah (TopPair.singularHomologyMap J.inv Rz (n + 2)) (ah (TopPair.singularHomologyMap J.hom Rz (n + 2)) t) = t := fun t => by
    rw [← ah_comp, e6]; rfl
  exact (e8 _).symm.trans (e7.trans (e8 c))

end hur

end N3LAT

end

section

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric

section gen

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem refl_zero (k : ℕ) {A : Set X} (h : A ⊆ A) (z : Hp k h) : z = 0 := by
  have h1 := (ex_tot k h h z).2 ⟨z, ic_self k _ _ z⟩
  rwa [ic_self] at h1

/-- a constant map is zero in relative homology when the constant lies in the smaller set -/
theorem hm_const (k : ℕ) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (f : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B')
    (hA : MapsTo f A A') (y : Y) (hy : y ∈ A') (hf : ∀ x ∈ B, f x = y) (z : Hp k h) : hm k h h' f hc hB hA z = 0 := by
  have h1 : MapsTo f B {y} := fun x hx => hf x hx
  have := hm_comp k (h := h) (h' := (subset_rfl : ({y} : Set Y) ⊆ {y})) (h'' := h') f hc h1 (fun x hx => h1 (h hx)) id continuousOn_id
    (fun x hx => by rw [mem_singleton_iff.1 hx]; exact h' hy) (fun x hx => by rw [mem_singleton_iff.1 hx]; exact hy) f hc hB hA (fun _ _ => rfl) z
  refine this.symm.trans ?_
  exact (congrArg _ (refl_zero k _ _)).trans (map_zero _)

theorem hm_ic {Z : Type} [TopologicalSpace Z] (k : ℕ) {A B A' B' : Set X} {A'' B'' : Set Z} {h : A ⊆ B} {h' : A' ⊆ B'} {h'' : A'' ⊆ B''} (hB : B ⊆ B') (hA : A ⊆ A') (g : X → Z) (hc : ContinuousOn g B')
    (hB' : MapsTo g B' B'') (hA' : MapsTo g A' A'') (x : Hp k h) :
    hm k h' h'' g hc hB' hA' (ic k h h' hB hA x) = hm k h h'' g (hc.mono hB) (fun _ hx => hB' (hB hx)) (fun _ hx => hA' (hA hx)) x :=
  hm_comp k id continuousOn_id (fun _ hx => hB hx) (fun _ hx => hA hx) g hc hB' hA' g (hc.mono hB) _ _ (fun _ _ => rfl) x

theorem ic_hm {Z : Type} [TopologicalSpace Z] (k : ℕ) {A B : Set X} {A' B' A'' B'' : Set Z} {h : A ⊆ B} {h' : A' ⊆ B'} {h'' : A'' ⊆ B''} (g : X → Z) (hc : ContinuousOn g B)
    (hB' : MapsTo g B B') (hA' : MapsTo g A A') (hB : B' ⊆ B'') (hA : A' ⊆ A'') (x : Hp k h) :
    ic k h' h'' hB hA (hm k h h' g hc hB' hA' x) = hm k h h'' g hc (fun _ hx => hB (hB' hx)) (fun _ hx => hA (hA' hx)) x :=
  hm_comp k g hc hB' hA' id continuousOn_id (fun _ hx => hB hx) (fun _ hx => hA hx) g hc _ _ (fun _ _ => rfl) x

end gen

variable {m : ℕ}

def vv (m : ℕ) : Fin (m + 1) → ℝ := fun _ => 1

theorem vv_norm : ‖vv m‖ = 1 := (pi_norm_const (1 : ℝ)).trans norm_one

/-- cut-off -/
noncomputable def lam (x : Fin (m + 1) → ℝ) : ℝ := min 1 (2 - 2 * ‖x‖)

theorem lam_cont : Continuous (lam (m := m)) := by unfold lam; fun_prop

theorem lam_le (x : Fin (m + 1) → ℝ) : lam x ≤ 1 := min_le_left _ _

theorem lam_nonneg {x : Fin (m + 1) → ℝ} (h : ‖x‖ ≤ 1) : 0 ≤ lam x := le_min zero_le_one (by linarith)

theorem lam_half {x : Fin (m + 1) → ℝ} (h : ‖x‖ ≤ 1 / 2) : lam x = 1 := min_eq_left (by linarith)

theorem lam_one {x : Fin (m + 1) → ℝ} (h : ‖x‖ = 1) : lam x = 0 := by unfold lam; rw [h]; norm_num

/-- the push of the disk: the inner half goes to the corner, the boundary is fixed -/
noncomputable def push (t : ℝ) (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := (1 - t * lam x) • x + (t * lam x) • vv m

theorem push_cont : Continuous fun p : ℝ × (Fin (m + 1) → ℝ) => push p.1 p.2 := by
  have := lam_cont (m := m)
  unfold push; fun_prop

theorem push_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {x : Fin (m + 1) → ℝ} (hx : x ∈ closedBall (0 : Fin (m + 1) → ℝ) 1) : push t x ∈ closedBall (0 : Fin (m + 1) → ℝ) 1 := by
  have hx' := mem_closedBall_zero_iff.1 hx
  have h2 := mul_nonneg h0 (lam_nonneg hx')
  have h3 : t * lam x ≤ 1 := by nlinarith [lam_le x, lam_nonneg hx']
  exact (convex_closedBall (0 : Fin (m + 1) → ℝ) 1) hx (mem_closedBall_zero_iff.2 vv_norm.le) (by linarith) h2 (by ring)

theorem push_zero (x : Fin (m + 1) → ℝ) : push 0 x = x := by simp [push]

theorem push_sph (t : ℝ) {x : Fin (m + 1) → ℝ} (h : ‖x‖ = 1) : push t x = x := by simp [push, lam_one h]

theorem push_half {x : Fin (m + 1) → ℝ} (h : ‖x‖ ≤ 1 / 2) : push 1 x = vv m := by simp [push, lam_half h]

/-- outer shell -/
def AA (m : ℕ) : Set (Fin (m + 1) → ℝ) := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- two spheres -/
def SS (m : ℕ) : Set (Fin (m + 1) → ℝ) := {x | ‖x‖ = 1 ∨ ‖x‖ = 1 / 2}

theorem hSA : SS m ⊆ AA m := by rintro x (h | h) <;> constructor <;> rw [h] <;> norm_num

theorem hAb : AA m ⊆ closedBall 0 1 := fun _ hx => mem_closedBall_zero_iff.2 hx.2

theorem hsS : sphere (0 : Fin (m + 1) → ℝ) 1 ⊆ SS m := fun _ hx => Or.inl (mem_sphere_zero_iff_norm.1 hx)

theorem hhb : MapsTo (fun x : Fin (m + 1) → ℝ => (1 / 2 : ℝ) • x) (closedBall 0 1) (closedBall 0 1) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx ⊢; rw [norm_smul]; norm_num; linarith

theorem hhs : MapsTo (fun x : Fin (m + 1) → ℝ => (1 / 2 : ℝ) • x) (sphere 0 1) (SS m) := by
  intro x hx
  refine Or.inr ?_
  rw [norm_smul, mem_sphere_zero_iff_norm.1 hx]; norm_num

theorem hhc : ContinuousOn (fun x : Fin (m + 1) → ℝ => (1 / 2 : ℝ) • x) (closedBall 0 1) := by fun_prop

theorem half_split (z : Hp (m + 1) (hsb (m + 1))) : ∃ w : Hp (m + 1) (hSA (m := m)),
    ic (m + 1) hSA (hSA.trans hAb) hAb subset_rfl w =
      hm (m + 1) (hsb (m + 1)) (hSA.trans hAb) (fun x => (1 / 2 : ℝ) • x) hhc hhb hhs z - ic (m + 1) (hsb (m + 1)) (hSA.trans hAb) subset_rfl hsS z := by
  refine (ex_tot (m + 1) hSA hAb _).1 ?_
  rw [map_sub, sub_eq_zero, ic_ic, ic_hm]
  refine hm_homotopy (m + 1) _ _ _ _ _ _ _ _ (fun p => (1 / 2 + (p.1 : ℝ) / 2) • p.2) (by fun_prop) ?_ ?_ ?_ ?_ z
  · intro x _; simp
  · intro x _; simp only [Icc.coe_one]; norm_num
  · intro t x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h0 := t.2.1; have h1 := t.2.2
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg x]
  · intro t x hx
    have h0 := t.2.1; have h1 := t.2.2
    have : ‖(1 / 2 + (t : ℝ) / 2) • x‖ = 1 / 2 + (t : ℝ) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.1 hx, mul_one]
    constructor <;> rw [this] <;> linarith

variable {Y : Type} [TopologicalSpace Y]

theorem split_map (z : Hp (m + 1) (hsb (m + 1))) (w : Hp (m + 1) (hSA (m := m)))
    (hw : ic (m + 1) hSA (hSA.trans hAb) hAb subset_rfl w =
      hm (m + 1) (hsb (m + 1)) (hSA.trans hAb) (fun x => (1 / 2 : ℝ) • x) hhc hhb hhs z - ic (m + 1) (hsb (m + 1)) (hSA.trans hAb) subset_rfl hsS z)
    (B : Set Y) (g : (Fin (m + 1) → ℝ) → Y) (hg : ContinuousOn g (closedBall 0 1)) (hgS : MapsTo g (SS m) B) :
      hm (m + 1) (hsb _) (subset_univ B) g hg (mapsTo_univ _ _) (fun _ hx => hgS (hsS hx)) z =
      hm (m + 1) (hsb _) (subset_univ B) (fun x => g ((1 / 2 : ℝ) • x)) (hg.comp hhc hhb) (mapsTo_univ _ _) (fun _ hx => hgS (hhs hx)) z -
      hm (m + 1) hSA (subset_univ B) g (hg.mono hAb) (mapsTo_univ _ _) hgS w := by
  have h := congrArg (hm (m + 1) (hSA.trans hAb) (subset_univ B) g hg (mapsTo_univ _ _) hgS) hw
  rw [map_sub, hm_ic, hm_ic] at h
  have e2 : hm (m + 1) (hSA.trans hAb) (subset_univ B) g hg (mapsTo_univ _ _) hgS (hm (m + 1) (hsb (m + 1)) (hSA.trans hAb) (fun x => (1 / 2 : ℝ) • x) hhc hhb hhs z) =
      hm (m + 1) (hsb _) (subset_univ B) (fun x => g ((1 / 2 : ℝ) • x)) (hg.comp hhc hhb) (mapsTo_univ _ _) (fun _ hx => hgS (hhs hx)) z :=
    hm_comp (m + 1) (fun x => (1 / 2 : ℝ) • x) hhc hhb hhs g hg (mapsTo_univ _ _) hgS (fun x => g ((1 / 2 : ℝ) • x)) (hg.comp hhc hhb) (mapsTo_univ _ _) (fun _ hx => hgS (hhs hx)) (fun _ _ => rfl) z
  rw [e2] at h
  rw [h]; abel

/-- **Change of a map on one disk.** -/
theorem mod_cell (φ : (Fin (m + 1) → ℝ) → Y) (hφ : ContinuousOn φ (closedBall 0 1)) (B : Set Y) (hB : MapsTo φ (sphere 0 1) B)
    (ψ : (Fin (m + 1) → ℝ) → Y) (hψ : ContinuousOn ψ (closedBall 0 1)) (hs : ∀ x ∈ sphere (0 : Fin (m + 1) → ℝ) 1, ψ x = φ (vv m)) :
    ∃ (φ' : (Fin (m + 1) → ℝ) → Y) (hc : ContinuousOn φ' (closedBall 0 1)) (he : ∀ x ∈ sphere (0 : Fin (m + 1) → ℝ) 1, φ' x = φ x),
      ∀ z : Hp (m + 1) (hsb (m + 1)), hm (m + 1) (hsb _) (subset_univ B) φ' hc (mapsTo_univ _ _) (fun x hx => (he x hx).symm ▸ hB hx) z =
        hm (m + 1) (hsb _) (subset_univ B) φ hφ (mapsTo_univ _ _) hB z +
        hm (m + 1) (hsb _) (subset_univ B) ψ hψ (mapsTo_univ _ _) (fun x hx => (hs x hx).symm ▸ hB (mem_sphere_zero_iff_norm.2 vv_norm)) z := by
  classical
  have hv : φ (vv m) ∈ B := hB (mem_sphere_zero_iff_norm.2 vv_norm)
  let φ1 : (Fin (m + 1) → ℝ) → Y := fun x => φ (push 1 x)
  let φ' : (Fin (m + 1) → ℝ) → Y := fun x => if ‖x‖ ≤ 1 / 2 then ψ ((2 : ℝ) • x) else φ1 x
  have hin : ∀ x : Fin (m + 1) → ℝ, ‖x‖ ≤ 1 / 2 → φ' x = ψ ((2 : ℝ) • x) := fun x h => ite_eq_left h
  have hout : ∀ x ∈ AA m, φ' x = φ1 x := by
    intro x hx
    by_cases h : ‖x‖ ≤ 1 / 2
    · rw [hin x h, hs _ (by rw [mem_sphere_zero_iff_norm, norm_smul, le_antisymm h hx.1]; norm_num)]
      change _ = φ (push 1 x); rw [push_half h]
    · exact ite_eq_right h
  have h1c : ContinuousOn φ1 (closedBall 0 1) :=
    hφ.comp (push_cont.comp (by fun_prop : Continuous fun x : Fin (m + 1) → ℝ => ((1 : ℝ), x))).continuousOn fun x hx => push_mem zero_le_one le_rfl hx
  have hc : ContinuousOn φ' (closedBall 0 1) := by
    have hu : closedBall (0 : Fin (m + 1) → ℝ) 1 = closedBall 0 (1 / 2) ∪ AA m := by
      ext x
      simp only [mem_closedBall_zero_iff, mem_union, AA, mem_ofPred_eq]
      constructor
      · intro h; rcases le_total ‖x‖ (1 / 2) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', h⟩
      · rintro (h | h)
        · linarith
        · exact h.2
    rw [hu]
    have hcA : IsClosed (AA m) := (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall hcA
    · refine ContinuousOn.congr (f := fun x => ψ ((2 : ℝ) • x)) (hψ.comp (by fun_prop) ?_) fun x hx => hin x (mem_closedBall_zero_iff.1 hx)
      intro x hx
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_ofNat]; linarith
    · exact (h1c.mono hAb).congr hout
  have he : ∀ x ∈ sphere (0 : Fin (m + 1) → ℝ) 1, φ' x = φ x := by
    intro x hx
    have hx' := mem_sphere_zero_iff_norm.1 hx
    rw [hout x ⟨by rw [hx']; norm_num, hx'.le⟩]
    change φ (push 1 x) = _; rw [push_sph 1 hx']
  refine ⟨φ', hc, he, fun z => ?_⟩
  have hφ'S : MapsTo φ' (SS m) B := by
    rintro x (h | h)
    · rw [he x (mem_sphere_zero_iff_norm.2 h)]; exact hB (mem_sphere_zero_iff_norm.2 h)
    · rw [hin x h.le, hs _ (by rw [mem_sphere_zero_iff_norm, norm_smul, h]; norm_num)]; exact hv
  have hφ1S : MapsTo φ1 (SS m) B := by
    rintro x (h | h)
    · change φ (push 1 x) ∈ B; rw [push_sph 1 h]; exact hB (mem_sphere_zero_iff_norm.2 h)
    · change φ (push 1 x) ∈ B; rw [push_half h.le]; exact hv
  obtain ⟨w, hw⟩ := half_split z
  have k1 := split_map z w hw B φ' hc hφ'S
  have k2 := split_map z w hw B φ1 h1c hφ1S
  have e1 : hm (m + 1) (hsb _) (subset_univ B) (fun x => φ' ((1 / 2 : ℝ) • x)) (hc.comp hhc hhb) (mapsTo_univ _ _) (fun _ hx => hφ'S (hhs hx)) z =
      hm (m + 1) (hsb _) (subset_univ B) ψ hψ (mapsTo_univ _ _) (fun x hx => (hs x hx).symm ▸ hv) z := by
    refine hm_congr (m + 1) _ _ _ _ _ _ _ _ (fun x hx => ?_) z
    rw [mem_closedBall_zero_iff] at hx
    rw [hin _ (by rw [norm_smul]; norm_num; linarith), smul_smul]; norm_num
  have e2 : hm (m + 1) (hsb _) (subset_univ B) (fun x => φ1 ((1 / 2 : ℝ) • x)) (h1c.comp hhc hhb) (mapsTo_univ _ _) (fun _ hx => hφ1S (hhs hx)) z = 0 := by
    refine hm_const (m + 1) _ _ _ _ _ _ (φ (vv m)) hv (fun x hx => ?_) z
    rw [mem_closedBall_zero_iff] at hx
    change φ (push 1 _) = _
    rw [push_half (by rw [norm_smul]; norm_num; linarith)]
  have e3 : hm (m + 1) hSA (subset_univ B) φ' (hc.mono hAb) (mapsTo_univ _ _) hφ'S w = hm (m + 1) hSA (subset_univ B) φ1 (h1c.mono hAb) (mapsTo_univ _ _) hφ1S w :=
    hm_congr (m + 1) _ _ _ _ _ _ _ _ hout w
  have e4 : hm (m + 1) (hsb _) (subset_univ B) φ1 h1c (mapsTo_univ _ _) (fun x hx => hφ1S (hsS hx)) z = hm (m + 1) (hsb _) (subset_univ B) φ hφ (mapsTo_univ _ _) hB z := by
    symm
    refine hm_homotopy (m + 1) _ _ _ _ _ _ _ _ (fun p => φ (push (p.1 : ℝ) p.2)) ?_ ?_ ?_ (fun _ _ _ => mem_univ _) ?_ z
    · refine hφ.comp (push_cont.comp (by fun_prop : Continuous fun p : unitInterval × (Fin (m + 1) → ℝ) => ((p.1 : ℝ), p.2))).continuousOn ?_
      intro p hp
      exact push_mem p.1.2.1 p.1.2.2 hp.2
    · intro x _; simp only [Icc.coe_zero]; rw [push_zero]
    · intro x _; rfl
    · intro t x hx
      change φ (push _ x) ∈ B
      rw [push_sph _ (mem_sphere_zero_iff_norm.1 hx)]; exact hB hx
  rw [k1, e1, e3, ← e4, k2, e2]; abel

end N3LAT

end

section

set_option linter.unusedSectionVars false

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex

open scoped MonoidAlgebra

section alg

variable {N : Type} [Group N] {M M' : Type} [AddCommGroup M] [AddCommGroup M']

@[reducible] noncomputable def repMod (ρ : N →* Module.End ℤ M) : Module ℤ[N] M :=
  Module.compHom M (MonoidAlgebra.lift ℤ (Module.End ℤ M) N ρ).toRingHom

theorem repMod_single (ρ : N →* Module.End ℤ M) (g : N) (n : ℤ) (x : M) :
    letI := repMod ρ; (MonoidAlgebra.single g n : ℤ[N]) • x = n • ρ g x := by
  letI := repMod ρ
  have h : (MonoidAlgebra.single g n : ℤ[N]) • x = (MonoidAlgebra.lift ℤ (Module.End ℤ M) N ρ (MonoidAlgebra.single g n)) x := rfl
  rw [h, MonoidAlgebra.lift_single]; rfl

/-- an additive map that commutes with the group elements is linear -/
noncomputable def toLin [Module ℤ[N] M] [Module ℤ[N] M'] (φ : M →+ M')
    (h : ∀ g x, φ ((MonoidAlgebra.single g 1 : ℤ[N]) • x) = (MonoidAlgebra.single g 1 : ℤ[N]) • φ x) : M →ₗ[ℤ[N]] M' where
  toFun := φ
  map_add' := map_add φ
  map_smul' r x := by
    have key : ∀ g (n : ℤ), φ ((MonoidAlgebra.single g n : ℤ[N]) • x) = (MonoidAlgebra.single g n : ℤ[N]) • φ x := by
      intro g n
      have e : (MonoidAlgebra.single g n : ℤ[N]) = n • MonoidAlgebra.single g 1 := by simp
      rw [e, smul_assoc, map_zsmul, h, smul_assoc]
    induction r using MonoidAlgebra.induction_on with
    | of g => exact key g 1
    | add r s hr hs => rw [add_smul, map_add, hr, hs, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, add_smul]
    | smul n r hr => rw [smul_assoc, map_zsmul, hr, RingHom.id_apply, RingHom.id_apply, smul_assoc]

end alg

/-- a pair of `N`-invariant subsets -/
structure IPair (N X : Type) [Group N] [MulAction N X] where
  A : Set X
  B : Set X
  h : A ⊆ B
  iA : ∀ g : N, MapsTo (fun x : X => g • x) A A
  iB : ∀ g : N, MapsTo (fun x : X => g • x) B B

section mod

variable {N : Type} [Group N] {X Y : Type} [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [MulAction N Y] [ContinuousConstSMul N Y]

/-- relative homology of an invariant pair -/
def HM (k : ℕ) (P : IPair N X) : Type := Hp k P.h

noncomputable instance (k : ℕ) (P : IPair N X) : AddCommGroup (HM k P) := inferInstanceAs (AddCommGroup (Hp k P.h))

theorem gcont (g : N) (B : Set X) : ContinuousOn (fun x : X => g • x) B := (continuous_const_smul g).continuousOn

/-- the representation of `N` on the homology of an invariant pair -/
noncomputable def hrep (k : ℕ) (P : IPair N X) : N →* Module.End ℤ (HM k P) where
  toFun g := (show HM k P →+ HM k P from hm k P.h P.h (fun x => g • x) (gcont g _) (P.iB g) (P.iA g)).toIntLinearMap
  map_one' := LinearMap.ext fun x => hm_id k _ _ _ _ (fun x _ => one_smul N x) x
  map_mul' g g' := LinearMap.ext fun x => (hm_comp k _ (gcont g' _) (P.iB g') (P.iA g') _ (gcont g _) (P.iB g) (P.iA g) _
    (gcont (g * g') _) (P.iB _) (P.iA _) (fun x _ => mul_smul g g' x) x).symm

noncomputable instance (k : ℕ) (P : IPair N X) : Module ℤ[N] (HM k P) := repMod (hrep k P)

theorem hsmul (k : ℕ) (P : IPair N X) (g : N) (x : HM k P) :
    (MonoidAlgebra.single g 1 : ℤ[N]) • x = (hm k P.h P.h (fun x => g • x) (gcont g _) (P.iB g) (P.iA g) x : Hp k P.h) := by
  rw [repMod_single, one_smul]; rfl

/-- the linear map of an equivariant map of invariant pairs -/
noncomputable def hmL (k : ℕ) (P : IPair N X) (Q : IPair N Y) (f : X → Y) (hc : ContinuousOn f P.B) (hB : MapsTo f P.B Q.B) (hA : MapsTo f P.A Q.A)
    (he : ∀ g : N, ∀ x ∈ P.B, f (g • x) = g • f x) : HM k P →ₗ[ℤ[N]] HM k Q :=
  toLin (hm k P.h Q.h f hc hB hA) fun g x => by
    rw [hsmul, hsmul]
    have e1 := hm_comp k (h := P.h) (h' := P.h) (h'' := Q.h) (fun x => g • x) (gcont g _) (P.iB g) (P.iA g) f hc hB hA (fun x => f (g • x))
      (hc.comp (gcont g _) (P.iB g)) (hB.comp (P.iB g)) (hA.comp (P.iA g)) (fun _ _ => rfl) x
    have e2 := hm_comp k (h := P.h) (h' := Q.h) (h'' := Q.h) f hc hB hA (fun x => g • x) (gcont g _) (Q.iB g) (Q.iA g) (fun x => f (g • x))
      (hc.comp (gcont g _) (P.iB g)) (hB.comp (P.iB g)) (hA.comp (P.iA g)) (fun x hx => he g x hx) x
    exact e1.trans e2.symm

/-- the linear boundary map of an invariant triple -/
noncomputable def bdL (k : ℕ) (P Q : IPair N X) (h : P.B = Q.A) : HM (k + 1) Q →ₗ[ℤ[N]] HM k P :=
  toLin (show Hp (k + 1) Q.h →+ Hp k P.h from (ic k (P.h.trans h.subset) P.h h.symm.subset subset_rfl).comp (bd k (P.h.trans h.subset) Q.h)) fun g x => by
    rw [hsmul, hsmul]
    have e1 := hm_bd k (P.h.trans h.subset) Q.h (P.h.trans h.subset) Q.h (fun x => g • x) (gcont g _) (Q.iB g) (Q.iA g) (P.iA g) x
    have e2 := hm_ic k (h := P.h.trans h.subset) (h' := P.h) (h'' := P.h) h.symm.subset subset_rfl (fun x => g • x) (gcont g _) (P.iB g) (P.iA g) (bd k (P.h.trans h.subset) Q.h x)
    have e3 := ic_hm k (h := P.h.trans h.subset) (h' := P.h.trans h.subset) (h'' := P.h) (fun x => g • x) (gcont g _) (Q.iA g) (P.iA g) h.symm.subset subset_rfl (bd k (P.h.trans h.subset) Q.h x)
    exact ((congrArg (ic k (P.h.trans h.subset) P.h h.symm.subset subset_rfl) e1.symm).trans e3).trans e2.symm

theorem bdL_apply (k : ℕ) (P Q : IPair N X) (h : P.B = Q.A) (x : HM (k + 1) Q) : bdL k P Q h x = ic k (P.h.trans h.subset) P.h h.symm.subset subset_rfl (bd k (P.h.trans h.subset) Q.h x) := rfl

end mod

/-- An action of `N` on the cells of a relative CW complex, free on the cells, for which the characteristic maps are equivariant. -/
structure CellAct (N : Type) [Group N] {X : Type} [TopologicalSpace X] [MulAction N X] (S : Set X) [RelCWComplex (univ : Set X) S] where
  sm : ∀ n, N → cell (univ : Set X) n → cell (univ : Set X) n
  one : ∀ n j, sm n 1 j = j
  mul : ∀ n g g' j, sm n (g * g') j = sm n g (sm n g' j)
  map_sm : ∀ n g j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n (sm n g j) y = g • map n j y
  free : ∀ n g j, sm n g j = j → g = 1
  inv : ∀ g : N, ∀ x ∈ S, g • x ∈ S

section cells

variable {N : Type} [Group N] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [MulAction N Y] [ContinuousConstSMul N Y] {S : Set X} [RelCWComplex (univ : Set X) S] (a : CellAct N S)

namespace CellAct

theorem sk_zero : Sk (univ : Set X) 0 = S := by
  change ((skeletonLT (univ : Set X) ((0 : ℕ) : ℕ∞) : Set X)) = S
  rw [Nat.cast_zero]
  exact skeletonLT_zero_eq_base

theorem sk_mono {m n : ℕ} (h : m ≤ n) : Sk (univ : Set X) m ⊆ Sk (univ : Set X) n := skeletonLT_mono (by exact_mod_cast h)

theorem sk_cases (n : ℕ) (x : X) (hx : x ∈ Sk (univ : Set X) (n + 1)) : x ∈ Sk (univ : Set X) n ∨ ∃ (j : cell (univ : Set X) n) (y : Fin n → ℝ), y ∈ closedBall (0 : Fin n → ℝ) 1 ∧ map n j y = x := by
  obtain hx | ⟨j, y, hy, h⟩ := mem_skeletonLT_or_exists_map (n := n) (x := x) hx
  · exact Or.inl hx
  · exact Or.inr ⟨j, y, mem_closedBall_zero_iff.2 hy.le, h⟩

include a in
theorem sk_inv : ∀ (n : ℕ) (g : N), MapsTo (fun x : X => g • x) (Sk (univ : Set X) n) (Sk (univ : Set X) n)
  | 0, g => by rw [sk_zero]; exact a.inv g
  | n + 1, g => by
      intro x hx
      obtain hx | ⟨j, y, hy, rfl⟩ := sk_cases n x hx
      · exact sk_mono n.le_succ (sk_inv n g hx)
      · change g • map n j y ∈ _
        rw [← a.map_sm n g j y hy]
        exact cell_ball n _ hy

/-- the pair of consecutive skeleta -/
def skP (n : ℕ) : IPair N X := ⟨Sk univ n, Sk univ (n + 1), sk_succ univ n, a.sk_inv n, a.sk_inv (n + 1)⟩

noncomputable def clH (n : ℕ) (j : cell (univ : Set X) n) : HM n (a.skP n) := cl n j

/-- `N` permutes the classes of the cells -/
theorem smul_cl (n : ℕ) (g : N) (j : cell (univ : Set X) n) :
    (MonoidAlgebra.single g 1 : ℤ[N]) • a.clH n j = a.clH n (a.sm n g j) := by
  rw [hsmul]
  refine (hm_comp n (h := hsb n) (h' := sk_succ univ n) (h'' := sk_succ univ n) (map n j) (continuousOn n j) (cell_ball n j) (cell_sph n j) (fun x => g • x) (gcont g _) (a.sk_inv (n + 1) g) (a.sk_inv n g)
    (map n (a.sm n g j)) (continuousOn n _) (cell_ball n _) (cell_sph n _) (fun y hy => a.map_sm n g j y hy) (u n))

/-- representatives of the orbits of cells -/
theorem exists_rep (n : ℕ) : ∃ (r : cell (univ : Set X) n → cell (univ : Set X) n) (γ : cell (univ : Set X) n → N),
    (∀ j, a.sm n (γ j) (r j) = j) ∧ (∀ g j, r (a.sm n g j) = r j) ∧ (∀ g j, γ (a.sm n g j) = g * γ j) ∧ (∀ j, r (r j) = r j) := by
  classical
  let s : Setoid (cell (univ : Set X) n) :=
    { r := fun i j => ∃ g, a.sm n g i = j
      iseqv := ⟨fun i => ⟨1, a.one n i⟩, fun {i j} ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, ← a.mul, inv_mul_cancel, a.one]⟩,
        fun {i j k} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [a.mul, h, h']⟩⟩ }
  have hq : ∀ j, ∃ g, a.sm n g (Quotient.mk s j).out = j := fun j => Quotient.exact (Quotient.out_eq (Quotient.mk s j))
  choose γ hγ using hq
  have h1 : ∀ g j, Quotient.mk s (a.sm n g j) = Quotient.mk s j := fun g j => (Quotient.sound (s := s) ⟨g, rfl⟩).symm
  refine ⟨fun j => (Quotient.mk s j).out, γ, hγ, fun g j => congrArg Quotient.out (h1 g j), fun g j => ?_, fun j => congrArg Quotient.out (Quotient.out_eq (Quotient.mk s j))⟩
  have e := hγ (a.sm n g j)
  rw [h1] at e
  have e2 : a.sm n ((γ j)⁻¹ * g⁻¹ * γ (a.sm n g j)) (Quotient.mk s j).out = (Quotient.mk s j).out := by
    rw [a.mul, e, a.mul, ← a.mul n g⁻¹ g, inv_mul_cancel, a.one]
    calc a.sm n (γ j)⁻¹ j = a.sm n (γ j)⁻¹ (a.sm n (γ j) (Quotient.mk s j).out) := by rw [hγ j]
      _ = _ := by rw [← a.mul, inv_mul_cancel, a.one]
  have e3 := a.free n _ _ e2
  rw [← mul_one (g * γ j), ← e3]; group

/-- **Equivariant extension over the `n`-cells.** -/
theorem ext_step (n : ℕ) (f : X → Y) (hf : ContinuousOn f (Sk univ n)) (heq : ∀ g : N, ∀ x ∈ Sk (univ : Set X) n, f (g • x) = g • f x)
    (Ψ : cell (univ : Set X) n → (Fin n → ℝ) → Y) (hc : ∀ j, ContinuousOn (Ψ j) (closedBall 0 1)) (hs : ∀ j, ∀ y ∈ sphere (0 : Fin n → ℝ) 1, Ψ j y = f (map n j y))
    (hg : ∀ g j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, Ψ (a.sm n g j) y = g • Ψ j y) :
    ∃ f' : X → Y, ContinuousOn f' (Sk univ (n + 1)) ∧ (∀ x ∈ Sk (univ : Set X) n, f' x = f x) ∧
      (∀ j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, f' (map n j y) = Ψ j y) ∧ ∀ g : N, ∀ x ∈ Sk (univ : Set X) (n + 1), f' (g • x) = g • f' x := by
  classical
  let G : C(Unit × (skeletonLT (univ : Set X) n : Set X), Y) := ⟨fun p => f p.2, (continuousOn_iff_continuous_domRestrict.1 hf).comp continuous_snd⟩
  let K : cell (univ : Set X) n → C(Unit × closedBall (0 : Fin n → ℝ) 1, Y) := fun j => ⟨fun p => Ψ j p.2, (continuousOn_iff_continuous_domRestrict.1 (hc j)).comp continuous_snd⟩
  obtain ⟨F, hF1, hF2⟩ := exists_continuousMap_prod_skeletonLT_succ G K (fun j z y hy => hs j y hy)
  let f' : X → Y := fun x => if h : x ∈ (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X) then F ((), ⟨x, h⟩) else f x
  have h0 : ∀ x (h : x ∈ (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)), f' x = F ((), ⟨x, h⟩) := fun x h => dite_eq_left h
  have h1 : ∀ x ∈ Sk (univ : Set X) n, f' x = f x := fun x hx => (h0 x _).trans (hF1 () x hx)
  have h2 : ∀ j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, f' (map n j y) = Ψ j y := fun j y hy => (h0 _ _).trans (hF2 j () ⟨y, hy⟩)
  refine ⟨f', ?_, h1, h2, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp (Continuous.prodMk continuous_const continuous_id)).congr fun x => (h0 x.1 x.2).symm
  · intro g x hx
    obtain hx | ⟨j, y, hy, rfl⟩ := sk_cases n x hx
    · rw [h1 x hx, h1 _ (a.sk_inv n g hx), heq g x hx]
    · rw [← a.map_sm n g j y hy, h2 _ y hy, h2 _ y hy, hg g j y hy]

/-- the choice of maps on representatives, spread over the orbits -/
theorem spread (n : ℕ) (f : X → Y) (heq : ∀ g : N, ∀ x ∈ Sk (univ : Set X) n, f (g • x) = g • f x) (r : cell (univ : Set X) n → cell (univ : Set X) n) (γ : cell (univ : Set X) n → N)
    (h1 : ∀ j, a.sm n (γ j) (r j) = j) (h2 : ∀ g j, r (a.sm n g j) = r j) (h3 : ∀ g j, γ (a.sm n g j) = g * γ j)
    (ψ : cell (univ : Set X) n → (Fin n → ℝ) → Y) (hc : ∀ j, ContinuousOn (ψ j) (closedBall 0 1)) (hs : ∀ j, ∀ y ∈ sphere (0 : Fin n → ℝ) 1, ψ j y = f (map n j y)) :
    ∃ Ψ : cell (univ : Set X) n → (Fin n → ℝ) → Y, (∀ j, ContinuousOn (Ψ j) (closedBall 0 1)) ∧ (∀ j, ∀ y ∈ sphere (0 : Fin n → ℝ) 1, Ψ j y = f (map n j y)) ∧
      (∀ g j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, Ψ (a.sm n g j) y = g • Ψ j y) ∧ ∀ j y, Ψ j y = γ j • ψ (r j) y := by
  refine ⟨fun j y => γ j • ψ (r j) y, fun j => (continuous_const_smul (γ j)).comp_continuousOn (hc _), fun j y hy => ?_, fun g j y _ => ?_, fun _ _ => rfl⟩
  · change γ j • ψ (r j) y = _
    rw [hs _ y hy, ← heq _ _ (cell_sph n _ hy), ← a.map_sm n _ _ y (sphere_subset_closedBall hy), h1]
  · change γ (a.sm n g j) • ψ (r (a.sm n g j)) y = g • γ j • ψ (r j) y
    rw [h2, h3, mul_smul]

/-- **The chain groups are free of finite rank.** -/
theorem chain_free (n : ℕ) [Finite (cell (univ : Set X) n)] : ∃ t : ℕ, Nonempty (HM n (a.skP n) ≃ₗ[ℤ[N]] (Fin t → ℤ[N])) := by
  classical
  obtain ⟨r, γ, h1, h2, h3, h4⟩ := a.exists_rep n
  let T := {j : cell (univ : Set X) n // r j = j}
  obtain ⟨t, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let tr : cell (univ : Set X) n → T := fun j => ⟨r j, h4 j⟩
  let Φ : (Fin t → ℤ[N]) →ₗ[ℤ[N]] HM n (a.skP n) := (Pi.basisFun ℤ[N] (Fin t)).constr ℤ fun i => a.clH n (e.symm i).1
  have hΦ : ∀ i g (m : ℤ), Φ (Pi.single i (MonoidAlgebra.single g m)) = m • a.clH n (a.sm n g (e.symm i).1) := by
    intro i g m
    have e1 : (Pi.single i (MonoidAlgebra.single g m) : Fin t → ℤ[N]) = (MonoidAlgebra.single g m : ℤ[N]) • Pi.basisFun ℤ[N] (Fin t) i := by
      rw [Pi.basisFun_apply, ← Pi.single_smul, smul_eq_mul, mul_one]
    have e2 : (MonoidAlgebra.single g m : ℤ[N]) = m • MonoidAlgebra.single g 1 := by simp
    rw [e1, map_smul, e2, smul_assoc, ← smul_cl]
    exact congrArg (fun z => m • (MonoidAlgebra.single g 1 : ℤ[N]) • z) (Module.Basis.constr_basis _ ℤ _ i)
  obtain ⟨ψ, hψ⟩ := cell_lift (C := (univ : Set X)) n (G := Fin t → ℤ[N]) fun j => Pi.single (e (tr j)) (MonoidAlgebra.single (γ j) 1)
  have hl : ∀ x, Φ (ψ x) = x := by
    have : (Φ.toAddMonoidHom.comp ψ : Hp n (sk_succ univ n) →+ HM n (a.skP n)) = AddMonoidHom.id _ := by
      refine cell_hom_ext n _ _ fun j => ?_
      change Φ (ψ (cl n j)) = a.clH n j
      rw [hψ, hΦ, e.symm_apply_apply, one_smul]
      change a.clH n (a.sm n (γ j) (r j)) = _
      rw [h1]
    exact fun x => DFunLike.congr_fun this x
  have hr : ∀ x, ψ (Φ x) = x := by
    have : ((ψ : HM n (a.skP n) →+ (Fin t → ℤ[N])).comp Φ.toAddMonoidHom) = AddMonoidHom.id _ := by
      refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
      change ψ (Φ (Pi.single i x)) = Pi.single i x
      induction x using MonoidAlgebra.induction_linear with
      | zero => rw [Pi.single_zero, map_zero]; exact map_zero ψ
      | add x y hx hy => rw [Pi.single_add, map_add]; exact (map_add ψ _ _).trans (congrArg₂ _ hx hy)
      | single g m =>
        rw [hΦ]
        refine (map_zsmul ψ _ _).trans ?_
        have e3 : ψ (cl n (a.sm n g (e.symm i).1)) = Pi.single i (MonoidAlgebra.single g 1) := by
          rw [hψ]
          have e4 : r (a.sm n g (e.symm i).1) = (e.symm i).1 := (h2 _ _).trans (e.symm i).2
          have e5 : tr (a.sm n g (e.symm i).1) = e.symm i := Subtype.ext e4
          have e6 : γ (a.sm n g (e.symm i).1) = g := by
            have := h1 (a.sm n g (e.symm i).1)
            rw [e4] at this
            have h7 := a.free n (g⁻¹ * γ (a.sm n g (e.symm i).1)) (e.symm i).1 (by rw [a.mul, this, ← a.mul, inv_mul_cancel, a.one])
            exact (inv_mul_eq_one.1 h7).symm
          rw [e5, e.apply_symm_apply, e6]
        refine (congrArg (fun z => m • z) e3).trans ?_
        rw [← Pi.single_smul]; simp
    exact fun x => DFunLike.congr_fun this x
  exact ⟨t, ⟨(LinearEquiv.ofBijective Φ ⟨LeftInverse.injective hr, fun x => ⟨ψ x, hl x⟩⟩).symm⟩⟩

end CellAct

end cells

end N3LAT

end

section

set_option linter.unusedSectionVars false

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap

open scoped MonoidAlgebra unitInterval Topology.Homotopy

/-- a map from the sphere to a contractible space extends to the ball -/
theorem contr_ext {Z : Type} [TopologicalSpace Z] [ContractibleSpace Z] (n : ℕ)
    (φ : C((Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (closedBall (0 : Fin n → ℝ) 1)), Z)) :
    ∃ G : C(closedBall (0 : Fin n → ℝ) 1, Z), ∀ a, G a.1 = φ a := by
  obtain ⟨z, ⟨H⟩⟩ := id_nullhomotopic Z
  obtain ⟨G, -, h2⟩ := hasHomotopyExtensionProperty_sphere_closedBall (E := Fin n → ℝ) (ContinuousMap.const _ z)
    ⟨fun p => H (unitInterval.symm p.1, φ p.2), by fun_prop⟩ (fun a => by
      change H (unitInterval.symm 0, φ a) = z
      rw [unitInterval.symm_zero, H.apply_one]; rfl)
  refine ⟨⟨fun x => G (1, x), by fun_prop⟩, fun a => ?_⟩
  refine (h2 1 a).trans ?_
  change H (unitInterval.symm 1, φ a) = _
  rw [unitInterval.symm_one, H.apply_zero]; rfl

/-- **a sphere bounds a disk** when the homotopy groups below `q` vanish -/
theorem sph_ext {Y : Type} [TopologicalSpace Y] [Nonempty Y] (q : ℕ) (hY : ∀ k < q, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) (n : ℕ) (hn : n ≤ q)
    (φ : (Fin n → ℝ) → Y) (hφ : ContinuousOn φ (sphere 0 1)) :
    ∃ ψ : (Fin n → ℝ) → Y, ContinuousOn ψ (closedBall 0 1) ∧ ∀ x ∈ sphere (0 : Fin n → ℝ) 1, ψ x = φ x := by
  classical
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  cases n with
  | zero =>
    refine ⟨fun _ => y0, continuousOn_const, fun x hx => ?_⟩
    have := mem_sphere_zero_iff_norm.1 hx
    rw [Subsingleton.elim x 0, norm_zero] at this
    exact absurd this zero_ne_one
  | succ m =>
    let f : C(Y, PUnit.{1}) := ContinuousMap.const Y PUnit.unit
    have hf : f.IsNConnected q := by
      refine ⟨fun y => ⟨y0, by rw [Subsingleton.elim (f y0) y]⟩, fun k hk x => ?_, fun k _ x => ?_⟩
      · have := hY k hk x
        exact injective_of_subsingleton _
      · have : Subsingleton (HomotopyGroup (Fin k) PUnit.{1} (f x)) := by
          refine ⟨fun a b => ?_⟩
          obtain ⟨a, rfl⟩ := Quotient.exists_rep a
          obtain ⟨b, rfl⟩ := Quotient.exists_rep b
          exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)
        exact Function.surjective_to_subsingleton _
    let Z := MappingCylinder f
    have : ContractibleSpace Z := (MappingCylinder.homotopyEquiv f).contractibleSpace
    let ι := MappingCylinder.inclHomeomorph f
    let A : Set (TopCat.of Z) := range (MappingCylinder.incl f)
    obtain ⟨G, hG⟩ := contr_ext (Z := Z) (m + 1) ⟨fun a => (ι (φ a.1.1)).1, by
      refine continuous_subtype_val.comp (ι.continuous.comp ?_)
      exact hφ.comp_continuous (by fun_prop) (fun a => a.2)⟩
    obtain ⟨g', ⟨H⟩, h2⟩ := exists_homotopicRel_range_subset_of_subsingleton (Y := TopCat.of Z) (B := A) (n := m)
      (fun b => hf.subsingleton_relHomotopyGroup_mappingCylinder (Fin m) (by simpa using hn) b) G (fun x hx => by
        have := hG ⟨x, hx⟩
        rw [this]; exact (ι (φ x.1)).2)
    let ψ : (Fin (m + 1) → ℝ) → Y := fun x => if h : x ∈ closedBall (0 : Fin (m + 1) → ℝ) 1 then ι.symm ⟨g' ⟨x, h⟩, h2 ⟨_, rfl⟩⟩ else y0
    have hψ : ∀ x : closedBall (0 : Fin (m + 1) → ℝ) 1, ψ x = ι.symm ⟨g' x, h2 ⟨_, rfl⟩⟩ := fun x => dite_eq_left x.2
    refine ⟨ψ, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (ι.symm.continuous.comp (g'.continuous.subtype_mk _)).congr fun x => (hψ x).symm
    · have hx' : x ∈ closedBall (0 : Fin (m + 1) → ℝ) 1 := sphere_subset_closedBall hx
      rw [hψ ⟨x, hx'⟩]
      have e1 : g' ⟨x, hx'⟩ = G ⟨x, hx'⟩ := (H.apply_one _).symm.trans (H.eq_fst 1 hx)
      have e2 := hG ⟨⟨x, hx'⟩, hx⟩
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (e1.trans e2)

section cw

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {T : Set Y} [RelCWComplex (univ : Set Y) T]

theorem sph_ext_sk [Nonempty Y] (q : ℕ) (hY : ∀ k < q, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) (n : ℕ) (hn : n ≤ q)
    (φ : (Fin n → ℝ) → Y) (hφ : ContinuousOn φ (sphere 0 1)) (hs : MapsTo φ (sphere 0 1) (Sk (univ : Set Y) n)) :
    ∃ ψ : (Fin n → ℝ) → Y, ContinuousOn ψ (closedBall 0 1) ∧ (∀ x ∈ sphere (0 : Fin n → ℝ) 1, ψ x = φ x) ∧ MapsTo ψ (closedBall 0 1) (Sk (univ : Set Y) (n + 1)) := by
  classical
  obtain ⟨ψ0, h1, h2⟩ := sph_ext q hY n hn φ hφ
  let f : C(closedBall (0 : Fin n → ℝ) 1, (univ : Set Y)) := ⟨fun x => ⟨ψ0 x, mem_univ _⟩, (continuousOn_iff_continuous_domRestrict.1 h1).subtype_mk _⟩
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopicRel_skeletonLT_finrank (C := (univ : Set Y)) (isCompact_closedBall (0 : Fin n → ℝ) 1) (n := n) (by simp) f
  let ψ : (Fin n → ℝ) → Y := fun x => if h : x ∈ closedBall (0 : Fin n → ℝ) 1 then (g ⟨x, h⟩).1 else ψ0 x
  have hψ : ∀ x : closedBall (0 : Fin n → ℝ) 1, ψ x = (g x).1 := fun x => dite_eq_left x.2
  refine ⟨ψ, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr fun x => (hψ x).symm
  · have hx' : x ∈ closedBall (0 : Fin n → ℝ) 1 := sphere_subset_closedBall hx
    rw [hψ ⟨x, hx'⟩]
    have hm : (f ⟨x, hx'⟩ : Y) ∈ (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) := by
      change ψ0 x ∈ _
      rw [h2 x hx]; exact sk_succ univ n (hs hx)
    have e1 : g ⟨x, hx'⟩ = f ⟨x, hx'⟩ := (H.apply_one _).symm.trans (H.eq_fst 1 hm)
    rw [e1]; exact h2 x hx
  · rw [hψ ⟨x, hx⟩]; exact hg _

variable {N : Type} [Group N] {X : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} [RelCWComplex (univ : Set X) S]
  [MulAction N Y] [ContinuousConstSMul N Y] (a : CellAct N S) (b : CellAct N T)

include a b in
/-- **Extension of an equivariant map from the base, cellular on the relative cells.** -/
theorem CellAct.ext_map [Nonempty Y] (q : ℕ) (hY : ∀ k < q, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (g : X → Y) (hg : ContinuousOn g S) (hgT : MapsTo g S T) (hge : ∀ n : N, ∀ x ∈ S, g (n • x) = n • g x) :
    ∀ n ≤ q + 1, ∃ f : X → Y, ContinuousOn f (Sk univ n) ∧ (∀ x ∈ S, f x = g x) ∧ (∀ h : N, ∀ x ∈ Sk (univ : Set X) n, f (h • x) = h • f x) ∧
      ∀ i ≤ n, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨g, by rwa [CellAct.sk_zero], fun _ _ => rfl, by rwa [CellAct.sk_zero], fun i hi => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    rw [CellAct.sk_zero, CellAct.sk_zero]; exact hgT
  | succ n ih =>
    intro hn
    obtain ⟨f, h1, h2, h3, h4⟩ := ih (by omega)
    have key : ∀ j : cell (univ : Set X) n, ∃ ψ : (Fin n → ℝ) → Y, ContinuousOn ψ (closedBall 0 1) ∧ (∀ x ∈ sphere (0 : Fin n → ℝ) 1, ψ x = f (map n j x)) ∧
        MapsTo ψ (closedBall 0 1) (Sk (univ : Set Y) (n + 1)) := fun j =>
      sph_ext_sk q hY n (by omega) (fun x => f (map n j x)) (h1.comp ((continuousOn n j).mono sphere_subset_closedBall) (cell_sph n j))
        (fun x hx => h4 n le_rfl (cell_sph n j hx))
    choose ψ c1 c2 c3 using key
    obtain ⟨r, γ, r1, r2, r3, -⟩ := a.exists_rep n
    obtain ⟨Ψ, p1, p2, p3, p4⟩ := a.spread n f h3 r γ r1 r2 r3 ψ c1 c2
    obtain ⟨f', e1, e2, e3, e4⟩ := a.ext_step n f h1 h3 Ψ p1 p2 p3
    refine ⟨f', e1, fun x hx => ?_, e4, fun i hi => ?_⟩
    · have : x ∈ Sk (univ : Set X) n := CellAct.sk_mono (Nat.zero_le n) (by rwa [CellAct.sk_zero])
      rw [e2 x this, h2 x hx]
    · rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
      · intro x hx
        rw [e2 x (CellAct.sk_mono (by omega) hx)]
        exact h4 i (by omega) hx
      · obtain rfl : i = n + 1 := by omega
        intro x hx
        obtain hx | ⟨j, y, hy, rfl⟩ := CellAct.sk_cases n x hx
        · rw [e2 x hx]; exact sk_succ univ n (h4 n le_rfl hx)
        · rw [e3 j y hy, p4]
          exact b.sk_inv (n + 1) _ (c3 _ hy)

end cw

end N3LAT

end

section

set_option linter.unusedSectionVars false

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex

section gen

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem ic_bd (k : ℕ) {A B C A' B' C' : Set X} (h : A ⊆ B) (h' : B ⊆ C) (g : A' ⊆ B') (g' : B' ⊆ C') (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') (z : Hp (k + 1) h') :
    ic k h g hB hA (bd k h h' z) = bd k g g' (ic (k + 1) h' g' hC hB z) :=
  hm_bd k h h' g g' id continuousOn_id (fun _ hx => hC hx) (fun _ hx => hB hx) (fun _ hx => hA hx) z

theorem sq (k : ℕ) {A B A₂ B₂ : Set X} {A' B' A₂' B₂' : Set Y} {h : A ⊆ B} {h₂ : A₂ ⊆ B₂} {h' : A' ⊆ B'} {h₂' : A₂' ⊆ B₂'} (f : X → Y)
    (i : B ⊆ B₂) (j : A ⊆ A₂) (i' : B' ⊆ B₂') (j' : A' ⊆ A₂') (hc : ContinuousOn f B) (hB : MapsTo f B B') (hA : MapsTo f A A')
    (hc₂ : ContinuousOn f B₂) (hB₂ : MapsTo f B₂ B₂') (hA₂ : MapsTo f A₂ A₂') (z : Hp k h) :
    hm k h₂ h₂' f hc₂ hB₂ hA₂ (ic k h h₂ i j z) = ic k h' h₂' i' j' (hm k h h' f hc hB hA z) :=
  (hm_ic k i j f hc₂ hB₂ hA₂ z).trans (ic_hm k f hc hB hA i' j' z).symm

end gen

/-- no torsion -/
def TF (M : Type) [AddCommGroup M] : Prop := ∀ (n : ℤ) (z : M), n ≠ 0 → n • z = 0 → z = 0

section skel

variable {X : Type} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

theorem skm {m n : ℕ} (h : m ≤ n) : Sk C m ⊆ Sk C n := skeletonLT_mono (by exact_mod_cast h)

theorem skc (n : ℕ) : Sk C n ⊆ C := (skeletonLT C (n : ℕ∞)).subset_complex

theorem skz (m k : ℕ) : ∀ i, (k < m ∨ m + i ≤ k) → ∀ (h : Sk C m ⊆ Sk C (m + i)) (z : Hp k h), z = 0
  | 0, _, h, z => refl_zero k h z
  | i + 1, hk, h, z => by
      have h1 : Sk C m ⊆ Sk C (m + i) := skm (Nat.le_add_right _ _)
      have e : ic k (h1.trans (sk_succ C (m + i))) (sk_succ C (m + i)) subset_rfl h1 z = 0 := rel_zero (m + i) k (by omega) _
      obtain ⟨w, hw⟩ := (ex_tot k h1 (sk_succ C (m + i)) z).1 e
      rw [skz m k i (by omega) h1 w, map_zero] at hw
      exact hw.symm

theorem sk_zero_of {m n k : ℕ} (hmn : m ≤ n) (hk : k < m ∨ n ≤ k) (h : Sk C m ⊆ Sk C n) (z : Hp k h) : z = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact skz m k i hk h z

theorem top_zero {M : ℕ} (hM : C ⊆ Sk C M) {m k : ℕ} (hk : k < m) (h : Sk C m ⊆ C) (z : Hp k h) : z = 0 := by
  have h1 : C ⊆ Sk C (max M m) := hM.trans (skm (le_max_left _ _))
  have h2 : Sk C m ⊆ Sk C (max M m) := skm (le_max_right _ _)
  have := ic_ic k (h := h) (h' := h2) (h'' := h) h1 subset_rfl (skc _) subset_rfl z
  rw [ic_self, sk_zero_of (le_max_right _ _) (Or.inl hk) h2 (ic k h h2 h1 subset_rfl z), map_zero] at this
  exact this.symm

/-- the chain groups have no torsion -/
theorem chain_tf (n : ℕ) : TF (Hp n (sk_succ C n)) := by
  classical
  obtain ⟨φ, hφ⟩ := cell_lift (C := C) n (G := cell C n →₀ ℤ) fun j => Finsupp.single j 1
  let ψ : (cell C n →₀ ℤ) →+ Hp n (sk_succ C n) := Finsupp.liftAddHom fun j => (zmultiplesHom _ (cl n j))
  have h : ∀ z, ψ (φ z) = z := by
    have : ψ.comp φ = AddMonoidHom.id _ := by
      refine cell_hom_ext n _ _ fun j => ?_
      change ψ (φ (cl n j)) = cl n j
      rw [hφ]; simp [ψ]
    exact fun z => DFunLike.congr_fun this z
  intro m z hm hz
  have h1 : m • φ z = 0 := by rw [← map_zsmul, hz, map_zero]
  rw [← h z, (smul_eq_zero.1 h1).resolve_left hm, map_zero]

theorem base_inj (n : ℕ) (h : Sk C 0 ⊆ Sk C (n + 1)) (v : Hp n h) (hv : ic n h (sk_succ C n) subset_rfl (skm (Nat.zero_le n)) v = 0) : v = 0 := by
  obtain ⟨w, hw⟩ := (ex_tot n (skm (Nat.zero_le n)) (sk_succ C n) v).1 hv
  rw [sk_zero_of (Nat.zero_le n) (Or.inr le_rfl) _ w, map_zero] at hw
  exact hw.symm

theorem base_tf (n : ℕ) (h : Sk C 0 ⊆ Sk C (n + 1)) : TF (Hp n h) := by
  intro m z hm hz
  refine base_inj n h z (chain_tf n m _ hm ?_)
  rw [← map_zsmul, hz, map_zero]

theorem sk_tf (n : ℕ) (hD : TF (Hp n (empty_subset (Sk C 0)))) : TF (Hp n (empty_subset (Sk C (n + 1)))) := by
  intro m v hm hv
  have h0 : Sk C 0 ⊆ Sk C (n + 1) := skm (Nat.zero_le _)
  have h1 : ic n (empty_subset _) h0 subset_rfl (empty_subset _) v = 0 := base_tf n h0 m _ hm (by rw [← map_zsmul, hv, map_zero])
  obtain ⟨s, hs⟩ := (ex_tot n (empty_subset _) h0 v).1 h1
  have h2 : ic n (empty_subset _) (empty_subset (Sk C (n + 1))) h0 subset_rfl (m • s) = 0 := by rw [map_zsmul, hs, hv]
  obtain ⟨t, ht⟩ := (ex_in n (empty_subset _) h0 _).1 h2
  rw [sk_zero_of (Nat.zero_le _) (Or.inr le_rfl) h0 t, map_zero] at ht
  rw [← hs, hD m s hm ht.symm, map_zero]

/-- cycle condition in the cellular chain groups -/
def Cyc (C : Set X) {D : Set X} [RelCWComplex C D] : ∀ i, Hp i (sk_succ C i) → Prop
  | 0, _ => True
  | i + 1, z => bd i (sk_succ C i) (sk_succ C (i + 1)) z = 0

theorem lift_cyc (i : ℕ) (h : Sk C 0 ⊆ Sk C (i + 1)) (z : Hp i (sk_succ C i)) (hz : Cyc C i z) :
    ∃ w : Hp i h, ic i h (sk_succ C i) subset_rfl (skm (Nat.zero_le i)) w = z := by
  cases i with
  | zero => exact ⟨z, ic_self 0 _ _ z⟩
  | succ i =>
    have h1 : Sk C 0 ⊆ Sk C (i + 1) := skm (Nat.zero_le _)
    have e : bd i h1 (sk_succ C (i + 1)) z = 0 := by
      refine base_inj i h1 _ ?_
      rw [ic_bd i h1 (sk_succ C (i + 1)) (sk_succ C i) (sk_succ C (i + 1)) (skm (Nat.zero_le i)) subset_rfl subset_rfl, ic_self]
      exact hz
    exact (ex_out i h1 (sk_succ C (i + 1)) z).1 e

theorem cyc_ic (i : ℕ) (h : Sk C 0 ⊆ Sk C (i + 1)) (w : Hp i h) : Cyc C i (ic i h (sk_succ C i) subset_rfl (skm (Nat.zero_le i)) w) := by
  cases i with
  | zero => trivial
  | succ i =>
    refine (ex_out i (sk_succ C i) (sk_succ C (i + 1)) _).2 ⟨ic (i + 1) h ((sk_succ C i).trans (sk_succ C (i + 1))) subset_rfl (skm (Nat.zero_le i)) w, ?_⟩
    rw [ic_ic]

theorem bdry_iff {M : ℕ} (hM : C ⊆ Sk C M) (i : ℕ) (h : Sk C 0 ⊆ Sk C (i + 1)) (w : Hp i h) :
    ic i h (skc 0) (skc (i + 1)) subset_rfl w = 0 ↔
      ∃ c, bd i (sk_succ C i) (sk_succ C (i + 1)) c = ic i h (sk_succ C i) subset_rfl (skm (Nat.zero_le i)) w := by
  have h2 : Sk C 0 ⊆ Sk C (i + 2) := skm (Nat.zero_le _)
  constructor
  · intro hw
    have e1 : ic i h h2 (sk_succ C (i + 1)) subset_rfl w = 0 := by
      have e2 : ic i h2 (h2.trans (skc (i + 2))) (skc (i + 2)) subset_rfl (ic i h h2 (sk_succ C (i + 1)) subset_rfl w) = 0 := by rw [ic_ic]; exact hw
      obtain ⟨v, hv⟩ := (ex_in i h2 (skc (i + 2)) _).1 e2
      rw [top_zero hM (by omega) _ v, map_zero] at hv
      exact hv.symm
    obtain ⟨c, hc⟩ := (ex_in i h (sk_succ C (i + 1)) w).1 e1
    refine ⟨c, ?_⟩
    rw [← hc, ic_bd i h (sk_succ C (i + 1)) (sk_succ C i) (sk_succ C (i + 1)) (skm (Nat.zero_le i)) subset_rfl subset_rfl, ic_self]
  · rintro ⟨c, hc⟩
    have e : w = bd i h (sk_succ C (i + 1)) c := by
      refine sub_eq_zero.1 (base_inj i h _ ?_)
      rw [map_sub, ← hc, ic_bd i h (sk_succ C (i + 1)) (sk_succ C i) (sk_succ C (i + 1)) (skm (Nat.zero_le i)) subset_rfl subset_rfl, ic_self, sub_self]
    have e1 := (ex_in i h (sk_succ C (i + 1)) w).2 ⟨c, e.symm⟩
    have e2 := ic_ic i (h := h) (h' := h.trans (sk_succ C (i + 1))) (h'' := skc 0) (sk_succ C (i + 1)) subset_rfl (skc (i + 2)) subset_rfl w
    rw [e1, map_zero] at e2
    exact e2.symm

theorem lift_top {M : ℕ} (hM : C ⊆ Sk C M) (i : ℕ) (h : Sk C 0 ⊆ Sk C (i + 1)) (v : Hp i (skc (C := C) 0)) :
    ∃ w : Hp i h, ic i h (skc 0) (skc (i + 1)) subset_rfl w = v :=
  (ex_tot i h (skc (i + 1)) v).1 (top_zero hM (Nat.lt_succ_self i) _ _)

/-- the homology of the total space in the top degree, inside the top chain group -/
noncomputable def jj (q : ℕ) : Hp q (empty_subset (Sk C (q + 1))) →+ Hp q (sk_succ C q) := ic q (empty_subset _) (sk_succ C q) subset_rfl (empty_subset _)

theorem jj_inj (q : ℕ) (hD : ∀ z : Hp q (empty_subset (Sk C 0)), z = 0) : Injective (jj (C := C) q) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨w, hw⟩ := (ex_tot q (empty_subset _) (sk_succ C q) x).1 hx
  have h0 : Sk C 0 ⊆ Sk C q := skm (Nat.zero_le q)
  obtain ⟨s, hs⟩ := (ex_tot q (empty_subset _) h0 w).1 (sk_zero_of (Nat.zero_le q) (Or.inr le_rfl) h0 _)
  rw [← hw, ← hs, hD s, map_zero, map_zero]

theorem jj_cyc (p : ℕ) (x) : bd p (sk_succ C p) (sk_succ C (p + 1)) (jj (C := C) (p + 1) x) = 0 := by
  refine (ex_out p (sk_succ C p) (sk_succ C (p + 1)) _).2 ⟨ic (p + 1) (empty_subset _) ((sk_succ C p).trans (sk_succ C (p + 1))) subset_rfl (empty_subset _) x, ?_⟩
  rw [ic_ic]; rfl

theorem jj_range (p : ℕ) (z) : bd p (empty_subset _) (sk_succ C (p + 1)) z = 0 ↔ ∃ x, jj (C := C) (p + 1) x = z := ex_out p (empty_subset _) (sk_succ C (p + 1)) z

/-- the top homology is primitive in the top chain group -/
theorem jj_prim (p : ℕ) (hD : TF (Hp p (empty_subset (Sk C 0)))) (n : ℤ) (hn : n ≠ 0) (z) (h : ∃ x, jj (C := C) (p + 1) x = n • z) : ∃ x, jj (C := C) (p + 1) x = z := by
  rw [← jj_range] at h ⊢
  rw [map_zsmul] at h
  exact sk_tf p hD n _ hn h

end skel

section map

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {C S : Set X} {C' T : Set Y} [RelCWComplex C S] [RelCWComplex C' T]
  (f : X → Y) (hf : ContinuousOn f C) (hC : MapsTo f C C') (hs : ∀ i, MapsTo f (Sk C i) (Sk C' i))

/-- the map on the cellular chain groups -/
noncomputable def fch (i : ℕ) : Hp i (sk_succ C i) →+ Hp i (sk_succ C' i) := hm i (sk_succ C i) (sk_succ C' i) f (hf.mono (skc _)) (hs _) (hs _)

/-- the map on the relative homology of the total space -/
noncomputable def fr (i : ℕ) : Hp i (skc (C := C) 0) →+ Hp i (skc (C := C') 0) := hm i (skc 0) (skc 0) f hf hC (hs 0)

/-- the map on the homology of the base -/
noncomputable def fs (i : ℕ) : Hp i (empty_subset (Sk C 0)) →+ Hp i (empty_subset (Sk C' 0)) := hm i (empty_subset _) (empty_subset _) f (hf.mono (skc _)) (hs 0) (mapsTo_empty _ _)

/-- the map on the homology of the total space -/
noncomputable def ft (i : ℕ) : Hp i (empty_subset C) →+ Hp i (empty_subset C') := hm i (empty_subset _) (empty_subset _) f hf hC (mapsTo_empty _ _)

/-- the map on the top homology -/
noncomputable def fk (q : ℕ) : Hp q (empty_subset (Sk C (q + 1))) →+ Hp q (empty_subset (Sk C' (q + 1))) :=
  hm q (empty_subset _) (empty_subset _) f (hf.mono (skc _)) (hs _) (mapsTo_empty _ _)

theorem fc_bd (i : ℕ) (x) : fch f hf hs i (bd i (sk_succ C i) (sk_succ C (i + 1)) x) = bd i (sk_succ C' i) (sk_succ C' (i + 1)) (fch f hf hs (i + 1) x) :=
  hm_bd i (sk_succ C i) (sk_succ C (i + 1)) (sk_succ C' i) (sk_succ C' (i + 1)) f (hf.mono (skc _)) (hs _) (hs _) (hs _) x

theorem fc_jj (q : ℕ) (x) : fch f hf hs q (jj q x) = jj q (fk f hf hs q x) :=
  sq q f subset_rfl (empty_subset _) subset_rfl (empty_subset _) (hf.mono (skc _)) (hs _) (mapsTo_empty _ _) (hf.mono (skc _)) (hs _) (hs _) x

theorem bd_bd (i : ℕ) (x) : bd i (sk_succ C i) (sk_succ C (i + 1)) (bd (i + 1) (sk_succ C (i + 1)) (sk_succ C (i + 2)) x) = 0 := by
  have h : Sk C i ⊆ Sk C (i + 2) := (sk_succ C i).trans (sk_succ C (i + 1))
  refine (ex_out i (sk_succ C i) (sk_succ C (i + 1)) _).2 ⟨bd (i + 1) h (sk_succ C (i + 2)) x, ?_⟩
  rw [ic_bd (i + 1) h (sk_succ C (i + 2)) (sk_succ C (i + 1)) (sk_succ C (i + 2)) (sk_succ C i) subset_rfl subset_rfl, ic_self]

/-- **Five lemma**: the map is an isomorphism on the relative homology up to degree `p`. -/
theorem five (p : ℕ) (hS : ∀ i ≤ p, Bijective (fs f hf hs i)) (hT : ∀ i ≤ p, Bijective (ft f hf hC i)) : ∀ i ≤ p, Bijective (fr f hf hC hs i) := by
  have n1 : ∀ i x, fr f hf hC hs i (ic i (empty_subset C) (skc 0) subset_rfl (empty_subset _) x) = ic i (empty_subset C') (skc 0) subset_rfl (empty_subset _) (ft f hf hC i x) :=
    fun i x => sq i f subset_rfl (empty_subset _) subset_rfl (empty_subset _) hf hC (mapsTo_empty _ _) hf hC (hs 0) x
  have n2 : ∀ i x, ft f hf hC i (ic i (empty_subset (Sk C 0)) (empty_subset C) (skc 0) subset_rfl x) = ic i (empty_subset (Sk C' 0)) (empty_subset C') (skc 0) subset_rfl (fs f hf hs i x) :=
    fun i x => sq i f (skc 0) subset_rfl (skc 0) subset_rfl (hf.mono (skc _)) (hs 0) (mapsTo_empty _ _) hf hC (mapsTo_empty _ _) x
  have n3 : ∀ i x, fs f hf hs i (bd i (empty_subset (Sk C 0)) (skc 0) x) = bd i (empty_subset (Sk C' 0)) (skc 0) (fr f hf hC hs (i + 1) x) :=
    fun i x => hm_bd i (empty_subset _) (skc 0) (empty_subset _) (skc 0) f hf hC (hs 0) (mapsTo_empty _ _) x
  have a1 : ∀ i ≤ p, ∀ v', fr f hf hC hs i (ic i (empty_subset C) (skc 0) subset_rfl (empty_subset _) v') = 0 → ic i (empty_subset C) (skc 0) subset_rfl (empty_subset (Sk C 0)) v' = 0 := by
    intro i hi v' h
    rw [n1] at h
    obtain ⟨s', hs'⟩ := (ex_tot i (empty_subset (Sk C' 0)) (skc 0) _).1 h
    obtain ⟨s, rfl⟩ := (hS i hi).2 s'
    refine (ex_tot i (empty_subset (Sk C 0)) (skc 0) _).2 ⟨s, (hT i hi).1 ?_⟩
    exact (n2 i s).trans hs'
  intro i hi
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have : ∃ v', ic i (empty_subset C) (skc 0) subset_rfl (empty_subset (Sk C 0)) v' = v := by
      cases i with
      | zero => exact out_zero (empty_subset (Sk C 0)) (skc 0) v
      | succ i =>
        refine (ex_out i (empty_subset (Sk C 0)) (skc 0) v).1 ((hS i (by omega)).1 ?_)
        rw [n3, hv, map_zero, map_zero]
    obtain ⟨v', rfl⟩ := this
    exact a1 i hi v' hv
  · intro v
    cases i with
    | zero =>
      obtain ⟨v', rfl⟩ := out_zero (empty_subset (Sk C' 0)) (skc 0) v
      obtain ⟨x, rfl⟩ := (hT 0 hi).2 v'
      exact ⟨_, n1 0 x⟩
    | succ i =>
      obtain ⟨s, hs1⟩ := (hS i (by omega)).2 (bd i (empty_subset (Sk C' 0)) (skc 0) v)
      have h1 : ic i (empty_subset (Sk C 0)) (empty_subset C) (skc 0) subset_rfl s = 0 := by
        refine (hT i (by omega)).1 ?_
        rw [map_zero, n2, hs1]
        exact (ex_in i (empty_subset (Sk C' 0)) (skc 0) _).2 ⟨v, rfl⟩
      obtain ⟨t, ht⟩ := (ex_in i (empty_subset (Sk C 0)) (skc 0) s).1 h1
      have h2 : bd i (empty_subset (Sk C' 0)) (skc 0) (v - fr f hf hC hs (i + 1) t) = 0 := by rw [map_sub, ← n3, ht, hs1, sub_self]
      obtain ⟨v', hv'⟩ := (ex_out i (empty_subset (Sk C' 0)) (skc 0) _).1 h2
      obtain ⟨x, rfl⟩ := (hT (i + 1) hi).2 v'
      refine ⟨t + ic (i + 1) (empty_subset C) (skc 0) subset_rfl (empty_subset _) x, ?_⟩
      rw [map_add, n1]
      exact (congrArg _ hv').trans (add_sub_cancel _ _)

section chain

variable {M : ℕ} (hM : C ⊆ Sk C M) (hM' : C' ⊆ Sk C' M) (i : ℕ) (hb : Bijective (fr f hf hC hs i))

theorem nat1 (w : Hp i (skm (C := C) (Nat.zero_le (i + 1)))) : fr f hf hC hs i (ic i _ (skc 0) (skc (i + 1)) subset_rfl w) =
    ic i (skm (C := C') (Nat.zero_le (i + 1))) (skc 0) (skc (i + 1)) subset_rfl (hm i _ _ f (hf.mono (skc _)) (hs _) (hs _) w) :=
  sq i f (skc _) subset_rfl (skc _) subset_rfl (hf.mono (skc _)) (hs _) (hs _) hf hC (hs 0) w

theorem nat2 (w : Hp i (skm (C := C) (Nat.zero_le (i + 1)))) : fch f hf hs i (ic i _ (sk_succ C i) subset_rfl (skm (Nat.zero_le i)) w) =
    ic i (skm (C := C') (Nat.zero_le (i + 1))) (sk_succ C' i) subset_rfl (skm (Nat.zero_le i)) (hm i _ _ f (hf.mono (skc _)) (hs _) (hs _) w) :=
  sq i f subset_rfl (skm (Nat.zero_le i)) subset_rfl (skm (Nat.zero_le i)) (hf.mono (skc _)) (hs _) (hs _) (hf.mono (skc _)) (hs _) (hs _) w

include hM hM' hb in
theorem chain_inj (x) (hx : Cyc C i x) (h : ∃ b, fch f hf hs i x = bd i (sk_succ C' i) (sk_succ C' (i + 1)) b) : ∃ c, bd i (sk_succ C i) (sk_succ C (i + 1)) c = x := by
  obtain ⟨w, rfl⟩ := lift_cyc i (skm (Nat.zero_le _)) x hx
  refine (bdry_iff hM i _ w).1 (hb.1 ?_)
  rw [map_zero, nat1]
  obtain ⟨b, hb⟩ := h
  exact (bdry_iff hM' i _ _).2 ⟨b, hb.symm.trans (nat2 f hf hs i w)⟩

include hM hM' hb in
theorem chain_sur (y) (hy : Cyc C' i y) : ∃ x, Cyc C i x ∧ ∃ c, y = fch f hf hs i x + bd i (sk_succ C' i) (sk_succ C' (i + 1)) c := by
  obtain ⟨w', rfl⟩ := lift_cyc i (skm (Nat.zero_le _)) y hy
  obtain ⟨v, hv⟩ := hb.2 (ic i _ (skc 0) (skc (i + 1)) subset_rfl w')
  obtain ⟨w, rfl⟩ := lift_top hM i (skm (Nat.zero_le _)) v
  rw [nat1] at hv
  obtain ⟨c, hc⟩ := (bdry_iff hM' i (skm (Nat.zero_le _)) (w' - hm i _ _ f (hf.mono (skc _)) (hs _) (hs _) w)).1 (by rw [map_sub, hv, sub_self])
  refine ⟨_, cyc_ic i (skm (Nat.zero_le _)) w, c, ?_⟩
  rw [hc, map_sub, nat2]; abel

end chain

section top

variable (p : ℕ)

/-- condition `h2` of the stable isomorphism -/
theorem top_two (hi : Injective (fs f hf hs p)) (z) (hz : bd p (sk_succ C p) (sk_succ C (p + 1)) z = 0) (h : ∃ y, fch f hf hs (p + 1) z = jj (p + 1) y) :
    ∃ x, jj (p + 1) x = z := by
  obtain ⟨w, rfl⟩ := lift_cyc (p + 1) (skm (Nat.zero_le _)) z hz
  obtain ⟨y, hy⟩ := h
  rw [nat2] at hy
  have e1 : hm (p + 1) _ _ f (hf.mono (skc _)) (hs _) (hs _) w = ic (p + 1) (empty_subset _) (skm (C := C') (Nat.zero_le (p + 2))) subset_rfl (empty_subset _) y := by
    refine sub_eq_zero.1 (base_inj (p + 1) _ _ ?_)
    rw [map_sub, hy, ic_ic]; exact sub_self _
  have e2 : bd p (empty_subset (Sk C 0)) (skm (Nat.zero_le (p + 2))) w = 0 := by
    refine hi ?_
    rw [map_zero]
    refine (hm_bd p (empty_subset _) (skm (Nat.zero_le (p + 2))) (empty_subset _) (skm (Nat.zero_le (p + 2))) f (hf.mono (skc _)) (hs _) (hs 0) (mapsTo_empty _ _) w).trans ?_
    rw [e1]
    exact (ex_out p (empty_subset _) (skm (Nat.zero_le (p + 2))) _).2 ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := (ex_out p (empty_subset _) (skm (Nat.zero_le (p + 2))) w).1 e2
  refine ⟨x, ?_⟩
  rw [← hx, ic_ic]; rfl

/-- condition `h3` of the stable isomorphism -/
theorem top_three {M : ℕ} (hM : C ⊆ Sk C (p + 2)) (hsu : Surjective (fs f hf hs p)) (h0 : ∀ z : Hp p (empty_subset C), z = 0) (y)
    (hy : bd p (sk_succ C' p) (sk_succ C' (p + 1)) y = 0) :
    ∃ z, bd p (sk_succ C p) (sk_succ C (p + 1)) z = 0 ∧ ∃ k, y = fch f hf hs (p + 1) z + jj (p + 1) k := by
  obtain ⟨w, rfl⟩ := lift_cyc (p + 1) (skm (Nat.zero_le _)) y hy
  obtain ⟨s, hs1⟩ := hsu (bd p (empty_subset _) (skm (Nat.zero_le (p + 2))) w)
  have h1 : ic p (empty_subset (Sk C 0)) (empty_subset (Sk C (p + 2))) (skm (Nat.zero_le _)) subset_rfl s = 0 := by
    have := ic_ic p (h := empty_subset (Sk C 0)) (h' := empty_subset C) (h'' := empty_subset (Sk C (p + 2))) (skc 0) subset_rfl hM subset_rfl s
    exact (this.symm.trans (congrArg _ (h0 _))).trans (map_zero _)
  obtain ⟨w', hw'⟩ := (ex_in p (empty_subset _) (skm (Nat.zero_le (p + 2))) s).1 h1
  refine ⟨_, cyc_ic (p + 1) (skm (Nat.zero_le _)) w', ?_⟩
  have h2 : bd p (empty_subset _) (skm (Nat.zero_le (p + 2))) (w - hm (p + 1) _ _ f (hf.mono (skc _)) (hs _) (hs _) w') = 0 := by
    rw [map_sub, sub_eq_zero, ← hs1, ← hw']
    exact hm_bd p (empty_subset _) (skm (Nat.zero_le (p + 2))) (empty_subset _) (skm (Nat.zero_le (p + 2))) f (hf.mono (skc _)) (hs _) (hs 0) (mapsTo_empty _ _) w'
  obtain ⟨k, hk⟩ := (ex_out p (empty_subset _) (skm (Nat.zero_le (p + 2))) _).1 h2
  refine ⟨k, ?_⟩
  have h3 : jj (p + 1) k = ic (p + 1) (skm (C := C') (Nat.zero_le (p + 2))) (sk_succ C' (p + 1)) subset_rfl (skm (Nat.zero_le _)) (w - hm (p + 1) _ _ f (hf.mono (skc _)) (hs _) (hs _) w') := by
    rw [← hk, ic_ic]; rfl
  rw [h3, map_sub, nat2]; abel

end top

end map

end N3LAT

end

section

set_option linter.unusedSectionVars false

namespace N3LAT

open Function N3CANC

open scoped MonoidAlgebra

section tw

variable {N : Type} [Group N] (χ : N →* ℤˣ)

/-- the ring automorphism `g ↦ χ(g) g` of `ℤ[N]` -/
noncomputable def sig : ℤ[N] →+* ℤ[N] := (MonoidAlgebra.lift ℤ ℤ[N] N
  { toFun := fun g => MonoidAlgebra.single g ((χ g : ℤˣ) : ℤ)
    map_one' := by simp [MonoidAlgebra.one_def]
    map_mul' := fun g h => by rw [MonoidAlgebra.single_mul_single]; simp }).toRingHom

theorem sig_single (g : N) (n : ℤ) : sig χ (MonoidAlgebra.single g n) = MonoidAlgebra.single g (n * (χ g : ℤˣ)) := by
  change MonoidAlgebra.lift ℤ ℤ[N] N _ (MonoidAlgebra.single g n) = _
  rw [MonoidAlgebra.lift_single]; simp

theorem sig_sig (r : ℤ[N]) : sig χ (sig χ r) = r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g m => rw [sig_single, sig_single, mul_assoc, ← Units.val_mul, Int.units_mul_self]; simp

def Tw (_χ : N →* ℤˣ) (M : Type) : Type := M

instance (M : Type) [h : AddCommGroup M] : AddCommGroup (Tw χ M) := h

noncomputable instance (M : Type) [AddCommGroup M] [Module ℤ[N] M] : Module ℤ[N] (Tw χ M) := Module.compHom M (sig χ)

variable {M M' : Type} [AddCommGroup M] [Module ℤ[N] M] [AddCommGroup M'] [Module ℤ[N] M']

theorem tw_smul (r : ℤ[N]) (x : M) : (r • (show Tw χ M from x) : Tw χ M) = (sig χ r • x : M) := rfl

noncomputable def twL (f : M →ₗ[ℤ[N]] M') : Tw χ M →ₗ[ℤ[N]] Tw χ M' where
  toFun := f
  map_add' := map_add f
  map_smul' r x := f.map_smul (sig χ r) (show M from x)

noncomputable def twE (f : M ≃ₗ[ℤ[N]] M') : Tw χ M ≃ₗ[ℤ[N]] Tw χ M' :=
  { twL χ f.toLinearMap with
    invFun := f.symm
    left_inv := f.left_inv
    right_inv := f.right_inv }

noncomputable def untwE (f : Tw χ M ≃ₗ[ℤ[N]] Tw χ M') : M ≃ₗ[ℤ[N]] M' where
  toFun := f
  map_add' := map_add f
  map_smul' r x := by
    have h : f (sig χ (sig χ r) • x : M) = (sig χ (sig χ r) • (show M' from f x) : M') := f.map_smul (sig χ r) (show Tw χ M from x)
    rw [sig_sig] at h
    exact h
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv

noncomputable def twFree (s : ℕ) : Tw χ (Fin s → ℤ[N]) ≃ₗ[ℤ[N]] (Fin s → ℤ[N]) where
  toFun x := fun i => sig χ ((show Fin s → ℤ[N] from x) i)
  map_add' x y := funext fun i => map_add (sig χ) _ _
  map_smul' r x := funext fun i => by
    change sig χ (sig χ r * (show Fin s → ℤ[N] from x) i) = r * sig χ ((show Fin s → ℤ[N] from x) i)
    rw [map_mul, sig_sig]
  invFun x := fun i => sig χ (x i)
  left_inv x := funext fun i => sig_sig χ _
  right_inv x := funext fun i => sig_sig χ _

noncomputable def twKer (b : M →ₗ[ℤ[N]] M') : Tw χ (LinearMap.ker b) ≃ₗ[ℤ[N]] LinearMap.ker (twL χ b) where
  toFun x := ⟨(show LinearMap.ker b from x).1, (show LinearMap.ker b from x).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (⟨x.1, x.2⟩ : LinearMap.ker b)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 14.1 for a twisted kernel.** -/
theorem cancel_tw [Fintype N] (hJac : JacobinskiSFC.{0}) (s : ℕ) {F G L K : Type} [AddCommGroup F] [AddCommGroup G] [AddCommGroup L] [AddCommGroup K]
    [Module ℤ[N] F] [Module ℤ[N] G] [Module ℤ[N] L] [Module ℤ[N] K] [hL : Module.Free ℤ L]
    (eF : F ≃ₗ[ℤ[N]] (Fin s → ℤ[N])) (eG : G ≃ₗ[ℤ[N]] (Fin s → ℤ[N])) (a : F →ₗ[ℤ[N]] L) (b : G →ₗ[ℤ[N]] L) (ha : Surjective a) (hb : Surjective b)
    (κ : K ≃ₗ[ℤ[N]] LinearMap.ker b) (hR : NoQuaternionFactor N (Tw χ K)) (hJ : TraceHyp N (Tw χ K)) : ∃ f : F ≃ₗ[ℤ[N]] G, ∀ x, b (f x) = a x := by
  have : Module.Free ℤ (Tw χ L) := hL
  obtain ⟨f, hf⟩ := cancel_of_equiv hJac s ((twE χ eF).trans (twFree χ s)) ((twE χ eG).trans (twFree χ s)) (twL χ a) (twL χ b) ha hb
    ((twE χ κ).trans (twKer χ b)) hR hJ
  exact ⟨untwE χ f, hf⟩

end tw

theorem TF.free {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (h : TF M) : Module.Free ℤ M := by
  have : Module.IsTorsionFree ℤ M := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun n z hz => ?_
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (h n z hn hz)
  exact Module.free_of_finite_type_torsion_free'

end N3LAT

end

section

set_option linter.unusedSectionVars false

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex N3CANC

open scoped MonoidAlgebra

section

variable {N : Type} [Group N] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] {S : Set X} [RelCWComplex (univ : Set X) S] {T : Set Y} [RelCWComplex (univ : Set Y) T]
  (a : CellAct N S) (b : CellAct N T)

/-- the pair (all cells of dimension `≤ q`, empty set) -/
def CellAct.topP (q : ℕ) : IPair N X := ⟨∅, Sk univ (q + 1), empty_subset _, fun _ => mapsTo_empty _ _, a.sk_inv (q + 1)⟩

theorem eqv_id (P : IPair N X) (g : N) (x : X) (_ : x ∈ P.B) : id (g • x) = g • id x := rfl

/-- the top homology in the top chain group, as a linear map -/
noncomputable def CellAct.jL (q : ℕ) : HM q (a.topP q) →ₗ[ℤ[N]] HM q (a.skP q) :=
  hmL q (a.topP q) (a.skP q) id continuousOn_id (fun _ hx => hx) (fun _ hx => hx.elim) (eqv_id _)

/-- the differential, as a linear map -/
noncomputable def CellAct.dL (i : ℕ) : HM (i + 1) (a.skP (i + 1)) →ₗ[ℤ[N]] HM i (a.skP i) := bdL i (a.skP i) (a.skP (i + 1)) rfl

theorem CellAct.dL_apply (i : ℕ) (x : HM (i + 1) (a.skP (i + 1))) : a.dL i x = bd i (sk_succ univ i) (sk_succ univ (i + 1)) x :=
  ic_self i (h := sk_succ univ i) (h' := sk_succ univ i) subset_rfl subset_rfl _

variable (f : X → Y) (hf : Continuous f) (he : ∀ g : N, ∀ x, f (g • x) = g • f x) (hs : ∀ i, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i))

/-- the chain map, as a linear map -/
noncomputable def fL (i : ℕ) : HM i (a.skP i) →ₗ[ℤ[N]] HM i (b.skP i) := hmL i (a.skP i) (b.skP i) f hf.continuousOn (hs _) (hs _) (fun g x _ => he g x)

/-- the map on the top homology, as a linear map -/
noncomputable def kL (q : ℕ) : HM q (a.topP q) →ₗ[ℤ[N]] HM q (b.topP q) := hmL q (a.topP q) (b.topP q) f hf.continuousOn (hs _) (mapsTo_empty _ _) (fun g x _ => he g x)

theorem cyc_iff (i : ℕ) (x : HM i (a.skP i)) : Cycl (CX := fun i => HM i (a.skP i)) a.dL i x ↔ Cyc (univ : Set X) i x := by
  cases i with
  | zero => exact Iff.rfl
  | succ i => change a.dL i x = 0 ↔ _; rw [a.dL_apply]; exact Iff.rfl

variable [Fintype N] [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)]

end

end N3LAT

end

section

set_option linter.unusedSectionVars false

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric N3CANC

open scoped MonoidAlgebra ContinuousMap

/-- `H_k(Z; ℤ)`, the integral singular homology -/
def Hh (k : ℕ) (Z : Type) [TopologicalSpace Z] : Type := ((singularChains ℤ).obj (TopCat.of Z)).homology k

noncomputable instance (k : ℕ) (Z : Type) [TopologicalSpace Z] : AddCommGroup (Hh k Z) :=
  inferInstanceAs (AddCommGroup (((singularChains ℤ).obj (TopCat.of Z)).homology k : ModuleCat.{0} ℤ))

/-- the map in homology of a continuous map -/
noncomputable def hh (k : ℕ) {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] (f : C(Z, Z')) : Hh k Z →+ Hh k Z' := (f.singularHomologyMap ℤ k).toAddMonoidHom

section bridge

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem hh_comp (k : ℕ) {W : Type} [TopologicalSpace W] (g : C(Z', W)) (f : C(Z, Z')) (x : Hh k Z) : hh k (g.comp f) x = hh k g (hh k f x) :=
  ContinuousMap.singularHomologyMap_comp g f x

theorem hh_id (k : ℕ) (x : Hh k Z) : hh k (ContinuousMap.id Z) x = x := ContinuousMap.singularHomologyMap_id x

theorem hh_equiv (k : ℕ) (e : Z ≃ₕ Z') : Bijective (hh k e.toFun) := e.bijective_singularHomologyMap ℤ k

/-- the homology of a set as homology relative to the empty set -/
noncomputable def pp (k : ℕ) (B : Set X) : Hh k B →+ Hp k (empty_subset B) :=
  ah (M := ((singularChains ℤ).obj (TopCat.of B)).homology k) ((TopPair.ofInclusion (X := TopCat.of X) (empty_subset B)).singularHomologyπ Rz k)

theorem pp_bij (k : ℕ) (B : Set X) : Bijective (pp k B) := by
  let P := TopPair.ofInclusion (X := TopCat.of X) (empty_subset B)
  have hP : IsEmpty P.snd := ⟨fun x => x.2⟩
  let g : P ⟶ TopPair.incl.obj P.fst := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x => (hP.false x).elim, @continuous_of_const _ _ _ _ _ fun x => (hP.false x).elim⟩) (by ext x; exact (hP.false x).elim)
  let e : TopPair.incl.obj P.fst ≅ P := ⟨TopPair.j P, g, by apply TopPair.hom_ext_of_fst; rfl, by apply TopPair.hom_ext_of_fst; rfl⟩
  have h1 : IsIso ((TopPair.incl.obj P.fst).singularHomologyπ Rz k) := by
    have h := TopPair.singularHomologyInclIso_hom_app (ModuleCat.{0} ℤ) Rz k P.fst
    have h2 := ((TopPair.singularHomologyInclIso (ModuleCat.{0} ℤ) Rz k).app P.fst).isIso_hom
    have h3 : IsIso ((TopPair.incl.obj P.fst).singularHomologyπ Rz k ≫ eqToHom (TopPair.singularHomologyFunctor_obj (TopPair.incl.obj P.fst) Rz k).symm) :=
      Eq.mp (congrArg (fun t => IsIso t) h) h2
    exact IsIso.of_isIso_comp_right _ (eqToHom (TopPair.singularHomologyFunctor_obj (TopPair.incl.obj P.fst) Rz k).symm)
  have h3 : IsIso (TopPair.singularHomologyMap e.hom Rz k) := (TopPair.singularHomologyMapIso Rz e k).isIso_hom
  have h4 := TopPair.singularHomologyπ_naturality (P := TopPair.incl.obj P.fst) (P' := P) (f := e.hom) (R := Rz) k
  have h5 : IsIso (P.singularHomologyπ Rz k) := by
    have : IsIso (TopPair.Hom.fst e.hom) := inferInstanceAs (IsIso (𝟙 _))
    exact TopPair.isIso_singularHomologyπ_of_isIso_comp (P := TopPair.incl.obj P.fst) (P' := P) (f := e.hom) (R := Rz) inferInstance
  exact (ConcreteCategory.isIso_iff_bijective _).1 h5

theorem pp_nat (k : ℕ) {B : Set X} {B' : Set Y} (f : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B') (x : Hh k B) :
    hm k (empty_subset B) (empty_subset B') f hc hB (mapsTo_empty _ _) (pp k B x) = pp k B' (hh k ⟨hB.restrict, hc.mapsToRestrict hB⟩ x) := by
  have h := TopPair.singularHomologyπ_naturality (f := pm (empty_subset B) (empty_subset B') f hc hB (mapsTo_empty _ _)) (R := Rz) k
  exact (congrArg (fun t => ah t x) h).symm

/-- the homology of a space that is identified with a subset -/
noncomputable def br (k : ℕ) {B : Set X} (e : Z ≃ₜ B) : Hh k Z →+ Hp k (empty_subset B) := (pp k B).comp (hh k (e : C(Z, B)))

theorem br_bij (k : ℕ) {B : Set X} (e : Z ≃ₜ B) : Bijective (br k e) := (pp_bij k B).comp (hh_equiv k e.toHomotopyEquiv)

theorem br_nat (k : ℕ) {B : Set X} {B' : Set Y} (e : Z ≃ₜ B) (e' : Z' ≃ₜ B') (F : C(Z, Z')) (f : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B')
    (h : ∀ z, f (e z) = e' (F z)) (x : Hh k Z) : hm k (empty_subset B) (empty_subset B') f hc hB (mapsTo_empty _ _) (br k e x) = br k e' (hh k F x) := by
  refine (pp_nat k f hc hB _).trans (congrArg (pp k B') ?_)
  rw [← hh_comp, ← hh_comp]
  exact congrArg (fun t => hh k t x) (ContinuousMap.ext fun z => Subtype.ext (h z))

theorem br_bij_iff (k : ℕ) {B : Set X} {B' : Set Y} (e : Z ≃ₜ B) (e' : Z' ≃ₜ B') (F : C(Z, Z')) (f : X → Y) (hc : ContinuousOn f B) (hB : MapsTo f B B')
    (h : ∀ z, f (e z) = e' (F z)) : Bijective (hm k (empty_subset B) (empty_subset B') f hc hB (mapsTo_empty _ _)) ↔ Bijective (hh k F) := by
  have h1 : (hm k (empty_subset B) (empty_subset B') f hc hB (mapsTo_empty _ _)) ∘ br k e = br k e' ∘ hh k F := funext fun x => br_nat k e e' F f hc hB h x
  rw [← (br_bij k e).of_comp_iff, h1, (br_bij k e').of_comp_iff']

end bridge

section rep

variable {N : Type} [Group N]

/-- the action of `N` on homology, twisted by a sign character -/
noncomputable def hrepT (χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] : N →* Module.End ℤ (Hh k Z) where
  toFun g := ((χ g : ℤˣ) : ℤ) • (hh k (⟨fun z => g • z, continuous_const_smul g⟩ : C(Z, Z))).toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun x => ?_
    have h : (⟨fun z => (1 : N) • z, continuous_const_smul 1⟩ : C(Z, Z)) = ContinuousMap.id Z := ContinuousMap.ext fun z => one_smul N z
    rw [map_one, h]
    exact (one_smul ℤ _).trans (hh_id k x)
  map_mul' g g' := by
    refine LinearMap.ext fun x => ?_
    have h : (⟨fun z => (g * g') • z, continuous_const_smul (g * g')⟩ : C(Z, Z)) =
        (⟨fun z => g • z, continuous_const_smul g⟩ : C(Z, Z)).comp ⟨fun z => g' • z, continuous_const_smul g'⟩ := ContinuousMap.ext fun z => mul_smul g g' z
    rw [map_mul, h, Units.val_mul]
    change (((χ g : ℤˣ) : ℤ) * ((χ g' : ℤˣ) : ℤ)) • hh k _ x = ((χ g : ℤˣ) : ℤ) • hh k _ (((χ g' : ℤˣ) : ℤ) • hh k _ x)
    rw [hh_comp, map_zsmul, mul_smul]

def KTw (_χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] : Type := Hh k Z

noncomputable instance (χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] : AddCommGroup (KTw χ k Z) := inferInstanceAs (AddCommGroup (Hh k Z))

noncomputable instance (χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] : Module ℤ[N] (KTw χ k Z) := repMod (hrepT χ k Z)

variable {X : Type} [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X]

theorem ktw_equiv (χ : N →* ℤˣ) (k : ℕ) (P : IPair N X) (hA : P.A = ∅) (hB : P.B = univ) : Nonempty (KTw χ k X ≃ₗ[ℤ[N]] Tw χ (HM k P)) := by
  obtain ⟨A, B, h, iA, iB⟩ := P
  change A = ∅ at hA; change B = univ at hB
  subst hA hB
  let e : X ≃ₜ (univ : Set X) := (Homeomorph.Set.univ X).symm
  let φ : KTw χ k X →ₗ[ℤ[N]] Tw χ (HM k (⟨∅, univ, h, iA, iB⟩ : IPair N X)) := toLin (br k e : Hh k X →+ Hp k (empty_subset (univ : Set X))) fun g x => by
    have h1 : (MonoidAlgebra.single g 1 : ℤ[N]) • x = (((χ g : ℤˣ) : ℤ) • hh k (⟨fun z => g • z, continuous_const_smul g⟩ : C(X, X)) x : Hh k X) := by
      exact (repMod_single (hrepT χ k X) g 1 x).trans (one_smul ℤ _)
    rw [h1]
    refine (map_zsmul (br k e) _ _).trans ?_
    have h2 : ∀ y : HM k (⟨∅, univ, h, iA, iB⟩ : IPair N X), (MonoidAlgebra.single g 1 : ℤ[N]) • (show Tw χ (HM k (⟨∅, univ, h, iA, iB⟩ : IPair N X)) from y) =
        (((χ g : ℤˣ) : ℤ) • (MonoidAlgebra.single g 1 : ℤ[N]) • y : HM k (⟨∅, univ, h, iA, iB⟩ : IPair N X)) := by
      intro y
      rw [tw_smul, sig_single, one_mul, ← smul_assoc]
      congr 1; simp
    refine Eq.trans ?_ (h2 _).symm
    refine congrArg (fun t : Hp k (empty_subset (univ : Set X)) => ((χ g : ℤˣ) : ℤ) • t) ?_
    refine Eq.trans ?_ (hsmul k (⟨∅, univ, h, iA, iB⟩ : IPair N X) g (br k e x)).symm
    exact (br_nat k e e (⟨fun z => g • z, continuous_const_smul g⟩ : C(X, X)) (fun x => g • x) (gcont g _) (iB g) (fun _ => rfl) x).symm
  exact ⟨LinearEquiv.ofBijective φ (br_bij k e)⟩

end rep

section transport

variable {N : Type} [Group N] [Fintype N] {K K' : Type} [AddCommGroup K] [Module ℤ[N] K] [AddCommGroup K'] [Module ℤ[N] K']

theorem nqf_transport (κ : K ≃ₗ[ℤ[N]] K') (hR : NoQuaternionFactor N K) : NoQuaternionFactor N K' := by
  intro B _ _
  obtain ⟨t⟩ := ct_transport κ
  exact ⟨fun e => (hR B).false (t.trans e)⟩

theorem trace_transport (κ : K ≃ₗ[ℤ[N]] K') (hJ : TraceHyp N K) : TraceHyp N K' := by
  rcases hJ with h | ⟨B, hB, hσ, hI, hK⟩
  · exact Or.inl (top_unique (h ▸ traceIdeal_transport κ))
  · refine Or.inr ⟨B, hB, hσ, fun r hr => traceIdeal_transport κ (hI r hr), fun k hk => ?_⟩
    have h1 : κ.symm k = 0 := hK _ (map_invB κ.symm.toLinearMap hk)
    exact κ.symm.map_eq_zero_iff.1 h1

end transport

section wedge

open TopCat

/-- facts on a space that is homotopy equivalent to a wedge of `r` spheres of dimension `q ≥ 2` -/
structure WF (r q : ℕ) (Z : Type) [TopologicalSpace Z] : Prop where
  sc : SimplyConnectedSpace Z
  pi : ∀ z : Z, ∀ k < q, Subsingleton (HomotopyGroup (Fin k) Z z)
  zero : ∀ k, k ≠ 0 → k ≠ q → ∀ x : Hh k Z, x = 0
  top : Nonempty (Hh q Z ≃+ (Fin r → ℤ))

theorem wf_of_equiv (r q : ℕ) (hq : 2 ≤ q) (Z : Type) [TopologicalSpace Z] (h : Nonempty (Z ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q))) : WF r q Z := by
  obtain ⟨e⟩ := h
  let W := TopCat.sphereWedge.{0} (fun _ : Fin r => q)
  have hsc : SimplyConnectedSpace W := simplyConnectedSpace_sphereWedge_const (Fin r) hq
  have hcon : TopologicalSpace.IsNConnected (q - 1) W := isNConnected_sphereWedge_const (Fin r) (by omega)
  have hcon' : TopologicalSpace.IsNConnected (q - 1) Z := (ContinuousMap.HomotopyEquiv.isNConnected_space_iff e).2 hcon
  refine ⟨e.simplyConnectedSpace, fun z k hk => hcon'.2 k (by omega) z, fun k hk0 hkq x => ?_, ?_⟩
  · refine (hh_equiv k e).1 ?_
    rw [map_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have h1 := (isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := ℤ) (dim := fun _ : Fin r => q) (q := m + 1) (fun _ => Ne.symm hkq)).of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app W).symm
    have := ModuleCat.subsingleton_of_isZero h1
    exact Subsingleton.elim (α := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).obj W : ModuleCat.{0} ℤ)) _ _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    let e1 : Hh (m + 1) Z ≃+ Hh (m + 1) W := AddEquiv.ofBijective (hh (m + 1) e.toFun) (hh_equiv (m + 1) e)
    let e2 := (((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app W).toLinearEquiv).toAddEquiv
    let e3 := (reducedSingularHomologySphereWedgeLinearEquiv (K := ℤ) (fun _ : Fin r => m + 1) (m + 1)).toAddEquiv
    let e4 : ({i : Fin r // m + 1 = m + 1} →₀ ℤ) ≃+ (Fin r → ℤ) :=
      ((Finsupp.domLCongr (Equiv.subtypeUnivEquiv fun _ => rfl) : ({i : Fin r // m + 1 = m + 1} →₀ ℤ) ≃ₗ[ℤ] (Fin r →₀ ℤ)).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r))).toAddEquiv
    exact ⟨e1.trans ((show Hh (m + 1) W ≃+ _ from e2.symm).trans (e3.trans e4))⟩

end wedge

end N3LAT

end

section

set_option linter.unusedSectionVars false

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex N3CANC

open scoped MonoidAlgebra ContinuousMap

theorem conv_zero {X : Type} [TopologicalSpace X] {A B : Set X} (h : A = B) (k : ℕ) (P : ∀ z : Hp k (empty_subset A), z = 0) : ∀ z : Hp k (empty_subset B), z = 0 := by
  subst h; exact P

theorem conv_tf {X : Type} [TopologicalSpace X] {A B : Set X} (h : A = B) (k : ℕ) (P : TF (Hp k (empty_subset A))) : TF (Hp k (empty_subset B)) := by
  subst h; exact P

theorem sub_skel {X : Type} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D] (M : ℕ) (h : ∀ n ≥ M, IsEmpty (cell C n)) : C ⊆ Sk C M := by
  have h1 : ∀ k, Sk C (M + k) ⊆ Sk C M := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih =>
      intro x hx
      obtain hx | ⟨j, -⟩ := mem_skeletonLT_or_exists_map (C := C) (n := M + k) (x := x) hx
      · exact ih hx
      · exact ((h (M + k) (Nat.le_add_right _ _)).false j).elim
  intro x hx
  rw [← iUnion_skeletonLT_eq_complex (C := C)] at hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  exact h1 n (skm (Nat.le_add_left n M) hn)

section core

variable {N : Type} [Group N] [Fintype N] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] {S : Set X} [RelCWComplex (univ : Set X) S] {T : Set Y} [RelCWComplex (univ : Set Y) T]
  (a : CellAct N S) (b : CellAct N T) [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)]

theorem hm_bij_of_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {A B : Set X} {A' B' : Set Y} {h : A ⊆ B} {h' : A' ⊆ B'} (φ : Hp k h →+ Hp k h')
    (h1 : ∀ z : Hp k h, z = 0) (h2 : ∀ z : Hp k h', z = 0) : Bijective φ :=
  ⟨fun x y _ => (h1 x).trans (h1 y).symm, fun y => ⟨0, (h2 _).trans (h2 y).symm⟩⟩

end core

/-- **`N`-CW structure** on a CW complex `X` with an action of the discrete group `N`: `N` acts on the set of cells of each dimension, and the characteristic
map of `g • e` is `g` after the characteristic map of `e` on the closed ball.  (So an element that fixes a cell fixes each of its points: this is the usual
notion of a `G`-CW complex.) -/
structure NCW (N X : Type) [Group N] [TopologicalSpace X] [MulAction N X] [CWComplex (univ : Set X)] where
  act : ∀ n, MulAction N (cell (univ : Set X) n)
  map_act : ∀ n (g : N) (e : cell (univ : Set X) n), ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n ((act n).smul g e) y = g • map n e y

/-- an `N`-invariant subcomplex -/
structure NCW.Sub {N X : Type} [Group N] [TopologicalSpace X] [MulAction N X] [CWComplex (univ : Set X)] (c : NCW N X) where
  S : Subcomplex (univ : Set X)
  inv : ∀ n (g : N) (e : cell (univ : Set X) n), e ∈ S.I n → (c.act n).smul g e ∈ S.I n

/-- the cells that are not in the subcomplex are free -/
def NCW.Sub.Free {N X : Type} [Group N] [TopologicalSpace X] [MulAction N X] [CWComplex (univ : Set X)] {c : NCW N X} (s : c.Sub) : Prop :=
  ∀ n (g : N) (e : cell (univ : Set X) n), e ∉ s.S.I n → (c.act n).smul g e = e → g = 1

section final

variable {N : Type} [Group N] {X : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] [CWComplex (univ : Set X)]
  {c : NCW N X} (s : c.Sub)

theorem NCW.Sub.set_inv (g : N) (x : X) (hx : x ∈ s.S) : g • x ∈ s.S := by
  rw [← SetLike.mem_coe, ← s.S.union_closedCell] at hx ⊢
  rcases hx with hx | hx
  · exact hx.elim
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨⟨e, he⟩, y, hy, rfl⟩ := mem_iUnion.1 hn
    refine Or.inr (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨_, s.inv n g e he⟩, y, hy, ?_⟩⟩)
    exact c.map_act n g e y hy

/-- the action on the relative cells -/
@[no_expose] noncomputable def NCW.Sub.cellAct (hf : s.Free) : @CellAct N _ X _ _ (s.S : Set X) s.S.relCWComplex :=
  @CellAct.mk N _ X _ _ (s.S : Set X) s.S.relCWComplex
    (fun n g e => ⟨(c.act n).smul g e.1, fun h => e.2 (by
      have h2 := s.inv n g⁻¹ _ h
      let _ := c.act n
      change g⁻¹ • g • e.1 ∈ s.S.I n at h2
      rwa [inv_smul_smul] at h2)⟩)
    (fun n e => Subtype.ext ((c.act n).one_smul e.1))
    (fun n g g' e => Subtype.ext ((c.act n).mul_smul g g' e.1))
    (fun n g e y hy => c.map_act n g e.1 y hy)
    (fun n g e h => hf n g e.1 e.2 (congrArg Subtype.val h))
    (fun g x hx => s.set_inv g x hx)

end final

end N3LAT

end
