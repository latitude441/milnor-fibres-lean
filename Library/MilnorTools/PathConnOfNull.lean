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
import all Library.ThirdParty.Algebra.Category.ModuleCat.Finrank
import all Library.ThirdParty.Algebra.Category.ModuleCat.ULift
import all Library.ThirdParty.Algebra.Group.ZMultiples
import all Library.ThirdParty.Algebra.Homology.AcyclicModels
import all Library.ThirdParty.Algebra.Homology.Boundaries
import all Library.ThirdParty.Algebra.Homology.ComplexShape.Basic
import all Library.ThirdParty.Algebra.Homology.EulerCharacteristic.ChainComplex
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
import all Library.ThirdParty.AlgebraicTopology.Cellular.EulerCharacteristic.Basic
import all Library.ThirdParty.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import all Library.ThirdParty.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
import all Library.ThirdParty.AlgebraicTopology.Cellular.Homology
import all Library.ThirdParty.AlgebraicTopology.Cellular.Projective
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
import all Library.ThirdParty.Analysis.Convex.CoordinateSimplex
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
import all Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
import all Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.Shellability
import all Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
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
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.SimplexHorn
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
import all Library.ThirdParty.Topology.Homeomorph.SetCongr
import all Library.ThirdParty.Topology.Homotopy.AvoidPoint
import all Library.ThirdParty.Topology.Homotopy.Contractible
import all Library.ThirdParty.Topology.Homotopy.Cube.Basic
import all Library.ThirdParty.Topology.Homotopy.Cube.Concatenation
import all Library.ThirdParty.Topology.Homotopy.Cube.OpenBox
import all Library.ThirdParty.Topology.Homotopy.Cube.Radius
import all Library.ThirdParty.Topology.Homotopy.DeformationRetract
import all Library.ThirdParty.Topology.Homotopy.Extension.Ball
import all Library.ThirdParty.Topology.Homotopy.Extension.Basic
import all Library.ThirdParty.Topology.Homotopy.Extension.CWComplex
import all Library.ThirdParty.Topology.Homotopy.Extension.Collapse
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
import all Library.ThirdParty.Topology.Homotopy.Quotient
import all Library.ThirdParty.Topology.JordanCurve.Basic
import all Library.ThirdParty.Topology.LocallyConnected
import all Library.ThirdParty.Topology.MetricSpace.Isometry.Basic
import all Library.ThirdParty.Topology.PathComponent
import all Library.ThirdParty.Topology.PiCurry
import all Library.ThirdParty.Topology.Sets.FinTwo
import all Library.ThirdParty.Topology.UnitInterval.Contractible
import all Library.ThirdParty.Topology.WedgeSum
public import Library.MilnorTools.RotToPMul
public import Library.MilnorTools.NumberEqAbs
public import Library.MilnorTools.OrderOfFree
public import Library.MilnorTools.FanOfUnique
public import Library.MilnorTools.ToRightInsInl
public import Library.MilnorTools.PathConnOfHom
public import Library.ThirdParty.Extra.Bouq
public import Library.ThirdParty.AlgebraicTopology.Sphere.CubeQuotient
public import Library.ThirdParty.AlgebraicTopology.Cellular.Projective
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import Library.ThirdParty.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

@[expose] public section

/-!
# Half of a complete fan is a wedge of spheres, and the rotation rows

HAND PROOF of `unitProof_ROTHTY`.
1. `null_of_codim`. A map of the sphere `S^j` into the complement of a finite number of subspaces of codimension greater than `j + 1` is null-homotopic. Approximate the map, take the cone from a general point, and use the straight-line homotopy for the approximation.
2. `null_half`. Take a complete simplicial fan in `E` with the vertices in `A0 ∪ A1`, whose faces in `A1` have at most `n1` vertices, and let `n1 + j + 1 < dim E`. The points off the cones on `A1` retract to the part on `A0`. So by step 1 the maps of `S^j` into that part are null-homotopic.
3. `pathConn_of_null`, `nconn_of_null`. So the part is path connected, and it is connected up to its dimension less one.
4. `wedge_of_null`. A finite complex of dimension at most `d` that is `(d - 1)`-connected is a wedge of `d`-spheres (`wedge_low` for `d ≤ 1`, `wedge_high` for `d ≥ 2`). The number of spheres is the absolute value of the reduced Euler number (`wedge_number`).
5. `half_top`, `half_wedge`. If `n0 + n1 = dim E`, then the half on `A0` has the dimension `n0 - 1`, and by steps 3 and 4 it is a wedge of spheres of this dimension.
6. `link_data`, `link_wedge`, `half_hcm`. The link of a face of the half is the half of the link fan. So the same statement holds for the links.
7. `rows_proof`, `rowsm_proof`, `rowsm2_proof`. The orbit complex of a set of rotation maps is, up to the names of the vertices, each half of the orbit complex of the doubled complete fan (`half_eq`, `half_eqM`). It has the dimension `s - 1`, and `dim E = 2s`. The known reduced Euler number gives `(N + 1)^s` spheres with `N = mh`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace ROTHTY

open F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY

open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

def WEDGES {V : Type} [LinearOrder V] (K : Finset (Finset V)) (s N : ℕ) : Prop :=
  Nonempty (P7C55S.Realization K ≃ₕ P7C55S.SphereWedge ((s : ℤ) - 1) ((N + 1) ^ s)) ∧
  (∀ σ ∈ K, σ.card ≤ s ∧ dim (link K σ) = (s : ℤ) - σ.card - 1 ∧
    Nonempty (P7C55S.Realization (link K σ) ≃ₕ P7C55S.SphereWedge ((s : ℤ) - σ.card - 1) (LCTRE.rchi (link K σ)).natAbs)) ∧
  REM8.IsHCM K

/-- **(1) THE HALF OF A COMPLETE FAN.** Let `(ρ, Φ)` be a complete simplicial fan in the subspace `E` of a real vector space. Let the finite sets `A0` and `A1` of vertices be disjoint
and contain the vertices of each face. Let each face inside `A0` have at most `n0` vertices and each face inside `A1` at most `n1` vertices, and let `n0 + n1 = dim E`. Let `X` be the
complex of the faces inside `A0`. Then for each face `σ` of `X` the link of `σ` in `X` has dimension `n0 - |σ| - 1` and is homotopy equivalent to a wedge of spheres of this dimension; the
number of the spheres is the absolute value of the reduced Euler number. The face `σ = ∅` gives `X`. And `X` is homotopy Cohen-Macaulay. -/
def HALF : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ →
    ∀ (A0 A1 : Finset ι) (n0 n1 : ℕ), (∀ c ∈ Φ, c ⊆ A0 ∪ A1) → Disjoint A0 A1 → (∀ c ∈ Φ, c ⊆ A0 → c.card ≤ n0) → (∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) →
      n0 + n1 = Module.finrank ℝ E →
        (∀ σ ∈ induced Φ A0, σ.card ≤ n0 ∧ dim (link (induced Φ A0) σ) = (n0 : ℤ) - σ.card - 1 ∧
          Nonempty (P7C55S.Realization (link (induced Φ A0) σ) ≃ₕ P7C55S.SphereWedge ((n0 : ℤ) - σ.card - 1) (LCTRE.rchi (link (induced Φ A0) σ)).natAbs)) ∧
        REM8.IsHCM (induced Φ A0)

/-- **(2) THE ROTATION ROWS, `m = 1`.** For each finite irreducible Coxeter system with a two-colouring (`Q`), each set `D ⊆ W` with its flat `V^D`, and each set `H` of pairs `(j, u)`: let `K`
be the orbit complex of the maps `R^j u`, `(j, u) ∈ H`, on the part of `CPF(W)` with all points in `V^D`, and let `s = dim_ℂ E(D, H)`. Then `WEDGES K s h`. -/
def ROWS : Prop :=
  ∀ (Q : CoxFactor) (D : Set Q.G) (H : Set (ℕ × Q.G)),
    WEDGES (orbitS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) (rowT Q.chi '' H)) (Module.finrank ℂ (ROTHOM.EF Q D H)) Q.chi.order

/-- **(3) THE ROTATION ROWS, `m ≥ 2`**: the same for `CPF^(m)(W)`, with `mh` in the place of `h` and `E(D, H)` the space `ROTLEV.EM`. -/
def ROWSM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (D : Set W) (H : Set (ℕ × W)),
      WEDGES (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) (Module.finrank ℂ (ROTLEV.EM cs χ m D H)) (m * χ.order)

def ROWSM2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (D : Set W) (H : Set (ℕ × W)),
      WEDGES (orbitS (FUSSFAN.cpfMOn cs χ m (fixSet cs D)) (rotT (FUSSFAN.exch χ) m '' H)) (Module.finrank ℂ (ROTLEV.EM cs (FUSSFAN.exch χ) m D H)) (m * (FUSSFAN.exch χ).order)

def UNIT_ROTHTY : Prop := HALF ∧ ROWS ∧ ROWSM ∧ ROWSM2

end ROTHTY

namespace ROTHTY

open Metric Module Set

/-- Two maps into `U` are homotopic if the segments between their values stay in `U`. -/
theorem line_homotopic {S N : Type} [TopologicalSpace S] [NormedAddCommGroup N] [NormedSpace ℝ N] {U : Set N} (f g : C(S, ↥U))
    (h : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (f x : N) + s • (g x : N) ∈ U) : f.Homotopic g := by
  refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2 : N) + (p.1 : ℝ) • (g p.2 : N), h p.2 _ p.1.2⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · apply Subtype.ext; simp
  · apply Subtype.ext; simp

/-- **GENERAL POSITION.** Let `U` be an open subset of a real space `N` of finite dimension, and let each point outside `U` lie in one of finitely many subspaces `L i` with
`dim (L i) + j + 1 < dim N`. Then each continuous map of the sphere `S^j` into `U` is homotopic in `U` to a constant map. -/
theorem null_of_codim {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] {j : ℕ} {I : Type} [Finite I]
    (L : I → Submodule ℝ N) (hL : ∀ i, finrank ℝ (L i) + j + 1 < finrank ℝ N) {U : Set N} (hU : IsOpen U) (hUL : ∀ x, x ∉ U → ∃ i, x ∈ L i)
    (f : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), ↥U)) : f.Nullhomotopic := by
  let E := EuclideanSpace ℝ (Fin (j + 1))
  let φ : C(↥(sphere (0 : E) 1), N) := ⟨fun x => (f x : N), continuous_subtype_val.comp f.continuous⟩
  obtain ⟨δ, hδ, hth⟩ := (isCompact_range φ.continuous).exists_thickening_subset_open hU (by rintro _ ⟨x, rfl⟩; exact (f x).2)
  have near : ∀ (x : ↥(sphere (0 : E) 1)) (y : N), dist y (φ x) < δ → y ∈ U := fun x y h => hth (mem_thickening_iff.2 ⟨_, ⟨x, rfl⟩, h⟩)
  have : TietzeExtension N := .of_tvs ℝ
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := (0 : E)) (ε := 1)) φ
  obtain ⟨G, hG, hd, -⟩ := F.continuous.exists_contDiff_approx (n := 1) (ε := fun _ => δ) continuous_const fun _ => hδ
  have hd' : ∀ x : ↥(sphere (0 : E) 1), dist (G x) (φ x) < δ := fun x => by
    have h2 : F x.1 = φ x := congrArg (fun k => k x) hF
    rw [← h2]; exact hd x.1
  let v : E := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hr : finrank ℝ ↥(Submodule.span ℝ {v})ᗮ = j := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    rw [finrank_span_singleton (by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv), finrank_euclideanSpace_fin] at h1
    omega
  let q : ∀ i, (L i) × ↥(Submodule.span ℝ {v})ᗮ × ℝ → N := fun i z => (z.1 : N) + z.2.2 • G (stereoInvFunAux v (z.2.1 : E))
  let q' : ∀ i, (L i) × ℝ → N := fun i z => (z.1 : N) + z.2 • G v
  have hq : ∀ i, ContDiff ℝ 1 (q i) := fun i => by
    have h1 : ContDiff ℝ 1 fun w : ↥(Submodule.span ℝ {v})ᗮ => G (stereoInvFunAux v (w : E)) :=
      hG.comp ((contDiff_stereoInvFunAux (m := 1) (v := v)).comp (Submodule.subtypeL (Submodule.span ℝ {v})ᗮ).contDiff)
    exact ((L i).subtypeL.contDiff.comp contDiff_fst).add ((contDiff_snd.comp contDiff_snd).smul (h1.comp (contDiff_fst.comp contDiff_snd)))
  have hq' : ∀ i, ContDiff ℝ 1 (q' i) := fun i =>
    ((L i).subtypeL.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  obtain ⟨p, hp⟩ : ∃ p : N, ∀ i, p ∉ range (q i) ∧ p ∉ range (q' i) := by
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i0⟩⟩
    · exact ⟨0, fun i => hI.elim i⟩
    · have hdim : dimH (⋃ i, (range (q i) ∪ range (q' i))) ≤ ((finrank ℝ N - 1 : ℕ) : ENNReal) := by
        rw [dimH_iUnion]
        refine iSup_le fun i => ?_
        rw [dimH_union]
        refine max_le ((hq i).dimH_range_le.trans ?_) ((hq' i).dimH_range_le.trans ?_)
        · rw [finrank_prod, finrank_prod, hr, finrank_self]
          exact_mod_cast (by have := hL i; omega : finrank ℝ (L i) + (j + 1) ≤ finrank ℝ N - 1)
        · rw [finrank_prod, finrank_self]
          exact_mod_cast (by have := hL i; omega : finrank ℝ (L i) + 1 ≤ finrank ℝ N - 1)
      have hlt : dimH (⋃ i, (range (q i) ∪ range (q' i))) < (finrank ℝ N : ENNReal) :=
        hdim.trans_lt (by exact_mod_cast (by have := hL i0; omega : finrank ℝ N - 1 < finrank ℝ N))
      obtain ⟨p, hp⟩ := (dense_compl_of_dimH_lt_finrank hlt).nonempty
      refine ⟨p, fun i => ⟨fun h => hp (mem_iUnion.2 ⟨i, Or.inl h⟩), fun h => hp (mem_iUnion.2 ⟨i, Or.inr h⟩)⟩⟩
  have key : ∀ (x : ↥(sphere (0 : E) 1)) (i : I) (r : ℝ) (l : N), l ∈ L i → l + r • G x ≠ p := by
    intro x i r l hl h
    by_cases hxv : (x : E) = v
    · exact (hp i).2 ⟨(⟨l, hl⟩, r), by rw [← h, hxv]⟩
    · refine (hp i).1 ⟨(⟨l, hl⟩, stereoToFun v x, r), ?_⟩
      rw [← h]
      exact congrArg (fun y => l + r • G y) (congrArg Subtype.val (stereo_left_inv hv hxv))
  have hcone : ∀ (x : ↥(sphere (0 : E) 1)), ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • G x + s • p ∈ U := by
    intro x s hs
    by_cases hs0 : s = 0
    · subst hs0
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact near x _ (hd' x)
    · by_contra hn
      obtain ⟨i, hi⟩ := hUL _ hn
      refine key x i (-(s⁻¹ * (1 - s))) (s⁻¹ • ((1 - s) • G x + s • p)) ((L i).smul_mem _ hi) ?_
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul, neg_smul]
      abel
  have hpU : p ∈ U := by
    have h := hcone ⟨v, by rw [mem_sphere_zero_iff_norm]; exact hv⟩ 1 ⟨zero_le_one, le_rfl⟩
    rwa [sub_self, zero_smul, one_smul, zero_add] at h
  let g : C(↥(sphere (0 : E) 1), ↥U) := ⟨fun x => ⟨G x, near x _ (hd' x)⟩, (hG.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨⟨p, hpU⟩, ContinuousMap.Homotopic.trans (line_homotopic f g fun x s hs => near x _ ?_) (line_homotopic g (.const _ ⟨p, hpU⟩) fun x s hs => hcone x s hs)⟩
  change dist ((1 - s) • φ x + s • G x) (φ x) < δ
  have e : (1 - s) • φ x + s • G x - φ x = s • (G x - φ x) := by rw [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, ← dist_eq_norm]
  calc s * dist (G x) (φ x) ≤ 1 * dist (G x) (φ x) := mul_le_mul_of_nonneg_right hs.2 dist_nonneg
    _ < δ := by rw [one_mul]; exact hd' x

end ROTHTY

namespace ROTHTY

open Metric Module Set F1 F74 FANSPHERE P5C511S

variable {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

/-- **THE HALF OF A FAN IS HIGHLY CONNECTED.** Let `(ρ, Φ)` be a complete simplicial fan in `E`, let the finite sets `A0`, `A1` be disjoint and contain each vertex, and let each
face inside `A1` have at most `n1` vertices. If `n1 + j + 1 < dim E`, then each map of the sphere `S^j` into the realization of the faces inside `A0` is homotopic to a constant map. -/
theorem null_half (h : IsCompleteFan E ρ Φ) {A0 A1 : Finset ι} (hcov : ∀ c ∈ Φ, c ⊆ A0 ∪ A1) (hdis : Disjoint A0 A1) {n1 j : ℕ}
    (h1 : ∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) (hj : n1 + j + 1 < finrank ℝ E)
    (f : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), S9Top.R (induced Φ A0))) : f.Nullhomotopic := by
  classical
  have := finite_of_fan h
  let N := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨L⟩ : Nonempty (E ≃ₗ[ℝ] N) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [finrank_euclideanSpace_fin])
  obtain ⟨e, he, hec⟩ := radial h L
  have hsph : ∀ x : N, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : N) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  let τ : {x : N // x ≠ 0} → ↥(Realization Φ) := fun x => e.symm ⟨‖x.1‖⁻¹ • x.1, hsph _ x.2⟩
  have hτ : Continuous τ := by
    refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul continuous_subtype_val
  let ψ : {x : N // x ≠ 0} → ℝ := fun x => ∑ a ∈ A0, (τ x).1 a
  have hψ : Continuous ψ := continuous_finsetSum _ fun a _ => (continuous_apply a).comp (continuous_subtype_val.comp hτ)
  let O : Set N := Subtype.val '' (ψ ⁻¹' Ioi 0)
  have hO : IsOpen O := isOpen_ne.isOpenMap_subtype_val _ (isOpen_Ioi.preimage hψ)
  let I := {σ : Finset ι // σ ∈ Φ ∧ σ ⊆ A1}
  have : Finite I := Finite.of_injective (fun σ : I => (⟨σ.1, σ.2.1⟩ : {σ // σ ∈ Φ})) fun a b hab => Subtype.ext (congrArg (fun z => z.1) hab)
  let S : I → Submodule ℝ N := fun σ => Submodule.span ℝ (range fun a : {a // a ∈ σ.1} => L ⟨ρ a.1, h.2.1 σ.1 σ.2.1 a.1 a.2⟩)
  have hS : ∀ σ : I, finrank ℝ (S σ) + j + 1 < finrank ℝ N := fun σ => by
    have e1 : finrank ℝ (S σ) ≤ σ.1.card := by
      refine (finrank_range_le_card _).trans ?_
      rw [Fintype.card_coe]
    have e2 := h1 σ.1 σ.2.1 σ.2.2
    have e3 : finrank ℝ N = finrank ℝ E := finrank_euclideanSpace_fin
    omega
  have hOS : ∀ x, x ∉ O → ∃ σ, x ∈ S σ := by
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨⟨∅, h.1.1, Finset.empty_subset _⟩, hx0 ▸ Submodule.zero_mem _⟩
    · have h0 : ψ ⟨x, hx0⟩ ≤ 0 := not_lt.1 fun hlt => hx ⟨⟨x, hx0⟩, hlt, rfl⟩
      obtain ⟨ht0, c, hc, hz, -⟩ := (τ ⟨x, hx0⟩).2
      have hA0 : ∀ a ∈ A0, (τ ⟨x, hx0⟩).1 a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => ht0 a).1 (le_antisymm h0 (Finset.sum_nonneg fun a _ => ht0 a))
      have hσ : c ∩ A1 ∈ Φ := h.1.2 c hc _ Finset.inter_subset_left
      have hz' : ∀ a ∉ c ∩ A1, (τ ⟨x, hx0⟩).1 a = 0 := by
        intro a ha
        by_cases hac : a ∈ c
        · rcases Finset.mem_union.1 (hcov c hc hac) with h2 | h2
          · exact hA0 a h2
          · exact absurd (Finset.mem_inter.2 ⟨hac, h2⟩) ha
        · exact hz a hac
      obtain ⟨z, ⟨l, -, hl⟩, hLz⟩ := (hec _ hσ _).1 hz'
      refine ⟨⟨c ∩ A1, hσ, Finset.inter_subset_right⟩, ?_⟩
      have h2 : ‖x‖⁻¹ • x = L z := by
        rw [← hLz]
        change _ = (e (e.symm _) : N)
        rw [e.apply_symm_apply]
      have h3 : L z ∈ S ⟨c ∩ A1, hσ, Finset.inter_subset_right⟩ := by
        have h4 : z = ∑ a : {a // a ∈ c ∩ A1}, l a.1 • (⟨ρ a.1, h.2.1 _ hσ a.1 a.2⟩ : E) := by
          apply Subtype.ext
          rw [hl, Submodule.coe_sum, ← Finset.sum_coe_sort]
          rfl
        rw [h4, map_sum]
        refine Submodule.sum_mem _ fun a _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have h5 : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]
      rw [h5, h2]
      exact Submodule.smul_mem _ _ h3
  have hsub : ∀ t ∈ Realization (induced Φ A0), t ∈ Realization Φ := fun t ⟨h0, c, hc, h2⟩ => ⟨h0, c, (Finset.mem_filter.1 hc).1, h2⟩
  have hoff : ∀ t ∈ Realization (induced Φ A0), ∀ a ∉ A0, t a = 0 := fun t ⟨_, c, hc, h2, _⟩ a ha => h2 a fun h3 => ha ((Finset.mem_filter.1 hc).2 h3)
  have hsum : ∀ t ∈ Realization (induced Φ A0), ∑ a ∈ A0, t a = 1 := fun t ⟨_, c, hc, h2, h3⟩ => by
    rw [← h3]
    exact (Finset.sum_subset (Finset.mem_filter.1 hc).2 fun a _ ha => h2 a ha).symm
  let inc : S9Top.R (induced Φ A0) → ↥(Realization Φ) := fun t => ⟨t.1, hsub _ t.2⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hne : ∀ x : ↥(sphere (0 : N) 1), (x : N) ≠ 0 := fun x hx => by
    have h2 := mem_sphere_zero_iff_norm.1 x.2
    rw [hx, norm_zero] at h2
    exact zero_ne_one h2
  have hτe : ∀ t : ↥(Realization Φ), τ ⟨e t, hne _⟩ = t := fun t => by
    change e.symm _ = t
    rw [e.symm_apply_eq]
    apply Subtype.ext
    change ‖(e t : N)‖⁻¹ • (e t : N) = e t
    rw [mem_sphere_zero_iff_norm.1 (e t).2, inv_one, one_smul]
  have hiO : ∀ t : S9Top.R (induced Φ A0), (e (inc t) : N) ∈ O := fun t => by
    refine ⟨⟨e (inc t), hne _⟩, ?_, rfl⟩
    change 0 < ∑ a ∈ A0, (τ ⟨e (inc t), hne _⟩).1 a
    rw [hτe]
    change 0 < ∑ a ∈ A0, t.1 a
    rw [hsum _ t.2]
    exact zero_lt_one
  let i : C(S9Top.R (induced Φ A0), ↥O) := ⟨fun t => ⟨e (inc t), hiO t⟩, (continuous_subtype_val.comp (e.continuous.comp hinc)).subtype_mk _⟩
  have hO0 : ∀ x : ↥O, (x : N) ≠ 0 := fun x => by obtain ⟨y, -, hy⟩ := x.2; exact hy ▸ y.2
  have hOψ : ∀ x : ↥O, 0 < ψ ⟨x, hO0 x⟩ := fun x => by
    obtain ⟨y, hy, hyx⟩ := x.2
    have : y = ⟨x, hO0 x⟩ := Subtype.ext hyx
    exact this ▸ hy
  let κ : ↥O → {x : N // x ≠ 0} := fun x => ⟨x, hO0 x⟩
  have hκ : Continuous κ := continuous_subtype_val.subtype_mk _
  let r0 : ↥O → ι → ℝ := fun x a => if a ∈ A0 then (τ (κ x)).1 a / ψ (κ x) else 0
  have hr0 : Continuous r0 := by
    refine continuous_pi fun a => ?_
    by_cases ha : a ∈ A0
    · simp only [r0, ha, ite_true]
      exact ((continuous_apply a).comp (continuous_subtype_val.comp (hτ.comp hκ))).div (hψ.comp hκ) fun x => (hOψ x).ne'
    · simp only [r0, ha, ite_false]
      exact continuous_const
  have hrK : ∀ x, r0 x ∈ Realization (induced Φ A0) := by
    intro x
    obtain ⟨ht0, c, hc, hz, -⟩ := (τ (κ x)).2
    refine ⟨fun a => ?_, c ∩ A0, Finset.mem_filter.2 ⟨h.1.2 c hc _ Finset.inter_subset_left, Finset.inter_subset_right⟩, fun a ha => ?_, ?_⟩
    · simp only [r0]
      split_ifs
      · exact div_nonneg (ht0 a) (hOψ x).le
      · exact le_rfl
    · simp only [r0]
      split_ifs with h2
      · rw [hz a fun h3 => ha (Finset.mem_inter.2 ⟨h3, h2⟩), zero_div]
      · rfl
    · have e1 : ∑ a ∈ c ∩ A0, r0 x a = ∑ a ∈ A0, (τ (κ x)).1 a / ψ (κ x) := by
        rw [← Finset.sum_subset (Finset.inter_subset_right : c ∩ A0 ⊆ A0) fun a ha hn => by
          rw [hz a fun h3 => hn (Finset.mem_inter.2 ⟨h3, ha⟩), zero_div]]
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [r0, (Finset.mem_inter.1 ha).2, ite_true]
      rw [e1, ← Finset.sum_div]
      exact div_self (hOψ x).ne'
  let r : C(↥O, S9Top.R (induced Φ A0)) := ⟨fun x => ⟨r0 x, hrK x⟩, hr0.subtype_mk _⟩
  have hri : ∀ t, r (i t) = t := by
    intro t
    apply Subtype.ext
    funext a
    have e1 : τ (κ (i t)) = inc t := hτe (inc t)
    have e2 : ψ (κ (i t)) = 1 := by
      change ∑ a ∈ A0, (τ (κ (i t))).1 a = 1
      rw [e1]
      exact hsum _ t.2
    change (if a ∈ A0 then (τ (κ (i t))).1 a / ψ (κ (i t)) else 0) = t.1 a
    rw [e1, e2, div_one]
    split_ifs with ha
    · rfl
    · exact (hoff _ t.2 a ha).symm
  obtain ⟨y, hy⟩ := null_of_codim S hS hO hOS (i.comp f)
  refine ⟨r y, ?_⟩
  have h2 : (r.comp (i.comp f)).Homotopic (r.comp (ContinuousMap.const _ y)) := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl r) hy
  have e1 : r.comp (i.comp f) = f := ContinuousMap.ext fun x => hri (f x)
  rw [e1] at h2
  exact h2

end ROTHTY

namespace ROTHTY

open Metric Module CategoryTheory CategoryTheory.Limits F1 TauCeti Topology TopologicalSpace

open Topology.RelCWComplex AbstractSimplicialComplex

open scoped ContinuousMap Topology.Homotopy

abbrev Sph (j : ℕ) : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1)

theorem coord_ne (s : Sph 0) : s.1 0 ≠ 0 := by
  intro h
  have h1 := mem_sphere_zero_iff_norm.1 s.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, h, norm_zero] at h1
  norm_num at h1

/-- A space in which each map of `S^0` is null-homotopic is path-connected. -/
theorem pathConn_of_null {X : Type} [TopologicalSpace X] [Nonempty X] (h : ∀ f : C(Sph 0, X), f.Nullhomotopic) : PathConnectedSpace X := by
  classical
  refine ⟨inferInstance, fun x y => ?_⟩
  have hcl : IsClopen {s : Sph 0 | 0 < s.1 0} := by
    have hc : Continuous fun s : Sph 0 => s.1 0 := by fun_prop
    refine ⟨?_, isOpen_lt continuous_const hc⟩
    have : {s : Sph 0 | 0 < s.1 0} = {s : Sph 0 | 0 ≤ s.1 0} := by
      ext s
      change (0 : ℝ) < s.1 0 ↔ (0 : ℝ) ≤ s.1 0
      exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (coord_ne s).symm⟩
    rw [this]
    exact isClosed_le continuous_const hc
  let f : C(Sph 0, X) := ⟨fun s => if 0 < s.1 0 then x else y,
    continuous_if (fun a ha => by rw [hcl.frontier_eq] at ha; exact ha.elim) continuousOn_const continuousOn_const⟩
  obtain ⟨c, ⟨H⟩⟩ := h f
  have hj : ∀ s, Joined (f s) c := fun s => ⟨⟨⟨fun t => H (t, s), by fun_prop⟩, by simp, by simp⟩⟩
  let p : Sph 0 := ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let q : Sph 0 := ⟨EuclideanSpace.single 0 (-1), by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_neg, norm_one]⟩
  have hp : f p = x := by simp [f, p]
  have hq : f q = y := by simp [f, q]
  exact hp ▸ hq ▸ (hj p).trans (hj q).symm

/-- A nonempty space in which each map of `S^j`, `j ≤ m`, is null-homotopic is `m`-connected. -/
theorem nconn_of_null {X : Type} [TopologicalSpace X] [Nonempty X] {m : ℕ} (h : ∀ j ≤ m, ∀ f : C(Sph j, X), f.Nullhomotopic) : IsNConnected m X := by
  refine ⟨inferInstance, fun k hk x => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have := pathConn_of_null (h 0 (Nat.zero_le _))
    exact (isNConnected_zero_iff_pathConnectedSpace.2 this).subsingleton_homotopyGroup le_rfl x
  · have : NeZero k := ⟨hk0.ne'⟩
    refine subsingleton_of_forall_eq (1 : HomotopyGroup (Fin k) X x) fun p => ?_
    induction p using Quotient.inductionOn with
    | h p => exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).2 (h k hk _)

/-- Singular homology with integer coefficients. -/
noncomputable abbrev Hz (i : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

theorem free_of_inj {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R M] (f : M →ₗ[R] N) (hf : Function.Injective f) : Module.Free R M :=
  have : Module.IsTorsionFree R M := hf.moduleIsTorsionFree f (map_smul f)
  Module.free_of_finite_type_torsion_free'

/-- The singular homology of a CW complex with no cells of dimension `d + 1` is free in the degree `d`. -/
theorem free_top {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] [FiniteDimensional (Set.univ : Set X)] (d : ℕ)
    (hd : IsEmpty (cell (Set.univ : Set X) (d + 1))) [Module.Finite ℤ (Hz d X)] : Module.Free ℤ (Hz d X) := by
  let C := cellularChainComplex (A := ModuleCat.{0} ℤ) (Set.univ : Set X) (ModuleCat.of ℤ ℤ)
  have h0 : IsZero (C.X (d + 1)) := by
    change IsZero ((cellularChainComplex (A := ModuleCat.{0} ℤ) (Set.univ : Set X) (ModuleCat.of ℤ ℤ)).X (d + 1))
    rw [cellularChainComplex_X]
    exact isZero_cellularChainGroup _ _ _
  have h1 : IsIso (C.homologyπ d) := C.isIso_homologyπ (d + 1) d (ChainComplex.prev ℕ d) (h0.eq_of_src _ _)
  let g := (cellularSingularHomologyIsoUniv (A := ModuleCat.{0} ℤ) (X := X) (ModuleCat.of ℤ ℤ) d).inv ≫ inv (C.homologyπ d) ≫ C.iCycles d
  have hg : Function.Injective g := (ModuleCat.mono_iff_injective g).1 inferInstance
  have : Module.Free ℤ (C.X d) := free_cellularChainComplex_X (Set.univ : Set X) (ModuleCat.of ℤ ℤ) d
  exact free_of_inj g.hom hg

/-- The Euler characteristic of a space with the homotopy type of a wedge of `n` spheres of dimension `d`. -/
theorem euler_of_wedge {X : Type} [TopologicalSpace X] [FiniteCWType X] {d n : ℕ} (e : X ≃ₕ P7C55S.SphereWedge (d : ℤ) n) :
    eulerChar X = 1 + (-1) ^ d * (n : ℤ) := by
  classical
  have hq : ∀ q, Module.Finite ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) q).obj (TopCat.of X)) ∧
      Module.finrank ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) q).obj (TopCat.of X)) = if q = d then n else 0 := by
    intro q
    let e1 := (e.reducedSingularHomologyIso (ModuleCat.of ℚ ℚ) q).toLinearEquiv
    have h1 : Module.Finite ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) q).obj (P7C55S.sphereWedgeTop (d : ℤ) n)) := by
      rw [SkelH.wedge_eq]; infer_instance
    have h2 : Module.finrank ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) q).obj (P7C55S.sphereWedgeTop (d : ℤ) n)) = if q = d then n else 0 := by
      rw [SkelH.wedge_eq, TopCat.finrank_reducedSingularHomology_sphereWedge]
      by_cases h : q = d
      · subst h; simp
      · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun _ _ h' => h h'.symm
    exact ⟨Module.Finite.equiv e1.symm, e1.finrank_eq.trans h2⟩
  obtain ⟨x⟩ : Nonempty X := by
    have : Nonempty (P7C55S.SphereWedge (d : ℤ) n) := by
      change Nonempty ↥(P7C55S.sphereWedgeTop (d : ℤ) n)
      rw [SkelH.wedge_eq]
      infer_instance
    exact this.map e.symm
  have hs : ∀ i, Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) =
      (if i = 0 then 1 else 0) + if i = d then n else 0 := by
    intro i
    cases i with
    | zero =>
      have := (hq 0).1
      have h1 := (singularHomology₀SplitIso (ModuleCat.of ℚ ℚ) (X := TopCat.of X) x ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq
      rw [h1]
      refine (Module.finrank_prod (R := ℚ)).trans ?_
      rw [(hq 0).2]
      simp [add_comm]
    | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero i), zero_add]
      exact (hq (i + 1)).2
  rw [eulerChar_eq_finsum_finrank_singularHomology X ℚ]
  have h3 : ∀ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) : ℤ) =
      (if i = 0 then 1 else 0) + if i = d then (-1) ^ d * (n : ℤ) else 0 := by
    intro i
    rw [hs]
    by_cases h0 : i = 0 <;> by_cases h1 : i = d <;> simp [h0, h1] <;> simp_all
  rw [finsum_congr h3, finsum_add_distrib, finsum_eq_single _ 0 (fun i hi => ite_eq_right hi), finsum_eq_single _ d (fun i hi => ite_eq_right hi)]
  · simp
  · exact (Set.finite_singleton 0).subset fun i hi => by_contra fun h => hi (ite_eq_right h)
  · exact (Set.finite_singleton d).subset fun i hi => by_contra fun h => hi (ite_eq_right h)

variable {V : Type} [DecidableEq V]

instance finite_face (K : Finset (Finset V)) : Finite (SetLike.Face (P7C55S.complexOf K)) := inferInstance

theorem isEmpty_cells {K : Finset (Finset V)} (hK : IsComplex K) {d : ℕ} (hd : ∀ s ∈ K, s.card ≤ d + 1) {n : ℕ} (hn : d < n) :
    IsEmpty (RealizationCell (P7C55S.complexOf K) n) := by
  obtain ⟨c⟩ := SkelH.card_cells hK n
  refine ⟨fun x => ?_⟩
  have h1 := Fin.pos (c x)
  obtain ⟨s, hs⟩ := Finset.card_pos.1 h1
  have h2 := hd s (Finset.mem_filter.1 hs).1
  have h3 := (Finset.mem_filter.1 hs).2
  omega

/-- **RECOGNITION.** A finite complex of dimension at most `d`, `d ≥ 2`, with a `(d - 1)`-connected realization is a wedge of spheres of dimension `d`. -/
theorem wedge_high {K : Finset (Finset V)} (hK : IsComplex K) {d : ℕ} (hd2 : 2 ≤ d) (hd : ∀ s ∈ K, s.card ≤ d + 1)
    (hc : IsNConnected (d - 1) (P7C55S.Realization K)) : ∃ n : ℕ, Nonempty (P7C55S.Realization K ≃ₕ P7C55S.SphereWedge (d : ℤ) n) := by
  classical
  let _ : LinearOrder {v // v ∈ K.biUnion id} := linearOrderOfSTO WellOrderingRel
  let A := P7C55S.complexOf K
  let _ : CWComplex (Set.univ : Set A.Realization) := realizationCWComplex A
  have hfin : Topology.RelCWComplex.Finite (Set.univ : Set A.Realization) := finite_realizationCWComplex A
  have hcell : ∀ n, d < n → IsEmpty (cell (Set.univ : Set A.Realization) n) := fun n hn =>
    (realizationCellEquiv A n).isEmpty_congr.2 (isEmpty_cells hK hd hn)
  have h1 : IsNConnected 1 A.Realization := hc.mono (by omega)
  have : SimplyConnectedSpace A.Realization := isNConnected_one_iff_simplyConnectedSpace.1 h1
  have hlow := (isNConnected_iff_forall_isZero_singularHomology h1 (n := d - 1) (by omega)).1 hc
  have hfg : Module.Finite ℤ (Hz d A.Realization) :=
    finite_singularHomology_of_finiteCWType A.Realization (ModuleCat.of ℤ ℤ) d
  have hfree := free_top (X := A.Realization) d (hcell (d + 1) (Nat.lt_succ_self d))
  let n := Module.finrank ℤ (Hz d A.Realization)
  refine ⟨n, ?_⟩
  have e : (Hz d A.Realization) ≃ₗ[ℤ] (ULift.{0} (Fin n) →₀ ℤ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [n])
  have key := TopCat.nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv (X := A.Realization) hd2 (J := ULift.{0} (Fin n)) (fun k hk hkd => by
    rcases Nat.lt_or_ge k d with h | h
    · exact hlow k hk (by omega)
    · have := hcell k (by omega)
      exact (isZero_singularHomology_of_isEmpty_cell (A := ModuleCat.{0} ℤ) (Set.univ : Set A.Realization) (ModuleCat.of ℤ ℤ) k).of_iso
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).mapIso (TopCat.isoOfHomeo (Homeomorph.Set.univ A.Realization))).symm) e
  change Nonempty (A.Realization ≃ₕ ↥(P7C55S.sphereWedgeTop (d : ℤ) n))
  rw [SkelH.wedge_eq]
  exact key

/-- The Euler characteristic of the realization is one more than the reduced Euler number. -/
theorem euler_rchi {K : Finset (Finset V)} (hK : IsComplex K) : eulerChar (P7C55S.Realization K) = LCTRE.rchi K + 1 := by
  classical
  let A := P7C55S.complexOf K
  change eulerChar A.Realization = _
  rw [AbstractSimplicialComplex.eulerChar_realization]
  let g : SetLike.Face A → Finset V := fun c => c.1.map (Function.Embedding.subtype _)
  have hg : Function.Injective g := fun a b h => Subtype.ext (Finset.map_injective _ h)
  have hr : Set.range g = ((K.erase ∅ : Finset (Finset V)) : Set (Finset V)) := by
    ext s
    rw [Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨⟨c, hc0, u, hu, h⟩, rfl⟩
      refine ⟨fun h0 => ?_, hK.2 u hu _ fun a ha => ?_⟩
      · exact hc0.ne_empty (Finset.map_eq_empty.1 h0)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ha
        exact h w hw
    · rintro ⟨h0, hs⟩
      have hm : (s.subtype (· ∈ K.biUnion id)).map (Function.Embedding.subtype _) = s := by
        rw [Finset.subtype_map, Finset.filter_eq_self]
        exact fun a ha => Finset.mem_biUnion.2 ⟨s, hs, ha⟩
      have hne : (s.subtype (· ∈ K.biUnion id)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [h, Finset.map_empty] at hm
        exact h0 hm.symm
      exact ⟨⟨s.subtype (· ∈ K.biUnion id), hne, s, hs, fun v hv => Finset.mem_subtype.1 hv⟩, hm⟩
  have h1 : ∀ c : SetLike.Face A, (-1 : ℤ) ^ (c.1.card + 1) = (fun s : Finset V => -(-1 : ℤ) ^ s.card) (g c) := fun c => by
    simp only [g, Finset.card_map, pow_succ]
    ring
  rw [finsum_congr h1, ← finsum_mem_range (f := fun s : Finset V => -(-1 : ℤ) ^ s.card) hg, hr, finsum_mem_coe_finset, LCTRE.rchi,
    ← Finset.sum_erase_add _ _ hK.1]
  simp

/-- The number of spheres is the absolute value of the reduced Euler number. -/
theorem wedge_number {K : Finset (Finset V)} (hK : IsComplex K) {d n : ℕ} (e : P7C55S.Realization K ≃ₕ P7C55S.SphereWedge (d : ℤ) n) :
    n = (LCTRE.rchi K).natAbs := by
  have h1 := euler_of_wedge e
  rw [euler_rchi hK] at h1
  have h2 : LCTRE.rchi K = (-1) ^ d * (n : ℤ) := by linarith
  rw [h2, Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- a complex with a nonempty face has a point -/
theorem point_of_face {V : Type} {K : Finset (Finset V)} (hK : IsComplex K) {s : Finset V} (hs : s ∈ K) (hc : 0 < s.card) : Nonempty (S9Top.R K) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hc
  refine ⟨⟨Pi.single a 1, fun b => ?_, {a}, hK.2 s hs _ (Finset.singleton_subset_iff.2 ha), fun b hb => ?_, ?_⟩⟩
  · by_cases h : b = a
    · subst h; simp
    · simp [h]
  · exact Pi.single_eq_of_ne (fun h => hb (Finset.mem_singleton.2 h)) _
  · simp

/-- **RECOGNITION, ALL DIMENSIONS.** Let each face of `K` have at most `n` vertices and one face exactly `n`, and let each map of `S^j` into the realization be null-homotopic for
`j + 2 ≤ n`. Then the realization is homotopy equivalent to a wedge of spheres of dimension `n - 1`, and their number is the absolute value of the reduced Euler number. -/
theorem wedge_of_null {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) {n : ℕ} (hd : ∀ s ∈ K, s.card ≤ n) (hex : ∃ s ∈ K, s.card = n)
    (hnull : ∀ j, j + 2 ≤ n → ∀ f : C(Sph j, S9Top.R K), f.Nullhomotopic) :
    Nonempty (P7C55S.Realization K ≃ₕ P7C55S.SphereWedge ((n : ℤ) - 1) (LCTRE.rchi K).natAbs) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : K = {∅} := Finset.eq_singleton_iff_unique_mem.2 ⟨hK.1, fun s hs => Finset.card_eq_zero.1 (Nat.le_zero.1 (hd s hs))⟩
    subst h0
    have h1 : IsEmpty (P7C55S.Realization ({∅} : Finset (Finset V))) := HXP7C55SAux.realization_empty
    have h2 : IsEmpty (P7C55S.SphereWedge (((0 : ℕ) : ℤ) - 1) (LCTRE.rchi ({∅} : Finset (Finset V))).natAbs) := by
      unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
      rw [ite_eq_left (by norm_num)]
      exact inferInstanceAs (IsEmpty Empty)
    exact HXP7C55SAux.empty_homotopyEquiv _ _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hne : Nonempty (S9Top.R K) := by
      obtain ⟨s, hs, hc⟩ := hex
      exact point_of_face hK hs (by omega)
    have main : ∃ k : ℕ, Nonempty (P7C55S.Realization K ≃ₕ P7C55S.SphereWedge (m : ℤ) k) := by
      rcases Nat.lt_or_ge m 2 with hm | hm
      · obtain ⟨k, ⟨e⟩⟩ := SkelH.wedge_low hK m (by omega) hd hex fun h1 => pathConn_of_null (hnull 0 (by omega))
        exact ⟨k, ⟨(S9Top.realHomeo hK).toHomotopyEquiv.trans e⟩⟩
      · refine wedge_high hK hm hd ?_
        have h1 : IsNConnected (m - 1) (S9Top.R K) := nconn_of_null fun j hj f => hnull j (by omega) f
        exact (S9Top.realHomeo hK).isNConnected_space_iff.2 h1
    obtain ⟨k, ⟨e⟩⟩ := main
    have h1 := wedge_number hK e
    subst h1
    have h2 : (((m + 1 : ℕ) : ℤ) - 1) = m := by push_cast; ring
    rw [h2]
    exact ⟨e⟩

end ROTHTY

namespace ROTHTY

open Metric Module Set F1 F74 FANSPHERE P5C511S

open scoped ContinuousMap

variable {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem induced_cx (h : IsComplex Φ) (A : Finset ι) : IsComplex (induced Φ A) :=
  ⟨Finset.mem_filter.2 ⟨h.1, Finset.empty_subset _⟩, fun s hs t ht => Finset.mem_filter.2 ⟨h.2 s (Finset.mem_filter.1 hs).1 t ht, ht.trans (Finset.mem_filter.1 hs).2⟩⟩

/-- A complete fan has a face with at least `dim E` vertices. -/
theorem exists_big (h : IsCompleteFan E ρ Φ) : ∃ c ∈ Φ, finrank ℝ E ≤ c.card := by
  classical
  have := finite_of_fan h
  let P : Finset ι → Submodule ℝ E := fun c => (Submodule.span ℝ (ρ '' (c : Set ι))).comap E.subtype
  by_cases htop : ⊤ ∈ Φ.image P
  · obtain ⟨c, hc, hct⟩ := Finset.mem_image.1 htop
    refine ⟨c, hc, ?_⟩
    have h1 : E ≤ Submodule.span ℝ (ρ '' (c : Set ι)) := fun x hx => by
      have h2 : (⟨x, hx⟩ : E) ∈ P c := hct ▸ Submodule.mem_top
      exact h2
    have h3 : (ρ '' (c : Set ι)) = ((c.image ρ : Finset U) : Set U) := by rw [Finset.coe_image]
    rw [h3] at h1
    have h4 := Submodule.finrank_mono h1
    exact h4.trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  · exfalso
    have h1 := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := E) (s := Φ.image P) htop
    refine h1 (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨c, hc, l, -, hl⟩ := h.2.2.2.2 x x.2
    refine Set.mem_iUnion₂.2 ⟨P c, Finset.mem_image_of_mem _ hc, ?_⟩
    change (x : U) ∈ Submodule.span ℝ (ρ '' (c : Set ι))
    rw [hl]
    exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

/-- The half has a face with `n0` vertices. -/
theorem half_top (h : IsCompleteFan E ρ Φ) {A0 A1 : Finset ι} (hcov : ∀ c ∈ Φ, c ⊆ A0 ∪ A1) {n0 n1 : ℕ}
    (h0 : ∀ c ∈ Φ, c ⊆ A0 → c.card ≤ n0) (h1 : ∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) (hn : n0 + n1 = finrank ℝ E) : ∃ s ∈ induced Φ A0, s.card = n0 := by
  obtain ⟨c, hc, hcard⟩ := exists_big h
  have e1 : c ∩ A0 ∈ Φ := h.1.2 c hc _ Finset.inter_subset_left
  have e2 : c ∩ A1 ∈ Φ := h.1.2 c hc _ Finset.inter_subset_left
  have e3 := h0 _ e1 Finset.inter_subset_right
  have e4 := h1 _ e2 Finset.inter_subset_right
  have e5 : c = (c ∩ A0) ∪ (c ∩ A1) := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 (hcov c hc)]
  have e6 : c.card ≤ (c ∩ A0).card + (c ∩ A1).card := by
    calc c.card = ((c ∩ A0) ∪ (c ∩ A1)).card := congrArg _ e5
      _ ≤ _ := Finset.card_union_le _ _
  exact ⟨c ∩ A0, Finset.mem_filter.2 ⟨e1, Finset.inter_subset_right⟩, by omega⟩

theorem dim_of {V : Type} {K : Finset (Finset V)} {n : ℕ} (h0 : ∀ s ∈ K, s.card ≤ n) (hex : ∃ s ∈ K, s.card = n) : dim K = (n : ℤ) - 1 := by
  obtain ⟨s, hs, hc⟩ := hex
  have h : K.sup Finset.card = n := le_antisymm (Finset.sup_le h0) (hc ▸ Finset.le_sup (f := Finset.card) hs)
  unfold dim
  rw [h]

/-- **THE HALF OF A FAN IS A WEDGE OF SPHERES.** Let `(ρ, Φ)` be a complete simplicial fan in `E`, let `A0`, `A1` be disjoint and contain each vertex, let each face inside `A0` have
at most `n0` vertices and each face inside `A1` at most `n1`, and let `n0 + n1 = dim E`. Then the complex of the faces inside `A0` has dimension `n0 - 1`, and its realization is homotopy
equivalent to a wedge of spheres of dimension `n0 - 1`; their number is the absolute value of the reduced Euler number. -/
theorem half_wedge (h : IsCompleteFan E ρ Φ) {A0 A1 : Finset ι} (hcov : ∀ c ∈ Φ, c ⊆ A0 ∪ A1) (hdis : Disjoint A0 A1) {n0 n1 : ℕ}
    (h0 : ∀ c ∈ Φ, c ⊆ A0 → c.card ≤ n0) (h1 : ∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) (hn : n0 + n1 = finrank ℝ E) :
    dim (induced Φ A0) = (n0 : ℤ) - 1 ∧
      Nonempty (P7C55S.Realization (induced Φ A0) ≃ₕ P7C55S.SphereWedge ((n0 : ℤ) - 1) (LCTRE.rchi (induced Φ A0)).natAbs) := by
  have hle : ∀ s ∈ induced Φ A0, s.card ≤ n0 := fun s hs => h0 s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
  have hex := half_top h hcov h0 h1 hn
  exact ⟨dim_of hle hex, wedge_of_null (induced_cx h.1 A0) hle hex fun j hj f => null_half h hcov hdis h1 (by omega) f⟩

theorem link_induced {A0 σ : Finset ι} (hσ : σ ∈ induced Φ A0) : link (induced Φ A0) σ = induced (link Φ σ) A0 := by
  have h2 := (Finset.mem_filter.1 hσ).2
  ext t
  simp only [link, induced, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, c, d, -⟩; exact ⟨⟨a, c, d⟩, b⟩
  · rintro ⟨⟨a, c, d⟩, b⟩; exact ⟨⟨a, b⟩, c, d, Finset.union_subset b h2⟩

/-- The link of a face `σ` of the half is the half of a complete fan again, with `n0 - |σ|` in the place of `n0`. -/
theorem link_data (h : IsCompleteFan E ρ Φ) {A0 A1 : Finset ι} (hcov : ∀ c ∈ Φ, c ⊆ A0 ∪ A1) {n0 n1 : ℕ}
    (h0 : ∀ c ∈ Φ, c ⊆ A0 → c.card ≤ n0) (h1 : ∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) (hn : n0 + n1 = finrank ℝ E) {σ : Finset ι} (hσ : σ ∈ induced Φ A0) :
    σ.card ≤ n0 ∧ (∀ c ∈ link Φ σ, c ⊆ A0 ∪ A1) ∧ (∀ c ∈ link Φ σ, c ⊆ A0 → c.card ≤ n0 - σ.card) ∧ (∀ c ∈ link Φ σ, c ⊆ A1 → c.card ≤ n1) ∧
      n0 - σ.card + n1 = finrank ℝ ↥(Submodule.map (Submodule.span ℝ (ρ '' (σ : Set ι))).mkQ E) := by
  obtain ⟨hσΦ, hσA⟩ := Finset.mem_filter.1 hσ
  have hle := h0 σ hσΦ hσA
  have hr := PLSPH.finrank_link h hσΦ
  have hl : ∀ c ∈ link Φ σ, c ∈ Φ ∧ Disjoint c σ ∧ c ∪ σ ∈ Φ := fun c hc => Finset.mem_filter.1 hc
  refine ⟨hle, fun c hc => hcov c (hl c hc).1, fun c hc hcA => ?_, fun c hc hcA => h1 c (hl c hc).1 hcA, by omega⟩
  have e1 := h0 _ (hl c hc).2.2 (Finset.union_subset hcA hσA)
  rw [Finset.card_union_of_disjoint (hl c hc).2.1] at e1
  omega

/-- **THE LINKS OF THE HALF OF A FAN.** In the situation of `half_wedge`, the link of a face with `m` vertices has dimension `n0 - m - 1` and is homotopy equivalent to a wedge of spheres of
dimension `n0 - m - 1`. -/
theorem link_wedge (h : IsCompleteFan E ρ Φ) {A0 A1 : Finset ι} (hcov : ∀ c ∈ Φ, c ⊆ A0 ∪ A1) (hdis : Disjoint A0 A1) {n0 n1 : ℕ}
    (h0 : ∀ c ∈ Φ, c ⊆ A0 → c.card ≤ n0) (h1 : ∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) (hn : n0 + n1 = finrank ℝ E) {σ : Finset ι} (hσ : σ ∈ induced Φ A0) :
    σ.card ≤ n0 ∧ dim (link (induced Φ A0) σ) = (n0 : ℤ) - σ.card - 1 ∧ Nonempty (P7C55S.Realization (link (induced Φ A0) σ) ≃ₕ
      P7C55S.SphereWedge ((n0 : ℤ) - σ.card - 1) (LCTRE.rchi (link (induced Φ A0) σ)).natAbs) := by
  obtain ⟨hle, c1, c2, c3, c4⟩ := link_data h hcov h0 h1 hn hσ
  have key := half_wedge (PLSPH.linkFan h (Finset.mem_filter.1 hσ).1) c1 hdis c2 c3 c4
  refine ⟨hle, ?_⟩
  rw [link_induced hσ]
  have e : ((n0 : ℤ) - σ.card - 1) = ((n0 - σ.card : ℕ) : ℤ) - 1 := by rw [Nat.cast_sub hle]
  rw [e]
  exact key

/-- **THE HALF OF A FAN IS HOMOTOPY COHEN-MACAULAY.** -/
theorem half_hcm (h : IsCompleteFan E ρ Φ) {A0 A1 : Finset ι} (hcov : ∀ c ∈ Φ, c ⊆ A0 ∪ A1) (hdis : Disjoint A0 A1) {n0 n1 : ℕ}
    (h0 : ∀ c ∈ Φ, c ⊆ A0 → c.card ≤ n0) (h1 : ∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) (hn : n0 + n1 = finrank ℝ E) : REM8.IsHCM (induced Φ A0) := by
  refine ⟨induced_cx h.1 A0, fun σ hσ => ?_⟩
  obtain ⟨hle, c1, c2, c3, c4⟩ := link_data h hcov h0 h1 hn hσ
  have hf := PLSPH.linkFan h (Finset.mem_filter.1 hσ).1
  have hd := (half_wedge hf c1 hdis c2 c3 c4).1
  obtain ⟨s, hs, hsc⟩ := half_top hf c1 c2 c3 c4
  rw [link_induced hσ, hd]
  exact ⟨fun hk => point_of_face (induced_cx hf.1 A0) hs (by omega), fun j hj f => null_half hf c1 hdis c3 (by omega) f⟩

end ROTHTY

namespace ROTHTY

open Module F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY

open scoped ContinuousMap

section Tr

variable {V V' : Type} [LinearOrder V] [LinearOrder V'] (f : V ↪ V') {K : Finset (Finset V)}

theorem cx_map (hK : IsComplex K) : IsComplex (K.image (Finset.map f)) := by
  refine ⟨Finset.mem_image.2 ⟨∅, hK.1, Finset.map_empty f⟩, fun s hs t ht => ?_⟩
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 ht
  exact Finset.mem_image_of_mem _ (hK.2 r hr u hu)

theorem mem_map_iff {s : Finset V} : s.map f ∈ K.image (Finset.map f) ↔ s ∈ K := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨t, ht, e⟩ => Finset.map_injective f e ▸ ht, fun h => ⟨s, h, rfl⟩⟩

theorem link_map (σ : Finset V) : link (K.image (Finset.map f)) (σ.map f) = (link K σ).image (Finset.map f) := by
  ext t
  unfold link
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h1
    rw [← Finset.map_union] at h3
    exact Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨hr, (Finset.disjoint_map f).1 h2, (mem_map_iff f).1 h3⟩, rfl⟩
  · intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hr
    exact Finset.mem_filter.2 ⟨(mem_map_iff f).2 h1, (Finset.disjoint_map f).2 h2, by rw [← Finset.map_union]; exact (mem_map_iff f).2 h3⟩

theorem rchi_map : LCTRE.rchi (K.image (Finset.map f)) = LCTRE.rchi K := by
  unfold LCTRE.rchi
  rw [Finset.sum_image fun a _ b _ h => Finset.map_injective f h]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.card_map]

theorem dimm_map : dim (K.image (Finset.map f)) = dim K := (FUSSFAN.dim_map f K).1

theorem real_map (hK : IsComplex K) : Nonempty (P7C55S.Realization K ≃ₕ P7C55S.Realization (K.image (Finset.map f))) := by
  classical
  have e : K.image (Finset.map f) = K.image fun s => s.image f := Finset.image_congr fun s _ => Finset.map_eq_image f s
  let h1 := S9Top.realHomeo hK
  let h2 := S9Top.realHomeo (cx_map f hK)
  let h3 : S9Top.R (K.image (Finset.map f)) ≃ₜ S9Top.R (K.image fun s => s.image f) := Homeomorph.setCongr (congrArg P5C511S.Realization e)
  exact ⟨(h1.trans ((S9Top.relabel f.injective K).symm.trans (h3.symm.trans h2.symm))).toHomotopyEquiv⟩

/-- the links of all faces, with the dimension and the number -/
def LW {V : Type} [LinearOrder V] (K : Finset (Finset V)) (s : ℕ) : Prop :=
  ∀ σ ∈ K, σ.card ≤ s ∧ dim (link K σ) = (s : ℤ) - σ.card - 1 ∧
    Nonempty (P7C55S.Realization (link K σ) ≃ₕ P7C55S.SphereWedge ((s : ℤ) - σ.card - 1) (LCTRE.rchi (link K σ)).natAbs)

theorem link_cx (hK : IsComplex K) {σ : Finset V} (hσ : σ ∈ K) : IsComplex (link K σ) := by
  refine ⟨Finset.mem_filter.2 ⟨hK.1, Finset.disjoint_empty_left _, by rwa [Finset.empty_union]⟩, fun s hs t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hK.2 s h1 t ht, Finset.disjoint_of_subset_left ht h2, hK.2 _ h3 _ (Finset.union_subset_union_left ht)⟩

theorem lw_map (hK : IsComplex K) {s : ℕ} (h : LW (K.image (Finset.map f)) s) : LW K s := by
  intro σ hσ
  have h1 := h (σ.map f) ((mem_map_iff f).2 hσ)
  rw [Finset.card_map, link_map, rchi_map, dimm_map] at h1
  obtain ⟨h2, h3, ⟨e⟩⟩ := h1
  obtain ⟨e'⟩ := real_map f (link_cx hK hσ)
  exact ⟨h2, h3, ⟨e'.trans e⟩⟩

theorem real_homeo (hK : IsComplex K) : Nonempty (S9Top.R K ≃ₜ S9Top.R (K.image (Finset.map f))) := by
  classical
  have e : K.image (Finset.map f) = K.image fun s => s.image f := Finset.image_congr fun s _ => Finset.map_eq_image f s
  let h3 : S9Top.R (K.image (Finset.map f)) ≃ₜ S9Top.R (K.image fun s => s.image f) := Homeomorph.setCongr (congrArg P5C511S.Realization e)
  exact ⟨(S9Top.relabel f.injective K).symm.trans h3.symm⟩

theorem conn_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {k : ℤ} (h : REM8.IsConn Y k) : REM8.IsConn X k := by
  refine ⟨fun hk => (h.1 hk).map e.symm, fun j hj g => ?_⟩
  obtain ⟨y, hy⟩ := h.2 j hj ((e : C(X, Y)).comp g)
  refine ⟨e.symm y, ?_⟩
  have h2 : ((e.symm : C(Y, X)).comp ((e : C(X, Y)).comp g)).Homotopic ((e.symm : C(Y, X)).comp (ContinuousMap.const _ y)) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) hy
  have e1 : (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp g) = g := ContinuousMap.ext fun x => e.symm_apply_apply (g x)
  rw [e1] at h2
  exact h2

theorem hcm_map (hK : IsComplex K) (h : REM8.IsHCM (K.image (Finset.map f))) : REM8.IsHCM K := by
  refine ⟨hK, fun σ hσ => ?_⟩
  have h1 := h.2 (σ.map f) ((mem_map_iff f).2 hσ)
  rw [link_map, dimm_map] at h1
  obtain ⟨e⟩ := real_homeo f (link_cx hK hσ)
  exact conn_homeo e h1

theorem link_empty (hK : IsComplex K) : link K ∅ = K := by
  unfold link
  refine Finset.filter_eq_self.2 fun s hs => ⟨Finset.disjoint_empty_right _, by rwa [Finset.union_empty]⟩

/-- the number of the spheres from the reduced Euler number -/
theorem wedges_of (hK : IsComplex K) {s N : ℕ} (h : LW K s ∧ REM8.IsHCM K) (hr : LCTRE.rchi K = -(-(N : ℤ) - 1) ^ s) : WEDGES K s N := by
  refine ⟨?_, h⟩
  have h1 := (h.1 ∅ hK.1).2.2
  rw [link_empty hK, Finset.card_empty, Nat.cast_zero, sub_zero, hr, Int.natAbs_neg, Int.natAbs_pow] at h1
  have h2 : (-(N : ℤ) - 1).natAbs = N + 1 := by omega
  rwa [h2] at h1

/-- **the two halves of a fan with the same complex** -/
theorem lw_halves {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Ψ : Finset (Finset ι)} (h : IsCompleteFan E ρ Ψ)
    {A0 A1 : Finset ι} (hcov : verts Ψ ⊆ A0 ∪ A1) (hdis : Disjoint A0 A1) (hK : IsComplex K) (f g : V ↪ ι) (e0 : induced Ψ A0 = K.image (Finset.map f))
    (e1 : induced Ψ A1 = K.image (Finset.map g)) {s : ℕ} (hs : finrank ℝ E = 2 * s) (hd : dim K = (s : ℤ) - 1) : LW K s ∧ REM8.IsHCM K := by
  have hle : ∀ t ∈ K, t.card ≤ s := fun t ht => by
    have h1 := Finset.le_sup (f := Finset.card) ht
    unfold dim at hd
    omega
  have hb : ∀ (A : Finset ι) (i : V ↪ ι), induced Ψ A = K.image (Finset.map i) → ∀ c ∈ Ψ, c ⊆ A → c.card ≤ s := fun A i e c hc hcA => by
    have h1 : c ∈ induced Ψ A := Finset.mem_filter.2 ⟨hc, hcA⟩
    rw [e] at h1
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
    rw [Finset.card_map]
    exact hle t ht
  have hc : ∀ c ∈ Ψ, c ⊆ A0 ∪ A1 := fun c hc a ha => hcov ((ROTHOM.mem_verts_iff h.1).2 (h.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)))
  refine ⟨lw_map f hK ?_, hcm_map f hK ?_⟩
  · rw [← e0]
    exact fun σ hσ => link_wedge h hc hdis (hb A0 f e0) (hb A1 g e1) (by omega) hσ
  · rw [← e0]
    exact half_hcm h hc hdis (hb A0 f e0) (hb A1 g e1) (by omega)

end Tr

end ROTHTY

namespace ROTHTY

open Module F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY

open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the half of the orbit complex of the doubled cluster fan (the equation inside `ROTCM.half_iso`) -/
theorem half_eq {B : Type} {X : Finset (Finset (CPFVtx B))} {Φ : Finset (Finset (XiVtx B))} {𝒯 : Set (CPFVtx B → CPFVtx B)} (hΦ : IsComplex Φ)
    (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) (b : Bool) :
    induced (orbitS Φ (liftXi '' 𝒯)) (ROTCM.hf Φ 𝒯 b) = (orbitS X 𝒯).image (Finset.map (F74.RowIso.atomEmb b)) := by
  ext A
  unfold induced
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hA : (((atomsS X 𝒯).map (AtomOf.emb (CPFVtx B))).filter fun a => F74.RowIso.atomEmb b a ∈ A).map (F74.RowIso.atomEmb b) = A := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := (ROTCM.mem_hf hΦ hX).1 (h2 hx)
        exact ⟨⟨t⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ ht, hx⟩, rfl⟩
    refine ⟨_, mem_orbitS.2 ⟨Finset.filter_subset _ _, ?_⟩, hA⟩
    rw [← hX b, ← F74.RowIso.biUnion_map_atomEmb, hA]
    exact (mem_orbitS.1 h1).2
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hA'
    have hs : A'.map (F74.RowIso.atomEmb b) ⊆ ROTCM.hf Φ 𝒯 b := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
      exact (ROTCM.mem_hf hΦ hX).2 ⟨t, ht, rfl⟩
    refine ⟨mem_orbitS.2 ⟨hs.trans ?_, ?_⟩, hs⟩
    · rw [← verts_orbitS]; exact Finset.filter_subset _ _
    · rw [F74.RowIso.biUnion_map_atomEmb, hX]; exact h2

/-- the rows of `CPF(W)`, all sets `H` of maps -/
theorem lw_rows (Q : CoxFactor) (H : Set (ℕ × Q.G)) :
    LW (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) (finrank ℂ (ROTHOM.EC Q.chi H)) ∧ REM8.IsHCM (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  have hF : IsCompleteFan ⊤ (xiRay Q.chi k) (Xi Q.cs Q.chi ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hU := u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hX : ∀ (b : Bool) (s : Finset (CPFVtx Q.B)), s.image (XiVtx.mk b) ∈ Xi Q.cs Q.chi ω k ↔ s ∈ cpf Q.cs Q.chi := F74.xi_half_faces Q.cs Q.chi ω k hU
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  let ℋ : Set ((XiVtx Q.B → XiVtx Q.B) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) := (fun p => (liftXi (rowT Q.chi p), rowL Q.chi p)) '' H
  have hT := traceS hF ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact (ray_row Q.cs Q.chi k hk b p (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc ha)).1)
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact Xi_row Q hω k hk p hc)
  have e1 : Prod.fst '' ℋ = liftXi '' (rowT Q.chi '' H) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = rowFix Q.chi H := by
    ext z
    rw [fix_iff, mem_rowFix]
    constructor
    · exact fun h p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro h
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact h p hp
  rw [e1, e2] at hT
  exact lw_halves hT (ROTCM.hf_cover hF.1 hX) (ROTCM.hf_disj hF.1 hX) (orbitS_isComplex hcx) (F74.RowIso.atomEmb false) (F74.RowIso.atomEmb true)
    (half_eq hF.1 hX false) (half_eq hF.1 hX true) (ROTHOM.finrank_rowFix Q H) (ROTHOM.unitProof_ROTHOM.2.1 Q H).1.1.2.2

/-- **(2)** -/
theorem rows_proof : ROWS := by
  intro Q D H
  have e1 : orbitS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) (rowT Q.chi '' H) = orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' (((fun g => ((0 : ℕ), g)) '' D) ∪ H)) :=
    ROTHOM.flat_eq Q D H
  have e2 : finrank ℂ (ROTHOM.EF Q D H) = finrank ℂ (ROTHOM.EC Q.chi (((fun g => ((0 : ℕ), g)) '' D) ∪ H)) :=
    rfl
  have hr := (ROTHOM.unitProof_ROTHOM.2.2.1 Q D H).1.2.1
  have hc := (ROTHOM.unitProof_ROTHOM.2.2.1 Q D H).1.1.2.1.1
  refine wedges_of hc ?_ hr
  rw [e1, e2]
  exact lw_rows Q _

/-- the half of the orbit complex of a Fuss fan (the equation inside `FUSSRED.half_iso`) -/
theorem half_eqM {κ V : Type} [LinearOrder V] {X : Finset (Finset V)} {Φ : Finset (Finset (FUSSRED.Cop κ V))} {𝒯 : Set (κ → V → V)} (hΦ : IsComplex Φ)
    (hX : ∀ (b : κ) (s : Finset V), s.image (FUSSRED.Cop.mk b) ∈ Φ ↔ s ∈ X) (b : κ) :
    induced (orbitS Φ (FUSSRED.lft '' 𝒯)) (FUSSRED.hf Φ 𝒯 b) = (orbitS X (FUSSRED.At b 𝒯)).image (Finset.map (FUSSRED.atomEmb b)) := by
  classical
  ext A
  unfold induced
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hA : (((atomsS X (FUSSRED.At b 𝒯)).map (AtomOf.emb V)).filter fun a => FUSSRED.atomEmb b a ∈ A).map (FUSSRED.atomEmb b) = A := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := (FUSSRED.mem_hf hΦ hX).1 (h2 hx)
        exact ⟨⟨t⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ ht, hx⟩, rfl⟩
    refine ⟨_, mem_orbitS.2 ⟨Finset.filter_subset _ _, ?_⟩, hA⟩
    rw [← hX b, ← FUSSRED.biUnion_map_atomEmb, hA]
    exact (mem_orbitS.1 h1).2
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hA'
    have hs : A'.map (FUSSRED.atomEmb b) ⊆ FUSSRED.hf Φ 𝒯 b := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
      exact (FUSSRED.mem_hf hΦ hX).2 ⟨t, ht, rfl⟩
    refine ⟨mem_orbitS.2 ⟨hs.trans ?_, ?_⟩, hs⟩
    · exact fun x hx => by rw [← verts_orbitS]; exact (FUSSRED.mem_hf0.1 hx).1
    · rw [FUSSRED.biUnion_map_atomEmb, hX]; exact h2

section Parts

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}

include hχ in
/-- the rows of `CPF^(m)(W)`, `m ≥ 2` -/
theorem lw_rowsM (hm : 2 ≤ m) (D : Set Q.G) (H : Set (ℕ × Q.G)) :
    LW (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) (finrank ℂ (ROTLEV.EM Q.cs χ m D H)) ∧ REM8.IsHCM (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Φ, hF, -⟩ := FUSSFAN.p_fan Q.B Q.G Q.M Q.cs Q.irr χ m hm
  let H' : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H
  have hD : (fun g => R3EVEN.fuAct Q.cs g) '' D ∪ rotT χ m '' H = rotT χ m '' H' := by
    rw [Set.image_union, Set.image_image]; rfl
  have hK : orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H) = orbitS (P1OF.cpfL Q.cs χ m) (rotT χ m '' H') := by
    rw [FUSSRED.orbitS_part (FUSSRED.mem_on Q hχ hm1 D), hD]
  let ℋ : Set ((FUSSRED.Cop Bool (FussVtx Q.B) → FUSSRED.Cop Bool (FussVtx Q.B)) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) :=
    (fun p => (FUSSRED.lft fun _ => rotT χ m p, FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2)) '' H'
  have hT := traceS hF.1 ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact FUSSRED.ray_row' Q hχ hm1 b p (FUSSRED.fan_vert Q hχ hm1 hF hc ha))
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact FUSSRED.fan_rot Q hF p hc)
  have e1 : Prod.fst '' ℋ = FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = eigS χ m (fixSet Q.cs D) H := by
    ext z
    rw [fix_iff, mem_eigS, FUSSRED.mem_YC]
    constructor
    · intro h
      have h' : ∀ p ∈ H', FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2 z = z := fun p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun g hg => ?_, fun p hp => (FUSSRED.lin_fix Q _ _ z).1 (h' p (Or.inr hp))⟩
      have := (FUSSRED.lin_fix Q _ _ z).1 (h' (0, g) (Or.inl ⟨g, hg, rfl⟩))
      rw [this]; unfold FUSSRED.ang; rw [rotL_apply]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine (FUSSRED.lin_fix Q _ _ z).2 ?_
      rcases hp with ⟨g, hg, rfl⟩ | hp
      · rw [h1 g hg]; unfold FUSSRED.ang; rw [rotL_apply]; simp
      · exact h2 p hp
  rw [e1, e2] at hT
  have hcx := cpf_cx Q hχ hm1
  have i0 := half_eqM (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 false
  have i1 := half_eqM (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 true
  rw [FUSSRED.at_const, ← hK] at i0 i1
  have hKc : IsComplex (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) := hK ▸ orbitS_isComplex hcx
  exact lw_halves hT (FUSSRED.hf_cover hF.1.1 hF.2.1) (FUSSRED.hf_disj hF.1.1 hF.2.1) hKc _ _ i0 i1 (ROTLEV.finrank_EM Q.cs χ m D H)
    (ROTLEV.unitProof_ROTLEV.1 Q.B Q.G Q.M Q.cs Q.irr χ m hm D H).1.1.2.2

end Parts

/-- **(3)** -/
theorem rowsm_proof : ROWSM := by
  intro B W _ _ M _ _ cs hI χ m hm D H
  have hr := (ROTLEV.unitProof_ROTLEV.1 B W M cs hI χ m hm D H).1
  have h := lw_rowsM (CoxFactor.mk B M W cs (P1MKB.swapC χ) hI) (χ := χ) rfl hm D H
  exact wedges_of hr.1.2.1.1 h hr.2.1

/-- **(4)** -/
theorem rowsm2_proof : ROWSM2 := by
  intro B W _ _ M _ _ cs hI χ m hm D H
  have hr := (ROTLEV.unitProof_ROTLEV.2.2.2 B W M cs hI χ m hm D H).1
  have h : LW (orbitS (cpfmOn cs (FUSSFAN.exch χ) m (fixSet cs D)) (rotT (FUSSFAN.exch χ) m '' H)) (finrank ℂ (ROTLEV.EM cs (FUSSFAN.exch χ) m D H)) ∧
      REM8.IsHCM (orbitS (cpfmOn cs (FUSSFAN.exch χ) m (fixSet cs D)) (rotT (FUSSFAN.exch χ) m '' H)) :=
    (rowsm_proof B W M cs hI (FUSSFAN.exch χ) m hm D H).2
  rw [FUSSFAN.on_eq cs hI χ (by omega), FUSSFAN.orbit_im (FUSSFAN.mir_inj) (by
    rintro _ ⟨p, -, rfl⟩ v
    exact ROTLEV.mir_rot cs (FUSSFAN.exch χ) p v)] at h
  exact wedges_of hr.1.2.1.1 ⟨lw_map _ hr.1.2.1.1 h.1, hcm_map _ hr.1.2.1.1 h.2⟩ hr.2.1

/-- **(1)** -/
theorem half_proof : HALF := fun _ _ _ _ _ _ _ _ h _ _ _ _ hcov hdis h0 h1 hn =>
  ⟨fun _ hσ => link_wedge h hcov hdis h0 h1 hn hσ, half_hcm h hcov hdis h0 h1 hn⟩

theorem unitProof_ROTHTY : UNIT_ROTHTY := ⟨half_proof, rows_proof, rowsm_proof, rowsm2_proof⟩

end ROTHTY
