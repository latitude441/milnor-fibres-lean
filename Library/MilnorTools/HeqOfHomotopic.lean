/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The declarations `sbMap`, `sb_coe`, `sb_image` and `sbCW` (the CW structure of a complex on its own space) are adapted from the PaperLib library:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The PaperLib contributors.
Source: github.com/google-deepmind/formal-papers, file PaperLib/Topology/CWComplex/JoinCW.lean, commit 91adefe6461210c45db016e24d90cbff62062886.
Changed: the names, and shorter proofs.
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
public import Mathlib
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Whitehead
public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Compression
public import Library.MilnorTools.StSumZeroOfLt
public import Library.ThirdParty.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import Library.MilnorTools.WedgeFromShelling
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Library.MilnorTools.PhOneRange
public import Library.ThirdParty.Extra.Bouq
public import Library.MilnorTools.OneMemOfInjective
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.RankFromShelling
public import Library.ThirdParty.Extra.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.IsgnImageInvolution
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.RootFixedOfCommute
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Library.MilnorTools.ClusterSpanOfWallZero
public import Library.MilnorTools.LayerCounts

@[expose] public section

/-!
# Equivariant homotopy theory for finite groups: tools for a recognition theorem

HAND PROOF. `G` is a finite group that acts on CW complexes by permutations of the cells (`G`-CW complexes), and `X^H` is the fixed set of `H`.
1. Equivariant Whitehead theorem (`gWhitehead`): a `G`-map that is a weak homotopy equivalence on each `X^H` is a `G`-homotopy equivalence. A lift is built one dimension at a time (`ece`). For each orbit of cells it is enough to extend over one cell, with values in the fixed points of its stabiliser (`ece_step`), and this is the lifting property of a weak homotopy equivalence on a disk (`help_cell`).
2. `build`: to find such a map `X → Y`, go through the subgroups from the large ones to the small ones, one conjugacy class at a time (`Inv.step`). The stage at `H` is: a map on the points of `X^H` with a larger stabiliser, already a homotopy equivalence on the fixed sets of the larger subgroups, extends to a homotopy equivalence `X^H → Y^H` that is equivariant for the normaliser (`StOK`). `gequiv_of_stages` joins 1 and 2.
3. `sg_homology`: the given map on the singular part is an isomorphism in homology. This is an induction over the number of the larger subgroups, by excision and the Mayer-Vietoris sequence (`cw_exc`, `fam_exc`, `fam_mv`). `stage_of` and `stage_of2` state the stage for `X^H` as a complex on which `N(H)/H` acts freely off the singular part.
4. Free cells of dimension `≤ q` cause no obstruction for a target with vanishing homotopy groups below `q` (`free_ext`).
5. Graphs. A free relative graph has a presentation by nodes and labelled edges, in the groupoid of paths up to translation (`GD.pres`). A free node can be eliminated along an edge that joins it to another node (`Pres.elim`, `elimAll`). So an inclusion of connected graphs with equal Euler characteristic is a homotopy equivalence (`graph_incl`).
6. `incl_he`: an inclusion of subcomplexes is a homotopy equivalence if both are wedges of `r` spheres of dimension `q` and there are no cells of dimension over `q`. For `q = 0` the two sets are equal, and `q = 1` is step 5. For `q ≥ 2` the map in the homology of degree `q` is injective with a cokernel without torsion, between groups of equal rank, thus bijective (`onto_of_tf`), and both spaces are simply connected. `RecD.incl` applies this to fixed sets.
7. Models. The realization of a simplicial complex with an action that keeps the order of the vertices in each face is a `G`-CW complex (`ncwO`). The subdivision of a complex is `G`-homotopy equivalent to it, by an explicit partition of unity and straight-line homotopies (`subdiv`, `lin_ho`). The join complex of a monomial group is equivariantly homotopy equivalent to the Fermat hypersurface (`yf13`), from the equivalence that another file gives. The last section defines the space `Σ` of the parking complex as a finite `G`-CW complex.

FIDELITY. This is a support file and states no printed result. `GEquiv` is the notion of `G`-homotopy equivalence that the printed theorems use. `gWhitehead` is a known theorem (J. P. May, Equivariant Homotopy and Cohomology Theory, Chapter I, Corollary 3.3), here for finite-dimensional complexes and a finite group. The recognition theorem itself is not in this file.
-/

set_option autoImplicit false

section PartRA

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap

open scoped unitInterval

section glue

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

theorem glue3 {f f1 f2 f3 : A → B} {D1 D2 D3 : Set A} (h1 : IsClosed D1) (h2 : IsClosed D2) (h3 : IsClosed D3) (hu : D1 ∪ D2 ∪ D3 = univ)
    (c1 : ContinuousOn f1 D1) (c2 : ContinuousOn f2 D2) (c3 : ContinuousOn f3 D3) (e1 : EqOn f f1 D1) (e2 : EqOn f f2 D2) (e3 : EqOn f f3 D3) : Continuous f := by
  rw [← continuousOn_univ, ← hu]
  exact ((c1.congr e1).union_of_isClosed (c2.congr e2) h1 h2).union_of_isClosed (c3.congr e3) (h1.union h2) h3

end glue

section ball

variable {n : ℕ}

/-- radial projection to the closed ball -/
def clp (z : Fin n → ℝ) : Fin n → ℝ := (max 1 ‖z‖)⁻¹ • z

theorem clp_cont : Continuous (clp (n := n)) := by
  unfold clp
  exact ((continuous_const.max continuous_norm).inv₀ fun z => (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne').smul continuous_id

theorem clp_mem (z : Fin n → ℝ) : clp z ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall_zero_iff]
  unfold clp
  have h : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

theorem clp_of_le {z : Fin n → ℝ} (h : ‖z‖ ≤ 1) : clp z = z := by unfold clp; rw [max_eq_left h]; simp

theorem clp_smul {y : Fin n → ℝ} {m : ℝ} (hy : y ≠ 0) (hm : 0 < m) (h : 1 ≤ m * ‖y‖) : clp (m • y) = ‖y‖⁻¹ • y := by
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  unfold clp
  have e : ‖m • y‖ = m * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hm.le]
  rw [e, max_eq_right h, smul_smul]
  congr 1
  field_simp

/-- the direction of a vector, outside the ball of radius one half -/
def dr (z : Fin n → ℝ) : Fin n → ℝ := (max (1 / 2) ‖z‖)⁻¹ • z

theorem dr_cont : Continuous (dr (n := n)) := by
  unfold dr
  exact ((continuous_const.max continuous_norm).inv₀ fun z => (lt_of_lt_of_le (by norm_num) (le_max_left (1 / 2) ‖z‖)).ne').smul continuous_id

theorem dr_eq {z : Fin n → ℝ} (h : 1 / 2 ≤ ‖z‖) : dr z = ‖z‖⁻¹ • z := by unfold dr; rw [max_eq_right h]

theorem dr_sph {z : Fin n → ℝ} (h : 1 / 2 ≤ ‖z‖) : dr z ∈ sphere (0 : Fin n → ℝ) 1 := by
  have : 0 < ‖z‖ := by linarith
  rw [mem_sphere_zero_iff_norm, dr_eq h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

theorem dr_of_sph {z : Fin n → ℝ} (h : ‖z‖ = 1) : dr z = z := by rw [dr_eq (by rw [h]; norm_num), h]; simp

theorem dr_smul {z : Fin n → ℝ} {m : ℝ} (hm : 0 < m) (hz : z ≠ 0) (h : 1 / 2 ≤ ‖m • z‖) : dr (m • z) = ‖z‖⁻¹ • z := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [dr_eq h, norm_smul, Real.norm_of_nonneg hm.le, smul_smul]
  congr 1
  field_simp

def ui (t : ℝ) : I := projIcc 0 1 zero_le_one t

theorem ui_cont : Continuous ui := continuous_projIcc (h := zero_le_one)

theorem ui_zero {t : ℝ} (h : t ≤ 0) : ui t = 0 := projIcc_of_le_left _ h

theorem ui_one {t : ℝ} (h : 1 ≤ t) : ui t = 1 := projIcc_of_right_le _ h

theorem ui_coe (t : I) : ui (t : ℝ) = t := projIcc_val _ t

end ball

set_option maxHeartbeats 1600000 in
/-- **Lifting over one cell.** `g` is a weak homotopy equivalence; a map `κ` of the disk, a lift `φ` of it on the sphere up to the homotopy `h`: both extend to the disk. -/
theorem help_cell {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {g : C(P, Q)} (hg : g.IsWeakHomotopyEquivalence) (n : ℕ)
    (φ : (Fin n → ℝ) → P) (hφ : ContinuousOn φ (sphere 0 1)) (κ : (Fin n → ℝ) → Q) (hκ : ContinuousOn κ (closedBall 0 1))
    (h : (Fin n → ℝ) → C(I, Q)) (hh : ContinuousOn h (sphere 0 1)) (h0 : ∀ u ∈ sphere (0 : Fin n → ℝ) 1, h u 0 = g (φ u))
    (h1 : ∀ u ∈ sphere (0 : Fin n → ℝ) 1, h u 1 = κ u) :
    ∃ (φ' : (Fin n → ℝ) → P) (h' : (Fin n → ℝ) → C(I, Q)), ContinuousOn φ' (closedBall 0 1) ∧ ContinuousOn h' (closedBall 0 1) ∧
      (∀ u ∈ sphere (0 : Fin n → ℝ) 1, φ' u = φ u ∧ h' u = h u) ∧ ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, h' y 0 = g (φ' y) ∧ h' y 1 = κ y := by
  classical
  cases n with
  | zero =>
    obtain ⟨p, ⟨γ⟩⟩ := hg.exists_joined (κ 0)
    refine ⟨fun _ => p, fun _ => γ.toContinuousMap, continuousOn_const, continuousOn_const, fun u hu => ?_, fun y _ => ⟨?_, ?_⟩⟩
    · have := mem_sphere_zero_iff_norm.1 hu
      rw [Subsingleton.elim u 0, norm_zero] at this
      exact absurd this zero_ne_one
    · exact γ.source
    · rw [Subsingleton.elim y 0]; exact γ.target
  | succ m =>
    let D := closedBall (0 : Fin (m + 1) → ℝ) 1
    let Z := MappingCylinder g
    let ψ1 : D → Z := fun z => MappingCylinder.mkBase g (κ ((2 : ℝ) • z.1))
    let ψ2 : D → Z := fun z => MappingCylinder.mkBase g (h (dr z.1) (ui (3 - 4 * ‖z.1‖)))
    let ψ3 : D → Z := fun z => MappingCylinder.mkCyl g (ui (4 - 4 * ‖z.1‖), φ (dr z.1))
    let D1 : Set D := {z | ‖z.1‖ ≤ 1 / 2}
    let D2 : Set D := {z | 1 / 2 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 3 / 4}
    let D3 : Set D := {z | 3 / 4 ≤ ‖z.1‖}
    let ψ : D → Z := fun z => if ‖z.1‖ ≤ 1 / 2 then ψ1 z else if ‖z.1‖ ≤ 3 / 4 then ψ2 z else ψ3 z
    have e1 : EqOn ψ ψ1 D1 := fun z hz => ite_eq_left hz
    have e2 : EqOn ψ ψ2 D2 := by
      intro z hz
      by_cases hc : ‖z.1‖ ≤ 1 / 2
      · have hn : ‖z.1‖ = 1 / 2 := le_antisymm hc hz.1
        rw [e1 hc]
        change MappingCylinder.mkBase g _ = MappingCylinder.mkBase g _
        rw [hn, ui_one (by norm_num), h1 _ (dr_sph hz.1), dr_eq hz.1, hn]
        norm_num
      · change (if ‖z.1‖ ≤ 1 / 2 then ψ1 z else if ‖z.1‖ ≤ 3 / 4 then ψ2 z else ψ3 z) = ψ2 z
        rw [ite_eq_right hc, ite_eq_left hz.2]
    have e3 : EqOn ψ ψ3 D3 := by
      intro z hz
      have hz' : 3 / 4 ≤ ‖z.1‖ := hz
      by_cases hc : ‖z.1‖ ≤ 3 / 4
      · have hn : ‖z.1‖ = 3 / 4 := le_antisymm hc hz
        rw [e2 ⟨by linarith, hc⟩]
        change MappingCylinder.mkBase g _ = MappingCylinder.mkCyl g _
        rw [hn, ui_zero (by norm_num), h0 _ (dr_sph (by linarith)), ui_one (by norm_num), MappingCylinder.mkCyl_one]
      · change (if ‖z.1‖ ≤ 1 / 2 then ψ1 z else if ‖z.1‖ ≤ 3 / 4 then ψ2 z else ψ3 z) = ψ3 z
        rw [ite_eq_right (by linarith), ite_eq_right hc]
    have cn : Continuous fun z : D => ‖z.1‖ := by fun_prop
    have c1 : ContinuousOn ψ1 D1 := by
      refine (MappingCylinder.mkBase g).continuous.comp_continuousOn (hκ.comp (by fun_prop) fun z hz => ?_)
      have hz' : ‖z.1‖ ≤ 1 / 2 := hz
      rw [mem_closedBall_zero_iff, norm_smul]; norm_num; linarith
    have cd : ∀ {T : Type} [TopologicalSpace T] (F : (Fin (m + 1) → ℝ) → T), ContinuousOn F (sphere 0 1) → ContinuousOn (fun z : D => F (dr z.1)) {z | 1 / 2 ≤ ‖z.1‖} :=
      fun F hF => hF.comp (dr_cont.comp continuous_subtype_val).continuousOn fun z hz => dr_sph hz
    have c2 : ContinuousOn ψ2 D2 := by
      refine (MappingCylinder.mkBase g).continuous.comp_continuousOn ?_
      have a1 : ContinuousOn (fun z : D => (h (dr z.1), ui (3 - 4 * ‖z.1‖))) D2 :=
        ((cd h hh).mono (show D2 ⊆ {z : D | 1 / 2 ≤ ‖z.1‖} from fun (z : D) (hz : 1 / 2 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 3 / 4) => hz.1)).prodMk (ui_cont.comp (by fun_prop)).continuousOn
      exact continuous_eval.comp_continuousOn a1
    have c3 : ContinuousOn ψ3 D3 := by
      refine (MappingCylinder.mkCyl g).continuous.comp_continuousOn ?_
      exact (ui_cont.comp (by fun_prop)).continuousOn.prodMk ((cd φ hφ).mono fun (z : D) (hz : 3 / 4 ≤ ‖z.1‖) => by
        change 1 / 2 ≤ ‖z.1‖; linarith)
    have cψ : Continuous ψ := glue3 (isClosed_le cn continuous_const) ((isClosed_le continuous_const cn).inter (isClosed_le cn continuous_const)) (isClosed_le continuous_const cn)
      (by
        ext z
        simp only [mem_union, mem_univ, iff_true]
        change (‖z.1‖ ≤ 1 / 2 ∨ (1 / 2 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 3 / 4)) ∨ 3 / 4 ≤ ‖z.1‖
        rcases le_total ‖z.1‖ (1 / 2) with a | a
        · exact Or.inl (Or.inl a)
        · rcases le_total ‖z.1‖ (3 / 4) with b | b
          · exact Or.inl (Or.inr ⟨a, b⟩)
          · exact Or.inr b) c1 c2 c3 e1 e2 e3
    obtain ⟨G, ⟨K⟩, hG⟩ := exists_homotopicRel_range_subset_of_subsingleton (Y := TopCat.of Z) (B := range (MappingCylinder.incl g)) (n := m)
      (fun b => hg.subsingleton_relHomotopyGroup_mappingCylinder (Fin m) b) ⟨ψ, cψ⟩ (fun z hz => by
        have hz' : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 hz
        change ψ z ∈ _
        rw [e3 (show 3 / 4 ≤ ‖z.1‖ by rw [hz']; norm_num)]
        change MappingCylinder.mkCyl g _ ∈ _
        rw [hz', ui_zero (by norm_num)]
        exact ⟨_, rfl⟩)
    let ι := MappingCylinder.inclHomeomorph g
    let φ0 : D → P := fun z => ι.symm ⟨G z, hG ⟨z, rfl⟩⟩
    have cφ0 : Continuous φ0 := ι.symm.continuous.comp (G.continuous.subtype_mk _)
    have hφ0 : ∀ z, MappingCylinder.incl g (φ0 z) = G z := fun z => by
      have := congrArg Subtype.val (ι.apply_symm_apply ⟨G z, hG ⟨z, rfl⟩⟩)
      rw [MappingCylinder.inclHomeomorph_apply_coe] at this
      exact this
    let q : I × D → Q := fun p => MappingCylinder.proj g (K p)
    have cq : Continuous q := (MappingCylinder.proj g).continuous.comp K.continuous
    have q1 : ∀ z, q (1, z) = g (φ0 z) := fun z => by
      change MappingCylinder.proj g (K (1, z)) = _
      rw [K.apply_one, ← hφ0]; rfl
    have q0 : ∀ z, q (0, z) = MappingCylinder.proj g (ψ z) := fun z => by
      change MappingCylinder.proj g (K (0, z)) = _
      rw [K.apply_zero]; rfl
    have qs : ∀ (t : I) (z : D), ‖z.1‖ = 1 → q (t, z) = q (0, z) := fun t z hz => by
      change MappingCylinder.proj g (K (t, z)) = MappingCylinder.proj g (K (0, z))
      rw [K.eq_fst t (show z ∈ {x : D | (x : Fin (m + 1) → ℝ) ∈ sphere 0 1} from mem_sphere_zero_iff_norm.2 hz), K.apply_zero]
    have hs3 : ∀ z : D, 3 / 4 ≤ ‖z.1‖ → q (0, z) = g (φ (dr z.1)) := fun z hz => by rw [q0, e3 hz]; rfl
    have hφs : ∀ z : D, ‖z.1‖ = 1 → φ0 z = φ z.1 := by
      intro z hz
      have a1 : G z = ψ z := by
        have := K.eq_fst 1 (show z ∈ {x : D | (x : Fin (m + 1) → ℝ) ∈ sphere 0 1} from mem_sphere_zero_iff_norm.2 hz)
        rw [K.apply_one] at this; exact this
      have a2 := hφ0 z
      rw [a1, e3 (show 3 / 4 ≤ ‖z.1‖ by rw [hz]; norm_num)] at a2
      change MappingCylinder.mkCyl g (0, φ0 z) = MappingCylinder.mkCyl g (ui (4 - 4 * ‖z.1‖), φ (dr z.1)) at a2
      rw [hz, ui_zero (by norm_num), dr_of_sph hz, MappingCylinder.mkCyl_eq_mkCyl_iff] at a2
      rcases a2 with a2 | a2
      · exact a2.2
      · exact absurd a2.1 zero_ne_one
    let mm : ℝ → ℝ → ℝ := fun ρ t => 1 / 2 + t / 4 + 3 * t * (1 - ρ)
    let p : (Fin (m + 1) → ℝ) × I → D := fun a => ⟨clp ((mm ‖a.1‖ (1 - a.2)) • a.1), clp_mem _⟩
    have cp : Continuous p := Continuous.subtype_mk (clp_cont.comp (by fun_prop)) _
    let τ : (Fin (m + 1) → ℝ) × I → I := fun a => ui ((1 - a.2) * (ui (3 - 4 * ‖a.1‖) : ℝ))
    have cτ : Continuous τ := ui_cont.comp (by have := ui_cont; fun_prop)
    let hK : (Fin (m + 1) → ℝ) → C(I, Q) := fun y => ⟨fun s => q (τ (y, s), p (y, s)), by fun_prop⟩
    have chK : Continuous hK := by
      have : Continuous fun a : (Fin (m + 1) → ℝ) × I => q (τ a, p a) := by fun_prop
      exact (ContinuousMap.curry ⟨_, this⟩).continuous
    let be : (Fin (m + 1) → ℝ) → ℝ := fun y => max (mm ‖y‖ 1) 2
    let φ' : (Fin (m + 1) → ℝ) → P := fun y => φ0 ⟨clp (be y • y), clp_mem _⟩
    have cφ' : Continuous φ' := cφ0.comp (Continuous.subtype_mk (clp_cont.comp (by fun_prop)) _)
    refine ⟨φ', hK, cφ'.continuousOn, chK.continuousOn, fun u hu => ?_, fun y hy => ⟨?_, ?_⟩⟩
    · have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu'; exact zero_ne_one hu'
      constructor
      · have : clp (be u • u) = u := by
          rw [clp_smul hu0 (lt_of_lt_of_le two_pos (le_max_right _ _)) (by rw [hu', mul_one]; exact le_trans one_le_two (le_max_right _ _)), hu']; simp
        change φ0 ⟨clp (be u • u), _⟩ = _
        have e : (⟨clp (be u • u), clp_mem _⟩ : D) = ⟨u, sphere_subset_closedBall hu⟩ := Subtype.ext this
        rw [e, hφs _ hu']
      · ext s
        have hs := s.2
        change q (τ (u, s), p (u, s)) = h u s
        have t0 : τ (u, s) = 0 := ui_zero (by
          change (1 - (s : ℝ)) * (ui (3 - 4 * ‖u‖) : ℝ) ≤ 0
          rw [hu', ui_zero (by norm_num)]; simp)
        have pm : 0 < mm ‖u‖ (1 - s) := by change 0 < 1 / 2 + (1 - (s : ℝ)) / 4 + 3 * (1 - s) * (1 - ‖u‖); rw [hu']; linarith [hs.2]
        have pv : mm ‖u‖ (1 - s) = (3 - s) / 4 := by change 1 / 2 + (1 - (s : ℝ)) / 4 + 3 * (1 - s) * (1 - ‖u‖) = _; rw [hu']; ring
        have pn : ‖mm ‖u‖ (1 - s) • u‖ = (3 - s) / 4 := by rw [norm_smul, Real.norm_of_nonneg pm.le, pv, hu', mul_one]
        have pe : (p (u, s)).1 = mm ‖u‖ (1 - s) • u := clp_of_le (by rw [pn]; linarith [hs.1])
        rw [t0, q0, e2 (show 1 / 2 ≤ ‖(p (u, s)).1‖ ∧ ‖(p (u, s)).1‖ ≤ 3 / 4 by rw [pe, pn]; constructor <;> linarith [hs.1, hs.2])]
        change h (dr (p (u, s)).1) (ui (3 - 4 * ‖(p (u, s)).1‖)) = _
        rw [pe, pn, dr_smul pm hu0 (by rw [pn]; linarith [hs.2]), hu']
        have : (3 : ℝ) - 4 * ((3 - s) / 4) = s := by ring
        rw [this, ui_coe]; simp
    · have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
      change q (τ (y, 0), p (y, 0)) = g (φ0 ⟨clp (be y • y), _⟩)
      have mv : mm ‖y‖ (1 - ((0 : I) : ℝ)) = 3 / 4 + 3 * (1 - ‖y‖) := by
        change 1 / 2 + (1 - ((0 : I) : ℝ)) / 4 + 3 * (1 - ((0 : I) : ℝ)) * (1 - ‖y‖) = _
        rw [show ((0 : I) : ℝ) = 0 from rfl]; ring
      have mv1 : mm ‖y‖ 1 = 3 / 4 + 3 * (1 - ‖y‖) := by change 1 / 2 + (1 : ℝ) / 4 + 3 * 1 * (1 - ‖y‖) = _; ring
      have tv : τ (y, 0) = ui (ui (3 - 4 * ‖y‖) : ℝ) := by
        change ui ((1 - ((0 : I) : ℝ)) * (ui (3 - 4 * ‖y‖) : ℝ)) = _
        rw [show ((0 : I) : ℝ) = 0 from rfl]; simp
      rw [ui_coe] at tv
      have mpos : 0 < mm ‖y‖ (1 - ((0 : I) : ℝ)) := by rw [mv]; linarith
      rcases le_total ‖y‖ (1 / 2) with a | a
      · have ep : p (y, 0) = ⟨clp (be y • y), clp_mem _⟩ := by
          refine Subtype.ext ?_
          change clp (mm ‖y‖ (1 - ((0 : I) : ℝ)) • y) = clp (be y • y)
          have : be y = mm ‖y‖ (1 - ((0 : I) : ℝ)) := by
            change max (mm ‖y‖ 1) 2 = _
            rw [mv, mv1, max_eq_left (by linarith)]
          rw [this]
        rw [tv, ui_one (by linarith), q1, ep]
      · have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at a; norm_num at a
        have bpos : 0 < be y := lt_of_lt_of_le two_pos (le_max_right _ _)
        have eP : clp (be y • y) = ‖y‖⁻¹ • y := clp_smul hy0 bpos (by
          have : 2 ≤ be y := le_max_right _ _
          nlinarith)
        have nP : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
        have eP' : φ0 ⟨clp (be y • y), clp_mem _⟩ = φ (‖y‖⁻¹ • y) := by
          have := hφs ⟨clp (be y • y), clp_mem _⟩ (by change ‖clp (be y • y)‖ = 1; rw [eP, nP])
          rw [this]; change φ (clp (be y • y)) = _; rw [eP]
        rw [eP']
        rcases le_total ‖y‖ (3 / 4) with b | b
        · have ep : (p (y, 0)).1 = ‖y‖⁻¹ • y := clp_smul hy0 mpos (by rw [mv]; nlinarith)
          rw [qs _ _ (by rw [ep, nP]), hs3 _ (by rw [ep, nP]; norm_num), ep, dr_of_sph nP]
        · rw [tv, ui_zero (by linarith)]
          rcases le_total 1 (mm ‖y‖ (1 - ((0 : I) : ℝ)) * ‖y‖) with c | c
          · have ep : (p (y, 0)).1 = ‖y‖⁻¹ • y := clp_smul hy0 mpos c
            rw [hs3 _ (by rw [ep, nP]; norm_num), ep, dr_of_sph nP]
          · have en : ‖mm ‖y‖ (1 - ((0 : I) : ℝ)) • y‖ = mm ‖y‖ (1 - ((0 : I) : ℝ)) * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg mpos.le]
            have ep : (p (y, 0)).1 = mm ‖y‖ (1 - ((0 : I) : ℝ)) • y := clp_of_le (by rw [en]; exact c)
            have e34 : 3 / 4 ≤ ‖mm ‖y‖ (1 - ((0 : I) : ℝ)) • y‖ := by rw [en, mv]; nlinarith
            rw [hs3 _ (by rw [ep]; exact e34), ep, dr_smul mpos hy0 (by linarith)]
    · have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
      change q (τ (y, 1), p (y, 1)) = κ y
      have t0 : τ (y, 1) = 0 := ui_zero (by
        change (1 - ((1 : I) : ℝ)) * _ ≤ 0
        rw [show ((1 : I) : ℝ) = 1 from rfl]; simp)
      have mv : mm ‖y‖ (1 - ((1 : I) : ℝ)) = 1 / 2 := by
        change 1 / 2 + (1 - ((1 : I) : ℝ)) / 4 + 3 * (1 - ((1 : I) : ℝ)) * (1 - ‖y‖) = _
        rw [show ((1 : I) : ℝ) = 1 from rfl]; ring
      have en : ‖(1 / 2 : ℝ) • y‖ = ‖y‖ / 2 := by rw [norm_smul]; norm_num; ring
      have ep : (p (y, 1)).1 = (1 / 2 : ℝ) • y := by
        change clp (mm ‖y‖ (1 - ((1 : I) : ℝ)) • y) = _
        rw [mv, clp_of_le (by rw [en]; linarith)]
      rw [t0, q0, e1 (show ‖(p (y, 1)).1‖ ≤ 1 / 2 by rw [ep, en]; linarith)]
      change κ ((2 : ℝ) • (p (y, 1)).1) = _
      rw [ep, smul_smul]; norm_num

end N3REC

end

end PartRA

section PartRB

set_option linter.unusedSectionVars false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT

open scoped unitInterval

/-- the points fixed by a subgroup -/
def Fx {G : Type} [Group G] (H : Subgroup G) (X : Type) [MulAction G X] : Set X := {x | ∀ g ∈ H, g • x = x}

/-- a map of spaces with action on the fixed sets of a subgroup -/
def fxm {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (H : Subgroup G) :
    C(Fx H X, Fx H Y) := ⟨fun x => ⟨f x.1, fun g hg => by rw [← hf, x.2 g hg]⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- An action of `N` on the cells of a relative CW complex; an element that fixes a cell fixes its points (this follows from the equation of the maps). -/
structure ECA (N : Type) [Group N] {X : Type} [TopologicalSpace X] [MulAction N X] (S : Set X) [RelCWComplex (univ : Set X) S] where
  sm : ∀ n, N → cell (univ : Set X) n → cell (univ : Set X) n
  one : ∀ n j, sm n 1 j = j
  mul : ∀ n g g' j, sm n (g * g') j = sm n g (sm n g' j)
  map_sm : ∀ n g j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n (sm n g j) y = g • map n j y
  inv : ∀ g : N, ∀ x ∈ S, g • x ∈ S

namespace ECA

variable {N : Type} [Group N] {X T : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace T] [MulAction N T] [ContinuousConstSMul N T] {S : Set X} [RelCWComplex (univ : Set X) S] (a : ECA N S)

/-- the stabilizer of a cell -/
def st (n : ℕ) (j : cell (univ : Set X) n) : Subgroup N where
  carrier := {g | a.sm n g j = j}
  one_mem' := a.one n j
  mul_mem' {g g'} h h' := by change a.sm n (g * g') j = j; rw [a.mul, show a.sm n g' j = j from h', show a.sm n g j = j from h]
  inv_mem' {g} h := by
    change a.sm n g⁻¹ j = j
    have h' : a.sm n g j = j := h
    calc a.sm n g⁻¹ j = a.sm n g⁻¹ (a.sm n g j) := by rw [h']
      _ = j := by rw [← a.mul, inv_mul_cancel, a.one]

theorem st_fix (n : ℕ) (j : cell (univ : Set X) n) (y : Fin n → ℝ) (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) : map n j y ∈ Fx (a.st n j) X := fun g hg => by
  rw [← a.map_sm n g j y hy, show a.sm n g j = j from hg]

include a in
theorem sk_inv : ∀ (n : ℕ) (g : N), MapsTo (fun x : X => g • x) (Sk (univ : Set X) n) (Sk (univ : Set X) n)
  | 0, g => by rw [CellAct.sk_zero]; exact a.inv g
  | n + 1, g => by
      intro x hx
      obtain hx | ⟨j, y, hy, rfl⟩ := CellAct.sk_cases n x hx
      · exact CellAct.sk_mono n.le_succ (sk_inv n g hx)
      · change g • map n j y ∈ _
        rw [← a.map_sm n g j y hy]
        exact cell_ball n _ hy

/-- **Extension over the cells of one dimension.** Each cell needs an extension with values in the fixed points of its stabilizer. -/
theorem ece_step (n : ℕ) (Q : X → T → Prop) (hQ : ∀ (g : N) x t, Q x t → Q (g • x) (g • t)) (F : X → T) (hF : ContinuousOn F (Sk univ n))
    (heq : ∀ g : N, ∀ x ∈ Sk (univ : Set X) n, F (g • x) = g • F x) (hQF : ∀ x ∈ Sk (univ : Set X) n, Q x (F x))
    (ext : ∀ j : cell (univ : Set X) n, ∃ φ : (Fin n → ℝ) → T, ContinuousOn φ (closedBall 0 1) ∧ (∀ y ∈ sphere (0 : Fin n → ℝ) 1, φ y = F (map n j y)) ∧
      ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, φ y ∈ Fx (a.st n j) T ∧ Q (map n j y) (φ y)) :
    ∃ F' : X → T, ContinuousOn F' (Sk univ (n + 1)) ∧ (∀ x ∈ Sk (univ : Set X) n, F' x = F x) ∧ (∀ g : N, ∀ x ∈ Sk (univ : Set X) (n + 1), F' (g • x) = g • F' x) ∧
      ∀ x ∈ Sk (univ : Set X) (n + 1), Q x (F' x) := by
  classical
  choose ψ c1 c2 c3 using ext
  let s : Setoid (cell (univ : Set X) n) :=
    { r := fun i j => ∃ g, a.sm n g i = j
      iseqv := ⟨fun i => ⟨1, a.one n i⟩, fun {i j} ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, ← a.mul, inv_mul_cancel, a.one]⟩,
        fun {i j k} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [a.mul, h, h']⟩⟩ }
  have hq : ∀ j, ∃ g, a.sm n g (Quotient.mk s j).out = j := fun j => Quotient.exact (Quotient.out_eq (Quotient.mk s j))
  choose γ hγ using hq
  let r : cell (univ : Set X) n → cell (univ : Set X) n := fun j => (Quotient.mk s j).out
  have hr : ∀ g j, r (a.sm n g j) = r j := fun g j => congrArg Quotient.out ((Quotient.sound (s := s) ⟨g, rfl⟩).symm : Quotient.mk s (a.sm n g j) = Quotient.mk s j)
  have hγ' : ∀ j, a.sm n (γ j) (r j) = j := hγ
  let Ψ : cell (univ : Set X) n → (Fin n → ℝ) → T := fun j y => γ j • ψ (r j) y
  have d1 : ∀ j, ContinuousOn (Ψ j) (closedBall 0 1) := fun j => (continuous_const_smul (γ j)).comp_continuousOn (c1 _)
  have d2 : ∀ j, ∀ y ∈ sphere (0 : Fin n → ℝ) 1, Ψ j y = F (map n j y) := fun j y hy => by
    change γ j • ψ (r j) y = _
    rw [c2 _ y hy, ← heq _ _ (cell_sph n _ hy), ← a.map_sm n _ _ y (sphere_subset_closedBall hy), hγ']
  have d3 : ∀ g j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, Ψ (a.sm n g j) y = g • Ψ j y := fun g j y hy => by
    change γ (a.sm n g j) • ψ (r (a.sm n g j)) y = g • γ j • ψ (r j) y
    rw [hr]
    have h1 : (γ (a.sm n g j))⁻¹ * (g * γ j) ∈ a.st n (r j) := by
      change a.sm n _ (r j) = r j
      rw [a.mul, a.mul, hγ']
      have h2 := hγ' (a.sm n g j)
      rw [hr] at h2
      calc a.sm n (γ (a.sm n g j))⁻¹ (a.sm n g j) = a.sm n (γ (a.sm n g j))⁻¹ (a.sm n (γ (a.sm n g j)) (r j)) := by rw [h2]
        _ = r j := by rw [← a.mul, inv_mul_cancel, a.one]
    have h2 := (c3 (r j) y hy).1 _ h1
    rw [mul_smul, inv_smul_eq_iff, mul_smul] at h2
    exact h2.symm
  have d4 : ∀ j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, Q (map n j y) (Ψ j y) := fun j y hy => by
    have := hQ (γ j) _ _ (c3 (r j) y hy).2
    rwa [← a.map_sm n _ _ y hy, hγ'] at this
  let G : C(Unit × (skeletonLT (univ : Set X) n : Set X), T) := ⟨fun p => F p.2, (continuousOn_iff_continuous_domRestrict.1 hF).comp continuous_snd⟩
  let K : cell (univ : Set X) n → C(Unit × closedBall (0 : Fin n → ℝ) 1, T) := fun j => ⟨fun p => Ψ j p.2, (continuousOn_iff_continuous_domRestrict.1 (d1 j)).comp continuous_snd⟩
  obtain ⟨E, hE1, hE2⟩ := exists_continuousMap_prod_skeletonLT_succ G K (fun j z y hy => d2 j y hy)
  let F' : X → T := fun x => if h : x ∈ (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X) then E ((), ⟨x, h⟩) else F x
  have h0 : ∀ x (h : x ∈ (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)), F' x = E ((), ⟨x, h⟩) := fun x h => dite_eq_left h
  have h1 : ∀ x ∈ Sk (univ : Set X) n, F' x = F x := fun x hx => (h0 x _).trans (hE1 () x hx)
  have h2 : ∀ j, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, F' (map n j y) = Ψ j y := fun j y hy => (h0 _ _).trans (hE2 j () ⟨y, hy⟩)
  refine ⟨F', ?_, h1, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (E.continuous.comp (Continuous.prodMk continuous_const continuous_id)).congr fun x => (h0 x.1 x.2).symm
  · intro g x hx
    obtain hx | ⟨j, y, hy, rfl⟩ := CellAct.sk_cases n x hx
    · rw [h1 x hx, h1 _ (a.sk_inv n g hx), heq g x hx]
    · rw [← a.map_sm n g j y hy, h2 _ y hy, h2 _ y hy, d3 g j y hy]
  · intro x hx
    obtain hx | ⟨j, y, hy, rfl⟩ := CellAct.sk_cases n x hx
    · rw [h1 x hx]; exact hQF x hx
    · rw [h2 _ y hy]; exact d4 j y hy

/-- **Extension from the base to the whole complex.** -/
theorem ece (Q : X → T → Prop) (hQ : ∀ (g : N) x t, Q x t → Q (g • x) (g • t)) (F0 : X → T) (h0 : ContinuousOn F0 S)
    (h0e : ∀ g : N, ∀ x ∈ S, F0 (g • x) = g • F0 x) (h0Q : ∀ x ∈ S, Q x (F0 x)) (M : ℕ) (hM : (univ : Set X) ⊆ Sk univ M)
    (ext : ∀ n, ∀ j : cell (univ : Set X) n, ∀ F : X → T, ContinuousOn F (Sk univ n) → (∀ g : N, ∀ x ∈ Sk (univ : Set X) n, F (g • x) = g • F x) →
      (∀ x ∈ Sk (univ : Set X) n, Q x (F x)) → (∀ x ∈ S, F x = F0 x) → ∃ φ : (Fin n → ℝ) → T, ContinuousOn φ (closedBall 0 1) ∧
      (∀ y ∈ sphere (0 : Fin n → ℝ) 1, φ y = F (map n j y)) ∧ ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, φ y ∈ Fx (a.st n j) T ∧ Q (map n j y) (φ y)) :
    ∃ F : C(X, T), (∀ (g : N) x, F (g • x) = g • F x) ∧ (∀ x ∈ S, F x = F0 x) ∧ ∀ x, Q x (F x) := by
  have key : ∀ n, ∃ F : X → T, ContinuousOn F (Sk univ n) ∧ (∀ g : N, ∀ x ∈ Sk (univ : Set X) n, F (g • x) = g • F x) ∧ (∀ x ∈ Sk (univ : Set X) n, Q x (F x)) ∧ ∀ x ∈ S, F x = F0 x := by
    intro n
    induction n with
    | zero => exact ⟨F0, by rwa [CellAct.sk_zero], by rwa [CellAct.sk_zero], by rwa [CellAct.sk_zero], fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨F, e1, e2, e3, e4⟩ := ih
      obtain ⟨F', f1, f2, f3, f4⟩ := a.ece_step n Q hQ F e1 e2 e3 fun j => ext n j F e1 e2 e3 e4
      refine ⟨F', f1, f3, f4, fun x hx => ?_⟩
      rw [f2 x (CellAct.sk_mono (Nat.zero_le n) (by rwa [CellAct.sk_zero])), e4 x hx]
  obtain ⟨F, e1, e2, e3, e4⟩ := key M
  exact ⟨⟨F, continuousOn_univ.1 (e1.mono hM)⟩, fun g x => e2 g x (hM (mem_univ x)), e4, fun x => e3 x (hM (mem_univ x))⟩

end ECA

section onsub

theorem mkOn {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (s : Set A) (F : A → B) (hF : ContinuousOn F s) (C : Set B) (hC : MapsTo F s C) (c0 : C) :
    ∃ F' : A → C, ContinuousOn F' s ∧ ∀ y ∈ s, (F' y : B) = F y := by
  classical
  let F' : A → C := fun y => if h : y ∈ s then ⟨F y, hC h⟩ else c0
  have h1 : ∀ y ∈ s, (F' y : B) = F y := fun y hy => congrArg Subtype.val (dite_eq_left hy : F' y = ⟨F y, hC hy⟩)
  exact ⟨F', IsInducing.subtypeVal.continuousOn_iff.2 (hF.congr h1), h1⟩

theorem mkOnC {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (s : Set A) (F : A → C(I, B)) (hF : ContinuousOn F s) (C : Set B) (hC : ∀ y ∈ s, ∀ t, F y t ∈ C) (c0 : C) :
    ∃ F' : A → C(I, C), ContinuousOn F' s ∧ ∀ y ∈ s, ∀ t, (F' y t : B) = F y t := by
  classical
  let F' : A → C(I, C) := fun y => if h : y ∈ s then ⟨fun t => ⟨F y t, hC y h t⟩, (F y).continuous.subtype_mk _⟩ else ContinuousMap.const _ c0
  have h0 : ∀ y (hy : y ∈ s), F' y = ⟨fun t => ⟨F y t, hC y hy t⟩, (F y).continuous.subtype_mk _⟩ := fun y hy => dite_eq_left hy
  have h1 : ∀ y ∈ s, ∀ t, (F' y t : B) = F y t := fun y hy t => by rw [h0 y hy]; rfl
  refine ⟨F', ?_, h1⟩
  have hi : IsInducing (fun u : C(I, C) => (⟨Subtype.val, continuous_subtype_val⟩ : C(C, B)).comp u) := ContinuousMap.isInducing_postcomp _ IsInducing.subtypeVal
  exact hi.continuousOn_iff.2 (hF.congr fun y hy => ContinuousMap.ext fun t => h1 y hy t)

end onsub

section htpy

variable {G A B D : Type} [Group G] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D] [MulAction G A] [MulAction G B] [MulAction G D]

/-- equivariant maps -/
def Eqv (G : Type) [Group G] {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] (f : C(A, B)) : Prop := ∀ (g : G) x, f (g • x) = g • f x

/-- **`G`-homotopic maps**: a homotopy through equivariant maps -/
def GHo (G : Type) [Group G] {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] (f f' : C(A, B)) : Prop :=
  ∃ H : f.Homotopy f', ∀ (g : G) t x, H (t, g • x) = g • H (t, x)

theorem GHo.symm {f f' : C(A, B)} (h : GHo G f f') : GHo G f' f := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H.symm, fun g t x => by rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply]; exact hH g _ x⟩

theorem GHo.trans {f f' f'' : C(A, B)} (h : GHo G f f') (h' : GHo G f' f'') : GHo G f f'' := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := h'
  refine ⟨H.trans K, fun g t x => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hH g _ x
  · exact hK g _ x

theorem GHo.left {f f' : C(A, B)} (h : GHo G f f') (u : C(B, D)) (hu : Eqv G u) : GHo G (u.comp f) (u.comp f') := by
  obtain ⟨H, hH⟩ := h
  refine ⟨⟨⟨fun p => u (H p), by fun_prop⟩, fun x => ?_, fun x => ?_⟩, fun g t x => ?_⟩
  · exact congrArg u (H.apply_zero x)
  · exact congrArg u (H.apply_one x)
  · change u (H (t, g • x)) = g • u (H (t, x)); rw [hH, hu]

theorem GHo.right {f f' : C(A, B)} (h : GHo G f f') (u : C(D, A)) (hu : Eqv G u) : GHo G (f.comp u) (f'.comp u) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨⟨⟨fun p => H (p.1, u p.2), by fun_prop⟩, fun x => ?_, fun x => ?_⟩, fun g t x => ?_⟩
  · exact H.apply_zero (u x)
  · exact H.apply_one (u x)
  · change H (t, u (g • x)) = g • H (t, u x); rw [hu, hH]

theorem GHo.fx {f f' : C(A, B)} (h : GHo G f f') (hf : Eqv G f) (hf' : Eqv G f') (H : Subgroup G) : (fxm f hf H).Homotopic (fxm f' hf' H) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨⟨⟨fun p => ⟨K (p.1, p.2.1), fun g hg => by rw [← hK, p.2.2 g hg]⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (K.apply_zero x.1)
  · exact Subtype.ext (K.apply_one x.1)

/-- **`G`-homotopy equivalence** of two spaces with an action of `G` -/
def GEquiv (G : Type) [Group G] (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] : Prop :=
  ∃ (f : C(A, B)) (f' : C(B, A)), Eqv G f ∧ Eqv G f' ∧ GHo G (f'.comp f) (ContinuousMap.id A) ∧ GHo G (f.comp f') (ContinuousMap.id B)

theorem GEquiv.symm (h : GEquiv G A B) : GEquiv G B A := by
  obtain ⟨f, f', h1, h2, h3, h4⟩ := h
  exact ⟨f', f, h2, h1, h4, h3⟩

theorem GEquiv.trans (h : GEquiv G A B) (h' : GEquiv G B D) : GEquiv G A D := by
  obtain ⟨f, f', h1, h2, h3, h4⟩ := h
  obtain ⟨u, u', k1, k2, k3, k4⟩ := h'
  refine ⟨u.comp f, f'.comp u', fun g x => ?_, fun g x => ?_, ?_, ?_⟩
  · change u (f (g • x)) = g • u (f x); rw [h1, k1]
  · change f' (u' (g • x)) = g • f' (u' x); rw [k2, h2]
  · exact ((k3.right f h1).left f' h2).trans h3
  · exact ((h4.right u' k2).left u k1).trans k4

end htpy

section white

variable {G : Type} [Group G] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousConstSMul G Z] {S : Set Z} [RelCWComplex (univ : Set Z) S] (a : ECA G S)

include a in
/-- **Lifting through a map that is a weak homotopy equivalence on each fixed set**, relative to the base. -/
theorem helpG (f : C(X, Y)) (hf : Eqv G f) (hw : ∀ H : Subgroup G, (fxm f hf H).IsWeakHomotopyEquivalence) (M : ℕ) (hM : (univ : Set Z) ⊆ Sk univ M)
    (hS : S = ∅) (k : C(Z, Y)) (hk : Eqv G k) : ∃ k' : C(Z, X), Eqv G k' ∧ GHo G (f.comp k') k := by
  subst hS
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z0⟩⟩
  · exact ⟨⟨fun z => (hZ.false z).elim, continuous_of_const fun z => (hZ.false z).elim⟩, fun _ z => (hZ.false z).elim, ⟨⟨⟨fun p => k p.2, by fun_prop⟩, fun z => (hZ.false z).elim, fun z => (hZ.false z).elim⟩, fun _ _ z => (hZ.false z).elim⟩⟩
  have hX : Nonempty (X × C(I, Y)) := by
    obtain ⟨x, -⟩ := (hw ⊥).exists_joined ⟨k z0, fun g hg => by rw [Subgroup.mem_bot.1 hg, one_smul]⟩
    exact ⟨(x.1, ContinuousMap.const _ (k z0))⟩
  obtain ⟨t0⟩ := hX
  obtain ⟨F, F1, -, F3⟩ := a.ece (T := X × C(I, Y)) (fun z t => t.2 0 = f t.1 ∧ t.2 1 = k z)
    (fun g z t h => ⟨by change g • t.2 0 = f (g • t.1); rw [h.1, hf], by change g • t.2 1 = k (g • z); rw [h.2, hk]⟩)
    (fun _ => t0) (continuousOn_empty _) (fun _ _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)) M hM
    (fun n j F e1 e2 e3 _ => by
      let H := a.st n j
      have hb : ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, k (map n j y) ∈ Fx H Y := fun y hy g hg => by rw [← hk, a.st_fix n j y hy g hg]
      have hF : ∀ y ∈ sphere (0 : Fin n → ℝ) 1, ∀ g ∈ H, g • F (map n j y) = F (map n j y) := fun y hy g hg => by
        rw [← e2 g _ (cell_sph n j hy), a.st_fix n j y (sphere_subset_closedBall hy) g hg]
      obtain ⟨κ, κ1, κ2⟩ := mkOn (closedBall (0 : Fin n → ℝ) 1) (fun y => k (map n j y)) (k.continuous.comp_continuousOn (continuousOn n j)) (Fx H Y) hb
        ⟨_, hb 0 (mem_closedBall_self zero_le_one)⟩
      obtain ⟨p0, -⟩ := (hw H).exists_joined (κ 0)
      have cF : ContinuousOn (fun y => F (map n j y)) (sphere 0 1) := e1.comp ((continuousOn n j).mono sphere_subset_closedBall) (cell_sph n j)
      obtain ⟨φ, φ1, φ2⟩ := mkOn (sphere (0 : Fin n → ℝ) 1) (fun y => (F (map n j y)).1) (continuous_fst.comp_continuousOn cF) (Fx H X)
        (fun y hy g hg => congrArg Prod.fst (hF y hy g hg)) p0
      obtain ⟨h, h1, h2⟩ := mkOnC (sphere (0 : Fin n → ℝ) 1) (fun y => (F (map n j y)).2) (continuous_snd.comp_continuousOn cF) (Fx H Y)
        (fun y hy t g hg => congrArg (fun u : C(I, Y) => u t) (congrArg Prod.snd (hF y hy g hg))) (κ 0)
      obtain ⟨φ', h', q1, q2, q3, q4⟩ := help_cell (hw H) n φ φ1 κ κ1 h h1
        (fun u hu => Subtype.ext (by rw [h2 u hu, (e3 _ (cell_sph n j hu)).1, ← φ2 u hu]; rfl))
        (fun u hu => Subtype.ext (by rw [h2 u hu, (e3 _ (cell_sph n j hu)).2, ← κ2 u (sphere_subset_closedBall hu)]))
      refine ⟨fun y => ((φ' y).1, (⟨Subtype.val, continuous_subtype_val⟩ : C(Fx H Y, Y)).comp (h' y)), ?_, fun y hy => ?_, fun y hy => ⟨fun g hg => ?_, ?_, ?_⟩⟩
      · exact (continuous_subtype_val.comp_continuousOn q1).prodMk ((ContinuousMap.continuous_postcomp _).comp_continuousOn q2)
      · refine Prod.ext ?_ (ContinuousMap.ext fun t => ?_)
        · change (φ' y).1 = _; rw [(q3 y hy).1, φ2 y hy]
        · change (h' y t).1 = _; rw [(q3 y hy).2, h2 y hy]
      · exact Prod.ext ((φ' y).2 g hg) (ContinuousMap.ext fun t => (h' y t).2 g hg)
      · exact congrArg Subtype.val (q4 y hy).1
      · exact (congrArg Subtype.val (q4 y hy).2).trans (κ2 y hy))
  refine ⟨⟨fun z => (F z).1, by fun_prop⟩, fun g z => congrArg Prod.fst (F1 g z), ⟨⟨⟨fun p => (F p.2).2 p.1, by fun_prop⟩, fun z => (F3 z).1, fun z => (F3 z).2⟩, fun g t z => ?_⟩⟩
  change (F (g • z)).2 t = g • (F z).2 t
  rw [F1]; rfl

end white

section final

variable {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)]

/-- the action on the cells of a `G`-CW complex -/
def _root_.N3LAT.NCW.eca (c : NCW G X) : ECA G (∅ : Set X) where
  sm n g e := (c.act n).smul g e
  one n e := (c.act n).one_smul e
  mul n g g' e := (c.act n).mul_smul g g' e
  map_sm n g e y hy := c.map_act n g e y hy
  inv _ _ h := absurd h (notMem_empty _)

/-- **Equivariant Whitehead theorem** (May, Equivariant homotopy and cohomology theory, I, Corollary 3.3) for finite-dimensional `G`-CW complexes, `G` discrete:
a `G`-map that is a weak homotopy equivalence on the fixed points of each subgroup is a `G`-homotopy equivalence. -/
theorem gWhitehead (cX : NCW G X) (cY : NCW G Y) (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n)) (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n))
    (f : C(X, Y)) (hf : Eqv G f) (hw : ∀ H : Subgroup G, (fxm f hf H).IsWeakHomotopyEquivalence) :
    ∃ f' : C(Y, X), Eqv G f' ∧ GHo G (f'.comp f) (ContinuousMap.id X) ∧ GHo G (f.comp f') (ContinuousMap.id Y) := by
  have hX := sub_skel (C := (univ : Set X)) M dX
  have hY := sub_skel (C := (univ : Set Y)) M dY
  obtain ⟨f', h1, h2⟩ := helpG cY.eca f hf hw M hY rfl (ContinuousMap.id Y) fun _ _ => rfl
  have hw' : ∀ H : Subgroup G, (fxm f' h1 H).IsWeakHomotopyEquivalence := fun H => by
    refine (hw H).of_postcomp ?_
    refine ContinuousMap.IsWeakHomotopyEquivalence.of_homotopic ContinuousMap.IsWeakHomotopyEquivalence.id ?_
    exact (h2.fx (fun g x => by change f (f' (g • x)) = g • f (f' x); rw [h1, hf]) (fun _ _ => rfl) H).symm
  obtain ⟨u, k1, k2⟩ := helpG cX.eca f' h1 hw' M hX rfl (ContinuousMap.id X) fun _ _ => rfl
  have e1 : GHo G f u := by
    have a1 : GHo G (f.comp (f'.comp u)) (f.comp (ContinuousMap.id X)) := k2.left f hf
    have a2 : GHo G ((f.comp f').comp u) ((ContinuousMap.id Y).comp u) := h2.right u k1
    exact a1.symm.trans a2
  exact ⟨f', h1, (e1.left f' h1).trans k2, h2⟩

end final

end N3REC

end

end PartRB

section PartRC

set_option linter.unusedSectionVars false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT

open scoped unitInterval

/-- `f` restricts to a homotopy equivalence `A → B` -/
def HE {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (A : Set X) (B : Set Y) : Prop :=
  ∃ e : A ≃ₕ B, ∀ x : A, (e x : Y) = f x

theorem HE.maps {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {A : Set X} {B : Set Y} (h : HE f A B) : MapsTo f A B := by
  obtain ⟨e, he⟩ := h
  intro x hx
  rw [← he ⟨x, hx⟩]; exact (e ⟨x, hx⟩).2

theorem HE.congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f f' : X → Y} {A : Set X} {B : Set Y} (h : HE f A B) (hf : ∀ x ∈ A, f' x = f x) : HE f' A B := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x => (he x).trans (hf x x.2).symm⟩

theorem HE.cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {A : Set X} {B : Set Y} (h : HE f A B) : ContinuousOn f A := by
  obtain ⟨e, he⟩ := h
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp e.toFun.continuous).congr fun x => he x

theorem HE.homology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {A : Set X} {B : Set Y} (h : HE f A B) (k : ℕ) (hc : ContinuousOn f A) (hB : MapsTo f A B) :
    Bijective (hm k (empty_subset A) (empty_subset B) f hc hB (mapsTo_empty _ _)) := by
  obtain ⟨e, he⟩ := h
  exact (br_bij_iff k (Homeomorph.refl A) (Homeomorph.refl B) e.toFun f hc hB (fun z => (he z).symm)).2 (hh_equiv k e)

/-- a map homotopic to a homotopy equivalence is one; the two out of three rules -/
theorem heq_of_homotopic {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) (f : C(A, B)) (h : f.Homotopic e.toFun) : ∃ e' : A ≃ₕ B, e'.toFun = f :=
  ⟨⟨f, e.invFun, (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h).trans e.left_inv, (ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl _)).trans e.right_inv⟩, rfl⟩

theorem heq_right {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] (e : A ≃ₕ B) (g : C(B, C)) (e' : A ≃ₕ C) (h : e'.toFun = g.comp e.toFun) : ∃ e'' : B ≃ₕ C, e''.toFun = g := by
  refine heq_of_homotopic (e.symm.trans e') g ?_
  change g.Homotopic (e'.toFun.comp e.invFun)
  rw [h]
  exact ((ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl g) e.right_inv) : (g.comp (e.toFun.comp e.invFun)).Homotopic (g.comp _)).symm

section fam

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- the points whose stabilizer is in the family `P` -/
def XP (P : Subgroup G → Prop) (X : Type) [MulAction G X] : Set X := {x | P (MulAction.stabilizer G x)}

/-- the singular part of the fixed set of `H`: the points with a strictly larger stabilizer -/
def Sg (H : Subgroup G) (X : Type) [MulAction G X] : Set X := {x | H < MulAction.stabilizer G x}

theorem mem_Fx {H : Subgroup G} {x : X} : x ∈ Fx H X ↔ H ≤ MulAction.stabilizer G x := Iff.rfl

theorem Fx_anti {H K : Subgroup G} (h : H ≤ K) : Fx K X ⊆ Fx H X := fun _ hx g hg => hx g (h hg)

theorem Fx_closed [T2Space X] [ContinuousConstSMul G X] (H : Subgroup G) : IsClosed (Fx H X) := by
  have : Fx H X = ⋂ g ∈ H, {x : X | g • x = x} := by ext x; simp [Fx]
  rw [this]
  exact isClosed_biInter fun g _ => isClosed_eq (continuous_const_smul g) continuous_id

theorem Sg_sub {H : Subgroup G} : Sg H X ⊆ Fx H X := fun _ hx => mem_Fx.2 (le_of_lt hx)

theorem Fx_sub_Sg {H J : Subgroup G} (h : H < J) : Fx J X ⊆ Sg H X := fun _ hx => lt_of_lt_of_le h (mem_Fx.1 hx)

theorem Fx_smul {H : Subgroup G} {x : X} (g : G) (hx : x ∈ Fx H X) : g • x ∈ Fx (H.map (MulAut.conj g).toMonoidHom) X := by
  rintro _ ⟨h, hh, rfl⟩
  change (g * h * g⁻¹) • g • x = g • x
  rw [mul_smul, mul_smul, inv_smul_smul, hx h hh]

theorem stab_smul (g : G) (x : X) : MulAction.stabilizer G (g • x) = (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom := MulAction.stabilizer_smul_eq_stabilizer_map_conj g x

theorem norm_iff {H : Subgroup G} {g : G} : g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g).toMonoidHom = H := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (h y).1 hy
    · intro hx
      refine ⟨g⁻¹ * x * g, (h _).2 (by group; exact hx), ?_⟩
      change g * (g⁻¹ * x * g) * g⁻¹ = x; group
  · intro h x
    constructor
    · intro hx; rw [← h]; exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = x := by
        have : g * y * g⁻¹ = g * x * g⁻¹ := hyx
        exact mul_left_cancel (mul_right_cancel this)
      rwa [← this]

end fam

section build

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **One stage of the extension** at the subgroup `H`: each map on the singular part that is equivariant for the normalizer and a homotopy equivalence on the fixed sets of the
larger subgroups extends to `X^H → Y^H`, equivariant for the normalizer, and the extension is a homotopy equivalence. -/
def StOK (X Y : Type) [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] (H : Subgroup G) : Prop :=
  ∀ f : X → Y, ContinuousOn f (Sg H X) → (∀ g ∈ Subgroup.normalizer (H : Set G), ∀ x ∈ Sg H X, f (g • x) = g • f x) → (∀ J, H < J → HE f (Fx J X) (Fx J Y)) →
    ∃ F : X → Y, (∀ g ∈ Subgroup.normalizer (H : Set G), ∀ x ∈ Fx H X, F (g • x) = g • F x) ∧ (∀ x ∈ Sg H X, F x = f x) ∧ HE F (Fx H X) (Fx H Y)

/-- the state of the construction: an equivariant map on the points of the family, a homotopy equivalence on each fixed set of the family -/
structure Inv (P : Subgroup G → Prop) (f : X → Y) : Prop where
  cont : ContinuousOn f (XP P X)
  eqv : ∀ g : G, ∀ x ∈ XP P X, f (g • x) = g • f x
  he : ∀ H, P H → HE f (Fx H X) (Fx H Y)

theorem he_conj {f : X → Y} {H : Subgroup G} (g : G) (h : HE f (Fx H X) (Fx H Y)) (he : ∀ x ∈ Fx H X, f (g • x) = g • f x) :
    HE f (Fx (H.map (MulAut.conj g).toMonoidHom) X) (Fx (H.map (MulAut.conj g).toMonoidHom) Y) := by
  obtain ⟨e, h1⟩ := h
  have hb : ∀ {Z : Type} [MulAction G Z] {z : Z}, z ∈ Fx (H.map (MulAut.conj g).toMonoidHom) Z → g⁻¹ • z ∈ Fx H Z := by
    intro Z _ z hz k hk
    have := hz (g * k * g⁻¹) ⟨k, hk, rfl⟩
    rw [mul_smul, mul_smul] at this
    rw [eq_inv_smul_iff]; exact this
  let tr : ∀ (Z : Type) [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z], Fx (H.map (MulAut.conj g).toMonoidHom) Z ≃ₜ Fx H Z := fun Z _ _ _ =>
    { toFun := fun z => ⟨g⁻¹ • z.1, hb z.2⟩
      invFun := fun z => ⟨g • z.1, Fx_smul g z.2⟩
      left_inv := fun z => Subtype.ext (smul_inv_smul g z.1)
      right_inv := fun z => Subtype.ext (inv_smul_smul g z.1)
      continuous_toFun := ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _ }
  refine ⟨((tr X).toHomotopyEquiv.trans e).trans (tr Y).symm.toHomotopyEquiv, fun x => ?_⟩
  change g • (e ⟨g⁻¹ • x.1, _⟩ : Y) = f x
  rw [h1]
  change g • f (g⁻¹ • x.1) = f x
  rw [← he _ (hb x.2), smul_inv_smul]

/-- one step: the family grows by the conjugates of one subgroup -/
theorem Inv.step {P : Subgroup G → Prop} (hup : ∀ H K, H ≤ K → P H → P K) (hcj : ∀ (g : G) H, P H → P (H.map (MulAut.conj g).toMonoidHom)) {f : X → Y} (hf : Inv P f)
    {H : Subgroup G} (hH : ¬ P H) (hJ : ∀ J, H < J → P J) (hst : StOK X Y H) :
    ∃ f' : X → Y, Inv (fun K => P K ∨ ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom) f' := by
  classical
  have sP : Sg H X ⊆ XP P X := fun x hx => hJ _ hx
  obtain ⟨F, F1, F2, F3⟩ := hst f (hf.cont.mono sP) (fun g _ x hx => hf.eqv g x (sP hx)) (fun J h => hf.he J (hJ J h))
  let f' : X → Y := fun x => if h : P (MulAction.stabilizer G x) then f x else if h' : ∃ g : G, MulAction.stabilizer G x = H.map (MulAut.conj g).toMonoidHom then h'.choose • F (h'.choose⁻¹ • x) else f x
  have a1 : ∀ x ∈ XP P X, f' x = f x := fun x hx => dite_eq_left (show P (MulAction.stabilizer G x) from hx)
  have hFf : ∀ x ∈ Fx H X, x ∈ XP P X → F x = f x := fun x hx hx' => F2 x (lt_of_le_of_ne (mem_Fx.1 hx) fun h => hH (by have h2 : P (MulAction.stabilizer G x) := hx'; rwa [← h] at h2))
  have a2 : ∀ g : G, ∀ x ∈ Fx H X, f' (g • x) = g • F x := by
    intro g x hx
    by_cases hP : P (MulAction.stabilizer G x)
    · have hP' : g • x ∈ XP P X := by change P _; rw [stab_smul]; exact hcj g _ hP
      rw [a1 _ hP', hf.eqv g x hP, hFf x hx hP]
    · have hs : MulAction.stabilizer G x = H := by
        by_contra hne
        exact hP (hJ _ (lt_of_le_of_ne hx (Ne.symm hne)))
      have hP' : ¬ P (MulAction.stabilizer G (g • x)) := fun h => hP (by
        have := hcj g⁻¹ _ h
        rwa [← stab_smul, inv_smul_smul] at this)
      have h' : ∃ k : G, MulAction.stabilizer G (g • x) = H.map (MulAut.conj k).toMonoidHom := ⟨g, by rw [stab_smul, hs]⟩
      have e : f' (g • x) = h'.choose • F (h'.choose⁻¹ • g • x) := (dite_eq_right hP').trans (dite_eq_left h')
      have hc := h'.choose_spec
      generalize h'.choose = k at e hc
      have hn : k⁻¹ * g ∈ Subgroup.normalizer (H : Set G) := by
        rw [norm_iff]
        have h1 : MulAction.stabilizer G ((k⁻¹ * g) • x) = H := by
          rw [mul_smul, stab_smul, hc]
          ext y
          simp only [Subgroup.mem_map, exists_exists_and_eq_and]
          constructor
          · rintro ⟨z, hz, rfl⟩
            change k⁻¹ * (k * z * k⁻¹) * k⁻¹⁻¹ ∈ H
            group; exact hz
          · intro hy
            refine ⟨y, hy, ?_⟩
            change k⁻¹ * (k * y * k⁻¹) * k⁻¹⁻¹ = y
            group
        rw [stab_smul, hs] at h1; exact h1
      rw [e, ← mul_smul, F1 _ hn x hx, ← mul_smul, mul_inv_cancel_left]
  have hup' : ∀ x, x ∈ XP (fun K => P K ∨ ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom) X ↔ x ∈ XP P X ∨ ∃ g : G, ∃ y ∈ Fx H X, g • y = x := by
    intro x
    constructor
    · rintro (h | ⟨g, hg⟩)
      · exact Or.inl h
      · refine Or.inr ⟨g, g⁻¹ • x, ?_, smul_inv_smul g x⟩
        rw [mem_Fx, stab_smul, hg]
        intro y hy
        refine ⟨g * y * g⁻¹, ⟨y, hy, rfl⟩, ?_⟩
        change g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y; group
    · rintro (h | ⟨g, y, hy, rfl⟩)
      · exact Or.inl h
      · by_cases hP : P (MulAction.stabilizer G y)
        · left; rw [stab_smul]; exact hcj g _ hP
        · right
          refine ⟨g, ?_⟩
          rw [stab_smul]
          congr 1
          by_contra hne
          exact hP (hJ _ (lt_of_le_of_ne hy (Ne.symm hne)))
  refine ⟨f', ⟨?_, ?_, ?_⟩⟩
  · have hcl : IsClosed (XP P X) := by
      have : XP P X = ⋃ K ∈ {K : Subgroup G | P K}, Fx K X := by
        ext x
        simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
        exact ⟨fun h => ⟨_, h, mem_Fx.2 le_rfl⟩, fun ⟨K, h1, h2⟩ => hup _ _ (mem_Fx.1 h2) h1⟩
      rw [this]
      exact (Set.toFinite _).isClosed_biUnion fun K _ => Fx_closed K
    have hU : XP (fun K => P K ∨ ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom) X = ⋃ i : Option G, (match i with | none => XP P X | some g => (fun x : X => g⁻¹ • x) ⁻¹' Fx H X) := by
      ext x
      rw [hup', mem_iUnion]
      constructor
      · rintro (h | ⟨g, y, hy, rfl⟩)
        · exact ⟨none, h⟩
        · exact ⟨some g, show g⁻¹ • g • y ∈ Fx H X by rwa [inv_smul_smul]⟩
      · rintro ⟨_ | g, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g, g⁻¹ • x, h, smul_inv_smul g x⟩
    rw [hU]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun i => ?_) (fun i => ?_)
    · rcases i with _ | g
      · exact hcl
      · exact (Fx_closed H).preimage (continuous_const_smul g⁻¹)
    · rcases i with _ | g
      · exact hf.cont.congr a1
      · refine (((continuous_const_smul g).comp_continuousOn (F3.cont.comp (continuous_const_smul g⁻¹).continuousOn fun x hx => hx))).congr fun x hx => ?_
        have := a2 g (g⁻¹ • x) hx
        rw [smul_inv_smul] at this; exact this
  · intro g x hx
    rcases (hup' x).1 hx with h | ⟨k, y, hy, rfl⟩
    · have : g • x ∈ XP P X := by change P _; rw [stab_smul]; exact hcj g _ h
      rw [a1 _ this, a1 _ h, hf.eqv g x h]
    · rw [← mul_smul, a2 _ y hy, a2 _ y hy, mul_smul]
  · rintro K (hK | ⟨g, rfl⟩)
    · exact (hf.he K hK).congr fun x hx => a1 x (hup _ _ (mem_Fx.1 hx) hK)
    · have h1 : HE f' (Fx H X) (Fx H Y) := F3.congr fun x hx => by have := a2 1 x hx; rwa [one_smul, one_smul] at this
      exact he_conj g h1 fun x hx => by
        have := a2 1 x hx
        rw [one_smul, one_smul] at this
        rw [a2 g x hx, this]

/-- **The construction.** If each stage can be passed, there is an equivariant map that is a homotopy equivalence on each fixed set. -/
theorem build [Nonempty Y] (hst : ∀ H : Subgroup G, StOK X Y H) : ∃ f : C(X, Y), Eqv G f ∧ ∀ H : Subgroup G, HE f (Fx H X) (Fx H Y) := by
  classical
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  have key : ∀ (m : ℕ) (P : Subgroup G → Prop), (∀ H K, H ≤ K → P H → P K) → (∀ (g : G) H, P H → P (H.map (MulAut.conj g).toMonoidHom)) → {K | ¬ P K}.ncard = m →
      (∃ f : X → Y, Inv P f) → ∃ f : X → Y, Inv (fun _ : Subgroup G => True) f := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro P hup hcj hm hf
      by_cases hne : ∃ K, ¬ P K
      · obtain ⟨H, hH⟩ := (Set.toFinite {K | ¬ P K}).exists_maximal hne
        obtain ⟨f, hf⟩ := hf
        have hJ : ∀ J, H < J → P J := fun J h => by
          by_contra hn
          exact absurd (hH.2 hn h.le) (not_le_of_gt h)
        obtain ⟨f', hf'⟩ := hf.step hup hcj hH.1 hJ (hst H)
        refine ih _ ?_ (fun K => P K ∨ ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom) ?_ ?_ rfl ⟨f', hf'⟩
        · rw [← hm]
          refine Set.ncard_lt_ncard ⟨fun K hK h => hK (Or.inl h), fun h => ?_⟩ (Set.toFinite _)
          refine h hH.1 (Or.inr ⟨1, ?_⟩)
          ext x; simp
        · rintro K L hKL (h | ⟨g, rfl⟩)
          · exact Or.inl (hup _ _ hKL h)
          · rcases eq_or_lt_of_le hKL with h | h
            · exact Or.inr ⟨g, h.symm⟩
            · left
              have h1 : H < L.map (MulAut.conj g⁻¹).toMonoidHom := by
                have hi : ∀ K : Subgroup G, (K.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = K := by
                  intro K; rw [Subgroup.map_map]
                  convert Subgroup.map_id K using 2
                  ext x; simp [mul_assoc]
                have := (Subgroup.map_lt_map_iff_of_injective (f := (MulAut.conj g⁻¹).toMonoidHom) (MulAut.conj g⁻¹).injective).2 h
                rwa [hi] at this
              have h2 := hcj g _ (hJ _ h1)
              rw [Subgroup.map_map] at h2
              convert h2 using 1
              convert (Subgroup.map_id L).symm using 2
              ext x; simp [mul_assoc]
        · rintro g K (h | ⟨k, rfl⟩)
          · exact Or.inl (hcj g K h)
          · refine Or.inr ⟨g * k, ?_⟩
            rw [Subgroup.map_map]; congr 1; ext x; simp [mul_assoc]
      · push Not at hne
        obtain ⟨f, hf⟩ := hf
        exact ⟨f, hf.cont.mono fun x _ => hne _, fun g x _ => hf.eqv g x (hne _), fun H _ => hf.he H (hne H)⟩
  obtain ⟨f, hf⟩ := key _ (fun _ => False) (fun _ _ _ h => h) (fun _ _ h => h) rfl ⟨fun _ => y0, ⟨by
    have : XP (G := G) (fun _ => False) X = ∅ := by ext x; simp [XP]
    rw [this]; exact continuousOn_empty _, fun _ _ h => h.elim, fun _ h => h.elim⟩⟩
  have h1 : XP (G := G) (fun _ => True) X = univ := by ext x; simp [XP]
  exact ⟨⟨f, continuousOn_univ.1 (h1 ▸ hf.cont)⟩, fun g x => hf.eqv g x trivial, fun H => hf.he H trivial⟩

end build

section concl

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)]

/-- **From the stages to the `G`-homotopy equivalence.** -/
theorem gequiv_of_stages (cX : NCW G X) (cY : NCW G Y) (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n)) (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) [Nonempty Y]
    (hst : ∀ H : Subgroup G, StOK X Y H) : GEquiv G X Y := by
  obtain ⟨f, h1, h2⟩ := build hst
  obtain ⟨f', h3, h4, h5⟩ := gWhitehead cX cY M dX dY f h1 fun H => by
    obtain ⟨e, he⟩ := h2 H
    have : fxm f h1 H = e.toFun := ContinuousMap.ext fun x => Subtype.ext (he x).symm
    rw [this]
    exact e.isWeakHomotopyEquivalence
  exact ⟨f, f', h1, h3, h4, h5⟩

end concl

end N3REC

end

end PartRC

section PartRD

set_option linter.unusedSectionVars false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT

section five

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B C : Set X} {A' B' C' : Set Y}

/-- the map in homology for all degrees is bijective -/
def Bj {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (f : X → Y) : Prop :=
  ∃ (hc : ContinuousOn f B) (hB : MapsTo f B B') (hA : MapsTo f A A'), ∀ k, Bijective (hm k h h' f hc hB hA)

theorem tri_tot (h : A ⊆ B) (h' : B ⊆ C) (g : A' ⊆ B') (g' : B' ⊆ C') (f : X → Y) (h1 : Bj h g f) (h2 : Bj h' g' f) : Bj (h.trans h') (g.trans g') f := by
  obtain ⟨c1, b1, a1, k1⟩ := h1
  obtain ⟨c2, b2, a2, k2⟩ := h2
  refine ⟨c2, b2, a1, fun k => ?_⟩
  have e1 : ∀ (k) (z : Hp (k + 1) h'), bd k g g' (hm (k + 1) h' g' f c2 b2 a2 z) = hm k h g f c1 b1 a1 (bd k h h' z) := fun k z => (hm_bd k h h' g g' f c2 b2 a2 a1 z).symm
  have e2 : ∀ (k) (z : Hp k h), ic k g (g.trans g') g' subset_rfl (hm k h g f c1 b1 a1 z) = hm k (h.trans h') (g.trans g') f c2 b2 a1 (ic k h (h.trans h') h' subset_rfl z) := fun k z =>
    (ic_hm k f c1 b1 a1 g' subset_rfl z).trans (hm_ic k h' subset_rfl f c2 b2 a1 z).symm
  have e3 : ∀ (k) (z : Hp k (h.trans h')), ic k (g.trans g') g' subset_rfl g (hm k (h.trans h') (g.trans g') f c2 b2 a1 z) = hm k h' g' f c2 b2 a2 (ic k (h.trans h') h' subset_rfl h z) := fun k z =>
    (ic_hm k f c2 b2 a1 subset_rfl g z).trans (hm_ic k subset_rfl h f c2 b2 a2 z).symm
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have q1 := e3 k z
    rw [hz, map_zero] at q1
    have q2 := (injective_iff_map_eq_zero _).1 (k2 k).1 _ q1.symm
    obtain ⟨w, rfl⟩ := (ex_tot k h h' z).1 q2
    rw [← e2] at hz
    obtain ⟨v, hv⟩ := (ex_in k g g' _).1 hz
    obtain ⟨v', rfl⟩ := (k2 (k + 1)).2 v
    rw [e1] at hv
    rw [← (k1 k).1 hv]
    exact (ex_in k h h' _).2 ⟨v', rfl⟩
  · intro y
    obtain ⟨w, hw⟩ := (k2 k).2 (ic k (g.trans g') g' subset_rfl g y)
    have : ∃ z, ic k (h.trans h') h' subset_rfl h z = w := by
      cases k with
      | zero => exact out_zero h h' w
      | succ k =>
        refine (ex_out k h h' w).1 ?_
        refine (injective_iff_map_eq_zero _).1 (k1 k).1 _ ?_
        rw [← e1, hw]
        exact (ex_out k g g' _).2 ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := this
    have q : ic k (g.trans g') g' subset_rfl g (y - hm k (h.trans h') (g.trans g') f c2 b2 a1 z) = 0 := by rw [map_sub, e3, hw, sub_self]
    obtain ⟨v, hv⟩ := (ex_tot k g g' _).1 q
    obtain ⟨v', rfl⟩ := (k1 k).2 v
    refine ⟨ic k h (h.trans h') h' subset_rfl v' + z, ?_⟩
    rw [map_add, ← e2, hv]; abel

theorem tri_out (h : A ⊆ B) (h' : B ⊆ C) (g : A' ⊆ B') (g' : B' ⊆ C') (f : X → Y) (h1 : Bj h g f) (h2 : Bj (h.trans h') (g.trans g') f) : Bj h' g' f := by
  obtain ⟨c1, b1, a1, k1⟩ := h1
  obtain ⟨c2, b2, a2, k2⟩ := h2
  refine ⟨c2, b2, b1, fun k => ?_⟩
  have e1 : ∀ (k) (z : Hp (k + 1) h'), bd k g g' (hm (k + 1) h' g' f c2 b2 b1 z) = hm k h g f c1 b1 a1 (bd k h h' z) := fun k z => (hm_bd k h h' g g' f c2 b2 b1 a1 z).symm
  have e2 : ∀ (k) (z : Hp k h), ic k g (g.trans g') g' subset_rfl (hm k h g f c1 b1 a1 z) = hm k (h.trans h') (g.trans g') f c2 b2 a1 (ic k h (h.trans h') h' subset_rfl z) := fun k z =>
    (ic_hm k f c1 b1 a1 g' subset_rfl z).trans (hm_ic k h' subset_rfl f c2 b2 a1 z).symm
  have e3 : ∀ (k) (z : Hp k (h.trans h')), ic k (g.trans g') g' subset_rfl g (hm k (h.trans h') (g.trans g') f c2 b2 a1 z) = hm k h' g' f c2 b2 b1 (ic k (h.trans h') h' subset_rfl h z) := fun k z =>
    (ic_hm k f c2 b2 a1 subset_rfl g z).trans (hm_ic k subset_rfl h f c2 b2 b1 z).symm
  have lift : ∀ z : Hp k h', (∀ k' (e : k = k' + 1), bd k' h h' (e ▸ z) = 0) → ∃ w, ic k (h.trans h') h' subset_rfl h w = z := by
    intro z hz
    cases k with
    | zero => exact out_zero h h' z
    | succ k => exact (ex_out k h h' z).1 (hz k rfl)
  have lift' : ∀ z : Hp k g', (∀ k' (e : k = k' + 1), bd k' g g' (e ▸ z) = 0) → ∃ w, ic k (g.trans g') g' subset_rfl g w = z := by
    intro z hz
    cases k with
    | zero => exact out_zero g g' z
    | succ k => exact (ex_out k g g' z).1 (hz k rfl)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := lift z (by
      rintro k' rfl
      refine (injective_iff_map_eq_zero _).1 (k1 k').1 _ ?_
      rw [← e1, hz, map_zero])
    rw [← e3] at hz
    obtain ⟨v, hv⟩ := (ex_tot k g g' _).1 hz
    obtain ⟨v', rfl⟩ := (k1 k).2 v
    rw [e2] at hv
    rw [← (k2 k).1 hv]
    exact (ex_tot k h h' _).2 ⟨v', rfl⟩
  · intro y
    have : ∃ w : Hp k h', ∀ k' (e : k = k' + 1), bd k' g g' (e ▸ (y - hm k h' g' f c2 b2 b1 w)) = 0 := by
      cases k with
      | zero => exact ⟨0, fun k' e => absurd e (by omega)⟩
      | succ k =>
        obtain ⟨v, hv⟩ := (k1 k).2 (bd k g g' y)
        have : ic k h (h.trans h') h' subset_rfl v = 0 := by
          refine (injective_iff_map_eq_zero _).1 (k2 k).1 _ ?_
          rw [← e2, hv]
          exact (ex_in k g g' _).2 ⟨y, rfl⟩
        obtain ⟨w, rfl⟩ := (ex_in k h h' _).1 this
        refine ⟨w, fun k' e => ?_⟩
        obtain rfl : k = k' := by omega
        change bd k g g' (y - _) = 0
        rw [map_sub, e1, hv, sub_self]
    obtain ⟨w, hw⟩ := this
    obtain ⟨v, hv⟩ := lift' _ hw
    obtain ⟨v', rfl⟩ := (k2 k).2 v
    refine ⟨ic k (h.trans h') h' subset_rfl h v' + w, ?_⟩
    rw [map_add, ← e3, hv]; abel

end five

section exc

variable {X : Type} [TopologicalSpace X] [T2Space X] {C D C' D' : Set X}

theorem sk_cases' {C D : Set X} [RelCWComplex C D] (n : ℕ) (x : X) (hx : x ∈ Sk C (n + 1)) : x ∈ Sk C n ∨ ∃ (j : cell C n) (y : Fin n → ℝ), y ∈ closedBall (0 : Fin n → ℝ) 1 ∧ map n j y = x := by
  have : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) = (skeletonLT C (n : ℕ∞) : Set X) ∪ ⋃ j : cell C n, closedCell n j := by
    rw [Nat.cast_succ]; exact (skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ n).symm
  change x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) at hx
  rw [this] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact Or.inr ⟨j, y, hy, rfl⟩

theorem sk0 {C D : Set X} [RelCWComplex C D] : Sk C 0 = D := by
  change ((skeletonLT C ((0 : ℕ) : ℕ∞) : Set X)) = D
  rw [Nat.cast_zero]; exact skeletonLT_zero_eq_base

/-- **Excision for relative CW complexes**: an inclusion that is a bijection on the relative cells is an isomorphism in relative homology. -/
theorem cw_exc [RelCWComplex C D] [RelCWComplex C' D'] (hD : D ⊆ D') (σ : ∀ n, cell C n → cell C' n) (hσ : ∀ n, Bijective (σ n)) (hm' : ∀ n j y, map (C := C') n (σ n j) y = map (C := C) n j y)
    (M : ℕ) (hM : C ⊆ Sk C M) (hM' : C' ⊆ Sk C' M) : Bj (base_subset_complex : D ⊆ C) (base_subset_complex : D' ⊆ C') (id : X → X) := by
  have hsk : ∀ n, Sk C n ⊆ Sk C' n := by
    intro n
    induction n with
    | zero => rw [sk0, sk0]; exact hD
    | succ n ih =>
      intro x hx
      obtain hx | ⟨j, y, hy, rfl⟩ := sk_cases' n x hx
      · exact sk_succ C' n (ih hx)
      · rw [← hm']; exact cell_ball n _ hy
  have hcell : ∀ n, Bj (sk_succ C n) (sk_succ C' n) (id : X → X) := by
    intro n
    refine ⟨continuousOn_id, hsk (n + 1), hsk n, fun k => ?_⟩
    by_cases hk : k = n
    · subst hk
      have e : ∀ j, hm k (sk_succ C k) (sk_succ C' k) id continuousOn_id (hsk (k + 1)) (hsk k) (cl k j) = cl k (σ k j) := fun j =>
        hm_comp k (h := hsb k) (h' := sk_succ C k) (h'' := sk_succ C' k) (map k j) (continuousOn k j) (cell_ball k j) (cell_sph k j) id continuousOn_id (hsk (k + 1)) (hsk k)
          (map k (σ k j)) (continuousOn k _) (cell_ball k _) (cell_sph k _) (fun y _ => hm' k j y) (u k)
      let τ := (Equiv.ofBijective _ (hσ k)).symm
      obtain ⟨ψ, hψ⟩ := cell_lift (C := C') k (fun j => cl (C := C) k (τ j))
      have h1 : ψ.comp (hm k (sk_succ C k) (sk_succ C' k) id continuousOn_id (hsk (k + 1)) (hsk k)) = AddMonoidHom.id _ := cell_hom_ext k _ _ fun j => by
        change ψ (hm k _ _ _ _ _ _ _) = _
        rw [e, hψ, show τ (σ k j) = j from (Equiv.ofBijective _ (hσ k)).symm_apply_apply j]; rfl
      have h2 : (hm k (sk_succ C k) (sk_succ C' k) id continuousOn_id (hsk (k + 1)) (hsk k)).comp ψ = AddMonoidHom.id _ := cell_hom_ext k _ _ fun j => by
        change hm k _ _ _ _ _ _ (ψ _) = _
        rw [hψ, e, show σ k (τ j) = j from (Equiv.ofBijective _ (hσ k)).apply_symm_apply j]; rfl
      exact ⟨LeftInverse.injective (g := ψ) fun x => DFunLike.congr_fun h1 x, RightInverse.surjective (g := ψ) fun x => DFunLike.congr_fun h2 x⟩
    · exact hm_bij_of_zero _ (rel_zero n k hk) (rel_zero n k hk)
  have key : ∀ n, Bj (skm (C := C) (Nat.zero_le n)) (skm (C := C') (Nat.zero_le n)) (id : X → X) := by
    intro n
    induction n with
    | zero => exact ⟨continuousOn_id, hsk 0, hsk 0, fun k => hm_bij_of_zero _ (refl_zero k _) (refl_zero k _)⟩
    | succ n ih => exact tri_tot _ _ _ _ _ ih (hcell n)
  have e1 : Sk C M = C := (skc M).antisymm hM
  have e2 : Sk C' M = C' := (skc M).antisymm hM'
  have : ∀ {A B A' B' : Set X} (_ : A = D) (_ : B = C) (_ : A' = D') (_ : B' = C') (h : A ⊆ B) (h' : A' ⊆ B'), Bj h h' (id : X → X) → Bj (base_subset_complex : D ⊆ C) (base_subset_complex : D' ⊆ C') (id : X → X) := by
    intro A B A' B' q1 q2 q3 q4 h h' H
    have : ∀ {A B A' B' : Set X} (_ : A = D) (_ : B = C) (_ : A' = D') (_ : B' = C') (h : A ⊆ B) (h' : A' ⊆ B') (g : D ⊆ C) (g' : D' ⊆ C'), Bj h h' (id : X → X) → Bj g g' (id : X → X) := by
      intro A B A' B' q1 q2 q3 q4 h h' g g' H
      subst q1; subst q2; subst q3; subst q4; exact H
    exact this q1 q2 q3 q4 h h' _ _ H
  exact this sk0 e1 sk0 e2 _ _ (key M)

end exc

section fam

variable {G : Type} [Group G] [Finite G] {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] (c : NCW G X)

/-- the stabilizer of a cell -/
def cst {n : ℕ} (e : cell (univ : Set X) n) : Subgroup G := c.eca.st n e

theorem mem_cst {n : ℕ} {e : cell (univ : Set X) n} {g : G} : g ∈ cst c e ↔ (c.act n).smul g e = e := Iff.rfl

theorem stab_cell {n : ℕ} (e : cell (univ : Set X) n) {y : Fin n → ℝ} (hy : y ∈ ball (0 : Fin n → ℝ) 1) : MulAction.stabilizer G (map n e y) = cst c e := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_cst]
  constructor
  · intro h
    rw [← c.map_act n g e y (ball_subset_closedBall hy)] at h
    by_contra hne
    have := disjoint_openCell_of_ne (C := (univ : Set X)) (n := n) (m := n) (i := (c.act n).smul g e) (j := e) (by
      intro h2
      rw [Sigma.mk.injEq] at h2
      exact hne (eq_of_heq h2.2))
    exact Set.disjoint_left.1 this ⟨y, hy, h⟩ ⟨y, hy, rfl⟩
  · intro h
    rw [← c.map_act n g e y (ball_subset_closedBall hy), h]

/-- the subcomplex of the points whose stabilizer is in an upward closed family -/
def fP (P : Subgroup G → Prop) (hP : ∀ H K, H ≤ K → P H → P K) : Subcomplex (univ : Set X) where
  carrier := XP P X
  I n := {e | P (cst c e)}
  closed' := by
    have : XP P X = ⋃ K ∈ {K : Subgroup G | P K}, Fx K X := by
      ext x
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, h, mem_Fx.2 le_rfl⟩, fun ⟨K, h1, h2⟩ => hP _ _ (mem_Fx.1 h2) h1⟩
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun K _ => Fx_closed K
  union' := by
    rw [empty_union]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, ⟨e, he⟩, y, hy, rfl⟩
      change P _
      rw [stab_cell c e hy]; exact he
    · intro hx
      have h1 : x ∈ (univ : Set X) := mem_univ x
      rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] at h1
      obtain ⟨n, h2⟩ := mem_iUnion.1 h1
      obtain ⟨e, y, hy, rfl⟩ := mem_iUnion.1 h2
      refine ⟨n, ⟨e, ?_⟩, y, hy, rfl⟩
      have : P _ := hx
      rwa [stab_cell c e hy] at this

theorem fP_le {P Q : Subgroup G → Prop} (hP) (hQ) (h : ∀ K, P K → Q K) : fP c P hP ≤ fP c Q hQ := fun x (hx : P _) => h _ hx

include c in
theorem fam_exc (P Q : Subgroup G → Prop) (hP : ∀ H K, H ≤ K → P H → P K) (hQ : ∀ H K, H ≤ K → Q H → Q K) (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n))
    (h1 : XP (fun K => P K ∧ Q K) X ⊆ XP P X) (h2 : XP Q X ⊆ XP (fun K => P K ∨ Q K) X) : Bj h1 h2 (id : X → X) := by
  have hPQ : ∀ H K : Subgroup G, H ≤ K → (P H ∧ Q H) → (P K ∧ Q K) := fun H K h h' => ⟨hP H K h h'.1, hQ H K h h'.2⟩
  have hPQ' : ∀ H K : Subgroup G, H ≤ K → (P H ∨ Q H) → (P K ∨ Q K) := fun H K h h' => h'.imp (hP H K h) (hQ H K h)
  let E1 := Subcomplex.ofLE (fP_le c hPQ hP fun K h => h.1)
  let E2 := Subcomplex.ofLE (fP_le c hQ hPQ' fun K h => Or.inr h)
  let i1 : RelCWComplex (fP c P hP : Set X) (E1 : Set X) := E1.relCWComplex
  let i2 : RelCWComplex (fP c _ hPQ' : Set X) (E2 : Set X) := E2.relCWComplex
  have z1 : ∀ n ≥ M, IsEmpty (@cell X _ (fP c P hP : Set X) (E1 : Set X) i1 n) := fun n hn => ⟨fun e => (dX n hn).false e.1.1⟩
  have z2 : ∀ n ≥ M, IsEmpty (@cell X _ (fP c _ hPQ' : Set X) (E2 : Set X) i2 n) := fun n hn => ⟨fun e => (dX n hn).false e.1.1⟩
  have := @cw_exc X _ _ (fP c P hP : Set X) (E1 : Set X) (fP c _ hPQ' : Set X) (E2 : Set X) i1 i2 (fun x (hx : P _ ∧ Q _) => (hx.2 : Q _))
    (fun n e => ⟨⟨e.1.1, Or.inl e.1.2⟩, fun h => e.2 ⟨e.1.2, h⟩⟩) (fun n => ⟨fun e e' h => Subtype.ext (Subtype.ext (congrArg (fun t => t.1.1) h)), fun e =>
      ⟨⟨⟨e.1.1, e.1.2.resolve_right fun h => e.2 h⟩, fun h => e.2 h.2⟩, rfl⟩⟩) (fun n j y => rfl) M (@sub_skel X _ _ _ _ i1 M z1) (@sub_skel X _ _ _ _ i2 M z2)
  exact this

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c' : NCW G Y)

include c c' in
/-- Mayer-Vietoris for two families -/
theorem fam_mv (P Q : Subgroup G → Prop) (hP : ∀ H K, H ≤ K → P H → P K) (hQ : ∀ H K, H ≤ K → Q H → Q K) (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n))
    (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) (f : X → Y) (h1 : Bj (empty_subset (XP P X)) (empty_subset (XP P Y)) f) (h2 : Bj (empty_subset (XP Q X)) (empty_subset (XP Q Y)) f)
    (h3 : Bj (empty_subset (XP (fun K => P K ∧ Q K) X)) (empty_subset (XP (fun K => P K ∧ Q K) Y)) f) (hc : ContinuousOn f (XP (fun K => P K ∨ Q K) X)) :
    Bj (empty_subset (XP (fun K => P K ∨ Q K) X)) (empty_subset (XP (fun K => P K ∨ Q K) Y)) f := by
  have i1 : XP (fun K => P K ∧ Q K) X ⊆ XP P X := fun x hx => hx.1
  have i2 : XP Q X ⊆ XP (fun K => P K ∨ Q K) X := fun x hx => Or.inr hx
  have j1 : XP (fun K => P K ∧ Q K) Y ⊆ XP P Y := fun x hx => hx.1
  have j2 : XP Q Y ⊆ XP (fun K => P K ∨ Q K) Y := fun x hx => Or.inr hx
  obtain ⟨_x0, x1, x2, x3⟩ := fam_exc c P Q hP hQ M dX i1 i2
  obtain ⟨_y0, y1, y2, y3⟩ := fam_exc c' P Q hP hQ M dY j1 j2
  obtain ⟨r0, r1, r2, r3⟩ := tri_out (empty_subset _) i1 (empty_subset _) j1 f h3 h1
  have m1 := h1.choose_spec.choose
  have m2 := h2.choose_spec.choose
  have hB : MapsTo f (XP (fun K => P K ∨ Q K) X) (XP (fun K => P K ∨ Q K) Y) := fun x hx => hx.elim (fun h => Or.inl (m1 h)) fun h => Or.inr (m2 h)
  refine tri_tot (empty_subset _) i2 (empty_subset _) j2 f h2 ⟨hc, hB, m2, fun k => ?_⟩
  have e : (hm k i2 j2 f hc hB m2) ∘ (hm k i1 i2 id continuousOn_id x1 x2) = (hm k j1 j2 id continuousOn_id y1 y2) ∘ (hm k i1 j1 f r0 r1 r2) := by
    funext z
    exact (hm_comp k id continuousOn_id x1 x2 f hc hB m2 f r0 (fun x hx => hB (x1 hx)) (fun x hx => m2 (x2 hx)) (fun _ _ => rfl) z).trans
      (hm_comp k f r0 r1 r2 id continuousOn_id y1 y2 f r0 (fun x hx => hB (x1 hx)) (fun x hx => m2 (x2 hx)) (fun _ _ => rfl) z).symm
  have : Bijective ((hm k i2 j2 f hc hB m2) ∘ (hm k i1 i2 id continuousOn_id x1 x2)) := by rw [e]; exact (y3 k).comp (r3 k)
  exact ((x3 k).of_comp_iff _).1 this

include c c' in
/-- **The union of the fixed sets of the larger subgroups**: a map that is a homotopy equivalence on each of these fixed sets is an isomorphism in the homology of the union. -/
theorem sg_homology (H : Subgroup G) (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n)) (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) (f : X → Y)
    (hc : ContinuousOn f (Sg H X)) (hf : ∀ J, H < J → HE f (Fx J X) (Fx J Y)) : Bj (empty_subset (Sg H X)) (empty_subset (Sg H Y)) f := by
  classical
  have key : ∀ (m : ℕ) (s : Finset (Subgroup G)), s.card = m → (∀ J ∈ s, H < J) → Bj (empty_subset (XP (fun K => ∃ J ∈ s, J ≤ K) X)) (empty_subset (XP (fun K => ∃ J ∈ s, J ≤ K) Y)) f := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hs hJ
      have hcs : ContinuousOn f (XP (fun K => ∃ J ∈ s, J ≤ K) X) := hc.mono fun x ⟨J, h1, h2⟩ => lt_of_lt_of_le (hJ J h1) h2
      rcases s.eq_empty_or_nonempty with rfl | ⟨J0, h0⟩
      · have e1 : ∀ (Z : Type) [MulAction G Z], XP (fun K : Subgroup G => ∃ J ∈ (∅ : Finset (Subgroup G)), J ≤ K) Z = ∅ := fun Z _ => by ext x; simp [XP]
        have : ∀ {A : Set X} {B : Set Y} (_ : A = ∅) (_ : B = ∅), Bj (empty_subset A) (empty_subset B) f := by
          rintro A B rfl rfl
          exact ⟨continuousOn_empty _, mapsTo_empty _ _, mapsTo_empty _ _, fun k => hm_bij_of_zero _ (refl_zero k _) (refl_zero k _)⟩
        exact this (e1 X) (e1 Y)
      · let s' := s.erase J0
        have hc' : s'.card < m := by rw [← hs]; exact Finset.card_erase_lt_of_mem h0
        have a1 : (fun K => ∃ J ∈ s, J ≤ K) = fun K => J0 ≤ K ∨ ∃ J ∈ s', J ≤ K := by
          funext K
          refine propext ⟨fun ⟨J, h1, h2⟩ => ?_, fun h => ?_⟩
          · by_cases h : J = J0
            · exact Or.inl (h ▸ h2)
            · exact Or.inr ⟨J, Finset.mem_erase.2 ⟨h, h1⟩, h2⟩
          · rcases h with h | ⟨J, h1, h2⟩
            · exact ⟨J0, h0, h⟩
            · exact ⟨J, Finset.mem_of_mem_erase h1, h2⟩
        have a2 : (fun K => J0 ≤ K ∧ ∃ J ∈ s', J ≤ K) = fun K => ∃ J ∈ s'.image (fun J => J0 ⊔ J), J ≤ K := by
          funext K
          refine propext ⟨fun ⟨h, J, h1, h2⟩ => ⟨J0 ⊔ J, Finset.mem_image_of_mem _ h1, sup_le h h2⟩, fun ⟨J, h1, h2⟩ => ?_⟩
          obtain ⟨L, h3, rfl⟩ := Finset.mem_image.1 h1
          exact ⟨le_sup_left.trans h2, L, h3, le_sup_right.trans h2⟩
        have b1 : Bj (empty_subset (XP (fun K => J0 ≤ K) X)) (empty_subset (XP (fun K => J0 ≤ K) Y)) f := by
          have h := hf J0 (hJ J0 h0)
          exact ⟨h.cont, h.maps, mapsTo_empty _ _, fun k => h.homology k _ _⟩
        have b2 := ih _ hc' s' rfl fun J h => hJ J (Finset.mem_of_mem_erase h)
        have b3 := ih _ (lt_of_le_of_lt Finset.card_image_le hc') (s'.image (fun J => J0 ⊔ J)) rfl fun J h => by
          obtain ⟨L, h3, rfl⟩ := Finset.mem_image.1 h
          exact lt_of_lt_of_le (hJ J0 h0) le_sup_left
        rw [← a2] at b3
        have := fam_mv c c' (fun K => J0 ≤ K) (fun K => ∃ J ∈ s', J ≤ K) (fun _ _ h h' => h'.trans h) (fun _ _ h ⟨J, h1, h2⟩ => ⟨J, h1, h2.trans h⟩) M dX dY f b1 b2 b3 (by rw [← a1]; exact hcs)
        rw [← a1] at this; exact this
  have := Fintype.ofFinite (Subgroup G)
  have h1 := key _ (Finset.univ.filter fun J => H < J) rfl fun J h => (Finset.mem_filter.1 h).2
  have a : (fun K => ∃ J ∈ Finset.univ.filter (fun J => H < J), J ≤ K) = fun K => H < K := by
    funext K
    refine propext ⟨fun ⟨J, h1, h2⟩ => lt_of_lt_of_le (Finset.mem_filter.1 h1).2 h2, fun h => ⟨K, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, le_rfl⟩⟩
  rw [a] at h1; exact h1

end fam

end N3REC

end

end PartRD

section PartRE

set_option linter.unusedSectionVars false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT N3CANC

section sub

variable {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- the characteristic map of a cell of `C` as a map to the subspace `C` -/
def sbMap (n : ℕ) (i : cell C n) : PartialEquiv (Fin n → ℝ) C where
  toFun x := let _ := Classical.propDecidable
    if hx : map n i x ∈ C then ⟨map n i x, hx⟩ else ⟨map n i 0, openCell_subset_complex n i (map_zero_mem_openCell n i)⟩
  invFun y := (map n i).symm (y : X)
  source := ball 0 1
  target := Subtype.val ⁻¹' (map n i).target
  map_source' x hx := by
    have := openCell_subset_complex n i ⟨x, hx, rfl⟩
    split_ifs; exact (map n i).map_source (by rwa [source_eq])
  map_target' _ hy := by simpa [source_eq] using (map n i).map_target hy
  left_inv' x hx := by
    have := openCell_subset_complex n i ⟨x, hx, rfl⟩
    split_ifs; exact (map n i).left_inv (by rwa [source_eq])
  right_inv' y hy := by
    have hmap := (map n i).right_inv hy
    apply Subtype.ext; split_ifs with h; exacts [hmap, (h (hmap.symm ▸ y.property)).elim]

theorem sb_coe {n : ℕ} {i : cell C n} {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) : (sbMap C n i x : X) = map n i x := by
  have := closedCell_subset_complex n i ⟨x, hx, rfl⟩; dsimp only [sbMap]; split_ifs; rfl

theorem sb_image {n : ℕ} {i : cell C n} {S : Set (Fin n → ℝ)} (hS : S ⊆ closedBall 0 1) : sbMap C n i '' S = Subtype.val ⁻¹' (map n i '' S) := by
  ext y; exact ⟨fun ⟨x, hxS, hxy⟩ ↦ ⟨x, hxS, hxy ▸ (sb_coe C (hS hxS)).symm⟩, fun ⟨x, hxS, hxy⟩ ↦ ⟨x, hxS, Subtype.ext ((sb_coe C (hS hxS)).trans hxy)⟩⟩

/-- the CW structure of `C` on the subspace `C` (after PaperLib, `CWComplex.univOfSubtype`) -/
@[instance_reducible]
def sbCW : CWComplex (univ : Set C) where
  cell := cell C
  map := sbMap C
  source_eq _ _ := rfl
  continuousOn n i := IsInducing.subtypeVal.continuousOn_iff.2 ((continuousOn n i).congr fun _ hx ↦ sb_coe C hx)
  continuousOn_symm n i := (continuousOn_symm n i).comp continuous_subtype_val.continuousOn fun _ hy ↦ hy
  pairwiseDisjoint' := fun ⟨n, i⟩ _ ⟨m, j⟩ _ hne ↦ by
    change Disjoint (sbMap C n i '' ball 0 1) (sbMap C m j '' ball 0 1)
    rw [sb_image C ball_subset_closedBall, sb_image C ball_subset_closedBall]
    exact (disjoint_openCell_of_ne (C := C) hne).preimage Subtype.val
  mapsTo' n i := by
    obtain ⟨J, hJ⟩ := CWComplex.mapsTo n i; refine ⟨J, fun x hx ↦ ?_⟩
    obtain ⟨m, hmn, j, hjJ, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hJ hx
    refine mem_iUnion₂.2 ⟨m, hmn, mem_iUnion₂.2 ⟨j, hjJ, ?_⟩⟩
    rw [sb_image C Subset.rfl]
    change (sbMap C n i x : X) ∈ closedCell (C := C) m j
    rw [sb_coe C (sphere_subset_closedBall hx)]; exact hxj
  closed' A _ hA := by
    have hce := (RelCWComplex.isClosed (C := C)).isClosedEmbedding_subtypeVal
    have hAcl : IsClosed (Subtype.val '' A) := (CWComplex.closed C (Subtype.val '' A) (Subtype.coe_image_subset C A)).2 fun n j ↦ by
      rw [show (Subtype.val '' A) ∩ closedCell (C := C) n j = Subtype.val '' (A ∩ sbMap C n j '' closedBall 0 1) by rw [sb_image C Subset.rfl, Set.image_inter_preimage, closedCell]]
      exact hce.isClosedMap _ (hA n j)
    rw [← preimage_image_eq A Subtype.coe_injective]; exact hAcl.preimage continuous_subtype_val
  union' := eq_univ_of_forall fun y ↦ by
    obtain ⟨n, j, x, hx, hxy⟩ := by simpa only [← CWComplex.union (C := C), mem_iUnion] using y.property
    exact mem_iUnion₂.2 ⟨n, j, x, hx, Subtype.ext ((sb_coe C hx).trans hxy)⟩

end sub

section quo

variable {G : Type} [Group G] (H : Subgroup G)

/-- the normalizer -/
abbrev Nm : Subgroup G := Subgroup.normalizer (H : Set G)

/-- the group `N(H)/H` -/
abbrev Nq : Type := Nm H ⧸ H.subgroupOf (Nm H)

/-- the action of the normalizer on the fixed points -/
@[reducible] def nAct (α : Type) [MulAction G α] : MulAction (Nm H) (Fx H α) where
  smul n x := ⟨n.1 • x.1, fun g hg => by
    have h := x.2 _ ((Subgroup.mem_normalizer_iff''.1 n.2 g).1 hg)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h; exact h⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul n m x := Subtype.ext (mul_smul n.1 m.1 x.1)

/-- the action of `N(H)/H` on the fixed points -/
@[reducible] def qAct (α : Type) [MulAction G α] : MulAction (Nq H) (Fx H α) :=
  letI := nAct H α
  MulAction.compHom (Fx H α) (QuotientGroup.lift (H.subgroupOf (Nm H)) (MulAction.toPermHom (Nm H) (Fx H α)) (fun n hn => Equiv.ext fun x => Subtype.ext (x.2 n.1 hn)))

instance (α : Type) [MulAction G α] : MulAction (Nq H) (Fx H α) := qAct H α

instance {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] : ContinuousConstSMul (Nq H) (Fx H X) := ⟨fun q => by
  induction q using QuotientGroup.induction_on with
  | _ n => exact Continuous.subtype_mk ((continuous_const_smul n.1).comp continuous_subtype_val) _⟩

end quo

section cwf

variable {G : Type} [Group G] [Finite G] {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] (c : NCW G X) (H : Subgroup G)

/-- the fixed set as a subcomplex -/
def fxS : Subcomplex (univ : Set X) := fP c (fun K => H ≤ K) fun _ _ h h' => h'.trans h

/-- the CW structure on the fixed set -/
@[reducible] def cwF : CWComplex (univ : Set (Fx H X)) := @sbCW X _ _ (Fx H X) (CWComplex.Subcomplex.instCWComplex (fxS c H))

/-- a cell of the fixed set as a cell of `X` -/
def upc {n : ℕ} (e : @cell _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n) : {e : cell (univ : Set X) n // H ≤ cst c e} := e

def dnc {n : ℕ} (e : cell (univ : Set X) n) (h : H ≤ cst c e) : @cell _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n := (⟨e, h⟩ : {e : cell (univ : Set X) n // H ≤ cst c e})

theorem upc_map {n : ℕ} (e : @cell _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n) {y : Fin n → ℝ} (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    ((@map _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n e y : Fx H X) : X) = map n (upc c H e).1 y :=
  @sb_coe X _ _ (Fx H X) (CWComplex.Subcomplex.instCWComplex (fxS c H)) n e y hy

/-- the fixed set as a complex with the action of `N(H)/H` -/
def ncwF : @NCW (Nq H) (Fx H X) _ _ _ (cwF c H) :=
  @NCW.mk (Nq H) (Fx H X) _ _ _ (cwF c H) (fun n => (@qAct G _ H (cell (univ : Set X) n) (c.act n) : MulAction (Nq H) (@Fx G _ H (cell (univ : Set X) n) (c.act n)))) (by
    intro n g e y hy
    induction g using QuotientGroup.induction_on with
    | _ g =>
      refine Subtype.ext ?_
      refine (upc_map c H _ hy).trans ?_
      refine (c.map_act n g.1 (upc c H e).1 y hy).trans ?_
      exact congrArg (fun t : X => g.1 • t) (upc_map c H e hy).symm)

theorem ncwF_act {n : ℕ} (g : Nm H) (e : @cell _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n) :
    (upc c H ((@NCW.act (Nq H) (Fx H X) _ _ _ (cwF c H) (ncwF c H) n).smul (QuotientGroup.mk g : Nq H) e)).1 = (c.act n).smul g.1 (upc c H e).1 := rfl

theorem finF [RelCWComplex.Finite (univ : Set X)] : @RelCWComplex.Finite _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) :=
  @RelCWComplex.Finite.mk _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H))
    (@FiniteDimensional.mk _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) (by
      filter_upwards [FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅)] with n hn
      exact ⟨fun e => hn.false (upc c H e).1⟩))
    (@FiniteType.mk _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) fun n => by
      have := FiniteType.finite_cell (C := (univ : Set X)) (D := ∅) n
      exact (inferInstance : _root_.Finite {e : cell (univ : Set X) n // H ≤ cst c e}))

/-- the singular part as a subcomplex of the fixed set -/
def sgS : @NCW.Sub (Nq H) (Fx H X) _ _ _ (cwF c H) (ncwF c H) :=
  @NCW.Sub.mk (Nq H) (Fx H X) _ _ _ (cwF c H) (ncwF c H)
    (@Subcomplex.mk _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) (Subtype.val ⁻¹' Sg H X) (fun n => {e | H < cst c (upc c H e).1})
      ((fP c (fun K => H < K) fun _ _ h h' => lt_of_lt_of_le h' h).closed.preimage continuous_subtype_val) (by
        rw [empty_union]
        ext x
        simp only [mem_iUnion]
        constructor
        · rintro ⟨n, ⟨e, he⟩, y, hy, rfl⟩
          change H < MulAction.stabilizer G _
          rw [upc_map c H e (ball_subset_closedBall hy), stab_cell c _ hy]; exact he
        · intro hx
          have h1 : x.1 ∈ (univ : Set X) := mem_univ _
          rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] at h1
          obtain ⟨n, h2⟩ := mem_iUnion.1 h1
          obtain ⟨e, y, hy, hxy⟩ := mem_iUnion.1 h2
          have h3 : H < MulAction.stabilizer G x.1 := hx
          rw [← hxy, stab_cell c e hy] at h3
          exact ⟨n, ⟨dnc c H e h3.le, h3⟩, y, hy, Subtype.ext ((upc_map c H _ (ball_subset_closedBall hy)).trans hxy)⟩))
    (by
      intro n g e he
      induction g using QuotientGroup.induction_on with
      | _ g =>
        change H < cst c (upc c H ((@NCW.act (Nq H) (Fx H X) _ _ _ (cwF c H) (ncwF c H) n).smul (QuotientGroup.mk g : Nq H) e)).1
        rw [ncwF_act]
        have h1 : ∀ k : G, k ∈ cst c ((c.act n).smul g.1 (upc c H e).1) ↔ g.1⁻¹ * k * g.1 ∈ cst c (upc c H e).1 := fun k => by
          let _ := c.act n
          change k • g.1 • (upc c H e).1 = g.1 • (upc c H e).1 ↔ (g.1⁻¹ * k * g.1) • (upc c H e).1 = (upc c H e).1
          rw [mul_smul, mul_smul, inv_smul_eq_iff]
        have he' : H < cst c (upc c H e).1 := he
        obtain ⟨k, hk, hkH⟩ := Set.exists_of_ssubset (SetLike.coe_ssubset_coe.2 he')
        refine lt_of_le_of_ne (fun k hk => (h1 k).2 (he'.le ((Subgroup.mem_normalizer_iff''.1 g.2 k).1 hk))) fun h => hkH ?_
        have h2 : g.1 * k * g.1⁻¹ ∈ H := h.ge ((h1 _).2 (by
          have : g.1⁻¹ * (g.1 * k * g.1⁻¹) * g.1 = k := by group
          rw [this]; exact hk))
        exact (Subgroup.mem_normalizer_iff.1 g.2 k).2 h2)

theorem sgS_free : @NCW.Sub.Free (Nq H) (Fx H X) _ _ _ (cwF c H) (ncwF c H) (sgS c H) := by
  intro n g e he h
  induction g using QuotientGroup.induction_on with
  | _ g =>
    have h1 : (c.act n).smul g.1 (upc c H e).1 = (upc c H e).1 := congrArg (fun t => (upc c H t).1) h
    have h2 : cst c (upc c H e).1 = H := by
      by_contra hne
      exact he (lt_of_le_of_ne (upc c H e).2 (Ne.symm hne))
    have h3 : g.1 ∈ cst c (upc c H e).1 := h1
    rw [h2] at h3
    exact (QuotientGroup.eq_one_iff g).2 h3

/-- the singular part inside the fixed set and inside `X` -/
def sgHomeo : (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) ≃ₜ Sg H X where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, Sg_sub x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end cwf

section stage

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c : NCW G X) (c' : NCW G Y) (H : Subgroup G)

theorem mk_norm {n : G} (h : n ∈ Subgroup.normalizer (H : Set G)) {x : X} (hx : x ∈ Fx H X) : n • x ∈ Fx H X := by
  have := Fx_smul n hx; rwa [norm_iff.1 h] at this

include c c' in
/-- a stage follows from the extension statement for the complexes `X^H`, `Y^H` with the action of `N(H)/H` -/
theorem stage_of (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n)) (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) [Nonempty Y]
    (h : ∀ g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))),
      (∀ (n : Nq H) (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))) (hx' : n • x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (g ⟨n • x, hx'⟩ : Fx H Y) = n • (g ⟨x, hx⟩ : Fx H Y)) →
      (∀ k, Bijective (g.singularHomologyMap ℤ k)) →
      ∃ f : C(Fx H X, Fx H Y), (∀ (n : Nq H) (x : Fx H X), f (n • x) = n • f x) ∧ (∀ x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), f x = g x) ∧ ∃ e : Fx H X ≃ₕ Fx H Y, e.toFun = f) :
    StOK X Y H := by
  classical
  intro f hc he hJ
  have hS := sg_homology c c' H M dX dY f hc hJ
  obtain ⟨_h0, hm1, _h1, hb⟩ := hS
  let g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))) :=
    ⟨fun x => ⟨⟨f x.1.1, Sg_sub (hm1 x.2)⟩, hm1 x.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact hc.comp_continuous (by fun_prop) fun x => x.2⟩
  obtain ⟨F, F1, F2, ⟨e, F3⟩⟩ := h g (by
    intro n x hx hx'
    induction n using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (he n.1 n.2 x.1 hx)) (fun k => (br_bij_iff k (sgHomeo H) (sgHomeo H) g f hc hm1 (fun z => rfl)).1 (hb k))
  let F' : X → Y := fun x => if h : x ∈ Fx H X then (F ⟨x, h⟩ : Y) else f x
  have hF' : ∀ x (h : x ∈ Fx H X), F' x = F ⟨x, h⟩ := fun x h => dite_eq_left h
  refine ⟨F', fun n hn x hx => ?_, fun x hx => ?_, e, fun x => ?_⟩
  · rw [hF' x hx, hF' _ (mk_norm H hn hx)]
    exact congrArg Subtype.val (F1 (QuotientGroup.mk ⟨n, hn⟩) ⟨x, hx⟩)
  · rw [hF' x (Sg_sub hx)]
    exact congrArg Subtype.val (F2 ⟨⟨x, Sg_sub hx⟩, hx⟩)
  · rw [hF' x x.2, ← F3]

end stage

end N3REC

end

end PartRE

section PartRF

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT CategoryTheory

open scoped unitInterval

/-- the points of `X` as the objects of the action groupoid -/
structure AG (N X : Type) where
  /-- the point -/
  pt : X

section cat

variable {N X : Type} [Group N] [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X]

/-- translation on paths -/
def tr (n : N) : FundamentalGroupoid X ⥤ FundamentalGroupoid X := FundamentalGroupoid.map ⟨fun x => n • x, continuous_const_smul n⟩

theorem tr_obj (n : N) (x : X) : (tr n).obj (FundamentalGroupoid.mk x) = FundamentalGroupoid.mk (n • x) := rfl

theorem tr_one : tr (X := X) (1 : N) = 𝟭 _ := by
  rw [← FundamentalGroupoid.map_id, tr]; congr 1; ext x; exact one_smul N x

theorem tr_mul (n m : N) : tr (X := X) (n * m) = tr m ⋙ tr n := by
  rw [tr, tr, tr, ← FundamentalGroupoid.map_comp]; congr 1; ext x; exact mul_smul n m x

/-- an arrow `a → b`: an element `n` and a class of paths from `a` to `n b` -/
structure AH (a b : AG N X) where
  /-- the label -/
  lab : N
  /-- the class of paths -/
  path : FundamentalGroupoid.mk a.pt ⟶ FundamentalGroupoid.mk (lab • b.pt)

theorem AH.ext' {a b : AG N X} (u v : AH a b) (h : u.lab = v.lab) (hp : u.path ≫ eqToHom (by rw [h]) = v.path) : u = v := by
  obtain ⟨l, p⟩ := u
  obtain ⟨l', p'⟩ := v
  dsimp only at h
  subst h
  simp only [eqToHom_refl, Category.comp_id] at hp
  subst hp; rfl

/-- composition -/
def AH.cp {a b c : AG N X} (u : AH a b) (v : AH b c) : AH a c :=
  ⟨u.lab * v.lab, u.path ≫ eqToHom (tr_obj _ _).symm ≫ (tr u.lab).map v.path ≫ eqToHom ((tr_obj _ _).trans (by rw [mul_smul]))⟩

def AH.on (a : AG N X) : AH a a := ⟨1, eqToHom (by rw [one_smul])⟩

theorem AH.idc {a b : AG N X} (u : AH a b) : AH.cp (AH.on a) u = u := by
  obtain ⟨l, p⟩ := u
  refine AH.ext' _ _ (one_mul _) ?_
  dsimp only [AH.cp, AH.on]
  rw [Functor.congr_hom (tr_one (N := N) (X := X)) p]
  dsimp only [Functor.id_obj, Functor.id_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem AH.cid {a b : AG N X} (u : AH a b) : AH.cp u (AH.on b) = u := by
  obtain ⟨l, p⟩ := u
  refine AH.ext' _ _ (mul_one _) ?_
  dsimp only [AH.cp, AH.on]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem AH.asc {a b c d : AG N X} (u : AH a b) (v : AH b c) (w : AH c d) : AH.cp (AH.cp u v) w = AH.cp u (AH.cp v w) := by
  obtain ⟨l, p⟩ := u
  obtain ⟨m, q⟩ := v
  obtain ⟨k, r⟩ := w
  refine AH.ext' _ _ (mul_assoc _ _ _) ?_
  dsimp only [AH.cp]
  rw [Functor.congr_hom (tr_mul (X := X) l m) r]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- the inverse arrow -/
def AH.iv {a b : AG N X} (u : AH a b) : AH b a := ⟨u.lab⁻¹, eqToHom (by rw [tr_obj, inv_smul_smul]) ≫ (tr u.lab⁻¹).map (inv u.path) ≫ eqToHom (tr_obj _ _)⟩

theorem AH.ivl {a b : AG N X} (u : AH a b) : AH.cp (AH.iv u) u = AH.on b := by
  obtain ⟨l, p⟩ := u
  refine AH.ext' _ _ (inv_mul_cancel l) ?_
  dsimp only [AH.cp, AH.on, AH.iv]
  have h : (tr l⁻¹).map (inv p) ≫ (tr l⁻¹).map p = 𝟙 _ := by rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, reassoc_of% h]

theorem AH.ivr {a b : AG N X} (u : AH a b) : AH.cp u (AH.iv u) = AH.on a := by
  obtain ⟨l, p⟩ := u
  refine AH.ext' _ _ (mul_inv_cancel l) ?_
  dsimp only [AH.cp, AH.on, AH.iv]
  have h := Functor.congr_hom ((tr_mul (X := X) l l⁻¹).symm.trans ((congrArg tr (mul_inv_cancel l)).trans tr_one)) (inv p)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, h, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.comp_id]

instance : Category (AG N X) where
  Hom := AH
  id := AH.on
  comp := AH.cp
  id_comp := AH.idc
  comp_id := AH.cid
  assoc := AH.asc

instance : Groupoid (AG N X) where
  inv := AH.iv
  inv_comp := AH.ivl
  comp_inv := AH.ivr

/-- the label of an arrow -/
def lb {a b : AG N X} (u : a ⟶ b) : N := AH.lab u

theorem lb_comp {a b c : AG N X} (u : a ⟶ b) (v : b ⟶ c) : lb (u ≫ v) = lb u * lb v := rfl

theorem lb_inv {a b : AG N X} (u : a ⟶ b) : lb (inv u) = (lb u)⁻¹ := by rw [← Groupoid.inv_eq_inv]; rfl

theorem lb_eq {a b : AG N X} (h : a = b) : lb (eqToHom h) = 1 := by subst h; rfl

/-- the arrow of a translation -/
def ta (n : N) (a b : X) (h : a = n • b) : (AG.mk a : AG N X) ⟶ AG.mk b := (⟨n, eqToHom (by rw [h])⟩ : AH _ _)

theorem lb_ta (n : N) (a b : X) (h : a = n • b) : lb (ta n a b h) = n := rfl

/-- the arrow of a class of paths -/
def pa {a b : X} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) : (AG.mk a : AG N X) ⟶ AG.mk b := (⟨1, p ≫ eqToHom (by rw [one_smul])⟩ : AH _ _)

theorem lb_pa {a b : X} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) : lb (pa (N := N) p) = 1 := rfl

/-- an arrow with label one is a class of paths -/
def un1 {a b : X} (u : (AG.mk a : AG N X) ⟶ AG.mk b) (h : lb u = 1) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := AH.path u ≫ eqToHom (by
  change _ = FundamentalGroupoid.mk b; rw [show AH.lab u = 1 from h, one_smul])

theorem pa_un1 {a b : X} (u : (AG.mk a : AG N X) ⟶ AG.mk b) (h : lb u = 1) : pa (un1 u h) = u := by
  obtain ⟨l, p⟩ := u
  refine AH.ext' _ _ h.symm ?_
  dsimp only [pa, un1]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem un1_pa {a b : X} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) (h) : un1 (N := N) (pa p) h = p := by
  dsimp only [pa, un1]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem pa_comp {a b c : X} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) (q : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c) : pa (N := N) (p ≫ q) = pa p ≫ pa q := by
  refine AH.ext' _ _ (one_mul (1 : N)).symm ?_
  change _ = AH.path (AH.cp (pa p) (pa q))
  dsimp only [AH.cp, pa]
  rw [Functor.map_comp, Functor.congr_hom (tr_one (N := N) (X := X)) q]
  dsimp only [Functor.id_obj, Functor.id_map]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem pa_inj {a b : X} {p q : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b} (h : pa (N := N) p = pa q) : p = q := by
  have h' : ∀ (u v : (AG.mk a : AG N X) ⟶ AG.mk b) (hu : lb u = 1) (hv : lb v = 1), u = v → un1 u hu = un1 v hv := by rintro u _ hu hv rfl; rfl
  have := h' _ _ (lb_pa p) (lb_pa q) h
  rwa [un1_pa, un1_pa] at this

/-- translation of a class of paths -/
theorem ta_pa (n : N) {a b : X} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) (a' b' : X) (ha : a' = n • a) (hb : b' = n • b)
    (p' : FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk b') (h : p' = eqToHom (by rw [ha, tr_obj]) ≫ (tr n).map p ≫ eqToHom (by rw [hb, tr_obj])) :
    ta n a' a ha ≫ pa p = pa p' ≫ ta n b' b hb := by
  subst ha hb h
  refine AH.ext' _ _ ((mul_one n).trans (one_mul n).symm) ?_
  change AH.path (AH.cp (ta n _ a rfl) (pa p)) ≫ _ = AH.path (AH.cp (pa _) (ta n _ b rfl))
  dsimp only [AH.cp, pa, ta]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

end cat

section fun_

variable {N X Z W : Type} [Group N] [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X] [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z]
  [TopologicalSpace W] [MulAction N W] [ContinuousConstSMul N W]

/-- the functor of a map on paths -/
def mf (F : C(X, Z)) : FundamentalGroupoid X ⥤ FundamentalGroupoid Z := FundamentalGroupoid.map F

theorem tr_map (F : C(X, Z)) (hF : Eqv N F) (n : N) : tr n ⋙ mf F = mf F ⋙ tr n := by
  rw [tr, tr, mf, ← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]; congr 1; ext x; exact hF n x

theorem mp_obj (F : C(X, Z)) (x : X) : (mf F).obj (FundamentalGroupoid.mk x) = FundamentalGroupoid.mk (F x) := rfl

/-- the arrow of the image -/
def AH.mp (F : C(X, Z)) (hF : Eqv N F) {a b : AG N X} (u : AH a b) : AH (AG.mk (F a.pt) : AG N Z) (AG.mk (F b.pt)) :=
  ⟨u.lab, eqToHom (mp_obj _ _).symm ≫ (mf F).map u.path ≫ eqToHom ((mp_obj _ _).trans (by rw [hF]))⟩

/-- the functor of an equivariant map -/
def fm (F : C(X, Z)) (hF : Eqv N F) : AG N X ⥤ AG N Z where
  obj a := AG.mk (F a.pt)
  map u := AH.mp F hF u
  map_id a := by
    refine AH.ext' _ _ rfl ?_
    change AH.path (AH.mp F hF (AH.on a)) ≫ _ = AH.path (AH.on _)
    dsimp only [AH.mp, AH.on]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    repeat (first | erw [Category.comp_id] | erw [Category.id_comp])
  map_comp {a b c} u v := by
    refine AH.ext' _ _ rfl ?_
    change AH.path (AH.mp F hF (AH.cp u v)) ≫ _ = AH.path (AH.cp (AH.mp F hF u) (AH.mp F hF v))
    obtain ⟨l, p⟩ := u
    obtain ⟨m, q⟩ := v
    dsimp only [AH.cp, AH.mp]
    have h := Functor.congr_hom (tr_map F hF l) q
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, h, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    repeat (first | erw [Category.comp_id] | erw [Category.id_comp])

theorem fm_ta (F : C(X, Z)) (hF : Eqv N F) (n : N) (a b : X) (h : a = n • b) : (fm F hF).map (ta n a b h) = ta n (F a) (F b) (by rw [h, hF]) := by
  refine AH.ext' _ _ rfl ?_
  change AH.path (AH.mp F hF (ta n a b h)) ≫ _ = _
  dsimp only [AH.mp, ta]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  repeat (first | erw [Category.comp_id] | erw [Category.id_comp])

theorem fm_pa (F : C(X, Z)) (hF : Eqv N F) {a b : X} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) :
    (fm F hF).map (pa p) = pa (eqToHom (mp_obj _ _).symm ≫ (mf F).map p ≫ eqToHom (mp_obj _ _)) := by
  refine AH.ext' _ _ rfl ?_
  change AH.path (AH.mp F hF (pa p)) ≫ _ = _
  dsimp only [AH.mp, pa]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  repeat (first | erw [Category.comp_id] | erw [Category.id_comp])

end fun_

section fill

variable {Z : Type} [TopologicalSpace Z]

/-- the standard track of a path -/
def tk {a b : Z} (γ : Path a b) : Path a b := ((Path.refl a).trans γ).trans (Path.refl b)

theorem tk_refl (a : Z) : tk (Path.refl a) = Path.refl a := by rw [tk, Path.refl_trans_refl, Path.refl_trans_refl]

/-- **Filling a square**: a homotopy with prescribed tracks -/
theorem fill {a b a' b' : Z} (w : Path a b) (w' : Path a' b') (γ : Path a a') (δ : Path b b') (h : (w.trans δ).Homotopic (γ.trans w')) :
    ∃ K : C(I × I, Z), (∀ s, K (0, s) = w s) ∧ (∀ s, K (1, s) = w' s) ∧ (∀ t, K (t, 0) = tk γ t) ∧ ∀ t, K (t, 1) = tk δ t := by
  let A : ∀ t : I, Path (γ t) a' := fun t => ⟨⟨fun s => γ ⟨t + s * (1 - t), by constructor <;> nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩, by fun_prop⟩, congrArg γ (Subtype.ext (by simp)), by
    refine (congrArg γ (Subtype.ext ?_ : _ = (1 : I))).trans γ.target; simp⟩
  let B : ∀ t : I, Path b' (δ t) := fun t => ⟨⟨fun s => δ ⟨1 - s * (1 - t), by constructor <;> nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩, by fun_prop⟩, by
    refine (congrArg δ (Subtype.ext ?_ : _ = (1 : I))).trans δ.target; simp, congrArg δ (Subtype.ext (by simp))⟩
  have cA : Continuous ↿A := by change Continuous fun p : I × I => γ _; fun_prop
  have cB : Continuous ↿B := by change Continuous fun p : I × I => δ _; fun_prop
  let P : ∀ t : I, Path (γ t) (δ t) := fun t => (A t).trans (w'.trans (B t))
  have cW : Continuous ↿(fun _ : I => w') := by change Continuous fun p : I × I => w' p.2; fun_prop
  have cP : Continuous ↿P := Path.trans_continuous_family A cA _ (Path.trans_continuous_family (fun _ => w') cW B cB)
  have A0 : A 0 = γ.cast γ.source rfl := Path.ext (funext fun s => congrArg γ (Subtype.ext (by simp)))
  have B0 : B 0 = δ.symm.cast rfl δ.source := Path.ext (funext fun s => congrArg δ (Subtype.ext (by simp)))
  have A1 : ∀ s, A 1 s = a' := fun s => (congrArg γ (Subtype.ext (by simp) : _ = (1 : I))).trans γ.target
  have B1 : ∀ s, B 1 s = b' := fun s => (congrArg δ (Subtype.ext (by simp) : _ = (1 : I))).trans δ.target
  let P0 : Path a b := (P 0).cast γ.source.symm δ.source.symm
  let P1 : Path a' b' := (P 1).cast γ.target.symm δ.target.symm
  have e0 : P0 = γ.trans (w'.trans δ.symm) := by
    refine Path.ext (funext fun s => ?_)
    change ((A 0).trans (w'.trans (B 0))) s = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [A0]; rfl
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · rw [B0]; rfl
  have e1 : P1 = (Path.refl a').trans (w'.trans (Path.refl b')) := by
    refine Path.ext (funext fun s => ?_)
    change ((A 1).trans (w'.trans (B 1))) s = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [A1]; rfl
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · rw [B1]; rfl
  have h0 : w.Homotopic P0 := by
    rw [e0, ← Path.Homotopic.Quotient.eq]
    rw [← Path.Homotopic.Quotient.eq] at h
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc, ← h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  have h1 : P1.Homotopic w' := by
    rw [e1, ← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨H0⟩ := h0
  obtain ⟨H1⟩ := h1
  let K0 : ContinuousMap.Homotopy (w : C(I, Z)) (P0 : C(I, Z)) := H0.toHomotopy
  let K2 : ContinuousMap.Homotopy (P1 : C(I, Z)) (w' : C(I, Z)) := H1.toHomotopy
  let K1 : ContinuousMap.Homotopy (P0 : C(I, Z)) (P1 : C(I, Z)) := ⟨⟨fun p => P p.1 p.2, cP⟩, fun s => rfl, fun s => rfl⟩
  let K := (K0.trans K1).trans K2
  refine ⟨K.toContinuousMap, fun s => K.apply_zero s, fun s => K.apply_one s, fun t => ?_, fun t => ?_⟩
  · change K (t, 0) = _
    rw [ContinuousMap.Homotopy.trans_apply, tk, Path.trans_apply]
    split_ifs with h
    · rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs with h'
      · exact H0.source _
      · exact (P _).source
    · exact H1.source _
  · change K (t, 1) = _
    rw [ContinuousMap.Homotopy.trans_apply, tk, Path.trans_apply]
    split_ifs with h
    · rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs with h'
      · exact H0.target _
      · exact (P _).target
    · exact H1.target _

end fill

end N3REC

end

end PartRF

section PartRG

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function CategoryTheory Sum

/-- a system of edges: `V` free vertices, `P` orbits of the given part, `J` edges with labels -/
structure Sys (N V P J : Type) where
  /-- source -/
  src : J → V ⊕ P
  /-- target -/
  tgt : J → V ⊕ P
  /-- label -/
  lab : J → N

section defs

variable {N X V P J : Type} [Group N] [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X]

/-- the image of an arrow -/
def mp {Z : Type} [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (F : C(X, Z)) (hF : Eqv N F) {a b : X} (w : (AG.mk a : AG N X) ⟶ AG.mk b) : (AG.mk (F a) : AG N Z) ⟶ AG.mk (F b) := (fm F hF).map w

section mps

variable {Z : Type} [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (F : C(X, Z)) (hF : Eqv N F)

theorem mp_id (a : X) : mp F hF (𝟙 (AG.mk a : AG N X)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _

theorem mp_comp {a b c : X} (w : (AG.mk a : AG N X) ⟶ AG.mk b) (v : (AG.mk b : AG N X) ⟶ AG.mk c) : mp F hF (w ≫ v) = mp F hF w ≫ mp F hF v := CategoryTheory.Functor.map_comp _ _ _

theorem mp_inv {a b : X} (w : (AG.mk a : AG N X) ⟶ AG.mk b) : mp F hF (inv w) = inv (mp F hF w) := CategoryTheory.Functor.map_inv _ _

theorem lb_mp {a b : X} (w : (AG.mk a : AG N X) ⟶ AG.mk b) : lb (mp F hF w) = lb w := rfl

theorem mp_eq {a b : X} (h : a = b) : mp F hF (eqToHom (congrArg (AG.mk : X → AG N X) h)) = eqToHom (congrArg (fun a => (AG.mk (F a) : AG N Z)) h) := by subst h; exact mp_id F hF a

theorem mp_ta (n : N) (a b : X) (h : a = n • b) : mp F hF (ta n a b h) = ta n (F a) (F b) (by rw [h, hF]) := fm_ta F hF n a b h

end mps

/-- a comparison of an equivariant map `F` with prescribed values: on the part `S` the map is `g`, at each node there is an arrow with label one, and it is trivial on the given part -/
structure Tst (S : Set X) (x : V ⊕ P → X) {Z : Type} [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (F : C(X, Z)) (g : S → Z) (u : V ⊕ P → Z)
    (c : ∀ q, (AG.mk (F (x q)) : AG N Z) ⟶ AG.mk (u q)) : Prop where
  hS : ∀ a : S, F a = g a
  h1 : ∀ q, lb (c q) = 1
  hP : ∀ k (h : F (x (inr k)) = u (inr k)), c (inr k) = eqToHom (congrArg AG.mk h)

/-- **`X` is presented over `S` by the system `y`**: the arrows `e j` realize the labels, equivariant maps out of `X` are given by their values on `S`, the nodes and the edges,
and two such maps are `N`-homotopic when they agree on `S` and their values on the edges correspond. -/
structure Pres (S : Set X) (s : P → S) (y : Sys N V P J) where
  /-- nodes -/
  x : V ⊕ P → X
  hx : ∀ k, x (inr k) = s k
  /-- edges -/
  e : ∀ j, (AG.mk (x (y.src j)) : AG N X) ⟶ AG.mk (x (y.tgt j))
  he : ∀ j, lb (e j) = y.lab j
  ex : ∀ (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (g : C(S, Z)) (hg : ∀ (n : N) (a : S) (h : n • (a : X) ∈ S), g ⟨n • (a : X), h⟩ = n • g a)
    (u : V ⊕ P → Z) (hu : ∀ k, u (inr k) = g (s k)) (p : ∀ j, (AG.mk (u (y.src j)) : AG N Z) ⟶ AG.mk (u (y.tgt j))) (hp : ∀ j, lb (p j) = y.lab j),
    ∃ (F : C(X, Z)) (hF : Eqv N F) (c : ∀ q, (AG.mk (F (x q)) : AG N Z) ⟶ AG.mk (u q)), Tst S x F g u c ∧ ∀ j, mp F hF (e j) ≫ c (y.tgt j) = c (y.src j) ≫ p j
  un : ∀ (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (F F' : C(X, Z)) (hF : Eqv N F) (hF' : Eqv N F')
    (c : ∀ q, (AG.mk (F (x q)) : AG N Z) ⟶ AG.mk (F' (x q))), Tst S x F (fun a => F' a) (fun q => F' (x q)) c →
    (∀ j, mp F hF (e j) ≫ c (y.tgt j) = c (y.src j) ≫ mp F' hF' (e j)) → GHo N F F'

theorem ta_eq {Z : Type} [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (n : N) (a b a' b' : Z) (h : a = n • b) (h' : a' = n • b') (ha : a = a') (hb : b = b') :
    (ta n a b h : (AG.mk a : AG N Z) ⟶ _) ≫ eqToHom (congrArg AG.mk hb) = eqToHom (congrArg AG.mk ha) ≫ ta n a' b' h' := by
  subst ha hb; rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- the image of an arrow corresponds to a given arrow -/
def Sq {Q0 Z : Type} [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] {x : Q0 → X} {F : C(X, Z)} (hF : Eqv N F) {u : Q0 → Z} (c : ∀ q, (AG.mk (F (x q)) : AG N Z) ⟶ AG.mk (u q)) {q q' : Q0}
    (w : (AG.mk (x q) : AG N X) ⟶ AG.mk (x q')) (w' : (AG.mk (u q) : AG N Z) ⟶ AG.mk (u q')) : Prop := mp F hF w ≫ c q' = c q ≫ w'

section sq

variable {Q0 Z : Type} [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] {x : Q0 → X} {F : C(X, Z)} {hF : Eqv N F} {u : Q0 → Z} {c : ∀ q, (AG.mk (F (x q)) : AG N Z) ⟶ AG.mk (u q)}

theorem Sq.id (q : Q0) : Sq hF c (𝟙 (AG.mk (x q) : AG N X)) (𝟙 _) := by rw [Sq, mp_id, Category.comp_id, Category.id_comp]

theorem Sq.eq {q q' : Q0} (h : q = q') : Sq hF c (eqToHom (congrArg (fun q => (AG.mk (x q) : AG N X)) h)) (eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) h)) := by
  subst h; exact Sq.id _

theorem Sq.comp {q q' q'' : Q0} {w : (AG.mk (x q) : AG N X) ⟶ AG.mk (x q')} {w' : (AG.mk (u q) : AG N Z) ⟶ AG.mk (u q')} {v : (AG.mk (x q') : AG N X) ⟶ AG.mk (x q'')} {v' : (AG.mk (u q') : AG N Z) ⟶ AG.mk (u q'')}
    (h : Sq hF c w w') (h' : Sq hF c v v') : Sq hF c (w ≫ v) (w' ≫ v') := by
  rw [Sq, mp_comp, Category.assoc, h', ← Category.assoc, h, Category.assoc]

theorem Sq.inv {q q' : Q0} {w : (AG.mk (x q) : AG N X) ⟶ AG.mk (x q')} {w' : (AG.mk (u q) : AG N Z) ⟶ AG.mk (u q')} (h : Sq hF c w w') : Sq hF c (CategoryTheory.inv w) (CategoryTheory.inv w') := by
  rw [Sq, mp_inv, IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]; exact h.symm

end sq

variable {S : Set X} {s : P → S} {y : Sys N V P J} (Q : Pres S s y)

/-- **Replacing the edges** when the realizations correspond. -/
def Pres.rep {J' : Type} (y' : Sys N V P J') (e' : ∀ j, (AG.mk (Q.x (y'.src j)) : AG N X) ⟶ AG.mk (Q.x (y'.tgt j))) (he' : ∀ j, lb (e' j) = y'.lab j)
    (R : ∀ (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (g : S → Z) (u : V ⊕ P → Z) (hu : ∀ k, u (inr k) = g (s k)) (hg : ∀ (n : N) (k k' : P), (s k : X) = n • (s k' : X) → g (s k) = n • g (s k'))
      (p' : ∀ j, (AG.mk (u (y'.src j)) : AG N Z) ⟶ AG.mk (u (y'.tgt j))), (∀ j, lb (p' j) = y'.lab j) → ∃ p : ∀ j, (AG.mk (u (y.src j)) : AG N Z) ⟶ AG.mk (u (y.tgt j)), (∀ j, lb (p j) = y.lab j) ∧
        ∀ (F : C(X, Z)) (hF : Eqv N F) (c : ∀ q, (AG.mk (F (Q.x q)) : AG N Z) ⟶ AG.mk (u q)), Tst S Q.x F g u c → (∀ j, Sq hF c (Q.e j) (p j)) → ∀ j, Sq hF c (e' j) (p' j))
    (U : ∀ (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (F F' : C(X, Z)) (hF : Eqv N F) (hF' : Eqv N F')
      (c : ∀ q, (AG.mk (F (Q.x q)) : AG N Z) ⟶ AG.mk (F' (Q.x q))), Tst S Q.x F (fun a => F' a) (fun q => F' (Q.x q)) c →
      (∀ j, Sq hF c (e' j) (mp F' hF' (e' j))) → ∀ j, Sq hF c (Q.e j) (mp F' hF' (Q.e j))) : Pres S s y' where
  x := Q.x
  hx := Q.hx
  e := e'
  he := he'
  ex Z _ _ _ g hg u hu p' hp' := by
    obtain ⟨p, h1, h2⟩ := R Z g u hu (fun n k k' h => by
      have h3 : n • (s k' : X) ∈ S := h ▸ (s k).2
      rw [← hg n (s k') h3]; exact congrArg g (Subtype.ext h)) p' hp'
    obtain ⟨F, hF, c, hc, hs⟩ := Q.ex Z g hg u hu p h1
    exact ⟨F, hF, c, hc, h2 F hF c hc hs⟩
  un Z _ _ _ F F' hF hF' c hc hs := Q.un Z F F' hF hF' c hc (U Z F F' hF hF' c hc hs)

variable {Q}

/-- **Reversing edges.** -/
theorem Pres.flip (Q : Pres S s y) (y' : Sys N V P J)
    (h : ∀ j, (y'.src j = y.src j ∧ y'.tgt j = y.tgt j ∧ y'.lab j = y.lab j) ∨ (y'.src j = y.tgt j ∧ y'.tgt j = y.src j ∧ y'.lab j = (y.lab j)⁻¹)) : Nonempty (Pres S s y') := by
  have key : ∀ j, ∃ e' : (AG.mk (Q.x (y'.src j)) : AG N X) ⟶ AG.mk (Q.x (y'.tgt j)), lb e' = y'.lab j ∧
      (∀ (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (u : V ⊕ P → Z) (p' : (AG.mk (u (y'.src j)) : AG N Z) ⟶ AG.mk (u (y'.tgt j))), lb p' = y'.lab j →
        ∃ p : (AG.mk (u (y.src j)) : AG N Z) ⟶ AG.mk (u (y.tgt j)), lb p = y.lab j ∧ ∀ (F : C(X, Z)) (hF : Eqv N F) (c : ∀ q, (AG.mk (F (Q.x q)) : AG N Z) ⟶ AG.mk (u q)), Sq hF c (Q.e j) p → Sq hF c e' p') ∧
      ∀ (Z : Type) [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (F F' : C(X, Z)) (hF : Eqv N F) (hF' : Eqv N F') (c : ∀ q, (AG.mk (F (Q.x q)) : AG N Z) ⟶ AG.mk (F' (Q.x q))),
        Sq hF c e' (mp F' hF' e') → Sq hF c (Q.e j) (mp F' hF' (Q.e j)) := fun j => by
    obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := h j
    · refine ⟨eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h1) ≫ Q.e j ≫ eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h2.symm), by rw [lb_comp, lb_comp, lb_eq, lb_eq, one_mul, mul_one, Q.he, h3], fun Z _ _ _ u p' hp' => ?_, fun Z _ _ _ F F' hF hF' c hs => ?_⟩
      · refine ⟨eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) h1.symm) ≫ p' ≫ eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) h2), by rw [lb_comp, lb_comp, lb_eq, lb_eq, one_mul, mul_one, hp', h3], fun F hF c hs => ?_⟩
        have := (Sq.eq h1).comp (hs.comp (Sq.eq h2.symm))
        simpa using this
      · have := (Sq.eq (hF := hF) (c := c) h1.symm).comp (hs.comp (Sq.eq h2))
        rw [← mp_eq F' hF' (congrArg Q.x h1.symm), ← mp_eq F' hF' (congrArg Q.x h2), ← mp_comp, ← mp_comp] at this
        simpa using this
    · refine ⟨eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h1) ≫ CategoryTheory.inv (Q.e j) ≫ eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h2.symm), by rw [lb_comp, lb_comp, lb_eq, lb_eq, one_mul, mul_one, lb_inv, Q.he, h3], fun Z _ _ _ u p' hp' => ?_, fun Z _ _ _ F F' hF hF' c hs => ?_⟩
      · refine ⟨eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) h2.symm) ≫ CategoryTheory.inv p' ≫ eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) h1), by rw [lb_comp, lb_comp, lb_eq, lb_eq, one_mul, mul_one, lb_inv, hp', h3, inv_inv], fun F hF c hs => ?_⟩
        have := (Sq.eq h1).comp (hs.inv.comp (Sq.eq h2.symm))
        simpa using this
      · have := (Sq.eq (hF := hF) (c := c) h2.symm).comp (hs.inv.comp (Sq.eq h1))
        rw [← mp_eq F' hF' (congrArg Q.x h2.symm), ← mp_eq F' hF' (congrArg Q.x h1), ← mp_inv, ← mp_comp, ← mp_comp] at this
        simpa using this
  choose e' h1 h2 h3 using key
  refine ⟨Q.rep y' e' h1 ?_ fun Z _ _ _ F F' hF hF' c _ hs j => h3 j Z F F' hF hF' c (hs j)⟩
  intro Z _ _ _ g u hu hg p' hp'
  choose p k1 k2 using fun j => h2 j Z u (p' j) (hp' j)
  exact ⟨p, k1, fun F hF c _ hs j => k2 j F hF c (hs j)⟩

/-- renaming the edges -/
theorem Pres.reJ (Q : Pres S s y) {J' : Type} (σ : J' ≃ J) : Nonempty (Pres S s (⟨fun j => y.src (σ j), fun j => y.tgt (σ j), fun j => y.lab (σ j)⟩ : Sys N V P J')) := by
  refine ⟨Q.rep _ (fun j => Q.e (σ j)) (fun j => Q.he (σ j)) ?_ ?_⟩
  · intro Z _ _ _ g u hu hg p' hp'
    have key : ∀ j, ∃ p : (AG.mk (u (y.src j)) : AG N Z) ⟶ AG.mk (u (y.tgt j)), lb p = y.lab j ∧ ∀ (F : C(X, Z)) (hF : Eqv N F) (c : ∀ q, (AG.mk (F (Q.x q)) : AG N Z) ⟶ AG.mk (u q)), Sq hF c (Q.e j) p →
        ∀ j', σ j' = j → Sq hF c (Q.e (σ j')) (p' j') := fun j => by
      obtain ⟨j0, rfl⟩ := σ.surjective j
      exact ⟨p' j0, hp' j0, fun F hF c hs j' hj' => by obtain rfl := σ.injective hj'; exact hs⟩
    choose p k1 k2 using key
    exact ⟨p, k1, fun F hF c _ hs j => k2 _ F hF c (hs (σ j)) j rfl⟩
  · intro Z _ _ _ F F' hF hF' c _ hs j
    have h1 : ∀ j j', σ j' = j → Sq hF c (Q.e j) (mp F' hF' (Q.e j)) := by rintro _ j' rfl; exact hs j'
    exact h1 j (σ.symm j) (σ.apply_symm_apply j)

theorem ta_one {Z : Type} [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z] (a b : Z) (h : a = (1 : N) • b) (h' : a = b) : (ta 1 a b h : (AG.mk a : AG N Z) ⟶ _) = eqToHom (congrArg AG.mk h') := by
  subst h'; rw [eqToHom_refl]; rfl

end defs

section elim

variable {N X V P J : Type} [Group N] [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} {s : P → S}

/-- the inclusion of the nodes that stay -/
def nin : V ⊕ P → Option V ⊕ P
  | inl v => inl (some v)
  | inr k => inr k

/-- the node that goes is replaced by `q1` -/
def nsb (q1 : V ⊕ P) : Option V ⊕ P → V ⊕ P
  | inl none => q1
  | inl (some v) => inl v
  | inr k => inr k

/-- the label of the connecting arrow -/
def nlb (n : N) : Option V ⊕ P → N
  | inl none => n
  | inl (some _) => 1
  | inr _ => 1

theorem nsb_nin (q1 q : V ⊕ P) : nsb q1 (nin q) = q := by rcases q with v | k <;> rfl

theorem nlb_nin (n : N) (q : V ⊕ P) : nlb n (nin q) = 1 := by rcases q with v | k <;> rfl

set_option maxHeartbeats 1600000 in
/-- **Elimination of a free vertex** `none` along an edge `none` that joins it to another node. -/
theorem Pres.elim {y : Sys N (Option V) P (Option J)} (Q : Pres S s y) (q1 : V ⊕ P) (h0 : y.src none = inl none) (h1 : y.tgt none = nin q1) :
    Nonempty (Pres S s (⟨fun j => nsb q1 (y.src (some j)), fun j => nsb q1 (y.tgt (some j)), fun j => (nlb (y.lab none) (y.src (some j)))⁻¹ * y.lab (some j) * nlb (y.lab none) (y.tgt (some j))⟩ : Sys N V P J)) := by
  have hκ : ∀ q, ∃ κ : (AG.mk (Q.x q) : AG N X) ⟶ AG.mk (Q.x (nin (nsb q1 q))), lb κ = nlb (y.lab none) q ∧
      (∀ (h : q = nin (nsb q1 q)), q ≠ inl none → κ = eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h)) ∧
      ∀ (h : y.src none = q) (h' : y.tgt none = nin (nsb q1 q)), q = inl none → κ = eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h.symm) ≫ Q.e none ≫ eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h') := fun q => by
    by_cases hq : q = inl none
    · have h1' : y.tgt none = nin (nsb q1 q) := by rw [hq]; exact h1
      exact ⟨eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) (h0.trans hq.symm).symm) ≫ Q.e none ≫ eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h1'),
        by rw [lb_comp, lb_comp, lb_eq, lb_eq, one_mul, mul_one, Q.he, hq]; rfl, fun _ h => (h hq).elim, fun _ _ _ => rfl⟩
    · have h2 : q = nin (nsb q1 q) := by
        rcases q with (_ | v) | k
        · exact (hq rfl).elim
        · rfl
        · rfl
      refine ⟨eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h2), ?_, fun _ _ => rfl, fun _ _ h => (hq h).elim⟩
      rw [lb_eq, h2, nlb_nin]
  choose κ k1 k2 k3 using hκ
  have kn : κ (inl none) = eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h0.symm) ≫ Q.e none ≫ eqToHom (congrArg (fun q => (AG.mk (Q.x q) : AG N X)) h1) := k3 _ h0 h1 rfl
  have nn : ∀ q : V ⊕ P, nin q ≠ inl none := fun q => by rcases q with v | k <;> simp [nin]
  refine ⟨⟨fun q => Q.x (nin q), fun k => Q.hx k, fun j => inv (κ (y.src (some j))) ≫ Q.e (some j) ≫ κ (y.tgt (some j)), fun j => by rw [lb_comp, lb_comp, lb_inv, k1, k1, Q.he]; exact (mul_assoc _ _ _).symm, ?_, ?_⟩⟩
  · intro Z _ _ _ g hg u hu p hp
    let u' : Option V ⊕ P → Z := fun q => nlb (y.lab none) q • u (nsb q1 q)
    let κ' : ∀ q, (AG.mk (u' q) : AG N Z) ⟶ AG.mk (u (nsb q1 q)) := fun q => ta (nlb (y.lab none) q) _ _ rfl
    have e0 : nsb q1 (y.src none) = nsb q1 (y.tgt none) := by rw [h0, h1, nsb_nin]; rfl
    let p1 : ∀ j, (AG.mk (u' (y.src j)) : AG N Z) ⟶ AG.mk (u' (y.tgt j)) := fun j => match j with
      | none => κ' _ ≫ eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) e0) ≫ inv (κ' _)
      | some j => κ' _ ≫ p j ≫ inv (κ' _)
    obtain ⟨F, hF, c, hc, sq⟩ := Q.ex Z g hg u' (fun k => by change (1 : N) • u (inr k) = _; rw [one_smul, hu]) p1 (fun j => by
      cases j with
      | none =>
        change lb (κ' _ ≫ eqToHom _ ≫ inv (κ' _)) = _
        rw [lb_comp, lb_comp, lb_eq, lb_inv, lb_ta, lb_ta, h1, nlb_nin, h0]; change y.lab none * _ = _; group
      | some j =>
        change lb (κ' _ ≫ p j ≫ inv (κ' _)) = _
        rw [lb_comp, lb_comp, hp, lb_inv, lb_ta, lb_ta]; dsimp only; group)
    let c' : ∀ q, (AG.mk (F (Q.x (nin q))) : AG N Z) ⟶ AG.mk (u q) := fun q => c (nin q) ≫ κ' (nin q) ≫ eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) (nsb_nin q1 q))
    have hπ : ∀ (a b : Option V ⊕ P) (ha : a = inl none) (hb : b = nin q1) (e0 : nsb q1 a = nsb q1 b), eqToHom (congrArg (fun q => (AG.mk (u' q) : AG N Z)) ha.symm) ≫ (κ' a ≫ eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) e0) ≫ inv (κ' b)) ≫
        eqToHom (congrArg (fun q => (AG.mk (u' q) : AG N Z)) hb) ≫ κ' (nin q1) ≫ eqToHom (congrArg (fun q => (AG.mk (u q) : AG N Z)) (nsb_nin q1 q1)) = κ' (inl none) := by
      rintro _ _ rfl rfl e0; simp
      exact Category.comp_id _
    have key : ∀ q, mp F hF (κ q) ≫ c' (nsb q1 q) = c q ≫ κ' q := fun q => by
      rcases q with (_ | v) | k
      · have a1 : Sq hF c _ _ := (Sq.eq h0.symm).comp ((show Sq hF c _ _ from sq none).comp (Sq.eq h1))
        have a2 := hπ _ _ h0 h1 e0
        rw [kn]
        change mp F hF _ ≫ c (nin q1) ≫ κ' (nin q1) ≫ _ = c (inl none) ≫ κ' (inl none)
        rw [← a2, ← Category.assoc, a1]
        change (c (inl none) ≫ _ ≫ (κ' _ ≫ _ ≫ inv (κ' _)) ≫ _) ≫ _ = _
        simp only [Category.assoc]
        rfl
      · have a1 := k2 (inl (some v)) rfl (by simp)
        rw [a1]
        change mp F hF (𝟙 _) ≫ c (inl (some v)) ≫ κ' (inl (some v)) ≫ 𝟙 _ = _
        rw [mp_id, Category.id_comp, Category.comp_id]
      · have a1 := k2 (inr k) rfl (by simp)
        rw [a1]
        change mp F hF (𝟙 _) ≫ c (inr k) ≫ κ' (inr k) ≫ 𝟙 _ = _
        rw [mp_id, Category.id_comp, Category.comp_id]
    refine ⟨F, hF, c', ⟨hc.hS, fun q => ?_, fun k h => ?_⟩, fun j => ?_⟩
    · change lb (c _ ≫ κ' _ ≫ eqToHom _) = 1
      rw [lb_comp, lb_comp, hc.h1, lb_ta, nlb_nin, lb_eq, one_mul, one_mul]
    · have b1 : F (Q.x (inr k)) = u' (inr k) := by rw [Q.hx, hc.hS]; change _ = (1 : N) • u (inr k); rw [one_smul, hu]
      have b3 : c (inr k) ≫ (ta 1 (u' (inr k)) (u (inr k)) rfl : (AG.mk (u' (inr k)) : AG N Z) ⟶ _) ≫ 𝟙 _ = eqToHom (congrArg AG.mk (b1.trans (one_smul N _))) := by
        rw [hc.hP k b1, ta_one (u' (inr k)) (u (inr k)) rfl (one_smul N _), Category.comp_id, eqToHom_trans]; rfl
      exact b3
    · have a1 := sq (some j)
      change _ = _ ≫ κ' _ ≫ p j ≫ inv (κ' _) at a1
      change mp F hF _ ≫ c' _ = c' _ ≫ p j
      rw [mp_comp, mp_comp, mp_inv, Category.assoc, IsIso.inv_comp_eq, Category.assoc, key, ← Category.assoc, a1, ← Category.assoc (mp F hF (κ _)), key]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro Z _ _ _ F F' hF hF' c hc hs
    let C : ∀ q, (AG.mk (F (Q.x q)) : AG N Z) ⟶ AG.mk (F' (Q.x q)) := fun q => mp F hF (κ q) ≫ c (nsb q1 q) ≫ inv (mp F' hF' (κ q))
    have C1 : ∀ q, C (nin q) = c q := fun q => by
      rcases q with v | k
      · have a1 := k2 (inl (some v)) rfl (by simp)
        change mp F hF (κ (inl (some v))) ≫ c (inl v) ≫ inv (mp F' hF' (κ (inl (some v)))) = _
        rw [a1]
        change mp F hF (𝟙 _) ≫ c (inl v) ≫ inv (mp F' hF' (𝟙 _)) = _
        rw [mp_id, mp_id, Category.id_comp, IsIso.inv_id]; exact Category.comp_id _
      · have a1 := k2 (inr k) rfl (by simp)
        change mp F hF (κ (inr k)) ≫ c (inr k) ≫ inv (mp F' hF' (κ (inr k))) = _
        rw [a1]
        change mp F hF (𝟙 _) ≫ c (inr k) ≫ inv (mp F' hF' (𝟙 _)) = _
        rw [mp_id, mp_id, Category.id_comp, IsIso.inv_id]; exact Category.comp_id _
    refine Q.un Z F F' hF hF' C ⟨hc.hS, fun q => ?_, fun k h => ?_⟩ fun j => ?_
    · change lb (_ ≫ _ ≫ inv _) = 1
      rw [lb_comp, lb_comp, lb_inv, hc.h1, lb_mp, lb_mp, one_mul, mul_inv_cancel]
    · rw [show C (inr k) = c (inr k) from C1 (inr k)]; exact hc.hP k h
    · cases j with
      | none =>
        have b1 : Sq hF C (κ (inl none)) (mp F' hF' (κ (inl none))) := by
          have b0 : ∀ q, C q ≫ mp F' hF' (κ q) = mp F hF (κ q) ≫ c (nsb q1 q) := fun q => by simp only [C, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          change mp F hF (κ (inl none)) ≫ C (nin q1) = _
          rw [C1]; exact (b0 (inl none)).symm
        rw [kn] at b1
        have b2 := (Sq.eq (hF := hF) (c := C) h0).comp (b1.comp (Sq.eq h1.symm))
        rw [← mp_eq F' hF' (congrArg Q.x h0), ← mp_eq F' hF' (congrArg Q.x h1.symm)] at b2
        change Sq hF C (Q.e none) (mp F' hF' (Q.e none))
        have b3 : ∀ {a b a' b' : X} (ha : a = a') (hb : b = b') (w : (AG.mk a : AG N X) ⟶ AG.mk b), eqToHom (congrArg AG.mk ha) ≫ (eqToHom (congrArg AG.mk ha.symm) ≫ w ≫ eqToHom (congrArg AG.mk hb)) ≫ eqToHom (congrArg AG.mk hb.symm) = w := by
          rintro a b _ _ rfl rfl w; simp
        have b4 := b3 (congrArg Q.x h0) (congrArg Q.x h1) (Q.e none)
        have b5 := congrArg (mp F' hF') b4
        rw [mp_comp, mp_comp] at b5
        exact (congrArg (fun w => mp F hF w ≫ C _) b4).symm.trans (Eq.trans b2 (congrArg (C _ ≫ ·) b5))
      | some j =>
        have a1 := hs j
        change mp F hF (_ ≫ _ ≫ _) ≫ c (nsb q1 _) = c (nsb q1 _) ≫ mp F' hF' (_ ≫ _ ≫ _) at a1
        rw [mp_comp, mp_comp, mp_comp, mp_comp, mp_inv, mp_inv, Category.assoc, IsIso.inv_comp_eq] at a1
        change mp F hF _ ≫ _ ≫ _ ≫ inv _ = (_ ≫ _ ≫ inv _) ≫ _
        have a2 := congrArg (· ≫ inv (mp F' hF' (κ (y.tgt (some j))))) a1
        simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at a2 ⊢
        exact a2

end elim

end N3REC

end

end PartRG

section PartRH

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function CategoryTheory Sum

/-- `n` free vertices -/
def ON : ℕ → Type
  | 0 => Empty
  | n + 1 => Option (ON n)

section conn

variable {N X V P J : Type} [Group N] [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} {s : P → S} {y : Sys N V P J}

theorem disc_eq {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z] [MulAction N Z] [ContinuousConstSMul N Z] {a b : Z} (w : (AG.mk a : AG N Z) ⟶ AG.mk b) : a = lb w • b := by
  obtain ⟨l, p⟩ := w
  change a = l • b
  obtain ⟨q⟩ := (p : Path.Homotopic.Quotient a (l • b))
  exact q.source.symm.trans ((PreconnectedSpace.constant inferInstance q.continuous).trans q.target)

/-- a system of values in a discrete space is constant when `X` is connected -/
theorem Pres.const [PreconnectedSpace X] (Q : Pres S s y) (Z : Type) [TopologicalSpace Z] [DiscreteTopology Z] [MulAction N Z] [ContinuousConstSMul N Z] (g : C(S, Z)) (hg : ∀ (n : N) (a : S) (h : n • (a : X) ∈ S), g ⟨n • (a : X), h⟩ = n • g a)
    (u : V ⊕ P → Z) (hu : ∀ k, u (inr k) = g (s k)) (h : ∀ j, u (y.src j) = y.lab j • u (y.tgt j)) (q q' : V ⊕ P) : u q = u q' ∧ ∀ a : S, g a = u q := by
  obtain ⟨F, hF, c, hc, -⟩ := Q.ex Z g hg u hu (fun j => ta (y.lab j) _ _ (h j)) (fun j => rfl)
  have h1 : ∀ q, F (Q.x q) = u q := fun q => by have := disc_eq (c q); rwa [hc.h1, one_smul] at this
  constructor
  · rw [← h1, ← h1]
    exact PreconnectedSpace.constant inferInstance F.continuous
  · intro a
    rw [← hc.hS, ← h1]
    exact PreconnectedSpace.constant inferInstance F.continuous

/-- some edge leaves a set of nodes -/
theorem Pres.leave [PreconnectedSpace X] (Q : Pres S s y) (g : C(S, Bool)) (hg : ∀ (n : N) (a : S) (h : n • (a : X) ∈ S), g ⟨n • (a : X), h⟩ = g a)
    (u : V ⊕ P → Bool) (hu : ∀ k, u (inr k) = g (s k)) (q q' : V ⊕ P) (hq : u q ≠ u q') : ∃ j, u (y.src j) ≠ u (y.tgt j) := by
  by_contra h
  push Not at h
  let _ : MulAction N Bool := { smul := fun _ b => b, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul N Bool := ⟨fun _ => continuous_id⟩
  exact hq (Q.const Bool g hg u hu h q q').1

/-- reverse one edge -/
theorem Pres.flip1 [DecidableEq J] (Q : Pres S s y) (j0 : J) : Nonempty (Pres S s (⟨fun j => if j = j0 then y.tgt j else y.src j, fun j => if j = j0 then y.src j else y.tgt j, fun j => if j = j0 then (y.lab j)⁻¹ else y.lab j⟩ : Sys N V P J)) := by
  refine Q.flip _ fun j => ?_
  by_cases h : j = j0
  · exact Or.inr ⟨by simp [h], by simp [h], by simp [h]⟩
  · exact Or.inl ⟨by simp [h], by simp [h], by simp [h]⟩

end conn

section all

variable {N X P : Type} [Group N] [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} {s : P → S}

/-- **All free vertices are eliminated**; the number of edges falls by the number of vertices. -/
theorem elimAll [PreconnectedSpace X] [Nonempty P] : ∀ (n : ℕ) (J : Type) [_root_.Finite J] (y : Sys N (ON n) P J), Pres S s y →
    ∃ (J' : Type) (_ : _root_.Finite J') (y' : Sys N Empty P J'), Nat.card J' + n = Nat.card J ∧ Nonempty (Pres S s y')
  | 0, J, hJ, y, Q => ⟨J, hJ, y, rfl, ⟨Q⟩⟩
  | n + 1, J, hJ, y, Q => by
      classical
      obtain ⟨k0⟩ := (inferInstance : Nonempty P)
      let u : ON (n + 1) ⊕ P → Bool := fun q => match q with
        | inl none => true
        | inl (some _) => false
        | inr _ => false
      have hu : ∀ q, u q = false → ∃ q1 : ON n ⊕ P, q = nin q1 := fun q hq => by
        rcases q with (_ | v) | k
        · exact absurd hq (by simp [u])
        · exact ⟨inl v, rfl⟩
        · exact ⟨inr k, rfl⟩
      have hu' : ∀ q, u q = true → q = inl none := fun q hq => by
        rcases q with (_ | v) | k
        · rfl
        · exact absurd hq (by simp [u])
        · exact absurd hq (by simp [u])
      have h1 : ∃ (y1 : Sys N (ON (n + 1)) P J) (_ : Pres S s y1) (j0 : J) (q1 : ON n ⊕ P), y1.src j0 = inl none ∧ y1.tgt j0 = nin q1 := by
        obtain ⟨j0, hj⟩ := Q.leave (ContinuousMap.const _ false) (fun _ _ _ => rfl) u (fun _ => rfl) (inl none) (inr k0) (by simp [u])
        cases h : u (y.src j0) with
        | true =>
          rw [h] at hj
          obtain ⟨q1, h2⟩ := hu _ (Bool.eq_false_of_ne_true hj.symm)
          exact ⟨y, Q, j0, q1, hu' _ h, h2⟩
        | false =>
          rw [h] at hj
          obtain ⟨q1, h2⟩ := hu _ h
          obtain ⟨Q1⟩ := Q.flip1 j0
          exact ⟨_, Q1, j0, q1, by dsimp only; rw [ite_eq_left rfl]; exact hu' _ (Bool.eq_true_of_not_eq_false hj.symm), by dsimp only; rw [ite_eq_left rfl]; exact h2⟩
      obtain ⟨y1, Q1, j0, q1, h2, h3⟩ := h1
      obtain ⟨Q2⟩ := Q1.reJ (Equiv.optionSubtypeNe j0)
      obtain ⟨Q3⟩ := Pres.elim (J := {j // j ≠ j0}) Q2 q1 ((congrArg y1.src (Equiv.optionSubtypeNe_none j0)).trans h2) ((congrArg y1.tgt (Equiv.optionSubtypeNe_none j0)).trans h3)
      obtain ⟨J', f1, y', h4, h5⟩ := elimAll n {j // j ≠ j0} _ Q3
      refine ⟨J', f1, y', ?_, h5⟩
      rw [← Nat.card_congr (Equiv.optionSubtypeNe j0), Finite.card_option, ← h4]; ring

end all

end N3REC

end

end PartRH

section PartRI

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT CategoryTheory Sum

section graph

variable {N X : Type} [Group N] [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} [RelCWComplex (univ : Set X) S] (a : CellAct N S)

/-- a free action on cells as an action with stabilizers -/
def _root_.N3LAT.CellAct.eca : ECA N S := ⟨a.sm, a.one, a.mul, a.map_sm, a.inv⟩

/-- representatives of the orbits of the cells of dimensions zero and one -/
structure GD (V J : Type) where
  rV : V → cell (univ : Set X) 0
  rJ : J → cell (univ : Set X) 1
  hV : ∀ c, ∃ n v, a.sm 0 n (rV v) = c
  hV1 : ∀ n n' v v', a.sm 0 n (rV v) = a.sm 0 n' (rV v') → n = n' ∧ v = v'
  hJ : ∀ c, ∃ n v, a.sm 1 n (rJ v) = c
  hJ1 : ∀ n n' v v', a.sm 1 n (rJ v) = a.sm 1 n' (rJ v') → n = n' ∧ v = v'

theorem ball0 (y : Fin 0 → ℝ) : y ∈ ball (0 : Fin 0 → ℝ) 1 := by rw [Subsingleton.elim y 0]; exact mem_ball_self one_pos

theorem c0_notS (c : cell (univ : Set X) 0) (y : Fin 0 → ℝ) : map 0 c y ∉ S := fun h =>
  (Set.disjoint_left.1 (disjointBase (C := (univ : Set X)) (D := S) 0 c)) ⟨y, ball0 y, rfl⟩ h

theorem c0_inj {c c' : cell (univ : Set X) 0} {y y' : Fin 0 → ℝ} (h : map 0 c y = map 0 c' y') : c = c' := by
  have := eq_of_not_disjoint_openCell (C := (univ : Set X)) (D := S) (j := c) (i := c') (Set.not_disjoint_iff.2 ⟨_, ⟨y, ball0 y, rfl⟩, ⟨y', ball0 y', h.symm⟩⟩)
  exact eq_of_heq (Sigma.mk.inj this).2

theorem c1_not (c : cell (univ : Set X) 1) {y : Fin 1 → ℝ} (hy : y ∈ ball (0 : Fin 1 → ℝ) 1) : map 1 c y ∉ Sk (univ : Set X) 1 := fun h =>
  (Set.disjoint_left.1 (disjoint_skeletonLT_openCell (C := (univ : Set X)) (D := S) (n := ((1 : ℕ) : ℕ∞)) (m := 1) (j := c) le_rfl)) h ⟨y, hy, rfl⟩

theorem c1_inj {c c' : cell (univ : Set X) 1} {y y' : Fin 1 → ℝ} (hy : y ∈ ball (0 : Fin 1 → ℝ) 1) (hy' : y' ∈ closedBall (0 : Fin 1 → ℝ) 1) (h : map 1 c y = map 1 c' y') : c = c' ∧ y = y' := by
  have h1 : y' ∈ ball (0 : Fin 1 → ℝ) 1 := by
    rcases (ball_union_sphere (x := (0 : Fin 1 → ℝ)) (ε := 1)).ge hy' with h' | h'
    · exact h'
    · exact (c1_not c hy (h ▸ cell_sph 1 c' h')).elim
  have := eq_of_not_disjoint_openCell (C := (univ : Set X)) (D := S) (j := c) (i := c') (Set.not_disjoint_iff.2 ⟨_, ⟨y, hy, rfl⟩, ⟨y', h1, h.symm⟩⟩)
  obtain rfl : c = c' := eq_of_heq (Sigma.mk.inj this).2
  exact ⟨rfl, (map 1 c).injOn (by rwa [source_eq]) (by rwa [source_eq]) h⟩

variable {a} {V J : Type} (G : GD a V J)

theorem GD.p0 (n : N) (v : V) : n • map 0 (G.rV v) (0 : Fin 0 → ℝ) = map 0 (a.sm 0 n (G.rV v)) 0 := (a.map_sm 0 n _ 0 (mem_closedBall_self zero_le_one)).symm

theorem GD.p0_inj {n n' : N} {v v' : V} (h : n • map 0 (G.rV v) (0 : Fin 0 → ℝ) = n' • map 0 (G.rV v') 0) : n = n' ∧ v = v' := by
  rw [G.p0, G.p0] at h; exact G.hV1 _ _ _ _ (c0_inj h)

theorem GD.p0_S (n : N) (v : V) : n • map 0 (G.rV v) (0 : Fin 0 → ℝ) ∉ S := by rw [G.p0]; exact c0_notS _ _

theorem GD.sk1 {x : X} (hx : x ∈ Sk (univ : Set X) 1) : x ∈ S ∨ ∃ (n : N) (v : V), x = n • map 0 (G.rV v) (0 : Fin 0 → ℝ) := by
  obtain h | ⟨c, y, -, rfl⟩ := sk_cases' 0 x hx
  · exact Or.inl (by rwa [sk0] at h)
  · obtain ⟨n, v, rfl⟩ := G.hV c
    exact Or.inr ⟨n, v, by rw [G.p0, Subsingleton.elim y 0]⟩

theorem GD.sk2 {x : X} (hx : x ∈ Sk (univ : Set X) 2) : x ∈ S ∨ (∃ (n : N) (v : V), x = n • map 0 (G.rV v) (0 : Fin 0 → ℝ)) ∨ ∃ (n : N) (j : J), ∃ y ∈ closedBall (0 : Fin 1 → ℝ) 1, x = n • map 1 (G.rJ j) y := by
  obtain h | ⟨c, y, hy, rfl⟩ := sk_cases' 1 x hx
  · exact (G.sk1 h).imp_right Or.inl
  · obtain ⟨n, v, rfl⟩ := G.hJ c
    exact Or.inr (Or.inr ⟨n, v, y, hy, a.map_sm 1 n _ y hy⟩)

/-- **Extension over a free relative graph** with prescribed values on representatives. -/
theorem GD.ext1 {T : Type} [TopologicalSpace T] [MulAction N T] [ContinuousConstSMul N T] (hd : ∀ n ≥ 2, IsEmpty (cell (univ : Set X) n)) (t0 : T) (g0 : S → T) (hg0 : Continuous g0) (hg : ∀ (n : N) (x : S) (h : n • (x : X) ∈ S), g0 ⟨n • (x : X), h⟩ = n • g0 x)
    (τ : V → T) (Φ : J → (Fin 1 → ℝ) → T) (hΦ : ∀ j, ContinuousOn (Φ j) (closedBall 0 1)) (hb1 : ∀ j, ∀ y ∈ sphere (0 : Fin 1 → ℝ) 1, ∀ x : S, map 1 (G.rJ j) y = x → Φ j y = g0 x)
    (hb2 : ∀ j, ∀ y ∈ sphere (0 : Fin 1 → ℝ) 1, ∀ (n : N) (v : V), map 1 (G.rJ j) y = n • map 0 (G.rV v) (0 : Fin 0 → ℝ) → Φ j y = n • τ v) :
    ∃ F : C(X, T), Eqv N F ∧ (∀ x : S, F x = g0 x) ∧ (∀ v, F (map 0 (G.rV v) (0 : Fin 0 → ℝ)) = τ v) ∧ ∀ j, ∀ y ∈ closedBall (0 : Fin 1 → ℝ) 1, F (map 1 (G.rJ j) y) = Φ j y := by
  classical
  let F0 : X → T := fun x => if h : x ∈ S then g0 ⟨x, h⟩ else t0
  have f0 : ∀ x (h : x ∈ S), F0 x = g0 ⟨x, h⟩ := fun x h => dite_eq_left h
  have c0 : ContinuousOn F0 S := by
    rw [continuousOn_iff_continuous_domRestrict]; exact hg0.congr fun x => (f0 x x.2).symm
  have e0 : ∀ g : N, ∀ x ∈ S, F0 (g • x) = g • F0 x := fun g x hx => by rw [f0 x hx, f0 _ (a.inv g x hx)]; exact hg g ⟨x, hx⟩ _
  have fr : ∀ n (c : cell (univ : Set X) n) (t : T), t ∈ Fx (a.eca.st n c) T := fun n c t g h => by rw [a.free n g c h, one_smul]
  let Q0 : X → T → Prop := fun x t => ∀ (n : N) (v : V), x = n • map 0 (G.rV v) (0 : Fin 0 → ℝ) → t = n • τ v
  obtain ⟨F1, u1, u2, u3, u4⟩ := a.eca.ece_step 0 Q0 (fun g x t h n v hx => by
      rw [h (g⁻¹ * n) v (by rw [mul_smul, ← hx, inv_smul_smul]), ← mul_smul, mul_inv_cancel_left]) F0 (by rwa [sk0]) (by rwa [sk0]) (by
      rw [sk0]; intro x hx n v h; exact (G.p0_S n v (h ▸ hx)).elim) (fun c => by
      obtain ⟨n, v, rfl⟩ := G.hV c
      refine ⟨fun _ => n • τ v, continuousOn_const, fun y hy => ?_, fun y hy => ⟨fr _ _ _, fun n' v' h => ?_⟩⟩
      · have h1 := ball0 y; rw [mem_ball] at h1; rw [mem_sphere] at hy; exact absurd hy h1.ne
      · rw [G.p0] at h
        obtain ⟨rfl, rfl⟩ := G.hV1 _ _ _ _ (c0_inj h); rfl)
  have v1 : ∀ (j : J) (n : N), ∀ y ∈ sphere (0 : Fin 1 → ℝ) 1, F1 (n • map 1 (G.rJ j) y) = n • Φ j y := fun j n y hy => by
    have h1 := cell_sph 1 (G.rJ j) hy
    rw [u3 n _ h1]
    obtain h | ⟨m, v, h⟩ := G.sk1 h1
    · rw [hb1 j y hy ⟨_, h⟩ rfl, u2 _ (by rwa [sk0]), f0 _ h]
    · rw [u4 _ h1 m v h, hb2 j y hy m v h]
  have mc : ∀ (n : N) (j : J), ∀ y ∈ closedBall (0 : Fin 1 → ℝ) 1, map 1 (a.sm 1 n (G.rJ j)) y = n • map 1 (G.rJ j) y := fun n j y hy => a.map_sm 1 n _ y hy
  let Q1 : X → T → Prop := fun x t => ∀ (n : N) (j : J), ∀ y ∈ closedBall (0 : Fin 1 → ℝ) 1, x = n • map 1 (G.rJ j) y → t = n • Φ j y
  have q1 : ∀ x ∈ Sk (univ : Set X) 1, Q1 x (F1 x) := fun x hx n j y hy h => by
    rcases (ball_union_sphere (x := (0 : Fin 1 → ℝ)) (ε := 1)).ge hy with h' | h'
    · rw [h, ← mc n j y hy] at hx; exact (c1_not _ h' hx).elim
    · rw [h, v1 j n y h']
  obtain ⟨F2, w1, w2, w3, w4⟩ := a.eca.ece_step 1 Q1 (fun g x t h n j y hy hx => by
      rw [h (g⁻¹ * n) j y hy (by rw [mul_smul, ← hx, inv_smul_smul]), ← mul_smul, mul_inv_cancel_left]) F1 u1 u3 q1 (fun c => by
      obtain ⟨n, j, rfl⟩ := G.hJ c
      refine ⟨fun y => n • Φ j y, (continuous_const_smul n).comp_continuousOn (hΦ j), fun y hy => ?_, fun y hy => ⟨fr _ _ _, fun n' j' y' hy' h => ?_⟩⟩
      · rw [mc n j y (sphere_subset_closedBall hy), v1 j n y hy]
      · rcases (ball_union_sphere (x := (0 : Fin 1 → ℝ)) (ε := 1)).ge hy with h' | h'
        · rw [← mc n' j' y' hy'] at h
          obtain ⟨h1, rfl⟩ := c1_inj h' hy' h
          obtain ⟨rfl, rfl⟩ := G.hJ1 _ _ _ _ h1; rfl
        · have h1 := cell_sph 1 (a.sm 1 n (G.rJ j)) h'
          have h2 := q1 _ h1 n' j' y' hy' h
          rw [mc n j y hy] at h1 h2
          rw [← h2, v1 j n y h'])
  have hu : ∀ x : X, x ∈ Sk (univ : Set X) 2 := fun x => sub_skel (C := (univ : Set X)) (D := S) 2 hd (mem_univ x)
  refine ⟨⟨F2, continuousOn_univ.1 (w1.mono fun x _ => hu x)⟩, fun n x => w3 n x (hu x), fun x => ?_, fun v => ?_, fun j y hy => ?_⟩
  · have h1 : (x : X) ∈ Sk (univ : Set X) 0 := by rw [sk0]; exact x.2
    change F2 x = _
    rw [w2 _ (CellAct.sk_mono (Nat.zero_le 1) h1), u2 _ h1, f0 _ x.2]
  · have h1 : map 0 (G.rV v) (0 : Fin 0 → ℝ) ∈ Sk (univ : Set X) 1 := cell_ball 0 _ (mem_closedBall_self zero_le_one)
    change F2 _ = _
    rw [w2 _ h1, u4 _ h1 1 v (one_smul N _).symm, one_smul]
  · change F2 _ = _
    rw [w4 _ (hu _) 1 j y hy (one_smul N _).symm, one_smul]

end graph

section pth

variable {N Z : Type} [Group N] [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z]

/-- the arrow of a path -/
def pq {a b : Z} (p : Path a b) : (AG.mk a : AG N Z) ⟶ AG.mk b := pa (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)

theorem lb_pq {a b : Z} (p : Path a b) : lb (pq (N := N) p) = 1 := rfl

theorem pq_ex {a b : Z} (w : (AG.mk a : AG N Z) ⟶ AG.mk b) (h : lb w = 1) : ∃ p : Path a b, pq p = w := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (un1 w h : Path.Homotopic.Quotient a b)
  exact ⟨p, by rw [pq, hp]; exact pa_un1 w h⟩

theorem pq_hom {a b : Z} {p p' : Path a b} (h : pq (N := N) p = pq p') : p.Homotopic p' := Path.Homotopic.Quotient.eq.1 (pa_inj h)

theorem pq_trans {a b c : Z} (p : Path a b) (p' : Path b c) : pq (N := N) (p.trans p') = pq p ≫ pq p' :=
  pa_comp (N := N) (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) (Path.Homotopic.Quotient.mk p' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c)

theorem pq_eq {a b a' b' : Z} (p : Path a b) (p' : Path a' b') (h : ∀ t, p t = p' t) (ha : a = a') (hb : b = b') :
    pq (N := N) p = eqToHom (congrArg AG.mk ha) ≫ pq p' ≫ eqToHom (congrArg AG.mk hb.symm) := by
  subst ha hb
  rw [show p = p' from Path.ext (funext h)]; simp

theorem pq_refl {a b : Z} (p : Path a b) (h : ∀ t, p t = a) (ha : a = b) : pq (N := N) p = eqToHom (congrArg AG.mk ha) := by
  subst ha
  rw [show p = Path.refl a from Path.ext (funext h), eqToHom_refl]
  have h1 := pa_comp (N := N) (𝟙 (FundamentalGroupoid.mk a)) (𝟙 (FundamentalGroupoid.mk a))
  rw [Category.comp_id] at h1
  have h2 : pa (N := N) (𝟙 (FundamentalGroupoid.mk a)) = 𝟙 _ := by
    have h3 : pa (N := N) (𝟙 (FundamentalGroupoid.mk a)) ≫ 𝟙 _ = pa (𝟙 (FundamentalGroupoid.mk a)) ≫ pa (𝟙 (FundamentalGroupoid.mk a)) := by rw [Category.comp_id]; exact h1
    exact ((cancel_epi _).1 h3).symm
  exact h2

theorem mp_pq {X : Type} [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X] (F : C(X, Z)) (hF : Eqv N F) {a b : X} (p : Path a b) : mp F hF (pq p) = pq (p.map F.continuous) := by
  refine (fm_pa F hF _).trans (congrArg pa ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

theorem ta_pq (n : N) {a b a' b' : Z} (p : Path a b) (p' : Path a' b') (ha : a' = n • a) (hb : b' = n • b) (h : ∀ t, p' t = n • p t) : ta n a' a ha ≫ pq p = pq p' ≫ ta n b' b hb := by
  subst ha hb
  refine ta_pa n _ _ _ rfl rfl _ ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [show p' = p.map (continuous_const_smul n) from Path.ext (funext h)]; rfl

theorem tk_smul (n : N) {a b a' b' : Z} (p : Path a b) (p' : Path a' b') (h : ∀ t, p' t = n • p t) (t : unitInterval) : tk p' t = n • tk p t := by
  have h0 : a' = n • a := by rw [← p'.source, h, p.source]
  have h1 : b' = n • b := by rw [← p'.target, h, p.target]
  subst h0 h1
  rw [tk, tk, Path.trans_apply, Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact h _
  · rfl

theorem tk_cst {a b : Z} (p : Path a b) (h : ∀ t, p t = a) (t : unitInterval) : tk p t = a := by
  have h1 : a = b := by rw [← h 1, p.target]
  subst h1
  rw [show p = Path.refl a from Path.ext (funext h), tk_refl]; rfl

end pth

theorem sqalg {C : Type} [Category.{0} C] {A B A' B' x x' z z' : C} (tA : A ⟶ x) (tA' : A' ⟶ x') (tB : B ⟶ z) (tB' : B' ⟶ z') [IsIso tA] [IsIso tA'] [IsIso tB] [IsIso tB'] (p : A ⟶ B) (p' : A' ⟶ B') (gA : A ⟶ A') (gB : B ⟶ B') (cA : x ⟶ x') (cB : z ⟶ z')
    (a1 : tA ≫ cA = gA ≫ tA') (a2 : tB ≫ cB = gB ≫ tB') (a3 : (inv tA ≫ p ≫ tB) ≫ cB = cA ≫ inv tA' ≫ p' ≫ tB') : p ≫ gB = gA ≫ p' := by
  have h1 : cA = inv tA ≫ gA ≫ tA' := by rw [← a1, IsIso.inv_hom_id_assoc]
  rw [h1] at a3
  simp only [Category.assoc, a2, IsIso.hom_inv_id_assoc] at a3
  rw [cancel_epi (inv tA)] at a3
  rw [← cancel_mono tB', Category.assoc, Category.assoc]; exact a3

section pres

variable {N X : Type} [Group N] [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} [RelCWComplex (univ : Set X) S] {a : CellAct N S} {V J : Type} (G : GD a V J) {P : Type} (s : P → S)

/-- the points of the nodes -/
def GD.nd : V ⊕ P → X := Sum.elim (fun v => map 0 (G.rV v) (0 : Fin 0 → ℝ)) (fun k => (s k : X))

/-- prescribed values at the nodes give well-defined values at their translates -/
theorem GD.wd {T : Type} [MulAction N T] (g : S → T) (hg : ∀ (n : N) (x : S) (h : n • (x : X) ∈ S), g ⟨n • (x : X), h⟩ = n • g x) (u : V ⊕ P → T) (hu : ∀ k, u (inr k) = g (s k)) {n n' : N} {q q' : V ⊕ P} (h : n • G.nd s q = n' • G.nd s q') : n • u q = n' • u q' := by
  rcases q with v | k <;> rcases q' with v' | k'
  · obtain ⟨rfl, rfl⟩ := G.p0_inj h; rfl
  · exact (G.p0_S n v (h ▸ a.inv n' _ (s k').2)).elim
  · exact (G.p0_S n' v' (h ▸ a.inv n _ (s k).2)).elim
  · rw [hu, hu, ← hg n (s k) (a.inv n _ (s k).2), ← hg n' (s k') (a.inv n' _ (s k').2)]
    exact congrArg g (Subtype.ext h)

/-- the parameter of an edge -/
def pr1 (y : Fin 1 → ℝ) : unitInterval := projIcc 0 1 zero_le_one ((y 0 + 1) / 2)

theorem pr1_c : Continuous pr1 := continuous_projIcc.comp (by fun_prop)

/-- the path along a cell of dimension one -/
def ew (c : cell (univ : Set X) 1) : Path (map 1 c (fun _ => (-1 : ℝ))) (map 1 c (fun _ => (1 : ℝ))) where
  toFun t := map 1 c (fun _ => 2 * (t : ℝ) - 1)
  continuous_toFun := (continuousOn 1 c).comp_continuous (by fun_prop) fun t => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [t.2.1, t.2.2]
  source' := by congr 1; ext i; simp
  target' := by congr 1; ext i; norm_num

theorem b1_abs {y : Fin 1 → ℝ} (hy : y ∈ closedBall (0 : Fin 1 → ℝ) 1) : -1 ≤ y 0 ∧ y 0 ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hy
  exact abs_le.1 (hy 0)

theorem ew_pr (c : cell (univ : Set X) 1) {y : Fin 1 → ℝ} (hy : y ∈ closedBall (0 : Fin 1 → ℝ) 1) : ew c (pr1 y) = map 1 c y := by
  obtain ⟨h1, h2⟩ := b1_abs hy
  change map 1 c _ = _
  congr 1; ext i
  rw [pr1, coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith), Subsingleton.elim i 0]; ring

theorem s1_cases {y : Fin 1 → ℝ} (hy : y ∈ sphere (0 : Fin 1 → ℝ) 1) : (y = (fun _ => -1) ∧ pr1 y = 0) ∨ (y = (fun _ => 1) ∧ pr1 y = 1) := by
  have h0 : |y 0| = 1 := by
    rw [mem_sphere_zero_iff_norm] at hy
    rw [← hy]; refine le_antisymm (norm_le_pi_norm y 0) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)
    rw [Subsingleton.elim i 0]; rfl
  rcases (abs_eq zero_le_one).1 h0 with h | h
  · refine Or.inr ⟨funext fun i => by rw [Subsingleton.elim i 0, h], Subtype.ext ?_⟩
    rw [pr1, h, coe_projIcc]; norm_num
  · refine Or.inl ⟨funext fun i => by rw [Subsingleton.elim i 0, h], Subtype.ext ?_⟩
    rw [pr1, h, coe_projIcc]; norm_num

theorem GD.node (hs : ∀ x : S, ∃ (n : N) (k : P), (x : X) = n • (s k : X)) {x : X} (hx : x ∈ Sk (univ : Set X) 1) : ∃ (n : N) (q : V ⊕ P), x = n • G.nd s q := by
  obtain h | ⟨n, v, h⟩ := G.sk1 hx
  · obtain ⟨n, k, hk⟩ := hs ⟨x, h⟩; exact ⟨n, inr k, hk⟩
  · exact ⟨n, inl v, h⟩

include G in
set_option maxHeartbeats 1600000 in
/-- **A free relative graph has a presentation.** -/
theorem GD.pres [Nonempty P] (hd : ∀ n ≥ 2, IsEmpty (cell (univ : Set X) n)) (hs : ∀ x : S, ∃ (n : N) (k : P), (x : X) = n • (s k : X)) : ∃ y : Sys N V P J, Nonempty (Pres S s y) := by
  classical
  have sm : ∀ ε : ℝ, |ε| = 1 → (fun _ => ε) ∈ sphere (0 : Fin 1 → ℝ) 1 := fun ε h => by
    rw [mem_sphere_zero_iff_norm]; refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => h.le) ?_
    rw [← h]; exact norm_le_pi_norm (fun _ : Fin 1 => ε) 0
  have hA := fun j => G.node s hs (cell_sph 1 (G.rJ j) (sm (-1) (by norm_num)))
  have hB := fun j => G.node s hs (cell_sph 1 (G.rJ j) (sm 1 (by norm_num)))
  choose nA qA hA using hA
  choose nB qB hB using hB
  let e : ∀ j, (AG.mk (G.nd s (qA j)) : AG N X) ⟶ AG.mk (G.nd s (qB j)) := fun j => inv (ta (nA j) _ _ (hA j)) ≫ pq (ew (G.rJ j)) ≫ ta (nB j) _ _ (hB j)
  refine ⟨⟨qA, qB, fun j => lb (e j)⟩, ⟨⟨G.nd s, fun _ => rfl, e, fun _ => rfl, ?_, ?_⟩⟩⟩
  · intro Z _ _ _ g hg u hu p hp
    have h1 : ∀ j, ∃ ρ : Path (nA j • u (qA j)) (nB j • u (qB j)), pq ρ = ta (nA j) _ (u (qA j)) rfl ≫ p j ≫ inv (ta (nB j) _ (u (qB j)) rfl) := fun j => pq_ex _ (by
      rw [lb_comp, lb_comp, lb_inv, hp, lb_ta, lb_ta]; change nA j * (lb (inv _ ≫ _ ≫ _) * _) = 1
      rw [lb_comp, lb_comp, lb_inv, lb_ta, lb_ta, lb_pq]; group)
    choose ρ hρ using h1
    have hW := @GD.wd N X _ _ _ _ _ S _ a V J G P s Z _ g hg u hu
    have hbd : ∀ j, ∀ y ∈ sphere (0 : Fin 1 → ℝ) 1, ∀ (n : N) (q : V ⊕ P), map 1 (G.rJ j) y = n • G.nd s q → ρ j (pr1 y) = n • u q := fun j y hy n q h => by
      obtain ⟨rfl, h2⟩ | ⟨rfl, h2⟩ := s1_cases hy
      · rw [h2, (ρ j).source]; exact hW ((hA j).symm.trans h)
      · rw [h2, (ρ j).target]; exact hW ((hB j).symm.trans h)
    obtain ⟨k0⟩ := (inferInstance : Nonempty P)
    obtain ⟨F, f1, f2, f3, f4⟩ := G.ext1 hd (u (inr k0)) g g.continuous hg (fun v => u (inl v)) (fun j y => ρ j (pr1 y)) (fun j => ((ρ j).continuous.comp pr1_c).continuousOn) (fun j y hy x hx => by
      obtain ⟨n, k, hk⟩ := hs x
      rw [hbd j y hy n (inr k) (hx.trans hk), hu, ← hg n (s k) (hk ▸ x.2)]; exact congrArg g (Subtype.ext hk.symm)) (fun j y hy n v h => hbd j y hy n (inl v) h)
    have f5 : ∀ q, F (G.nd s q) = u q := fun q => by rcases q with v | k; · exact f3 v
                                                     · exact (f2 (s k)).trans (hu k).symm
    refine ⟨F, f1, fun q => eqToHom (congrArg AG.mk (f5 q)), ⟨f2, fun q => lb_eq _, fun k h => rfl⟩, fun j => ?_⟩
    have a1 : ∀ t, (ew (G.rJ j)).map F.continuous t = ρ j t := fun t => by
      have h1 : (fun _ => 2 * (t : ℝ) - 1) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [t.2.1, t.2.2]
      refine (f4 j _ h1).trans (congrArg (ρ j) (Subtype.ext ?_))
      rw [pr1, coe_projIcc, min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith [t.2.1])]; ring
    have hA' : F (map 1 (G.rJ j) fun _ => -1) = nA j • u (qA j) := by rw [hA j, f1, f5]
    have hB' : F (map 1 (G.rJ j) fun _ => 1) = nB j • u (qB j) := by rw [hB j, f1, f5]
    change mp F f1 (inv _ ≫ _ ≫ _) ≫ _ = _
    rw [mp_comp, mp_comp, mp_inv, mp_ta, mp_ta, mp_pq, pq_eq _ (ρ j) a1 hA' hB', hρ, Category.assoc, IsIso.inv_comp_eq, ← Category.assoc _ _ (p j), ta_eq _ _ _ _ _ _ rfl hA' (f5 _)]
    simp only [Category.assoc]
    rw [ta_eq _ _ _ _ _ _ rfl hB' (f5 _)]
    simp
  · intro Z _ _ _ F F' hF hF' c hc hs'
    have hΓ : ∀ q, ∃ Γ : Path (F (G.nd s q)) (F' (G.nd s q)), pq Γ = c q ∧ ∀ k, q = inr k → ∀ t, Γ t = F (G.nd s q) := fun q => by
      rcases q with v | k
      · obtain ⟨p, hp⟩ := pq_ex (c (inl v)) (hc.h1 _)
        exact ⟨p, hp, fun k h => by simp at h⟩
      · have h1 : F (G.nd s (inr k)) = F' (G.nd s (inr k)) := hc.hS (s k)
        let p : Path (F (G.nd s (inr k))) (F' (G.nd s (inr k))) := (Path.refl _).cast rfl h1.symm
        exact ⟨p, by rw [pq_refl p (fun _ => rfl) h1, hc.hP k h1], fun _ _ _ => rfl⟩
    choose Γ g1 g2 using hΓ
    let g0 : S → C(unitInterval, Z) := fun x => ContinuousMap.const _ (F x)
    have hg0 : Continuous g0 := ContinuousMap.continuous_const'.comp (F.continuous.comp continuous_subtype_val)
    have hg0e : ∀ (n : N) (x : S) (h : n • (x : X) ∈ S), g0 ⟨n • (x : X), h⟩ = n • g0 x := fun n x h => ContinuousMap.ext fun t => hF n x
    let U : V ⊕ P → C(unitInterval, Z) := fun q => (tk (Γ q)).toContinuousMap
    have hU : ∀ k, U (inr k) = g0 (s k) := fun k => ContinuousMap.ext fun t => tk_cst _ (g2 (inr k) k rfl) t
    have hW := @GD.wd N X _ _ _ _ _ S _ a V J G P s (C(unitInterval, Z)) _ g0 hg0e U hU
    let γA : ∀ j, Path (F (map 1 (G.rJ j) fun _ => -1)) (F' (map 1 (G.rJ j) fun _ => -1)) := fun j => ((Γ (qA j)).map (continuous_const_smul (nA j))).cast (by rw [hA j, hF]) (by rw [hA j, hF'])
    let γB : ∀ j, Path (F (map 1 (G.rJ j) fun _ => 1)) (F' (map 1 (G.rJ j) fun _ => 1)) := fun j => ((Γ (qB j)).map (continuous_const_smul (nB j))).cast (by rw [hB j, hF]) (by rw [hB j, hF'])
    have hK : ∀ j, ∃ K : C(unitInterval × unitInterval, Z), (∀ t, K (0, t) = F (ew (G.rJ j) t)) ∧ (∀ t, K (1, t) = F' (ew (G.rJ j) t)) ∧ (∀ t, K (t, 0) = nA j • U (qA j) t) ∧ ∀ t, K (t, 1) = nB j • U (qB j) t := fun j => by
      have a1 := ta_pq (N := N) (nA j) (Γ (qA j)) (γA j) (by rw [hA j, hF]) (by rw [hA j, hF']) (fun _ => rfl)
      have a2 := ta_pq (N := N) (nB j) (Γ (qB j)) (γB j) (by rw [hB j, hF]) (by rw [hB j, hF']) (fun _ => rfl)
      have a3 := hs' j
      change mp F hF (inv _ ≫ _ ≫ _) ≫ _ = _ ≫ mp F' hF' (inv _ ≫ _ ≫ _) at a3
      rw [mp_comp, mp_comp, mp_comp, mp_comp, mp_inv, mp_inv, mp_ta, mp_ta, mp_ta, mp_ta, mp_pq, mp_pq] at a3
      dsimp only at a3
      rw [← g1, ← g1] at a3
      obtain ⟨K, k1, k2, k3, k4⟩ := fill ((ew (G.rJ j)).map F.continuous) ((ew (G.rJ j)).map F'.continuous) (γA j) (γB j) (pq_hom (N := N) (by
        rw [pq_trans, pq_trans]
        exact sqalg _ _ _ _ _ _ _ _ _ _ a1 a2 a3))
      exact ⟨K, k1, k2, fun t => (k3 t).trans (tk_smul _ _ _ (fun _ => rfl) t), fun t => (k4 t).trans (tk_smul _ _ _ (fun _ => rfl) t)⟩
    choose K k1 k2 k3 k4 using hK
    let Φ : J → (Fin 1 → ℝ) → C(unitInterval, Z) := fun j y => ⟨fun t => K j (t, pr1 y), by fun_prop⟩
    have cΦ : ∀ j, Continuous (Φ j) := fun j => by
      have h1 : Continuous fun p : (Fin 1 → ℝ) × unitInterval => K j (p.2, pr1 p.1) := (K j).continuous.comp (continuous_snd.prodMk (pr1_c.comp continuous_fst))
      exact (ContinuousMap.curry ⟨_, h1⟩).continuous
    have hbd : ∀ j, ∀ y ∈ sphere (0 : Fin 1 → ℝ) 1, ∀ (n : N) (q : V ⊕ P), map 1 (G.rJ j) y = n • G.nd s q → Φ j y = n • U q := fun j y hy n q h => by
      obtain ⟨rfl, h2⟩ | ⟨rfl, h2⟩ := s1_cases hy
      · rw [← hW ((hA j).symm.trans h)]; exact ContinuousMap.ext fun t => by change K j (t, pr1 _) = _; rw [h2, k3]; rfl
      · rw [← hW ((hB j).symm.trans h)]; exact ContinuousMap.ext fun t => by change K j (t, pr1 _) = _; rw [h2, k4]; rfl
    obtain ⟨k0⟩ := (inferInstance : Nonempty P)
    obtain ⟨H, f1, f2, f3, f4⟩ := G.ext1 hd (U (inr k0)) g0 hg0 hg0e (fun v => U (inl v)) Φ (fun j => (cΦ j).continuousOn) (fun j y hy x hx => by
      obtain ⟨n, k, hk⟩ := hs x
      rw [hbd j y hy n (inr k) (hx.trans hk), hU, ← hg0e n (s k) (hk ▸ x.2)]; exact congrArg g0 (Subtype.ext hk.symm)) (fun j y hy n v h => hbd j y hy n (inl v) h)
    have hx2 : ∀ x : X, x ∈ Sk (univ : Set X) 2 := fun x => sub_skel (C := (univ : Set X)) (D := S) 2 hd (mem_univ x)
    have e0 : ∀ x, H x 0 = F x := fun x => by
      obtain h | ⟨n, v, rfl⟩ | ⟨n, j, y, hy, rfl⟩ := G.sk2 (hx2 x)
      · rw [f2 ⟨x, h⟩]; rfl
      · rw [f1, f3, hF]; exact congrArg (n • ·) (tk (Γ (inl v))).source
      · rw [f1, f4 j y hy, hF]; exact congrArg (n • ·) ((k1 j _).trans (congrArg F (ew_pr _ hy)))
    have e1 : ∀ x, H x 1 = F' x := fun x => by
      obtain h | ⟨n, v, rfl⟩ | ⟨n, j, y, hy, rfl⟩ := G.sk2 (hx2 x)
      · rw [f2 ⟨x, h⟩]; exact hc.hS ⟨x, h⟩
      · rw [f1, f3, hF']; exact congrArg (n • ·) (tk (Γ (inl v))).target
      · rw [f1, f4 j y hy, hF']; exact congrArg (n • ·) ((k2 j _).trans (congrArg F' (ew_pr _ hy)))
    exact ⟨⟨⟨fun p => H p.2 p.1, by fun_prop⟩, e0, e1⟩, fun g t x => congrArg (fun γ : C(unitInterval, Z) => γ t) (f1 g x)⟩

end pres

end N3REC

end

end PartRI

section PartRJ

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT CategoryTheory Sum

section orb

/-- representatives of the orbits of a free action on a finite type -/
theorem orb_reps {N C : Type} [Group N] [_root_.Finite N] [_root_.Finite C] (sm : N → C → C) (one : ∀ c, sm 1 c = c) (mul : ∀ g g' c, sm (g * g') c = sm g (sm g' c)) (free : ∀ g c, sm g c = c → g = 1) :
    ∃ (m : ℕ) (r : Fin m → C), (∀ c, ∃ n v, sm n (r v) = c) ∧ (∀ n n' v v', sm n (r v) = sm n' (r v') → n = n' ∧ v = v') ∧ Nat.card N * m = Nat.card C := by
  classical
  let s : Setoid C := { r := fun i j => ∃ g, sm g i = j
                        iseqv := ⟨fun i => ⟨1, one i⟩, fun {i j} ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, ← mul, inv_mul_cancel, one]⟩, fun {i j k} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [mul, h, h']⟩⟩ }
  have : _root_.Finite (Quotient s) := inferInstance
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  let r : Fin m → C := fun v => (e.symm v).out
  have h1 : ∀ c, ∃ n v, sm n (r v) = c := fun c => by
    obtain ⟨g, hg⟩ : ∃ g, sm g (Quotient.mk s c).out = c := Quotient.exact (Quotient.out_eq (Quotient.mk s c))
    exact ⟨g, e (Quotient.mk s c), by change sm g (e.symm (e _)).out = c; rw [e.symm_apply_apply]; exact hg⟩
  have h2 : ∀ n n' v v', sm n (r v) = sm n' (r v') → n = n' ∧ v = v' := fun n n' v v' h => by
    have h3 : v = v' := by
      have h4 : Quotient.mk s (r v) = Quotient.mk s (r v') := Quotient.sound ⟨n'⁻¹ * n, by rw [mul, h, ← mul, inv_mul_cancel, one]⟩
      have h5 : ∀ v, Quotient.mk s (r v) = e.symm v := fun v => Quotient.out_eq _
      rw [h5, h5] at h4; exact e.symm.injective h4
    subst h3
    have h4 := free (n'⁻¹ * n) (r v) (by rw [mul, h, ← mul, inv_mul_cancel, one])
    exact ⟨(inv_mul_eq_one.1 h4).symm, rfl⟩
  refine ⟨m, r, h1, h2, ?_⟩
  have h3 : Bijective (fun p : N × Fin m => sm p.1 (r p.2)) := ⟨fun p p' h => by obtain ⟨a, b⟩ := h2 _ _ _ _ h; exact Prod.ext a b, fun c => by obtain ⟨n, v, h⟩ := h1 c; exact ⟨(n, v), h⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h3), Nat.card_prod, Nat.card_fin]

theorem onE : ∀ m : ℕ, Nonempty (ON m ≃ Fin m)
  | 0 => ⟨(Equiv.equivEmpty _).symm⟩
  | m + 1 => by obtain ⟨e⟩ := onE m; exact ⟨(Equiv.optionCongr e).trans (finSuccEquiv m).symm⟩

variable {N X : Type} [Group N] [_root_.Finite N] [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} [RelCWComplex (univ : Set X) S] (a : CellAct N S)

theorem gd_ex [_root_.Finite (cell (univ : Set X) 0)] [_root_.Finite (cell (univ : Set X) 1)] :
    ∃ (n m : ℕ), Nonempty (GD a (ON n) (Fin m)) ∧ Nat.card N * n = Nat.card (cell (univ : Set X) 0) ∧ Nat.card N * m = Nat.card (cell (univ : Set X) 1) := by
  obtain ⟨n, r, h1, h2, h3⟩ := orb_reps (a.sm 0) (a.one 0) (a.mul 0) (a.free 0)
  obtain ⟨m, r', k1, k2, k3⟩ := orb_reps (a.sm 1) (a.one 1) (a.mul 1) (a.free 1)
  obtain ⟨e⟩ := onE n
  exact ⟨n, m, ⟨⟨fun v => r (e v), r', fun c => by obtain ⟨n, v, h⟩ := h1 c; exact ⟨n, e.symm v, by rw [e.apply_symm_apply, h]⟩, fun n n' v v' h => by obtain ⟨a, b⟩ := h2 _ _ _ _ h; exact ⟨a, e.injective b⟩, k1, k2⟩⟩, h3, k3⟩

end orb

section euler

variable {Z Z' : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)] [TopologicalSpace Z'] [T2Space Z'] [CWComplex (univ : Set Z')] [RelCWComplex.Finite (univ : Set Z')]

/-- **Homotopy equivalent finite graphs have the same Euler characteristic.** -/
theorem chi_eq (e : Z ≃ₕ Z') (h : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z) n)) (h' : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z') n)) :
    (Nat.card (cell (univ : Set Z) 0) : ℤ) - Nat.card (cell (univ : Set Z) 1) = (Nat.card (cell (univ : Set Z') 0) : ℤ) - Nat.card (cell (univ : Set Z') 1) := by
  have h1 := cwEulerChar_eq_finsum_finrank_singularHomology (univ : Set Z) (Homeomorph.Set.univ Z).symm.toHomotopyEquiv ℚ
  have h2 := cwEulerChar_eq_finsum_finrank_singularHomology (univ : Set Z') (e.trans (Homeomorph.Set.univ Z').symm.toHomotopyEquiv) ℚ
  have h3 := h1.trans h2.symm
  rw [cwEulerChar_eq_sum_range _ h, cwEulerChar_eq_sum_range _ h'] at h3
  simpa [Finset.sum_range_succ, sub_eq_add_neg] using h3

end euler

section incl

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)] (E : Subcomplex (univ : Set Z))

theorem pres_incl {N X : Type} [Group N] [TopologicalSpace X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} {y : Sys N Empty S Empty} (Q : Pres S id y) (hS : ∀ (n : N), ∀ x ∈ S, n • x ∈ S) : ∃ e : S ≃ₕ X, ∀ x, e x = x := by
  let _ : MulAction N S := { smul := fun n x => ⟨n • (x : X), hS n _ x.2⟩, one_smul := fun x => Subtype.ext (one_smul N (x : X)), mul_smul := fun n m x => Subtype.ext (mul_smul n m (x : X)) }
  have : ContinuousConstSMul N S := ⟨fun n => Continuous.subtype_mk ((continuous_const_smul n).comp continuous_subtype_val) _⟩
  let ι : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F, hF, c, hc, -⟩ := Q.ex S (ContinuousMap.id S) (fun n x h => Subtype.ext rfl) (fun q => q.elim (fun v => v.elim) id) (fun k => rfl) (fun j => j.elim) (fun j => j.elim)
  have hr : ∀ x : S, F x = x := hc.hS
  have h1 : Eqv N (ι.comp F) := fun n x => congrArg Subtype.val (hF n x)
  obtain ⟨H, -⟩ := Q.un X (ι.comp F) (ContinuousMap.id X) h1 (fun _ _ => rfl) (fun q => eqToHom (by
    rcases q with v | k
    · exact v.elim
    · rw [Q.hx]; exact congrArg AG.mk (congrArg Subtype.val (hr k)))) ⟨fun x => congrArg Subtype.val (hr x), fun q => lb_eq _, fun _ _ => rfl⟩ (fun j => j.elim)
  exact ⟨⟨ι, F, by rw [show F.comp ι = ContinuousMap.id S from ContinuousMap.ext hr], ⟨H⟩⟩, fun x => rfl⟩

/-- **An inclusion of connected graphs with the same Euler characteristic is a homotopy equivalence.** -/
theorem graph_incl (h : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z) n)) [PreconnectedSpace Z] (hE : (E : Set Z).Nonempty)
    (hχ : (Nat.card (E.I 0) : ℤ) - Nat.card (E.I 1) = Nat.card (cell (univ : Set Z) 0) - Nat.card (cell (univ : Set Z) 1)) : ∃ e : (E : Set Z) ≃ₕ Z, ∀ x, e x = x := by
  let _ : MulAction Unit Z := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul Unit Z := ⟨fun _ => continuous_id⟩
  have f0 : ∀ n, _root_.Finite (cell (univ : Set Z) n) := fun n => FiniteType.finite_cell (C := (univ : Set Z)) n
  let a : @CellAct Unit _ Z _ _ (E : Set Z) E.relCWComplex := @CellAct.mk Unit _ Z _ _ (E : Set Z) E.relCWComplex (fun _ _ c => c) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ h => h)
  have f1 : ∀ n, _root_.Finite (@cell Z _ (univ : Set Z) (E : Set Z) E.relCWComplex n) := fun n => (inferInstance : _root_.Finite {e : cell (univ : Set Z) n // e ∉ E.I n})
  have hc : ∀ n, Nat.card (cell (univ : Set Z) n) = Nat.card (E.I n) + Nat.card (@cell Z _ (univ : Set Z) (E : Set Z) E.relCWComplex n) := fun n => by
    classical
    rw [← Nat.card_congr (Equiv.sumCompl fun e => e ∈ E.I n), Nat.card_sum]; rfl
  obtain ⟨n, m, ⟨G⟩, k1, k2⟩ := @gd_ex Unit Z _ _ _ _ _ _ (E : Set Z) E.relCWComplex a (f1 0) (f1 1)
  have hnm : m = n := by
    rw [Nat.card_unique, one_mul] at k1 k2
    have := hc 0; have := hc 1; omega
  have : Nonempty (E : Set Z) := hE.to_subtype
  obtain ⟨y, ⟨Q⟩⟩ := @GD.pres Unit Z _ _ _ _ _ (E : Set Z) E.relCWComplex a (ON n) (Fin m) G (E : Set Z) id _ (fun n hn => ⟨fun c => (h n hn).false c.1⟩) (fun x => ⟨1, x, rfl⟩)
  obtain ⟨J', fJ, y', hJ, ⟨Q'⟩⟩ := elimAll n (Fin m) y Q
  have hJ' : IsEmpty J' := by
    rw [Nat.card_fin] at hJ
    exact (Finite.card_eq_zero_iff (α := J')).1 (by omega)
  obtain ⟨Q2⟩ := Q'.reJ (Equiv.equivEmpty J').symm
  exact pres_incl Q2 fun _ x hx => hx

/-- an injective map of lattices of equal rank with torsion-free cokernel is onto -/
theorem onto_of_tf {A B : Type} [AddCommGroup A] [AddCommGroup B] (r : ℕ) (eA : A ≃+ (Fin r → ℤ)) (eB : B ≃+ (Fin r → ℤ)) (φ : A →+ B) (hi : Injective φ) (ht : ∀ (n : ℤ) (b : B), n ≠ 0 → n • b ∈ φ.range → b ∈ φ.range) : Surjective φ := by
  intro b
  have : Module.Free ℤ A := Module.Free.of_equiv eA.symm.toIntLinearEquiv
  have : Module.Finite ℤ A := Module.Finite.equiv eA.symm.toIntLinearEquiv
  have : Module.Free ℤ B := Module.Free.of_equiv eB.symm.toIntLinearEquiv
  have : Module.Finite ℤ B := Module.Finite.equiv eB.symm.toIntLinearEquiv
  let R := LinearMap.range φ.toIntLinearMap
  have h0 : Module.finrank ℤ R = Module.finrank ℤ B := by
    rw [LinearMap.finrank_range_of_inj (f := φ.toIntLinearMap) hi, eA.toIntLinearEquiv.finrank_eq, eB.toIntLinearEquiv.finrank_eq]
  have : _root_.Finite (B ⧸ R) := Submodule.finiteQuotientOfFreeOfRankEq R h0
  have h1 : ((Nat.card (B ⧸ R) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h2 : ((Nat.card (B ⧸ R) : ℕ) : ℤ) • b ∈ φ.range := by
    have h3 : (Nat.card (B ⧸ R)) • (Submodule.Quotient.mk b : B ⧸ R) = 0 := card_nsmul_eq_zero'
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h3
    obtain ⟨x, hx⟩ := h3
    exact ⟨x, by rw [natCast_zsmul]; exact hx⟩
  exact ht _ b h1 h2

end incl

end N3REC

end

end PartRJ

section PartRK

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT CategoryTheory Sum

/-- the wedge of `r` spheres of dimension `q` -/
abbrev Wdg (r q : ℕ) : Type := TopCat.sphereWedge.{0} (fun _ : Fin r => q)

section incl

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)] (E : Subcomplex (univ : Set Z))

theorem sub_fin : @RelCWComplex.Finite _ _ (univ : Set (E : Set Z)) ∅ (@CWComplex.instRelCWComplex _ _ _ (@sbCW Z _ _ (E : Set Z) (CWComplex.Subcomplex.instCWComplex E))) :=
  @RelCWComplex.Finite.mk _ _ (univ : Set (E : Set Z)) ∅ (@CWComplex.instRelCWComplex _ _ _ (@sbCW Z _ _ (E : Set Z) (CWComplex.Subcomplex.instCWComplex E)))
    (@FiniteDimensional.mk _ _ (univ : Set (E : Set Z)) ∅ (@CWComplex.instRelCWComplex _ _ _ (@sbCW Z _ _ (E : Set Z) (CWComplex.Subcomplex.instCWComplex E))) (by
      filter_upwards [FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Z)) (D := ∅)] with n hn
      exact ⟨fun e : E.I n => hn.false e.1⟩))
    (@FiniteType.mk _ _ (univ : Set (E : Set Z)) ∅ (@CWComplex.instRelCWComplex _ _ _ (@sbCW Z _ _ (E : Set Z) (CWComplex.Subcomplex.instCWComplex E))) fun n => by
      have := FiniteType.finite_cell (C := (univ : Set Z)) (D := ∅) n
      exact (inferInstance : _root_.Finite (E.I n)))

theorem chi_sub (h : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z) n)) (e : (E : Set Z) ≃ₕ Z) :
    (Nat.card (E.I 0) : ℤ) - Nat.card (E.I 1) = Nat.card (cell (univ : Set Z) 0) - Nat.card (cell (univ : Set Z) 1) :=
  @chi_eq (E : Set Z) Z _ _ (@sbCW Z _ _ (E : Set Z) (CWComplex.Subcomplex.instCWComplex E)) (sub_fin E) _ _ _ _ e (fun n hn => ⟨fun e : E.I n => (h n hn).false e.1⟩) h

theorem preconn_of_wedge {Z : Type} [TopologicalSpace Z] {r q : ℕ} (hq : 1 ≤ q) (h : Nonempty (Z ≃ₕ Wdg r q)) : PathConnectedSpace Z := by
  obtain ⟨e⟩ := h
  exact ((ContinuousMap.HomotopyEquiv.isNConnected_space_iff e).2 (_root_.TopCat.isNConnected_sphereWedge_const (Fin r) hq)).pathConnectedSpace

theorem pi_of_wedge {Z : Type} [TopologicalSpace Z] {r q : ℕ} (h : Nonempty (Z ≃ₕ Wdg r q)) : ∀ k < q, ∀ z : Z, Subsingleton (HomotopyGroup (Fin k) Z z) := by
  obtain ⟨e⟩ := h
  intro k hk z
  exact ((ContinuousMap.HomotopyEquiv.isNConnected_space_iff e).2 (_root_.TopCat.isNConnected_sphereWedge_const (Fin r) (by omega : 1 ≤ q))).2 k (by omega) z

theorem ne_of_wedge {Z : Type} [TopologicalSpace Z] {r q : ℕ} (h : Nonempty (Z ≃ₕ Wdg r q)) : Nonempty Z := by
  obtain ⟨e⟩ := h
  have : Nonempty (Wdg r q) := inferInstance
  exact this.map e.symm

theorem eq_univ_of_zero (h : ∀ n ≥ 1, IsEmpty (cell (univ : Set Z) n)) (e : (E : Set Z) ≃ₕ Z) : (E : Set Z) = univ := by
  have f0 : ∀ n, _root_.Finite (cell (univ : Set Z) n) := fun n => FiniteType.finite_cell (C := (univ : Set Z)) n
  have h1 := chi_sub E (fun n hn => h n (by omega)) e
  have h2 : Nat.card (cell (univ : Set Z) 1) = 0 := by have := h 1 le_rfl; exact Nat.card_of_isEmpty
  have h3 : Nat.card (E.I 1) = 0 := by have := h 1 le_rfl; exact Nat.card_of_isEmpty
  have h4 : E.I 0 = univ := Set.eq_of_subset_of_ncard_le (subset_univ _) (by rw [h2, h3] at h1; rw [Set.ncard_univ, ← Nat.card_coe_set_eq]; omega) (Set.toFinite _)
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨n, i, hi⟩ : ∃ n, ∃ i : cell (univ : Set Z) n, z ∈ openCell n i := by
    have := CWComplex.iUnion_openCell_eq_complex (C := (univ : Set Z))
    have h5 : z ∈ ⋃ (n : ℕ) (j : cell (univ : Set Z) n), openCell n j := by rw [this]; trivial
    simpa using h5
  obtain rfl : n = 0 := by by_contra h6; exact (h n (by omega)).false i
  exact E.openCell_subset_of_mem (show i ∈ E.I 0 by rw [h4]; trivial) hi

/-- **An inclusion of subcomplexes of the same type is a homotopy equivalence**: both spaces are wedges of `r` spheres of dimension `q` and have no cells of dimension over `q`. -/
theorem incl_he (r q : ℕ) (h : ∀ n > q, IsEmpty (cell (univ : Set Z) n)) (hE : Nonempty ((E : Set Z) ≃ₕ Wdg r q)) (hZ : Nonempty (Z ≃ₕ Wdg r q)) : ∃ e : (E : Set Z) ≃ₕ Z, ∀ x, e x = x := by
  obtain ⟨eE⟩ := id hE
  obtain ⟨eZ⟩ := id hZ
  rcases Nat.lt_or_ge q 1 with h0 | h1
  · obtain rfl : q = 0 := by omega
    have hu := eq_univ_of_zero E (fun n hn => h n (by omega)) (eE.trans eZ.symm)
    exact ⟨((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ Z)).toHomotopyEquiv, fun x => rfl⟩
  rcases Nat.lt_or_ge q 2 with h2 | h2
  · obtain rfl : q = 1 := by omega
    have := preconn_of_wedge le_rfl hZ
    exact graph_incl E (fun n hn => h n (by omega)) (nonempty_coe_sort.1 (ne_of_wedge hE)) (chi_sub E (fun n hn => h n (by omega)) (eE.trans eZ.symm))
  have wE := wf_of_equiv r q h2 _ hE
  have wZ := wf_of_equiv r q h2 _ hZ
  have := wE.sc
  have := wZ.sc
  have c1 : CWType Z := inferInstance
  have c2 : CWType (E : Set Z) := @CWType.of_cwComplex Z _ _ (E : Set Z) (CWComplex.Subcomplex.instCWComplex E)
  let ι : C((E : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have h3 : (univ : Set Z) ⊆ @Sk Z _ _ univ (E : Set Z) E.relCWComplex (q + 1) := @sub_skel Z _ _ univ _ E.relCWComplex (q + 1) (fun m hm => ⟨fun e => (h m (by omega)).false e.1⟩)
  have h4 : @Sk Z _ _ univ (E : Set Z) E.relCWComplex 0 = (E : Set Z) := by
    change ((@skeletonLT Z _ _ univ (E : Set Z) E.relCWComplex ((0 : ℕ) : ℕ∞) : Set Z)) = _
    rw [Nat.cast_zero]; exact @skeletonLT_zero_eq_base Z _ univ (E : Set Z) _ E.relCWComplex
  have h5 : ∀ {A B : Set Z} (hA : A = (E : Set Z)) (hB : B = univ) (h : A ⊆ B), (∀ z : Hp (q + 1) h, z = 0) → TF (Hp q h) →
      (∀ z : Hp (q + 1) (subset_univ (E : Set Z)), z = 0) ∧ TF (Hp q (subset_univ (E : Set Z))) := by
    intro A B hA hB h p1 p2
    subst hA; subst hB; exact ⟨p1, p2⟩
  obtain ⟨z1, t1⟩ := h5 h4 (h3.antisymm' (subset_univ _)) (@skm Z _ _ univ _ E.relCWComplex 0 (q + 1) (Nat.zero_le _)) (@sk_zero_of Z _ _ univ _ E.relCWComplex 0 (q + 1) (q + 1) (Nat.zero_le _) (Or.inr le_rfl) _) (@base_tf Z _ _ univ _ E.relCWComplex q _)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_singularHomologyMap_int ι fun k hk => by
    change Bijective (hh k ι)
    by_cases hkq : k = q
    · subst hkq
      refine (br_bij_iff k (Homeomorph.refl (E : Set Z)) (Homeomorph.Set.univ Z).symm ι id continuousOn_id (fun x _ => mem_univ x) (fun z => rfl)).1 ?_
      change Bijective (ic k (empty_subset (E : Set Z)) (empty_subset univ) (subset_univ _) subset_rfl)
      have i1 : Injective (ic k (empty_subset (E : Set Z)) (empty_subset univ) (subset_univ _) subset_rfl) := (injective_iff_map_eq_zero _).2 fun z hz => by
        obtain ⟨w, hw⟩ := (ex_in k (empty_subset (E : Set Z)) (subset_univ _) z).1 hz
        rw [← hw, z1 w, map_zero]
      obtain ⟨uE⟩ := wE.top
      obtain ⟨uZ⟩ := wZ.top
      refine ⟨i1, onto_of_tf r ((AddEquiv.ofBijective _ (br_bij k (Homeomorph.refl (E : Set Z)))).symm.trans uE) ((AddEquiv.ofBijective _ (br_bij k (Homeomorph.Set.univ Z).symm)).symm.trans uZ) _ i1 fun n b hn hb => ?_⟩
      refine (ex_tot k (empty_subset (E : Set Z)) (subset_univ _) b).1 (t1 n _ hn ?_)
      rw [← map_zsmul]
      exact (ex_tot k (empty_subset (E : Set Z)) (subset_univ _) (n • b)).2 hb
    · exact ⟨fun a b _ => (wE.zero k (by omega) hkq a).trans (wE.zero k (by omega) hkq b).symm, fun b => ⟨0, (map_zero _).trans (wZ.zero k (by omega) hkq b).symm⟩⟩
  exact ⟨e, fun x => congrArg (fun t : C((E : Set Z), Z) => t x) he⟩

end incl

section data

variable {G : Type} [Group G] [Finite G] {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] (c : NCW G X)

/-- **The hypotheses of the recognition theorem** for a finite group: `X^H` has no cell of dimension `δ H` or more, and it is a wedge of `b (δ H)` spheres of dimension `δ H - 1`
when `δ H > 0`. -/
structure RecD (δ : Subgroup G → ℕ) (b : ℕ → ℕ) : Prop where
  dim : ∀ (H : Subgroup G) (n : ℕ) (e : cell (univ : Set X) n), H ≤ cst c e → n < δ H
  wed : ∀ H : Subgroup G, 0 < δ H → Nonempty (Fx H X ≃ₕ Wdg (b (δ H)) (δ H - 1))

variable {c} {δ : Subgroup G → ℕ} {b : ℕ → ℕ}

theorem cell_of (c : NCW G X) (x : X) : ∃ n, ∃ e : cell (univ : Set X) n, MulAction.stabilizer G x = cst c e := by
  have h1 : x ∈ (univ : Set X) := mem_univ _
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] at h1
  obtain ⟨n, h2⟩ := mem_iUnion.1 h1
  obtain ⟨e, y, hy, hxy⟩ := mem_iUnion.1 h2
  exact ⟨n, e, by rw [← hxy, stab_cell c e hy]⟩

theorem RecD.emp (R : RecD c δ b) {H : Subgroup G} (h : δ H = 0) : Fx H X = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
  obtain ⟨n, e, he⟩ := cell_of c x
  have := R.dim H n e (he ▸ mem_Fx.1 hx)
  omega

/-- the fixed set of a larger subgroup as a subcomplex of `X^H` -/
def fxJ (c : NCW G X) (H J : Subgroup G) (hJ : H ≤ J) : @Subcomplex _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) :=
  @Subcomplex.mk _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) (Subtype.val ⁻¹' Fx J X) (fun n => {e | J ≤ cst c (upc c H e).1})
      ((Fx_closed J).preimage continuous_subtype_val) (by
        rw [empty_union]
        ext x
        simp only [mem_iUnion]
        constructor
        · rintro ⟨n, ⟨e, he⟩, y, hy, rfl⟩
          refine mem_Fx.2 ?_
          rw [upc_map c H e (ball_subset_closedBall hy), stab_cell c _ hy]; exact he
        · intro hx
          have h1 : x.1 ∈ (univ : Set X) := mem_univ _
          rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] at h1
          obtain ⟨n, h2⟩ := mem_iUnion.1 h1
          obtain ⟨e, y, hy, hxy⟩ := mem_iUnion.1 h2
          have h3 : J ≤ MulAction.stabilizer G x.1 := mem_Fx.1 hx
          rw [← hxy, stab_cell c e hy] at h3
          exact ⟨n, ⟨dnc c H e (hJ.trans h3), h3⟩, y, hy, Subtype.ext ((upc_map c H _ (ball_subset_closedBall hy)).trans hxy)⟩)

def fxJh {H J : Subgroup G} (hJ : H ≤ J) : Fx J X ≃ₜ (Subtype.val ⁻¹' Fx J X : Set (Fx H X)) where
  toFun x := ⟨⟨x.1, Fx_anti hJ x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The inclusion of the fixed set of a larger subgroup with the same dimension is a homotopy equivalence.** -/
theorem RecD.incl [RelCWComplex.Finite (univ : Set X)] (R : RecD c δ b) {H J : Subgroup G} (hJ : H ≤ J) (hd : δ J = δ H) (h0 : 0 < δ H) : ∃ e : Fx J X ≃ₕ Fx H X, ∀ x, (e x : X) = x := by
  obtain ⟨u⟩ := R.wed J (hd ▸ h0)
  rw [hd] at u
  obtain ⟨e, he⟩ := @incl_he (Fx H X) _ _ (cwF c H) (finF c H) (fxJ c H J hJ) (b (δ H)) (δ H - 1) (fun n hn => ⟨fun e => by have := R.dim H n (upc c H e).1 (upc c H e).2; omega⟩)
    ⟨(fxJh hJ).symm.toHomotopyEquiv.trans u⟩ (R.wed H h0)
  exact ⟨(fxJh hJ).toHomotopyEquiv.trans e, fun x => congrArg Subtype.val (he (fxJh hJ x))⟩

end data

section freeext

variable {N X T : Type} [Group N] [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] {S : Set X} [RelCWComplex (univ : Set X) S] (a : CellAct N S)
  [TopologicalSpace T] [MulAction N T] [ContinuousConstSMul N T]

include a in
/-- **Extension over free cells** of dimension at most `q` into a space whose homotopy groups vanish below `q`. -/
theorem free_ext [Nonempty T] (q : ℕ) (hT : ∀ k < q, ∀ t : T, Subsingleton (HomotopyGroup (Fin k) T t)) (hd : ∀ n > q, IsEmpty (cell (univ : Set X) n)) (g : C(S, T))
    (hg : ∀ (n : N) (x : X) (hx : x ∈ S) (hx' : n • x ∈ S), g ⟨n • x, hx'⟩ = n • g ⟨x, hx⟩) : ∃ F : C(X, T), (∀ (n : N) x, F (n • x) = n • F x) ∧ ∀ x : S, F x = g x := by
  classical
  obtain ⟨t0⟩ := id (inferInstance : Nonempty T)
  let F0 : X → T := fun x => if h : x ∈ S then g ⟨x, h⟩ else t0
  have hF0 : ∀ x (h : x ∈ S), F0 x = g ⟨x, h⟩ := fun x h => dite_eq_left h
  obtain ⟨F, F1, F2, -⟩ := a.eca.ece (fun _ _ => True) (fun _ _ _ _ => trivial) F0
    (by rw [continuousOn_iff_continuous_domRestrict]; exact g.continuous.congr fun x => (hF0 x.1 x.2).symm)
    (fun n x hx => by rw [hF0 x hx, hF0 _ (a.inv n x hx)]; exact hg n x hx _) (fun _ _ => trivial) (q + 1) (sub_skel (q + 1) fun n hn => hd n (by omega))
    (fun n j F e1 e2 _ _ => by
      have hn : n ≤ q := by by_contra h; exact (hd n (by omega)).false j
      obtain ⟨ψ, p1, p2⟩ := sph_ext q hT n hn (fun y => F (map n j y)) (e1.comp ((continuousOn n j).mono sphere_subset_closedBall) fun y hy => cell_sph n j hy)
      exact ⟨ψ, p1, p2, fun y _ => ⟨fun g hg => by rw [a.free n g j hg, one_smul], trivial⟩⟩)
  exact ⟨F, F1, fun x => (F2 x.1 x.2).trans (hF0 x.1 x.2)⟩

theorem free_extN {Z : Type} [TopologicalSpace Z] [T2Space Z] [MulAction N Z] [ContinuousConstSMul N Z] [CWComplex (univ : Set Z)] (c : NCW N Z) (s : c.Sub) (hf : s.Free)
    [Nonempty T] (q : ℕ) (hT : ∀ k < q, ∀ t : T, Subsingleton (HomotopyGroup (Fin k) T t)) (hd : ∀ n > q, IsEmpty (cell (univ : Set Z) n)) (g : C((s.S : Set Z), T))
    (hg : ∀ (n : N) (x : Z) (hx : x ∈ (s.S : Set Z)) (hx' : n • x ∈ (s.S : Set Z)), g ⟨n • x, hx'⟩ = n • g ⟨x, hx⟩) : ∃ F : C(Z, T), (∀ (n : N) x, F (n • x) = n • F x) ∧ ∀ x : (s.S : Set Z), F x = g x :=
  @free_ext N Z T _ _ _ _ _ (s.S : Set Z) s.S.relCWComplex (s.cellAct hf) _ _ _ _ q hT (fun n hn => ⟨fun e => (hd n hn).false e.1⟩) g hg

end freeext

section stage

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c : NCW G X) (c' : NCW G Y) (H : Subgroup G)

include c c' in
/-- the stage in the terms of `X^H` as a complex with an action of the normalizer quotient, with the homotopy equivalences on the larger subgroups -/
theorem stage_of2 [Nonempty Y]
    (h : ∀ g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))),
      (∀ (n : Nq H) (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))) (hx' : n • x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (g ⟨n • x, hx'⟩ : Fx H Y) = n • (g ⟨x, hx⟩ : Fx H Y)) →
      (∀ (J : Subgroup G) (hJ : H < J), ∃ e : Fx J X ≃ₕ Fx J Y, ∀ x : Fx J X, (e x : Y) = (g ⟨⟨x.1, Fx_anti hJ.le x.2⟩, Fx_sub_Sg hJ x.2⟩ : Fx H Y).1) →
      ∃ f : C(Fx H X, Fx H Y), (∀ (n : Nq H) (x : Fx H X), f (n • x) = n • f x) ∧ (∀ x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), f x = g x) ∧ ∃ e : Fx H X ≃ₕ Fx H Y, e.toFun = f) :
    StOK X Y H := by
  classical
  intro f hc he hJ
  have hm1 : MapsTo f (Sg H X) (Sg H Y) := fun x hx => lt_of_lt_of_le hx (mem_Fx.1 ((hJ _ hx).maps (mem_Fx.2 le_rfl)))
  let g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))) :=
    ⟨fun x => ⟨⟨f x.1.1, Sg_sub (hm1 x.2)⟩, hm1 x.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact hc.comp_continuous (by fun_prop) fun x => x.2⟩
  obtain ⟨F, F1, F2, ⟨e, F3⟩⟩ := h g (by
    intro n x hx hx'
    induction n using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (he n.1 n.2 x.1 hx)) (fun J hJ' => (hJ J hJ').imp fun e he x => he x)
  let F' : X → Y := fun x => if h : x ∈ Fx H X then (F ⟨x, h⟩ : Y) else f x
  have hF' : ∀ x (h : x ∈ Fx H X), F' x = F ⟨x, h⟩ := fun x h => dite_eq_left h
  refine ⟨F', fun n hn x hx => ?_, fun x hx => ?_, e, fun x => ?_⟩
  · rw [hF' x hx, hF' _ (mk_norm H hn hx)]
    exact congrArg Subtype.val (F1 (QuotientGroup.mk ⟨n, hn⟩) ⟨x, hx⟩)
  · rw [hF' x (Sg_sub hx)]
    exact congrArg Subtype.val (F2 ⟨⟨x, Sg_sub hx⟩, hx⟩)
  · rw [hF' x x.2, ← F3]

/-- the stage of dimension zero -/
theorem stage0 (hX : Fx H X = ∅) (hY : Fx H Y = ∅) : StOK X Y H := fun f _ _ _ => by
  have h1 : IsEmpty (Fx H X) := isEmpty_coe_sort.2 hX
  have h2 : IsEmpty (Fx H Y) := isEmpty_coe_sort.2 hY
  exact ⟨f, fun g _ x hx => (h1.false ⟨x, hx⟩).elim, fun _ _ => rfl, (Homeomorph.empty (X := Fx H X) (Y := Fx H Y)).toHomotopyEquiv, fun x => (h1.false x).elim⟩

variable {c c'} {δ : Subgroup G → ℕ} {b : ℕ → ℕ}

end stage

end N3REC

end

end PartRK

section PartRL

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT N3CANC CategoryTheory Sum AlgebraicTopology

section euler2

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)]

theorem fin_of_zero (h : ∀ n ≥ 1, IsEmpty (cell (univ : Set Z) n)) : _root_.Finite Z := by
  have := FiniteType.finite_cell (C := (univ : Set Z)) (D := ∅) 0
  choose n i y hy hx using fun z : Z => (by
    have h5 : z ∈ ⋃ (n : ℕ) (j : cell (univ : Set Z) n), openCell n j := by rw [CWComplex.iUnion_openCell_eq_complex]; trivial
    simpa [openCell] using h5 : ∃ n, ∃ i : cell (univ : Set Z) n, ∃ y ∈ ball (0 : Fin n → ℝ) 1, map n i y = z)
  have hn : ∀ z, n z = 0 := fun z => by by_contra h6; exact (h (n z) (by omega)).false (i z)
  have key : ∀ (m m' : ℕ) (hm : m = 0) (hm' : m' = 0) (a : cell (univ : Set Z) m) (b : cell (univ : Set Z) m') (u : Fin m → ℝ) (v : Fin m' → ℝ), hm ▸ a = hm' ▸ b → map m a u = map m' b v := by
    intro m m' hm hm' a b u v hab
    subst hm; subst hm'
    obtain rfl : a = b := hab
    exact congrArg _ (Subsingleton.elim _ _)
  exact Finite.of_injective (fun z => (hn z ▸ i z : cell (univ : Set Z) 0)) fun z z' hz => by rw [← hx z, ← hx z']; exact key _ _ (hn z) (hn z') _ _ _ _ hz

variable {N : Type} [Group N] [_root_.Finite N] [MulAction N Z] [ContinuousConstSMul N Z]

end euler2

section closed

/-- a homotopy equivalence of discrete spaces is a bijection -/
theorem bij_of_he {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B] (e : A ≃ₕ B) : Bijective e := by
  have key : ∀ {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z] (f f' : C(Z, Z)), f.Homotopic f' → ∀ z, f z = f' z := fun {Z} _ _ f f' ⟨H⟩ z => by
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) (f := fun t => H (t, z)) (by fun_prop) (x := 0) (y := 1)
    simpa using h
  exact ⟨fun a b h => (key _ _ e.left_inv a).symm.trans ((congrArg e.invFun h).trans (key _ _ e.left_inv b)), fun b => ⟨e.invFun b, key _ _ e.right_inv b⟩⟩

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] {c : NCW G X} {c' : NCW G Y} {δ : Subgroup G → ℕ} {b : ℕ → ℕ}

theorem RecD.finP (R : RecD c δ b) {J : Subgroup G} (h : δ J ≤ 1) : _root_.Finite (Fx J X) :=
  @fin_of_zero (Fx J X) _ _ (cwF c J) (finF c J) fun n hn => ⟨fun e => by have := R.dim J n (upc c J e).1 (upc c J e).2; omega⟩

theorem RecD.finS (R : RecD c δ b) {H : Subgroup G} (h : ∀ J, H < J → δ J ≤ 1) : _root_.Finite (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) := by
  have h1 : (Sg H X).Finite := ((Set.toFinite {J : Subgroup G | H < J}).biUnion fun J hJ => (R.finP (h J hJ) : (Fx J X).Finite)).subset fun x hx => mem_iUnion₂.2 ⟨_, hx, mem_Fx.2 le_rfl⟩
  exact h1.preimage Subtype.val_injective.injOn

variable (H : Subgroup G)

end closed

end N3REC

end

end PartRL

section PartRM

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric Topology.RelCWComplex ContinuousMap N3LAT

section ocx

open AbstractSimplicialComplex

variable {G Q : Type} [Group G] [LinearOrder Q] [MulAction G Q] (K : AbstractSimplicialComplex Q)

/-- `G` acts on the complex `K` and keeps the order of the vertices of each face. -/
class OAct (G : Type) {Q : Type} [Group G] [LinearOrder Q] [MulAction G Q] (K : AbstractSimplicialComplex Q) : Prop where
  img : ∀ (g : G), ∀ s ∈ K, s.image (g • ·) ∈ K
  mono : ∀ (g : G), ∀ s ∈ K, StrictMonoOn (g • · : Q → Q) (s : Set Q)

variable [OAct G K]

def gmap (g : G) : C(Realization K, Realization K) :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap (K := K) (L := K) ⟨(g • ·), fun s hs => OAct.img g s hs⟩

theorem gmap_val (g : G) (x : Realization K) : (gmap K g x : Q →₀ ℝ) = Finsupp.mapDomain (g • ·) x.1 :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x

instance ractO : MulAction G (Realization K) where
  smul g x := gmap K g x
  one_smul x := Subtype.ext ((gmap_val K 1 x).trans (by rw [show ((1 : G) • · : Q → Q) = id from funext (one_smul G)]; exact Finsupp.mapDomain_id))
  mul_smul g g' x := Subtype.ext ((gmap_val K _ x).trans (by
    rw [show ((g * g') • · : Q → Q) = (g • ·) ∘ (g' • ·) from funext (mul_smul g g'), Finsupp.mapDomain_comp]
    exact ((gmap_val K g _).trans (congrArg _ (gmap_val K g' x))).symm))

theorem smulO_val (g : G) (x : Realization K) : ((g • x : Realization K) : Q →₀ ℝ) = Finsupp.mapDomain (g • ·) x.1 := gmap_val K g x

theorem smulO_app (g : G) (x : Realization K) (q : Q) : (g • x : Realization K).1 (g • q) = x.1 q := by
  rw [smulO_val]; exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

instance : ContinuousConstSMul G (Realization K) := ⟨fun g => (gmap K g).continuous⟩

/-- the translate of a cell -/
def gcell {n : ℕ} (g : G) (c : RealizationCell K n) : RealizationCell K n :=
  ⟨⟨c.1.1.image (g • ·), OAct.img g _ c.1.2⟩, (Finset.card_image_of_injective _ (MulAction.injective g)).trans c.2⟩

theorem gcell_emb {n : ℕ} (g : G) (c : RealizationCell K n) (i : Fin (n + 1)) : (gcell K g c).vertexEmbedding i = g • c.vertexEmbedding i := by
  have h := Finset.orderEmbOfFin_unique (s := (gcell K g c).1.1) (gcell K g c).2 (f := fun i => g • c.vertexEmbedding i) (fun i => Finset.mem_image_of_mem _ (c.vertexEmbedding_mem i))
    fun i j hij => OAct.mono g _ c.1.2 (c.vertexEmbedding_mem i) (c.vertexEmbedding_mem j) (c.strictMono_vertexEmbedding hij)
  exact (congrFun h i).symm

/-- **The realization is a `G`-CW complex.** -/
@[no_expose] def ncwO : @NCW G (Realization K) _ _ _ (realizationCWComplex K) :=
  @NCW.mk G (Realization K) _ _ _ (realizationCWComplex K) (fun n =>
    { smul := fun g c => gcell K g c
      one_smul := fun c => Subtype.ext (Subtype.ext (by change c.1.1.image ((1 : G) • ·) = _; rw [show ((1 : G) • · : Q → Q) = id from funext (one_smul G), Finset.image_id]))
      mul_smul := fun g g' c => Subtype.ext (Subtype.ext (by
        change c.1.1.image ((g * g') • ·) = (c.1.1.image (g' • ·)).image (g • ·)
        rw [Finset.image_image]; exact congrArg (fun f => c.1.1.image f) (funext (mul_smul g g')))) })
    fun n g c y hy => by
      apply Subtype.ext
      rw [smulO_val]
      change ((gcell K g c).characteristicMap y).1 = Finsupp.mapDomain _ (c.characteristicMap y).1
      rw [RealizationCell.characteristicMap_def, RealizationCell.characteristicMap_def, simplexCharacteristicMap_apply _ _ _ hy, simplexCharacteristicMap_apply _ _ _ hy, simplexClosedBallHomeomorph_val, simplexClosedBallHomeomorph_val, ← Finsupp.mapDomain_comp]
      congr 1
      exact funext fun i => gcell_emb K g c i

end ocx

section R

open HXP3T95HT

variable {G V : Type} [Group G] [Fintype V] [DecidableEq V] [MulAction G V] {L : Finset (Finset V)}

/-- `G` acts on the family `L` -/
class GInv (G : Type) {V : Type} [Group G] [DecidableEq V] [MulAction G V] (L : Finset (Finset V)) : Prop where
  img : ∀ (g : G), ∀ s ∈ L, s.image (g • ·) ∈ L

theorem mem_co {t : V → ℝ} : t ∈ HXP3T95HW.Coord L ↔ (∀ a, 0 ≤ t a) ∧ ∑ a, t a = 1 ∧ ∃ s ∈ L, ∀ a, a ∉ s → t a = 0 := by
  constructor
  · rintro ⟨h0, s, hs, h1, h2⟩
    exact ⟨h0, by rw [← h2]; exact (Finset.sum_subset (Finset.subset_univ s) fun a _ ha => h1 a ha).symm, s, hs, h1⟩
  · rintro ⟨h0, h2, s, hs, h1⟩
    exact ⟨h0, s, hs, h1, by rw [← h2]; exact Finset.sum_subset (Finset.subset_univ s) fun a _ ha => h1 a ha⟩

instance ractR [GInv G L] : MulAction G (R L) where
  smul g x := ⟨fun v => x.1 (g⁻¹ • v), by
    obtain ⟨h0, h2, s, hs, h1⟩ := mem_co.1 x.2
    refine mem_co.2 ⟨fun a => h0 _, by rw [← h2]; exact Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G)) x.1, _, GInv.img g s hs, fun a ha => h1 _ fun h => ha ?_⟩
    exact Finset.mem_image.2 ⟨_, h, smul_inv_smul g a⟩⟩
  one_smul x := Subtype.ext (funext fun v => by change x.1 ((1 : G)⁻¹ • v) = _; rw [inv_one, one_smul])
  mul_smul g g' x := Subtype.ext (funext fun v => by change x.1 ((g * g')⁻¹ • v) = x.1 (g'⁻¹ • g⁻¹ • v); rw [mul_inv_rev, mul_smul])

theorem smulR_val [GInv G L] (g : G) (x : R L) (v : V) : (g • x : R L).1 v = x.1 (g⁻¹ • v) := rfl

theorem smulR_app [GInv G L] (g : G) (x : R L) (v : V) : (g • x : R L).1 (g • v) = x.1 v := by rw [smulR_val, inv_smul_smul]

instance [GInv G L] : ContinuousConstSMul G (R L) := ⟨fun g => continuous_induced_rng.2 (continuous_pi fun v => (continuous_apply (g⁻¹ • v)).comp continuous_subtype_val)⟩

/-- **The straight-line homotopy** between two maps whose values have a common face. -/
theorem lin_ho [GInv G L] {A : Type} [TopologicalSpace A] [MulAction G A] (f f' : C(A, R L)) (hf : ∀ (g : G) a, f (g • a) = g • f a) (hf' : ∀ (g : G) a, f' (g • a) = g • f' a)
    (h : ∀ a, ∃ s ∈ L, ∀ v, v ∉ s → (f a).1 v = 0 ∧ (f' a).1 v = 0) : GHo G f f' := by
  have cf : ∀ v, Continuous fun a => (f a).1 v := fun v => (continuous_apply v).comp (continuous_subtype_val.comp f.continuous)
  have cf' : ∀ v, Continuous fun a => (f' a).1 v := fun v => (continuous_apply v).comp (continuous_subtype_val.comp f'.continuous)
  refine ⟨⟨⟨fun p => ⟨fun v => (1 - p.1.1) * (f p.2).1 v + p.1.1 * (f' p.2).1 v, ?_⟩, ?_⟩, fun a => ?_, fun a => ?_⟩, fun g t a => ?_⟩
  · obtain ⟨s, hs, h1⟩ := h p.2
    obtain ⟨a0, a1, -⟩ := mem_co.1 (f p.2).2
    obtain ⟨b0, b1, -⟩ := mem_co.1 (f' p.2).2
    refine mem_co.2 ⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (a0 v)) (mul_nonneg p.1.2.1 (b0 v)), ?_, s, hs, fun v hv => by rw [(h1 v hv).1, (h1 v hv).2]; ring⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a1, b1]; ring
  · refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    have c1 : Continuous fun p : unitInterval × A => p.1.1 := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub c1).mul ((cf v).comp continuous_snd)).add (c1.mul ((cf' v).comp continuous_snd))
  · exact Subtype.ext (funext fun v => by simp)
  · exact Subtype.ext (funext fun v => by simp)
  · refine Subtype.ext (funext fun v => ?_)
    change (1 - t.1) * (f (g • a)).1 v + t.1 * (f' (g • a)).1 v = (1 - t.1) * (f a).1 (g⁻¹ • v) + t.1 * (f' a).1 (g⁻¹ • v)
    rw [hf, hf']; rfl

end R

end N3REC

end

end PartRM

section PartRN

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric Topology.RelCWComplex ContinuousMap N3LAT HXP3T95HT AbstractSimplicialComplex

variable {G V : Type} [Group G] [Fintype V] [DecidableEq V] [MulAction G V]

/-- the nonempty faces of `K` -/
@[ext] structure Fc (K : Finset (Finset V)) where
  s : Finset V
  mem : s ∈ K
  ne : s.Nonempty

variable {K : Finset (Finset V)}

theorem Fc.inj : Injective (Fc.s : Fc K → Finset V) := fun _ _ h => Fc.ext h

instance : _root_.Finite (Fc K) := Finite.of_injective _ Fc.inj

instance : Fintype (Fc K) := Fintype.ofFinite _

def Fc.enc (K : Finset (Finset V)) : Fc K ≃ Fin (Nat.card (Fc K)) := Finite.equivFin _

/-- a linear order of the faces that refines the number of vertices -/
instance : LinearOrder (Fc K) := LinearOrder.lift' (fun q => toLex (q.s.card, Fc.enc K q)) fun a b h => (Fc.enc K).injective (Prod.mk.inj (toLex.injective h)).2

theorem Fc.lt_iff {a b : Fc K} : a < b ↔ a.s.card < b.s.card ∨ a.s.card = b.s.card ∧ Fc.enc K a < Fc.enc K b := Prod.Lex.lt_iff (x := toLex (a.s.card, Fc.enc K a)) (y := toLex (b.s.card, Fc.enc K b))

instance [GInv G K] : MulAction G (Fc K) where
  smul g q := ⟨q.s.image (g • ·), GInv.img g _ q.mem, q.ne.image _⟩
  one_smul q := Fc.ext (by change q.s.image ((1 : G) • ·) = _; rw [show ((1 : G) • · : V → V) = id from funext (one_smul G), Finset.image_id])
  mul_smul g g' q := Fc.ext (by change q.s.image ((g * g') • ·) = (q.s.image (g' • ·)).image (g • ·); rw [Finset.image_image]; exact congrArg (fun f => q.s.image f) (funext (mul_smul g g')))

theorem Fc.smul_s [GInv G K] (g : G) (q : Fc K) : (g • q).s = q.s.image (g • ·) := rfl

theorem Fc.mem_smul [GInv G K] (g : G) (q : Fc K) (v : V) : v ∈ (g • q).s ↔ g⁻¹ • v ∈ q.s := by
  rw [Fc.smul_s, Finset.mem_image]; exact ⟨fun ⟨w, h, h'⟩ => by rw [← h']; rwa [inv_smul_smul], fun h => ⟨_, h, smul_inv_smul g v⟩⟩

theorem Fc.smul_card [GInv G K] (g : G) (q : Fc K) : (g • q).s.card = q.s.card := Finset.card_image_of_injective _ (MulAction.injective g)

/-- a chain of faces -/
def IsCh (c : Finset (Fc K)) : Prop := ∀ a ∈ c, ∀ b ∈ c, a.s ⊆ b.s ∨ b.s ⊆ a.s

theorem IsCh.sub {c d : Finset (Fc K)} (h : IsCh c) (hd : d ⊆ c) : IsCh d := fun a ha b hb => h a (hd ha) b (hd hb)

theorem IsCh.img [GInv G K] {c : Finset (Fc K)} (h : IsCh c) (g : G) : IsCh (c.image (g • ·)) := fun a ha b hb => by
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
  exact (h a' ha' b' hb').imp (Finset.image_subset_image (f := (g • ·))) (Finset.image_subset_image (f := (g • ·)))

theorem IsCh.eq {c : Finset (Fc K)} (h : IsCh c) {a b : Fc K} (ha : a ∈ c) (hb : b ∈ c) (hab : a.s.card = b.s.card) : a = b :=
  (h a ha b hb).elim (fun h => Fc.ext (Finset.eq_of_subset_of_card_le h hab.ge)) (fun h => (Fc.ext (Finset.eq_of_subset_of_card_le h hab.le)).symm)

/-- the greatest member of a chain -/
theorem IsCh.top {c : Finset (Fc K)} (h : IsCh c) (hc : c.Nonempty) : ∃ m ∈ c, ∀ a ∈ c, a.s ⊆ m.s := by
  obtain ⟨m, hm, h1⟩ := Finset.exists_max_image c (fun q => q.s.card) hc
  exact ⟨m, hm, fun a ha => (h a ha m hm).elim id fun h2 => (Finset.eq_of_subset_of_card_le h2 (h1 a ha)).ge⟩

/-- the complex of the chains of nonempty faces -/
def ChC (K : Finset (Finset V)) : AbstractSimplicialComplex (Fc K) :=
  ⟨{ faces := {c | c.Nonempty ∧ IsCh c}
     isRelLowerSet_faces := fun _ ⟨hs, h⟩ => ⟨hs, fun _ hts ht => ⟨ht, h.sub hts⟩⟩ },
   fun v => ⟨Finset.singleton_nonempty v, fun a ha b hb => by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact Or.inl (Finset.Subset.refl _)⟩⟩

theorem mem_ChC {c : Finset (Fc K)} : c ∈ ChC K ↔ c.Nonempty ∧ IsCh c := Iff.rfl

instance [GInv G K] : OAct G (ChC K) where
  img g s hs := ⟨hs.1.image _, hs.2.img g⟩
  mono g s hs a ha b hb hab := by
    have h1 : a.s.card < b.s.card := (Fc.lt_iff.1 hab).elim id fun h => absurd (hs.2.eq ha hb h.1) hab.ne
    exact Fc.lt_iff.2 (Or.inl (by rwa [Fc.smul_card, Fc.smul_card]))

def chK (K : Finset (Finset V)) : Finset (Finset (Fc K)) := by classical exact Finset.univ.filter IsCh

theorem mem_chK {c : Finset (Fc K)} : c ∈ chK K ↔ IsCh c := by classical simp [chK]

instance [GInv G K] : GInv G (chK K) := ⟨fun g s hs => mem_chK.2 ((mem_chK.1 hs).img g)⟩

/-- the realization as a set of functions -/
def toR (K : Finset (Finset V)) : Realization (ChC K) ≃ₜ R (chK K) where
  toFun x := ⟨fun q => x.1 q, mem_co.2 ⟨fun q => Realization.nonneg _ x q, (Finsupp.sum_fintype x.1 (fun _ r => r) fun _ => rfl).symm.trans (Realization.sum_eq_one _ x),
    x.1.support, mem_chK.2 (support_mem _ x).2, fun a ha => Finsupp.notMem_support_iff.1 ha⟩⟩
  invFun y := ⟨Finsupp.equivFunOnFinite.symm y.1, by
    obtain ⟨h0, h2, s, hs, h1⟩ := mem_co.1 y.2
    refine mem_realization_iff.2 ⟨s, ⟨?_, mem_chK.1 hs⟩, ?_⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [Finset.sum_eq_zero fun a _ => h1 a (by rw [h]; exact Finset.notMem_empty a)] at h2
      exact zero_ne_one h2
    · convert (mem_standardSimplex_iff (σ := s) (x := Finsupp.equivFunOnFinite.symm y.1)).2 ⟨h0, (Finsupp.sum_fintype _ (fun _ r => r) fun _ => rfl).trans h2, fun a ha => by_contra fun h => Finsupp.mem_support_iff.1 ha (h1 a h)⟩ using 2
      ext z; simp⟩
  left_inv x := Subtype.ext (Finsupp.ext fun q => rfl)
  right_inv y := Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk (continuous_realization_coe (ChC K)) _
  continuous_invFun := (isClosedEmbedding_realization_coe (ChC K) (Set.toFinite _)).isEmbedding.continuous_iff.2 continuous_subtype_val

theorem toR_smul [GInv G K] (g : G) (x : Realization (ChC K)) : toR K (g • x) = g • toR K x := Subtype.ext (funext fun q => by
  change (g • x).1 q = x.1 (g⁻¹ • q)
  rw [← smulO_app (ChC K) g x (g⁻¹ • q), smul_inv_smul])

/-- the linear map of the subdivision onto the complex -/
def sdF (y : Fc K → ℝ) (v : V) : ℝ := ∑ q, y q * if v ∈ q.s then ((q.s.card : ℝ))⁻¹ else 0

theorem sdF_mem {y : Fc K → ℝ} (hy : y ∈ HXP3T95HW.Coord (chK K)) : sdF y ∈ HXP3T95HW.Coord K := by
  obtain ⟨h0, h2, c, hc, h1⟩ := mem_co.1 hy
  have hne : c.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [Finset.sum_eq_zero fun a _ => h1 a (by rw [h]; exact Finset.notMem_empty a)] at h2
    exact zero_ne_one h2
  obtain ⟨m, hm, h3⟩ := (mem_chK.1 hc).top hne
  refine mem_co.2 ⟨fun v => Finset.sum_nonneg fun q _ => mul_nonneg (h0 q) (by split_ifs <;> positivity), ?_, m.s, m.mem, fun v hv => Finset.sum_eq_zero fun q _ => ?_⟩
  · unfold sdF
    rw [Finset.sum_comm, ← h2]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast q.ne.card_pos.ne'), mul_one]
  · by_cases hq : q ∈ c
    · rw [ite_eq_right fun h => hv (h3 q hq h), mul_zero]
    · rw [h1 q hq, zero_mul]

def sd (K : Finset (Finset V)) : C(R (chK K), R K) := ⟨fun y => ⟨sdF y.1, sdF_mem y.2⟩, Continuous.subtype_mk (continuous_pi fun v => by
  refine continuous_finsetSum _ fun q _ => Continuous.mul ((continuous_apply q).comp continuous_subtype_val) continuous_const) _⟩

theorem sd_smul [GInv G K] (g : G) (y : R (chK K)) : sd K (g • y) = g • sd K y := Subtype.ext (funext fun v => by
  change ∑ q, y.1 (g⁻¹ • q) * (if v ∈ q.s then ((q.s.card : ℝ))⁻¹ else 0) = ∑ q, y.1 q * (if g⁻¹ • v ∈ q.s then ((q.s.card : ℝ))⁻¹ else 0)
  rw [← Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G) : Equiv.Perm (Fc K)) (fun q => y.1 q * (if g⁻¹ • v ∈ q.s then ((q.s.card : ℝ))⁻¹ else 0))]
  refine Finset.sum_congr rfl fun q _ => ?_
  change _ = y.1 (g⁻¹ • q) * (if g⁻¹ • v ∈ (g⁻¹ • q).s then (((g⁻¹ • q).s.card : ℝ))⁻¹ else 0)
  rw [Fc.smul_card]
  congr 1
  refine if_congr ?_ rfl rfl
  rw [Fc.mem_smul, inv_inv, smul_inv_smul])

/-- the weight of a face at a point: positive exactly when the face is an upper level set of the point -/
def TT (x : V → ℝ) (q : Fc K) : ℝ := ∏ v, if v ∈ q.s then x v * ∏ w, (if w ∈ q.s then 1 else max 0 (x v - x w)) else 1

theorem TT_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (q : Fc K) : 0 ≤ TT x q := Finset.prod_nonneg fun v _ => by
  split_ifs
  · exact mul_nonneg (hx v) (Finset.prod_nonneg fun w _ => by split_ifs; exacts [zero_le_one, le_max_left _ _])
  · exact zero_le_one

theorem TT_ne {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (q : Fc K) : TT x q ≠ 0 ↔ ∀ v ∈ q.s, 0 < x v ∧ ∀ w ∉ q.s, x w < x v := by
  unfold TT
  rw [Finset.prod_ne_zero_iff]
  refine ⟨fun h v hv => ?_, fun h v _ => ?_⟩
  · have h1 := h v (Finset.mem_univ v)
    rw [ite_eq_left hv, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h1
    refine ⟨lt_of_le_of_ne (hx v) h1.1.symm, fun w hw => ?_⟩
    have h2 := h1.2 w (Finset.mem_univ w)
    rw [ite_eq_right hw] at h2
    by_contra h3
    exact h2 (max_eq_left (by linarith))
  · split_ifs with hv
    · refine mul_ne_zero (h v hv).1.ne' (Finset.prod_ne_zero_iff.2 fun w _ => ?_)
      split_ifs with hw
      · exact one_ne_zero
      · have := (h v hv).2 w hw
        rw [max_eq_right (by linarith)]; linarith
    · exact one_ne_zero

theorem TT_smul [GInv G K] (g : G) (x : V → ℝ) (q : Fc K) : TT (fun v => x (g⁻¹ • v)) q = TT x (g⁻¹ • q) := by
  unfold TT
  rw [← Equiv.prod_comp (MulAction.toPerm (g⁻¹ : G) : Equiv.Perm V) (fun v => if v ∈ (g⁻¹ • q).s then x v * ∏ w, (if w ∈ (g⁻¹ • q).s then 1 else max 0 (x v - x w)) else 1)]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h : ∀ w, g⁻¹ • w ∈ (g⁻¹ • q).s ↔ w ∈ q.s := fun w => by rw [Fc.mem_smul, inv_inv, smul_inv_smul]
  change _ = if g⁻¹ • v ∈ (g⁻¹ • q).s then _ else _
  refine if_congr (h v).symm ?_ rfl
  rw [← Equiv.prod_comp (MulAction.toPerm (g⁻¹ : G) : Equiv.Perm V) (fun w => if w ∈ (g⁻¹ • q).s then (1 : ℝ) else max 0 (x (MulAction.toPerm (g⁻¹ : G) v) - x w))]
  refine congrArg (x (g⁻¹ • v) * ·) (Finset.prod_congr rfl fun w _ => ?_)
  exact if_congr (h w).symm rfl rfl

theorem TT_cont (q : Fc K) : Continuous fun x : V → ℝ => TT x q := continuous_finsetProd _ fun v _ => by
  split_ifs
  · refine (continuous_apply v).mul (continuous_finsetProd _ fun w _ => ?_)
    split_ifs
    · exact continuous_const
    · exact continuous_const.max ((continuous_apply v).sub (continuous_apply w))
  · exact continuous_const

theorem TT_sum (hK : F1.IsComplex K) (x : R K) : 0 < ∑ q : Fc K, TT x.1 q := by
  obtain ⟨h0, h2, s, hs, h1⟩ := mem_co.1 x.2
  let u : Finset V := s.filter fun v => x.1 v ≠ 0
  have hu : ∀ v, v ∈ u ↔ x.1 v ≠ 0 := fun v => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨by_contra fun h3 => h (h1 v h3), h⟩⟩
  have hne : u.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [Finset.sum_eq_zero fun a _ => by_contra fun h3 => Finset.notMem_empty a (h ▸ (hu a).2 h3)] at h2
    exact zero_ne_one h2
  let q : Fc K := ⟨u, hK.2 s hs u (Finset.filter_subset _ _), hne⟩
  refine Finset.sum_pos' (fun q _ => TT_nonneg h0 q) ⟨q, Finset.mem_univ q, lt_of_le_of_ne (TT_nonneg h0 q) (Ne.symm ((TT_ne h0 q).2 fun v hv => ?_))⟩
  have h3 := lt_of_le_of_ne (h0 v) ((hu v).1 hv).symm
  exact ⟨h3, fun w hw => by rw [not_not.1 (mt (hu w).2 hw)]; exact h3⟩

theorem rho_mem (hK : F1.IsComplex K) (x : R K) : (fun q => TT x.1 q / ∑ q : Fc K, TT x.1 q) ∈ HXP3T95HW.Coord (chK K) := by
  classical
  have h0 := (mem_co.1 x.2).1
  refine mem_co.2 ⟨fun q => div_nonneg (TT_nonneg h0 q) (TT_sum hK x).le, by rw [← Finset.sum_div]; exact div_self (TT_sum hK x).ne', Finset.univ.filter fun q => TT x.1 q ≠ 0, mem_chK.2 fun a ha b hb => ?_, fun q hq => ?_⟩
  · have ha := (TT_ne h0 a).1 (Finset.mem_filter.1 ha).2
    have hb := (TT_ne h0 b).1 (Finset.mem_filter.1 hb).2
    by_contra h
    rw [not_or, Finset.not_subset, Finset.not_subset] at h
    obtain ⟨⟨v, v1, v2⟩, w, w1, w2⟩ := h
    exact lt_asymm ((ha v v1).2 w w2) ((hb w w1).2 v v2)
  · rw [not_not.1 fun h => hq (Finset.mem_filter.2 ⟨Finset.mem_univ q, h⟩), zero_div]

theorem rho_cont (hK : F1.IsComplex K) : Continuous fun x : R K => (⟨_, rho_mem hK x⟩ : R (chK K)) :=
  Continuous.subtype_mk (continuous_pi fun q => ((TT_cont q).comp continuous_subtype_val).div (continuous_finsetSum _ fun q _ => (TT_cont q).comp continuous_subtype_val) fun x => (TT_sum hK x).ne') _

def rho (hK : F1.IsComplex K) : C(R K, R (chK K)) := ⟨_, rho_cont hK⟩

theorem rho_smul [GInv G K] (hK : F1.IsComplex K) (g : G) (x : R K) : rho hK (g • x) = g • rho hK x := Subtype.ext (funext fun q => by
  change TT (fun v => x.1 (g⁻¹ • v)) q / ∑ q : Fc K, TT (fun v => x.1 (g⁻¹ • v)) q = TT x.1 (g⁻¹ • q) / ∑ q : Fc K, TT x.1 q
  rw [TT_smul, Finset.sum_congr rfl fun q _ => TT_smul g x.1 q]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G) : Equiv.Perm (Fc K)) (TT x.1))

/-- an upper level set of an image point is a member of the chain of the point -/
theorem level {y : Fc K → ℝ} (hy : y ∈ HXP3T95HW.Coord (chK K)) {q : Fc K} (h : TT (sdF y) q ≠ 0) : y q ≠ 0 := by
  classical
  obtain ⟨h0, h2, c, hc, h1⟩ := mem_co.1 hy
  have hx := (mem_co.1 (sdF_mem hy)).1
  rw [TT_ne hx] at h
  let c' : Finset (Fc K) := c.filter fun q => y q ≠ 0
  have hc' : IsCh c' := (mem_chK.1 hc).sub (Finset.filter_subset _ _)
  have m1 : ∀ σ, σ ∈ c' ↔ y σ ≠ 0 := fun σ => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨by_contra fun h3 => h (h1 σ h3), h⟩⟩
  have m2 : ∀ v ∈ q.s, ∃ σ ∈ c', v ∈ σ.s := fun v hv => by
    obtain ⟨σ, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h v hv).1.ne'
    refine ⟨σ, (m1 σ).2 (left_ne_zero_of_mul h3), by_contra fun h4 => right_ne_zero_of_mul h3 (ite_eq_right h4)⟩
  obtain ⟨v0, hv0⟩ := q.ne
  obtain ⟨σ0, hσ0, -⟩ := m2 v0 hv0
  obtain ⟨m, hm, htop⟩ := hc'.top ⟨σ0, hσ0⟩
  have hT : (c'.filter fun τ => q.s ⊆ τ.s).Nonempty := ⟨m, Finset.mem_filter.2 ⟨hm, fun v hv => by obtain ⟨σ, h3, h4⟩ := m2 v hv; exact htop σ h3 h4⟩⟩
  obtain ⟨τ, hτ, hmin⟩ := Finset.exists_min_image _ (fun τ : Fc K => τ.s.card) hT
  obtain ⟨hτc, hqτ⟩ := Finset.mem_filter.1 hτ
  by_cases heq : q = τ
  · rw [heq]; exact (m1 τ).1 hτc
  exfalso
  obtain ⟨b, hb, hbq⟩ : ∃ b ∈ τ.s, b ∉ q.s := by
    by_contra h3
    push Not at h3
    exact heq (Fc.ext (hqτ.antisymm h3))
  obtain ⟨a, ha, hall⟩ : ∃ a ∈ q.s, ∀ σ ∈ c', a ∈ σ.s → τ.s ⊆ σ.s := by
    by_contra h3
    push Not at h3
    obtain ⟨σ1, k1, k2, k3⟩ := h3 v0 hv0
    obtain ⟨M, hM, hMt⟩ := (hc'.sub (Finset.filter_subset (fun σ => ¬ τ.s ⊆ σ.s) c')).top ⟨σ1, Finset.mem_filter.2 ⟨k1, k3⟩⟩
    obtain ⟨hMc, hMn⟩ := Finset.mem_filter.1 hM
    have hqM : q.s ⊆ M.s := fun a ha => by
      obtain ⟨σ, j1, j2, j3⟩ := h3 a ha
      exact hMt σ (Finset.mem_filter.2 ⟨j1, j3⟩) j2
    have h4 := hmin M (Finset.mem_filter.2 ⟨hMc, hqM⟩)
    exact hMn (((hc' M hMc τ hτc).elim (fun h => Finset.eq_of_subset_of_card_le h h4) fun h => absurd h hMn).ge)
  refine absurd ((h a ha).2 b hbq) (not_lt.2 (Finset.sum_le_sum fun σ _ => ?_))
  by_cases hσ : σ ∈ c'
  · refine mul_le_mul_of_nonneg_left ?_ (h0 σ)
    by_cases h5 : a ∈ σ.s
    · rw [ite_eq_left h5, ite_eq_left (hall σ hσ h5 hb)]
    · rw [ite_eq_right h5]; split_ifs <;> positivity
  · rw [not_not.1 (mt (m1 σ).2 hσ), zero_mul, zero_mul]

/-- **The subdivision is `G`-homotopy equivalent to the complex.** -/
theorem subdiv [GInv G K] (hK : F1.IsComplex K) : GEquiv G (Realization (ChC K)) (R K) := by
  classical
  have h1 : GEquiv G (R (chK K)) (R K) := by
    refine ⟨sd K, rho hK, fun g y => sd_smul g y, fun g x => rho_smul hK g x, ?_, ?_⟩
    · refine lin_ho _ _ (fun g y => by change rho hK (sd K (g • y)) = _; rw [sd_smul, rho_smul]; rfl) (fun g y => rfl) fun y => ?_
      refine ⟨Finset.univ.filter fun q => y.1 q ≠ 0, ?_, fun q hq => ?_⟩
      · obtain ⟨-, -, c, hc, h1⟩ := mem_co.1 y.2
        exact mem_chK.2 ((mem_chK.1 hc).sub fun q hq => by_contra fun h => (Finset.mem_filter.1 hq).2 (h1 q h))
      · have h2 : y.1 q = 0 := not_not.1 fun h => hq (Finset.mem_filter.2 ⟨Finset.mem_univ q, h⟩)
        refine ⟨?_, h2⟩
        change TT (sdF y.1) q / _ = 0
        rw [not_not.1 (mt (level y.2) (not_not.2 h2)), zero_div]
    · refine lin_ho _ _ (fun g x => by change sd K (rho hK (g • x)) = _; rw [rho_smul, sd_smul]; rfl) (fun g y => rfl) fun x => ?_
      obtain ⟨h0, -, s, hs, h1⟩ := mem_co.1 x.2
      refine ⟨s, hs, fun v hv => ⟨Finset.sum_eq_zero fun q _ => ?_, h1 v hv⟩⟩
      by_cases h2 : TT x.1 q = 0
      · change TT x.1 q / _ * _ = 0
        rw [h2, zero_div, zero_mul]
      · rw [ite_eq_right fun h3 => ?_, mul_zero]
        exact (((TT_ne h0 q).1 h2 v h3).1).ne' (h1 v hv)
  have h2 : GEquiv G (Realization (ChC K)) (R (chK K)) := by
    have hs : ∀ (g : G) (y : R (chK K)), (toR K).symm (g • y) = g • (toR K).symm y := fun g y => (toR K).injective (by rw [toR_smul, (toR K).apply_symm_apply, (toR K).apply_symm_apply])
    refine ⟨⟨toR K, (toR K).continuous⟩, ⟨(toR K).symm, (toR K).symm.continuous⟩, fun g y => toR_smul g y, hs, ?_, ?_⟩
    · rw [show (⟨(toR K).symm, (toR K).symm.continuous⟩ : C(R (chK K), Realization (ChC K))).comp ⟨toR K, (toR K).continuous⟩ = ContinuousMap.id _ from ContinuousMap.ext fun x => (toR K).symm_apply_apply x]; exact ⟨ContinuousMap.Homotopy.refl _, fun g t x => rfl⟩
    · rw [show (⟨toR K, (toR K).continuous⟩ : C(Realization (ChC K), R (chK K))).comp ⟨(toR K).symm, (toR K).symm.continuous⟩ = ContinuousMap.id _ from ContinuousMap.ext fun x => (toR K).apply_symm_apply x]; exact ⟨ContinuousMap.Homotopy.refl _, fun g t x => rfl⟩
  exact h2.trans h1

end N3REC

end

end PartRN

section PartRO

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric Topology.RelCWComplex ContinuousMap N3LAT HXP3T95HT AbstractSimplicialComplex N3D N3FERM

instance monFinite {r n : ℕ} [NeZero r] : _root_.Finite (Mon r n) := Finite.of_injective (fun g : Mon r n => (g.s, g.a)) fun g g' h => Mon.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

section act

variable {r n k : ℕ} [NeZero r] [NeZero (r * k)]

instance actV : MulAction (Mon r n) (Fin n × ZMod (r * k)) where
  smul g v := av k g v
  one_smul v := av_one v
  mul_smul g g' v := av_mul g g' v

instance {W : Subgroup (Mon r n)} : GInv W (JK n (r * k)) := ⟨fun g s hs => mem_JK.2 fun u hu v hv huv => by
  obtain ⟨⟨i, l⟩, h1, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨⟨j, m⟩, h2, rfl⟩ := Finset.mem_image.1 hv
  obtain rfl : i = j := g.1.s.injective huv
  have h3 := mem_JK.1 hs _ h1 _ h2 rfl
  rw [h3]⟩

end act

section blk

variable {r n : ℕ} [NeZero r] {W : Subgroup (Mon r n)}

/-- **The blocks of a subgroup `H`**: the free coordinates fall in `d` blocks with base points `i0` and phases `ph`; the other coordinates vanish on `Fix H`. -/
structure Blk (H : Subgroup W) (d : ℕ) where
  β : Fin n → Option (Fin d)
  ph : Fin n → ZMod r
  i0 : Fin d → Fin n
  b0 : ∀ j, β (i0 j) = some j
  ph0 : ∀ j, ph (i0 j) = 0
  inv : ∀ g ∈ H, ∀ i, β (g.1.s i) = β i
  phg : ∀ g ∈ H, ∀ i, β i ≠ none → ph (g.1.s i) = ph i + g.1.a i
  tr : ∀ i j, β i = some j → ∃ g ∈ H, g.1.s (i0 j) = i
  nf : ∀ i, β i = none → ∃ g ∈ H, g.1.s i = i ∧ g.1.a i ≠ 0

variable {H : Subgroup W} {d : ℕ} (B : Blk H d)

/-- the size of a block -/
def Blk.sz (j : Fin d) : ℕ := (Finset.univ.filter fun i => B.β i = some j).card

variable {k : ℕ} [NeZero k] [NeZero (r * k)]

end blk

end N3REC

end

end PartRO

section PartRP

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric Topology.RelCWComplex ContinuousMap N3LAT HXP3T95HT AbstractSimplicialComplex N3D N3FERM

section

variable {r n k : ℕ} [NeZero r] [NeZero k] [NeZero (r * k)] {W : Subgroup (Mon r n)}

/-- the complex of the join, on the pairs (slot, label) -/
abbrev Jo (r n k : ℕ) [NeZero (r * k)] : Finset (Finset (Fin n × ZMod (r * k))) := JK n (r * k)

/-- the subdivided join -/
abbrev Ys (r n k : ℕ) [NeZero (r * k)] : Type := Realization (ChC (Jo r n k))

instance ysCW : CWComplex (univ : Set (Ys r n k)) := realizationCWComplex (ChC (Jo r n k))

variable {H : Subgroup W} {d : ℕ} (B : Blk H d)

theorem wdg_of (N q : ℕ) : Nonempty (P3T95H.SphereWedge (q : ℤ) N ≃ₕ Wdg N q) := by
  have h2 : P3T95H.sphereWedgeTop (q : ℤ) N = TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin N) => q) := by
    unfold P3T95H.sphereWedgeTop
    rw [ite_eq_right (by omega), Int.toNat_natCast]
  have h3 : Nonempty ((P3T95H.sphereWedgeTop (q : ℤ) N) ≃ₕ Wdg N q) := by
    rw [h2]; exact ⟨(TopCat.sphereWedgeIndexHomeomorph Equiv.ulift q).toHomotopyEquiv⟩
  exact h3

theorem GEquiv.fxe {G A A' : Type} [Group G] [TopologicalSpace A] [TopologicalSpace A'] [MulAction G A] [MulAction G A'] (h : GEquiv G A A') (H : Subgroup G) : Nonempty (Fx H A ≃ₕ Fx H A') := by
  obtain ⟨f, f', hf, hf', h1, h2⟩ := h
  have e1 : (fxm f' hf' H).comp (fxm f hf H) = fxm (f'.comp f) (fun g x => by change f' (f (g • x)) = g • f' (f x); rw [hf, hf']) H := rfl
  have e2 : (fxm f hf H).comp (fxm f' hf' H) = fxm (f.comp f') (fun g x => by change f (f' (g • x)) = g • f (f' x); rw [hf', hf]) H := rfl
  exact ⟨⟨fxm f hf H, fxm f' hf' H, by rw [e1]; exact h1.fx _ (fun _ _ => rfl) H, by rw [e2]; exact h2.fx _ (fun _ _ => rfl) H⟩⟩

end

end N3REC

end

end PartRP

section PartRQ

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric ContinuousMap N3LAT HXP3T95HT N3D N3FERM N3CANC

section

variable {r n : ℕ} [NeZero r] {p' d : ℕ} {hp : p' ∣ r} {W : Subgroup (Mon r n)} {H : Subgroup W} (B : Blk H d)

/-- the element `x` of `W` and the element `g` of the weighted monomial group act in the same way on the blocks -/
structure Blk.Rel (x : W) (g : WMon r p' d hp fun i => (B.sz i : ℤ)) : Prop where
  b : ∀ i, B.β (x.1.s i) = (B.β i).map (N3ID.pm g)
  a : ∀ i j, B.β i = some j → x.1.a i + B.ph i = N3ID.ph g (N3ID.pm g j) + B.ph (x.1.s i)

variable {B} {x x' : W} {g g' : WMon r p' d hp fun i => (B.sz i : ℤ)}

variable (B)

end

end N3REC

end

end PartRQ

section PartRR

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open N3CANC CategoryTheory

open scoped MonoidAlgebra

section tr

variable {N N' : Type} [Group N] [Group N'] (e : N ≃* N') {K' : Type} [AddCommGroup K'] [Module ℤ[N'] K']

/-- the ring isomorphism of the group rings -/
def grE : ℤ[N] ≃+* ℤ[N'] := MonoidAlgebra.mapDomainRingEquiv ℤ e

def Pb (_ : N ≃* N') (K' : Type) : Type := K'

instance : AddCommGroup (Pb e K') := inferInstanceAs (AddCommGroup K')

instance : Module ℤ[N] (Pb e K') := Module.compHom K' (grE e).toRingHom

end tr

end N3REC

end

end PartRR

section PartRU

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric

section abs

variable {N : Type} [Group N] [_root_.Finite N] {D C0 C1 : Subgroup N} {τ : N}

/-- a subgroup that contains the two groups of rotations, and an element outside `D` when there is one -/
structure Good (D C0 C1 U : Subgroup N) : Prop where
  c0 : C0 ≤ U
  c1 : C1 ≤ U
  sw : D = ⊤ ∨ ∃ x ∈ U, x ∉ D

end abs

end N3REC

end

end PartRU

section PartRW

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric ContinuousMap N3LAT HXP3T95HT N3D N3FERM N3CANC

section

variable {r n k : ℕ} [NeZero r] [NeZero k] [NeZero (r * k)] {W : Subgroup (Mon r n)}

instance ysFin : Topology.RelCWComplex.Finite (univ : Set (Ys r n k)) := by
  refine Topology.RelCWComplex.finite_of_finite_cells (Finite.of_injective (fun c : Σ m, Topology.RelCWComplex.cell (univ : Set (Ys r n k)) m => (show AbstractSimplicialComplex.RealizationCell (ChC (Jo r n k)) c.1 from c.2).1.1) ?_)
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  let c' : AbstractSimplicialComplex.RealizationCell (ChC (Jo r n k)) a := c
  let d' : AbstractSimplicialComplex.RealizationCell (ChC (Jo r n k)) b := d
  have h' : c'.1.1 = d'.1.1 := h
  obtain rfl : a = b := by
    have hc := c'.2
    have hd := d'.2
    rw [h'] at hc
    omega
  exact congrArg (Sigma.mk a) (Subtype.ext (Subtype.ext h') : c' = d')

variable {H : Subgroup W}

variable (B : Blk H 2) {p' : ℕ} {hp : p' ∣ r}
  (e : Nq H ≃* WMon r p' 2 hp fun i => (B.sz i : ℤ)) (he : ∀ x : Nm H, B.Rel x.1 (e (QuotientGroup.mk x)))

end

end N3REC

end

end PartRW

section PartRX

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric ContinuousMap N3LAT HXP3T95HT N3D N3FERM N3CANC

open scoped MonoidAlgebra

section tw

variable {N : Type} [Group N] [Fintype N] {A A' : Type} [TopologicalSpace A] [TopologicalSpace A'] [MulAction N A] [MulAction N A'] [ContinuousConstSMul N A] [ContinuousConstSMul N A']

theorem ktw_he (χ : N →* ℤˣ) (q : ℕ) (E : A ≃ₕ A') (hE : ∀ (x : N) a, E.toFun (x • a) = x • E.toFun a) : Nonempty (KTw χ q A ≃ₗ[ℤ[N]] KTw χ q A') := by
  let φ : KTw χ q A →ₗ[ℤ[N]] KTw χ q A' := toLin (hh q E.toFun : Hh q A →+ Hh q A') fun g x => by
    have h1 : ((MonoidAlgebra.single g 1 : ℤ[N]) • x : KTw χ q A) = (((χ g : ℤˣ) : ℤ) • hh q (⟨fun z => g • z, continuous_const_smul g⟩ : C(A, A)) x : Hh q A) :=
      (repMod_single (hrepT χ q A) g 1 x).trans (one_smul ℤ _)
    have h2 : ∀ x : Hh q A', ((MonoidAlgebra.single g 1 : ℤ[N]) • (show KTw χ q A' from x) : KTw χ q A') = (((χ g : ℤˣ) : ℤ) • hh q (⟨fun z => g • z, continuous_const_smul g⟩ : C(A', A')) x : Hh q A') := fun x =>
      (repMod_single (hrepT χ q A') g 1 x).trans (one_smul ℤ _)
    rw [h1]
    refine (map_zsmul (hh q E.toFun) _ _).trans ?_
    refine Eq.trans ?_ (h2 _).symm
    refine congrArg (fun t : Hh q A' => ((χ g : ℤˣ) : ℤ) • t) ?_
    exact (hh_comp q _ _ (show Hh q A from x)).symm.trans ((congrArg (fun f => hh q f (show Hh q A from x)) (ContinuousMap.ext fun a => hE g a)).trans (hh_comp q _ _ (show Hh q A from x)))
  exact ⟨LinearEquiv.ofBijective φ (hh_equiv q E)⟩

end tw

end N3REC

end

end PartRX

section PartRY

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function Metric ContinuousMap N3LAT N3D N3FERM N3CANC

open scoped Matrix

section fer

variable {r n k : ℕ} [NeZero r] [NeZero (r * k)]

/-- the action of the monomial matrices on the Fermat hypersurface: matrix multiplication -/
instance actF : MulAction (Mon r n) (Fer n (r * k)) where
  smul g x := ⟨toMat g *ᵥ x.1, by obtain ⟨y, hy, -⟩ := relF_ex (k := k) g x; rw [← show y.1 = toMat g *ᵥ x.1 from hy]; exact y.2⟩
  one_smul x := (((clauseAct r n k).2.2.2.2.1 x _).1 rfl)
  mul_smul g g' x := Subtype.ext (by change toMat (g * g') *ᵥ x.1 = toMat g *ᵥ (toMat g' *ᵥ x.1); rw [toMat_mul, Matrix.mulVec_mulVec])

theorem relY_iff {W : Subgroup (Mon r n)} (g : W) (x y : Y n (r * k)) : relY g.1 x y ↔ y = g • x := by
  constructor
  · intro h
    refine Subtype.ext (funext fun v => ?_)
    have h1 := h (g⁻¹ • v)
    rw [show av k g.1 (g⁻¹ • v) = g • (g⁻¹ • v) from rfl, smul_inv_smul] at h1
    exact h1
  · rintro rfl v
    exact smulR_app g x v

theorem relF_iff' {W : Subgroup (Mon r n)} (g : W) (x y : Fer n (r * k)) : relF g.1 x y ↔ y = g • x := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- the second equivalence for each subgroup `W` -/
theorem yf13 (W : Subgroup (Mon r n)) : GEquiv W (Y n (r * k)) (Fer n (r * k)) := by
  obtain ⟨f, f', H, H', h1, h2, h3, h4⟩ := equivYF (r := r) (n := n) (k := k)
  refine ⟨f, f', fun g x => (relF_iff' g _ _).1 (h1 g.1 (mem_univ _) _ _ ((relY_iff g _ _).2 rfl)), fun g x => (relY_iff g _ _).1 (h2 g.1 (mem_univ _) _ _ ((relF_iff' g _ _).2 rfl)),
    ⟨H, fun g t x => (relY_iff g _ _).1 (h3 t g.1 (mem_univ _) _ _ ((relY_iff g _ _).2 rfl))⟩, ⟨H', fun g t x => (relF_iff' g _ _).1 (h4 t g.1 (mem_univ _) _ _ ((relF_iff' g _ _).2 rfl))⟩⟩

end fer

end N3REC

end

end PartRY

section PartSG

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

noncomputable section

namespace N3REC

open Set Topology Function ContinuousMap N3LAT AbstractSimplicialComplex HXP3T95HT F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local instance dqV (B : Type) : DecidableEq (CPFVtx B) := (F16.CPFVtx.linearOrder B).toDecidableEq

/-- a copy of a type with a well-order -/
structure Wo (α : Type) where
  a : α

instance (α : Type) : LinearOrder (Wo α) := IsWellOrder.linearOrder WellOrderingRel

variable (Q : CoxFactor)

/-- the vertices of `CPF(W)` -/
abbrev VT : Type := {v : CPFVtx Q.B // v ∈ (cpf Q.cs Q.chi).biUnion id}

/-- the key of a vertex: first the root, then the point -/
def vkey (v : VT Q) : Wo (Q.B →₀ ℝ) ×ₗ Wo (Q.B →₀ ℝ) := toLex (⟨v.1.root⟩, ⟨v.1.pt⟩)

theorem vkey_inj : Injective (vkey Q) := fun v w h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
  obtain ⟨⟨r, p⟩, hv⟩ := v
  obtain ⟨⟨r', p'⟩, hw⟩ := w
  obtain rfl : r = r' := congrArg Wo.a h1
  obtain rfl : p = p' := congrArg Wo.a h2
  rfl

instance vord : LinearOrder (VT Q) :=
  let L := LinearOrder.lift' (vkey Q) (vkey_inj Q)
  { L with
    toDecidableEq := Subtype.instDecidableEq
    compare := fun a b => @compareOfLessAndEq _ a b _ (L.toDecidableLT a b) Subtype.instDecidableEq
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

instance vact : MulAction Q.G (VT Q) where
  smul g v := ⟨act Q.cs g v.1, by
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.1 v.2
    exact Finset.mem_biUnion.2 ⟨_, act_mem_cpf Q.cs Q.chi s hs g, Finset.mem_image_of_mem _ hv⟩⟩
  one_smul v := Subtype.ext (F18.OptApi.act_one_apply Q.cs v.1)
  mul_smul g g' v := Subtype.ext (F18.OptApi.act_act Q.cs g g' v.1).symm

/-- the simplicial complex `CPF(W)` -/
abbrev Kc : AbstractSimplicialComplex (VT Q) := P3T95H.complexOf (cpf Q.cs Q.chi)

/-- two vertices of a face with one root are equal -/
theorem face_root {s : Finset (VT Q)} (hs : s ∈ Kc Q) {v w : VT Q} (hv : v ∈ s) (hw : w ∈ s) (h : v.1.root = w.1.root) : v = w := by
  obtain ⟨-, σ, hσ, h1⟩ := hs
  exact Subtype.ext (cpf_root_injOn Q.cs Q.chi σ hσ _ (h1 v hv) _ (h1 w hw) h)

instance voact : OAct Q.G (Kc Q) where
  img g s hs := by
    obtain ⟨hn, σ, hσ, h1⟩ := hs
    refine ⟨hn.image _, _, act_mem_cpf Q.cs Q.chi σ hσ g, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image_of_mem _ (h1 w hw)
  mono g s hs v hv w hw h := by
    have h1 : v.1.root ≠ w.1.root := fun e => h.ne (face_root Q hs hv hw e)
    have h2 : vkey Q v < vkey Q w := h
    change vkey Q (g • v) < vkey Q (g • w)
    rw [vkey, vkey, Prod.Lex.toLex_lt_toLex] at h2 ⊢
    rcases h2 with h2 | ⟨h2, -⟩
    · exact Or.inl h2
    · exact absurd (congrArg Wo.a h2) h1

/-- **The space `Σ`**: the geometric realization of `CPF(W)` -/
abbrev Sig : Type := Realization (Kc Q)

instance sigCW : Topology.CWComplex (univ : Set (Sig Q)) := realizationCWComplex (Kc Q)

instance sigFin : Topology.RelCWComplex.Finite (univ : Set (Sig Q)) := by
  refine Topology.RelCWComplex.finite_of_finite_cells (Finite.of_injective (fun c : Σ m, Topology.RelCWComplex.cell (univ : Set (Sig Q)) m => (show RealizationCell (Kc Q) c.1 from c.2).1.1) ?_)
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  let c' : RealizationCell (Kc Q) a := c
  let d' : RealizationCell (Kc Q) b := d
  have h' : c'.1.1 = d'.1.1 := h
  obtain rfl : a = b := by
    have hc := c'.2
    have hd := d'.2
    rw [h'] at hc
    omega
  exact congrArg (Sigma.mk a) (Subtype.ext (Subtype.ext h') : c' = d')

variable {Q} {H : Subgroup Q.G}

end N3REC

end

end PartSG
