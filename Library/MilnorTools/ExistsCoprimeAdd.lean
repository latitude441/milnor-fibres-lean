/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
import all Library.MilnorTools.ClusterSpanOfWallZero
import all Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.HeqOfHomotopic
public import Library.MilnorTools.ClusterSpanOfWallZero
public import Mathlib
public import Library.MilnorTools.GeometricRepresentationInvApplyApply
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.EGamGam
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorTools.RotPEqRotMSwap
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.CsContract
public import Library.MilnorTools.ReflApply
public import Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Library.MilnorTools.AlternatingWordTwoMulSucc
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.PaperListExists
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.RootCoordinateDetSq
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.MemFilterAny
public import Library.ParkingComplex.Step59.Orb
public import Library.ParkingComplex.Step1.Bridge
public import Library.MilnorTools.FreeOfReduction
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.ScalarOfComm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Parking complexes with their group action, and an invariant form with an isolated critical point

HAND PROOF. (1) The parking complexes are given an order of the vertices (by root, colour and point), so that their realizations are finite cell complexes with
an action of the group.

(2) `in_mirror`: the fixed space of an element that is not 1 is an intersection of mirrors, so it is in one mirror.

(3) `theorem_20_1_sentence_1`, rank at least 2: the hypothesis (theorem of Feigin and Silantyev, for the degree 2 when `t = m h + 1` and for the degree `h` when
`t = m h - 1`) gives a non-constant invariant `p` whose partial derivatives are singular for the Dunkl operators at the parameter `t/h`. `fs_real`: the real or
the imaginary part `q` of `p` has a gradient that is not 0, else `p` is constant; it is a combination of `p` and its conjugate, so its partial derivatives are
singular also. By the library theorem they are homogeneous of degree `t`, and as `t` is prime to `h` they have only the common zero 0 (`fs_homog`,
`fs_isolated`). The part of `q` of degree `t + 1` is the form. In rank one the form is an even power of the variable.

(4) `realizes_ex` takes an orthonormal basis of the invariant form. `refl_iff`: the orthogonal reflections in the group are the Coxeter reflections, because the
fixed hyperplane is in a mirror by (2), so the two normals are proportional, the two maps are equal, and the representation is faithful. `realizes_refl` gives
the reflection group with `h n` equal to twice the number of the reflections.

FIDELITY. `theorem_20_1_sentence_1` states the first sentence of the theorem that its own comment quotes: there is an invariant homogeneous polynomial of degree
`D` with no critical point other than 0. The theorem of Feigin and Silantyev is not proved here: it is a named hypothesis of the Lean statement, for rank at
least 2 and for the degrees 2 and `h` only. The other declarations are support and state no printed result.
-/

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

section PartSK

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function ContinuousMap N3LAT AbstractSimplicialComplex HXP3T95HT F16 F18 FUSS P1OF

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder

open private HXP1BLKAux.cosetBlock HXP1BLKAux.actBlock HXP1BLKAux.memFull from Library.MilnorTools.IntervalRepresentative

open private HXP7P38Aux.shellingFull HXP7P38Aux.shellingPositive from Library.MilnorTools.ClusterSpanOfWallZero

open Classical in
/-- the faces of `C` with all points in `Y` -/
def flt {B : Type} (C : Finset (Finset (FussVtx B))) (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (FussVtx B)) := C.filter fun S => ∀ v ∈ S, v.pt ∈ Y

theorem mem_flt {B : Type} {C : Finset (Finset (FussVtx B))} {Y : Submodule ℝ (B →₀ ℝ)} {S : Finset (FussVtx B)} : S ∈ flt C Y ↔ S ∈ C ∧ ∀ v ∈ S, v.pt ∈ Y := by
  classical
  unfold flt; exact Finset.mem_filter

/-- **A labelled complex with an action of `W`**: a finite complex `C` on the vertices (root, colour, point) that `W` keeps, where `w ∈ W` takes the vertex `(root, colour, point)` to `(root, colour, w point)`; two vertices of a face with the same root and colour are equal. -/
structure Pc (Q : CoxFactor) where
  /-- the faces -/
  C : Finset (Finset (FussVtx Q.B))
  cx : F1.IsComplex C
  act : ∀ (w : Q.G), ∀ s ∈ C, s.image (P1BLK.actVtx Q.cs w) ∈ C
  lab : ∀ s ∈ C, ∀ v ∈ s, ∀ w ∈ s, v.root = w.root → v.colour = w.colour → v = w

/-- **The data of a parking complex** of `W`: the number `t`, and the blocks with their base flats. -/
structure Pk (Q : CoxFactor) extends Pc Q where
  /-- the number `t` -/
  t : ℕ
  /-- `IsB S X`: `S` is a block with base flat `X` -/
  IsB : Finset (Finset (FussVtx Q.B)) → Submodule ℝ (Q.B →₀ ℝ) → Prop
  tp : 0 < t
  shl : ∀ Y, P2T1.IsFlat Q.cs Y → SHL.Shellable (flt C Y) ∧ F1.dim (flt C Y) = (Module.finrank ℝ Y : ℤ) - 1
  st : ∀ S X, IsB S X → ∀ n : Q.G, P7P38.blockAct Q.cs n S = S ↔ ∀ x ∈ X, CoxeterSystem.geometricRepresentation Q.cs n x = x
  mv : ∀ S X, IsB S X → ∀ n : Q.G, IsB (P7P38.blockAct Q.cs n S) (X.map (CoxeterSystem.geometricRepresentation Q.cs n))
  ex : ∀ Y, P2T1.IsFlat Q.cs Y → Y ≠ ⊤ → ∃ S, IsB S Y
  cnt : ∀ Y, P2T1.IsFlat Q.cs Y → {S | ∃ X ≤ Y, IsB S X}.ncard = t ^ Module.finrank ℝ Y
  lat : ∀ Y, P2T1.IsFlat Q.cs Y → P7P38.FLATINT Q.cs Y (flt C Y) {S | ∃ X ≤ Y, IsB S X}

end N3RECB

end

end PartSK

section PartSR

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function ContinuousMap N3LAT AbstractSimplicialComplex HXP3T95HT F16 F18 FUSS P1OF

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local instance dqF (B : Type) : DecidableEq (FussVtx B) := (FUSS.FussVtx.linearOrder B).toDecidableEq

theorem av_one {Q : CoxFactor} (v : FussVtx Q.B) : P1BLK.actVtx Q.cs 1 v = v := by
  change FussVtx.mk v.root v.colour _ = v
  rw [Glue.geometricRepresentation_one_apply]

theorem av_mul {Q : CoxFactor} (g g' : Q.G) (v : FussVtx Q.B) : P1BLK.actVtx Q.cs (g * g') v = P1BLK.actVtx Q.cs g (P1BLK.actVtx Q.cs g' v) := by
  change FussVtx.mk v.root v.colour _ = FussVtx.mk v.root v.colour _
  rw [Glue.geometricRepresentation_mul_apply]
  rfl

namespace Pc

variable {Q : CoxFactor} (P : Pc Q)

/-- the vertices of the complex -/
abbrev VT : Type := {v : FussVtx Q.B // v ∈ P.C.biUnion id}

/-- the key of a vertex: first the root, then the colour, then the point -/
def vkey (v : P.VT) : Wo (Q.B →₀ ℝ) ×ₗ (ℕ ×ₗ Wo (Q.B →₀ ℝ)) := toLex (⟨v.1.root⟩, toLex (v.1.colour, ⟨v.1.pt⟩))

theorem vkey_inj : Injective P.vkey := fun v w h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
  obtain ⟨h2, h3⟩ := Prod.mk.inj (toLex.injective h2)
  obtain ⟨⟨r, c, p⟩, hv⟩ := v
  obtain ⟨⟨r', c', p'⟩, hw⟩ := w
  obtain rfl : r = r' := congrArg Wo.a h1
  obtain rfl : c = c' := h2
  obtain rfl : p = p' := congrArg Wo.a h3
  rfl

instance vord : LinearOrder P.VT :=
  let L := LinearOrder.lift' P.vkey P.vkey_inj
  { L with
    toDecidableEq := Subtype.instDecidableEq
    compare := fun a b => @compareOfLessAndEq _ a b _ (L.toDecidableLT a b) Subtype.instDecidableEq
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

instance vact : MulAction Q.G P.VT where
  smul g v := ⟨P1BLK.actVtx Q.cs g v.1, by
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.1 v.2
    exact Finset.mem_biUnion.2 ⟨_, P.act g s hs, Finset.mem_image_of_mem _ hv⟩⟩
  one_smul v := Subtype.ext (av_one v.1)
  mul_smul g g' v := Subtype.ext (av_mul g g' v.1)

/-- the simplicial complex -/
abbrev Kc : AbstractSimplicialComplex P.VT := P3T95H.complexOf P.C

/-- two vertices of a face with one label are equal -/
theorem face_lab {s : Finset P.VT} (hs : s ∈ P.Kc) {v w : P.VT} (hv : v ∈ s) (hw : w ∈ s) (h : v.1.root = w.1.root) (h' : v.1.colour = w.1.colour) : v = w := by
  obtain ⟨-, σ, hσ, h1⟩ := hs
  exact Subtype.ext (P.lab σ hσ _ (h1 v hv) _ (h1 w hw) h h')

instance voact : OAct Q.G P.Kc where
  img g s hs := by
    obtain ⟨hn, σ, hσ, h1⟩ := hs
    refine ⟨hn.image _, _, P.act g σ hσ, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image_of_mem _ (h1 w hw)
  mono g s hs v hv w hw h := by
    have h1 : ¬ (v.1.root = w.1.root ∧ v.1.colour = w.1.colour) := fun e => h.ne (P.face_lab hs hv hw e.1 e.2)
    have h2 : P.vkey v < P.vkey w := h
    change P.vkey (g • v) < P.vkey (g • w)
    rw [vkey, vkey, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex] at h2 ⊢
    rcases h2 with h2 | ⟨h2, h3 | ⟨h3, -⟩⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h2, Or.inl h3⟩
    · exact absurd ⟨congrArg Wo.a h2, h3⟩ h1

/-- **The space `Σ`**: the geometric realization of the parking complex -/
abbrev Sig : Type := Realization P.Kc

instance sigCW : Topology.CWComplex (univ : Set P.Sig) := realizationCWComplex P.Kc

instance sigFin : Topology.RelCWComplex.Finite (univ : Set P.Sig) := by
  refine Topology.RelCWComplex.finite_of_finite_cells (Finite.of_injective (fun c : Σ m, Topology.RelCWComplex.cell (univ : Set P.Sig) m => (show RealizationCell P.Kc c.1 from c.2).1.1) ?_)
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  let c' : RealizationCell P.Kc a := c
  let d' : RealizationCell P.Kc b := d
  have h' : c'.1.1 = d'.1.1 := h
  obtain rfl : a = b := by
    have hc := c'.2
    have hd := d'.2
    rw [h'] at hc
    omega
  exact congrArg (Sigma.mk a) (Subtype.ext (Subtype.ext h') : c' = d')

end Pc

end N3RECB

end

end PartSR

section PartSJ

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function N3LAT AbstractSimplicialComplex TauCeti Metric Topology.RelCWComplex

attribute [local instance] realizationCWComplex

section model

instance rcFin {V : Type} [LinearOrder V] [_root_.Finite V] (K : AbstractSimplicialComplex V) (n : ℕ) : _root_.Finite (RealizationCell K n) :=
  Finite.of_injective (fun c : RealizationCell K n => c.1.1) fun c d h => RealizationCell.ext h

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}

end model

end N3RECB

end

end PartSJ

section PartSU

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function ContinuousMap N3LAT AbstractSimplicialComplex HXP3T95HT F16 F18 FUSS P1OF

open scoped MonoidAlgebra

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local instance dqG (B : Type) : DecidableEq (FussVtx B) := (FUSS.FussVtx.linearOrder B).toDecidableEq

namespace Pk

variable {Q : CoxFactor} (P : Pk Q)

section flat

variable (Y : Submodule ℝ (Q.B →₀ ℝ))

/-- the vertices with point in the flat -/
abbrev VY : Type := {v : FussVtx Q.B // v ∈ (flt P.C Y).biUnion id}

theorem vy_sub {v : FussVtx Q.B} (h : v ∈ (flt P.C Y).biUnion id) : v ∈ P.C.biUnion id := by
  obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.1 h
  exact Finset.mem_biUnion.2 ⟨s, (mem_flt.1 hs).1, hv⟩

def inY (v : P.VY Y) : P.VT := ⟨v.1, P.vy_sub Y v.2⟩

theorem inY_inj : Injective (P.inY Y) := fun v w h => Subtype.ext (congrArg (fun u : P.VT => u.1) h)

instance yord : LinearOrder (P.VY Y) :=
  let L := LinearOrder.lift' (P.inY Y) (P.inY_inj Y)
  { L with
    toDecidableEq := Subtype.instDecidableEq
    compare := fun a b => @compareOfLessAndEq _ a b _ (L.toDecidableLT a b) Subtype.instDecidableEq
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

end flat

end Pk

end N3RECB

end

end PartSU

section PartSW

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function ContinuousMap N3LAT AbstractSimplicialComplex HXP3T95HT F16 F18 FUSS P1OF N3CANC

open scoped MonoidAlgebra

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section cl

variable {Q : CoxFactor} {H : Subgroup Q.G}

/-- a proper fixed space is contained in a mirror -/
theorem in_mirror {n : Q.G} (hn : n ≠ 1) : ∃ t, Q.cs.IsReflection t ∧ ∀ x, CoxeterSystem.geometricRepresentation Q.cs n x = x → CoxeterSystem.geometricRepresentation Q.cs t x = x := by
  obtain ⟨A, h1, h2⟩ := ((P3FLAT.unitProof_P3P87 Q).1 n).2.2.2
  have h3 : A.Nonempty := by
    by_contra h4
    rw [Finset.not_nonempty_iff_eq_empty] at h4
    subst h4
    refine hn (Glue.geometricRepresentation_injective Q.cs (LinearMap.ext fun x => ?_))
    have h5 : x ∈ P3FLAT.FixS Q.cs n := by rw [h2]; simp
    rw [Glue.geometricRepresentation_one_apply]
    exact sub_eq_zero.1 h5
  obtain ⟨t, ht⟩ := h3
  refine ⟨t, h1 t ht, fun x hx => ?_⟩
  have h5 : x ∈ P3FLAT.FixS Q.cs n := sub_eq_zero.2 hx
  rw [h2] at h5
  exact sub_eq_zero.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h5 t) ht)

end cl

end N3RECB

end

end PartSW

section PartSX

noncomputable section

namespace N3RECB

open N3REC

open Set Function N3CANC Matrix

open scoped Quaternion MonoidAlgebra TensorProduct

section onb

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- an orthonormal basis for a positive definite symmetric form -/
theorem ex_onb (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sym : ∀ x y, B x y = B y x) (pos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => sym y x
      re_inner_nonneg := fun x => by
        by_cases h : x = 0
        · subst h; exact le_of_eq (by simp)
        · exact (pos x h).le
      definite := fun x h => by by_contra hx; exact (pos x hx).ne' h
      add_left := fun x y z => by change B (x + y) z = B x z + B y z; rw [map_add]; rfl
      smul_left := fun x y r => by change B (r • x) y = r * B x y; rw [map_smul]; rfl }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  refine ⟨(stdOrthonormalBasis ℝ V).toBasis, fun i j => ?_⟩
  rw [OrthonormalBasis.coe_toBasis]
  exact orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ V).orthonormal i j

theorem onb_repr {n : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis (Fin n) ℝ V) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x : V) (i : Fin n) : b.repr x i = B (b i) x := by
  have h := congrArg (B (b i)) (b.sum_repr x)
  rw [map_sum, Finset.sum_eq_single i] at h
  · rw [← h, map_smul, hb, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj; rw [map_smul, hb, if_neg hj.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

variable {N : Type} [Group N] [Fintype N]

end onb

end N3RECB

end

end PartSX

section PartTD

noncomputable section

namespace N3RECB

open N3REC

open N3LAST MvPolynomial

/-- The theorem of Feigin and Silantyev at one basic degree `e`: for each `m ≥ 0` there is a nonconstant invariant polynomial whose partial derivatives are killed by the Dunkl operators with parameter `(e-1)/h₀ + m`. (For all basic degrees
together this is `N3LAST.FeiginSilantyev`: Singular polynomials from orbit spaces, Theorem 4.8 and Proposition 2.11.) -/
def FSdeg {W : Type} [Group W] [Fintype W] {n : ℕ} (ρ : W →* Matrix (Fin n) (Fin n) ℝ) (h₀ e : ℕ) : Prop :=
  ∀ m : ℕ, ∃ p : Po n, InvPoly ρ p ∧ (∀ a : ℂ, p ≠ C a) ∧ ∀ j, Singular ρ (((e : ℂ) - 1) / h₀ + m) (pderiv j p)

/-- **Theorem 20.1, the first sentence** ("In the setting of Theorem 19.1, there is a `W`-invariant homogeneous polynomial of degree `D` with no nonzero critical point"): `ρ` is the geometric representation of a finite irreducible real
reflection group `W` of rank `n`, with the Coxeter number `h₀ = 2 |refs| / n`; `t = m h₀ ± 1`, `m ≥ 1`, `D = t + 1`. The cited theorem of Feigin and Silantyev is used, as in the print, for the rank two or more and for the basic degrees `2` and `h₀`. -/
def Theorem_20_1_sentence_1 : Prop := ∀ (W : Type) [Group W] [Fintype W] (n h₀ m t : ℕ) (ρ : W →* Matrix (Fin n) (Fin n) ℝ), ReflRep ρ → h₀ * n = 2 * (refs ρ).card → 1 ≤ m → (t = m * h₀ + 1 ∨ t = m * h₀ - 1) →
  (2 ≤ n → FSdeg ρ h₀ 2 ∧ FSdeg ρ h₀ h₀) → ∃ f : Po n, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧ OnlyZero (grad f)

section

variable {W : Type} [Group W] [Fintype W] {n : ℕ} {ρ : W →* Matrix (Fin n) (Fin n) ℝ}

/-- a nonconstant invariant polynomial with singular partial derivatives gives a real form -/
theorem fs_real (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {t : ℕ} (ht : 1 ≤ t) (hc : t.Coprime h₀) (p : Po n) (hp : InvPoly ρ p) (hpc : ∀ a : ℂ, p ≠ C a)
    (hs : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j p)) : ∃ f : Po n, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧ OnlyZero (grad f) := by
  obtain ⟨a, b, ha, hb', h3, h4, h5⟩ := re_im p
  have hcj : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j (cj p)) := fun j => by
    have h6 : pderiv j (cj p) = cj (pderiv j p) := by unfold cj; rw [pderiv_map]
    have h7 : (((t : ℝ) / h₀ : ℝ) : ℂ) = (t : ℂ) / h₀ := by push_cast; rfl
    rw [h6, ← h7]; exact singular_cj (by rw [h7]; exact hs j)
  have key : ∀ α β : ℂ, ∀ q : Po n, q = C α * p + C β * cj p → (∃ i, grad q i ≠ 0) → RealPoly q → ∃ f : Po n, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧ OnlyZero (grad f) := by
    intro α β q hq hne hreal
    have hinv : InvPoly ρ q := by rw [hq]; exact inv_comb hp (inv_cj hp) α β
    have hsing : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j q) := fun j => by
      rw [hq, map_add, pderiv_C_mul, pderiv_C_mul]; exact singular_comb (hs j) (hcj j) α β
    have hhom := fs_homog hr hh hinv hsing
    have hgr : ∀ i, pderiv i (homogeneousComponent (t + 1) q) = pderiv i q := by
      intro i
      rw [← comp_pderiv]
      exact (homogeneousComponent_of_mem (hhom i)).trans (if_pos rfl)
    have hgr' : grad (homogeneousComponent (t + 1) q) = grad q := funext hgr
    refine ⟨homogeneousComponent (t + 1) q, fun s => ?_, fun g => ?_, homogeneousComponent_isHomogeneous _ _, ?_⟩
    · rw [coeff_homogeneousComponent]; split_ifs
      · exact hreal s
      · rfl
    · rw [pact_eq, ← comp_lsub, ← pact_eq, hinv g]
    · rw [hgr']; exact fs_isolated hr hh ht hc hinv hsing hne
  by_cases hga : ∃ i, grad a i ≠ 0
  · exact key (1 / 2) (1 / 2) a (by rw [h4]; ring) hga ha
  · by_cases hgb : ∃ i, grad b i ≠ 0
    · exact key (-Complex.I / 2) (-(-Complex.I / 2)) b (by rw [h5, C_neg]; ring) hgb hb'
    · exfalso
      push Not at hga hgb
      have h6 : ∀ i, pderiv i p = 0 := fun i => by
        have e1 := hga i; have e2 := hgb i
        unfold grad at e1 e2
        rw [h3, map_add, pderiv_C_mul, e1, e2, mul_zero, add_zero]
      have h7 : p.IsHomogeneous 0 := euler_homog (by
        rw [Finset.sum_eq_zero fun j _ => by rw [h6 j, mul_zero]]; simp)
      exact hpc _ (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h7.totalDegree_le))

/-- rank one: the matrices are `1` and `-1` -/
theorem rk_one {ρ : W →* Matrix (Fin 1) (Fin 1) ℝ} (hr : ReflRep ρ) (g : W) : ρ g 0 0 = 1 ∨ ρ g 0 0 = -1 := by
  have h1 := congrFun (congrFun (hr.orth g) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
  exact mul_self_eq_one_iff.1 h1

theorem rk_one_refs {ρ : W →* Matrix (Fin 1) (Fin 1) ℝ} (hr : ReflRep ρ) : (refs ρ).card = 1 := by
  obtain ⟨s, a, ha⟩ := hr.nontriv
  refine Finset.card_eq_one.2 ⟨s, Finset.eq_singleton_iff_unique_mem.2 ⟨mem_refs.2 ⟨a, ha⟩, fun s' hs' => ?_⟩⟩
  obtain ⟨b, hb⟩ := mem_refs.1 hs'
  have key : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (c : Fin 1 → ℝ), IsRefl M c → M 0 0 = -1 := fun M c hc => by
    have h1 := hc.1
    rw [dotProduct, Fin.sum_univ_one] at h1
    rw [hc.2, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply, h1]; norm_num
  refine hr.faithful ?_
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, key _ b hb, key _ a ha]

/-- rank one: an even power -/
theorem rk_one_form {ρ : W →* Matrix (Fin 1) (Fin 1) ℝ} (hr : ReflRep ρ) (e : ℕ) (he : 1 ≤ e) : ∃ f : Po 1, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (2 * e) ∧ OnlyZero (grad f) := by
  refine ⟨X 0 ^ (2 * e), fun s => ?_, fun g => ?_, ?_, fun x hx => ?_⟩
  · classical
    rw [coeff_X_pow]; split_ifs
    · rfl
    · rfl
  · refine poly_ext fun x => ?_
    rw [pact_eq, eval_lsub, map_pow, map_pow, eval_X, eval_X]
    have h1 : (cm (ρ g⁻¹)).mulVec x 0 = ((ρ g⁻¹ 0 0 : ℝ) : ℂ) * x 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; rfl
    rw [h1]
    rcases rk_one hr g⁻¹ with h | h
    · rw [h, Complex.ofReal_one, one_mul]
    · rw [h, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, pow_mul, pow_mul, neg_sq]
  · have := (isHomogeneous_X ℂ (0 : Fin 1)).pow (2 * e)
    rwa [one_mul] at this
  · have h1 := hx 0
    unfold grad at h1
    rw [pderiv_pow, pderiv_X_self, mul_one, map_mul, map_pow, eval_X, map_natCast] at h1
    funext i
    rw [Subsingleton.elim i 0]
    exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (by omega)))

end

theorem theorem_20_1_sentence_1 : Theorem_20_1_sentence_1 := by
  intro W _ _ n h₀ m t ρ hr hh hm ht hFS
  have h2 := two_le hr hh
  have h0 : (h₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmh : h₀ ≤ m * h₀ := Nat.le_mul_of_pos_left _ hm
  have hn := hr.pos
  rcases Nat.lt_or_ge n 2 with h1 | h1
  · obtain rfl : n = 1 := by omega
    rw [rk_one_refs hr] at hh
    obtain rfl : h₀ = 2 := by omega
    rcases ht with rfl | rfl
    · obtain ⟨f, h3, h4, h5, h6⟩ := rk_one_form hr (m + 1) (by omega)
      exact ⟨f, h3, h4, by convert h5 using 1; ring, h6⟩
    · obtain ⟨f, h3, h4, h5, h6⟩ := rk_one_form hr m hm
      exact ⟨f, h3, h4, by convert h5 using 1; omega, h6⟩
  · obtain ⟨hF2, hFh⟩ := hFS h1
    rcases ht with rfl | rfl
    · obtain ⟨p, hp, hpc, hs⟩ := hF2 m
      have e1 : (((2 : ℕ) : ℂ) - 1) / h₀ + m = ((m * h₀ + 1 : ℕ) : ℂ) / h₀ := by push_cast; field_simp; ring
      rw [e1] at hs
      refine fs_real hr hh (Nat.le_add_left _ _) ?_ p hp hpc hs
      rw [Nat.coprime_comm]; exact (Nat.coprime_mul_right_add_right h₀ 1 m).2 (Nat.coprime_one_right h₀)
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      have e : (q + 1) * h₀ - 1 = q * h₀ + (h₀ - 1) := by rw [Nat.succ_mul]; omega
      obtain ⟨p, hp, hpc, hs⟩ := hFh q
      have e1 : ((h₀ : ℂ) - 1) / h₀ + q = ((q * h₀ + (h₀ - 1) : ℕ) : ℂ) / h₀ := by push_cast [Nat.cast_sub (show 1 ≤ h₀ by omega)]; field_simp; ring
      rw [e1] at hs
      rw [e]
      refine fs_real hr hh (by omega) ?_ p hp hpc hs
      rw [Nat.coprime_comm, Nat.coprime_mul_right_add_right]
      exact (Nat.coprime_self_sub_right (show 1 ≤ h₀ by omega)).2 (Nat.coprime_one_right h₀)

theorem fsdeg_of {W : Type} [Group W] [Fintype W] {n : ℕ} {ρ : W →* Matrix (Fin n) (Fin n) ℝ} {h₀ : ℕ} (h : FeiginSilantyev ρ h₀) (h2 : IsBasicDegree ρ 2) (h3 : IsBasicDegree ρ h₀) : FSdeg ρ h₀ 2 ∧ FSdeg ρ h₀ h₀ :=
  ⟨fun m => h 2 m h2, fun m => h h₀ m h3⟩

end N3RECB

end

end PartTD

section PartTF

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function Metric N3LAST MvPolynomial

open scoped unitInterval ContinuousMap

/-- the level `M_f = {x : f(x) = 1}` of an invariant polynomial on the complexified space, a space with the action of the group -/
def Mf {W : Type} [Group W] {d : ℕ} (ρ : W →* Matrix (Fin d) (Fin d) ℝ) (f : Po d) (_ : InvPoly ρ f) : Type := {x : Fin d → ℂ // eval x f = 1}

section

variable {W : Type} [Group W] {d : ℕ} {ρ : W →* Matrix (Fin d) (Fin d) ℝ}

instance {f : Po d} {i : InvPoly ρ f} : TopologicalSpace (Mf ρ f i) := instTopologicalSpaceSubtype

instance {f : Po d} {i : InvPoly ρ f} : MulAction W (Mf ρ f i) where
  smul g x := ⟨(cm (ρ g)).mulVec x.1, (i.eval_eq g x.1).trans x.2⟩
  one_smul x := Subtype.ext (by change (cm (ρ 1)).mulVec x.1 = x.1; rw [map_one, cm_one, Matrix.one_mulVec])
  mul_smul g g' x := Subtype.ext (by change (cm (ρ (g * g'))).mulVec x.1 = (cm (ρ g)).mulVec ((cm (ρ g')).mulVec x.1); rw [map_mul, cm_mul, Matrix.mulVec_mulVec])

end

end N3RECB

end

end PartTF

section PartTG

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function Metric N3LAST MvPolynomial

open scoped ContinuousMap

open N3LAT AbstractSimplicialComplex F16 F18 N3CANC

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- `ρ` is the group `W` on the Euclidean space `V` in orthonormal coordinates: an orthogonal matrix representation that is isomorphic to the geometric representation of the Coxeter system. -/
def Realizes (Q : CoxFactor) {n : ℕ} (ρ : Q.G →* Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Orth ρ ∧ ∃ L : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ), ∀ (g : Q.G) (v : Q.B →₀ ℝ), L (CoxeterSystem.geometricRepresentation Q.cs g v) = (ρ g).mulVec (L v)

/-- each finite irreducible Coxeter system has an orthogonal realization -/
theorem realizes_ex (Q : CoxFactor) : ∃ ρ : Q.G →* Matrix (Fin (Module.finrank ℝ (Q.B →₀ ℝ))) (Fin (Module.finrank ℝ (Q.B →₀ ℝ))) ℝ, Realizes Q ρ := by
  classical
  have h1 : ∀ x y : Q.B →₀ ℝ, CoxeterMatrix.geometricForm Q.M x y = CoxeterMatrix.geometricForm Q.M y x := fun x y => Glue.geometricForm_comm x y
  have h2 : ∀ x : Q.B →₀ ℝ, x ≠ 0 → 0 < CoxeterMatrix.geometricForm Q.M x x := fun x hx => Glue.geometricForm_pos Q.cs x hx
  obtain ⟨b, hb⟩ := ex_onb (CoxeterMatrix.geometricForm Q.M) h1 h2
  have e : ∀ x y : Q.B →₀ ℝ, ∑ k, b.repr x k * b.repr y k = CoxeterMatrix.geometricForm Q.M x y := fun x y => by
    have h3 : ∀ k, b.repr x k * b.repr y k = b.repr x k * CoxeterMatrix.geometricForm Q.M (b k) y := fun k => by rw [onb_repr _ b hb y k]
    rw [Finset.sum_congr rfl fun k _ => h3 k]
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  let ρ : Q.G →* Matrix (Fin (Module.finrank ℝ (Q.B →₀ ℝ))) (Fin (Module.finrank ℝ (Q.B →₀ ℝ))) ℝ :=
    { toFun := fun g => LinearMap.toMatrix b b (CoxeterSystem.geometricRepresentation Q.cs g)
      map_one' := by rw [map_one]; exact LinearMap.toMatrix_one b
      map_mul' := fun g g' => by rw [map_mul]; exact LinearMap.toMatrix_mul b _ _ }
  have hρ : ∀ g, ρ g = LinearMap.toMatrix b b (CoxeterSystem.geometricRepresentation Q.cs g) := fun _ => rfl
  refine ⟨ρ, fun g => ?_, b.equivFun, fun g v => ?_⟩
  · refine mul_eq_one_comm.1 ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hb i j, ← Glue.geometricForm_geometricRepresentation Q.cs g (b i) (b j), ← e]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, hρ, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  · rw [hρ]
    exact (LinearMap.toMatrix_mulVec_repr b b _ v).symm

end N3RECB

end

end PartTG

section PartTI

noncomputable section

namespace N3RECB

open N3REC

open Set Function N3LAST F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section

variable {Q : CoxFactor} [Fintype Q.G] {n : ℕ} {ρ : Q.G →* Matrix (Fin n) (Fin n) ℝ}

/-- a simple reflection acts as an orthogonal reflection -/
theorem simple_refl (ho : Orth ρ) (L : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hL : ∀ (g : Q.G) (v : Q.B →₀ ℝ), L (CoxeterSystem.geometricRepresentation Q.cs g v) = (ρ g).mulVec (L v)) (i : Q.B) :
    ∃ a, IsRefl (ρ (Q.cs.simple i)) a := by
  obtain ⟨u, hu⟩ : ∃ u, u = L (simpleRoot i) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → ℝ) → ℝ, ∀ v, φ v = 2 * CoxeterMatrix.geometricForm Q.M (simpleRoot i) (L.symm v) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ v, (ρ (Q.cs.simple i)).mulVec v = v - φ v • u := fun v => by
    have h2 := hL (Q.cs.simple i) (L.symm v)
    rw [L.apply_symm_apply, Glue.geometricRepresentation_simple_apply, map_sub, map_smul, L.apply_symm_apply] at h2
    rw [← h2, hφ, hu]
  have h3 : φ u = 2 := by
    rw [hφ, hu, L.symm_apply_apply, Glue.geometricForm_simpleRoot_self, mul_one]
  have hu0 : u ≠ 0 := fun h => by
    have h4 : φ u = 0 := by rw [h, hφ, map_zero, map_zero, mul_zero]
    rw [h3] at h4; norm_num at h4
  have hc : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hu0 (dotProduct_self_eq_zero.1 h.symm)
  have h5 : ∀ v, φ v * (u ⬝ᵥ u) = 2 * (u ⬝ᵥ v) := fun v => by
    have h6 := ho.dot (Q.cs.simple i) v u
    rw [h1, h1 u, h3] at h6
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h6
    rw [dotProduct_comm u v]; linarith
  have hk : 0 ≤ 2 / (u ⬝ᵥ u) := by positivity
  refine ⟨Real.sqrt (2 / (u ⬝ᵥ u)) • u, ?_, Matrix.mulVec_injective (funext fun v => ?_)⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hk, div_mul_cancel₀ _ hc.ne']
  · rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, vmv, smul_dotProduct, smul_smul, smul_eq_mul, mul_right_comm, Real.mul_self_sqrt hk]
    congr 2
    have h7 := h5 v
    field_simp
    linarith

theorem real_inj (L : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hL : ∀ (g : Q.G) (v : Q.B →₀ ℝ), L (CoxeterSystem.geometricRepresentation Q.cs g v) = (ρ g).mulVec (L v)) : Injective ρ := fun g g' h =>
  Glue.geometricRepresentation_injective Q.cs (LinearMap.ext fun v => L.injective (by rw [hL, hL, h]))

/-- the orthogonal reflections of the group are the reflections of the Coxeter system -/
theorem refl_iff (ho : Orth ρ) (L : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hL : ∀ (g : Q.G) (v : Q.B →₀ ℝ), L (CoxeterSystem.geometricRepresentation Q.cs g v) = (ρ g).mulVec (L v)) (s : Q.G) :
    (∃ a, IsRefl (ρ s) a) ↔ Q.cs.IsReflection s := by
  have key : ∀ t, Q.cs.IsReflection t → ∃ b, IsRefl (ρ t) b := by
    rintro _ ⟨g, i, rfl⟩
    obtain ⟨a, ha⟩ := simple_refl ho L hL i
    exact ⟨_, refl_conj ho ha g⟩
  refine ⟨fun ⟨a, ha⟩ => ?_, key s⟩
  have h1 : s ≠ 1 := fun h => by
    have h2 := refl_apply ha a
    rw [h, map_one, Matrix.one_mulVec, ha.1] at h2
    have h3 : (2 : ℝ) • a = 0 := by
      have := congrArg (fun z => a - z) h2
      simpa using this.symm
    have h4 : a = 0 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
    have h5 := ha.1
    rw [h4, zero_dotProduct] at h5
    norm_num at h5
  obtain ⟨t, ht, hts⟩ := in_mirror h1
  obtain ⟨b, hb⟩ := key t ht
  have h2 : ∀ v, a ⬝ᵥ v = 0 → b ⬝ᵥ v = 0 := fun v hv => by
    have h3 : CoxeterSystem.geometricRepresentation Q.cs s (L.symm v) = L.symm v := L.injective (by rw [hL, L.apply_symm_apply, refl_apply ha, hv, zero_smul, sub_zero])
    have h4 := hts _ h3
    have h5 : (ρ t).mulVec v = v := by
      have := hL t (L.symm v)
      rw [h4, L.apply_symm_apply] at this; exact this.symm
    rw [refl_apply hb] at h5
    have h6 : (b ⬝ᵥ v) • b = 0 := by
      have := congrArg (fun z => v - z) h5
      simpa using this
    rcases smul_eq_zero.1 h6 with h7 | h7
    · exact h7
    · rw [h7, zero_dotProduct]
  obtain ⟨k, hk⟩ : ∃ k, k = (a ⬝ᵥ b) / 2 := ⟨_, rfl⟩
  have h3 : a ⬝ᵥ (b - k • a) = 0 := by rw [dotProduct_sub, dotProduct_smul, ha.1, smul_eq_mul, hk]; ring
  have h4 := h2 _ h3
  have h5 : (b - k • a) ⬝ᵥ (b - k • a) = 0 := by rw [sub_dotProduct, h4, smul_dotProduct, h3, smul_zero, sub_zero]
  have h6 : b = k • a := sub_eq_zero.1 (dotProduct_self_eq_zero.1 h5)
  have h7 : k * k = 1 := by
    have := hb.1
    rw [h6, smul_dotProduct, dotProduct_smul, ha.1, smul_eq_mul, smul_eq_mul] at this
    linarith
  have h8 : ρ t = ρ s := by
    rw [hb.2, ha.2, h6, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, h7, one_smul]
  rwa [real_inj L hL h8] at ht

/-- **The two descriptions of the setting agree**: an orthogonal realization of a finite irreducible Coxeter system is the geometric representation of a finite irreducible real reflection group, and the order of a Coxeter element is `2 |refs| / n`. -/
theorem realizes_refl (h : Realizes Q ρ) : ReflRep ρ ∧ Q.chi.order * n = 2 * (refs ρ).card := by
  classical
  obtain ⟨ho, L, hL⟩ := h
  have hr := refl_iff ho L hL
  have hn : n = Fintype.card Q.B := by
    have := L.finrank_eq
    rw [Module.finrank_finsupp_self, Module.finrank_fin_fun] at this
    exact this.symm
  refine ⟨⟨ho, real_inj L hL, ?_, fun A hA => ?_, ?_⟩, ?_⟩
  · refine top_le_iff.1 ?_
    rw [← Q.cs.subgroup_closure_range_simple]
    exact Subgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact simple_refl ho L hL i)
  · have hU : ∀ j, ∀ u ∈ A.comap L.toLinearMap, CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple j) u ∈ A.comap L.toLinearMap := fun j u hu => by
      change L _ ∈ A
      rw [hL]; exact hA _ _ hu
    have hA' : A = (A.comap L.toLinearMap).map L.toLinearMap := (Submodule.map_comap_eq_of_surjective L.surjective A).symm
    rcases HXD1DET.inv_sub Q.cs Q.irr _ hU with h1 | h1
    · left; rw [hA', h1, Submodule.map_bot]
    · right; rw [hA', h1, Submodule.map_top]; exact LinearEquiv.range L
  · obtain ⟨i⟩ := Q.irr.1
    exact ⟨_, simple_refl ho L hL i⟩
  · have h1 := HXP2L1FAux.reflection_count Q.cs Q.irr Q.chi
    have h2 : ((refs ρ : Finset Q.G) : Set Q.G) = P2L1F.reflsOf Q.cs ⊥ := by
      ext s
      rw [Finset.mem_coe, mem_refs, hr]
      exact ⟨fun h => ⟨h, bot_le⟩, fun h => h.1⟩
    rw [← h2, Set.ncard_coe_finset] at h1
    rw [h1, hn, mul_comm]; rfl

end

end N3RECB

end

end PartTI
