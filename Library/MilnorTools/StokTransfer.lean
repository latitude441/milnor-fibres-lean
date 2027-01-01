/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.HeqOfHomotopic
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
public import Library.MilnorTools.FixStcMap
public import Library.MilnorTools.HSubOfGt
public import Library.MilnorTools.PathConnOfNull
public import Library.MilnorTools.RotToPMul
public import Library.MilnorTools.GoodFMono
public import Library.MilnorTools.ReflApp

@[expose] public section

/-!
# Reduction of the equivariant homotopy equivalence to the planes and to the top homology

HAND PROOF. `G = W × μ_D`, `D = mh + 2`, acts on the complex `X` and on the level `M = {f = 1}` of an invariant form `f` of degree `D` with a critical point only at 0. `StOK X Y H` says that an equivariant map on the points with larger stabilizers, which is an equivalence there on each fixed set, extends to an equivalence of the fixed sets of `H`.
(1) `stok_transfer`: this statement depends only on the equivariant homotopy type of `Y`. Move the map with the equivalence, extend it, move it back, and correct it on the given part by the homotopy extension property.
(2) `reduction`: replace `M` by a finite complex with cells. For each `H` the fixed sets are wedges of spheres of the same dimension and number, or empty. Use the dimension `d` of the fixed space: `d = 0` is empty; `d = 1` is a finite set; `d = 2` is the hypothesis on the planes, or the case of a trivial normalizer quotient; `d ≥ 3` is the cancellation step with the conditions on the top homology. If a larger subgroup has the same fixed space there is nothing to extend. All stages together give the equivalence.
(3) `klein`: count the pairs of an element that is not 1 and a fixed point, where each such element has two fixed points. If there are two exceptional orbits and an invariant set `Z` of exceptional points besides, there are exactly three exceptional orbits. The equation of the orders (`kl_arith`) gives `|Z| ∈ {2, 4, 6, 8, 12, 20, 30}`, or one of the two orbits has two points and a stabilizer of order `|Z|`.
(4) `zeros`: a binary form of degree `D` with a critical point only at 0 has `D` different zeros on the projective line. `two_lines`: an element that is not a scalar has two eigenlines. So (3) applies to a fixed plane (`comm_or`). In the second case an element that exchanges the two lines of the orbit and an element of the stabilizer have a commutator with an eigenvalue of order `D` (`fin_step`). A commutator lies in `W` (`o1_core`). So if no element of `W` has such an eigenvalue and `D` is not in the list, the plane has a free orbit of zeros or at most one orbit of special lines.
(5) No such eigenvalue: by Springer's theorem, or for `E₆`, `E₇` because Euler's function of `D` is larger than the rank (`no_eig`, `tot8`, `tot8'`, `o1_e6`, `o1_e7`).
(6) `fix_homeo`: the fixed set of `H` in the realization of a complex is the realization of the complex of the orbits. The barycentric coordinates give a continuous bijection of compact Hausdorff spaces. With the known wedge type of these orbit complexes the complex of the group satisfies the hypotheses of (2) (`cpf_recD`).
(7) `oddequivred_trace`, `odde67`, `odde8` put the steps together for odd `m ≥ 3`.

FIDELITY. This is a support file. It states no printed result of the paper. The last theorems are conditional. Their hypotheses are the cited theorems of Jacobinski and of Springer (`JacobinskiSFC`, `SpringerEigen`), and `ODDPLANES`, `TRACEREAL`, `ODDEICHALL` and `E8COMPLEX`, which this file defines as statements and does not prove.
-/

namespace N3Cor
end N3Cor

set_option autoImplicit false

section PRed


noncomputable section

namespace Fr1G3

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap

open scoped unitInterval ContinuousMap MonoidAlgebra

section transfer

variable {G : Type} [Group G] [Finite G] {X Y Z : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]

/-- an equivalence with action is a homotopy equivalence on each fixed set, by the same map -/
theorem ge_he {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] {f : C(A, B)} {f' : C(B, A)} (hf : Eqv G f) (hf' : Eqv G f')
    (h1 : GHo G (f'.comp f) (ContinuousMap.id A)) (h2 : GHo G (f.comp f') (ContinuousMap.id B)) (H : Subgroup G) : HE f (Fx H A) (Fx H B) := by
  have k1 := h1.fx (fun g x => by change f' (f (g • x)) = g • f' (f x); rw [hf, hf']) (fun _ _ => rfl) H
  have k2 := h2.fx (fun g x => by change f (f' (g • x)) = g • f (f' x); rw [hf', hf]) (fun _ _ => rfl) H
  exact ⟨⟨fxm f hf H, fxm f' hf' H, k1, k2⟩, fun x => rfl⟩

/-- **The stage depends only on the equivariant homotopy type of the target.** -/
theorem stok_transfer (c : NCW G X) (c' : NCW G Y) (H : Subgroup G) [Nonempty Y] (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n))
    (E : GEquiv G Z Y) (hs : StOK X Z H) : StOK X Y H := by
  classical
  obtain ⟨u, v, hu, hv, h1, h2⟩ := E
  have hvu := h2
  obtain ⟨K, hK⟩ := h2
  refine stage_of2 c c' H fun g hg he => ?_
  have z0 : ∀ x : X, x ∈ Sg H X → x ∈ Fx H X := fun x hx => Sg_sub hx
  let y0 : Y := Classical.arbitrary Y
  let f : X → Z := fun x => if h : x ∈ Sg H X then v (g ⟨⟨x, Sg_sub h⟩, h⟩ : Fx H Y).1 else v y0
  have hf : ∀ x (h : x ∈ Sg H X), f x = v (g ⟨⟨x, Sg_sub h⟩, h⟩ : Fx H Y).1 := fun x h => dite_eq_left h
  obtain ⟨F, F1, F2, F3⟩ := hs f (by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun x : Sg H X => v (g ⟨⟨x.1, Sg_sub x.2⟩, x.2⟩ : Fx H Y).1 := by fun_prop
      exact this.congr fun x => (hf x.1 x.2).symm)
    (fun n hn x hx => by
      have hx' : n • x ∈ Sg H X := by
        have := @NCW.Sub.set_inv (Nq H) _ (Fx H X) _ _ _ _ (cwF c H) (ncwF c H) (sgS c H) (QuotientGroup.mk ⟨n, hn⟩) ⟨x, Sg_sub hx⟩ hx
        exact this
      rw [hf x hx, hf _ hx', ← hv]
      refine congrArg v ?_
      have := congrArg Subtype.val (hg (QuotientGroup.mk ⟨n, hn⟩) ⟨x, Sg_sub hx⟩ hx hx')
      exact this)
    (fun J hJ => by
      obtain ⟨e, he'⟩ := he J hJ
      obtain ⟨e2, h4⟩ := ge_he hv hu hvu h1 J
      refine ⟨e.trans e2, fun x => ?_⟩
      rw [hf x.1 (Fx_sub_Sg hJ x.2)]
      exact (h4 (e x)).trans (congrArg v (he' x)))
  obtain ⟨e3, h5⟩ := F3
  obtain ⟨e4, h6⟩ := ge_he hu hv h1 hvu H
  let P : C(Fx H X, Fx H Y) := (e3.trans e4).toFun
  have hP : ∀ x, (P x : Y) = u (F x.1) := fun x => (h6 (e3 x)).trans (congrArg u (h5 x))
  have hPe : Eqv (Nq H) P := fun n x => by
    induction n using QuotientGroup.induction_on with
    | _ n =>
      refine Subtype.ext ?_
      rw [hP]
      change u (F (n.1 • x.1)) = n.1 • (P x : Y)
      rw [hP, F1 n.1 n.2 x.1 x.2, hu]
  have kF : ∀ (t : I) (x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), K (t, (g x : Fx H Y).1) ∈ Fx H Y := fun t x b hb => by rw [← hK, (g x : Fx H Y).2 b hb]
  let _ : CWComplex (univ : Set (Fx H X)) := cwF c H
  let q : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)) × I, Fx H Y) := ⟨fun p => ⟨K (p.2, (g p.1 : Fx H Y).1), kF p.2 p.1⟩, by fun_prop⟩
  obtain ⟨R, r1, r2, r3⟩ := nhep (ncwF c H) (sgS c H) (sgS_free c H) M (fun n hn => ⟨fun e => (dX n hn).false (upc c H e).1⟩) P hPe q.curry (fun n x hx hx' => by
      refine ContinuousMap.ext fun t => ?_
      induction n using QuotientGroup.induction_on with
      | _ n =>
        refine Subtype.ext ?_
        change K (t, (g ⟨_, hx'⟩ : Fx H Y).1) = n.1 • K (t, (g ⟨x, hx⟩ : Fx H Y).1)
        rw [← hK]
        refine congrArg (fun y => K (t, y)) ?_
        exact congrArg Subtype.val (hg (QuotientGroup.mk n) x hx hx'))
    (fun a => by
      refine Subtype.ext ?_
      change K (0, (g a : Fx H Y).1) = _
      rw [hP, K.apply_zero, F2 a.1.1 a.2, hf a.1.1 a.2]; rfl)
  obtain ⟨e, h7⟩ := he_congr (e3.trans e4) R r3.hom
  refine ⟨R, r1, fun x => (r2 x).trans (Subtype.ext ?_), e, h7⟩
  change K (1, (g x : Fx H Y).1) = _
  rw [K.apply_one]; rfl

end transfer

end Fr1G3

end

end PRed

section PMain


noncomputable section

namespace Fr1G3

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap AbstractSimplicialComplex

open scoped unitInterval ContinuousMap MonoidAlgebra

section red

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]

/-- the complex dimension of the fixed space `E^H` -/
abbrev dm (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E] [UA G E] (H : Subgroup G) : ℕ := Module.finrank ℂ (EH E H)

/-- `H` is the pointwise stabilizer of its fixed space: each larger subgroup has a smaller fixed space -/
def Closed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E] [UA G E] (H : Subgroup G) : Prop := ∀ J, H < J → dm E J < dm E H

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

/-- **The reduction, trace ideal form.** -/
theorem reduction (hJac : JacobinskiSFC.{0}) {b : ℕ} (hb : 1 ≤ b) {f : E → ℂ} [Iv G f] (hf : PolF (b + 1) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (c : NCW G X) (h0E : 0 < Module.finrank ℂ E) (R0 : RecD c (dm E) fun q => b ^ q)
    (O1 : ∀ H : Subgroup G, Closed E H → dm E H = 2 → Nontrivial (Nq H) → StOK X (Lv f) H)
    (O23 : ∀ H : Subgroup G, Closed E H → 3 ≤ dm E H → ∀ [Fintype (Nq H)],
      NoQuaternionFactor (Nq H) (KTw (1 : Nq H →* ℤˣ) (dm E H - 1) (Fx H X)) ∧ TraceHyp (Nq H) (KTw (1 : Nq H →* ℤˣ) (dm E H - 1) (Fx H X))) :
    GEquiv G X (Lv f) := by
  classical
  have := Fintype.ofFinite G
  let δ : Subgroup G → ℕ := dm E
  have eH : ∀ {H J : Subgroup G}, H ≤ J → EH E J ≤ EH E H := fun hJ x hx g hg => hx g (hJ hg)
  have mono : ∀ {H J : Subgroup G}, H ≤ J → δ J ≤ δ H := fun hJ => Submodule.finrank_mono (eH hJ)
  have h0B : 0 < δ ⊥ := by
    change 0 < Module.finrank ℂ (EH E (⊥ : Subgroup G))
    rw [show EH E (⊥ : Subgroup G) = ⊤ from eq_top_iff.2 fun v _ g hg => by rw [Subgroup.mem_bot.1 hg, one_smul], finrank_top]
    exact h0E
  obtain ⟨A, J0, ch⟩ := N3SIG.M.ex_chart (G := G) (E := E)
  obtain ⟨V, i1, i2, i3, K, i4, hK, E1⟩ := lv_model (G := G) hf.isF (by omega) nd ch
  let Y := Realization (ChC K)
  let c' : NCW G Y := rlN G K
  have E0 : GEquiv G (Lv f) Y := E1.trans (subdiv hK).symm
  obtain ⟨t, ht⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
  have hf' : PolF (t + 2) f := by rw [ht] at hf; exact hf
  have wY : ∀ H : Subgroup G, 0 < δ H → Nonempty (Fx H Y ≃ₕ Wdg (b ^ δ H) (δ H - 1)) := fun H h => by
    obtain ⟨e1⟩ := E0.fxe H
    obtain ⟨e2⟩ := lv_wed H hf' nd h
    rw [← ht] at e2
    exact ⟨e1.symm.trans e2⟩
  have eY : ∀ H : Subgroup G, δ H = 0 → Fx H Y = ∅ := fun H h => by
    obtain ⟨e1⟩ := E0.fxe H
    have h1 := lv_emp H hf.isF (by omega) h
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    exact (Set.eq_empty_iff_forall_notMem.1 h1) _ (e1.symm ⟨y, hy⟩).2
  have nY : Nonempty Y := (ne_of_wedge (wY ⊥ h0B)).map Subtype.val
  let M := Fintype.card V + δ ⊥ + 2
  have dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n) := fun n hn => ⟨fun e => by have := R0.dim ⊥ n e bot_le; change n < δ ⊥ at this; omega⟩
  have dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n) := fun n hn => rl_dim K (M := Fintype.card V) (fun s _ => Finset.card_le_univ s) n (by omega)
  have st : ∀ H : Subgroup G, StOK X Y H := fun H => by
    rcases Nat.eq_zero_or_pos (δ H) with h0 | h0
    · exact stage0 H (R0.emp h0) (eY H h0)
    by_cases hcl : ∀ J, H < J → δ J < δ H
    · by_cases h1 : δ H = 1
      · have fL : _root_.Finite (Lv (rs H f)) := lv_fin H hf' nd h1
        have tL : T2Space (Lv (rs H f)) := inferInstanceAs (T2Space {x // rs H f x = 1})
        have e2 : GEquiv (Nq H) (Fx H (Lv f)) (Lv (rs H f)) := GEq.of_homeo (lvH H) fun q x => by
          induction q using QuotientGroup.induction_on with
          | _ n => exact Subtype.ext (Subtype.ext rfl)
        exact low1 H R0 c' h1 hcl eY (wY H h0) ((GEq.fxN E0 H).symm.trans e2)
      by_cases h2 : δ H = 2
      · rcases subsingleton_or_nontrivial (Nq H) with hN | hN
        · exact low2t H R0 c' h2 hcl (wY H h0) hN
        · exact stok_transfer c c' H M dX E0 (O1 H hcl h2 hN)
      · have h3 : 3 ≤ δ H := by omega
        have ha' : δ H ≤ δ ⊥ := mono bot_le
        exact stage_x c c' H hJac M dX dY (δ H - 1) (b ^ δ H) (by omega) (by omega)
          (fun n hn e he => by have := R0.dim H n e he; change n < δ H at this; omega)
          (fun n hn e he => by have h4 := hcl _ he; have := R0.dim _ n e le_rfl; change n < δ _ at this; omega)
          (R0.wed H h0) (wY H h0) fun {_} => O23 H hcl h3
    · push Not at hcl
      obtain ⟨J, hJ, hd⟩ := hcl
      have hdJ : δ J = δ H := le_antisymm (mono hJ.le) hd
      have hE : EH E J = EH E H := Submodule.eq_of_le_of_finrank_eq (eH hJ.le) hdJ
      have hL : Fx H (Lv f) ⊆ Fx J (Lv f) := fun x hx => by
        have h1 : x.1 ∈ EH E J := by rw [hE]; exact fun g hg => congrArg Subtype.val (hx g hg)
        exact fun g hg => Subtype.ext (h1 g hg)
      exact stage_open' H R0 c' (wY H h0) hJ hdJ h0 (incl_eq E0 hJ.le hL)
  exact (gequiv_of_stages c c' M dX dY st).trans E0.symm

end red

end Fr1G3

end

end PMain

section PKlein


noncomputable section

namespace Fr1G3

open Finset

theorem kl_arith {n D A B a b e : ℕ} (h1 : D * e = n) (h2 : A * a = n) (h3 : B * b = n) (ha : 2 ≤ a) (hb : 2 ≤ b) (he : 2 ≤ e) (hD : 1 ≤ D) (h : D + A + B = n + 2) :
    D ∈ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ) ∨ (a = D ∧ A = 2) ∨ (b = D ∧ B = 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have l : ∀ {x y k : ℕ}, x * y = n → k ≤ y → k * x ≤ n := fun {x y k} h hk => by rw [← h, mul_comm]; exact Nat.mul_le_mul_left _ hk
  have a2 := l h2 ha; have b2 := l h3 hb; have e2 := l h1 he
  by_cases ea : a = 2
  · subst ea
    by_cases eb : b = 2
    · subst eb; omega
    by_cases ee : e = 2
    · subst ee; right; right
      have : B = 2 := by omega
      subst this; omega
    have b3 := l (k := 3) h3 (by omega); have e3 := l (k := 3) h1 (by omega)
    have b6 : b ≤ 5 := by by_contra h'; have := l (k := 6) h3 (by omega); omega
    have e6 : e ≤ 5 := by by_contra h'; have := l (k := 6) h1 (by omega); omega
    interval_cases b <;> interval_cases e <;> omega
  · have a3 := l (k := 3) h2 (by omega)
    by_cases eb : b = 2
    · subst eb
      by_cases ee : e = 2
      · subst ee; right; left
        have : A = 2 := by omega
        subst this; omega
      have e3 := l (k := 3) h1 (by omega)
      have b6 : a ≤ 5 := by by_contra h'; have := l (k := 6) h2 (by omega); omega
      have e6 : e ≤ 5 := by by_contra h'; have := l (k := 6) h1 (by omega); omega
      interval_cases a <;> interval_cases e <;> omega
    · have b3 := l (k := 3) h3 (by omega)
      by_cases ee : e = 2
      · subst ee
        have b6 : a ≤ 5 := by by_contra h'; have := l (k := 6) h2 (by omega); omega
        have e6 : b ≤ 5 := by by_contra h'; have := l (k := 6) h3 (by omega); omega
        interval_cases a <;> interval_cases b <;> omega
      · have e3 := l (k := 3) h1 (by omega); omega

section kl

variable {N P : Type} [Group N] [Fintype N] [DecidableEq N] [MulAction N P] [DecidableEq P]

/-- the number of the elements that are not 1 and fix `x` -/
def wt (N : Type) {P : Type} [Group N] [Fintype N] [DecidableEq N] [MulAction N P] [DecidableEq P] (x : P) : ℕ := (univ.filter fun g : N => g ≠ 1 ∧ g • x = x).card

/-- the orbit -/
def Ob (N : Type) {P : Type} [Group N] [Fintype N] [MulAction N P] [DecidableEq P] (x : P) : Finset P := univ.image fun g : N => g • x

theorem mem_Ob {x y : P} : y ∈ Ob N x ↔ y ∈ MulAction.orbit N x := by simp [Ob, MulAction.mem_orbit_iff]

theorem st_card (x : P) : Nat.card (MulAction.stabilizer N x) = wt N x + 1 := by
  have : (univ.filter fun g : N => g • x = x) = insert 1 (univ.filter fun g : N => g ≠ 1 ∧ g • x = x) := by
    ext g; by_cases h : g = 1 <;> simp [h]
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (univ.filter fun g : N => g • x = x) (by simp [MulAction.mem_stabilizer_iff]), this, card_insert_of_notMem (by simp)]
  rfl

theorem ob_card (x : P) : (Ob N x).card = Nat.card (MulAction.orbit N x) := by
  rw [show MulAction.orbit N x = (Ob N x : Set P) by ext; rw [mem_coe, mem_Ob]]
  simp

theorem ob_mul (x : P) : (Ob N x).card * (wt N x + 1) = Fintype.card N := by
  rw [ob_card, ← st_card, ← Nat.card_eq_fintype_card (α := N), ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup N x)

theorem wt_smul (g : N) (x : P) : wt N (g • x) = wt N x := by
  have h1 : Ob N (g • x) = Ob N x := by ext y; rw [mem_Ob, mem_Ob, MulAction.orbit_smul]
  have h2 := ob_mul (N := N) (g • x); have h3 := ob_mul (N := N) x
  rw [h1, ← h3] at h2
  have h4 : 0 < (Ob N x).card := card_pos.2 ⟨x, mem_Ob.2 (MulAction.mem_orbit_self x)⟩
  have := Nat.eq_of_mul_eq_mul_left h4 h2
  omega

theorem ob_sum (x : P) : ∑ y ∈ Ob N x, wt N y + (Ob N x).card = Fintype.card N := by
  have h : ∀ y ∈ Ob N x, wt N y = wt N x := fun y hy => by
    obtain ⟨g, -, rfl⟩ := mem_image.1 hy
    exact wt_smul g x
  rw [← ob_mul x, sum_congr rfl h, sum_const, smul_eq_mul, mul_add, mul_one]

theorem ob_half {x : P} (h : 1 ≤ wt N x) : 2 * (Ob N x).card ≤ Fintype.card N := by
  rw [← ob_mul x, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

/-- **The orbit count of Klein** for a finite group whose elements `≠ 1` have two fixed points each: a nonempty invariant set `Z` of exceptional points and two more exceptional orbits, of `a` and `b`. -/
theorem klein (h2 : ∀ g : N, g ≠ 1 → ∃ p q : P, p ≠ q ∧ ∀ x, g • x = x ↔ x = p ∨ x = q) (Z : Finset P) (hZ : ∀ (g : N), ∀ x ∈ Z, g • x ∈ Z) (hZs : ∀ x ∈ Z, 1 ≤ wt N x) (hZ0 : Z.Nonempty)
    {a b : P} (ha : 1 ≤ wt N a) (hb : 1 ≤ wt N b) (haZ : a ∉ Z) (hbZ : b ∉ Z) (hab : b ∉ Ob N a) :
    Z.card ∈ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ) ∨ (wt N a + 1 = Z.card ∧ (Ob N a).card = 2) ∨ (wt N b + 1 = Z.card ∧ (Ob N b).card = 2) := by
  classical
  have : Nonempty P := ⟨a⟩
  choose! p q hpq hF using h2
  let Ex : Finset P := (univ.filter fun g : N => g ≠ 1).biUnion fun g => {p g, q g}
  have hEx : ∀ x : P, x ∈ Ex ↔ 1 ≤ wt N x := fun x => by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, wt, card_pos]
    simp only [Ex, mem_biUnion, mem_filter, mem_univ, true_and, Finset.Nonempty, mem_insert, mem_singleton]
    exact exists_congr fun g => and_congr_right fun h => (hF g h x).symm
  have hs : ∑ x ∈ Ex, wt N x + 2 = 2 * Fintype.card N := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ.filter fun g : N => g ≠ 1) (t := Ex) (r := fun g x => g • x = x)
    have h3 : ∀ x : P, ((univ.filter fun g : N => g ≠ 1).bipartiteBelow (fun g x => g • x = x) x).card = wt N x := fun x => by
      unfold bipartiteBelow wt; rw [filter_filter]
    have h4 : ∀ g ∈ (univ.filter fun g : N => g ≠ 1), (Ex.bipartiteAbove (fun g x => g • x = x) g).card = 2 := fun g hg => by
      have hg1 := (mem_filter.1 hg).2
      rw [← card_pair (hpq g hg1)]
      congr 1
      ext x
      simp only [bipartiteAbove, mem_filter, hF g hg1, mem_insert, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.2 ⟨g, hg, by simpa using h⟩, h⟩⟩
    rw [sum_congr rfl h4, sum_const, smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ] at h1
    have h6 : (Fintype.card N - 1) * 2 = ∑ x ∈ Ex, wt N x := h1.trans (sum_congr rfl fun x _ => show _ = wt N x by unfold wt; congr 1; ext g; simp [bipartiteBelow])
    have := Fintype.card_pos (α := N)
    omega
  have sub : ∀ x : P, 1 ≤ wt N x → Ob N x ⊆ Ex := fun x hx y hy => by
    obtain ⟨g, -, rfl⟩ := mem_image.1 hy
    exact (hEx _).2 (by rw [wt_smul]; exact hx)
  have dj : ∀ x y : P, y ∉ Ob N x → Disjoint (Ob N x) (Ob N y) := fun x y h => disjoint_left.2 fun z h1 h3 => h (by
    rw [mem_Ob] at h1 h3 ⊢
    rw [← MulAction.orbit_eq_iff.2 h1]
    exact MulAction.mem_orbit_symm.1 h3)
  have zO : ∀ x ∈ Z, Ob N x ⊆ Z := fun x hx y hy => by obtain ⟨g, -, rfl⟩ := mem_image.1 hy; exact hZ g x hx
  have nO : ∀ x ∉ Z, ∀ z ∈ Z, z ∉ Ob N x := fun x hx z hz h => hx (zO z hz (mem_Ob.2 (MulAction.mem_orbit_symm.1 (mem_Ob.1 h))))
  obtain ⟨z, hz⟩ := hZ0
  have d1 := dj a b hab
  have d2 := dj a z (nO a haZ z hz)
  have d3 := dj b z (nO b hbZ z hz)
  have d4 : Disjoint (Ob N a ∪ Ob N b) (Ob N z) := disjoint_union_left.2 ⟨d2, d3⟩
  have s1 := ob_sum (N := N) a; have s2 := ob_sum (N := N) b; have s3 := ob_sum (N := N) z
  have k1 := ob_half ha; have k2 := ob_half hb; have k3 := ob_half (hZs z hz)
  have hT : (Ob N a ∪ Ob N b) ∪ Ob N z ⊆ Ex := union_subset (union_subset (sub a ha) (sub b hb)) (sub z (hZs z hz))
  have sT : ∑ x ∈ (Ob N a ∪ Ob N b) ∪ Ob N z, wt N x = ∑ x ∈ Ob N a, wt N x + ∑ x ∈ Ob N b, wt N x + ∑ x ∈ Ob N z, wt N x := by
    rw [sum_union d4, sum_union d1]
  have all : ∀ x ∈ Ex, x ∈ (Ob N a ∪ Ob N b) ∪ Ob N z := fun x hx => by
    by_contra h
    simp only [mem_union, not_or] at h
    have hx1 := (hEx x).1 hx
    have d5 : Disjoint ((Ob N a ∪ Ob N b) ∪ Ob N z) (Ob N x) := disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dj a x h.1.1, dj b x h.1.2⟩, dj z x h.2⟩
    have := sum_le_sum_of_subset (f := wt N) (union_subset hT (sub x hx1))
    rw [sum_union d5, sT] at this
    have s4 := ob_sum (N := N) x; have k4 := ob_half hx1
    omega
  have eT := Finset.Subset.antisymm hT all
  rw [← eT, sT] at hs
  have eZ : Z = Ob N z := Finset.Subset.antisymm (fun x hx => by
    have h1 := all x ((hEx x).2 (hZs x hx))
    simp only [mem_union] at h1
    exact h1.resolve_left fun h => h.elim (nO a haZ x hx) (nO b hbZ x hx)) (zO z hz)
  have o1 := ob_mul (N := N) a; have o2 := ob_mul (N := N) b; have o3 := ob_mul (N := N) z
  have hz1 := hZs z hz
  rw [eZ]
  exact kl_arith o3 o1 o2 (by omega) (by omega) (by omega) (card_pos.2 ⟨z, mem_Ob.2 (MulAction.mem_orbit_self z)⟩) (by omega)

end kl

end Fr1G3

end

end PKlein

section PZeros


noncomputable section

namespace Fr1G3

open N3RATL Polynomial

open scoped LinearAlgebra.Projectivization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- a second vector of a basis of a plane -/
theorem snd_vec (h2 : Module.finrank ℂ E = 2) {e : E} (he : e ≠ 0) : ∃ e' : E, LinearIndependent ℂ ![e, e'] ∧ ∀ x : E, ∃ s t : ℂ, x = s • e + t • e' := by
  have h1 : (Submodule.span ℂ {e}) ≠ ⊤ := fun h => by
    have := finrank_span_singleton (K := ℂ) he
    rw [h, finrank_top] at this; omega
  obtain ⟨e', -, h'⟩ := SetLike.exists_of_lt h1.lt_top
  have li : LinearIndependent ℂ ![e, e'] := by
    rw [LinearIndependent.pair_iff' he]
    exact fun a h => h' (Submodule.mem_span_singleton.2 ⟨a, h⟩)
  refine ⟨e', li, fun x => ?_⟩
  have := li.span_eq_top_of_card_eq_finrank' (by simp [h2])
  have hx : x ∈ Submodule.span ℂ (Set.range ![e, e']) := this ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at hx
  obtain ⟨s, t, h⟩ := hx
  exact ⟨s, t, h.symm⟩

theorem line_ne {e e' : E} (li : LinearIndependent ℂ ![e, e']) (t : ℂ) : t • e + e' ≠ 0 := fun h => by
  have := (LinearIndependent.pair_iff.1 li t 1 (by rw [one_smul]; exact h)).2
  exact one_ne_zero this

/-- **The zeros of a binary form with only 0 critical**: `D` points of the projective line. -/
theorem zeros (h2 : Module.finrank ℂ E = 2) {D : ℕ} {f : E → ℂ} (hf : PolF D f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) {e : E} (he : e ≠ 0) (hfe : f e ≠ 0) :
    ∃ Z : Finset (ℙ ℂ E), Z.card = D ∧ ∀ v (hv : v ≠ 0), Projectivization.mk ℂ v hv ∈ Z ↔ f v = 0 := by
  classical
  obtain ⟨e', li, sp⟩ := snd_vec h2 he
  have hF := hf.isF
  obtain ⟨p, hp, h⟩ := hf
  let P : ℂ[X] := MvPolynomial.aeval (fun i => C (crd E e i) * X + C (crd E e' i)) p
  let Q : ℂ[X] := MvPolynomial.aeval (fun i => C (crd E e' i) * X + C (crd E e i)) p
  have ev : ∀ (a b : E) (t : ℂ), (MvPolynomial.aeval (fun i => C (crd E a i) * X + C (crd E b i)) p : ℂ[X]).eval t = f (t • a + b) := fun a b t => by
    rw [h, ← Polynomial.coe_evalRingHom, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    rw [MvPolynomial.aeval_def]
    congr 1
    · exact RingHom.ext fun z => (eval_C : eval t (C z) = z)
    · funext i
      change eval t (C (crd E a i) * X + C (crd E b i)) = crd E (t • a + b) i
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C, map_add, map_smul]
      exact congrArg (· + _) (mul_comm _ _)
  have hP : ∀ t, P.eval t = f (t • e + e') := ev e e'
  have hQ : ∀ t, Q.eval t = f (t • e' + e) := ev e' e
  have dP : P.natDegree ≤ D := by
    have := MvPolynomial.aeval_natDegree_le p hp.totalDegree_le (fun i => C (crd E e i) * X + C (crd E e' i)) (n := 1) (fun i => natDegree_linear_le)
    rwa [mul_one] at this
  have eQ : reflect D P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {0}ᶜ) (fun s hs => ?_) (Set.finite_singleton 0).infinite_compl)
    have hs : s ≠ 0 := hs
    have : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
    have h1 := eval₂_reflect_mul_pow (RingHom.id ℂ) s⁻¹ D P dP
    rw [invOf_eq_inv, inv_inv] at h1
    change (reflect D P).eval s = Q.eval s
    rw [hQ, show s • e' + e = s • (s⁻¹ • e + e') by rw [smul_add, smul_smul, mul_inv_cancel₀ hs, one_smul, add_comm], hF.hom, ← hP]
    change eval s (reflect D P) * _ = eval s⁻¹ P at h1
    rw [← h1, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, mul_one]
  have cD : P.coeff D ≠ 0 := by
    have : (reflect D P).coeff 0 = P.coeff D := by rw [coeff_reflect, revAt_le (Nat.zero_le D), Nat.sub_zero]
    rw [← this, eQ, coeff_zero_eq_eval_zero, hQ, zero_smul, zero_add]; exact hfe
  have hP0 : P ≠ 0 := fun h => cD (by rw [h, coeff_zero])
  have nD : P.natDegree = D := le_antisymm dP (le_natDegree_of_ne_zero cD)
  have ndp : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [count_roots]
    by_contra hlt
    obtain ⟨r1, r2⟩ := (one_lt_rootMultiplicity_iff_isRoot hP0).1 (not_le.1 hlt)
    have r1 : f (t • e + e') = 0 := by rw [← hP]; exact r1
    set v := t • e + e' with hv
    have hd := (hF.cd.differentiable one_ne_zero v).hasFDerivAt
    have a1 : fderiv ℂ f v e = 0 := by
      have b1 : HasDerivAt (fun s : ℂ => s • e + e') e t := by simpa using ((hasDerivAt_id t).smul_const e).add_const e'
      have b2 := HasFDerivAt.comp_hasDerivAt t (by rw [← hv]; exact hd) b1
      have b3 : HasDerivAt (fun s => P.eval s) (P.derivative.eval t) t := P.hasDerivAt t
      have b4 : (f ∘ fun s : ℂ => s • e + e') = fun s => P.eval s := funext fun s => (hP s).symm
      rw [b4] at b2
      rw [b2.unique b3]; exact r2
    have a2 : fderiv ℂ f v v = 0 := by
      have b1 : HasDerivAt (fun s : ℂ => s • v) v 1 := by simpa using (hasDerivAt_id (1 : ℂ)).smul_const v
      have b2 := HasFDerivAt.comp_hasDerivAt (1 : ℂ) (by rw [one_smul]; exact hd) b1
      have b4 : (f ∘ fun s : ℂ => s • v) = fun _ => 0 := funext fun s => by change f (s • v) = 0; rw [hF.hom, r1, mul_zero]
      rw [b4] at b2
      exact b2.unique (hasDerivAt_const _ _)
    refine nd v (line_ne li t) (ContinuousLinearMap.ext fun x => ?_)
    obtain ⟨a, b, rfl⟩ := sp x
    have : a • e + b • e' = (a - b * t) • e + b • v := by rw [hv, smul_add, smul_smul, sub_smul]; abel
    rw [this, map_add, map_smul, map_smul, a1, a2, smul_zero, smul_zero, add_zero]; rfl
  refine ⟨P.roots.toFinset.image fun t => Projectivization.mk ℂ (t • e + e') (line_ne li t), ?_, fun v hv => ?_⟩
  · rw [Finset.card_image_of_injective, Multiset.toFinset_card_of_nodup ndp, ← nD]
    · exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    · intro t t' htt
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 htt
      have h3 : (a * t' - t) • e + (a - 1) • e' = 0 := by
        rw [sub_smul, sub_smul, mul_smul, one_smul]
        have : a • t' • e + a • e' = t • e + e' := by rw [← smul_add]; exact ha
        rw [show a • t' • e - t • e + (a • e' - e') = (a • t' • e + a • e') - (t • e + e') by abel, this, sub_self]
      obtain ⟨h4, h5⟩ := LinearIndependent.pair_iff.1 li _ _ h3
      rw [sub_eq_zero.1 h5, one_mul] at h4
      exact (sub_eq_zero.1 h4).symm
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, htt⟩
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 htt.symm
      have h3 : P.eval t = 0 := (mem_roots hP0).1 (Multiset.mem_toFinset.1 ht)
      rw [← ha, hF.hom, ← hP, h3, mul_zero]
    · intro hz
      obtain ⟨a, b, rfl⟩ := sp v
      have hD : D ≠ 0 := fun h0 => by
        apply nd e he
        have : f = fun _ => f 0 := funext fun x => by have := hF.hom 0 x; rw [zero_smul, h0, pow_zero, one_mul] at this; exact this.symm
        rw [this]; simp
      have hb : b ≠ 0 := fun hb => by
        rw [hb, zero_smul, add_zero, hF.hom] at hz
        have ha : a ≠ 0 := fun ha => hv (by rw [ha, hb, zero_smul, zero_smul, add_zero])
        exact (mul_ne_zero (pow_ne_zero _ ha) hfe) hz
      have e1 : a • e + b • e' = b • ((b⁻¹ * a) • e + e') := by rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      refine ⟨b⁻¹ * a, Multiset.mem_toFinset.2 ((mem_roots hP0).2 ?_), ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨b, e1.symm⟩).symm⟩
      rw [e1, hF.hom] at hz
      change P.eval _ = 0
      rw [hP]
      exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hb)

end Fr1G3

end

end PZeros

section PPlane


noncomputable section

namespace Fr1G3

open N3RATL

open scoped LinearAlgebra.Projectivization

section un

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : Type} [Group N] [DistribMulAction N E] [UA N E]

instance : SMulCommClass N ℂ E := ⟨fun g c x => UA.comm g c x⟩

/-- the element as a linear isometry -/
def lis (g : N) : E →ₗᵢ[ℂ] E where
  toFun x := g • x
  map_add' x y := smul_add g x y
  map_smul' c x := UA.comm g c x
  norm_map' x := UA.nrm g x

/-- `g` acts as a scalar -/
def Sca (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : Type} [Group N] [DistribMulAction N E] (g : N) : Prop := ∃ c : ℂ, ∀ y : E, g • y = c • y

/-- the two eigenlines of an element of the plane that is not a scalar -/
theorem two_lines (h2 : Module.finrank ℂ E = 2) (g : N) (hg : ¬ Sca E g) : ∃ p q : ℙ ℂ E, p ≠ q ∧ ∀ x, g • x = x ↔ x = p ∨ x = q := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (lis (E := E) g).toLinearMap
  obtain ⟨e, he, he0⟩ := ha.exists_hasEigenvector
  have he : g • e = a • e := Module.End.mem_eigenspace_iff.1 he
  have a0 : a ≠ 0 := fun h => he0 (by have := UA.nrm (E := E) g e; rw [he, h, zero_smul, norm_zero] at this; exact norm_eq_zero.1 this.symm)
  have h1 : Module.finrank ℂ (ℂ ∙ e)ᗮ = 1 := by
    have h3 := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℂ) (ℂ ∙ e)
    rw [finrank_span_singleton he0] at h3; omega
  obtain ⟨⟨d, hd⟩, hd0, hsp⟩ := finrank_eq_one_iff'.1 h1
  have hd0 : d ≠ 0 := fun h => hd0 (Subtype.ext h)
  have ho : inner ℂ e d = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hd
  have hgd : g • d ∈ (ℂ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h3 := (lis (E := E) g).inner_map_map e d
    change inner ℂ (g • e) (g • d) = _ at h3
    rw [he, inner_smul_left, ho] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by simpa using a0)
  obtain ⟨b, hb⟩ := hsp ⟨_, hgd⟩
  have hb : g • d = b • d := (congrArg Subtype.val hb).symm
  have li : LinearIndependent ℂ ![e, d] := by
    rw [LinearIndependent.pair_iff' he0]
    intro c hc
    rw [← hc, inner_smul_right] at ho
    rcases mul_eq_zero.1 ho with h | h
    · rw [h, zero_smul] at hc; exact hd0 hc.symm
    · exact he0 (inner_self_eq_zero.1 h)
  have sp : ∀ x : E, ∃ s t : ℂ, x = s • e + t • d := fun x => by
    have := li.span_eq_top_of_card_eq_finrank' (by simp [h2])
    have hx : x ∈ Submodule.span ℂ (Set.range ![e, d]) := this ▸ Submodule.mem_top
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at hx
    obtain ⟨s, t, h⟩ := hx
    exact ⟨s, t, h.symm⟩
  have hab : a ≠ b := fun h => hg ⟨a, fun y => by obtain ⟨s, t, rfl⟩ := sp y; rw [smul_add, UA.comm, UA.comm, he, hb, ← h, smul_add, smul_comm s, smul_comm t]⟩
  refine ⟨Projectivization.mk ℂ e he0, Projectivization.mk ℂ d hd0, fun h => ?_, fun x => ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h.symm
    exact (LinearIndependent.pair_iff' he0).1 li c hc
  · induction x using Projectivization.ind with
    | _ v hv =>
      rw [Projectivization.smul_mk]
      constructor
      · intro h
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
        obtain ⟨s, t, rfl⟩ := sp v
        rw [smul_add g, UA.comm g s, UA.comm g t, he, hb] at hc
        have h3 : (c * s - s * a) • e + (c * t - t * b) • d = 0 := by
          rw [sub_smul, sub_smul, mul_smul, mul_smul, mul_smul, mul_smul]
          rw [show c • s • e - s • a • e + (c • t • d - t • b • d) = c • (s • e + t • d) - (s • a • e + t • b • d) by rw [smul_add]; abel, hc, sub_self]
        obtain ⟨h4, h5⟩ := LinearIndependent.pair_iff.1 li _ _ h3
        by_cases hs : s = 0
        · right; exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨t, by rw [hs, zero_smul, zero_add]⟩
        · left
          have hc1 : c = a := mul_right_cancel₀ hs (by rw [sub_eq_zero.1 h4, mul_comm])
          have ht : t = 0 := by
            by_contra ht
            exact hab (hc1.symm.trans (mul_right_cancel₀ ht (by rw [sub_eq_zero.1 h5, mul_comm])))
          exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨s, by rw [ht, zero_smul, add_zero]⟩
      · rintro (h | h)
        all_goals
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
          refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ?_
          rw [← hc, UA.comm]
        · exact ⟨a, by rw [he, smul_comm]⟩
        · exact ⟨b, by rw [hb, smul_comm]⟩

theorem fix_iff (g : N) {v : E} (hv : v ≠ 0) : g • Projectivization.mk ℂ v hv = Projectivization.mk ℂ v hv ↔ ∃ c : ℂ, g • v = c • v := by
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  exact exists_congr fun c => eq_comm

end un

end Fr1G3

end

end PPlane

section PComm


noncomputable section

namespace Fr1G3

open N3RATL

open scoped LinearAlgebra.Projectivization

section un

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : Type} [Group N] [Finite N] [DistribMulAction N E] [UA N E]

/-- the permutation of the lines -/
abbrev pm (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : Type} [Group N] [DistribMulAction N E] [UA N E] : N →* Equiv.Perm (ℙ ℂ E) := MulAction.toPermHom N (ℙ ℂ E)

theorem pm_sca {g : N} (h : Sca E g) : pm E g = 1 := by
  obtain ⟨c, hc⟩ := h
  refine Equiv.ext fun x => ?_
  induction x using Projectivization.ind with
  | _ v hv => exact (fix_iff g hv).2 ⟨c, hc v⟩

/-- the step (2), (3) of the proof of the row O1PLANES: an orbit of two lines whose stabilizer in the image in `PGL(E)` has `D` elements gives a commutator with an eigenvalue of order `D` -/
theorem fin_step (hsc : ∀ g : N, pm E g = 1 → Sca E g) {D : ℕ} (hD : 0 < D) {x : E} (hx : x ≠ 0)
    (hO : Nat.card (MulAction.orbit N (Projectivization.mk ℂ x hx)) = 2) (hS : Nat.card (MulAction.stabilizer (pm E (N := N)).range (Projectivization.mk ℂ x hx)) = D)
    (h2 : Module.finrank ℂ E = 2) : ∃ u v : N, ∃ w : E, w ≠ 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r D ∧ (u * v * u⁻¹ * v⁻¹) • w = r • w := by
  classical
  set a := Projectivization.mk ℂ x hx with ha
  obtain ⟨p, q, hpq, huniv⟩ := Nat.card_eq_two_iff.1 hO
  have two : ∀ y ∈ MulAction.orbit N a, ∀ z ∈ MulAction.orbit N a, y ≠ a → z ≠ a → y = z := fun y hy z hz h1 h3 => by
    have k : ∀ w : MulAction.orbit N a, w = p ∨ w = q := fun w => by have : w ∈ ({p, q} : Set _) := huniv ▸ Set.mem_univ w; simpa using this
    have ka := k ⟨a, MulAction.mem_orbit_self a⟩; have ky := k ⟨y, hy⟩; have kz := k ⟨z, hz⟩
    have n1 : (⟨y, hy⟩ : MulAction.orbit N a) ≠ ⟨a, MulAction.mem_orbit_self a⟩ := fun h => h1 (congrArg Subtype.val h)
    have n2 : (⟨z, hz⟩ : MulAction.orbit N a) ≠ ⟨a, MulAction.mem_orbit_self a⟩ := fun h => h3 (congrArg Subtype.val h)
    have : (⟨y, hy⟩ : MulAction.orbit N a) = ⟨z, hz⟩ := by
      rcases ka with ka | ka <;> rcases ky with ky | ky <;> rcases kz with kz | kz <;> simp_all
    exact congrArg Subtype.val this
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ MulAction.orbit N a, b ≠ a := by
    by_contra h
    push Not at h
    exact hpq (Subtype.ext ((h p.1 p.2).trans (h q.1 q.2).symm))
  obtain ⟨τ, hτ⟩ := hb
  have hτ : τ • a = b := hτ
  have hx' : τ • x ≠ 0 := (smul_ne_zero_iff_ne τ).2 hx
  have hb' : b = Projectivization.mk ℂ (τ • x) hx' := by rw [← hτ, ha, Projectivization.smul_mk]
  have li : LinearIndependent ℂ ![x, τ • x] := by
    rw [LinearIndependent.pair_iff' hx]
    exact fun c hc => hba (by rw [hb', ha]; exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, hc⟩)
  have sp : ∀ y : E, ∃ s t : ℂ, y = s • x + t • τ • x := fun y => by
    have := li.span_eq_top_of_card_eq_finrank' (by simp [h2])
    have hy : y ∈ Submodule.span ℂ (Set.range ![x, τ • x]) := this ▸ Submodule.mem_top
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at hy
    obtain ⟨s, t, h⟩ := hy
    exact ⟨s, t, h.symm⟩
  have nz : ∀ (g : N) (y : E) (c : ℂ), y ≠ 0 → g • y = c • y → c ≠ 0 := fun g y c hy h h0 => (smul_ne_zero_iff_ne g).2 hy (by rw [h, h0, zero_smul])
  have eg : ∀ g : N, g • a = a → ∃ α β : ℂ, g • x = α • x ∧ g • τ • x = β • τ • x := fun g hg => by
    obtain ⟨α, h1⟩ := (fix_iff g hx).1 hg
    have h3 : g • b = b := two _ ⟨g * τ, by change (g * τ) • a = _; rw [mul_smul, hτ]⟩ _ ⟨τ, hτ⟩ (fun h => hba (by rw [← hg] at h; exact smul_left_cancel g h)) hba
    rw [hb'] at h3
    obtain ⟨β, h4⟩ := (fix_iff g hx').1 h3
    exact ⟨α, β, h1, h4⟩
  let St := MulAction.stabilizer (pm E (N := N)).range a
  have lift : ∀ s : St, ∃ g : N, pm E g = s.1.1 ∧ ∃ α β : ℂ, g • x = α • x ∧ g • τ • x = β • τ • x := fun s => by
    obtain ⟨g, hg⟩ := s.1.2
    refine ⟨g, hg, eg g ?_⟩
    have h1 : s.1.1 a = a := s.2
    rw [← hg] at h1; exact h1
  choose G hG al be hal hbe using lift
  have a0 : ∀ s, al s ≠ 0 := fun s => nz _ _ _ hx (hal s)
  have b0 : ∀ s, be s ≠ 0 := fun s => nz _ _ _ hx' (hbe s)
  have rat : ∀ (g g' : N) (α β α' β' : ℂ), pm E g = pm E g' → g • x = α • x → g • τ • x = β • τ • x → g' • x = α' • x → g' • τ • x = β' • τ • x → β ≠ 0 → β' ≠ 0 → α / β = α' / β' :=
    fun g g' α β α' β' hp h1 h3 h4 h5 hb1 hb2 => by
      obtain ⟨c, hc⟩ := hsc (g⁻¹ * g') (by rw [map_mul, map_inv, hp, inv_mul_cancel])
      have e : ∀ (y : E) (γ γ' : ℂ), y ≠ 0 → g • y = γ • y → g' • y = γ' • y → γ' = c * γ := fun y γ γ' hy k1 k2 => by
        have k3 : g' • y = g • (g⁻¹ * g') • y := by rw [smul_smul, mul_inv_cancel_left]
        rw [hc, UA.comm, k1, k2, smul_smul] at k3
        exact smul_left_injective ℂ hy k3
      rw [e x α α' hx h1 h4, e _ β β' hx' h3 h5]
      have c0 : c ≠ 0 := fun h => hb2 (by rw [e _ β β' hx' h3 h5, h, zero_mul])
      rw [mul_div_mul_left _ _ c0]
  let ψ : St →* ℂ := {
    toFun := fun s => al s / be s
    map_one' := by
      have := rat (G 1) 1 (al 1) (be 1) 1 1 (by rw [hG, map_one]; rfl) (hal 1) (hbe 1) (by rw [one_smul, one_smul]) (by rw [one_smul, one_smul]) (b0 1) one_ne_zero
      rw [this, div_one]
    map_mul' := fun s s' => by
      have := rat (G (s * s')) (G s * G s') (al (s * s')) (be (s * s')) (al s * al s') (be s * be s') (by rw [hG, map_mul, hG, hG]; rfl) (hal _) (hbe _)
        (by rw [mul_smul, hal, UA.comm, hal, smul_smul, mul_comm]) (by rw [mul_smul, hbe, UA.comm, hbe, smul_smul, mul_comm]) (b0 _) (mul_ne_zero (b0 _) (b0 _))
      rw [this, mul_div_mul_comm] }
  have hψ : Function.Injective ψ := fun s s' h => by
    have h : al s / be s = al s' / be s' := h
    rw [div_eq_div_iff (b0 _) (b0 _)] at h
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hG, ← hG]
    refine Equiv.ext fun y => ?_
    induction y using Projectivization.ind with
    | _ v hv =>
      change G s • Projectivization.mk ℂ v hv = G s' • Projectivization.mk ℂ v hv
      rw [Projectivization.smul_mk, Projectivization.smul_mk]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨be s / be s', ?_⟩
      obtain ⟨m, n, rfl⟩ := sp v
      have e1 : be s / be s' * al s' = al s := by rw [div_mul_eq_mul_div, div_eq_iff (b0 _), h, mul_comm]
      have e2 : be s / be s' * be s' = be s := div_mul_cancel₀ _ (b0 _)
      rw [smul_add (G s), smul_add (G s'), UA.comm (G s), UA.comm (G s), UA.comm (G s'), UA.comm (G s'), hal, hbe, hal, hbe, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2
      · rw [← e1]; ring
      · conv_rhs => rw [← e2]
        ring
  have fR : Finite (pm E (N := N)).range := Finite.of_surjective _ (pm E (N := N)).rangeRestrict_surjective
  have fN : Finite St := inferInstance
  have cy : IsCyclic St := isCyclic_of_injective_ringHom ψ hψ
  obtain ⟨s, hs⟩ := cy.exists_ofOrder_eq_natCard
  have hr : IsPrimitiveRoot (al s / be s) D := by
    have h1 : orderOf (ψ s) = D := by rw [orderOf_injective ψ hψ, hs]; exact hS
    rw [← h1]; exact IsPrimitiveRoot.orderOf _
  refine ⟨G s, τ, τ • x, hx', _, hr.inv, ?_⟩
  have h5 : (G s)⁻¹ • x = (al s)⁻¹ • x := by
    rw [inv_smul_eq_iff, UA.comm, hal, smul_smul, inv_mul_cancel₀ (a0 s), one_smul]
  rw [mul_smul, inv_smul_smul, mul_smul, h5, mul_smul, UA.comm, UA.comm, hbe, smul_smul, inv_div, div_eq_mul_inv, mul_comm]

/-- **(O1) or a commutator with an eigenvalue of order `D`.** -/
theorem comm_or (h2 : Module.finrank ℂ E = 2) {D : ℕ} (hD : 3 ≤ D) (hL : D ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ)) {f : E → ℂ} [Iv N f] (hf : PolF D f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (nf : ∀ x : E, x ≠ 0 → f x = 0 → ∃ g : N, (∃ c : ℂ, g • x = c • x) ∧ ¬ Sca E g) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (fx : f x ≠ 0) (fy : f y ≠ 0)
    (sx : ∃ g : N, (∃ c : ℂ, g • x = c • x) ∧ ¬ Sca E g) (sy : ∃ g : N, (∃ c : ℂ, g • y = c • y) ∧ ¬ Sca E g) (hxy : ¬ ∃ g : N, ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y) :
    ∃ u v : N, ∃ w : E, w ≠ 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r D ∧ (u * v * u⁻¹ * v⁻¹) • w = r • w := by
  classical
  obtain ⟨Z, hZc, hZ⟩ := zeros h2 hf nd hx fx
  have hsc : ∀ g : N, pm E g = 1 → Sca E g := fun g hg => by
    by_contra h
    obtain ⟨p, q, -, h3⟩ := two_lines h2 g h
    have : Z ⊆ {p, q} := fun z _ => by
      have h4 : g • z = z := congrArg (fun e : Equiv.Perm (ℙ ℂ E) => e z) hg
      simpa using (h3 z).1 h4
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  let Nb := (pm E (N := N)).range
  have fR : Finite Nb := Finite.of_surjective _ (pm E (N := N)).rangeRestrict_surjective
  have : Fintype Nb := Fintype.ofFinite _
  have wtp : ∀ (v : E) (hv : v ≠ 0), (∃ g : N, (∃ c : ℂ, g • v = c • v) ∧ ¬ Sca E g) → 1 ≤ wt Nb (Projectivization.mk ℂ v hv) := fun v hv ⟨g, h3, h4⟩ => by
    refine Finset.card_pos.2 ⟨⟨pm E g, g, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h4 (hsc g (congrArg Subtype.val h)), ?_⟩⟩
    exact (fix_iff g hv).2 h3
  have orb : ∀ z : ℙ ℂ E, MulAction.orbit Nb z = MulAction.orbit N z := fun z => by
    ext t
    constructor
    · rintro ⟨⟨_, g, rfl⟩, h⟩; exact ⟨g, h⟩
    · rintro ⟨g, h⟩; exact ⟨⟨_, g, rfl⟩, h⟩
  have key := klein (N := Nb) (P := ℙ ℂ E) (fun g hg => by
      obtain ⟨⟨_, g, rfl⟩, rfl⟩ : ∃ g' : Nb, g' = g := ⟨g, rfl⟩
      exact two_lines h2 g fun h => hg (Subtype.ext (pm_sca h))) Z (fun g z hz => by
      obtain ⟨_, g, rfl⟩ := g
      induction z using Projectivization.ind with
      | _ v hv =>
        change g • Projectivization.mk ℂ v hv ∈ Z
        rw [Projectivization.smul_mk, hZ, iv_eq f g v]
        exact (hZ v hv).1 hz) (fun z hz => by
      induction z using Projectivization.ind with
      | _ v hv => exact wtp v hv (nf v hv ((hZ v hv).1 hz))) (Finset.card_pos.1 (by omega)) (wtp x hx sx) (wtp y hy sy) (fun h => fx ((hZ x hx).1 h)) (fun h => fy ((hZ y hy).1 h)) (fun h => by
      rw [mem_Ob, orb] at h
      obtain ⟨g, hg⟩ := h
      have hg : g • Projectivization.mk ℂ x hx = Projectivization.mk ℂ y hy := hg
      rw [Projectivization.smul_mk] at hg
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 hg
      exact hxy ⟨g, c, c.ne_zero, hc.symm⟩)
  rw [hZc] at key
  have fin : ∀ (v : E) (hv : v ≠ 0), wt Nb (Projectivization.mk ℂ v hv) + 1 = D ∧ (Ob Nb (Projectivization.mk ℂ v hv)).card = 2 → ∃ u v : N, ∃ w : E, w ≠ 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r D ∧ (u * v * u⁻¹ * v⁻¹) • w = r • w :=
    fun v hv h => fin_step hsc (by omega) hv (by rw [← orb, ← ob_card]; exact h.2) (by rw [← h.1]; exact st_card _) h2
  exact (key.resolve_left hL).elim (fin x hx) (fin y hy)

end un

end Fr1G3

end

end PComm

section POrb


noncomputable section

namespace Fr1G3

open F1 F16 ROTCM Topology Set N3REC

open scoped ContinuousMap

section orb

variable {G V U : Type} [Group G] [Fintype V] [DecidableEq V] [MulAction G V] {K : Finset (Finset V)} [GInv G K]
  [LinearOrder U] (ι : V ↪ U) {Y : Finset (Finset U)} {𝒯 : Set (U → U)} (H : Subgroup G)

/-- the maps of `𝒯` are the maps of the elements of `H`, seen through the inclusion `ι` of the vertices -/
def Same (ι : V ↪ U) (𝒯 : Set (U → U)) (H : Subgroup G) : Prop :=
  (∀ T ∈ 𝒯, ∃ g ∈ H, ∀ v, T (ι v) = ι (g • v)) ∧ ∀ g ∈ H, ∃ T ∈ 𝒯, ∀ v, T (ι v) = ι (g • v)

variable (hKY : ∀ F : Finset V, F ∈ K ↔ F.map ι ∈ Y) (hr : ∀ s ∈ Y, ∀ u ∈ s, ∃ v, ι v = u) (hY : IsComplex Y) (hT : Same ι 𝒯 H)

include hT in
theorem inv_iff (F : Finset V) : Inv 𝒯 (F.map ι) ↔ ∀ g ∈ H, F.image (g • ·) = F := by
  have key : ∀ (T : U → U) (g : G), (∀ v, T (ι v) = ι (g • v)) → (F.map ι).image T = (F.image (g • ·)).map ι := fun T g h => by
    ext u
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨g • v, ⟨v, hv, rfl⟩, (h v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨ι v, ⟨v, hv, rfl⟩, h v⟩
  constructor
  · intro h g hg
    obtain ⟨T, hT1, h1⟩ := hT.2 g hg
    exact Finset.map_injective ι ((key T g h1).symm.trans (h T hT1))
  · intro h T hT1
    obtain ⟨g, hg, h1⟩ := hT.1 T hT1
    rw [key T g h1, h g hg]

include hr in
/-- each face of `Y` is the image of a set of vertices -/
theorem pre {s : Finset U} (hs : s ∈ Y) : (Finset.univ.filter fun v => ι v ∈ s).map ι = s := by
  ext u
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, h, e⟩ => e ▸ h, fun h => by obtain ⟨v, rfl⟩ := hr s hs u h; exact ⟨v, h, rfl⟩⟩

/-- the atoms -/
def At (Y : Finset (Finset U)) (𝒯 : Set (U → U)) : Finset (AtomOf U) := (atomsS Y 𝒯).map (AtomOf.emb U)

theorem mem_At {A : AtomOf U} : A ∈ At Y 𝒯 ↔ A.val ∈ atomsS Y 𝒯 := by
  unfold At
  constructor
  · exact fun h => atom_val h
  · intro h
    exact Finset.mem_map.2 ⟨A.val, h, by cases A; rfl⟩

include hY in
theorem at_eq {A A' : AtomOf U} (h : A ∈ At Y 𝒯) (h' : A' ∈ At Y 𝒯) {u : U} (hu : u ∈ A.val) (hu' : u ∈ A'.val) : A = A' := by
  have := atomS_eq hY (mem_At.1 h) (mem_At.1 h') hu hu'
  cases A; cases A'; exact congrArg AtomOf.mk this

include hr hT in
theorem at_mem {A : AtomOf U} (h : A ∈ At Y 𝒯) {g : G} (hg : g ∈ H) (v : V) : ι (g • v) ∈ A.val ↔ ι v ∈ A.val := by
  obtain ⟨h1, -, h2, -⟩ := mem_atomsS.1 (mem_At.1 h)
  have h3 := pre ι hr h1
  have h4 := (inv_iff ι H hT (Finset.univ.filter fun v => ι v ∈ A.val)).1 (by rw [h3]; exact h2)
  have k : ∀ g ∈ H, ∀ v, ι v ∈ A.val → ι (g • v) ∈ A.val := fun g hg v hv => by
    have h5 : g • v ∈ (Finset.univ.filter fun v => ι v ∈ A.val).image (g • ·) := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    rw [h4 g hg] at h5
    exact (Finset.mem_filter.1 h5).2
  exact ⟨fun h => by have := k g⁻¹ (H.inv_mem hg) _ h; rwa [inv_smul_smul] at this, k g hg v⟩

/-- the number of the vertices of an atom, as a real number -/
def nA (A : AtomOf U) : ℝ := (A.val.card : ℝ)

theorem nA_pos {A : AtomOf U} (h : A ∈ At Y 𝒯) : 0 < nA A := by
  have := (mem_atomsS.1 (mem_At.1 h)).2.1
  unfold nA
  exact_mod_cast Finset.card_pos.2 this

/-- the point of `|K|` with the barycentric coordinates `t` on the barycentres of the atoms -/
def ph (Y : Finset (Finset U)) (𝒯 : Set (U → U)) (t : AtomOf U → ℝ) (v : V) : ℝ := ∑ A ∈ At Y 𝒯, if ι v ∈ A.val then t A / nA A else 0

include hY in
theorem ph_at (t : AtomOf U → ℝ) {A : AtomOf U} (h : A ∈ At Y 𝒯) {v : V} (hv : ι v ∈ A.val) : ph ι Y 𝒯 t v = t A / nA A := by
  unfold ph
  rw [Finset.sum_eq_single A, if_pos hv]
  · intro A' h' hne
    exact if_neg fun hu => hne (at_eq hY h' h hu hv)
  · exact fun h' => absurd h h'

include hr in
theorem at_card {A : AtomOf U} (h : A ∈ At Y 𝒯) : (((Finset.univ.filter fun v => ι v ∈ A.val).card : ℕ) : ℝ) = nA A := by
  have h1 := pre ι hr (mem_atomsS.1 (mem_At.1 h)).1
  unfold nA
  rw [← congrArg Finset.card h1, Finset.card_map]

include hKY hr hY hT in
theorem ph_mem {t : AtomOf U → ℝ} (ht : t ∈ P5C511S.Realization (orbitS Y 𝒯)) : ph ι Y 𝒯 t ∈ HXP3T95HW.Coord K := by
  obtain ⟨h0, S, hS, hz, h1⟩ := ht
  obtain ⟨hS1, hS2⟩ := mem_orbitS.1 hS
  have hP : S ⊆ At Y 𝒯 := hS1
  refine mem_co.2 ⟨fun v => Finset.sum_nonneg fun A hA => ?_, ?_, Finset.univ.filter fun v => ι v ∈ S.biUnion AtomOf.val, ?_, fun v hv => ?_⟩
  · split_ifs
    · exact div_nonneg (h0 A) (nA_pos hA).le
    · exact le_rfl
  · unfold ph
    rw [Finset.sum_comm, ← h1]
    rw [Finset.sum_subset hP fun A _ hA => hz A hA]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, at_card ι hr hA, mul_div_cancel₀ _ (nA_pos hA).ne']
  · rw [hKY, pre ι hr hS2]; exact hS2
  · refine Finset.sum_eq_zero fun A hA => ?_
    split_ifs with h
    · rw [hz A fun hAS => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨A, hAS, h⟩⟩), zero_div]
    · rfl

/-- the map from the realization of the orbit complex to the fixed set -/
def Ph : S9Top.R (orbitS Y 𝒯) → Fx H (HXP3T95HT.R K) := fun t => ⟨⟨ph ι Y 𝒯 t.1, ph_mem ι H hKY hr hY hT t.2⟩, fun g hg => Subtype.ext (funext fun v => by
  rw [smulR_val]
  refine Finset.sum_congr rfl fun A hA => ?_
  have := at_mem ι H hr hT hA (H.inv_mem hg) v
  by_cases h : ι v ∈ A.val
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg fun h' => h (this.1 h')])⟩

theorem Ph_cont : Continuous (Ph ι H hKY hr hY hT) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v => ?_) _) _
  refine continuous_finsetSum _ fun A _ => ?_
  split_ifs
  · exact ((continuous_apply A).comp continuous_subtype_val).div_const _
  · exact continuous_const

theorem Ph_inj : Function.Injective (Ph ι H hKY hr hY hT) := fun t t' h => by
  refine Subtype.ext (funext fun A => ?_)
  have h1 : ph ι Y 𝒯 t.1 = ph ι Y 𝒯 t'.1 := congrArg (fun x => x.1.1) h
  by_cases hA : A ∈ At Y 𝒯
  · obtain ⟨h2, ⟨u, hu⟩, -, -⟩ := mem_atomsS.1 (mem_At.1 hA)
    obtain ⟨v, rfl⟩ := hr _ h2 u hu
    have h3 := congrFun h1 v
    rw [ph_at ι hY _ hA hu, ph_at ι hY _ hA hu] at h3
    exact (div_left_inj' (nA_pos hA).ne').1 h3
  · have k : ∀ t : S9Top.R (orbitS Y 𝒯), t.1 A = 0 := fun t => by
      obtain ⟨h0, S, hS, hz, -⟩ := t.2
      exact hz A fun h => hA ((mem_orbitS.1 hS).1 h)
    rw [k, k]

theorem Ph_surj (hK : IsComplex K) : Function.Surjective (Ph ι H hKY hr hY hT) := fun x => by
  classical
  obtain ⟨h0, F, hF, hz, h1⟩ := (HXP3T95HT.mem_R_iff hK _).1 x.1.2
  have hx : ∀ g ∈ H, ∀ v, x.1.1 (g • v) = x.1.1 v := fun g hg v => by
    have := smulR_app g x.1 v
    rwa [x.2 g hg] at this
  have hFi : Inv 𝒯 (F.map ι) := (inv_iff ι H hT F).2 fun g hg => by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (Finset.card_image_of_injective _ (MulAction.injective g)).ge
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact (hz _).1 (by rw [hx g hg]; exact (hz v).2 hv)
  obtain ⟨S, hS, hU⟩ := exists_face hY ((hKY F).1 hF) hFi
  have hP : S ⊆ At Y 𝒯 := (mem_orbitS.1 hS).1
  have hSF : ∀ v, v ∈ F ↔ ∃ A ∈ S, ι v ∈ A.val := fun v => by
    rw [← Finset.mem_biUnion, hU, Finset.mem_map' ι]
  let t : AtomOf U → ℝ := fun A => if A ∈ At Y 𝒯 then ∑ v ∈ Finset.univ.filter (fun v => ι v ∈ A.val), x.1.1 v else 0
  have ht : ∀ A ∈ At Y 𝒯, t A = ∑ v ∈ Finset.univ.filter (fun v => ι v ∈ A.val), x.1.1 v := fun A hA => if_pos hA
  have htm : t ∈ P5C511S.Realization (orbitS Y 𝒯) := by
    refine ⟨fun A => ?_, S, hS, fun A hA => ?_, ?_⟩
    · change 0 ≤ ite _ _ _
      split_ifs
      · exact Finset.sum_nonneg fun v _ => h0 v
      · exact le_rfl
    · by_cases hA1 : A ∈ At Y 𝒯
      · rw [ht A hA1]
        refine Finset.sum_eq_zero fun v hv => ?_
        by_contra h
        obtain ⟨A', hA', h'⟩ := (hSF v).1 ((hz v).1 h)
        exact hA (at_eq hY hA1 (hP hA') (Finset.mem_filter.1 hv).2 h' ▸ hA')
      · exact if_neg hA1
    · rw [← h1, Finset.sum_congr rfl fun A hA => ht A (hP hA), ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        rw [Finset.mem_biUnion, hSF]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · intro A hA A' hA' hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        exact fun v hv hv' => hne (at_eq hY (hP hA) (hP hA') (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hv').2)
  refine ⟨⟨t, htm⟩, Subtype.ext (Subtype.ext (funext fun v => ?_))⟩
  change ph ι Y 𝒯 t v = x.1.1 v
  by_cases hv : ∃ A ∈ At Y 𝒯, ι v ∈ A.val
  · obtain ⟨A, hA, hvA⟩ := hv
    rw [ph_at ι hY t hA hvA, ht A hA]
    obtain ⟨a1, -, a3, a4⟩ := mem_atomsS.1 (mem_At.1 hA)
    let L : Finset V := Finset.univ.filter fun w => ι w ∈ A.val ∧ x.1.1 w = x.1.1 v
    have hL : L.map ι ⊆ A.val := fun u hu => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
      exact (Finset.mem_filter.1 hw).2.1
    have hLi : Inv 𝒯 (L.map ι) := (inv_iff ι H hT L).2 fun g hg => by
      refine Finset.eq_of_subset_of_card_le (fun w' hw' => ?_) (Finset.card_image_of_injective _ (MulAction.injective g)).ge
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
      obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (at_mem ι H hr hT hA hg w).2 b1, by rw [hx g hg, b2]⟩
    have hLA := a4 _ (hY.2 _ a1 _ hL) hL ⟨ι v, Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvA, rfl⟩)⟩ hLi
    have hc : ∀ w ∈ Finset.univ.filter (fun v => ι v ∈ A.val), x.1.1 w = x.1.1 v := fun w hw => by
      have h5 := (Finset.mem_filter.1 hw).2
      rw [← hLA, Finset.mem_map' ι] at h5
      exact (Finset.mem_filter.1 h5).2.2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, at_card ι hr hA, mul_div_cancel_left₀ _ (nA_pos hA).ne']
  · have h2 : x.1.1 v = 0 := by
      by_contra h
      obtain ⟨A, hA, h'⟩ := (hSF v).1 ((hz v).1 h)
      exact hv ⟨A, hP hA, h'⟩
    rw [h2]
    refine Finset.sum_eq_zero fun A hA => if_neg fun h => hv ⟨A, hA, h⟩

include hKY hr hY hT in
/-- **The fixed set of a group is the realization of the orbit complex.** -/
theorem fix_homeo (hK : IsComplex K) : Nonempty (S9Top.R (orbitS Y 𝒯) ≃ₜ Fx H (HXP3T95HT.R K)) := by
  classical
  have : CompactSpace (S9Top.R (orbitS Y 𝒯)) := S9Top.R_compact (orbitS_isComplex hY)
  exact ⟨(Ph_cont ι H hKY hr hY hT).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨Ph_inj ι H hKY hr hY hT, Ph_surj ι H hKY hr hY hT hK⟩)⟩

include hKY hr hY hT in
/-- a chain of `n` invariant faces needs an orbit complex with a face of `n` vertices or more -/
theorem chain_le {s : ℕ} (hs : ∀ S ∈ orbitS Y 𝒯, S.card ≤ s) {c : Finset (Fc K)} (hc : IsCh c) (hi : ∀ q ∈ c, ∀ g ∈ H, q.s.image (g • ·) = q.s) : c.card ≤ s := by
  classical
  have ex : ∀ q ∈ c, ∃ S ∈ orbitS Y 𝒯, S.biUnion AtomOf.val = q.s.map ι := fun q hq => exists_face hY ((hKY _).1 q.mem) ((inv_iff ι H hT _).2 (hi q hq))
  let N : Fc K → Finset (AtomOf U) := fun q => (At Y 𝒯).filter fun A => A.val ⊆ q.s.map ι
  have hN : ∀ q ∈ c, N q ∈ orbitS Y 𝒯 ∧ (N q).biUnion AtomOf.val = q.s.map ι := fun q hq => by
    obtain ⟨S, h1, h2⟩ := ex q hq
    have h3 : (N q).biUnion AtomOf.val = q.s.map ι := by
      refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun A hA => (Finset.mem_filter.1 hA).2) ?_
      rw [← h2]
      exact Finset.biUnion_subset_biUnion_of_subset_left _ fun A hA => Finset.mem_filter.2 ⟨(mem_orbitS.1 h1).1 hA, h2 ▸ Finset.subset_biUnion_of_mem AtomOf.val hA⟩
    exact ⟨mem_orbitS.2 ⟨Finset.filter_subset _ _, by rw [h3]; exact (hKY _).1 q.mem⟩, h3⟩
  have h3 : c.card ≤ (Finset.Icc 1 s).card := by
    refine Finset.card_le_card_of_injOn (fun q => (N q).card) (fun q hq => Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Finset.card_pos.2 ?_, hs _ (hN q hq).1⟩)) fun q hq q' hq' h => ?_
    · by_contra h
      have h4 := (hN q hq).2
      rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.biUnion_empty] at h4
      exact q.ne.ne_empty (Finset.map_eq_empty.1 h4.symm)
    · have key : ∀ q ∈ c, ∀ q' ∈ c, (N q).card = (N q').card → q.s ⊆ q'.s → q = q' := fun q hq q' hq' h hs => by
        have h5 : N q = N q' := Finset.eq_of_subset_of_card_le (fun A hA => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.trans (Finset.map_subset_map.2 hs)⟩) h.ge
        refine Fc.ext (Finset.map_injective ι ?_)
        rw [← (hN q hq).2, h5, (hN q' hq').2]
      exact (hc q hq q' hq').elim (key q hq q' hq' h) fun h6 => (key q' hq' q hq h.symm h6).symm
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at h3

end orb

end Fr1G3

end

end POrb

section PCpf


noncomputable section

namespace Fr1G3

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex

open scoped ContinuousMap MonoidAlgebra

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section act

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `D = m h + 2` -/
abbrev dg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℕ := m * χ.order + 2

instance dg_ne {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : NeZero (dg χ m) := ⟨by unfold dg; omega⟩

/-- the group `W × μ_D`, the second factor written as `ℤ/D` -/
abbrev GD {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : Type := W × Multiplicative (ZMod (dg χ m))

/-- the pair `(k, w)` of the element `(w, k)`, for the map `R^k w` -/
def pr {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (g : GD χ m) : ℕ × W := ((Multiplicative.toAdd g.2).val, g.1)

/-- `A` is the action of `W × ℤ/D` on the vertices of `CPF^(m)(W)`: `(w, k)` acts as `R^k w` -/
def IsFull {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (A : GD χ m →* Equiv.Perm (Vx cs χ m)) : Prop := ∀ g v, (A g v).1 = rotT χ m (pr g) v.1

theorem pow_red {P : Type} [Group P] {r : P} {n : ℕ} (h : r ^ n = 1) (k : ℕ) : r ^ (k % n) = r ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, h, one_pow, mul_one]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

theorem exists_act (hI : IsIrreducible M) (hm : 1 ≤ m) : ∃ A : GD χ m →* Equiv.Perm (Vx cs χ m), IsFull A := by
  obtain ⟨R, T, hR, hT, h1, h2⟩ := exists_perms cs hI χ hm
  refine ⟨{ toFun := fun g => T g.1 * R ^ (Multiplicative.toAdd g.2).val, map_one' := by simp, map_mul' := fun g g' => ?_ }, fun g v => ?_⟩
  · have e : (Multiplicative.toAdd (g * g').2).val = ((Multiplicative.toAdd g.2).val + (Multiplicative.toAdd g'.2).val) % dg χ m := ZMod.val_add _ _
    change T (g.1 * g'.1) * R ^ _ = _
    rw [e, pow_red h1, pow_add, map_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ((h2 g'.1).pow_right _).eq]
  · exact TR_val cs χ hR hT _ _ _

variable {cs χ m}

/-- the vertices with the action -/
def VA (A : GD χ m →* Equiv.Perm (Vx cs χ m)) : Type := Vx cs χ m

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m))

instance : Fintype (VA A) := inferInstanceAs (Fintype (Vx cs χ m))

instance : DecidableEq (VA A) := inferInstanceAs (DecidableEq (Vx cs χ m))

instance : MulAction (GD χ m) (VA A) where
  smul g v := A g v
  one_smul v := by change A 1 v = v; rw [map_one]; rfl
  mul_smul g g' v := by change A (g * g') v = A g (A g' v); rw [map_mul]; rfl

/-- the inclusion of the vertices -/
def ia : VA A ↪ FussVtx B := Function.Embedding.subtype _

/-- the complex `CPF^(m)(W)` on these vertices -/
def KA : Finset (Finset (VA A)) := Face cs χ m ⊤

theorem mem_KA (F : Finset (VA A)) : F ∈ KA A ↔ F.map (ia A) ∈ cpfL cs χ m := by
  have := mem_Face cs χ (m := m) ⊤ (F := F)
  refine this.trans ?_
  unfold cpfmOn
  classical
  rw [Finset.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Submodule.mem_top⟩⟩

variable (hA : IsFull A) (hI : IsIrreducible M) (hm : 1 ≤ m)

include hA in
theorem ia_smul (g : GD χ m) (v : VA A) : ia A (g • v) = rotT χ m (pr g) (ia A v) := hA g v

include hI hm in
theorem rot_keep (p : ℕ × W) {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) : f.image (rotT χ m p) ∈ cpfL cs χ m := by
  have h1 : ∀ n : ℕ, ∀ f ∈ cpfL cs χ m, f.image (fuR χ m)^[n] ∈ cpfL cs χ m := fun n => by
    induction n with
    | zero => intro f hf; simpa using hf
    | succ n ih => intro f hf; rw [Function.iterate_succ, ← Finset.image_image]; exact ih _ (R_keep cs hI χ hm hf)
  have h2 := h1 p.1 _ (W_keep cs hI χ hm p.2 hf)
  rwa [Finset.image_image] at h2

include hA hI hm in
theorem ginv : GInv (GD χ m) (KA A) := ⟨fun g s hs => by
  rw [mem_KA] at hs ⊢
  have h := rot_keep hI hm (pr g) hs
  have e : (s.map (ia A)).image (rotT χ m (pr g)) = (s.image (g • ·)).map (ia A) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨g • v, ⟨v, hv, rfl⟩, ia_smul A hA g v⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨ia A v, ⟨v, hv, rfl⟩, (ia_smul A hA g v).symm⟩
  rwa [e] at h⟩

include hI hm in
theorem cpf_c : IsComplex (cpfL cs χ m) := FUSSRAY.cpf_cx (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI) (χ := χ) rfl hm

include hI hm in
theorem KA_cx : IsComplex (KA A) := by
  refine ⟨(mem_KA A _).2 (by rw [Finset.map_empty]; exact (cpf_c hI hm).1), fun s hs t ht => ?_⟩
  rw [mem_KA] at hs ⊢
  exact (cpf_c hI hm).2 _ hs _ (Finset.map_subset_map.2 ht)

/-- the pairs `(k, w)` of the elements of `H` -/
def Hp (H : Subgroup (GD χ m)) : Set (ℕ × W) := pr '' (H : Set (GD χ m))

include hA in
theorem same (H : Subgroup (GD χ m)) : Same (ia A) (rotT χ m '' Hp H) H := by
  constructor
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, fun v => (ia_smul A hA g v).symm⟩
  · intro g hg; exact ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, fun v => (ia_smul A hA g v).symm⟩

theorem on_top : cpfmOn cs χ m (fixSet cs ∅) = cpfL cs χ m := by
  classical
  unfold cpfmOn
  refine Finset.filter_true_of_mem fun s _ v _ => ?_
  unfold fixSet; simp

end act

section space

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

/-- the scalar `exp(2πi k/D)` -/
def sc (χ : Bicolouring cs) (m : ℕ) (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))

/-- **`E` is the space `V_ℂ` of the reflection representation**: `L : V_ℂ → E` is an isomorphism, `W` acts on `E` as on `V_ℂ`, and `(1, k)` acts as the scalar `exp(-2πi k/D)`. So `z = exp(-2πi k/D)`
in `μ_D` acts on `CPF^(m)(W)` as `R^k`: the generator `exp(2πi/D)` acts as `R⁻¹`. -/
structure IsVC (L : ROTHOM.VC B ≃ₗ[ℂ] E) : Prop where
  w : ∀ (w : W) x, ((w, 1) : GD χ m) • L x = L (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x)
  z : ∀ (k : Multiplicative (ZMod (dg χ m))) (x : E), ((1, k) : GD χ m) • x = (sc χ m (Multiplicative.toAdd k).val)⁻¹ • x

variable {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L)

theorem sc_ne (k : ℕ) : sc χ m k ≠ 0 := Complex.exp_ne_zero _

include hL in
theorem act_L (g : GD χ m) (x : ROTHOM.VC B) : g • L x = (sc χ m (pr g).1)⁻¹ • L (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs (pr g).2) x) := by
  have e : g = ((g.1, 1) : GD χ m) * ((1, g.2) : GD χ m) := by ext <;> simp
  conv_lhs => rw [e, mul_smul, hL.z, UA.comm, hL.w]
  rfl

include hL in
theorem fix_L (g : GD χ m) (x : ROTHOM.VC B) : g • L x = L x ↔ x ∈ ROTLEV.EigC cs χ m (pr g) := by
  unfold ROTLEV.EigC
  rw [act_L hL, Module.End.mem_eigenspace_iff, ← map_smul, L.injective.eq_iff, inv_smul_eq_iff₀ (sc_ne _)]
  rfl

include hL in
theorem dm_eq (H : Subgroup (GD χ m)) : dm E H = Module.finrank ℂ (ROTLEV.EM cs χ m ∅ (Hp H)) := by
  have e : EH E H = (ROTLEV.EM cs χ m ∅ (Hp H)).map L.toLinearMap := by
    ext y
    rw [mem_EH, Submodule.mem_map]
    have h1 : ∀ x, x ∈ ROTLEV.EM cs χ m ∅ (Hp H) ↔ ∀ g ∈ H, g • L x = L x := fun x => by
      unfold ROTLEV.EM Hp
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, true_and, Set.forall_mem_image, fix_L hL]
      rfl
    constructor
    · intro h
      exact ⟨L.symm y, (h1 _).2 (by simpa using h), L.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; exact (h1 x).1 hx
  unfold dm
  rw [e]
  exact LinearEquiv.finrank_map_eq L _

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A) (hI : IsIrreducible M) (hm : 2 ≤ m) [GInv (GD χ m) (KA A)]

include hL hA hI hm in
theorem cpf_recD : RecD (rlN (GD χ m) (KA A)) (dm E) fun q => (m * χ.order + 1) ^ q := by
  have hm1 : 1 ≤ m := by omega
  have hW : ∀ H : Subgroup (GD χ m), ROTHTY.WEDGES (orbitS (cpfL cs χ m) (rotT χ m '' Hp H)) (dm E H) (m * χ.order) := fun H => by
    have := ROTHTY.unitProof_ROTHTY.2.2.1 B W M cs hI χ m hm ∅ (Hp H)
    rwa [on_top, ← dm_eq hL] at this
  have hr : ∀ s ∈ cpfL cs χ m, ∀ u ∈ s, ∃ v, ia A v = u := fun s hs u hu =>
    ⟨⟨u, FUSSRAY.face_vert (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI) (χ := χ) rfl hm1 hs hu⟩, rfl⟩
  constructor
  · intro H n e h
    let c : RealizationCell (ChC (KA A)) n := e
    have hc : N3REC.IsCh c.1.1 := (mem_ChC.1 c.1.2).2
    have h1 : ∀ g ∈ H, c.1.1.image (g • ·) = c.1.1 := fun g hg => by
      have h2 := (mem_cst _).1 (h hg)
      exact congrArg (fun t : RealizationCell (ChC (KA A)) n => t.1.1) h2
    have h2 : ∀ q ∈ c.1.1, ∀ g ∈ H, q.s.image (g • ·) = q.s := fun q hq g hg => by
      have h3 : g • q ∈ c.1.1 := by rw [← h1 g hg]; exact Finset.mem_image_of_mem _ hq
      exact congrArg Fc.s (hc.eq h3 hq (Fc.smul_card g q))
    have h3 := chain_le (ia A) H (mem_KA A) hr (cpf_c hI hm1) (same A hA H) (fun S hS => ((hW H).2.1 S hS).1) hc h2
    rw [c.2] at h3
    omega
  · intro H hd
    obtain ⟨e1⟩ := (subdiv (G := GD χ m) (K := KA A) (KA_cx A hI hm1)).fxe H
    obtain ⟨e2⟩ := fix_homeo (ia A) H (mem_KA A) hr (cpf_c hI hm1) (same A hA H) (KA_cx A hI hm1)
    obtain ⟨e3⟩ := (hW H).1
    rw [show ((dm E H : ℕ) : ℤ) - 1 = ((dm E H - 1 : ℕ) : ℤ) by omega] at e3
    obtain ⟨e4⟩ := wdg_of ((m * χ.order + 1) ^ dm E H) (dm E H - 1)
    exact ⟨e1.trans (e2.symm.toHomotopyEquiv.trans ((S9Top.realHomeo (orbitS_isComplex (cpf_c hI hm1))).symm.toHomotopyEquiv.trans (e3.trans e4)))⟩

end space

end Fr1G3

end

end PCpf

section PFinal


noncomputable section

namespace Fr1G3

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex

open scoped ContinuousMap MonoidAlgebra

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section planes

variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E]

/-- `g` maps the line of `x` to itself -/
def KeepL (g : G) (x : E) : Prop := ∃ c : ℂ, g • x = c • x

/-- `g` acts on the fixed space of `H` as a scalar -/
def ScalarOn (H : Subgroup G) (g : G) : Prop := ∃ c : ℂ, ∀ y ∈ EH E H, g • y = c • y

/-- a free orbit of zeros of `f` on the projective line of the fixed plane `E^H`: a zero whose line is kept only by the elements of the normaliser that are scalars on `E^H` -/
def FreeZero (f : E → ℂ) (H : Subgroup G) : Prop :=
  ∃ x ∈ EH E H, x ≠ 0 ∧ f x = 0 ∧ ∀ g ∈ Subgroup.normalizer (H : Set G), KeepL g x → ScalarOn (E := E) H g

/-- the line of `x` is a special line of `E^H`: it is a fixed space of `G`, and an element of the normaliser that is not a scalar on `E^H` keeps it -/
def Special (H : Subgroup G) (x : E) : Prop :=
  x ∈ EH E H ∧ x ≠ 0 ∧ (∃ J : Subgroup G, EH E J = Submodule.span ℂ {x}) ∧ ∃ g ∈ Subgroup.normalizer (H : Set G), KeepL g x ∧ ¬ ScalarOn (E := E) H g

/-- **the sentence (O1)** at the fixed plane `E^H`: a free orbit of zeros, or at most one orbit of special lines -/
def O1 (f : E → ℂ) (H : Subgroup G) : Prop :=
  FreeZero f H ∨ ∀ x y : E, Special H x → Special H y → ∃ g ∈ Subgroup.normalizer (H : Set G), ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y

end planes

section rows

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the space `|CPF^(m)(W)|` with the cells of the barycentric subdivision -/
abbrev Xc (A : GD χ m →* Equiv.Perm (Vx cs χ m)) : Type := Realization (ChC (KA A))

/-- the fixed space of `H ≤ W × μ_D` in `V_ℂ` -/
abbrev FS (H : Subgroup (GD χ m)) : Submodule ℂ (ROTHOM.VC B) := ROTLEV.EM cs χ m ∅ (Hp H)

/-- its complex dimension -/
abbrev ds (H : Subgroup (GD χ m)) : ℕ := Module.finrank ℂ (FS H)

/-- `H` is the pointwise stabilizer of its fixed space -/
def Cl (H : Subgroup (GD χ m)) : Prop := ∀ J, H < J → ds J < ds H

abbrev KE (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) : Type := KTw (1 : Nq H →* ℤˣ) (ds H - 1) (Fx H (Xc A))

end rows

/-- **ODDPLANES, without the word "simple"** and with the level `M_f` in the place of the half sphere: at a fixed plane with (O1) each equivariant map on the points of `X` on the smaller fixed spaces that
is an equivalence on each of them extends to an equivariant homotopy equivalence of the plane parts. A named hypothesis of the theorems that use it. -/
def ODDPLANES : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Odd m →
  ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) →
      ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 → O1 f H → StOK (Xc A) (Lv f) H

/-- **O1PLANES**: (O1) at every fixed plane, rank at least 3, odd `m ≥ 3`, `D` not in the list. Proved below from the hypothesis `SpringerEigen` (theorem `o1planes`). -/
def O1PLANES : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M → 3 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ) →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) →
      ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 → O1 f H

/-- **TRACEREAL**, the consequence for the trace ideal: at each real fixed space of dimension at least 3 the trace ideal of the top homology is the whole group ring, odd `m ≥ 3`. A named hypothesis of the theorems that use it. -/
def TRACEREAL : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)), Cl H → L101EIG.IsRealSp (FS H) → 3 ≤ ds H → traceIdeal ℤ[Nq H] (KE A H) = ⊤

/-- **ODDEICHALL**: at each real fixed space of dimension at least 3 the endomorphism algebra of the top homology over `ℝ` has no quaternion factor, odd `m ≥ 3`, rank at least 3. A named hypothesis of the theorems that use it. -/
def ODDEICHALL : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M → 3 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)), Cl H → L101EIG.IsRealSp (FS H) → 3 ≤ ds H → NoQuaternionFactor (Nq H) (KE A H)

section thms

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

theorem sc_pow (k : ℕ) : sc χ m k ^ (m * χ.order + 2) = 1 := by
  unfold sc
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  have h : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
  push_cast
  field_simp

/-- a `W`-invariant form of degree `D` is invariant under `W × μ_D` -/
theorem iv_of_W {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} (hf : PolF (m * χ.order + 2) f) (h : ∀ (w : W) x, f (((w, 1) : GD χ m) • x) = f x) : Iv (GD χ m) f := ⟨fun g x => by
  have e : g = ((g.1, 1) : GD χ m) * ((1, g.2) : GD χ m) := by ext <;> simp
  rw [e, mul_smul, h, hL.z, hf.isF.hom, _root_.inv_pow, sc_pow, inv_one, one_mul]⟩

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- **ODDEQUIVRED in its trace-ideal case**, for `X = CPF^(m)(W)`, `G = W × μ_D`, every finite irreducible `W` and every `m ≥ 2` (`D = mh + 2`), any `W × μ_D`-invariant form `f` of degree `D` with only 0 critical: `X` is
`G`-homotopy equivalent to `{f = 1}` if (P) the plane stage can be done at each fixed plane [(O1) with ODDPLANES], (O2) the top homology at each fixed space of dimension `≥ 3` has no quaternion factor, and
(O3') its trace ideal is the whole ring `ℤ[Γ_E]`. (O3') implies the printed (O3), because the ring `ℤ[Γ_E]/J` of the printed sentence is then 0. -/
theorem oddequivred_trace (hJac : JacobinskiSFC.{0}) (hA : IsFull A) (hI : IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (P : ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 → StOK (Xc A) (Lv f) H)
    (O2 : ∀ H : Subgroup (GD χ m), Cl H → 3 ≤ ds H → NoQuaternionFactor (Nq H) (KE A H)) (O3 : ∀ H : Subgroup (GD χ m), Cl H → 3 ≤ ds H → traceIdeal ℤ[Nq H] (KE A H) = ⊤) :
    GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) := by
  classical
  have e : ∀ H : Subgroup (GD χ m), dm E H = ds H := dm_eq hL
  have cl : ∀ H : Subgroup (GD χ m), Closed E H → Cl H := fun H h J hJ => by rw [← e, ← e]; exact h J hJ
  have hB : Nonempty B := hI.1
  have h0 : 0 < Module.finrank ℂ E := by
    rw [← L.finrank_eq, Module.finrank_baseChange, Module.finrank_finsupp_self]
    exact Fintype.card_pos
  refine (subdiv (G := GD χ m) (K := KA A) (KA_cx A hI (by omega))).symm.trans ?_
  refine reduction hJac (b := m * χ.order + 1) (by omega) hf nd (rlN (GD χ m) (KA A)) h0 (cpf_recD hL A hA hI hm) (fun H h1 h2 _ => P H (cl H h1) ((e H).symm.trans h2)) fun H h1 h3 _ => ?_
  rw [e] at h3 ⊢
  exact ⟨O2 H (cl H h1) h3, Or.inl (O3 H (cl H h1) h3)⟩

end thms

end Fr1G3

end

end PFinal

section PE67


noncomputable section

namespace Fr1G3

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- the conclusion of ODDEQUIV and ODDE67 for one Coxeter matrix `M`: for each odd `m ≥ 3`, each unitary model `E` of `V_ℂ` with its `W × μ_D`-action and each invariant form `f` of degree `D = mh + 2` with
only 0 critical, `CPF^(m)(W)` and `{f = 1}` are `W × μ_D`-homotopy equivalent -/
def ODDEQ {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) →
      GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f)

end Fr1G3

end

end PE67

section PO1


noncomputable section

namespace Fr1G3

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- **Named hypothesis, cited: Springer's theorem on eigenvalues** (T. A. Springer, Regular elements of finite reflection groups, Invent. Math. 25 (1974), Theorem 3.4), in the form that is used: a primitive `d`-th root of 1
is an eigenvalue of an element of `W` on `V_ℂ` only if `d` divides a degree of `W`; the degrees are at most the Coxeter number `h`; so `d ≤ h`. -/
def SpringerEigen : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W) (x : ROTHOM.VC B) (r : ℂ) (d : ℕ),
  1 ≤ d → x ≠ 0 → IsPrimitiveRoot r d → LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x = r • x → d ≤ χ.order

section core

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

/-- (O1) at each fixed plane, if no element of `W` has an eigenvalue of order `D = mh + 2` on `V_ℂ` and `D` is not in the list -/
theorem o1_core (hev : ∀ (w : W) (x : ROTHOM.VC B) (r : ℂ), x ≠ 0 → IsPrimitiveRoot r (m * χ.order + 2) → LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x ≠ r • x) (hm : 1 ≤ m)
    (hD : m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ)) {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (GD χ m)) (hd : ds H = 2) : O1 f H := by
  by_contra hO
  unfold O1 at hO
  rw [not_or] at hO
  obtain ⟨h1, h3⟩ := hO
  push Not at h3
  obtain ⟨x, y, hx, hy, hxy⟩ := h3
  have h2 : Module.finrank ℂ (EH E H) = 2 := (dm_eq hL H).trans hd
  have hF := hf.isF
  have sca : ∀ (g : GD χ m) (hg : g ∈ Subgroup.normalizer (H : Set (GD χ m))), Sca (EH E H) (QuotientGroup.mk ⟨g, hg⟩ : Nq H) → ScalarOn (E := E) H g := fun g hg ⟨c, h⟩ =>
    ⟨c, fun y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩
  have keep : ∀ (g : GD χ m) (hg : g ∈ Subgroup.normalizer (H : Set (GD χ m))) (v : EH E H), KeepL g v.1 → ∃ c : ℂ, (QuotientGroup.mk ⟨g, hg⟩ : Nq H) • v = c • v := fun g hg v ⟨c, h⟩ => ⟨c, Subtype.ext h⟩
  have nz : ∀ x : E, Special H x → f x ≠ 0 := fun x hx h0 => by
    obtain ⟨hx1, hx2, ⟨J, hJ⟩, -⟩ := hx
    have hxJ : x ∈ EH E J := hJ ▸ Submodule.mem_span_singleton_self x
    refine rs_nd J hF nd ⟨x, hxJ⟩ (fun h => hx2 (congrArg Subtype.val h)) ?_
    have : rs J f = fun _ => 0 := funext fun v => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hJ.le v.2)
      change f v.1 = 0
      rw [← hc, hF.hom, h0, mul_zero]
    rw [this]; simp
  have nzx := nz x hx; have nzy := nz y hy
  obtain ⟨hx1, hx2, -, gx, hgx, kx, nx⟩ := hx
  obtain ⟨hy1, hy2, -, gy, hgy, ky, ny⟩ := hy
  obtain ⟨u, v, w, hw, r, hr, huv⟩ := comm_or (E := EH E H) (N := Nq H) h2 (D := m * χ.order + 2) (by have h0 : 0 < χ.order := orderOf_pos _; nlinarith) hD (f := rs H f) (rs_pol H hf) (rs_nd H hF nd)
    (fun z hz hz0 => by
      by_contra h
      push Not at h
      refine h1 ⟨z.1, z.2, fun h => hz (Subtype.ext h), hz0, fun g hg hk => sca g hg ?_⟩
      exact h _ (keep g hg z hk))
    (x := ⟨x, hx1⟩) (y := ⟨y, hy1⟩) (fun h => hx2 (congrArg Subtype.val h)) (fun h => hy2 (congrArg Subtype.val h)) nzx nzy
    ⟨_, keep gx hgx ⟨x, hx1⟩ kx, fun h => nx (sca gx hgx h)⟩ ⟨_, keep gy hgy ⟨y, hy1⟩ ky, fun h => ny (sca gy hgy h)⟩
    (fun ⟨g, c, hc, h⟩ => by
      induction g using QuotientGroup.induction_on with
      | _ n => exact hxy n.1 n.2 c hc (congrArg Subtype.val h))
  induction u using QuotientGroup.induction_on with
  | _ u =>
  induction v using QuotientGroup.induction_on with
  | _ v =>
  have h5 : (u.1 * v.1 * u.1⁻¹ * v.1⁻¹) • w.1 = r • w.1 := congrArg Subtype.val huv
  have h6 : u.1 * v.1 * u.1⁻¹ * v.1⁻¹ = ((u.1.1 * v.1.1 * u.1.1⁻¹ * v.1.1⁻¹, 1) : GD χ m) := Prod.ext rfl (by
    change u.1.2 * v.1.2 * u.1.2⁻¹ * v.1.2⁻¹ = 1
    rw [mul_comm u.1.2, mul_inv_cancel_right, mul_inv_cancel])
  have h7 := hL.w (u.1.1 * v.1.1 * u.1.1⁻¹ * v.1.1⁻¹) (L.symm w.1)
  rw [← h6, L.apply_symm_apply, h5] at h7
  have h8 : LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs (u.1.1 * v.1.1 * u.1.1⁻¹ * v.1.1⁻¹)) (L.symm w.1) = r • L.symm w.1 := by
    apply L.injective
    rw [← h7, map_smul, L.apply_symm_apply]
  exact hev _ (L.symm w.1) r (fun h => hw (Subtype.ext (by simpa using h))) hr h8

end core

/-- **O1PLANES** from Springer's theorem. -/
theorem o1planes (hSp : SpringerEigen) : O1PLANES := by
  intro B W _ _ _ _ M cs hI hB χ m hm ho hD E _ _ _ _ _ L hL f _ hf nd H hc hd
  refine o1_core (fun w x r hx hr h => ?_) (by omega) hD hL hf nd H hd
  have h9 := hSp B W M cs hI χ w x r (m * χ.order + 2) (by omega) hx hr h
  nlinarith [Nat.zero_le χ.order]

/-- Euler's function is at least 8 on the numbers `≥ 19` prime to 6 -/
theorem tot8 {n : ℕ} (hn : 19 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) : 8 ≤ n.totient := by
  have hpos : 0 < n.totient := Nat.totient_pos.2 (by omega)
  have big : ∀ q, q.Prime → q ∣ n → q = 5 ∨ q = 7 ∨ 8 ≤ n.totient := fun q hq hqn => by
    by_cases h : 9 ≤ q
    · have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hqn)
      rw [Nat.totient_prime hq] at this; omega
    · have := hq.two_le
      interval_cases q
      · exact absurd hqn h2
      · exact absurd hqn h3
      · exact absurd hq (by norm_num)
      · exact Or.inl rfl
      · exact absurd hq (by norm_num)
      · exact Or.inr (Or.inl rfl)
      · exact absurd hq (by norm_num)
  have d : ∀ k, k ∣ n → 8 ≤ k.totient → 8 ≤ n.totient := fun k hk h => h.trans (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hk))
  have t25 : 8 ≤ Nat.totient 25 := by decide
  have t35 : 8 ≤ Nat.totient 35 := by decide
  have t49 : 8 ≤ Nat.totient 49 := by decide
  have h1 := big _ (Nat.minFac_prime (by omega : n ≠ 1)) (Nat.minFac_dvd n)
  rcases h1 with h | h | h
  · obtain ⟨k, hk⟩ : 5 ∣ n := h ▸ Nat.minFac_dvd n
    have hq := Nat.minFac_dvd k
    rcases big _ (Nat.minFac_prime (by omega : k ≠ 1)) (hq.trans ⟨5, by rw [hk, mul_comm]⟩) with h | h | h
    · rw [h] at hq; exact d 25 (by rw [hk]; exact mul_dvd_mul_left 5 hq) t25
    · rw [h] at hq; exact d 35 (by rw [hk]; exact mul_dvd_mul_left 5 hq) t35
    · exact h
  · obtain ⟨k, hk⟩ : 7 ∣ n := h ▸ Nat.minFac_dvd n
    have hq := Nat.minFac_dvd k
    rcases big _ (Nat.minFac_prime (by omega : k ≠ 1)) (hq.trans ⟨7, by rw [hk, mul_comm]⟩) with h | h | h
    · rw [h] at hq; exact d 35 (by rw [hk]; exact mul_dvd_mul_left 7 hq) t35
    · rw [h] at hq; exact d 49 (by rw [hk]; exact mul_dvd_mul_left 7 hq) t49
    · exact h
  · exact h

/-- the same bound on the multiples `≥ 32` of 4 that are prime to 3 -/
theorem tot8' {n : ℕ} (hn : 8 ≤ n) (h3 : ¬ 3 ∣ 4 * n) : 8 ≤ (4 * n).totient := by
  have hpos : 0 < (4 * n).totient := Nat.totient_pos.2 (by omega)
  have d : ∀ k, k ∣ 4 * n → 8 ≤ k.totient → 8 ≤ (4 * n).totient := fun k hk h => h.trans (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hk))
  have big : ∀ q, q.Prime → q ∣ n → q = 2 ∨ 8 ≤ (4 * n).totient := fun q hq hqn => by
    by_cases h : 9 ≤ q
    · refine Or.inr (d q (hqn.trans ⟨4, mul_comm _ _⟩) ?_)
      rw [Nat.totient_prime hq]; omega
    · have := hq.two_le
      have h4 := mul_dvd_mul_left 4 hqn
      interval_cases q
      · exact Or.inl rfl
      · exact absurd (hqn.trans ⟨4, mul_comm _ _⟩) h3
      · exact absurd hq (by norm_num)
      · exact Or.inr (d 20 h4 (by decide))
      · exact absurd hq (by norm_num)
      · exact Or.inr (d 28 h4 (by decide))
      · exact absurd hq (by norm_num)
  rcases big _ (Nat.minFac_prime (by omega : n ≠ 1)) (Nat.minFac_dvd n) with h | h
  · obtain ⟨k, hk⟩ : 2 ∣ n := h ▸ Nat.minFac_dvd n
    have hq := Nat.minFac_dvd k
    rcases big _ (Nat.minFac_prime (by omega : k ≠ 1)) (hq.trans ⟨2, by rw [hk, mul_comm]⟩) with h | h
    · rw [h] at hq
      obtain ⟨l, hl⟩ := hq
      exact d 16 ⟨l, by rw [hk, hl]; ring⟩ (by decide)
    · exact h
  · exact h

/-- no eigenvalue of order `D`, if `φ(D)` is larger than the rank (integral reflection representation) -/
theorem no_eig {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {C : Matrix B B ℤ} (hC : L101EIG.IsCart M C)
    (h3 : 3 ≤ m * χ.order + 2) (ht : Fintype.card B < (m * χ.order + 2).totient) (w : W) (x : ROTHOM.VC B) (r : ℂ) (hx : x ≠ 0) (hr : IsPrimitiveRoot r (m * χ.order + 2)) :
    LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x ≠ r • x := fun h => by
  have : NeZero (m * χ.order + 2) := ⟨by omega⟩
  obtain ⟨j, -, hj⟩ := (Complex.isPrimitiveRoot_iff r _ (by omega)).1 hr
  obtain ⟨-, hj⟩ := hj
  have e : L101EIG.val cs χ m j = r := by
    rw [← hj, L101EIG.val]; congr 1; push_cast; ring
  have nr : (starRingEnd ℂ) r ≠ r := fun hc => by
    have h1 : ‖r‖ = 1 := hr.norm'_eq_one (by omega)
    have h4 : r * r = 1 := by
      have h5 := Complex.mul_conj r
      rw [hc, Complex.normSq_eq_norm_sq, h1] at h5; simpa using h5
    have := Nat.le_of_dvd (by norm_num) ((hr.pow_eq_one_iff_dvd 2).1 (by rw [pow_two, h4]))
    omega
  obtain ⟨d, h1, -, -, h4⟩ := L101EIG.bound cs χ m hC (j, w) (by rw [e]; exact nr)
  have hd : d = m * χ.order + 2 := (e ▸ h1 : IsPrimitiveRoot r d).unique hr
  have hpos : 0 < Module.finrank ℂ (ROTLEV.EigC cs χ m (j, w)) := by
    have hxe : x ∈ ROTLEV.EigC cs χ m (j, w) := Module.End.mem_eigenspace_iff.2 (h.trans (by rw [← e]; rfl))
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hxe⟩, fun h => hx (congrArg Subtype.val h)⟩
  rw [hd] at h4
  have := Nat.le_mul_of_pos_left (m * χ.order + 2).totient hpos
  omega

theorem o1_e6 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W) (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (w : W) (x : ROTHOM.VC (Fin 6)) (r : ℂ) (hx : x ≠ 0) (hr : IsPrimitiveRoot r (m * χ.order + 2)) :
    LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x ≠ r • x := by
  have ho := L85Row.TE6.order cs χ
  refine no_eig cs χ m (L101EIG.cart_of (by intro i; fin_cases i <;> decide) (L101EIG.cart _) fun _ _ => rfl) (by rw [ho]; omega) ?_ w x r hx hr
  rw [ho, Fintype.card_fin]
  have h1 := tot8 (n := 6 * m + 1) (by omega) (by omega) (by omega)
  have h3 := Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd (⟨2, by ring⟩ : 6 * m + 1 ∣ m * 12 + 2))
  omega

theorem o1_e7 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₇ W) (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (w : W) (x : ROTHOM.VC (Fin 7)) (r : ℂ) (hx : x ≠ 0) (hr : IsPrimitiveRoot r (m * χ.order + 2)) :
    LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x ≠ r • x := by
  have ho := L85Row.TE7.order cs χ
  refine no_eig cs χ m (L101EIG.cart_of (by intro i; fin_cases i <;> decide) (L101EIG.cart _) fun _ _ => rfl) (by rw [ho]; omega) ?_ w x r hx hr
  rw [ho, Fintype.card_fin]
  have hD : 8 ≤ (m * 18 + 2).totient := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 := tot8 (n := 18 * k + 1) (by omega) (by omega) (by omega)
      exact h1.trans (Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd ⟨2, by rw [hk]; ring⟩))
    · have h1 := tot8' (n := 9 * k + 5) (by omega) (by omega)
      rwa [show 4 * (9 * k + 5) = m * 18 + 2 by omega] at h1
  omega

/-- **ODDE67 (`E₆` and `E₇`, odd `m ≥ 3`)**, relative to Jacobinski's theorem (cited) and the three named hypotheses ODDPLANES, TRACEREAL, ODDEICHALL. O1PLANES is proved here, without Springer's theorem. -/
theorem odde67 (hJac : JacobinskiSFC.{0}) (h1 : ODDPLANES) (h3 : TRACEREAL) (h4 : ODDEICHALL) : ODDEQ CoxeterMatrix.E₆ ∧ ODDEQ CoxeterMatrix.E₇ := by
  constructor
  · intro W _ _ cs χ m hm ho A hA _ E _ _ _ _ _ L hL f _ hf nd
    have ho2 := L85Row.TE6.order cs χ
    have hD : m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ) := by rw [ho2]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hre : ∀ H : Subgroup (GD χ m), 3 ≤ ds H → L101EIG.IsRealSp (FS H) := fun H hd => by
      by_contra h
      exact absurd (hd.trans (L101EIG.unitProof_L101EIG.1 W cs χ m ∅ (Hp H) h)) (by norm_num)
    exact oddequivred_trace A hJac hA L85Row.TE6.irr (by omega) hL hf nd
      (fun H hc hd => h1 _ W _ cs L85Row.TE6.irr χ m (by omega) ho A hA E L hL f hf nd H hc hd (o1_core (o1_e6 W cs χ m hm) (by omega) hD hL hf nd H hd))
      (fun H hc hd => h4 _ W _ cs L85Row.TE6.irr (by simp) χ m hm ho A hA H hc (hre H hd) hd) fun H hc hd => h3 _ W _ cs L85Row.TE6.irr χ m hm ho A hA H hc (hre H hd) hd
  · intro W _ _ cs χ m hm ho A hA _ E _ _ _ _ _ L hL f _ hf nd
    have ho2 := L85Row.TE7.order cs χ
    have hD : m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ) := by rw [ho2]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hre : ∀ H : Subgroup (GD χ m), 3 ≤ ds H → L101EIG.IsRealSp (FS H) := fun H hd => by
      by_contra h
      exact absurd (hd.trans (L101EIG.unitProof_L101EIG.2.1 W cs χ m ∅ (Hp H) h)) (by norm_num)
    exact oddequivred_trace A hJac hA L85Row.TE7.irr (by omega) hL hf nd
      (fun H hc hd => h1 _ W _ cs L85Row.TE7.irr χ m (by omega) ho A hA E L hL f hf nd H hc hd (o1_core (o1_e7 W cs χ m hm) (by omega) hD hL hf nd H hd))
      (fun H hc hd => h4 _ W _ cs L85Row.TE7.irr (by simp) χ m hm ho A hA H hc (hre H hd) hd) fun H hc hd => h3 _ W _ cs L85Row.TE7.irr χ m hm ho A hA H hc (hre H hd) hd

end Fr1G3

end

end PO1

section PE8


noncomputable section

namespace Fr1G3

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex

open scoped MonoidAlgebra

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- (O2) and (O3') at the fixed spaces of dimension at least 3 that are not real, for `E₈` and odd `m ≥ 3`. A named hypothesis here. -/
def E8COMPLEX : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m → ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)]
  (H : Subgroup (GD χ m)), Cl H → ¬ L101EIG.IsRealSp (FS H) → 3 ≤ ds H → NoQuaternionFactor (Nq H) (KE A H) ∧ traceIdeal ℤ[Nq H] (KE A H) = ⊤

/-- **`E₈`, odd `m ≥ 3`**, relative to the named inputs. -/
theorem odde8 (hJac : JacobinskiSFC.{0}) (hSp : SpringerEigen) (h1 : ODDPLANES) (h3 : TRACEREAL) (h4 : ODDEICHALL) (h5 : E8COMPLEX) : ODDEQ CoxeterMatrix.E₈ := by
  intro W _ _ cs χ m hm ho A hA _ E _ _ _ _ _ L hL f _ hf nd
  have ho2 := L85Row.TE8.order cs χ
  have hD : m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ) := by rw [ho2]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have irr : IsIrreducible CoxeterMatrix.E₈ := L85Row.TE8.irr
  refine oddequivred_trace A hJac hA irr (by omega) hL hf nd
    (fun H hc hd => h1 _ W _ cs irr χ m (by omega) ho A hA E L hL f hf nd H hc hd (o1planes hSp _ W _ cs irr (by simp) χ m hm ho hD E L hL f hf nd H hc hd)) (fun H hc hd => ?_) fun H hc hd => ?_
  · by_cases hr : L101EIG.IsRealSp (FS H)
    · exact h4 _ W _ cs irr (by simp) χ m hm ho A hA H hc hr hd
    · exact (h5 W cs χ m hm ho A hA H hc hr hd).1
  · by_cases hr : L101EIG.IsRealSp (FS H)
    · exact h3 _ W _ cs irr χ m hm ho A hA H hc hr hd
    · exact (h5 W cs χ m hm ho A hA H hc hr hd).2

end Fr1G3

end

end PE8
