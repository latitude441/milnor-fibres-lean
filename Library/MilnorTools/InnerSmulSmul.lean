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
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.HeqOfHomotopic
public import Library.MilnorTools.MemFilterAny
public import Library.ThirdParty.Topology.Homotopy.Extension.Ball
public import Mathlib

@[expose] public section

/-!
# Levels of invariant forms: finite models, fixed sets, and the correction of equivariant maps

HAND PROOF. `G` is a finite group with a unitary action on `E`, `f` an invariant form of degree `D`, nondegenerate: `df ≠ 0` outside `0`.
(1) `lv_om`: the level `f = 1` is equivalent, with the action, to the part `Re f > 0` of the unit sphere; normalize, and go back with `x ↦ f(x)^(-1/D) x`.
(2) `push_unif`, `om_cmp`, `om_pencil`: on the sphere a small step along the gradient of `f` raises `Re(f + z g)` by a fixed amount for all small `z`. So the pushes compare the sets `Re > 0` for `f` and `f + z g`, and two pushes are homotopic to the identity. `bad_fin`: the pencil `p + z q` has finitely many degenerate members; in a high degree each polynomial is a combination of the derivatives of `p`, and a bad `z` gives an eigenvalue `-1/z` of one linear map. `om_same`: the complement of a finite set in `ℂ` is connected, so any two nondegenerate forms of one degree have equivalent levels.
(3) `Dat.model`, `dat_ex`, `open_model`: an invariant open set `Φ > 0` in a permutation space, bounded and with a regular boundary, is equivalent to a finite invariant complex on a fine lattice. The maps are the partition of unity by hat functions, the linear map back, and a push along the gradient; `Dat.ok2` shows that the homotopy stays near positive lattice points, by a large barycentric weight for short pushes and by the growth of `Φ` for long ones. `Ph_reg`, `Ph_om`, `lv_model`: the level is of this kind.
(4) `split_ker`, `stfree_quot`, `rP_stfree`: exact sequences of lattices over `ℤ[N]` split when the kernel is stably free, so the relative groups `H_i(Y, Y^(i-1))` are stably free, by induction from the top dimension. `top_alg_x`, `exists_delta_x`: a map of top homology groups that is a stable isomorphism is corrected to an isomorphism by a map on the cellular chains; this uses the cancellation from the hypothesis `JacobinskiSFC`. `realize'`: the correction is realized by a change of the map on the top cells. `core_x`, `conestable_x`, `stage_x`: so an equivariant map on the part with stabilizers extends to an equivariant homotopy equivalence, by the homology criterion for simply connected spaces.
(5) `rhep`, `nhep`: equivariant homotopy extension over free cells. `stage_open'`, `low1`, `fin2`, `low2t`: the stages for a subgroup whose fixed set equals a smaller one, for fixed sets of dimension one (finite free sets with the same number of orbits) and for dimension two (paths at the finitely many points with a stabilizer, then homotopy extension).
(6) The part `Cv`: on the curve `z^b w + z w^b = 1` the coordinate `α = z^b w` avoids `0` and `1`. `T` moves a point to the fibre over another value in the same closed half plane, by logarithms, and it commutes with the action (`T_act`). This file gives the finite graph `KG` with the action and the weights `lam`, `lc`, not yet its equivalence with the curve.
(7) `rs_nd`, `fx_lv`, `lv_wed`, `lv_emp`, `lv_fin`: at a fixed point the gradient is fixed, so the restriction of `f` to a fixed space is nondegenerate. By (2) the fixed set of the level is the level of the Fermat form, a wedge of `(t+1)^d` spheres of dimension `d - 1`, `d` the dimension of the fixed space; it is empty for `d = 0` and finite for `d = 1`. The last part gives the sum-zero space of the symmetric group and the restriction of equivalences to fixed sets.

FIDELITY. This is a support file. It states no printed result. The theorems of (4) take Jacobinski's theorem as the named hypothesis `JacobinskiSFC`; it is not proved here.
-/

noncomputable section PartTA

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace N3RATL

open Metric N3REC Topology Set

open scoped unitInterval

/-- a unitary action -/
class UA (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] : Prop where
  comm : ∀ (g : G) (c : ℂ) (x : E), g • (c • x) = c • (g • x)
  nrm : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖

/-- an invariant function -/
class Iv (G : Type) {E : Type} [Group G] [NormedAddCommGroup E] [DistribMulAction G E] (f : E → ℂ) : Prop where
  inv : ∀ (g : G) (x : E), f (g • x) = f x

/-- a differentiable homogeneous function of degree `D` -/
structure IsF {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : ℕ) (f : E → ℂ) : Prop where
  cd : ContDiff ℂ 1 f
  hom : ∀ (c : ℂ) x, f (c • x) = c ^ D * f x

def Om {E : Type} [NormedAddCommGroup E] (f : E → ℂ) : Type := {x : E // ‖x‖ = 1 ∧ 0 < (f x).re}

/-- the level `f = 1` -/
def Lv {E : Type} (f : E → ℂ) : Type := {x : E // f x = 1}

instance {E : Type} [NormedAddCommGroup E] (f : E → ℂ) : TopologicalSpace (Om f) := instTopologicalSpaceSubtype

instance {E : Type} [TopologicalSpace E] (f : E → ℂ) : TopologicalSpace (Lv f) := instTopologicalSpaceSubtype

section

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E]

theorem iv_eq (f : E → ℂ) [Iv G f] (g : G) (x : E) : f (g • x) = f x := Iv.inv g x

instance omAct [UA G E] (f : E → ℂ) [Iv G f] : MulAction G (Om f) where
  smul g x := ⟨g • x.1, by rw [UA.nrm]; exact x.2.1, (iv_eq f g x.1).symm ▸ x.2.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.1)

instance lvAct (f : E → ℂ) [Iv G f] : MulAction G (Lv f) where
  smul g x := ⟨g • x.1, (iv_eq f g x.1).trans x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.1)

theorem smul_real [UA G E] (g : G) (r : ℝ) (x : E) : g • (r • x) = r • (g • x) := by
  rw [← Complex.coe_smul r x, UA.comm, Complex.coe_smul]

/-- normalization -/
def nm (x : E) : E := (‖x‖⁻¹ : ℝ) • x

theorem nm_norm {x : E} (h : x ≠ 0) : ‖nm x‖ = 1 := by
  unfold nm; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem nm_one {x : E} (h : ‖x‖ = 1) : nm x = x := by unfold nm; rw [h, inv_one, one_smul]

theorem nm_smul [UA G E] (g : G) (x : E) : nm (g • x) = g • nm x := by unfold nm; rw [UA.nrm, smul_real]

theorem nm_cont {A : Type} [TopologicalSpace A] {f : A → E} (hf : Continuous f) (h : ∀ a, f a ≠ 0) : Continuous fun a => nm (f a) :=
  (hf.norm.inv₀ fun a => norm_ne_zero_iff.2 (h a)).smul hf

variable {D : ℕ} {f : E → ℂ}

theorem IsF.homR (hf : IsF D f) (r : ℝ) (x : E) : f (r • x) = ((r ^ D : ℝ) : ℂ) * f x := by
  rw [← Complex.coe_smul r x, hf.hom]; push_cast; rfl

theorem IsF.zero (hf : IsF D f) (hD : 1 ≤ D) : f 0 = 0 := by
  have := hf.hom 0 0; rwa [smul_zero, zero_pow (by omega), zero_mul] at this

theorem IsF.ne (hf : IsF D f) (hD : 1 ≤ D) {x : E} (h : 0 < (f x).re) : x ≠ 0 := by
  rintro rfl; rw [hf.zero hD] at h; exact lt_irrefl _ h

theorem IsF.nm_re (hf : IsF D f) (hD : 1 ≤ D) {x : E} (h : 0 < (f x).re) : ‖nm x‖ = 1 ∧ 0 < (f (nm x)).re := by
  refine ⟨nm_norm (hf.ne hD h), ?_⟩
  unfold nm
  rw [hf.homR, Complex.re_ofReal_mul]
  exact mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 (hf.ne hD h))) _) h

/-- the field `u` raises the real part of `F` on the sphere -/
structure PushOK (F : E → ℂ) (u : E → E) (τ η : ℝ) : Prop where
  up : ∀ x : E, ‖x‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1, (F x).re + s * η ≤ (F (x + (s * τ) • u x)).re

/-- the pushed point -/
def ps (u : E → E) (τ s : ℝ) (x : E) : E := nm (x + (s * τ) • u x)

theorem ps_zero (u : E → E) (τ : ℝ) {x : E} (h : ‖x‖ = 1) : ps u τ 0 x = x := by unfold ps; rw [zero_mul, zero_smul, add_zero, nm_one h]

theorem ps_smul [UA G E] {u : E → E} (hu : ∀ (g : G) x, u (g • x) = g • u x) (τ s : ℝ) (g : G) (x : E) : ps u τ s (g • x) = g • ps u τ s x := by
  unfold ps; rw [hu, ← smul_real, ← smul_add, nm_smul]

theorem ps_pos {F : E → ℂ} (hF : IsF D F) (hD : 1 ≤ D) {u : E → E} {τ η : ℝ} (P : PushOK F u τ η) {x : E} (hx : ‖x‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < (F x).re + s * η) :
    ‖ps u τ s x‖ = 1 ∧ 0 < (F (ps u τ s x)).re := hF.nm_re hD (lt_of_lt_of_le h (P.up x hx s hs))

theorem ps_cont {F : E → ℂ} (hF : IsF D F) (hD : 1 ≤ D) {u : E → E} (cu : Continuous u) {τ η : ℝ} (P : PushOK F u τ η) {A : Type} [TopologicalSpace A] {x : A → E} {s : A → ℝ}
    (cx : Continuous x) (cs : Continuous s) (hx : ∀ a, ‖x a‖ = 1) (hs : ∀ a, s a ∈ Icc (0 : ℝ) 1) (h : ∀ a, 0 < (F (x a)).re + s a * η) : Continuous fun a => ps u τ (s a) (x a) :=
  nm_cont (cx.add ((cs.mul continuous_const).smul (cu.comp cx))) fun a => hF.ne hD (lt_of_lt_of_le (h a) (P.up _ (hx a) _ (hs a)))

/-- two pushes in a row are homotopic to the identity -/
theorem ps_ho [UA G E] {F : E → ℂ} [Iv G F] (hF : IsF D F) (hD : 1 ≤ D) {u : E → E} (cu : Continuous u) (hu : ∀ (g : G) x, u (g • x) = g • u x) {τ η : ℝ} (hη : 0 ≤ η)
    (P : PushOK F u τ η) (k : C(Om F, Om F)) (hk : ∀ x, (k x).1 = ps u τ 1 (ps u τ 1 x.1)) : GHo G (ContinuousMap.id (Om F)) k := by
  have h1 : ∀ p : I × Om F, 0 < (F p.2.1).re + p.1.1 * η := fun p => add_pos_of_pos_of_nonneg p.2.2.2 (mul_nonneg p.1.2.1 hη)
  have h2 : ∀ p : I × Om F, _ := fun p => ps_pos hF hD P p.2.2.1 p.1.2 (h1 p)
  have h3 : ∀ p : I × Om F, _ := fun p => ps_pos hF hD P (h2 p).1 p.1.2 (add_pos_of_pos_of_nonneg (h2 p).2 (mul_nonneg p.1.2.1 hη))
  have c1 : Continuous fun p : I × Om F => ps u τ p.1.1 p.2.1 := ps_cont hF hD cu P (continuous_subtype_val.comp continuous_snd) (continuous_subtype_val.comp continuous_fst) (fun p => p.2.2.1) (fun p => p.1.2) h1
  have c2 : Continuous fun p : I × Om F => ps u τ p.1.1 (ps u τ p.1.1 p.2.1) := ps_cont hF hD cu P c1 (continuous_subtype_val.comp continuous_fst) (fun p => (h2 p).1) (fun p => p.1.2)
    fun p => add_pos_of_pos_of_nonneg (h2 p).2 (mul_nonneg p.1.2.1 hη)
  refine ⟨⟨⟨fun p => ⟨_, h3 p⟩, c2.subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, fun g t x => Subtype.ext ?_⟩
  · change ps u τ 0 (ps u τ 0 x.1) = x.1
    rw [ps_zero u τ x.2.1, ps_zero u τ x.2.1]
  · exact (hk x).symm
  · change ps u τ t.1 (ps u τ t.1 (g • x.1)) = g • ps u τ t.1 (ps u τ t.1 x.1)
    rw [ps_smul hu, ps_smul hu]

/-- **Comparison** of two functions with one push. -/
theorem om_cmp [UA G E] {F F' : E → ℂ} [Iv G F] [Iv G F'] (hF : IsF D F) (hF' : IsF D F') (hD : 1 ≤ D) {u : E → E} (cu : Continuous u) (hu : ∀ (g : G) x, u (g • x) = g • u x) {τ η : ℝ}
    (hη : 0 ≤ η) (P : PushOK F u τ η) (P' : PushOK F' u τ η) (hd : ∀ x : E, ‖x‖ = 1 → |(F x).re - (F' x).re| < η) : GEquiv G (Om F) (Om F') := by
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a1 : ∀ x : Om F, 0 < (F' x.1).re + 1 * η := fun x => by have := abs_lt.1 (hd x.1 x.2.1); have := x.2.2; linarith
  have a2 : ∀ x : Om F', 0 < (F x.1).re + 1 * η := fun x => by have := abs_lt.1 (hd x.1 x.2.1); have := x.2.2; linarith
  let k : C(Om F, Om F') := ⟨fun x => ⟨ps u τ 1 x.1, ps_pos hF' hD P' x.2.1 o1 (a1 x)⟩, (ps_cont hF' hD cu P' continuous_subtype_val continuous_const (fun x => x.2.1) (fun _ => o1) a1).subtype_mk _⟩
  let k' : C(Om F', Om F) := ⟨fun x => ⟨ps u τ 1 x.1, ps_pos hF hD P x.2.1 o1 (a2 x)⟩, (ps_cont hF hD cu P continuous_subtype_val continuous_const (fun x => x.2.1) (fun _ => o1) a2).subtype_mk _⟩
  exact ⟨k, k', fun g x => Subtype.ext (ps_smul hu τ 1 g x.1), fun g x => Subtype.ext (ps_smul hu τ 1 g x.1), (ps_ho hF hD cu hu hη P (k'.comp k) fun x => rfl).symm,
    (ps_ho hF' hD cu hu hη P' (k.comp k') fun x => rfl).symm⟩

theorem cpow_re {c : ℂ} (hc : 0 < c.re) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < (c ^ (t : ℂ)).re := by
  have hne : c ≠ 0 := by rintro rfl; exact lt_irrefl _ hc
  have ha : |c.arg| < Real.pi / 2 := by rw [Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl hc
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_))
  rw [Complex.im_mul_ofReal, Complex.log_im, abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg c.arg]

theorem cpow_D {c : ℂ} (hc : 0 < c.re) (hD : 1 ≤ D) (s : ℝ) : (c ^ (((-(s / D) : ℝ)) : ℂ)) ^ D * c = c ^ (((1 - s : ℝ)) : ℂ) := by
  have hne : c ≠ 0 := by rintro rfl; exact lt_irrefl _ hc
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [← Complex.cpow_nat_mul]
  nth_rewrite 2 [← Complex.cpow_one c]
  rw [← Complex.cpow_add _ _ hne]
  congr 1
  push_cast; field_simp; ring

/-- **The level is equivalent to the positive part of the sphere.** -/
theorem lv_om [UA G E] [Iv G f] (hf : IsF D f) (hD : 1 ≤ D) : GEquiv G (Lv f) (Om f) := by
  have cf := hf.cd.continuous
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have p1 : ∀ x : Lv f, 0 < (f x.1).re := fun x => by rw [x.2]; exact one_pos
  have q1 : ∀ x : Om f, f ((f x.1) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • x.1) = 1 := fun x => by rw [hf.hom, cpow_D x.2.2 hD]; simp
  have cw : ∀ {A : Type} [TopologicalSpace A] {x : A → Om f} {s : A → ℝ}, Continuous x → Continuous s → Continuous fun a => (f (x a).1) ^ (((-(s a / D : ℝ) : ℝ)) : ℂ) • (x a).1 := by
    intro A _ x s cx cs
    have c1 : Continuous fun a => (x a).1 := continuous_subtype_val.comp cx
    refine Continuous.smul (Continuous.cpow (cf.comp c1) (Complex.continuous_ofReal.comp ((cs.div_const _).neg)) fun a => Or.inl (x a).2.2) c1
  let k : C(Lv f, Om f) := ⟨fun x => ⟨nm x.1, hf.nm_re hD (p1 x)⟩, (nm_cont continuous_subtype_val fun x => hf.ne hD (p1 x)).subtype_mk _⟩
  let k' : C(Om f, Lv f) := ⟨fun x => ⟨_, q1 x⟩, (cw continuous_id continuous_const).subtype_mk _⟩
  have r1 : ∀ p : I × Om f, 0 < (f ((f p.2.1) ^ (((-(p.1.1 / D : ℝ) : ℝ)) : ℂ) • p.2.1)).re := fun p => by
    rw [hf.hom, cpow_D p.2.2.2 hD]; exact cpow_re p.2.2.2 (by linarith [p.1.2.2]) (by linarith [p.1.2.1])
  refine ⟨k, k', fun g x => Subtype.ext (nm_smul g x.1), fun g x => Subtype.ext ?_, ?_, ?_⟩
  · change (f (g • x.1)) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • (g • x.1) = g • ((f x.1) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • x.1)
    rw [iv_eq f g x.1, UA.comm]
  · have e : k'.comp k = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun x => Subtype.ext ?_
      change (f (nm x.1)) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • nm x.1 = x.1
      have hx : 0 < ‖x.1‖ := norm_pos_iff.2 (hf.ne hD (p1 x))
      have e1 : f (nm x.1) = (((‖x.1‖⁻¹) ^ D : ℝ) : ℂ) := by unfold nm; rw [hf.homR, x.2, mul_one]
      rw [e1, ← Complex.ofReal_cpow (by positivity), Complex.coe_smul, Real.rpow_neg (by positivity), one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega), inv_inv]
      unfold nm
      rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
    rw [e]
    exact ⟨ContinuousMap.Homotopy.refl _, fun g t x => rfl⟩
  · refine GHo.symm ⟨⟨⟨fun p => ⟨_, hf.nm_re hD (r1 p)⟩, (nm_cont (cw continuous_snd (continuous_subtype_val.comp continuous_fst)) fun p => hf.ne hD (r1 p)).subtype_mk _⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, fun g t x => Subtype.ext ?_⟩
    · change nm ((f x.1) ^ (((-((0 : ℝ) / D : ℝ) : ℝ)) : ℂ) • x.1) = x.1
      rw [zero_div, neg_zero, Complex.ofReal_zero, Complex.cpow_zero, one_smul, nm_one x.2.1]
    · rfl
    · change nm ((f (g • x.1)) ^ (((-(t.1 / D : ℝ) : ℝ)) : ℂ) • (g • x.1)) = g • nm ((f x.1) ^ (((-(t.1 / D : ℝ) : ℝ)) : ℂ) • x.1)
      rw [iv_eq f g x.1, ← UA.comm, nm_smul]

end

section grad

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E]

/-- the gradient -/
def gr (f : E → ℂ) (x : E) : E := (InnerProductSpace.toDual ℂ E).symm (fderiv ℂ f x)

theorem gr_inner (f : E → ℂ) (x h : E) : inner ℂ (gr f x) h = fderiv ℂ f x h := InnerProductSpace.toDual_symm_apply

theorem gr_self (f : E → ℂ) (x : E) : (fderiv ℂ f x (gr f x)).re = ‖gr f x‖ ^ 2 := by
  rw [← gr_inner, inner_self_eq_norm_sq_to_K]; norm_cast

theorem gr_ne {f : E → ℂ} {x : E} (h : fderiv ℂ f x ≠ 0) : gr f x ≠ 0 := fun h' => h ((LinearIsometryEquiv.map_eq_zero_iff _).1 h')

/-- the isometry of a group element -/
def lin [UA G E] (g : G) : E →L[ℂ] E := LinearMap.toContinuousLinearMap { toFun := fun x => g • x, map_add' := smul_add g, map_smul' := fun c x => UA.comm g c x }

theorem inner_smul_smul [UA G E] (g : G) (x y : E) : inner ℂ (g • x) (g • y) = (inner ℂ x y : ℂ) :=
  (LinearMap.norm_map_iff_inner_map_map (lin (E := E) g)).1 (fun x => UA.nrm g x) x y

theorem fd_smul [UA G E] {f : E → ℂ} [Iv G f] (hd : Differentiable ℂ f) (g : G) (x h : E) : fderiv ℂ f (g • x) (g • h) = fderiv ℂ f x h := by
  have e : f = f ∘ lin g := funext fun x => (Iv.inv g x).symm
  have h1 : HasFDerivAt (f ∘ lin g) ((fderiv ℂ f (g • x)).comp (lin g)) x := (hd (g • x)).hasFDerivAt.comp x (lin (E := E) g).hasFDerivAt
  rw [← e] at h1
  rw [h1.fderiv]; rfl

theorem gr_smul [UA G E] {f : E → ℂ} [Iv G f] (hd : Differentiable ℂ f) (g : G) (x : E) : gr f (g • x) = g • gr f x := by
  refine ext_inner_right ℂ fun h => ?_
  obtain ⟨h, rfl⟩ : ∃ h', h = g • h' := ⟨g⁻¹ • h, (smul_inv_smul g h).symm⟩
  rw [gr_inner, fd_smul hd, inner_smul_smul, gr_inner]

theorem gr_cont {f : E → ℂ} (hf : ContDiff ℂ 1 f) : Continuous (gr f) := (InnerProductSpace.toDual ℂ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- **The gradient push raises the real part**, uniformly in a small pencil. -/
theorem push_unif {f g : E → ℂ} (hf : ContDiff ℂ 1 f) (hg : ContDiff ℂ 1 g) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) :
    ∃ τ > 0, ∃ ε > 0, ∃ η > 0, ∀ z : ℂ, ‖z‖ < ε → PushOK (fun x => f x + z * g x) (gr f) τ η := by
  let Ψ : (ℂ × ℝ) × E → ℝ := fun p => (fderiv ℂ f (p.2 + p.1.2 • gr f p.2) (gr f p.2) + p.1.1 * fderiv ℂ g (p.2 + p.1.2 • gr f p.2) (gr f p.2)).re
  have cg := gr_cont hf
  have c0 : Continuous fun p : (ℂ × ℝ) × E => p.2 + p.1.2 • gr f p.2 := by fun_prop
  have cΨ : Continuous Ψ := by
    refine Complex.continuous_re.comp ((((hf.continuous_fderiv one_ne_zero).comp c0).clm_apply (cg.comp continuous_snd)).add ?_)
    exact (continuous_fst.comp continuous_fst).mul (((hg.continuous_fderiv one_ne_zero).comp c0).clm_apply (cg.comp continuous_snd))
  have K : IsCompact (sphere (0 : E) 1) := isCompact_sphere 0 1
  have sn : ∀ x ∈ sphere (0 : E) 1, x ≠ 0 := fun x hx => by rintro rfl; simp at hx
  obtain ⟨m, hm, hm'⟩ := K.exists_forall_le' (f := fun x => ‖gr f x‖ ^ 2) (cg.norm.pow 2).continuousOn (a := 0) fun x hx => pow_pos (norm_pos_iff.2 (gr_ne (nd x (sn x hx)))) 2
  have ev : ∀ᶠ p in 𝓝 ((0, 0) : ℂ × ℝ), ∀ x ∈ sphere (0 : E) 1, m / 2 < Ψ (p, x) := by
    refine K.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (cΨ.tendsto ((0, 0), x)).eventually_const_lt ?_
    change m / 2 < (fderiv ℂ f (x + (0 : ℝ) • gr f x) (gr f x) + 0 * fderiv ℂ g (x + (0 : ℝ) • gr f x) (gr f x)).re
    rw [zero_mul, add_zero, zero_smul, add_zero, gr_self]
    have := hm' x hx; linarith
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨δ / 2, by positivity, δ, hδ, δ / 2 * (m / 2), by positivity, fun z hz => ⟨fun x hx s hs => ?_⟩⟩
  have hx' : x ∈ sphere (0 : E) 1 := by simpa using hx
  let h' : ℝ → ℝ := fun s => (f (x + (s * (δ / 2)) • gr f x) + z * g (x + (s * (δ / 2)) • gr f x)).re
  have dl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + (s * (δ / 2)) • gr f x) ((δ / 2) • gr f x) s := fun s => by
    have := ((hasDerivAt_id s).mul_const (δ / 2)).smul_const (gr f x)
    simpa using this.const_add x
  have dh : ∀ s : ℝ, HasDerivAt h' (δ / 2 * Ψ ((z, s * (δ / 2)), x)) s := fun s => by
    have d1 := (((hf.differentiable one_ne_zero) (x + (s * (δ / 2)) • gr f x)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (dl s)
    have d2 := (((hg.differentiable one_ne_zero) (x + (s * (δ / 2)) • gr f x)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (dl s)
    have d3 := (d1.add (d2.const_mul z))
    have d4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s d3
    refine d4.congr_deriv ?_
    change (fderiv ℂ f _ ((δ / 2 : ℝ) • gr f x) + z * fderiv ℂ g _ ((δ / 2 : ℝ) • gr f x)).re = _
    have e : ∀ (L : E →L[ℂ] ℂ) (v : E), L ((δ / 2 : ℝ) • v) = ((δ / 2 : ℝ) : ℂ) * L v := fun L v => by rw [← Complex.coe_smul (δ / 2) v, map_smul, smul_eq_mul]
    rw [e, e, mul_left_comm, ← mul_add, Complex.re_ofReal_mul]
  have key := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := h') (C := δ / 2 * (m / 2)) (fun s _ => (dh s).continuousAt.continuousWithinAt)
    (fun s _ => (dh s).differentiableAt.differentiableWithinAt) (fun s hs' => by
      rw [(dh s).deriv]
      rw [interior_Icc] at hs'
      refine mul_le_mul_of_nonneg_left (h (y := (z, s * (δ / 2))) ?_ x hx').le (by positivity)
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hz, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs'.1.le (by positivity))]
      nlinarith [hs'.1, hs'.2]) 0 ⟨le_rfl, zero_le_one⟩ s hs hs.1
  have e0 : h' 0 = (f x + z * g x).re := by simp [h']
  rw [e0] at key
  change (f x + z * g x).re + s * (δ / 2 * (m / 2)) ≤ h' s
  linarith

/-- **Local constancy** along a pencil. -/
theorem om_pencil [UA G E] {D : ℕ} (hD : 1 ≤ D) {f g : E → ℂ} [Iv G f] (hf : IsF D f) (hg : IsF D g) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) :
    ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε → ∀ (_ : Iv G fun x => f x + z * g x), GEquiv G (Om f) (Om fun x => f x + z * g x) := by
  obtain ⟨τ, hτ, ε, hε, η, hη, h⟩ := push_unif hf.cd hg.cd nd
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hg.cd.continuous.continuousOn
  have hC1 : 0 < |C| + 1 := by positivity
  refine ⟨min ε (η / (|C| + 1)), lt_min hε (by positivity), fun z hz _ => ?_⟩
  have h0 : PushOK f (gr f) τ η := by have := h 0 (by simpa using hε); simpa using this
  have iz : IsF D fun x => f x + z * g x := ⟨hf.cd.add (contDiff_const.mul hg.cd), fun c x => by rw [hf.hom, hg.hom]; ring⟩
  refine om_cmp hf iz hD (gr_cont hf.cd) (fun g x => gr_smul (hf.cd.differentiable one_ne_zero) g x) hη.le h0 (h z (lt_of_lt_of_le hz (min_le_left _ _))) fun x hx => ?_
  rw [Complex.add_re, sub_add_cancel_left, abs_neg]
  refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
  rw [norm_mul]
  have h1 := hC x (by simpa using hx)
  have h2 := (lt_div_iff₀ hC1).1 (lt_of_lt_of_le hz (min_le_right _ _))
  have h3 := le_abs_self C
  nlinarith [norm_nonneg z, norm_nonneg (g x)]

end grad

end N3RATL

end PartTA

noncomputable section PartTB

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace N3RATL

open Metric N3REC Topology Set MvPolynomial N3LAST

theorem comp_sum {n t : ℕ} (a : ℕ) (v r : Fin n → Po n) (hr : ∀ i, (r i).IsHomogeneous t) (x : Fin n → ℂ) (hx : ∀ i, eval x (r i) = 0) :
    eval x (homogeneousComponent (a + t) (∑ i, v i * r i)) = 0 := by
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm, FCKOSZ.comp_mul (r i) (v i) (hr i) a, map_mul, hx i, zero_mul]

/-- **A pencil with one good member has finitely many bad members.** -/
theorem bad_fin {n t : ℕ} {p q : Po n} (hp : p.IsHomogeneous (t + 1)) (hq : q.IsHomogeneous (t + 1)) (h : OnlyZero (grad p)) : {z : ℂ | ¬ OnlyZero (grad (p + C z * q))}.Finite := by
  obtain ⟨N, hN⟩ := high_mem (Ideal.span (Set.range (grad p))) fun x hx => h x fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩)
  let B := homogeneousSubmodule (Fin n) ℂ (N + 1 + t)
  have : Module.Finite ℂ B := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Fin n) ℂ _)
  have h1 : ∀ b : B, ∃ v : Fin n → Po n, ∑ i, v i * grad p i = b.1 := fun b => by
    have := hN (N + 1 + t) (by omega) b.1 b.2
    rwa [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at this
  let bs := Module.Free.chooseBasis ℂ B
  choose v hv using h1
  let σ : B →ₗ[ℂ] (Fin n → Po n) := bs.constr ℂ fun j => v (bs j)
  let Φ : (Fin n → Po n) → (Fin n → Po n) →ₗ[ℂ] Po n := fun r =>
    { toFun := fun v => ∑ i, v i * r i
      map_add' := fun v w => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [Pi.smul_apply, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have hσ : ∀ b : B, ∑ i, σ b i * grad p i = b.1 := by
    have : (Φ (grad p)).comp σ = B.subtype := bs.ext fun j => by
      change ∑ i, σ (bs j) i * grad p i = _
      simp only [σ, Module.Basis.constr_basis]; exact hv _
    exact fun b => LinearMap.congr_fun this b
  let M : B →ₗ[ℂ] B := LinearMap.codRestrict B ((homogeneousComponent (N + 1 + t)).comp ((Φ (grad q)).comp σ)) fun b => homogeneousComponent_mem _ _
  have hM : ∀ b : B, (M b).1 = homogeneousComponent (N + 1 + t) (∑ i, σ b i * grad q i) := fun b => rfl
  refine ((Module.End.finite_hasEigenvalue (f := M)).image fun μ => -μ⁻¹).subset fun z hz => ?_
  have hz' : ∃ x : Fin n → ℂ, (∀ i, eval x (grad (p + C z * q) i) = 0) ∧ x ≠ 0 := by
    by_contra h'; push Not at h'; exact hz h'
  obtain ⟨x, hx, hx0⟩ := hz'
  have hg : ∀ i, grad (p + C z * q) i = grad p i + C z * grad q i := fun i => by unfold grad; rw [map_add, pderiv_C_mul]
  have z0 : z ≠ 0 := by
    rintro rfl
    exact hx0 (h x fun i => by have := hx i; rwa [hg, C_0, zero_mul, add_zero] at this)
  have key : ∀ b : B, eval x (b.1 + z • (M b).1) = 0 := fun b => by
    have h2 : b.1 + z • (M b).1 = homogeneousComponent (N + 1 + t) (∑ i, σ b i * grad (p + C z * q) i) := by
      rw [hM, ← map_smul]
      nth_rewrite 1 [(homogeneousComponent_eq_self b.2).symm]
      rw [← map_add]
      congr 1
      nth_rewrite 1 [← hσ b]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg, smul_eq_C_mul]; ring
    rw [h2]
    exact comp_sum (N + 1) _ _ (fun i => grad_homog (hp.add (by have := (isHomogeneous_C (Fin n) z).mul hq; rwa [zero_add] at this)) i) x hx
  have ninj : ¬ Function.Injective (LinearMap.id + z • M : B →ₗ[ℂ] B) := fun hi => by
    have hs := LinearMap.injective_iff_surjective.1 hi
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    obtain ⟨b, hb⟩ := hs ⟨X j ^ (N + 1 + t), isHomogeneous_X_pow j _⟩
    have h3 := congrArg (fun b : B => eval x b.1) hb
    have h4 := key b
    change eval x (b.1 + z • (M b).1) = eval x (X j ^ (N + 1 + t)) at h3
    rw [h4, map_pow, eval_X] at h3
    exact pow_ne_zero _ hj h3.symm
  rw [← LinearMap.ker_eq_bot] at ninj
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ninj
  refine ⟨-z⁻¹, Module.End.hasEigenvalue_of_hasEigenvector (x := b) ⟨Module.End.mem_eigenspace_iff.2 ?_, hb0⟩, by change -(-z⁻¹)⁻¹ = z; rw [inv_neg, neg_neg, inv_inv]⟩
  have h5 : b + z • M b = 0 := LinearMap.mem_ker.1 hb
  have h6 : z • M b = -b := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h5
  rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_right_injective _ z0 |>.eq_iff]
  change z • (M b + z⁻¹ • b) = z • (0 : B)
  rw [smul_add, h6, smul_smul, mul_inv_cancel₀ z0, one_smul, neg_add_cancel, smul_zero]

section form

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable (E) in
/-- fixed coordinates -/
def crd : E ≃ₗ[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFun

/-- a polynomial form of degree `D` -/
def PolF (D : ℕ) (f : E → ℂ) : Prop := ∃ p : Po (Module.finrank ℂ E), p.IsHomogeneous D ∧ ∀ x, f x = eval (crd E x) p

/-- each homogeneous polynomial in linear functions is a form -/
theorem PolF.mk' {D n : ℕ} {p : Po n} (hp : p.IsHomogeneous D) (L : E →ₗ[ℂ] (Fin n → ℂ)) : PolF D fun x => eval (L x) p := by
  refine ⟨lsub (LinearMap.toMatrix' (L ∘ₗ (crd E).symm.toLinearMap)) p, lsub_homog _ hp, fun x => ?_⟩
  rw [eval_lsub, LinearMap.toMatrix'_mulVec]
  simp

theorem PolF.comp {D : ℕ} {f : E → ℂ} (hf : PolF D f) {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] (L : E' →ₗ[ℂ] E) : PolF D fun x => f (L x) := by
  obtain ⟨p, hp, h⟩ := hf
  have := PolF.mk' (E := E') hp ((crd E).toLinearMap ∘ₗ L)
  simpa [h] using this

theorem PolF.isF {D : ℕ} {f : E → ℂ} (hf : PolF D f) : IsF D f := by
  obtain ⟨p, hp, h⟩ := hf
  refine ⟨?_, fun c x => by rw [h, h, map_smul, homog_scale hp]⟩
  rw [show f = fun x => eval (crd E x) p from funext h]
  exact (AnalyticOnNhd.eval_linearMap (crd E).toLinearMap p).contDiff

/-- the derivative of a polynomial -/
theorem hasFD {n : ℕ} (p : Po n) (y : Fin n → ℂ) : HasFDerivAt (fun y : Fin n → ℂ => eval y p) (∑ i, eval y (pderiv i p) • (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ)) y := by
  have ap : ∀ (p : Po n) (v : Fin n → ℂ), (∑ i, eval y (pderiv i p) • (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ)) v = ∑ i, eval y (pderiv i p) * v i := fun p v => by
    rw [ContinuousLinearMap.sum_apply]; rfl
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine (((hasFDerivAt_const a y).congr_fderiv (ContinuousLinearMap.ext fun v => ?_))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => eval_C a)
    rw [ap]; simp
  | add p q hp hq =>
    refine ((hp.add hq).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => map_add (eval y) p q)
    rw [ContinuousLinearMap.add_apply, ap, ap, ap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
  | mul_X p j hp =>
    have h1 := hp.mul (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt
    refine (h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by change eval y (p * X j) = eval y p * y j; rw [map_mul, eval_X])
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ap, ap]
    have h2 : ∀ i, eval y (pderiv i (p * X j)) * v i = (if i = j then eval y p * v j else 0) + y j * (eval y (pderiv i p) * v i) := fun i => by
      rw [pderiv_mul, map_add, map_mul, map_mul, eval_X, pderiv_X]
      by_cases h : i = j
      · subst h; simp; ring
      · rw [Pi.single_eq_of_ne (fun h' => h h'.symm), if_neg h, map_zero]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), ← Finset.mul_sum]
    rfl

theorem fd_eq {f : E → ℂ} {p : Po (Module.finrank ℂ E)} (h : ∀ x, f x = eval (crd E x) p) (x v : E) : fderiv ℂ f x v = ∑ i, eval (crd E x) (pderiv i p) * crd E v i := by
  have h1 := (hasFD p (crd E x)).comp x (crd E).toLinearMap.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt f _ x := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall h)
  rw [h2.fderiv]
  simp

theorem nd_iff {f : E → ℂ} {p : Po (Module.finrank ℂ E)} (h : ∀ x, f x = eval (crd E x) p) : (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) ↔ OnlyZero (grad p) := by
  constructor
  · intro h1 y hy
    by_contra h0
    refine h1 ((crd E).symm y) (fun h' => h0 ((LinearEquiv.map_eq_zero_iff _).1 h')) (ContinuousLinearMap.ext fun v => ?_)
    rw [fd_eq h, LinearEquiv.apply_symm_apply]
    exact Finset.sum_eq_zero fun i _ => by have := hy i; unfold grad at this; rw [this, zero_mul]
  · intro h1 x hx h2
    refine hx ((LinearEquiv.map_eq_zero_iff (crd E)).1 (h1 _ fun i => ?_))
    have h3 := fd_eq h x ((crd E).symm (Pi.single i 1))
    rw [h2, LinearEquiv.apply_symm_apply] at h3
    unfold grad; simpa [Pi.single_apply] using h3.symm

variable {G : Type} [Group G] [DistribMulAction G E]

/-- **The level type does not depend on the form.** -/
theorem om_same [UA G E] {t : ℕ} {f g : E → ℂ} [Iv G f] [Iv G g] (hf : PolF (t + 1) f) (hg : PolF (t + 1) g) (nf : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (ng : ∀ x, x ≠ 0 → fderiv ℂ g x ≠ 0) :
    GEquiv G (Om f) (Om g) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  let d : E → ℂ := fun x => g x - f x
  let F : ℂ → E → ℂ := fun z x => f x + z * d x
  have iv : ∀ z, Iv G (F z) := fun z => ⟨fun a x => by change f _ + z * (g _ - f _) = _; rw [iv_eq f, iv_eq g]⟩
  have hd : PolF (t + 1) d := ⟨q - p, hq.sub hp, fun x => by change g x - f x = _; rw [ep, eq, map_sub]⟩
  have hF : ∀ z x, F z x = eval (crd E x) (p + C z * (q - p)) := fun z x => by change f x + z * (g x - f x) = _; rw [ep, eq]; simp
  have pF : ∀ z, PolF (t + 1) (F z) := fun z => ⟨_, hp.add (by have := (isHomogeneous_C (Fin (Module.finrank ℂ E)) z).mul (hq.sub hp); rwa [zero_add] at this), hF z⟩
  have e0 : F 0 = f := funext fun x => by change f x + 0 * _ = _; ring
  have e1 : F 1 = g := funext fun x => by change f x + 1 * (g x - f x) = _; ring
  have hc : ({z : ℂ | ¬ OnlyZero (grad (p + C z * (q - p)))}ᶜ : Set ℂ).Countable ∨ True := Or.inr trivial
  have hpc := ((bad_fin hp (hq.sub hp) ((nd_iff ep).1 nf)).countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have m : ∀ z, z ∈ ({z : ℂ | ¬ OnlyZero (grad (p + C z * (q - p)))}ᶜ : Set ℂ) ↔ ∀ x, x ≠ 0 → fderiv ℂ (F z) x ≠ 0 := fun z => by
    rw [nd_iff (hF z)]; simp only [mem_compl_iff]; exact not_not
  have key := hpc.induction₂ (fun z w => GEquiv G (Om (F z)) (Om (F w))) (fun z hz => by
      obtain ⟨ε, hε, h⟩ := om_pencil (G := G) (by omega : 1 ≤ t + 1) (pF z).isF hd.isF ((m z).1 hz)
      refine mem_nhdsWithin_of_mem_nhds (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun {w} hw => ?_⟩)
      have e : (fun x => F z x + (w - z) * d x) = F w := funext fun x => by change f x + z * d x + (w - z) * d x = f x + w * d x; ring
      have h' := h (w - z) (by rwa [← dist_eq_norm])
      have h2 : ∀ k : E → ℂ, (fun x => F z x + (w - z) * d x) = k → ∀ _ : Iv G k, GEquiv G (Om (F z)) (Om k) := by rintro _ rfl; exact h'
      exact h2 _ e (iv w))
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) ((m 0).2 (by rw [e0]; exact nf)) ((m 1).2 (by rw [e1]; exact ng))
  have h3 : ∀ a b : E → ℂ, F 0 = a → F 1 = b → ∀ (_ : Iv G a) (_ : Iv G b), GEquiv G (Om a) (Om b) := by rintro _ _ rfl rfl _ _; exact key
  exact h3 f g e0 e1 _ _

end form

end N3RATL

end PartTB

noncomputable section PartTC

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace N3RATL

open N3REC Topology Set HXP3T95HT

open scoped unitInterval

/-- the hat function -/
def hat (y : ℝ) (k : ℕ) : ℝ := max 0 (1 - |y - k|)

theorem hat_nonneg (y : ℝ) (k : ℕ) : 0 ≤ hat y k := le_max_left _ _

theorem hat_pos {y : ℝ} {k : ℕ} : 0 < hat y k ↔ |y - k| < 1 := by unfold hat; rw [lt_max_iff]; constructor <;> intro h <;> [skip; right] <;> [rcases h with h | h <;> linarith; linarith]

theorem hat_cont (k : ℕ) : Continuous fun y => hat y k := by unfold hat; fun_prop

theorem hat_two {M : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y + 1 ≤ M) (w : ℕ → ℝ) : ∑ k : Fin M, hat y k * w k = (1 - (y - ⌊y⌋₊)) * w ⌊y⌋₊ + (y - ⌊y⌋₊) * w (⌊y⌋₊ + 1) := by
  have f0 := Nat.floor_le h0
  have f1 := Nat.lt_floor_add_one y
  set n := ⌊y⌋₊
  rw [Fin.sum_univ_eq_sum_range (fun k => hat y k * w k) M]
  have e0 : hat y n = 1 - (y - n) := by unfold hat; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have e1 : hat y (n + 1) = y - n := by unfold hat; push_cast; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  have hz : ∀ k, k ≠ n → k ≠ n + 1 → hat y k = 0 := fun k h2 h3 => by
    refine max_eq_left ?_
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h4
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (n : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : n + 2 ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  have nM : n < M := by exact_mod_cast (by linarith : (n : ℝ) < M)
  by_cases h : n + 1 < M
  · rw [← Finset.sum_subset (s₁ := {n, n + 1}) (by intro k hk; simp at hk ⊢; omega) (fun k _ hk => by simp at hk; rw [hz k hk.1 hk.2, zero_mul]), Finset.sum_pair (by omega), e0, e1]
  · have h2 : M = n + 1 := by omega
    have h3 : y = n := by rw [h2] at h1; push_cast at h1; linarith
    rw [← Finset.sum_subset (s₁ := {n}) (by intro k hk; simp at hk ⊢; omega) (fun k hk hk' => by simp at hk hk'; rw [hz k hk' (by omega), zero_mul]), Finset.sum_singleton, e0]
    rw [h3]; simp

theorem hat_one {M : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y + 1 ≤ M) : ∑ k : Fin M, hat y k = 1 := by
  have := hat_two h0 h1 fun _ => 1; simp only [mul_one] at this; rw [this]; ring

theorem hat_id {M : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y + 1 ≤ M) : ∑ k : Fin M, hat y k * (k : ℕ) = y := by
  rw [hat_two h0 h1 fun k => (k : ℝ)]; push_cast; ring

/-- a point of the lattice -/
@[ext] structure La (ι : Type) (M : ℕ) where
  c : ι → Fin M

section la

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}

def laE : La ι M ≃ (ι → Fin M) := ⟨La.c, La.mk, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (La ι M) := Fintype.ofEquiv _ laE.symm

instance : DecidableEq (La ι M) := Classical.decEq _

/-- the hat of a lattice point -/
def lam (y : ι → ℝ) (v : La ι M) : ℝ := ∏ i, hat (y i) (v.c i)

theorem lam_nonneg (y : ι → ℝ) (v : La ι M) : 0 ≤ lam y v := Finset.prod_nonneg fun _ _ => hat_nonneg _ _

theorem lam_pos {y : ι → ℝ} {v : La ι M} : 0 < lam y v ↔ ∀ i, |y i - (v.c i : ℕ)| < 1 := by
  constructor
  · intro h i
    by_contra h1
    have : hat (y i) (v.c i) = 0 := (not_lt.1 (mt hat_pos.1 h1)).antisymm (hat_nonneg _ _)
    unfold lam at h; rw [Finset.prod_eq_zero (Finset.mem_univ i) this] at h; exact lt_irrefl _ h
  · exact fun h => Finset.prod_pos fun i _ => hat_pos.2 (h i)

theorem lam_cont (v : La ι M) : Continuous fun y : ι → ℝ => lam y v := continuous_finsetProd _ fun i _ => (hat_cont _).comp (continuous_apply i)

theorem lam_sum_prod (y : ι → ℝ) (w : ι → ℕ → ℝ) : ∑ v : La ι M, ∏ i, (hat (y i) (v.c i) * w i (v.c i)) = ∏ i, ∑ k : Fin M, hat (y i) k * w i k := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Equiv.sum_comp laE fun c : ι → Fin M => ∏ i, (hat (y i) (c i) * w i (c i))

theorem lam_one {y : ι → ℝ} (h : ∀ i, 0 ≤ y i ∧ y i + 1 ≤ M) : ∑ v : La ι M, lam y v = 1 := by
  have := lam_sum_prod (M := M) y fun _ _ => 1
  simp only [mul_one] at this
  exact this.trans (Finset.prod_eq_one fun i _ => hat_one (h i).1 (h i).2)

theorem lam_id {y : ι → ℝ} (h : ∀ i, 0 ≤ y i ∧ y i + 1 ≤ M) (j : ι) : ∑ v : La ι M, lam y v * (v.c j : ℕ) = y j := by
  have h1 := lam_sum_prod (M := M) y fun i k => if i = j then (k : ℝ) else 1
  have h2 : ∀ v : La ι M, ∏ i, (hat (y i) (v.c i) * if i = j then ((v.c i : ℕ) : ℝ) else 1) = lam y v * (v.c j : ℕ) := fun v => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j fun i => ((v.c i : ℕ) : ℝ), if_pos (Finset.mem_univ j)]; rfl
  rw [Finset.sum_congr rfl fun v _ => h2 v] at h1
  rw [h1, Finset.prod_eq_single j (fun i _ hi => by simp only [if_neg hi, mul_one]; exact hat_one (h i).1 (h i).2) fun h => absurd (Finset.mem_univ j) h]
  simp only [if_true]
  exact hat_id (h j).1 (h j).2

variable {G : Type} [Group G] [MulAction G ι]

/-- the permutation action on functions -/
def pa (g : G) (x : ι → ℝ) : ι → ℝ := fun i => x (g⁻¹ • i)

instance laAct : MulAction G (La ι M) where
  smul g v := ⟨fun i => v.c (g⁻¹ • i)⟩
  one_smul v := La.ext (funext fun i => by change v.c ((1 : G)⁻¹ • i) = _; rw [inv_one, one_smul])
  mul_smul g g' v := La.ext (funext fun i => by change v.c ((g * g')⁻¹ • i) = v.c (g'⁻¹ • g⁻¹ • i); rw [mul_inv_rev, mul_smul])

theorem lam_smul (g : G) (y : ι → ℝ) (v : La ι M) : lam (pa g y) (g • v) = lam y v :=
  Equiv.prod_comp (MulAction.toPerm (g⁻¹ : G)) fun i => hat (y i) (v.c i)

end la

section main

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G] [MulAction G ι]

/-- the open set `Φ > 0` -/
def Pos (Φ : (ι → ℝ) → ℝ) : Type := {x : ι → ℝ // 0 < Φ x}

instance (Φ : (ι → ℝ) → ℝ) : TopologicalSpace (Pos Φ) := instTopologicalSpaceSubtype

/-- invariance under permutations -/
class Pv (G : Type) [Group G] [MulAction G ι] (Φ : (ι → ℝ) → ℝ) : Prop where
  inv : ∀ (g : G) x, Φ (pa g x) = Φ x

theorem pv_eq (Φ : (ι → ℝ) → ℝ) [Pv G Φ] (g : G) (x : ι → ℝ) : Φ (pa g x) = Φ x := Pv.inv g x

instance posAct (Φ : (ι → ℝ) → ℝ) [Pv G Φ] : MulAction G (Pos Φ) where
  smul g x := ⟨pa g x.1, (Pv.inv (Φ := Φ) g x.1).symm ▸ x.2⟩
  one_smul x := Subtype.ext (funext fun i => by change x.1 ((1 : G)⁻¹ • i) = _; rw [inv_one, one_smul])
  mul_smul g g' x := Subtype.ext (funext fun i => by change x.1 ((g * g')⁻¹ • i) = x.1 (g'⁻¹ • g⁻¹ • i); rw [mul_inv_rev, mul_smul])

/-- the data of the construction -/
structure Dat (G : Type) [Group G] [MulAction G ι] (Φ : (ι → ℝ) → ℝ) (u : (ι → ℝ) → (ι → ℝ)) (B U c c' μ ω η : ℝ) (N : ℕ) : Prop where
  cΦ : Continuous Φ
  cu : Continuous u
  hu : ∀ (g : G) x, u (pa g x) = pa g (u x)
  hμ : 0 < μ
  hc : 0 < c
  hc' : 0 < c'
  hb : ∀ x, -μ ≤ Φ x → ‖x‖ ≤ B
  hU : ∀ x, ‖x‖ ≤ B → ‖u x‖ ≤ U
  U0 : 0 < U
  hp : ∀ x, -μ ≤ Φ x → ∀ t ∈ Icc (0 : ℝ) 1, min (Φ x + t * c) c' ≤ Φ (x + t • u x)
  hη : 0 < η
  hω : 0 < ω
  /-- interpolation -/
  jen : ∀ (V : Type) [Fintype V] (w : V → ℝ) (p : V → ι → ℝ) (x : ι → ℝ), ‖x‖ ≤ B → (∀ v, 0 ≤ w v) → ∑ v, w v = 1 → (∀ v, w v ≠ 0 → ‖p v - x‖ ≤ η) → ∑ v, w v • p v = x →
    |∑ v, w v * Φ (p v) - Φ x| ≤ ω * η
  unif : ∀ x y, ‖x‖ ≤ B → ‖x - y‖ ≤ η → |Φ x - Φ y| < min c c' / 2
  h1 : 4 * (ω * η) ≤ min c c'
  h2 : ω * η < μ
  h3 : 8 * U * ω * 3 ^ Fintype.card ι ≤ c
  hN : B ≤ η * N

variable {Φ : (ι → ℝ) → ℝ} {u : (ι → ℝ) → (ι → ℝ)} {B U c c' μ ω η : ℝ} {N : ℕ}

/-- the position of a lattice point -/
def pos (η : ℝ) (N : ℕ) (v : La ι (2 * N + 1)) : ι → ℝ := fun i => η * ((v.c i : ℕ) - N)

/-- lattice coordinates -/
def yy (η : ℝ) (N : ℕ) (x : ι → ℝ) : ι → ℝ := fun i => x i / η + N

theorem yy_cont : Continuous (yy (ι := ι) η N) := continuous_pi fun i => ((continuous_apply i).div_const _).add continuous_const

theorem pos_smul (g : G) (v : La ι (2 * N + 1)) : pos η N (g • v) = pa g (pos η N v) := rfl

theorem yy_smul (g : G) (x : ι → ℝ) : yy η N (pa g x) = pa g (yy η N x) := rfl

/-- the complex of the positive lattice points -/
def KP (Φ : (ι → ℝ) → ℝ) (η : ℝ) (N : ℕ) : Finset (Finset (La ι (2 * N + 1))) := by
  classical exact Finset.univ.filter fun s => (∀ v ∈ s, 0 < Φ (pos η N v)) ∧ ∀ v ∈ s, ∀ w ∈ s, ∀ i, (v.c i : ℕ) ≤ (w.c i : ℕ) + 1

theorem mem_KP {s : Finset (La ι (2 * N + 1))} : s ∈ KP Φ η N ↔ (∀ v ∈ s, 0 < Φ (pos η N v)) ∧ ∀ v ∈ s, ∀ w ∈ s, ∀ i, (v.c i : ℕ) ≤ (w.c i : ℕ) + 1 := by
  classical unfold KP; simp

instance kpInv [Pv G Φ] : GInv G (KP Φ η N) := ⟨fun g s hs => by
  obtain ⟨h1, h2⟩ := mem_KP.1 hs
  refine mem_KP.2 ⟨fun v' hv' => ?_, fun v' hv' w' hw' i => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    change 0 < Φ (pos η N (g • v))
    rw [pos_smul, pv_eq Φ]; exact h1 v hv
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    exact h2 v hv w hw _⟩

/-- the unnormalized weight -/
def wt (Φ : (ι → ℝ) → ℝ) (η : ℝ) (N : ℕ) (x : ι → ℝ) (v : La ι (2 * N + 1)) : ℝ := lam (yy η N x) v * max 0 (Φ (pos η N v))

theorem wt_nonneg (x : ι → ℝ) (v : La ι (2 * N + 1)) : 0 ≤ wt Φ η N x v := mul_nonneg (lam_nonneg _ _) (le_max_left _ _)

theorem wt_pos {x : ι → ℝ} {v : La ι (2 * N + 1)} : 0 < wt Φ η N x v ↔ 0 < lam (yy η N x) v ∧ 0 < Φ (pos η N v) := by
  constructor
  · intro h
    have a : lam (yy η N x) v ≠ 0 := fun h' => by unfold wt at h; rw [h', zero_mul] at h; exact lt_irrefl _ h
    have b : max 0 (Φ (pos η N v)) ≠ 0 := fun h' => by unfold wt at h; rw [h', mul_zero] at h; exact lt_irrefl _ h
    exact ⟨lt_of_le_of_ne (lam_nonneg _ _) a.symm, by by_contra h'; exact b (max_eq_left (not_lt.1 h'))⟩
  · rintro ⟨h1, h2⟩; exact mul_pos h1 (lt_max_of_lt_right h2)

theorem wt_cont (v : La ι (2 * N + 1)) : Continuous fun x => wt Φ η N x v := ((lam_cont v).comp yy_cont).mul continuous_const

/-- the points with a positive lattice point in the open star -/
def Ok (Φ : (ι → ℝ) → ℝ) (η : ℝ) (N : ℕ) (x : ι → ℝ) : Prop := ∃ v : La ι (2 * N + 1), 0 < lam (yy η N x) v ∧ 0 < Φ (pos η N v)

theorem ok_sum {x : ι → ℝ} (h : Ok Φ η N x) : 0 < ∑ v, wt Φ η N x v := by
  obtain ⟨v, hv⟩ := h
  exact lt_of_lt_of_le (wt_pos.2 hv) (Finset.single_le_sum (fun w _ => wt_nonneg x w) (Finset.mem_univ v))

theorem near2 {y : ι → ℝ} {v w : La ι (2 * N + 1)} (hv : 0 < lam y v) (hw : 0 < lam y w) (i : ι) : (v.c i : ℕ) ≤ (w.c i : ℕ) + 1 := by
  have h1 := abs_lt.1 (lam_pos.1 hv i)
  have h2 := abs_lt.1 (lam_pos.1 hw i)
  by_contra h
  have : ((w.c i : ℕ) : ℝ) + 2 ≤ (v.c i : ℕ) := by exact_mod_cast (by omega : (w.c i : ℕ) + 2 ≤ (v.c i : ℕ))
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- the map to the complex -/
def sh (x : ι → ℝ) (h : Ok Φ η N x) : R (KP Φ η N) := ⟨fun v => wt Φ η N x v / ∑ w, wt Φ η N x w, mem_co.2 ⟨fun v => div_nonneg (wt_nonneg _ _) (ok_sum h).le, by
  rw [← Finset.sum_div, div_self (ok_sum h).ne'], Finset.univ.filter fun v => 0 < wt Φ η N x v, mem_KP.2 ⟨fun v hv => (wt_pos.1 (Finset.mem_filter.1 hv).2).2, fun v hv w hw i =>
    near2 (wt_pos.1 (Finset.mem_filter.1 hv).2).1 (wt_pos.1 (Finset.mem_filter.1 hw).2).1 i⟩, fun v hv => by
  have : wt Φ η N x v = 0 := (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)).antisymm (wt_nonneg _ _)
  rw [this, zero_div]⟩⟩

theorem sh_cont {A : Type} [TopologicalSpace A] {x : A → ι → ℝ} (cx : Continuous x) (h : ∀ a, Ok Φ η N (x a)) : Continuous fun a => sh (x a) (h a) :=
  Continuous.subtype_mk (continuous_pi fun v => ((wt_cont v).comp cx).div (continuous_finsetSum _ fun w _ => (wt_cont w).comp cx) fun a => (ok_sum (h a)).ne') _

theorem wt_smul [Pv G Φ] (g : G) (x : ι → ℝ) (v : La ι (2 * N + 1)) : wt Φ η N (pa g x) (g • v) = wt Φ η N x v := by
  unfold wt; rw [yy_smul, lam_smul, pos_smul, pv_eq Φ]

theorem sh_smul [Pv G Φ] (g : G) (x : ι → ℝ) (h : Ok Φ η N x) (h' : Ok Φ η N (pa g x)) : sh (pa g x) h' = g • sh x h := by
  refine Subtype.ext (funext fun v => ?_)
  change wt Φ η N (pa g x) v / ∑ w, wt Φ η N (pa g x) w = wt Φ η N x (g⁻¹ • v) / ∑ w, wt Φ η N x w
  have e : ∀ v, wt Φ η N (pa g x) v = wt Φ η N x (g⁻¹ • v) := fun v => by rw [← wt_smul g x (g⁻¹ • v), smul_inv_smul]
  rw [e, Finset.sum_congr rfl fun w _ => e w]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G) : Equiv.Perm (La ι (2 * N + 1))) fun w => wt Φ η N x w

/-- the linear map to the space -/
def rr (η : ℝ) (N : ℕ) (z : La ι (2 * N + 1) → ℝ) : ι → ℝ := ∑ v, z v • pos η N v

theorem rr_cont : Continuous (rr (ι := ι) η N) := continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

theorem rr_smul [Pv G Φ] (g : G) (z : R (KP Φ η N)) : rr η N (g • z).1 = pa g (rr η N z.1) := by
  funext i
  unfold rr pa
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G) : Equiv.Perm (La ι (2 * N + 1))) fun v => (z.1 v • pos η N v) (g⁻¹ • i))
  change z.1 (g⁻¹ • v) * (η * ((v.c i : ℕ) - N)) = z.1 (g⁻¹ • v) * (η * ((v.c (g⁻¹⁻¹ • g⁻¹ • i) : ℕ) - N))
  rw [inv_inv, smul_inv_smul]

/-- the push -/
def qq (u : (ι → ℝ) → (ι → ℝ)) (t : ℝ) (x : ι → ℝ) : ι → ℝ := x + t • u x

theorem qq_zero (x : ι → ℝ) : qq u 0 x = x := by unfold qq; rw [zero_smul, add_zero]

theorem qq_cont (cu : Continuous u) {A : Type} [TopologicalSpace A] {t : A → ℝ} {x : A → ι → ℝ} (ct : Continuous t) (cx : Continuous x) : Continuous fun a => qq u (t a) (x a) :=
  cx.add (ct.smul (cu.comp cx))

theorem qq_smul (hu : ∀ (g : G) x, u (pa g x) = pa g (u x)) (g : G) (t : ℝ) (x : ι → ℝ) : qq u t (pa g x) = pa g (qq u t x) := by unfold qq; rw [hu]; rfl

variable (H : Dat G Φ u B U c c' μ ω η N)

include H

theorem Dat.yr {x : ι → ℝ} (hx : ‖x‖ ≤ B) (i : ι) : 0 ≤ yy η N x i ∧ yy η N x i + 1 ≤ ((2 * N + 1 : ℕ) : ℝ) := by
  have h1 := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm x i).trans (hx.trans H.hN)))
  have h2 := H.hη
  unfold yy
  have h3 : -(N : ℝ) ≤ x i / η := by rw [le_div_iff₀ h2]; linarith [h1.1]
  have h4 : x i / η ≤ N := by rw [div_le_iff₀ h2]; linarith [h1.2]
  push_cast
  constructor <;> linarith

theorem Dat.pos_sub (x : ι → ℝ) (v : La ι (2 * N + 1)) (i : ι) : pos η N v i - x i = -(η * (yy η N x i - (v.c i : ℕ))) := by
  have := H.hη.ne'
  unfold pos yy; field_simp; ring

theorem Dat.near {x : ι → ℝ} {v : La ι (2 * N + 1)} (h : 0 < lam (yy η N x) v) : ‖pos η N v - x‖ ≤ η := by
  refine (pi_norm_le_iff_of_nonneg H.hη.le).2 fun i => ?_
  rw [Pi.sub_apply, H.pos_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos H.hη]
  have := lam_pos.1 h i
  nlinarith [H.hη]

theorem Dat.lamsum {x : ι → ℝ} (hx : ‖x‖ ≤ B) : ∑ v : La ι (2 * N + 1), lam (yy η N x) v • pos η N v = x := by
  funext i
  rw [Finset.sum_apply]
  have h1 := lam_one (H.yr hx)
  have h2 := lam_id (H.yr hx) i
  have h3 : ∀ v : La ι (2 * N + 1), (lam (yy η N x) v • pos η N v) i = η * (lam (yy η N x) v * (v.c i : ℕ)) - η * N * lam (yy η N x) v := fun v => by
    rw [Pi.smul_apply, smul_eq_mul]; unfold pos; ring
  rw [Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  have := H.hη.ne'
  unfold yy; field_simp; ring

/-- a point well inside has a positive lattice point near it -/
theorem Dat.ok1 {x : ι → ℝ} (hx : ‖x‖ ≤ B) (h : ω * η < Φ x) : Ok Φ η N x := by
  have h1 := H.jen (La ι (2 * N + 1)) (lam (yy η N x)) (pos η N) x hx (lam_nonneg _) (lam_one (H.yr hx)) (fun v hv => H.near (lt_of_le_of_ne (lam_nonneg _ _) hv.symm)) (H.lamsum hx)
  have h2 : 0 < ∑ v, lam (yy η N x) v * Φ (pos η N v) := by linarith [(abs_le.1 h1).1]
  obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ)) (by simpa using h2)
  have h3 := lam_nonneg (yy η N x) v
  refine ⟨v, lt_of_le_of_ne h3 fun h => ?_, by by_contra h4; exact absurd (mul_nonpos_of_nonneg_of_nonpos h3 (not_lt.1 h4)) (not_le.2 hv)⟩
  rw [← h, zero_mul] at hv; exact lt_irrefl _ hv

section zz

variable {z : La ι (2 * N + 1) → ℝ} (hz : z ∈ HXP3T95HW.Coord (KP Φ η N))

include hz

theorem Dat.zpos {v : La ι (2 * N + 1)} (h : z v ≠ 0) : 0 < Φ (pos η N v) := by
  obtain ⟨-, -, s, hs, h1⟩ := mem_co.1 hz
  exact (mem_KP.1 hs).1 v (by_contra fun h2 => h (h1 v h2))

theorem Dat.znear {v w : La ι (2 * N + 1)} (h : z v ≠ 0) (h' : z w ≠ 0) (i : ι) : |((v.c i : ℕ) : ℝ) - (w.c i : ℕ)| ≤ 1 := by
  obtain ⟨-, -, s, hs, h1⟩ := mem_co.1 hz
  have a := by_contra fun h2 => h (h1 v h2)
  have b := by_contra fun h2 => h' (h1 w h2)
  have h3 : ((v.c i : ℕ) : ℝ) ≤ (w.c i : ℕ) + 1 := by exact_mod_cast (mem_KP.1 hs).2 v a w b i
  have h4 : ((w.c i : ℕ) : ℝ) ≤ (v.c i : ℕ) + 1 := by exact_mod_cast (mem_KP.1 hs).2 w b v a i
  rw [abs_le]; constructor <;> linarith

theorem Dat.zy (i : ι) : yy η N (rr η N z) i = ∑ v, z v * (v.c i : ℕ) := by
  obtain ⟨-, h1, -⟩ := mem_co.1 hz
  have h3 : ∀ v : La ι (2 * N + 1), (z v • pos η N v) i = η * (z v * (v.c i : ℕ)) - η * N * z v := fun v => by
    rw [Pi.smul_apply, smul_eq_mul]; unfold pos; ring
  unfold yy rr
  rw [Finset.sum_apply, Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  have := H.hη.ne'
  field_simp; ring

theorem Dat.zd (v : La ι (2 * N + 1)) (h : z v ≠ 0) (i : ι) : |yy η N (rr η N z) i - (v.c i : ℕ)| ≤ 1 - z v := by
  obtain ⟨h0, h1, -⟩ := mem_co.1 hz
  have e : yy η N (rr η N z) i - (v.c i : ℕ) = ∑ w, z w * (((w.c i : ℕ) : ℝ) - (v.c i : ℕ)) := by
    rw [H.zy hz]; simp only [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  rw [e, ← h1, ← Finset.sum_erase_eq_sub (Finset.mem_univ v)]
  rw [← Finset.sum_erase (a := v) _ (by rw [sub_self, mul_zero])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 w)]
  by_cases hw : z w = 0
  · rw [hw, zero_mul]
  · exact mul_le_of_le_one_right (h0 w) (H.znear hz hw h i)

theorem Dat.zB : ‖rr η N z‖ ≤ B := by
  obtain ⟨h0, h1, -⟩ := mem_co.1 hz
  have h2 : ∀ v, ‖z v • pos η N v‖ ≤ z v * B := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (h0 v)]
    by_cases hv : z v = 0
    · rw [hv, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (H.hb _ (by linarith [H.zpos hz hv, H.hμ])) (h0 v)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun v _ => h2 v).trans ?_)
  rw [← Finset.sum_mul, h1, one_mul]

theorem Dat.zΦ : -(ω * η) ≤ Φ (rr η N z) := by
  obtain ⟨h0, h1, -⟩ := mem_co.1 hz
  have h2 := H.jen (La ι (2 * N + 1)) z (pos η N) (rr η N z) (H.zB hz) h0 h1 (fun v hv => by
    refine (pi_norm_le_iff_of_nonneg H.hη.le).2 fun i => ?_
    rw [Pi.sub_apply, H.pos_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos H.hη]
    have h3 := H.zd hz v hv i
    have := h0 v
    nlinarith [H.hη]) rfl
  have h3 : 0 ≤ ∑ v, z v * Φ (pos η N v) := Finset.sum_nonneg fun v _ => by
    by_cases hv : z v = 0
    · rw [hv, zero_mul]
    · exact mul_nonneg (h0 v) (H.zpos hz hv).le
  linarith [(abs_le.1 h2).2]

/-- one weight is not small -/
theorem Dat.zbig : ∃ v, z v ≠ 0 ∧ ((3 : ℝ) ^ Fintype.card ι)⁻¹ ≤ z v := by
  classical
  obtain ⟨h0, h1, -⟩ := mem_co.1 hz
  let S := Finset.univ.filter fun v => z v ≠ 0
  have hS : ∑ v ∈ S, z v = 1 := by rw [← h1]; exact Finset.sum_filter_ne_zero _
  have hne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, Finset.sum_empty] at hS; exact zero_ne_one hS
  obtain ⟨v0, hv0⟩ := hne
  have m : ∀ v, v ∈ S ↔ z v ≠ 0 := fun v => by simp [S]
  have hcard : S.card ≤ 3 ^ Fintype.card ι := by
    have e : (3 : ℕ) ^ Fintype.card ι = Fintype.card (ι → Fin 3) := by simp
    rw [e, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun v i => ⟨((v.c i : ℕ) + 1 - (v0.c i : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun v hv w hw h => ?_
    refine La.ext (funext fun i => Fin.ext ?_)
    have h2 := congrArg Fin.val (congrFun h i)
    simp only at h2
    have a1 := abs_le.1 (H.znear hz ((m v).1 hv) ((m v0).1 hv0) i)
    have a2 := abs_le.1 (H.znear hz ((m w).1 hw) ((m v0).1 hv0) i)
    have b1 : (v.c i : ℕ) ≤ (v0.c i : ℕ) + 1 := by exact_mod_cast (by linarith [a1.2] : ((v.c i : ℕ) : ℝ) ≤ (v0.c i : ℕ) + 1)
    have b2 : (v0.c i : ℕ) ≤ (v.c i : ℕ) + 1 := by exact_mod_cast (by linarith [a1.1] : ((v0.c i : ℕ) : ℝ) ≤ (v.c i : ℕ) + 1)
    have b3 : (w.c i : ℕ) ≤ (v0.c i : ℕ) + 1 := by exact_mod_cast (by linarith [a2.2] : ((w.c i : ℕ) : ℝ) ≤ (v0.c i : ℕ) + 1)
    have b4 : (v0.c i : ℕ) ≤ (w.c i : ℕ) + 1 := by exact_mod_cast (by linarith [a2.1] : ((v0.c i : ℕ) : ℝ) ≤ (w.c i : ℕ) + 1)
    omega
  have hq : (0 : ℝ) < 3 ^ Fintype.card ι := by positivity
  obtain ⟨v, hv, h⟩ := Finset.exists_le_of_sum_le (s := S) ⟨v0, hv0⟩ (f := fun _ => ((3 : ℝ) ^ Fintype.card ι)⁻¹) (g := z) (by
    rw [hS, Finset.sum_const, nsmul_eq_mul, mul_inv_le_iff₀ hq, one_mul]; exact_mod_cast hcard)
  exact ⟨v, (m v).1 hv, h⟩

end zz

theorem Dat.q1 {x : ι → ℝ} (hx : -μ ≤ Φ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : min (Φ x + t * c) c' ≤ Φ (qq u t x) ∧ min (Φ x) c' ≤ Φ (qq u t x) ∧ -μ ≤ Φ (qq u t x) ∧ ‖qq u t x - x‖ ≤ t * U := by
  have h1 := H.hp x hx t ht
  have h2 : min (Φ x) c' ≤ Φ (qq u t x) := le_trans (min_le_min_right _ (by nlinarith [H.hc, ht.1])) h1
  refine ⟨h1, h2, le_trans (le_min hx (by linarith [H.hμ, H.hc'])) h2, ?_⟩
  unfold qq
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left (H.hU x (H.hb x hx)) ht.1

/-- the double push of a point of the complex always has a positive lattice point near it -/
theorem Dat.ok2 {z : La ι (2 * N + 1) → ℝ} (hz : z ∈ HXP3T95HW.Coord (KP Φ η N)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Ok Φ η N (qq u t (qq u t (rr η N z))) := by
  have hωη : 0 < ω * η := mul_pos H.hω H.hη
  have a0 := H.zΦ hz
  have a1 : -μ ≤ Φ (rr η N z) := by linarith [H.h2]
  obtain ⟨b1, b2, b3, b4⟩ := H.q1 a1 ht
  obtain ⟨c1, c2, c3, c4⟩ := H.q1 b3 ht
  have hq : (0 : ℝ) < 3 ^ Fintype.card ι := by positivity
  by_cases h : 2 * t * U < η * ((3 : ℝ) ^ Fintype.card ι)⁻¹
  · obtain ⟨v, hv, hv'⟩ := H.zbig hz
    refine ⟨v, lam_pos.2 fun i => ?_, H.zpos hz hv⟩
    have h1 := H.zd hz v hv i
    have h2 : ‖qq u t (qq u t (rr η N z)) - rr η N z‖ ≤ 2 * t * U := by
      have := norm_add_le (qq u t (qq u t (rr η N z)) - qq u t (rr η N z)) (qq u t (rr η N z) - rr η N z)
      rw [sub_add_sub_cancel] at this; linarith
    have h3 : |yy η N (qq u t (qq u t (rr η N z))) i - yy η N (rr η N z) i| < ((3 : ℝ) ^ Fintype.card ι)⁻¹ := by
      have e : yy η N (qq u t (qq u t (rr η N z))) i - yy η N (rr η N z) i = (qq u t (qq u t (rr η N z)) - rr η N z) i / η := by unfold yy; rw [Pi.sub_apply]; ring
      rw [e, abs_div, abs_of_pos H.hη, div_lt_iff₀ H.hη, mul_comm]
      exact lt_of_le_of_lt ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ i).trans h2)) h
    have := abs_add_le (yy η N (qq u t (qq u t (rr η N z))) i - yy η N (rr η N z) i) (yy η N (rr η N z) i - (v.c i : ℕ))
    rw [sub_add_sub_cancel] at this
    linarith
  · refine H.ok1 (H.hb _ c3) ?_
    have h1 : 4 * (ω * η) ≤ t * c := by
      have k1 := not_lt.1 h
      have k2 := H.h3
      have k3 : 8 * U * ω ≤ c * ((3 : ℝ) ^ Fintype.card ι)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hq]; exact k2
      have k4 : η * (8 * U * ω) ≤ η * (c * ((3 : ℝ) ^ Fintype.card ι)⁻¹) := mul_le_mul_of_nonneg_left k3 H.hη.le
      have k5 : c * (η * ((3 : ℝ) ^ Fintype.card ι)⁻¹) ≤ c * (2 * t * U) := mul_le_mul_of_nonneg_left k1 H.hc.le
      have k6 : U * (4 * (ω * η)) ≤ U * (t * c) := by nlinarith
      exact le_of_mul_le_mul_left k6 H.U0
    have h4 : 4 * (ω * η) ≤ c' := H.h1.trans (min_le_right _ _)
    have h5 : 3 * (ω * η) ≤ Φ (qq u t (rr η N z)) := le_trans (le_min (by linarith) (by linarith)) b1
    have h6 : 3 * (ω * η) ≤ Φ (qq u t (qq u t (rr η N z))) := le_trans (le_min h5 (by linarith)) c2
    linarith

/-- **The open set is equivalent to the finite complex.** -/
theorem Dat.model [Pv G Φ] : GEquiv G (Pos Φ) (R (KP Φ η N)) := by
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hωη : 0 < ω * η := mul_pos H.hω H.hη
  have hcc : 0 < min c c' := lt_min H.hc H.hc'
  have m1 : 4 * (ω * η) ≤ c := H.h1.trans (min_le_left _ _)
  have m2 : 4 * (ω * η) ≤ c' := H.h1.trans (min_le_right _ _)
  have px : ∀ x : Pos Φ, -μ ≤ Φ x.1 := fun x => by linarith [x.2, H.hμ]
  have pq : ∀ x : Pos Φ, min c c' ≤ Φ (qq u 1 x.1) := fun x => le_trans (min_le_min_right _ (by linarith [x.2])) (H.q1 (px x) o1).1
  have pz : ∀ z : R (KP Φ η N), -μ ≤ Φ (rr η N z.1) := fun z => by linarith [H.zΦ z.2, H.h2]
  have ob : ∀ x : Pos Φ, Ok Φ η N (qq u 1 x.1) := fun x => H.ok1 (H.hb _ (by linarith [pq x, H.hμ])) (by linarith [pq x, H.h1])
  have ca : ∀ z : R (KP Φ η N), 0 < Φ (qq u 1 (rr η N z.1)) := fun z => lt_of_lt_of_le (lt_min (by linarith [H.zΦ z.2]) H.hc') (H.q1 (pz z) o1).1
  let a : C(R (KP Φ η N), Pos Φ) := ⟨fun z => ⟨qq u 1 (rr η N z.1), ca z⟩, (qq_cont H.cu continuous_const (rr_cont.comp continuous_subtype_val)).subtype_mk _⟩
  let b : C(Pos Φ, R (KP Φ η N)) := ⟨fun x => sh (qq u 1 x.1) (ob x), sh_cont (qq_cont H.cu continuous_const continuous_subtype_val) ob⟩
  have ea : ∀ (g : G) z, a (g • z) = g • a z := fun g z => Subtype.ext (by change qq u 1 (rr η N (g • z).1) = pa g (qq u 1 (rr η N z.1)); rw [rr_smul, qq_smul H.hu])
  have eb : ∀ (g : G) x, b (g • x) = g • b x := fun g x => by
    have : ∀ (y : ι → ℝ) (hy : Ok Φ η N y), y = pa g (qq u 1 x.1) → sh y hy = g • sh (qq u 1 x.1) (ob x) := by rintro _ hy rfl; exact sh_smul g _ _ _
    exact this _ (ob (g • x)) (qq_smul H.hu g 1 x.1)
  refine ⟨b, a, eb, ea, ?_, ?_⟩
  ·
    have q2 : ∀ p : I × Pos Φ, 0 < Φ (qq u p.1.1 (qq u p.1.1 p.2.1)) := fun p => by
      obtain ⟨-, b2, b3, -⟩ := H.q1 (px p.2) p.1.2
      obtain ⟨-, c2, -, -⟩ := H.q1 b3 p.1.2
      exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le (lt_min p.2.2 H.hc') b2) H.hc') c2
    let d : C(Pos Φ, Pos Φ) := ⟨fun x => ⟨_, q2 (1, x)⟩, (qq_cont H.cu continuous_const (qq_cont H.cu continuous_const continuous_subtype_val)).subtype_mk _⟩
    have G1 : GHo G (ContinuousMap.id (Pos Φ)) d := by
      refine ⟨⟨⟨fun p => ⟨_, q2 p⟩, (qq_cont H.cu (continuous_subtype_val.comp continuous_fst) (qq_cont H.cu (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
        fun x => Subtype.ext ?_, fun x => rfl⟩, fun g t x => Subtype.ext ?_⟩
      · change qq u 0 (qq u 0 x.1) = x.1; rw [qq_zero, qq_zero]
      · change qq u t.1 (qq u t.1 (pa g x.1)) = pa g (qq u t.1 (qq u t.1 x.1)); rw [qq_smul H.hu, qq_smul H.hu]
    have nr : ∀ x : Pos Φ, ‖qq u 1 x.1 - rr η N (b x).1‖ ≤ η := fun x => by
      obtain ⟨h0, h1, -⟩ := mem_co.1 (b x).2
      have e : qq u 1 x.1 - rr η N (b x).1 = ∑ v, (b x).1 v • (qq u 1 x.1 - pos η N v) := by
        simp only [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]; rfl
      rw [e]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun v _ => (?_ : _ ≤ (b x).1 v * η)).trans (by rw [← Finset.sum_mul, h1, one_mul]))
      rw [norm_smul, Real.norm_of_nonneg (h0 v)]
      by_cases hv : 0 < wt Φ η N (qq u 1 x.1) v
      · rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (H.near (wt_pos.1 hv).1) (h0 v)
      · have : (b x).1 v = 0 := by
          change wt Φ η N _ v / _ = 0
          rw [(not_lt.1 hv).antisymm (wt_nonneg _ _), zero_div]
        rw [this, zero_mul, zero_mul]
    let m : I × Pos Φ → ι → ℝ := fun p => qq u 1 p.2.1 - p.1.1 • (qq u 1 p.2.1 - rr η N (b p.2).1)
    have hm : ∀ p, 0 < Φ (m p) := fun p => by
      have h1 : ‖qq u 1 p.2.1 - m p‖ ≤ η := by
        change ‖qq u 1 p.2.1 - (qq u 1 p.2.1 - p.1.1 • (qq u 1 p.2.1 - rr η N (b p.2).1))‖ ≤ η
        rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg p.1.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans (nr p.2)
      have h2 := abs_lt.1 (H.unif _ _ (H.hb _ (by linarith [pq p.2, H.hμ])) h1)
      linarith [h2.2, pq p.2]
    have hm' : ∀ p, 0 < Φ (qq u 1 (m p)) := fun p => lt_of_lt_of_le (lt_min (hm p) H.hc') (H.q1 (by linarith [hm p, H.hμ]) o1).2.1
    have cm : Continuous m := by
      have c1 : Continuous fun p : I × Pos Φ => qq u 1 p.2.1 := qq_cont H.cu continuous_const (continuous_subtype_val.comp continuous_snd)
      exact c1.sub ((continuous_subtype_val.comp continuous_fst).smul (c1.sub (rr_cont.comp (continuous_subtype_val.comp (b.continuous.comp continuous_snd)))))
    have G2 : GHo G d (a.comp b) := by
      refine ⟨⟨⟨fun p => ⟨_, hm' p⟩, (qq_cont H.cu continuous_const cm).subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, fun g t x => Subtype.ext ?_⟩
      · change qq u 1 (qq u 1 x.1 - (0 : ℝ) • _) = qq u 1 (qq u 1 x.1); rw [zero_smul, sub_zero]
      · change qq u 1 (qq u 1 x.1 - (1 : ℝ) • (qq u 1 x.1 - rr η N (b x).1)) = qq u 1 (rr η N (b x).1); rw [one_smul, sub_sub_cancel]
      · change qq u 1 (qq u 1 (pa g x.1) - t.1 • (qq u 1 (pa g x.1) - rr η N (b (g • x)).1)) = pa g (qq u 1 (qq u 1 x.1 - t.1 • (qq u 1 x.1 - rr η N (b x).1)))
        have e1 := qq_smul H.hu g 1 x.1
        rw [eb, rr_smul, e1]; exact qq_smul H.hu g 1 (qq u 1 x.1 - t.1 • (qq u 1 x.1 - rr η N (b x).1))
    exact (G1.trans G2).symm
  ·
    have cq : Continuous fun p : I × R (KP Φ η N) => qq u p.1.1 (qq u p.1.1 (rr η N p.2.1)) :=
      qq_cont H.cu (continuous_subtype_val.comp continuous_fst) (qq_cont H.cu (continuous_subtype_val.comp continuous_fst) (rr_cont.comp (continuous_subtype_val.comp continuous_snd)))
    have o0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    let e : C(R (KP Φ η N), R (KP Φ η N)) := ⟨fun z => sh _ (H.ok2 z.2 o0), sh_cont (qq_cont H.cu continuous_const (qq_cont H.cu continuous_const (rr_cont.comp continuous_subtype_val))) fun z => H.ok2 z.2 o0⟩
    have eqv : ∀ (g : G) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : R (KP Φ η N)), sh _ (H.ok2 (g • z).2 ht) = g • sh _ (H.ok2 z.2 ht) := fun g t ht z => by
      have : ∀ (y : ι → ℝ) (hy : Ok Φ η N y), y = pa g (qq u t (qq u t (rr η N z.1))) → sh y hy = g • sh _ (H.ok2 z.2 ht) := by rintro _ hy rfl; exact sh_smul g _ _ _
      exact this _ _ (by rw [rr_smul, qq_smul H.hu, qq_smul H.hu])
    have G1 : GHo G e (b.comp a) := by
      refine ⟨⟨⟨fun p => sh _ (H.ok2 p.2.2 p.1.2), sh_cont cq fun p => H.ok2 p.2.2 p.1.2⟩, fun z => rfl, fun z => rfl⟩, fun g t z => eqv g t.1 t.2 z⟩
    refine G1.symm.trans (lin_ho _ _ (fun g z => eqv g 0 o0 z) (fun g z => rfl) fun z => ?_)
    classical
    refine ⟨Finset.univ.filter fun v => z.1 v ≠ 0 ∨ 0 < wt Φ η N (rr η N z.1) v, mem_KP.2 ⟨fun v hv => ?_, fun v hv w hw i => ?_⟩, fun v hv => ?_⟩
    · rcases (Finset.mem_filter.1 hv).2 with h | h
      · exact H.zpos z.2 h
      · exact (wt_pos.1 h).2
    · have key : ∀ v w : La ι (2 * N + 1), z.1 v ≠ 0 → 0 < wt Φ η N (rr η N z.1) w → ((v.c i : ℕ) ≤ (w.c i : ℕ) + 1 ∧ (w.c i : ℕ) ≤ (v.c i : ℕ) + 1) := fun v w h h' => by
        have h1 := abs_lt.1 (lam_pos.1 (wt_pos.1 h').1 i)
        have h2 := abs_le.1 (H.zd z.2 v h i)
        have h3 := (mem_co.1 z.2).1 v
        constructor
        · by_contra h4
          have : ((w.c i : ℕ) : ℝ) + 2 ≤ (v.c i : ℕ) := by exact_mod_cast (by omega : (w.c i : ℕ) + 2 ≤ (v.c i : ℕ))
          linarith [h1.1, h1.2, h2.1, h2.2]
        · by_contra h4
          have : ((v.c i : ℕ) : ℝ) + 2 ≤ (w.c i : ℕ) := by exact_mod_cast (by omega : (v.c i : ℕ) + 2 ≤ (w.c i : ℕ))
          linarith [h1.1, h1.2, h2.1, h2.2]
      rcases (Finset.mem_filter.1 hv).2 with h | h <;> rcases (Finset.mem_filter.1 hw).2 with h' | h'
      · have h2 := abs_le.1 (H.znear z.2 h h' i)
        exact_mod_cast (by linarith [h2.2] : ((v.c i : ℕ) : ℝ) ≤ (w.c i : ℕ) + 1)
      · exact (key v w h h').1
      · exact (key w v h' h).2
      · exact near2 (wt_pos.1 h).1 (wt_pos.1 h').1 i
    · have h1 : z.1 v = 0 := by_contra fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, Or.inl h⟩)
      have h2 : wt Φ η N (rr η N z.1) v = 0 := (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, Or.inr h⟩)).antisymm (wt_nonneg _ _)
      refine ⟨?_, h1⟩
      change wt Φ η N (qq u 0 (qq u 0 (rr η N z.1))) v / _ = 0
      rw [qq_zero, qq_zero, h2, zero_div]

end main

end N3RATL

end PartTC

noncomputable section PartTD

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace N3RATL

open N3REC Topology Set HXP3T95HT Metric

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G] [MulAction G ι] {Φ : (ι → ℝ) → ℝ}

/-- the coordinate gradient -/
def cg (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => fderiv ℝ Φ x (Pi.single i 1)

theorem cg_ap (x v : ι → ℝ) : fderiv ℝ Φ x v = ∑ i, v i * cg Φ x i := by
  have : v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := by
    funext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
  conv_lhs => rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem cg_cont (h : ContDiff ℝ 1 Φ) : Continuous (cg Φ) := continuous_pi fun i => (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- the permutation as a linear map -/
def paL (g : G) : (ι → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (g⁻¹ • i)

theorem cg_smul [Pv G Φ] (h : ContDiff ℝ 1 Φ) (g : G) (x : ι → ℝ) : cg Φ (pa g x) = pa g (cg Φ x) := by
  funext i
  have e : Φ = Φ ∘ paL g := funext fun x => (pv_eq Φ g x).symm
  have h1 : HasFDerivAt (Φ ∘ paL g) ((fderiv ℝ Φ (pa g x)).comp (paL g)) x := (h.differentiable one_ne_zero (pa g x)).hasFDerivAt.comp x (paL (ι := ι) g).hasFDerivAt
  rw [← e] at h1
  have h2 : fderiv ℝ Φ x (Pi.single (g⁻¹ • i) 1) = fderiv ℝ Φ (pa g x) (pa g (Pi.single (g⁻¹ • i) 1)) := by rw [h1.fderiv]; rfl
  have h3 : pa g (Pi.single (g⁻¹ • i) (1 : ℝ)) = Pi.single i 1 := by
    funext j
    unfold pa
    by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun h => hj (MulAction.injective g⁻¹ h)]
  change fderiv ℝ Φ (pa g x) (Pi.single i 1) = fderiv ℝ Φ x (Pi.single (g⁻¹ • i) 1)
  rw [h2, h3]

theorem tube {X Y : Type} [TopologicalSpace X] [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {F : Y × X → ℝ} (cF : Continuous F) (y0 : Y) {r : ℝ} (h : ∀ x ∈ K, F (y0, x) < r) :
    ∃ δ > 0, ∀ y, dist y y0 < δ → ∀ x ∈ K, F (y, x) < r := by
  have := hK.eventually_forall_of_forall_eventually (x₀ := y0) (P := fun y x => F (y, x) < r) fun x hx => (cF.tendsto (y0, x)).eventually_lt_const (h x hx)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 this
  exact ⟨δ, hδ, fun y hy => h hy⟩

/-- **Existence of the data.** -/
theorem dat_ex [Pv G Φ] (cd : ContDiff ℝ 1 Φ) {B : ℝ} (hb : ∀ x, -1 ≤ Φ x → ‖x‖ ≤ B) (reg : ∀ x, Φ x = 0 → fderiv ℝ Φ x ≠ 0) :
    ∃ (u : (ι → ℝ) → (ι → ℝ)) (B U c c' μ ω η : ℝ) (N : ℕ), Dat G Φ u B U c c' μ ω η N := by
  have cΦ := cd.continuous
  have cgc := cg_cont cd
  have cfd := cd.continuous_fderiv one_ne_zero
  have K1 : IsCompact {x : ι → ℝ | -1 ≤ Φ x} := (isCompact_closedBall (0 : ι → ℝ) B).of_isClosed_subset (isClosed_le continuous_const cΦ) fun x hx => by simpa using hb x hx
  have hsq : ∀ x, fderiv ℝ Φ x (cg Φ x) = ∑ i, cg Φ x i ^ 2 := fun x => by rw [cg_ap]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have csq : Continuous fun x => ∑ i, cg Φ x i ^ 2 := continuous_finsetSum _ fun i _ => ((continuous_apply i).comp cgc).pow 2
  obtain ⟨m, hm, hm'⟩ := K1.exists_forall_le' (f := fun x => max |Φ x| (∑ i, cg Φ x i ^ 2)) (cΦ.abs.max csq).continuousOn (a := 0) fun x _ => by
    by_cases h : Φ x = 0
    · refine lt_max_of_lt_right (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h' => reg x h (ContinuousLinearMap.ext fun v => ?_))
      rw [cg_ap]
      refine Finset.sum_eq_zero fun i hi => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (cg Φ x i)).1 h'.symm i hi
      rw [pow_eq_zero_iff two_ne_zero] at this
      rw [this, mul_zero]
    · exact lt_max_of_lt_left (abs_pos.2 h)
  let μ := min (m / 2) 1
  have hμ : 0 < μ := lt_min (by linarith) one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have hμm : μ < m := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have K2 : IsCompact ({x : ι → ℝ | -1 ≤ Φ x} ∩ {x | |Φ x| ≤ μ}) := K1.inter_right (isClosed_le cΦ.abs continuous_const)
  have cl : Continuous fun p : ℝ × (ι → ℝ) => p.2 + p.1 • cg Φ p.2 := by fun_prop
  obtain ⟨δ1, hδ1, h1⟩ := tube K2 (F := fun p => -(fderiv ℝ Φ (p.2 + p.1 • cg Φ p.2) (cg Φ p.2))) ((cfd.comp cl).clm_apply (cgc.comp continuous_snd)).neg 0 (r := -(m / 2)) (by
    rintro x ⟨hx, hx2⟩
    simp only [zero_smul, add_zero]
    rw [hsq]
    have := hm' x hx
    rcases le_max_iff.1 this with h | h
    · exact absurd (h.trans hx2) (not_le.2 hμm)
    · linarith)
  obtain ⟨δ2, hδ2, h2⟩ := tube K1 (F := fun p : ℝ × (ι → ℝ) => |Φ (p.2 + p.1 • cg Φ p.2) - Φ p.2|) (((cΦ.comp cl).sub (cΦ.comp continuous_snd)).abs) 0 (r := μ / 2) (by
    intro x _; simp only [zero_smul, add_zero, sub_self, abs_zero]; linarith)
  let τ := min δ1 δ2 / 2
  have hτ : 0 < τ := by have := lt_min hδ1 hδ2; change 0 < min δ1 δ2 / 2; linarith
  have hτ1 : τ < δ1 := by have := lt_min hδ1 hδ2; have := min_le_left δ1 δ2; change min δ1 δ2 / 2 < δ1; linarith
  have hτ2 : τ < δ2 := by have := lt_min hδ1 hδ2; have := min_le_right δ1 δ2; change min δ1 δ2 / 2 < δ2; linarith
  let u : (ι → ℝ) → (ι → ℝ) := fun x => τ • cg Φ x
  have cu : Continuous u := cgc.const_smul τ
  have B0 : 0 ≤ |B| := abs_nonneg B
  obtain ⟨U0, hU0⟩ := (isCompact_closedBall (0 : ι → ℝ) |B|).exists_bound_of_continuousOn cu.continuousOn
  let U := |U0| + 1
  have hU : 0 < U := by positivity
  let c := τ * (m / 2)
  have hc : 0 < c := by positivity
  let c' := μ / 2
  have hc' : 0 < c' := by positivity
  have hp : ∀ x, -μ ≤ Φ x → ∀ t ∈ Icc (0 : ℝ) 1, min (Φ x + t * c) c' ≤ Φ (x + t • u x) := by
    intro x hx t ht
    have hx1 : x ∈ {x : ι → ℝ | -1 ≤ Φ x} := by change -1 ≤ Φ x; linarith
    have e : x + t • u x = x + (t * τ) • cg Φ x := by change x + t • τ • cg Φ x = _; rw [smul_smul]
    rw [e]
    by_cases h : Φ x ≤ μ
    · refine (min_le_left _ _).trans ?_
      let h' : ℝ → ℝ := fun s => Φ (x + (s * τ) • cg Φ x)
      have dh : ∀ s : ℝ, HasDerivAt h' (τ * fderiv ℝ Φ (x + (s * τ) • cg Φ x) (cg Φ x)) s := fun s => by
        have d0 : HasDerivAt (fun s : ℝ => x + (s * τ) • cg Φ x) (τ • cg Φ x) s := by
          have := ((hasDerivAt_id s).mul_const τ).smul_const (cg Φ x)
          simpa using this.const_add x
        have d1 := (cd.differentiable one_ne_zero (x + (s * τ) • cg Φ x)).hasFDerivAt.comp_hasDerivAt s d0
        rw [map_smul, smul_eq_mul] at d1
        exact d1
      have key := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := h') (C := c) (fun s _ => (dh s).continuousAt.continuousWithinAt)
        (fun s _ => (dh s).differentiableAt.differentiableWithinAt) (fun s hs' => by
          rw [(dh s).deriv]
          rw [interior_Icc] at hs'
          have := h1 (s * τ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs'.1.le hτ.le)]; nlinarith [hs'.2]) x ⟨hx1, abs_le.2 ⟨hx, h⟩⟩
          exact mul_le_mul_of_nonneg_left (by linarith) hτ.le) 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
      have e0 : h' 0 = Φ x := by simp [h']
      rw [e0] at key
      change _ ≤ h' t
      linarith
    · refine (min_le_right _ _).trans ?_
      have := h2 (t * τ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht.1 hτ.le)]; nlinarith [ht.2]) x hx1
      have := abs_lt.1 this
      change μ / 2 ≤ _
      linarith [this.1, not_le.1 h]
  have hq : (0 : ℝ) < 3 ^ Fintype.card ι := by positivity
  let ω := c / (8 * U * 3 ^ Fintype.card ι)
  have hω : 0 < ω := by positivity
  have Kb := isCompact_closedBall (0 : ι → ℝ) |B|
  have ca : Continuous fun p : (ι → ℝ) × (ι → ℝ) => p.2 + p.1 := by fun_prop
  obtain ⟨δ3, hδ3, h3⟩ := tube Kb (F := fun p : (ι → ℝ) × (ι → ℝ) => ‖fderiv ℝ Φ (p.2 + p.1) - fderiv ℝ Φ p.2‖) (((cfd.comp ca).sub (cfd.comp continuous_snd)).norm) 0 (r := ω) (by
    intro x _; simp only [add_zero, sub_self, norm_zero]; exact hω)
  have hcc : 0 < min c c' := lt_min hc hc'
  obtain ⟨δ4, hδ4, h4⟩ := tube Kb (F := fun p : (ι → ℝ) × (ι → ℝ) => |Φ p.2 - Φ (p.2 + p.1)|) (((cΦ.comp continuous_snd).sub (cΦ.comp ca)).abs) 0 (r := min c c' / 2) (by
    intro x _; simp only [add_zero, sub_self, abs_zero]; linarith)
  let η := min (min (δ3 / 2) (δ4 / 2)) (min (min c c' / (4 * ω)) (μ / (2 * ω)))
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by positivity) (by positivity))
  have e3 : η < δ3 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have e4 : η < δ4 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have e5 : η ≤ min c c' / (4 * ω) := (min_le_right _ _).trans (min_le_left _ _)
  have e6 : η ≤ μ / (2 * ω) := (min_le_right _ _).trans (min_le_right _ _)
  have inB : ∀ {x : ι → ℝ}, ‖x‖ ≤ |B| → x ∈ closedBall (0 : ι → ℝ) |B| := fun h => by simpa using h
  obtain ⟨N, hN⟩ := exists_nat_ge (|B| / η)
  refine ⟨u, |B|, U, c, c', μ, ω, η, N, ⟨cΦ, cu, fun g x => ?_, hμ, hc, hc', fun x hx => (hb x (by linarith)).trans (le_abs_self B), fun x hx => ?_, hU, hp, hη, hω, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change τ • cg Φ (pa g x) = pa g (τ • cg Φ x); rw [cg_smul cd]; rfl
  · have := hU0 x (inB hx); have := le_abs_self U0; change _ ≤ |U0| + 1; linarith
  · intro V _ w p x hx h0 hs hn hc
    have t1 : ∀ v, w v ≠ 0 → |Φ (p v) - Φ x - fderiv ℝ Φ x (p v - x)| ≤ ω * η := fun v hv => by
      have h5 := (convex_closedBall x η).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := Φ) (f' := fun y => fderiv ℝ Φ y) (φ := fderiv ℝ Φ x) (C := ω)
        (fun y _ => (cd.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt) (fun y hy => by
          have h6 := h3 (y - x) (by rw [dist_zero_right, ← dist_eq_norm]; exact lt_of_le_of_lt (mem_closedBall.1 hy) e3) x (inB hx)
          simp only [add_sub_cancel] at h6; exact h6.le) (mem_closedBall_self hη.le) (y := p v) (by rw [mem_closedBall, dist_eq_norm]; exact hn v hv)
      rw [Real.norm_eq_abs] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left (hn v hv) hω.le)
    have t2 : ∑ v, w v * Φ (p v) - Φ x = ∑ v, w v * (Φ (p v) - Φ x - fderiv ℝ Φ x (p v - x)) := by
      have a1 : ∑ v, w v * (fderiv ℝ Φ x (p v - x)) = 0 := by
        have : ∑ v, w v * (fderiv ℝ Φ x (p v - x)) = fderiv ℝ Φ x (∑ v, w v • (p v - x)) := by rw [map_sum]; exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
        rw [this]
        simp only [smul_sub]
        rw [Finset.sum_sub_distrib, hc, ← Finset.sum_smul, hs, one_smul, sub_self, map_zero]
      simp only [mul_sub] at a1 ⊢
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, a1, ← Finset.sum_mul, hs, one_mul, sub_zero]
    rw [t2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => (?_ : _ ≤ w v * (ω * η))).trans (by rw [← Finset.sum_mul, hs, one_mul]))
    rw [abs_mul, abs_of_nonneg (h0 v)]
    by_cases hv : w v = 0
    · rw [hv, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (t1 v hv) (h0 v)
  · intro x y hx hxy
    have := h4 (y - x) (by rw [dist_zero_right, norm_sub_rev]; exact lt_of_le_of_lt hxy e4) x (inB hx)
    simp only [add_sub_cancel] at this; exact this
  · have := (le_div_iff₀ (by positivity)).1 e5; linarith
  · have := (le_div_iff₀ (by positivity)).1 e6; nlinarith
  · refine le_of_eq ?_
    change 8 * U * (c / (8 * U * 3 ^ Fintype.card ι)) * 3 ^ Fintype.card ι = c
    field_simp
  · exact ((div_le_iff₀ hη).1 hN).trans (le_of_eq (mul_comm _ _))

/-- **A finite complex for an open set with a regular boundary.** -/
theorem open_model [Pv G Φ] (cd : ContDiff ℝ 1 Φ) {B : ℝ} (hb : ∀ x, -1 ≤ Φ x → ‖x‖ ≤ B) (reg : ∀ x, Φ x = 0 → fderiv ℝ Φ x ≠ 0) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MulAction G V) (K : Finset (Finset V)) (_ : GInv G K), F1.IsComplex K ∧ GEquiv G (Pos Φ) (R K) := by
  obtain ⟨u, B, U, c, c', μ, ω, η, N, H⟩ := dat_ex (G := G) cd hb reg
  refine ⟨_, inferInstance, inferInstance, inferInstance, KP Φ η N, inferInstance, ?_, H.model⟩
  constructor
  · exact mem_KP.2 ⟨fun v hv => absurd hv (Finset.notMem_empty v), fun v hv => absurd hv (Finset.notMem_empty v)⟩
  · intro s hs t hts
    obtain ⟨h1, h2⟩ := mem_KP.1 hs
    exact mem_KP.2 ⟨fun v hv => h1 v (hts hv), fun v hv w hw => h2 v (hts hv) w (hts hw)⟩

end N3RATL

end PartTD

noncomputable section PartU9

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option maxSynthPendingDepth 3

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex N3CANC

open scoped MonoidAlgebra ContinuousMap

section alg

variable {N : Type} [Group N] [Finite N]

/-- a surjection onto a lattice with stably free kernel splits -/
theorem split_ker {F L : Type} [AddCommGroup F] [Module ℤ[N] F] [AddCommGroup L] [Module ℤ[N] L] [Module.Finite ℤ L] (hL : TF L) (b : F →ₗ[ℤ[N]] L) (hb : Surjective b)
    (hK : StFree ℤ[N] (LinearMap.ker b)) : ∃ e : F ≃ₗ[ℤ[N]] (LinearMap.ker b × L), ∀ x, (e x).2 = b x := by
  have := Fintype.ofFinite N
  have := hL.free
  obtain ⟨m, n, ⟨φ⟩⟩ := hK
  have key : ∀ i : Fin n, ∃ h' : F →ₗ[ℤ[N]] ℤ[N], ∀ k : LinearMap.ker b, h' k = φ (k, 0) i := fun i =>
    hext_ZN b hb (LinearMap.proj i ∘ₗ φ.toLinearMap ∘ₗ LinearMap.inl _ _ _)
  choose h' hh using key
  let ρ : F →ₗ[ℤ[N]] LinearMap.ker b := LinearMap.fst _ _ _ ∘ₗ φ.symm.toLinearMap ∘ₗ LinearMap.pi h'
  have hρ : ∀ k : LinearMap.ker b, ρ k = k := fun k => by
    have : LinearMap.pi h' (k : F) = φ (k, 0) := funext fun i => hh i k
    change (φ.symm (LinearMap.pi h' (k : F))).1 = k
    rw [this, LinearEquiv.symm_apply_apply]
  refine ⟨LinearEquiv.ofBijective (ρ.prod b) ⟨?_, ?_⟩, fun x => rfl⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ρ x = 0 := congrArg Prod.fst hx
    have h2 : b x = 0 := congrArg Prod.snd hx
    have h3 := hρ ⟨x, h2⟩
    exact congrArg Subtype.val (h3.symm.trans h1)
  · rintro ⟨k, l⟩
    obtain ⟨x, rfl⟩ := hb l
    refine ⟨x - ρ x + k, Prod.ext ?_ ?_⟩
    · change ρ (x - ρ x + k) = k
      rw [map_add, map_sub, hρ, hρ, sub_self, zero_add]
    · change b (x - ρ x + k) = b x
      rw [map_add, map_sub, LinearMap.mem_ker.1 (ρ x).2, LinearMap.mem_ker.1 k.2, sub_zero, add_zero]

/-- the quotient of a stably free lattice by a stably free submodule, if it is a lattice, is stably free -/
theorem stfree_quot {F L K : Type} [AddCommGroup F] [Module ℤ[N] F] [AddCommGroup L] [Module ℤ[N] L] [AddCommGroup K] [Module ℤ[N] K] [Module.Finite ℤ L] (hL : TF L)
    (b : F →ₗ[ℤ[N]] L) (hb : Surjective b) (i : K →ₗ[ℤ[N]] F) (hi : Injective i) (hex : ∀ x, b x = 0 ↔ ∃ k, i k = x) (hK : StFree ℤ[N] K) (hF : StFree ℤ[N] F) :
    StFree ℤ[N] (LinearMap.ker b) ∧ StFree ℤ[N] L := by
  let e0 : K ≃ₗ[ℤ[N]] LinearMap.ker b := LinearEquiv.ofBijective (i.codRestrict _ fun k => (hex _).2 ⟨k, rfl⟩)
    ⟨fun x y h => hi (congrArg Subtype.val h), fun y => by obtain ⟨k, hk⟩ := (hex y).1 y.2; exact ⟨k, Subtype.ext hk⟩⟩
  have h1 := hK.of_equiv e0
  refine ⟨h1, ?_⟩
  obtain ⟨e, -⟩ := split_ker hL b hb h1
  obtain ⟨m, n, ⟨φ⟩⟩ := h1
  obtain ⟨c, d, ⟨ψ⟩⟩ := hF
  let K' := LinearMap.ker b
  refine ⟨n + c, d + m, ⟨?_⟩⟩
  let e1 : (L × (Fin (n + c) → ℤ[N])) ≃ₗ[ℤ[N]] (L × ((Fin n → ℤ[N]) × (Fin c → ℤ[N]))) := LinearEquiv.prodCongr (LinearEquiv.refl _ L) (finAdd _ n c).symm
  let e2 : (L × ((Fin n → ℤ[N]) × (Fin c → ℤ[N]))) ≃ₗ[ℤ[N]] (L × ((K' × (Fin m → ℤ[N])) × (Fin c → ℤ[N]))) :=
    LinearEquiv.prodCongr (LinearEquiv.refl _ L) (LinearEquiv.prodCongr φ.symm (LinearEquiv.refl _ _))
  let e3 : (L × ((K' × (Fin m → ℤ[N])) × (Fin c → ℤ[N]))) ≃ₗ[ℤ[N]] (L × (K' × ((Fin m → ℤ[N]) × (Fin c → ℤ[N])))) :=
    LinearEquiv.prodCongr (LinearEquiv.refl _ L) (LinearEquiv.prodAssoc _ K' _ _)
  let e4 : (L × (K' × ((Fin m → ℤ[N]) × (Fin c → ℤ[N])))) ≃ₗ[ℤ[N]] ((L × K') × ((Fin m → ℤ[N]) × (Fin c → ℤ[N]))) := (LinearEquiv.prodAssoc _ L K' _).symm
  let e5 : ((L × K') × ((Fin m → ℤ[N]) × (Fin c → ℤ[N]))) ≃ₗ[ℤ[N]] (F × ((Fin c → ℤ[N]) × (Fin m → ℤ[N]))) :=
    LinearEquiv.prodCongr ((LinearEquiv.prodComm _ L K').trans e.symm) (LinearEquiv.prodComm _ _ _)
  let e6 : (F × ((Fin c → ℤ[N]) × (Fin m → ℤ[N]))) ≃ₗ[ℤ[N]] ((F × (Fin c → ℤ[N])) × (Fin m → ℤ[N])) := (LinearEquiv.prodAssoc _ F _ _).symm
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans ((LinearEquiv.prodCongr ψ (LinearEquiv.refl _ _)).trans (finAdd _ d m)))))))

/-- change of the target of a stable isomorphism by a stably free kernel -/
theorem stable_quot {KX K' K : Type} [AddCommGroup KX] [Module ℤ[N] KX] [AddCommGroup K'] [Module ℤ[N] K'] [AddCommGroup K] [Module ℤ[N] K] [Module.Finite ℤ K] (hK : TF K)
    (π : K' →ₗ[ℤ[N]] K) (hπ : Surjective π) (hk : StFree ℤ[N] (LinearMap.ker π)) (fK : KX →ₗ[ℤ[N]] K') {b c : ℕ}
    (Φ : (KX × (Fin b → ℤ[N])) ≃ₗ[ℤ[N]] (K' × (Fin c → ℤ[N]))) (hΦ : ∀ x, (Φ (x, 0)).1 = fK x) :
    ∃ (b' c' : ℕ) (Φ' : (KX × (Fin b' → ℤ[N])) ≃ₗ[ℤ[N]] (K × (Fin c' → ℤ[N]))), ∀ x, (Φ' (x, 0)).1 = π (fK x) := by
  obtain ⟨e, he⟩ := split_ker hK π hπ hk
  obtain ⟨m, n, ⟨φ⟩⟩ := hk
  let B := LinearMap.ker π
  let e1 : (KX × (Fin (b + m) → ℤ[N])) ≃ₗ[ℤ[N]] (KX × ((Fin b → ℤ[N]) × (Fin m → ℤ[N]))) := LinearEquiv.prodCongr (LinearEquiv.refl _ KX) (finAdd _ b m).symm
  let e2 : (KX × ((Fin b → ℤ[N]) × (Fin m → ℤ[N]))) ≃ₗ[ℤ[N]] ((KX × (Fin b → ℤ[N])) × (Fin m → ℤ[N])) := (LinearEquiv.prodAssoc _ KX _ _).symm
  let e3 : ((KX × (Fin b → ℤ[N])) × (Fin m → ℤ[N])) ≃ₗ[ℤ[N]] ((K' × (Fin c → ℤ[N])) × (Fin m → ℤ[N])) := LinearEquiv.prodCongr Φ (LinearEquiv.refl _ _)
  let e4 : ((K' × (Fin c → ℤ[N])) × (Fin m → ℤ[N])) ≃ₗ[ℤ[N]] ((B × K) × ((Fin c → ℤ[N]) × (Fin m → ℤ[N]))) :=
    (LinearEquiv.prodAssoc _ K' _ _).trans (LinearEquiv.prodCongr e (LinearEquiv.refl _ _))
  let e5 : ((B × K) × ((Fin c → ℤ[N]) × (Fin m → ℤ[N]))) ≃ₗ[ℤ[N]] (K × (B × ((Fin c → ℤ[N]) × (Fin m → ℤ[N])))) :=
    (LinearEquiv.prodCongr (LinearEquiv.prodComm _ B K) (LinearEquiv.refl _ _)).trans (LinearEquiv.prodAssoc _ K B _)
  let e6 : (B × ((Fin c → ℤ[N]) × (Fin m → ℤ[N]))) ≃ₗ[ℤ[N]] (Fin (n + c) → ℤ[N]) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl _ B) (LinearEquiv.prodComm _ _ _)).trans ((LinearEquiv.prodAssoc _ B _ _).symm.trans ((LinearEquiv.prodCongr φ (LinearEquiv.refl _ _)).trans (finAdd _ n c)))
  refine ⟨b + m, n + c, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (LinearEquiv.prodCongr (LinearEquiv.refl _ K) e6))))), fun x => ?_⟩
  have h0 : (finAdd ℤ[N] b m).symm 0 = (0, 0) := map_zero _
  change (e (Φ (x, ((finAdd ℤ[N] b m).symm 0).1)).1).2 = _
  rw [h0, he, hΦ]

end alg

section tgt

variable {N : Type} [Group N] [Finite N] {Y : Type} [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] {T : Set Y} [RelCWComplex (univ : Set Y) T]
  (b : CellAct N T) [∀ i, Finite (cell (univ : Set Y) i)]

/-- the pair (space, cells of dimension less than `i`) -/
def CellAct.rP (i : ℕ) : IPair N Y := ⟨Sk univ i, univ, subset_univ _, b.sk_inv i, fun _ => mapsTo_univ _ _⟩

/-- the pair (space, empty set) -/
def wP (N Y : Type) [Group N] [MulAction N Y] : IPair N Y := ⟨∅, univ, empty_subset _, fun _ => mapsTo_empty _ _, fun _ => mapsTo_univ _ _⟩

omit [Finite N] [∀ i, Finite (cell (univ : Set Y) i)] in
theorem empty_zero (q i : ℕ) (hT : ∀ k ≥ q, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0) (hi : q ≤ i) (z : Hp i (empty_subset (Sk (univ : Set Y) i))) : z = 0 := by
  have h0 : Sk (univ : Set Y) 0 ⊆ Sk univ i := skm (Nat.zero_le _)
  have h1 : ic i (empty_subset _) h0 subset_rfl (empty_subset _) z = 0 := sk_zero_of (Nat.zero_le _) (Or.inr le_rfl) h0 _
  obtain ⟨s, hs⟩ := (ex_tot i (empty_subset _) h0 z).1 h1
  rw [← hs, hT i hi s, map_zero]

omit [Finite N] [∀ i, Finite (cell (univ : Set Y) i)] in
theorem rel_up (q i : ℕ) (hT : ∀ k ≥ q, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0) (hY : ∀ k > q, ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0) (hi : q ≤ i)
    (z : Hp (i + 1) (subset_univ (Sk (univ : Set Y) i))) : z = 0 := by
  obtain ⟨w, hw⟩ := (ex_out i (empty_subset _) (subset_univ (Sk (univ : Set Y) i)) z).1 (empty_zero q i hT hi _)
  rw [← hw]
  have : w = 0 := hY (i + 1) (by omega) w
  rw [this, map_zero]

/-- the groups `H_i(Y, Y^{i-1})` for `i ≥ q` have no torsion -/
theorem rP_tf (p i : ℕ) (hT : ∀ k ≥ p + 1, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0) (hTt : TF (Hp p (empty_subset (Sk (univ : Set Y) 0))))
    (hY : ∀ k > p + 1, ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0) (hYt : TF (Hp (p + 1) (empty_subset (univ : Set Y)))) (hi : p + 1 ≤ i) :
    TF (Hp i (subset_univ (Sk (univ : Set Y) i))) := by
  intro n z hn hz
  rcases eq_or_lt_of_le hi with rfl | hi
  · have h1 : bd p (empty_subset _) (subset_univ (Sk (univ : Set Y) (p + 1))) z = 0 := sk_tf p hTt n _ hn (by rw [← map_zsmul, hz, map_zero])
    obtain ⟨w, hw⟩ := (ex_out p (empty_subset _) (subset_univ (Sk (univ : Set Y) (p + 1))) z).1 h1
    have h2 : ic (p + 1) (empty_subset (univ : Set Y)) (subset_univ (Sk (univ : Set Y) (p + 1))) subset_rfl (empty_subset _) (n • w) = 0 := by rw [map_zsmul, hw, hz]
    obtain ⟨s, hs⟩ := (ex_tot (p + 1) (empty_subset _) (subset_univ (Sk (univ : Set Y) (p + 1))) (n • w)).1 h2
    rw [empty_zero (p + 1) (p + 1) hT le_rfl s, map_zero] at hs
    rw [← hw, hYt n w hn hs.symm, map_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 : bd j (sk_succ univ j) (subset_univ (Sk (univ : Set Y) (j + 1))) z = 0 := chain_tf j n _ hn (by rw [← map_zsmul, hz, map_zero])
    obtain ⟨w, hw⟩ := (ex_out j (sk_succ univ j) (subset_univ (Sk (univ : Set Y) (j + 1))) z).1 h1
    rw [← hw, rel_up (p + 1) j hT hY (by omega) w, map_zero]

/-- the map `C_i → H_i(Y, Y^{i-1})` -/
def CellAct.cL (i : ℕ) : HM i (b.skP i) →ₗ[ℤ[N]] HM i (b.rP i) := hmL i (b.skP i) (b.rP i) id continuousOn_id (mapsTo_univ _ _) (mapsTo_id _) (eqv_id _)

/-- the map `H_{i+1}(Y, Y^i) → C_i` -/
def CellAct.eL (i : ℕ) : HM (i + 1) (b.rP (i + 1)) →ₗ[ℤ[N]] HM i (b.skP i) := bdL i (b.skP i) (b.rP (i + 1)) rfl

theorem CellAct.eL_apply (i : ℕ) (x : HM (i + 1) (b.rP (i + 1))) : b.eL i x = bd i (sk_succ univ i) (subset_univ (Sk (univ : Set Y) (i + 1))) x := by
  refine (bdL_apply i (b.skP i) (b.rP (i + 1)) rfl x).trans ?_
  exact ic_self _ _ _ _

theorem fin_hp (M : ℕ) (hM : (univ : Set Y) ⊆ Sk univ M) (i : ℕ) : Module.Finite ℤ (HM i (b.rP i)) := by
  have := Fintype.ofFinite N
  obtain ⟨t, ⟨e⟩⟩ := b.chain_free i
  have h1 : Module.Finite ℤ (HM i (b.skP i)) := Module.Finite.equiv e.symm.toAddEquiv.toIntLinearEquiv
  refine Module.Finite.of_surjective (b.cL i).toAddMonoidHom.toIntLinearMap fun z => ?_
  obtain ⟨w, hw⟩ := (ex_tot i (sk_succ univ i) (subset_univ (Sk (univ : Set Y) (i + 1))) z).1 (top_zero hM (Nat.lt_succ_self i) _ _)
  exact ⟨w, hw⟩

/-- **the groups `H_i(Y, Y^{i-1})`, `i ≥ q`, are stably free** -/
theorem rP_stfree (p M : ℕ) (hM : (univ : Set Y) ⊆ Sk univ M) (hT : ∀ k ≥ p + 1, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0) (hTt : TF (Hp p (empty_subset (Sk (univ : Set Y) 0))))
    (hY : ∀ k > p + 1, ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0) (hYt : TF (Hp (p + 1) (empty_subset (univ : Set Y)))) :
    ∀ j i : ℕ, p + 1 ≤ i → M ≤ i + j → StFree ℤ[N] (HM i (b.rP i)) := by
  have := Fintype.ofFinite N
  intro j
  induction j with
  | zero =>
    intro i hi hM'
    have hz : ∀ z : HM i (b.rP i), z = 0 := fun z => by
      have h1 : (univ : Set Y) ⊆ Sk univ i := hM.trans (skm hM')
      have h2 := ic_ic i (h := subset_univ (Sk (univ : Set Y) i)) (h' := subset_refl (Sk (univ : Set Y) i)) (h'' := subset_univ (Sk (univ : Set Y) i)) h1 subset_rfl (subset_univ _) subset_rfl z
      rw [refl_zero i (subset_refl _) (ic i (subset_univ (Sk (univ : Set Y) i)) (subset_refl (Sk (univ : Set Y) i)) h1 subset_rfl z), map_zero] at h2
      exact (ic_self i _ _ z).symm.trans h2.symm
    have : Subsingleton (HM i (b.rP i)) := ⟨fun x y => (hz x).trans (hz y).symm⟩
    refine (StFree.pi (R := ℤ[N]) 0).of_equiv ⟨⟨⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | succ j ih =>
    intro i hi hM'
    have h1 := ih (i + 1) (by omega) (by omega)
    have := fin_hp b M hM i
    obtain ⟨t, ⟨e⟩⟩ := b.chain_free i
    have htf : TF (HM i (b.rP i)) := rP_tf p i hT hTt hY hYt hi
    refine (stfree_quot (F := HM i (b.skP i)) (L := HM i (b.rP i)) htf (b.cL i) ?_ (b.eL i) ?_ ?_ h1 (StFree.of_equiv e.symm (StFree.pi t))).2
    · intro z
      exact (ex_tot i (sk_succ univ i) (subset_univ (Sk (univ : Set Y) (i + 1))) z).1 (top_zero hM (Nat.lt_succ_self i) _ _)
    · rw [injective_iff_map_eq_zero]
      intro z hz
      rw [b.eL_apply] at hz
      obtain ⟨w, hw⟩ := (ex_out i (sk_succ univ i) (subset_univ (Sk (univ : Set Y) (i + 1))) z).1 hz
      rw [← hw, rel_up (p + 1) i hT hY hi w, map_zero]; rfl
    · intro x
      refine (ex_in i (sk_succ univ i) (subset_univ (Sk (univ : Set Y) (i + 1))) x).trans ⟨fun ⟨w, hw⟩ => ⟨w, (b.eL_apply i w).trans hw⟩, fun ⟨w, hw⟩ => ⟨w, (b.eL_apply i w).symm.trans hw⟩⟩

def CellAct.pL (i : ℕ) : HM i (b.topP i) →ₗ[ℤ[N]] HM i (wP N Y) := hmL i (b.topP i) (wP N Y) id continuousOn_id (mapsTo_univ _ _) (mapsTo_empty _ _) (eqv_id _)

theorem pL_facts (p M : ℕ) (hM : (univ : Set Y) ⊆ Sk univ M) (hT : ∀ k ≥ p + 1, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0) (hTt : TF (Hp p (empty_subset (Sk (univ : Set Y) 0))))
    (hY : ∀ k > p + 1, ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0) (hYt : TF (Hp (p + 1) (empty_subset (univ : Set Y)))) :
    Surjective (b.pL (p + 1)) ∧ StFree ℤ[N] (LinearMap.ker (b.pL (p + 1))) := by
  have h1 := rP_stfree b p M hM hT hTt hY hYt M (p + 1 + 1) (by omega) (by omega)
  refine ⟨fun z => (ex_tot (p + 1) (empty_subset _) (subset_univ (Sk (univ : Set Y) (p + 1 + 1))) z).1 (top_zero hM (Nat.lt_succ_self (p + 1)) _ _), ?_⟩
  let d : HM (p + 1 + 1) (b.rP (p + 1 + 1)) →ₗ[ℤ[N]] HM (p + 1) (b.topP (p + 1)) := bdL (p + 1) (b.topP (p + 1)) (b.rP (p + 1 + 1)) rfl
  have hd : ∀ x, d x = bd (p + 1) (empty_subset _) (subset_univ (Sk (univ : Set Y) (p + 1 + 1))) x := fun x =>
    (bdL_apply (p + 1) (b.topP (p + 1)) (b.rP (p + 1 + 1)) rfl x).trans (ic_self _ _ _ _)
  have hdi : Injective d := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hd] at hz
    obtain ⟨w, hw⟩ := (ex_out (p + 1) (empty_subset _) (subset_univ (Sk (univ : Set Y) (p + 1 + 1))) z).1 hz
    have : w = 0 := hY (p + 1 + 1) (by omega) w
    rw [← hw, this, map_zero]; rfl
  have hex : ∀ x, b.pL (p + 1) x = 0 ↔ ∃ w, d w = x := fun x =>
    (ex_in (p + 1) (empty_subset _) (subset_univ (Sk (univ : Set Y) (p + 1 + 1))) x).trans ⟨fun ⟨w, hw⟩ => ⟨w, (hd w).trans hw⟩, fun ⟨w, hw⟩ => ⟨w, (hd w).symm.trans hw⟩⟩
  exact h1.of_equiv (LinearEquiv.ofBijective (d.codRestrict (LinearMap.ker (b.pL (p + 1))) fun k => (hex _).2 ⟨k, rfl⟩)
    ⟨fun x y h => hdi (congrArg Subtype.val h), fun y => by obtain ⟨k, hk⟩ := (hex y).1 y.2; exact ⟨k, Subtype.ext hk⟩⟩)

end tgt

section asym

variable {N : Type} [Group N] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] {S : Set X} [RelCWComplex (univ : Set X) S] {T : Set Y} [RelCWComplex (univ : Set Y) T]
  (a : CellAct N S) (b : CellAct N T)
  (f : X → Y) (hf : Continuous f) (he : ∀ g : N, ∀ x, f (g • x) = g • f x) (hs : ∀ i, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i))

/-- **Realization of the correction by a change of the map on the top cells**, for a target of any finite dimension. -/
theorem realize' (n : ℕ) (hMX : (univ : Set X) ⊆ Sk univ (n + 3))
    (hY : ∀ y : Y, ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y y)) (hSY : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0)
    (δ : HM (n + 2) (a.skP (n + 2)) →ₗ[ℤ[N]] HM (n + 2) (wP N Y)) :
    ∃ (f' : X → Y) (hf' : Continuous f'), (∀ g : N, ∀ x, f' (g • x) = g • f' x) ∧ (∀ x ∈ Sk (univ : Set X) (n + 2), f' x = f x) ∧
      ∀ x : Hp (n + 2) (empty_subset (univ : Set X)),
          hm (n + 2) (empty_subset _) (empty_subset _) f' hf'.continuousOn (mapsTo_univ _ _) (mapsTo_empty _ _) x =
        (b.pL (n + 2) (kL a b f hf he hs (n + 2) (ic (n + 2) (empty_subset (univ : Set X)) (empty_subset (Sk (univ : Set X) (n + 3))) hMX subset_rfl x)) +
          δ (a.jL (n + 2) (ic (n + 2) (empty_subset (univ : Set X)) (empty_subset (Sk (univ : Set X) (n + 3))) hMX subset_rfl x)) : HM (n + 2) (wP N Y)) := by
  classical
  obtain ⟨r, γ, r1, r2, r3, r4⟩ := a.exists_rep (n + 2)
  have hB := fun j : cell (univ : Set X) (n + 2) => (hs (n + 2)).comp (cell_sph (n + 2) j)
  have hφ := fun j : cell (univ : Set X) (n + 2) => hf.comp_continuousOn (continuousOn (n + 2) j)
  let Q : IPair N Y := b.rP (n + 2)
  have key : ∀ j : cell (univ : Set X) (n + 2), ∃ (φ' : (Fin (n + 2) → ℝ) → Y) (hc : ContinuousOn φ' (closedBall 0 1)) (hh : ∀ x ∈ sphere (0 : Fin (n + 2) → ℝ) 1, φ' x = f (map (n + 2) j x)),
      hm (n + 2) (hsb _) (subset_univ (Sk (univ : Set Y) (n + 2))) φ' hc (mapsTo_univ _ _) (fun x hx => (hh x hx).symm ▸ hB j hx) (u (n + 2)) =
        hm (n + 2) (hsb _) (subset_univ (Sk (univ : Set Y) (n + 2))) (fun x => f (map (n + 2) j x)) (hφ j) (mapsTo_univ _ _) (hB j) (u (n + 2)) +
        ic (n + 2) (empty_subset (univ : Set Y)) (subset_univ (Sk (univ : Set Y) (n + 2))) subset_rfl (empty_subset _) (δ (a.clH (n + 2) j)) := by
    intro j
    let y := f (map (n + 2) j (vv (n + 1)))
    have hy : y ∈ Sk (univ : Set Y) (n + 2) := hB j (mem_sphere_zero_iff_norm.2 vv_norm)
    obtain ⟨ψ, hc, h0, h1⟩ := hur n y (hY y) (ic (n + 2) (empty_subset (univ : Set Y)) (subset_univ ({y} : Set Y)) subset_rfl (empty_subset _) (δ (a.clH (n + 2) j)))
    obtain ⟨φ', hc', h2, h3⟩ := mod_cell (m := n + 1) (fun x => f (map (n + 2) j x)) (hφ j) (Sk (univ : Set Y) (n + 2)) (hB j) ψ hc h0
    refine ⟨φ', hc', h2, (h3 _).trans (congrArg _ ?_)⟩
    have h4 := ic_hm (n + 2) (h := hsb (n + 2)) (h' := subset_univ ({y} : Set Y)) (h'' := subset_univ (Sk (univ : Set Y) (n + 2))) ψ hc (mapsTo_univ _ _) h0 subset_rfl (singleton_subset_iff.2 hy) (u (n + 2))
    exact h4.symm.trans ((congrArg _ h1).trans (ic_ic (n + 2) (h := empty_subset (univ : Set Y)) (h' := subset_univ ({y} : Set Y))
      (h'' := subset_univ (Sk (univ : Set Y) (n + 2))) subset_rfl (empty_subset _) subset_rfl (singleton_subset_iff.2 hy) _))
  choose φ' hc hh hform using key
  obtain ⟨Ψ, p1, p2, p3, p4⟩ := a.spread (n + 2) f (fun g x _ => he g x) r γ r1 r2 r3 φ' hc hh
  obtain ⟨f', e1, e2, e3, e4⟩ := a.ext_step (n + 2) f hf.continuousOn (fun g x _ => he g x) Ψ p1 p2 p3
  have hf' : Continuous f' := continuousOn_univ.1 (e1.mono hMX)
  have he' : ∀ g : N, ∀ x, f' (g • x) = g • f' x := fun g x => e4 g x (hMX (mem_univ x))
  have hsk : MapsTo f' (Sk (univ : Set X) (n + 2)) (Sk (univ : Set Y) (n + 2)) := fun x hx => by rw [e2 x hx]; exact hs (n + 2) hx
  let F' : HM (n + 2) (a.skP (n + 2)) →ₗ[ℤ[N]] HM (n + 2) Q := hmL (n + 2) (a.skP (n + 2)) Q f' hf'.continuousOn (mapsTo_univ _ _) hsk (fun g x _ => he' g x)
  let F : HM (n + 2) (a.skP (n + 2)) →ₗ[ℤ[N]] HM (n + 2) Q := hmL (n + 2) (a.skP (n + 2)) Q f hf.continuousOn (mapsTo_univ _ _) (hs _) (fun g x _ => he g x)
  let I : HM (n + 2) (wP N Y) →ₗ[ℤ[N]] HM (n + 2) Q := hmL (n + 2) (wP N Y) Q id continuousOn_id (mapsTo_univ _ _) (mapsTo_empty _ _) (eqv_id _)
  have hrep : ∀ j, r j = j → F' (a.clH (n + 2) j) = F (a.clH (n + 2) j) + I (δ (a.clH (n + 2) j)) := by
    intro j hj
    have hγ : γ j = 1 := a.free (n + 2) (γ j) j (by have := r1 j; rwa [hj] at this)
    have hval : ∀ y ∈ closedBall (0 : Fin (n + 2) → ℝ) 1, f' (map (n + 2) j y) = φ' j y := fun y hy => by rw [e3 j y hy, p4, hγ, hj, one_smul]
    have c1 : F' (a.clH (n + 2) j) = hm (n + 2) (hsb _) (subset_univ (Sk (univ : Set Y) (n + 2))) (φ' j) (hc j) (mapsTo_univ _ _) (fun x hx => (hh j x hx).symm ▸ hB j hx) (u (n + 2)) :=
      hm_comp (n + 2) (h := hsb (n + 2)) (h' := sk_succ univ (n + 2)) (h'' := subset_univ (Sk (univ : Set Y) (n + 2))) (map (n + 2) j) (continuousOn (n + 2) j) (cell_ball (n + 2) j) (cell_sph (n + 2) j)
        f' hf'.continuousOn (mapsTo_univ _ _) hsk (φ' j) (hc j) (mapsTo_univ _ _) (fun x hx => (hh j x hx).symm ▸ hB j hx) (fun y hy => (hval y hy).symm) (u (n + 2))
    have c2 : F (a.clH (n + 2) j) = hm (n + 2) (hsb _) (subset_univ (Sk (univ : Set Y) (n + 2))) (fun x => f (map (n + 2) j x)) (hφ j) (mapsTo_univ _ _) (hB j) (u (n + 2)) :=
      hm_comp (n + 2) (h := hsb (n + 2)) (h' := sk_succ univ (n + 2)) (h'' := subset_univ (Sk (univ : Set Y) (n + 2))) (map (n + 2) j) (continuousOn (n + 2) j) (cell_ball (n + 2) j) (cell_sph (n + 2) j)
        f hf.continuousOn (mapsTo_univ _ _) (hs _) (fun x => f (map (n + 2) j x)) (hφ j) (mapsTo_univ _ _) (hB j) (fun y hy => rfl) (u (n + 2))
    rw [c1, c2]
    exact hform j
  have hall : ∀ z : HM (n + 2) (a.skP (n + 2)), F' z = F z + I (δ z) := by
    have : (F'.toAddMonoidHom : Hp (n + 2) (sk_succ (univ : Set X) (n + 2)) →+ HM (n + 2) Q) = (F + I ∘ₗ δ).toAddMonoidHom := by
      refine cell_hom_ext (n + 2) _ _ fun j => ?_
      change F' (a.clH (n + 2) j) = (F + I ∘ₗ δ) (a.clH (n + 2) j)
      rw [← r1 j, ← a.smul_cl, map_smul, map_smul, hrep _ (r4 j)]; rfl
    exact fun z => DFunLike.congr_fun this z
  have hIi : Injective I := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨s, hs'⟩ := (ex_tot (n + 2) (empty_subset _) (subset_univ (Sk (univ : Set Y) (n + 2))) y).1 hy
    rw [← hs', empty_zero (n + 2) (n + 2) hSY le_rfl s]; exact map_zero _
  refine ⟨f', hf', he', e2, fun x => hIi ?_⟩
  rw [map_add]
  let x' : HM (n + 2) (a.topP (n + 2)) := ic (n + 2) (empty_subset (univ : Set X)) (empty_subset (Sk (univ : Set X) (n + 3))) hMX subset_rfl x
  have d1 : I (b.pL (n + 2) (kL a b f hf he hs (n + 2) x')) = F (a.jL (n + 2) x') := by
    have h1 := (sq (n + 2) (h := empty_subset (Sk (univ : Set X) (n + 3))) (h₂ := sk_succ univ (n + 2)) (h' := empty_subset (Sk (univ : Set Y) (n + 3))) (h₂' := subset_univ (Sk (univ : Set Y) (n + 2))) f
      subset_rfl (empty_subset _) (subset_univ _) (empty_subset _) hf.continuousOn (hs _) (mapsTo_empty _ _) hf.continuousOn (mapsTo_univ _ _) (hs _) x').symm
    exact (ic_ic (n + 2) (h := empty_subset (Sk (univ : Set Y) (n + 3))) (h' := empty_subset (univ : Set Y)) (h'' := subset_univ (Sk (univ : Set Y) (n + 2))) (subset_univ _) subset_rfl subset_rfl (empty_subset _)
      (kL a b f hf he hs (n + 2) x')).trans h1
  have d2 : F' (a.jL (n + 2) x') = F (a.jL (n + 2) x') + I (δ (a.jL (n + 2) x')) := hall _
  refine Eq.trans ?_ ((congrArg (· + I (δ (a.jL (n + 2) x'))) d1).trans d2.symm).symm
  have g1 : F' (a.jL (n + 2) x') = hm (n + 2) (empty_subset (univ : Set X)) (subset_univ (Sk (univ : Set Y) (n + 2))) f' hf'.continuousOn (mapsTo_univ _ _) (mapsTo_empty _ _) x := by
    have g2 : (a.jL (n + 2) x' : Hp (n + 2) (sk_succ univ (n + 2))) = ic (n + 2) (empty_subset (univ : Set X)) (sk_succ univ (n + 2)) hMX (empty_subset _) x :=
      ic_ic (n + 2) (h := empty_subset (univ : Set X)) (h' := empty_subset (Sk (univ : Set X) (n + 3))) (h'' := sk_succ univ (n + 2)) hMX subset_rfl subset_rfl (empty_subset _) x
    exact (congrArg F' g2).trans (hm_ic (n + 2) (h := empty_subset (univ : Set X)) (h' := sk_succ univ (n + 2)) (h'' := subset_univ (Sk (univ : Set Y) (n + 2))) hMX (empty_subset _) f' hf'.continuousOn (mapsTo_univ _ _) hsk x)
  refine Eq.trans ?_ g1.symm
  exact ic_hm (n + 2) (h := empty_subset (univ : Set X)) (h' := empty_subset (univ : Set Y)) (h'' := subset_univ (Sk (univ : Set Y) (n + 2))) f' hf'.continuousOn (mapsTo_univ _ _) (mapsTo_empty _ _) subset_rfl (empty_subset _) x

end asym

end N3LAT

end PartU9

noncomputable section PartUA

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option maxSynthPendingDepth 3

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex N3CANC AlgebraicTopology

open scoped MonoidAlgebra ContinuousMap

section top

variable {N : Type} [Group N] [Fintype N]

set_option maxHeartbeats 2000000 in
/-- **The algebraic correction with the conditions on the kernel of the free side.** -/
theorem top_alg_x (hJac : JacobinskiSFC.{0}) (χ : N →* ℤˣ) {F KX KY : Type} [AddCommGroup F] [Module ℤ[N] F] [AddCommGroup KX] [Module ℤ[N] KX] [AddCommGroup KY]
    [Module ℤ[N] KY] (t : ℕ) (eF : F ≃ₗ[ℤ[N]] (Fin t → ℤ[N])) (jX : KX →ₗ[ℤ[N]] F) (hj : Injective jX)
    (hprim : ∀ n : ℤ, n ≠ 0 → ∀ z, (∃ x, jX x = n • z) → ∃ x, jX x = z) (hKY : TF KY) [Module.Finite ℤ KY] (fK : KX →ₗ[ℤ[N]] KY) {b c : ℕ}
    (Φ : (KX × (Fin b → ℤ[N])) ≃ₗ[ℤ[N]] (KY × (Fin c → ℤ[N]))) (hΦ : ∀ x, (Φ (x, 0)).1 = fK x) (hrank : Module.finrank ℤ KX = Module.finrank ℤ KY)
    (hR : NoQuaternionFactor N (Tw χ KX)) (hJ : TraceHyp N (Tw χ KX)) : ∃ δ : F →ₗ[ℤ[N]] KY, Bijective fun x => fK x + δ (jX x) := by
  classical
  have : Module.Finite ℤ F := Module.Finite.equiv eF.symm.toAddEquiv.toIntLinearEquiv
  have : Module.Free ℤ F := Module.Free.of_equiv eF.symm.toAddEquiv.toIntLinearEquiv
  have hKXf : Module.Finite ℤ KX := Module.Finite.of_injective jX.toAddMonoidHom.toIntLinearMap hj
  have hKXt : TF KX := by
    intro n z hn hz
    refine hj ?_
    rw [map_zero]
    have h1 : n • jX z = 0 := by rw [← map_zsmul, hz, map_zero]
    exact (smul_eq_zero.1 h1).resolve_left hn
  have := hKXt.free
  have := hKY.free
  have hbc : b = c := by
    have e1 := Φ.toAddEquiv.toIntLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, hrank, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at e1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e1
    exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℤ) (M := ℤ[N])) (Nat.add_left_cancel e1)
  subst hbc
  let ι : (KX × (Fin b → ℤ[N])) →ₗ[ℤ[N]] (F × (Fin b → ℤ[N])) := jX.prodMap LinearMap.id
  have hι : Injective ι := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ h
    exact Prod.ext (hj (congrArg Prod.fst h)) (congrArg Prod.snd h : (ι (x, r)).2 = _)
  let u : (Fin b → ℤ[N]) →ₗ[ℤ[N]] (F × (Fin b → ℤ[N])) := ι ∘ₗ Φ.symm.toLinearMap ∘ₗ LinearMap.inr _ _ _
  have hu : ∀ r, u r = ι (Φ.symm (0, r)) := fun r => rfl
  have hui : Injective u := by
    intro r r' h
    exact congrArg Prod.snd (Φ.symm.injective (hι h))
  have hu1 : ∀ r, ∃ x, jX x = (u r).1 := fun r => ⟨(Φ.symm (0, r)).1, rfl⟩
  let L := F ⧸ LinearMap.range jX
  let Q := (F × (Fin b → ℤ[N])) ⧸ LinearMap.range u
  have : Module.Finite ℤ L := Module.Finite.of_surjective (LinearMap.range jX).mkQ.toAddMonoidHom.toIntLinearMap (Submodule.mkQ_surjective _)
  have : Module.Finite ℤ Q := Module.Finite.of_surjective (LinearMap.range u).mkQ.toAddMonoidHom.toIntLinearMap (Submodule.mkQ_surjective _)
  have hL : TF L := by
    intro n z hn hz
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [← map_zsmul] at hz
    exact (Submodule.Quotient.mk_eq_zero _).2 (hprim n hn z ((Submodule.Quotient.mk_eq_zero _).1 hz))
  have hQ : TF Q := by
    intro n m hn hm
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    rw [← map_zsmul] at hm
    obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).1 hm
    obtain ⟨x, hx⟩ := hprim n hn m.1 ⟨_, congrArg Prod.fst hr⟩
    have hm1 : m = ι (x, m.2) := Prod.ext hx.symm rfl
    have h1 : Φ.symm (0, r) = n • (x, m.2) := hι (by rw [← hu, map_zsmul, ← hm1]; exact hr)
    have h2 : (0, r) = n • Φ (x, m.2) := by rw [← map_zsmul, ← h1, LinearEquiv.apply_symm_apply]
    have h3 : (Φ (x, m.2)).1 = 0 := hKY n _ hn (congrArg Prod.fst h2).symm
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨(Φ (x, m.2)).2, ?_⟩
    have h4 : ((0 : KY), (Φ (x, m.2)).2) = Φ (x, m.2) := Prod.ext h3.symm rfl
    rw [hu, h4, LinearEquiv.symm_apply_apply, ← hm1]
  have := hL.free
  have := hQ.free
  let uI := LinearEquiv.ofInjective u hui
  have key : ∀ i : Fin b, ∃ h' : (F × (Fin b → ℤ[N])) →ₗ[ℤ[N]] ℤ[N], ∀ r, h' (u r) = r i := by
    intro i
    obtain ⟨h', hh⟩ := hext_ZN (LinearMap.range u).mkQ (Submodule.mkQ_surjective _)
      (LinearMap.proj i ∘ₗ uI.symm.toLinearMap ∘ₗ (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _)).toLinearMap)
    refine ⟨h', fun r => ?_⟩
    have h1 : u r ∈ LinearMap.ker (LinearMap.range u).mkQ := by rw [Submodule.ker_mkQ]; exact ⟨r, rfl⟩
    refine (hh ⟨u r, h1⟩).trans ?_
    have h2 : (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (LinearMap.range u))) ⟨u r, h1⟩ = uI r := Subtype.ext rfl
    exact congrFun ((congrArg uI.symm h2).trans (uI.symm_apply_apply r)) i
  choose h' hh' using key
  let ρ : (F × (Fin b → ℤ[N])) →ₗ[ℤ[N]] (Fin b → ℤ[N]) := LinearMap.pi h'
  have hρ : ∀ r, ρ (u r) = r := fun r => funext fun i => hh' i r
  let E := LinearMap.ker ρ
  let pE : (F × (Fin b → ℤ[N])) →ₗ[ℤ[N]] E := (LinearMap.id - u ∘ₗ ρ).codRestrict E fun m => by
    change ρ (m - u (ρ m)) = 0
    rw [map_sub, hρ, sub_self]
  have hpE : ∀ m, (pE m : F × (Fin b → ℤ[N])) = m - u (ρ m) := fun m => rfl
  have hpu : ∀ r, pE (u r) = 0 := fun r => Subtype.ext (by rw [hpE, hρ, sub_self]; rfl)
  let a : (F × (Fin b → ℤ[N])) →ₗ[ℤ[N]] (L × (Fin b → ℤ[N])) := (LinearMap.range jX).mkQ.prodMap LinearMap.id
  let β : (E × (Fin b → ℤ[N])) →ₗ[ℤ[N]] (L × (Fin b → ℤ[N])) := ((LinearMap.range jX).mkQ ∘ₗ LinearMap.fst _ _ _ ∘ₗ E.subtype).prodMap LinearMap.id
  have hpL : ∀ m, (LinearMap.range jX).mkQ (pE m : F × (Fin b → ℤ[N])).1 = (LinearMap.range jX).mkQ m.1 := by
    intro m
    rw [hpE, Prod.fst_sub, map_sub, sub_eq_self]
    exact (Submodule.Quotient.mk_eq_zero _).2 (hu1 _)
  have ha : Surjective a := (Submodule.mkQ_surjective _).prodMap surjective_id
  have hβ : Surjective β := by
    rintro ⟨l, r⟩
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ l
    exact ⟨(pE (z, 0), r), Prod.ext (hpL (z, 0)) rfl⟩
  let eA : (F × (Fin b → ℤ[N])) ≃ₗ[ℤ[N]] (Fin (t + b) → ℤ[N]) := (LinearEquiv.prodCongr eF (LinearEquiv.refl _ _)).trans (finAdd _ t b)
  let eE0 : (E × (Fin b → ℤ[N])) →ₗ[ℤ[N]] (F × (Fin b → ℤ[N])) := E.subtype.coprod u
  have heE : ∀ e r, eE0 (e, r) = e + u r := fun e r => LinearMap.coprod_apply _ _ _
  let eE : (E × (Fin b → ℤ[N])) ≃ₗ[ℤ[N]] (F × (Fin b → ℤ[N])) := LinearEquiv.ofBijective eE0 (by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨e, r⟩ h
      rw [heE] at h
      have h1 := congrArg ρ h
      rw [map_add, hρ, map_zero, show ρ (e : F × (Fin b → ℤ[N])) = 0 from e.2, zero_add] at h1
      rw [h1, map_zero, add_zero] at h
      exact Prod.ext (Subtype.ext h) h1
    · intro m
      refine ⟨(pE m, ρ m), ?_⟩
      rw [heE, hpE, sub_add_cancel])
  let κ0 : KY →ₗ[ℤ[N]] LinearMap.ker β := (LinearMap.inl _ _ _ ∘ₗ pE ∘ₗ ι ∘ₗ Φ.symm.toLinearMap ∘ₗ LinearMap.inl _ _ _).codRestrict _ fun k => by
    refine Prod.ext ?_ rfl
    refine (hpL (ι (Φ.symm (k, 0)))).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨(Φ.symm (k, 0)).1, rfl⟩)
  have hκ0 : ∀ k, (κ0 k : E × (Fin b → ℤ[N])) = (pE (ι (Φ.symm (k, 0))), 0) := fun k => rfl
  have hκb : Bijective κ0 := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro k hk
      have h1 : pE (ι (Φ.symm (k, 0))) = 0 := congrArg Prod.fst (congrArg Subtype.val hk)
      have h2 := congrArg Subtype.val h1
      rw [hpE] at h2
      have h3 : ι (Φ.symm (k, 0)) = ι (Φ.symm (0, ρ (ι (Φ.symm (k, 0))))) := sub_eq_zero.1 h2
      exact congrArg Prod.fst (Φ.symm.injective (hι h3))
    · rintro ⟨⟨e, r⟩, he⟩
      have h1 : (LinearMap.range jX).mkQ (e : F × (Fin b → ℤ[N])).1 = 0 := congrArg Prod.fst he
      have h2 : r = 0 := congrArg Prod.snd he
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
      have h3 : (e : F × (Fin b → ℤ[N])) = ι (x, (e : F × (Fin b → ℤ[N])).2) := Prod.ext hx.symm rfl
      refine ⟨(Φ (x, (e : F × (Fin b → ℤ[N])).2)).1, Subtype.ext ?_⟩
      rw [hκ0]
      refine Prod.ext ?_ h2.symm
      have h4 : (((Φ (x, (e : F × (Fin b → ℤ[N])).2)).1, 0) : KY × (Fin b → ℤ[N])) = Φ (x, (e : F × (Fin b → ℤ[N])).2) - (0, (Φ (x, (e : F × (Fin b → ℤ[N])).2)).2) :=
        Prod.ext (sub_zero _).symm (sub_self _).symm
      change pE (ι (Φ.symm ((Φ (x, (e : F × (Fin b → ℤ[N])).2)).1, 0))) = e
      rw [h4, map_sub, LinearEquiv.symm_apply_apply, map_sub, ← h3, ← hu, map_sub, hpu, sub_zero]
      refine Subtype.ext ?_
      rw [hpE, show ρ (e : F × (Fin b → ℤ[N])) = 0 from e.2, map_zero, sub_zero]
  let κ := LinearEquiv.ofBijective κ0 hκb
  let κ1 : KX →ₗ[ℤ[N]] LinearMap.ker a := (LinearMap.inl _ _ _ ∘ₗ jX).codRestrict _ fun k => Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨k, rfl⟩) rfl
  have hκ1 : Bijective κ1 := by
    refine ⟨fun x y h => hj (congrArg (fun z : LinearMap.ker a => (z : F × (Fin b → ℤ[N])).1) h), ?_⟩
    rintro ⟨⟨z, r⟩, he⟩
    have h2 : r = 0 := congrArg Prod.snd he
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst he : (LinearMap.range jX).mkQ z = 0)
    exact ⟨x, Subtype.ext (Prod.ext hx h2.symm)⟩
  obtain ⟨α', hα'⟩ := cancel_tw χ hJac (t + b) (eE.trans eA) eA β a hβ ha (LinearEquiv.ofBijective κ1 hκ1) hR hJ
  let α := α'.symm
  have hα : ∀ x, β (α x) = a x := fun x => by rw [← hα']; exact congrArg a (α'.apply_symm_apply x)
  let δ0 : F →ₗ[ℤ[N]] LinearMap.ker β := ((α.toLinearMap - LinearMap.inl _ _ _ ∘ₗ pE) ∘ₗ LinearMap.inl _ _ _).codRestrict _ fun z => by
    change β (α (z, 0) - (pE (z, 0), 0)) = 0
    rw [map_sub, hα, sub_eq_zero]
    exact Prod.ext (hpL (z, 0)).symm rfl
  have hδ0 : ∀ z, (δ0 z : E × (Fin b → ℤ[N])) = α (z, 0) - (pE (z, 0), 0) := fun z => rfl
  have hk : ∀ x, (κ (fK x + κ.symm (δ0 (jX x))) : E × (Fin b → ℤ[N])) = α (jX x, 0) := by
    intro x
    rw [map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add, hδ0]
    have h1 : (κ (fK x) : E × (Fin b → ℤ[N])) = (pE (jX x, 0), 0) := by
      refine (hκ0 _).trans (Prod.ext ?_ rfl)
      change pE (ι (Φ.symm (fK x, 0))) = pE (ι (x, 0))
      have h4 : ((fK x, 0) : KY × (Fin b → ℤ[N])) = Φ (x, 0) - (0, (Φ (x, 0)).2) := Prod.ext (by rw [Prod.fst_sub, sub_zero, hΦ]) (sub_self _).symm
      rw [h4, map_sub, LinearEquiv.symm_apply_apply, map_sub, ← hu, map_sub, hpu, sub_zero]
    rw [h1]; abel
  refine ⟨κ.symm.toLinearMap ∘ₗ δ0, fun x x' h => ?_, fun k => ?_⟩
  · have h1 : α (jX x, 0) = α (jX x', 0) := by rw [← hk, ← hk]; exact congrArg (fun z => (κ z : E × (Fin b → ℤ[N]))) h
    exact hj (congrArg Prod.fst (α.injective h1))
  · have h1 : a (α.symm (κ k)) = 0 := by rw [← hα, LinearEquiv.apply_symm_apply]; exact (κ k).2
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h1 : (LinearMap.range jX).mkQ (α.symm (κ k)).1 = 0)
    have h2 : (α.symm (κ k)).2 = 0 := congrArg Prod.snd h1
    refine ⟨x, κ.injective (Subtype.ext ?_)⟩
    refine (hk x).trans ?_
    have h3 : (jX x, 0) = α.symm (κ k) := Prod.ext hx h2.symm
    rw [h3, LinearEquiv.apply_symm_apply]

end top

section asym

variable {N : Type} [Group N] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] {S : Set X} [RelCWComplex (univ : Set X) S] {T : Set Y} [RelCWComplex (univ : Set Y) T]
  (a : CellAct N S) (b : CellAct N T)
  (f : X → Y) (hf : Continuous f) (he : ∀ g : N, ∀ x, f (g • x) = g • f x) (hs : ∀ i, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i))

section fin

variable [Fintype N] [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)]

/-- **The algebraic correction exists**, for a target of any finite dimension. -/
theorem exists_delta_x (hJac : JacobinskiSFC.{0}) (χ : N →* ℤˣ) (p M : ℕ) (hMX' : (univ : Set X) ⊆ Sk univ (p + 2)) (hpM : p + 2 ≤ M) (hMY : (univ : Set Y) ⊆ Sk univ M)
    (hS : ∀ i ≤ p, Bijective (fs (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn hs i))
    (hT : ∀ i ≤ p, Bijective (ft (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn (mapsTo_univ _ _) i))
    (hXp : ∀ z : Hp p (empty_subset (univ : Set X)), z = 0)
    (hSX : ∀ z : Hp (p + 1) (empty_subset (Sk (univ : Set X) 0)), z = 0) (hSY : ∀ k ≥ p + 1, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0)
    (hSt : TF (Hp p (empty_subset (Sk (univ : Set X) 0)))) (hTt : TF (Hp p (empty_subset (Sk (univ : Set Y) 0))))
    (hY : ∀ k > p + 1, ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0) (hYt : TF (HM (p + 1) (wP N Y)))
    (hrank : Module.finrank ℤ (HM (p + 1) (a.topP (p + 1))) = Module.finrank ℤ (HM (p + 1) (wP N Y))) [Module.Finite ℤ (HM (p + 1) (wP N Y))]
    (hR : NoQuaternionFactor N (Tw χ (HM (p + 1) (a.topP (p + 1))))) (hJ : TraceHyp N (Tw χ (HM (p + 1) (a.topP (p + 1))))) :
    ∃ δ : HM (p + 1) (a.skP (p + 1)) →ₗ[ℤ[N]] HM (p + 1) (wP N Y), Bijective fun x => b.pL (p + 1) (kL a b f hf he hs (p + 1) x) + δ (a.jL (p + 1) x) := by
  have hMX : (univ : Set X) ⊆ Sk univ M := hMX'.trans (skm hpM)
  have hfr := five (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn (mapsTo_univ _ _) hs p hS hT
  have hStX : ∀ i, StFree ℤ[N] (HM i (a.skP i)) := fun i => by
    obtain ⟨t, ⟨e⟩⟩ := a.chain_free i
    exact StFree.of_equiv e.symm (StFree.pi t)
  have hStY : ∀ i, StFree ℤ[N] (HM i (b.skP i)) := fun i => by
    obtain ⟨t, ⟨e⟩⟩ := b.chain_free i
    exact StFree.of_equiv e.symm (StFree.pi t)
  obtain ⟨c, d, Φ, hΦ⟩ := stable_iso (CX := fun i => HM i (a.skP i)) (CY := fun i => HM i (b.skP i)) p a.dL b.dL (fL a b f hf he hs)
    (fun i x => by rw [a.dL_apply, b.dL_apply]; exact fc_bd f hf.continuousOn hs i x) hStX hStY
    (fun i x => by rw [a.dL_apply, a.dL_apply]; exact bd_bd i x) (fun i x => by rw [b.dL_apply, b.dL_apply]; exact bd_bd i x)
    (fun i hi x hx h => by
      obtain ⟨y, hy⟩ := h
      obtain ⟨z, hz⟩ := chain_inj f hf.continuousOn (mapsTo_univ _ _) hs hMX hMY i (hfr i hi) x ((cyc_iff a i x).1 hx) ⟨y, hy.trans (b.dL_apply i y)⟩
      exact ⟨z, (a.dL_apply i z).trans hz⟩)
    (fun i hi y hy => by
      obtain ⟨x, hx, z, hz⟩ := chain_sur f hf.continuousOn (mapsTo_univ _ _) hs hMX hMY i (hfr i hi) y ((cyc_iff b i y).1 hy)
      exact ⟨x, (cyc_iff a i x).2 hx, z, hz.trans (congrArg (fun t => fch f hf.continuousOn hs i x + t) (b.dL_apply i z).symm)⟩)
    (a.jL (p + 1)) (b.jL (p + 1)) (kL a b f hf he hs (p + 1)) (jj_inj (p + 1) hSX) (jj_inj (p + 1) (hSY (p + 1) le_rfl)) (fun x => (fc_jj f hf.continuousOn hs (p + 1) x).symm)
    (fun x => (a.dL_apply p _).trans (jj_cyc p x)) (fun x => (b.dL_apply p _).trans (jj_cyc p x))
    (fun z hz h => top_two f hf.continuousOn hs p (hS p le_rfl).1 z ((a.dL_apply p z).symm.trans hz) h)
    (fun y hy => by
      obtain ⟨z, hz, k, hk⟩ := top_three (M := 0) f hf.continuousOn hs p hMX' (hS p le_rfl).2 hXp y ((b.dL_apply p y).symm.trans hy)
      exact ⟨z, (a.dL_apply p z).trans hz, k, hk⟩)
  obtain ⟨t, ⟨eF⟩⟩ := a.chain_free (p + 1)
  obtain ⟨hp1, hp2⟩ := pL_facts b p M hMY hSY hTt hY hYt
  obtain ⟨c', d', Φ', hΦ'⟩ := stable_quot (K' := HM (p + 1) (b.topP (p + 1))) (K := HM (p + 1) (wP N Y)) hYt (b.pL (p + 1)) hp1 hp2 (kL a b f hf he hs (p + 1)) Φ hΦ
  exact top_alg_x (F := HM (p + 1) (a.skP (p + 1))) (KX := HM (p + 1) (a.topP (p + 1))) (KY := HM (p + 1) (wP N Y)) hJac χ t eF (a.jL (p + 1)) (jj_inj (p + 1) hSX) (fun n hn z hz => jj_prim p hSt n hn z hz) hYt
    (b.pL (p + 1) ∘ₗ kL a b f hf he hs (p + 1)) Φ' hΦ' hrank hR hJ

end fin

include a b in
/-- **Lemma 25.1 for a target of any finite dimension.** -/
theorem core_x [Fintype N] [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)] (hJac : JacobinskiSFC.{0}) (χ : N →* ℤˣ) (n r M : ℕ)
    (hMX : (univ : Set X) ⊆ Sk univ (n + 3)) (hM : n + 3 ≤ M) (hMY : (univ : Set Y) ⊆ Sk univ M)
    (wX : WF r (n + 2) X) (wY : WF r (n + 2) Y) [CWType X] [CWType Y]
    (hSX : ∀ z : Hp (n + 2) (empty_subset S), z = 0) (hSY : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset T), z = 0) (hSt : TF (Hp (n + 1) (empty_subset S))) (hTt : TF (Hp (n + 1) (empty_subset T)))
    (hR : NoQuaternionFactor N (KTw χ (n + 2) X)) (hJ : TraceHyp N (KTw χ (n + 2) X))
    (g : C(S, T)) (hge : ∀ (h : N) (x : X) (hx : x ∈ S) (hx' : h • x ∈ S), (g ⟨h • x, hx'⟩ : Y) = h • (g ⟨x, hx⟩ : Y)) (hgH : ∀ k, Bijective (hh k g)) :
    ∃ f : C(X, Y), (∀ (h : N) (x : X), f (h • x) = h • f x) ∧ (∀ x : S, f x = g x) ∧ ∃ e : X ≃ₕ Y, e.toFun = f := by
  classical
  have := wX.sc
  have := wY.sc
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  have s0X : Sk (univ : Set X) 0 = S := CellAct.sk_zero
  have s0Y : Sk (univ : Set Y) 0 = T := CellAct.sk_zero
  have uX : (univ : Set X) = Sk univ (n + 3) := hMX.antisymm (subset_univ _)
  let g0 : X → Y := fun x => if h : x ∈ S then g ⟨x, h⟩ else y0
  have hg0 : ∀ x : S, g0 x = g x := fun x => dite_eq_left x.2
  obtain ⟨f, f1, f2, f3, f4⟩ := a.ext_map b (n + 2) (fun k hk y => wY.pi y k hk) g0
    (by rw [continuousOn_iff_continuous_domRestrict]; exact (continuous_subtype_val.comp g.continuous).congr fun x => (hg0 x).symm)
    (fun x hx => by rw [hg0 ⟨x, hx⟩]; exact (g ⟨x, hx⟩).2)
    (fun h x hx => by
      have hx' := a.inv h x hx
      rw [hg0 ⟨x, hx⟩, hg0 ⟨h • x, hx'⟩]; exact hge h x hx hx') (n + 3) le_rfl
  have hf : Continuous f := continuousOn_univ.1 (f1.mono hMX)
  have he : ∀ h : N, ∀ x, f (h • x) = h • f x := fun h x => f3 h x (hMX (mem_univ x))
  have hs : ∀ i, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i) := by
    intro i
    rcases le_or_gt i (n + 3) with hi | hi
    · exact f4 i hi
    · exact fun x _ => skm hi.le (f4 (n + 3) le_rfl (hMX (mem_univ x)))
  have hfg : ∀ x : S, f x = g x := fun x => (f2 x x.2).trans (hg0 x)
  let eX : X ≃ₜ (univ : Set X) := (Homeomorph.Set.univ X).symm
  let eY : Y ≃ₜ (univ : Set Y) := (Homeomorph.Set.univ Y).symm
  have zX : ∀ k, k ≠ 0 → k ≠ n + 2 → ∀ z : Hp k (empty_subset (univ : Set X)), z = 0 := fun k h0 h1 z => by
    obtain ⟨w, rfl⟩ := (br_bij k eX).2 z
    rw [wX.zero k h0 h1 w, map_zero]
  have zY : ∀ k, k ≠ 0 → k ≠ n + 2 → ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0 := fun k h0 h1 z => by
    obtain ⟨w, rfl⟩ := (br_bij k eY).2 z
    rw [wY.zero k h0 h1 w, map_zero]
  have hS : ∀ i ≤ n + 1, Bijective (fs (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn hs i) := fun i _ =>
    (br_bij_iff i (Homeomorph.setCongr s0X.symm) (Homeomorph.setCongr s0Y.symm) g f _ (hs 0) (fun z => hfg z)).2 (hgH i)
  have hT : ∀ i ≤ n + 1, Bijective (ft (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn (mapsTo_univ _ _) i) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      refine (br_bij_iff 0 eX eY ⟨f, hf⟩ f _ (mapsTo_univ _ _) (fun z => rfl)).2 ?_
      exact (ConcreteCategory.isIso_iff_bijective _).1 (isIso_singularHomology_zero_of_pathConnected (ModuleCat.of ℤ ℤ) (⟨f, hf⟩ : C(X, Y)))
    · exact hm_bij_of_zero _ (zX i h0 (by omega)) (zY i h0 (by omega))
  obtain ⟨tX⟩ := wX.top
  obtain ⟨tY⟩ := wY.top
  let aX : HM (n + 2) (a.topP (n + 2)) ≃+ (Fin r → ℤ) := (AddEquiv.ofBijective _ (br_bij (n + 2) (eX.trans (Homeomorph.setCongr uX)))).symm.trans tX
  let aY : HM (n + 2) (wP N Y) ≃+ (Fin r → ℤ) := (AddEquiv.ofBijective _ (br_bij (n + 2) eY)).symm.trans tY
  have : Module.Finite ℤ (HM (n + 2) (wP N Y)) := Module.Finite.equiv aY.symm.toIntLinearEquiv
  have hYt : TF (HM (n + 2) (wP N Y)) := fun m z hm hz => by
    refine aY.injective ((funext fun i => ?_ : aY z = 0).trans (map_zero aY).symm)
    have h1 : m • aY z = 0 := by rw [← map_zsmul, hz, map_zero]
    exact (mul_eq_zero.1 (congrFun h1 i : m * aY z i = 0)).resolve_left hm
  have hrank : Module.finrank ℤ (HM (n + 2) (a.topP (n + 2))) = Module.finrank ℤ (HM (n + 2) (wP N Y)) :=
    aX.toIntLinearEquiv.finrank_eq.trans aY.toIntLinearEquiv.finrank_eq.symm
  obtain ⟨κ⟩ := ktw_equiv χ (n + 2) (a.topP (n + 2)) rfl uX.symm
  have hSY' : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0 := fun k hk => conv_zero s0Y.symm _ (hSY k hk)
  obtain ⟨δ, hδ⟩ := exists_delta_x a b f hf he hs hJac χ (n + 1) M hMX hM hMY hS hT (zX (n + 1) (by omega) (by omega)) (conv_zero s0X.symm _ hSX) hSY'
    (conv_tf s0X.symm _ hSt) (conv_tf s0Y.symm _ hTt) (fun k hk => zY k (by omega) (by omega)) hYt hrank (nqf_transport κ hR) (trace_transport κ hJ)
  obtain ⟨f', hf', he', hff, hre⟩ := realize' a b f hf he hs n hMX (fun y k hk => wY.pi y k hk) hSY' δ
  refine ⟨⟨f', hf'⟩, he', fun x => ?_, ?_⟩
  · refine (hff x (skm (Nat.zero_le _) ?_)).trans (hfg x)
    rw [s0X]; exact x.2
  · have icb : ∀ {Z : Type} [TopologicalSpace Z] {A : Set Z} (hA : (univ : Set Z) ⊆ A), Bijective (ic (n + 2) (empty_subset (univ : Set Z)) (empty_subset A) hA subset_rfl) := by
      intro Z _ A hA
      obtain rfl : A = univ := univ_subset_iff.1 hA
      have : ∀ z, ic (n + 2) (empty_subset (univ : Set Z)) (empty_subset univ) hA subset_rfl z = z := fun z => ic_self _ _ _ z
      exact ⟨fun x y h => by rwa [this, this] at h, fun y => ⟨y, this y⟩⟩
    have hb : Bijective (hm (n + 2) (empty_subset (univ : Set X)) (empty_subset (univ : Set Y)) f' hf'.continuousOn (mapsTo_univ _ _) (mapsTo_empty _ _)) := by
      have h2 := hδ.comp (icb hMX)
      have h3 : ⇑(hm (n + 2) (empty_subset (univ : Set X)) (empty_subset (univ : Set Y)) f' hf'.continuousOn (mapsTo_univ _ _) (mapsTo_empty _ _)) = _ := funext hre
      rw [h3]; exact h2
    refine ContinuousMap.exists_homotopyEquiv_of_singularHomologyMap_int ⟨f', hf'⟩ fun k hk => ?_
    by_cases hkn : k = n + 2
    · subst hkn
      exact (br_bij_iff (n + 2) eX eY ⟨f', hf'⟩ f' hf'.continuousOn (mapsTo_univ _ _) (fun z => rfl)).1 hb
    · exact (br_bij_iff k eX eY ⟨f', hf'⟩ f' hf'.continuousOn (mapsTo_univ _ _) (fun z => rfl)).1
        (hm_bij_of_zero _ (zX k (by omega) hkn) (zY k (by omega) hkn))

end asym

/-- **The stage lemma**: Lemma 25.1 with a target of any finite dimension, in the language of cells. -/
theorem conestable_x (hJac : JacobinskiSFC.{0}) {N : Type} [Group N] [Fintype N] (q r M : ℕ) (hq : 2 ≤ q) (hqM : q + 1 ≤ M)
    {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
    (cX : NCW N X) (cY : NCW N Y) (SX : cX.Sub) (SY : cY.Sub)
    (dX : ∀ n > q, IsEmpty (cell (univ : Set X) n)) (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n))
    (dSX : ∀ n ≥ q, SX.S.I n = ∅) (fX : SX.Free) (fY : SY.Free)
    (wX : WF r q X) (wY : WF r q Y)
    (χ : N →* ℤˣ) (hR : NoQuaternionFactor N (KTw χ q X)) (hJ : TraceHyp N (KTw χ q X))
    (g : C((SX.S : Set X), (SY.S : Set Y))) (hge : ∀ (h : N) (x : X) (hx : x ∈ (SX.S : Set X)) (hx' : h • x ∈ (SX.S : Set X)), (g ⟨h • x, hx'⟩ : Y) = h • (g ⟨x, hx⟩ : Y))
    (hgH : ∀ k, Bijective (g.singularHomologyMap ℤ k)) :
    ∃ f : C(X, Y), (∀ (h : N) (x : X), f (h • x) = h • f x) ∧ (∀ x : (SX.S : Set X), f x = g x) ∧ ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have key : ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] (S : Subcomplex (univ : Set Z)) (_ : ∀ m ≥ n + 2, S.I m = ∅),
      (∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (S : Set Z)), z = 0) ∧ TF (Hp (n + 1) (empty_subset (S : Set Z))) := by
    intro Z _ _ _ S hS
    have h1 : (S : Set Z) ⊆ Sk (S : Set Z) (n + 2) := sub_skel (C := (S : Set Z)) (n + 2) fun m hm => by
      have : IsEmpty (S.I m) := by rw [hS m hm]; exact inferInstanceAs (IsEmpty (∅ : Set _))
      exact this
    have h2 : Sk (S : Set Z) (n + 2) = (S : Set Z) := (skc (C := (S : Set Z)) (n + 2)).antisymm h1
    have h3 : Sk (S : Set Z) 0 = ∅ := by
      change ((skeletonLT (S : Set Z) ((0 : ℕ) : ℕ∞) : Set Z)) = ∅
      rw [Nat.cast_zero]; exact skeletonLT_zero_eq_base
    have h4 : ∀ {A B : Set Z} (hA : A = ∅) (hB : B = (S : Set Z)) (h : A ⊆ B), (∀ k ≥ n + 2, ∀ z : Hp k h, z = 0) → TF (Hp (n + 1) h) →
        (∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (S : Set Z)), z = 0) ∧ TF (Hp (n + 1) (empty_subset (S : Set Z))) := by
      intro A B hA hB h p1 p2
      subst hA; subst hB; exact ⟨p1, p2⟩
    exact h4 h3 h2 (skm (Nat.zero_le _)) (fun k hk => sk_zero_of (Nat.zero_le _) (Or.inr hk) _) (base_tf (n + 1) _)
  obtain ⟨kX0, kXt⟩ := key SX.S dSX
  have tr : ∀ k, Bijective ((br k (Homeomorph.refl (SY.S : Set Y)) : Hh k (SY.S : Set Y) →+ Hp k (empty_subset (SY.S : Set Y))).comp ((hh k g).comp (AddEquiv.ofBijective _ (br_bij k (Homeomorph.refl (SX.S : Set X)))).symm.toAddMonoidHom)) := fun k =>
    (br_bij k (Homeomorph.refl (SY.S : Set Y))).comp ((hgH k).comp (AddEquiv.ofBijective _ (br_bij k (Homeomorph.refl (SX.S : Set X)))).symm.bijective)
  have kY0 : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (SY.S : Set Y)), z = 0 := fun k hk z => by
    obtain ⟨w, rfl⟩ := (tr k).2 z; rw [kX0 k hk w, map_zero]
  have kYt : TF (Hp (n + 1) (empty_subset (SY.S : Set Y))) := fun m z hm hz => by
    obtain ⟨w, rfl⟩ := (tr (n + 1)).2 z
    rw [← map_zsmul] at hz
    rw [kXt m w hm ((tr (n + 1)).1 (hz.trans (map_zero _).symm)), map_zero]
  have cwX : CWType X := inferInstance
  have cwY : CWType Y := inferInstance
  have finX : ∀ m, _root_.Finite (cell (univ : Set X) m) := fun m => FiniteType.finite_cell m
  have finY : ∀ m, _root_.Finite (cell (univ : Set Y) m) := fun m => FiniteType.finite_cell m
  have uX := @sub_skel X _ _ univ _ SX.S.relCWComplex (n + 3) (fun m hm => ⟨fun e => (dX m (by omega)).false e.1⟩)
  have uY := @sub_skel Y _ _ univ _ SY.S.relCWComplex M (fun m hm => ⟨fun e => (dY m hm).false e.1⟩)
  exact @core_x N _ X Y _ _ _ _ _ _ _ _ (SX.S : Set X) SX.S.relCWComplex (SY.S : Set Y) SY.S.relCWComplex (SX.cellAct fX) (SY.cellAct fY) _
    (fun m => @Subtype.finite _ (finX m) _) (fun m => @Subtype.finite _ (finY m) _) hJac χ n r M uX hqM uY wX wY
    cwX cwY (kX0 (n + 2) le_rfl) kY0 kXt kYt hR hJ g hge hgH

end N3LAT

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT N3CANC AlgebraicTopology

open scoped MonoidAlgebra

section stage

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c : NCW G X) (c' : NCW G Y) (H : Subgroup G)

include c c' in
theorem stage_x (hJac : JacobinskiSFC.{0}) [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)] (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n))
    (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) [Nonempty Y] (q r : ℕ) (hq : 2 ≤ q) (hqM : q + 1 ≤ M)
    (aX : ∀ n > q, ∀ e : cell (univ : Set X) n, ¬ H ≤ cst c e)
    (bX : ∀ n ≥ q, ∀ e : cell (univ : Set X) n, ¬ H < cst c e)
    (hX : Nonempty (Fx H X ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q))) (hY : Nonempty (Fx H Y ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q)))
    (hR : ∀ [Fintype (Nq H)], NoQuaternionFactor (Nq H) (KTw (1 : Nq H →* ℤˣ) q (Fx H X)) ∧ TraceHyp (Nq H) (KTw (1 : Nq H →* ℤˣ) q (Fx H X))) : StOK X Y H := by
  have : _root_.Finite (Nq H) := inferInstance
  have := Fintype.ofFinite (Nq H)
  refine stage_of c c' H M dX dY fun g hg hb => ?_
  exact @conestable_x hJac (Nq H) _ _ q r M hq hqM (Fx H X) (Fx H Y) _ _ _ _ (cwF c H) (finF c H) _ _ _ _ (cwF c' H) (finF c' H) (ncwF c H) (ncwF c' H) (sgS c H) (sgS c' H)
    (fun n hn => ⟨fun e => aX n hn (upc c H e).1 (upc c H e).2⟩) (fun n hn => ⟨fun e => (dY n hn).false (upc c' H e).1⟩)
    (fun n hn => Set.eq_empty_of_forall_notMem fun e he => bX n hn (upc c H e).1 he)
    (sgS_free c H) (sgS_free c' H) (wf_of_equiv r q hq _ hX) (wf_of_equiv r q hq _ hY) 1 hR.1 hR.2 g hg hb

end stage

end N3REC

end PartUA

noncomputable section PartUB

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex N3LAT CategoryTheory Sum

open scoped unitInterval

section hep

variable {N X Z : Type} [Group N] [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] [TopologicalSpace Z] [MulAction N Z] [ContinuousConstSMul N Z]

/-- **Equivariant homotopy extension** over free cells. -/
theorem rhep {S : Set X} [RelCWComplex (univ : Set X) S] (a : CellAct N S) (M : ℕ) (hM : (univ : Set X) ⊆ Sk univ M) (F1 : C(X, Z)) (h1 : Eqv N F1) (h : C(S, C(I, Z)))
    (he : ∀ (n : N) (x : X) (hx : x ∈ S) (hx' : n • x ∈ S), h ⟨n • x, hx'⟩ = n • h ⟨x, hx⟩) (h0 : ∀ a : S, h a 0 = F1 a) :
    ∃ F : C(X, Z), Eqv N F ∧ (∀ a : S, F a = h a 1) ∧ GHo N F1 F := by
  classical
  let F0 : X → C(I, Z) := fun x => if hx : x ∈ S then h ⟨x, hx⟩ else ContinuousMap.const _ (F1 x)
  have hF0 : ∀ x (hx : x ∈ S), F0 x = h ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  obtain ⟨F, e1, e2, e3⟩ := a.eca.ece (fun x t => t 0 = F1 x) (fun g x t ht => by change g • t 0 = F1 (g • x); rw [ht, h1]) F0
    (by rw [continuousOn_iff_continuous_domRestrict]; exact h.continuous.congr fun x => (hF0 x.1 x.2).symm)
    (fun n x hx => by rw [hF0 x hx, hF0 _ (a.inv n x hx)]; exact he n x hx _) (fun x hx => by rw [hF0 x hx]; exact h0 ⟨x, hx⟩) M hM
    (fun n j F f1 f2 f3 f4 => by
      let f : C(closedBall (0 : Fin n → ℝ) 1, Z) := ⟨fun y => F1 (map n j y), F1.continuous.comp ((continuousOn n j).comp_continuous continuous_subtype_val fun y => y.2)⟩
      have c1 : Continuous fun y : (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (closedBall (0 : Fin n → ℝ) 1)) => F (map n j y.1.1) :=
        f1.comp_continuous ((continuousOn n j).comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.1.2) fun y => cell_sph n j y.2
      let H : C(I × (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (closedBall (0 : Fin n → ℝ) 1)), Z) := ⟨fun p => F (map n j p.2.1.1) p.1, (c1.comp continuous_snd).eval continuous_fst⟩
      obtain ⟨K, k1, k2⟩ := hasHomotopyExtensionProperty_sphere_closedBall (E := Fin n → ℝ) f H fun y => f3 _ (cell_sph n j y.2)
      let K' : C(closedBall (0 : Fin n → ℝ) 1, C(I, Z)) := (K.comp ⟨fun p : closedBall (0 : Fin n → ℝ) 1 × I => (p.2, p.1), by fun_prop⟩).curry
      refine ⟨fun y => if hy : y ∈ closedBall (0 : Fin n → ℝ) 1 then K' ⟨y, hy⟩ else ContinuousMap.const _ (F1 (map n j y)), ?_, fun y hy => ?_, fun y hy => ⟨fun g hg => ?_, ?_⟩⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        exact K'.continuous.congr fun y => ((dite_eq_left y.2 : (if hy : (y : Fin n → ℝ) ∈ closedBall (0 : Fin n → ℝ) 1 then K' ⟨y, hy⟩ else ContinuousMap.const _ (F1 (map n j y))) = K' y)).symm
      · refine (dite_eq_left (sphere_subset_closedBall hy)).trans ?_
        exact ContinuousMap.ext fun t => k2 t ⟨⟨y, sphere_subset_closedBall hy⟩, hy⟩
      · rw [a.free n g j hg, one_smul]
      · refine (congrArg (fun u : C(I, Z) => u 0) (dite_eq_left hy)).trans ?_; exact k1 ⟨y, hy⟩)
  refine ⟨⟨fun x => F x 1, F.continuous.eval continuous_const⟩, fun n x => ?_, fun x => ?_, ⟨⟨⟨fun p => F p.2 p.1, (F.continuous.comp continuous_snd).eval continuous_fst⟩, fun x => e3 x, fun x => rfl⟩, fun n t x => ?_⟩⟩
  · change F (n • x) 1 = n • F x 1; rw [e1]; rfl
  · change F x 1 = _; rw [e2 x x.2, hF0 x x.2]
  · change F (n • x) t = n • F x t; rw [e1]; rfl

theorem nhep [CWComplex (univ : Set X)] (c : NCW N X) (s : c.Sub) (hf : s.Free) (M : ℕ) (hM : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n)) (F1 : C(X, Z)) (h1 : Eqv N F1) (h : C((s.S : Set X), C(I, Z)))
    (he : ∀ (n : N) (x : X) (hx : x ∈ (s.S : Set X)) (hx' : n • x ∈ (s.S : Set X)), h ⟨n • x, hx'⟩ = n • h ⟨x, hx⟩) (h0 : ∀ a : (s.S : Set X), h a 0 = F1 a) :
    ∃ F : C(X, Z), Eqv N F ∧ (∀ a : (s.S : Set X), F a = h a 1) ∧ GHo N F1 F :=
  @rhep N X Z _ _ _ _ _ _ _ _ (s.S : Set X) s.S.relCWComplex (s.cellAct hf) M (@sub_skel X _ _ univ _ s.S.relCWComplex M fun n hn => ⟨fun e => (hM n hn).false e.1⟩) F1 h1 h he h0

end hep

end N3REC

end PartUB

noncomputable section PartUD

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT CategoryTheory Sum

open scoped unitInterval

theorem he_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₕ B) (F : C(A, B)) (h : e.toFun.Homotopic F) : ∃ e' : A ≃ₕ B, e'.toFun = F :=
  ⟨⟨F, e.invFun, ((ContinuousMap.Homotopic.refl e.invFun).comp h.symm).trans e.left_inv, (h.symm.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv⟩, rfl⟩

theorem GHo.hom {G A B : Type} [Group G] [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] {f f' : C(A, B)} (h : GHo G f f') : f.Homotopic f' := by obtain ⟨K, -⟩ := h; exact ⟨K⟩

/-- **Equivariant choice** on an invariant set. -/
theorem eqch {N W T : Type} [Group N] [MulAction N W] [MulAction N T] [Nonempty T] (S : Set W) (inv : ∀ n : N, ∀ x ∈ S, n • x ∈ S) (Q : W → T → Prop) (hQ : ∀ (n : N) x t, x ∈ S → Q x t → Q (n • x) (n • t))
    (ex : ∀ x ∈ S, ∃ t, Q x t ∧ ∀ n : N, n • x = x → n • t = t) : ∃ h : W → T, (∀ x ∈ S, Q x (h x)) ∧ ∀ n : N, ∀ x ∈ S, h (n • x) = n • h x := by
  classical
  let r : W → W := fun x => Quotient.out (Quotient.mk (MulAction.orbitRel N W) x)
  have r1 : ∀ x, ∃ n : N, n • r x = x := fun x => by
    have h : (MulAction.orbitRel N W) x (r x) := (MulAction.orbitRel N W).symm (Quotient.exact (s := MulAction.orbitRel N W) (Quotient.out_eq (Quotient.mk (MulAction.orbitRel N W) x)))
    exact h
  have r2 : ∀ (n : N) x, r (n • x) = r x := fun n x => congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel N W) ⟨n, rfl⟩)
  choose ν hν using r1
  have rS : ∀ x ∈ S, r x ∈ S := fun x hx => by
    have h := inv (ν x)⁻¹ x hx
    rwa [show (ν x)⁻¹ • x = r x from by rw [inv_smul_eq_iff]; exact (hν x).symm] at h
  let t : W → T := fun x => if hx : x ∈ S then (ex x hx).choose else Classical.arbitrary T
  have t1 : ∀ x ∈ S, Q x (t x) ∧ ∀ n : N, n • x = x → n • t x = t x := fun x hx => by
    have : t x = (ex x hx).choose := dite_eq_left hx
    rw [this]; exact (ex x hx).choose_spec
  refine ⟨fun x => ν x • t (r x), fun x hx => ?_, fun n x hx => ?_⟩
  · have h := hQ (ν x) (r x) _ (rS x hx) (t1 _ (rS x hx)).1
    rwa [hν] at h
  · change ν (n • x) • t (r (n • x)) = n • ν x • t (r x)
    rw [r2]
    have h1 : ((ν (n • x))⁻¹ * n * ν x) • r x = r x := by
      rw [mul_smul, mul_smul, hν, inv_smul_eq_iff]
      have := hν (n • x); rw [r2] at this; exact this.symm
    have h2 := (t1 _ (rS x hx)).2 _ h1
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
    exact h2.symm

section low

variable {G : Type} [Group G] [Finite G] (H : Subgroup G)

theorem ns_sg {W : Type} [TopologicalSpace W] [MulAction G W] (x : Fx H W) (n : Nq H) (hn : n ≠ 1) (h : n • x = x) : H < MulAction.stabilizer G x.1 := by
  induction n using QuotientGroup.induction_on with
  | _ n =>
    have h1 : n.1 • x.1 = x.1 := congrArg Subtype.val h
    refine lt_of_le_of_ne (mem_Fx.1 x.2) fun h2 => hn ?_
    exact (QuotientGroup.eq_one_iff n).2 (h2.ge h1)

/-- the subgroup of `G` over a subgroup of the normalizer quotient -/
def ovr (K : Subgroup (Nq H)) : Subgroup G := (K.comap (QuotientGroup.mk' _)).map (Subgroup.normalizer (H : Set G)).subtype

theorem ovr_lt {K : Subgroup (Nq H)} (hK : K ≠ ⊥) : H < ovr H K := by
  refine lt_of_le_of_ne (fun h hh => ⟨⟨h, Subgroup.le_normalizer hh⟩, ?_, rfl⟩) fun e => hK ?_
  · change (QuotientGroup.mk _ : Nq H) ∈ K
    rw [(QuotientGroup.eq_one_iff _).2 (by exact hh)]; exact K.one_mem
  · refine (Subgroup.eq_bot_iff_forall _).2 fun n hn => ?_
    induction n using QuotientGroup.induction_on with
    | _ n => exact (QuotientGroup.eq_one_iff n).2 (e.ge ⟨n, hn, rfl⟩ : n.1 ∈ H)

theorem mem_ovr {W : Type} [TopologicalSpace W] [MulAction G W] {K : Subgroup (Nq H)} (hK : K ≠ ⊥) (x : W) : x ∈ Fx (ovr H K) W ↔ ∃ h : x ∈ Fx H W, (⟨x, h⟩ : Fx H W) ∈ Fx K (Fx H W) := by
  constructor
  · intro h
    refine ⟨Fx_anti (ovr_lt H hK).le h, fun n hn => ?_⟩
    induction n using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (h n.1 ⟨n, hn, rfl⟩)
  · rintro ⟨h, h'⟩ _ ⟨n, hn, rfl⟩
    exact congrArg Subtype.val (h' (QuotientGroup.mk n) hn)

/-- the fixed points of the normalizer quotient in a fixed set -/
def fxq (W : Type) [TopologicalSpace W] [MulAction G W] {K : Subgroup (Nq H)} (hK : K ≠ ⊥) : Fx K (Fx H W) ≃ₜ Fx (ovr H K) W where
  toFun x := ⟨x.1.1, (mem_ovr H hK _).2 ⟨x.1.2, x.2⟩⟩
  invFun x := ⟨⟨x.1, ((mem_ovr H hK _).1 x.2).choose⟩, ((mem_ovr H hK _).1 x.2).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] {c : NCW G X} {c' : NCW G Y} {δ : Subgroup G → ℕ} {b : ℕ → ℕ}

/-- the stage at a subgroup that is not closed; on the target the inclusion of the fixed sets is a homotopy equivalence -/
theorem stage_open' [Nonempty Y] (R : RecD c δ b) (c' : NCW G Y) (wY : Nonempty (Fx H Y ≃ₕ Wdg (b (δ H)) (δ H - 1))) {J : Subgroup G} (hJ : H < J) (hd : δ J = δ H) (h0 : 0 < δ H)
    (iY : ∃ e : Fx J Y ≃ₕ Fx H Y, ∀ x, (e x : Y) = x) : StOK X Y H := by
  classical
  refine stage_of2 c c' H fun g hg he => ?_
  have : Nonempty (Fx H Y) := ne_of_wedge wY
  obtain ⟨F, F1, F2⟩ := @free_extN (Nq H) (Fx H Y) _ _ _ _ (Fx H X) _ _ _ _ (cwF c H) (ncwF c H) (sgS c H) (sgS_free c H) _ (δ H - 1) (pi_of_wedge wY)
    (fun n hn => ⟨fun e => by have := R.dim H n (upc c H e).1 (upc c H e).2; omega⟩) ⟨fun x => (g x).1, continuous_subtype_val.comp g.continuous⟩ hg
  refine ⟨F, F1, F2, ?_⟩
  obtain ⟨eX, hX⟩ := R.incl hJ.le hd h0
  obtain ⟨eY, hY⟩ := iY
  obtain ⟨e, he⟩ := he J hJ
  refine heq_right eX F (e.trans eY) (ContinuousMap.ext fun x => ?_)
  have h1 : eX x = ⟨x.1, Fx_anti hJ.le x.2⟩ := Subtype.ext (hX x)
  change eY (e x) = F (eX x)
  rw [h1]
  exact Subtype.ext ((hY _).trans ((he x).trans (congrArg Subtype.val (F2 ⟨⟨x.1, Fx_anti hJ.le x.2⟩, Fx_sub_Sg hJ x.2⟩)).symm))

/-- **The stage of dimension one**: the fixed set of the target is equivalent to a finite set of points. -/
theorem low1 [Nonempty Y] (R : RecD c δ b) (c' : NCW G Y) (hd : δ H = 1) (hcl : ∀ J, H < J → δ J < δ H) (eY : ∀ J, δ J = 0 → Fx J Y = ∅) (wY : Nonempty (Fx H Y ≃ₕ Wdg (b (δ H)) (δ H - 1)))
    {Z : Type} [TopologicalSpace Z] [T2Space Z] [MulAction (Nq H) Z] [_root_.Finite Z] (E : GEquiv (Nq H) (Fx H Y) Z) : StOK X Y H := by
  classical
  have kX : ∀ x : X, ¬ H < MulAction.stabilizer G x := fun x hx => by
    have h1 := R.emp (H := MulAction.stabilizer G x) (by have := hcl _ hx; omega)
    exact (h1 ▸ (mem_Fx.2 le_rfl : x ∈ Fx (MulAction.stabilizer G x) X) : x ∈ (∅ : Set X))
  have kY : ∀ x : Y, ¬ H < MulAction.stabilizer G x := fun x hx => by
    have h1 := eY (MulAction.stabilizer G x) (by have := hcl _ hx; omega)
    exact (h1 ▸ (mem_Fx.2 le_rfl : x ∈ Fx (MulAction.stabilizer G x) Y) : x ∈ (∅ : Set Y))
  have fX : ∀ (n : Nq H) (x : Fx H X), n • x = x → n = 1 := fun n x h => by by_contra hn; exact kX _ (ns_sg H x n hn h)
  obtain ⟨φ, φ', h1, h2, h3, h4⟩ := id E
  have fZ : ∀ (n : Nq H) (x : Z), n • x = x → n = 1 := fun n x h => by by_contra hn; exact kY _ (ns_sg H (φ' x) n hn (by rw [← h2, h]))
  refine stage_of2 c c' H fun g hg he => ?_
  have f1 := R.finP hd.le
  obtain ⟨uX⟩ := R.wed H (by omega)
  obtain ⟨uY⟩ := wY
  let E' : Fx H Y ≃ₕ Z := ⟨φ, φ', h3.hom, h4.hom⟩
  have h5 := Nat.card_congr (Equiv.ofBijective _ (bij_of_he ((uX.trans uY.symm).trans E')))
  obtain ⟨m, r, p1, p2, p3⟩ := orb_reps (fun (n : Nq H) (x : Fx H X) => n • x) (fun x => one_smul _ x) (fun n n' x => mul_smul n n' x) fX
  obtain ⟨m', r', q1, q2, q3⟩ := orb_reps (fun (n : Nq H) (x : Z) => n • x) (fun x => one_smul _ x) (fun n n' x => mul_smul n n' x) fZ
  obtain rfl : m = m' := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Nq H)) (p3.trans (h5.trans q3.symm))
  let eX : Nq H × Fin m ≃ Fx H X := Equiv.ofBijective (fun p => p.1 • r p.2) ⟨fun p p' h => by obtain ⟨a, b⟩ := p2 _ _ _ _ h; exact Prod.ext a b, fun c => by obtain ⟨n, v, h⟩ := p1 c; exact ⟨(n, v), h⟩⟩
  let eZ : Nq H × Fin m ≃ Z := Equiv.ofBijective (fun p => p.1 • r' p.2) ⟨fun p p' h => by obtain ⟨a, b⟩ := q2 _ _ _ _ h; exact Prod.ext a b, fun c => by obtain ⟨n, v, h⟩ := q1 c; exact ⟨(n, v), h⟩⟩
  let e : Fx H X ≃ₜ Z := (eX.symm.trans eZ).toHomeomorphOfDiscrete
  refine ⟨φ'.comp ⟨e, e.continuous⟩, fun n x => ?_, fun x => (kX x.1.1 x.2).elim, e.toHomotopyEquiv.trans E'.symm, rfl⟩
  obtain ⟨⟨k, v⟩, rfl⟩ := eX.surjective x
  have h6 : n • eX (k, v) = eX (n * k, v) := (mul_smul n k (r v)).symm
  have h7 : e (n • eX (k, v)) = n • e (eX (k, v)) := by
    change eZ (eX.symm (n • eX (k, v))) = n • eZ (eX.symm (eX (k, v)))
    rw [h6, eX.symm_apply_apply, eX.symm_apply_apply]
    exact mul_smul n k (r' v)
  change φ' (e (n • eX (k, v))) = n • φ' (e (eX (k, v)))
  rw [h7, h2]

/-- the last step of the stage of dimension two: an equivariant homotopy equivalence that agrees with the given map on the points with a stabilizer, up to a homotopy there, is corrected on the free orbits -/
theorem fin2 (R : RecD c δ b) (hJ1 : ∀ J, H < J → δ J ≤ 1) (pB : PathConnectedSpace (Fx H Y)) (dX : ∀ n ≥ 2, IsEmpty (@cell (Fx H X) _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n))
    (g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))))
    (hg : ∀ (n : Nq H) (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))) (hx' : n • x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (g ⟨n • x, hx'⟩ : Fx H Y) = n • (g ⟨x, hx⟩ : Fx H Y))
    (F1 : C(Fx H X, Fx H Y)) (hF1 : Eqv (Nq H) F1) (e1 : Fx H X ≃ₕ Fx H Y) (he1 : e1.toFun = F1)
    (hp : ∀ (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (∃ n : Nq H, n ≠ 1 ∧ n • x = x) → ∃ p : C(I, Fx H Y), p 0 = F1 x ∧ p 1 = g ⟨x, hx⟩ ∧ ∀ n : Nq H, n • x = x → n • p = p) :
    ∃ f : C(Fx H X, Fx H Y), (∀ (n : Nq H) (x : Fx H X), f (n • x) = n • f x) ∧ (∀ x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), f x = g x) ∧ ∃ e : Fx H X ≃ₕ Fx H Y, e.toFun = f := by
  classical
  have fS := R.finS hJ1
  have inv : ∀ n : Nq H, ∀ a ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), n • a ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) := fun n a ha => @NCW.Sub.set_inv (Nq H) _ (Fx H X) _ _ _ _ (cwF c H) (ncwF c H) (sgS c H) n a ha
  let _ : CWComplex (univ : Set (Fx H X)) := cwF c H
  let cA : NCW (Nq H) (Fx H X) := ncwF c H
  have ne : Nonempty C(I, Fx H Y) := pB.nonempty.map fun y => ContinuousMap.const _ y
  obtain ⟨h, q1, q2⟩ := eqch (N := Nq H) (T := C(I, Fx H Y)) (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) inv (fun x p => ∀ hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), p 0 = F1 x ∧ p 1 = g ⟨x, hx⟩)
    (fun n x p hx hp hx' => ⟨by change n • p 0 = _; rw [(hp hx).1, hF1], by change n • p 1 = _; rw [(hp hx).2, hg n x hx hx']⟩) (fun x hx => by
      by_cases hn : ∃ n : Nq H, n ≠ 1 ∧ n • x = x
      · obtain ⟨p, p0, p1, p2⟩ := hp x hx hn
        exact ⟨p, fun _ => ⟨p0, p1⟩, p2⟩
      · push Not at hn
        obtain ⟨p⟩ := pB.joined (F1 x) (g ⟨x, hx⟩)
        refine ⟨p.toContinuousMap, fun _ => ⟨p.source, p.target⟩, fun n h => ?_⟩
        rw [show n = 1 from by by_contra h'; exact hn n h' h, one_smul])
  obtain ⟨F, r1, r2, r3⟩ := nhep cA (sgS c H) (sgS_free c H) 2 dX F1 hF1 ⟨fun x => h x.1, by exact continuous_of_discreteTopology (α := (Subtype.val ⁻¹' Sg H X : Set (Fx H X)))⟩ (fun n x hx hx' => q2 n x hx) (fun a => (q1 a.1 a.2 a.2).1)
  obtain ⟨e, he⟩ := he_congr e1 F (he1 ▸ r3.hom)
  exact ⟨F, r1, fun x => (r2 x).trans (q1 x.1 x.2 x.2).2, e, he⟩

/-- the stage of dimension two when the normalizer quotient is trivial -/
theorem low2t [Nonempty Y] (R : RecD c δ b) (c' : NCW G Y) (hd : δ H = 2) (hcl : ∀ J, H < J → δ J < δ H) (wY : Nonempty (Fx H Y ≃ₕ Wdg (b (δ H)) (δ H - 1))) (h1 : Subsingleton (Nq H)) : StOK X Y H := by
  have wX := R.wed H (by omega)
  rw [hd] at wX wY
  refine stage_of2 c c' H fun g hg he => ?_
  obtain ⟨uX⟩ := wX
  obtain ⟨uY⟩ := wY
  exact fin2 H R (fun J hJ => by have := hcl J hJ; omega) (preconn_of_wedge le_rfl ⟨uY⟩) (fun n hn => ⟨fun e => by have := R.dim H n (upc c H e).1 (upc c H e).2; omega⟩) g hg (uX.trans uY.symm).toFun
    (fun n x => by rw [Subsingleton.elim n 1, one_smul, one_smul]) (uX.trans uY.symm) rfl fun x hx ⟨n, hn, _⟩ => (hn (Subsingleton.elim _ _)).elim

end low

end N3REC

end PartUD

noncomputable section PartVA

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL.Cv

open Complex Set Topology

/-- a logarithm that is continuous on the closed half plane `s Im ≥ 0` without zero -/
def Lg (s : ℝ) (u : ℂ) : ℂ := log (-(s : ℂ) * I * u) + s * (Real.pi / 2) * I

variable {s : ℝ}

theorem Lg_exp (hs : s = 1 ∨ s = -1) {u : ℂ} (hu : u ≠ 0) : exp (Lg s u) = u := by
  have h0 : -(s : ℂ) * I * u ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (ofReal_ne_zero.2 ?_)) I_ne_zero) hu
    rcases hs with rfl | rfl <;> norm_num
  unfold Lg
  rw [exp_add, exp_log h0]
  have h1 : exp (Real.pi / 2 * I) = I := exp_pi_div_two_mul_I
  rcases hs with rfl | rfl
  · rw [ofReal_one, one_mul, h1]
    calc -1 * I * u * I = -(I * I) * u := by ring
      _ = u := by rw [I_mul_I]; ring
  · have h2 : exp (((-1 : ℝ) : ℂ) * (Real.pi / 2) * I) = -I := by
      rw [show ((-1 : ℝ) : ℂ) * (Real.pi / 2) * I = -(Real.pi / 2 * I) by push_cast; ring, exp_neg, h1, inv_I]
    rw [h2]; push_cast
    calc -(-1) * I * u * -I = -(I * I) * u := by ring
      _ = u := by rw [I_mul_I]; ring

variable {b : ℕ}

/-- the curve `z^b w + z w^b = 1` -/
def Cur (b : ℕ) : Type := {p : ℂ × ℂ // p.1 ^ b * p.2 + p.1 * p.2 ^ b = 1}

instance : TopologicalSpace (Cur b) := inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // p.1 ^ b * p.2 + p.1 * p.2 ^ b = 1})

instance : T2Space (Cur b) := inferInstanceAs (T2Space {p : ℂ × ℂ // p.1 ^ b * p.2 + p.1 * p.2 ^ b = 1})

def al (x : Cur b) : ℂ := x.1.1 ^ b * x.1.2

def be (x : Cur b) : ℂ := x.1.1 * x.1.2 ^ b

def mkC (p : ℂ × ℂ) (h : p.1 ^ b * p.2 + p.1 * p.2 ^ b = 1) : Cur b := ⟨p, h⟩

theorem al_be (x : Cur b) : be x = 1 - al x := by have := x.2; unfold al be; linear_combination this

variable [hb : Fact (2 ≤ b)]

theorem b_ne : b ≠ 0 := by have := hb.out; omega

theorem al_ne0 (x : Cur b) : al x ≠ 0 := fun h => by
  have h1 := x.2
  have h2 : be x = 0 := by
    unfold al at h; unfold be
    rcases mul_eq_zero.1 h with h | h
    · rw [pow_eq_zero_iff b_ne] at h; rw [h, zero_mul]
    · rw [h, zero_pow b_ne, mul_zero]
  have h3 := al_be x
  rw [h2, h, sub_zero] at h3; exact zero_ne_one h3

theorem be_ne0 (x : Cur b) : be x ≠ 0 := fun h => by
  have h2 : al x = 0 := by
    unfold be at h; unfold al
    rcases mul_eq_zero.1 h with h | h
    · rw [h, zero_pow b_ne, zero_mul]
    · rw [pow_eq_zero_iff b_ne] at h; rw [h, mul_zero]
  exact al_ne0 x h2

theorem mm_ne : ((b : ℂ) ^ 2 - 1) ≠ 0 := by
  have := hb.out
  have h : ((b : ℂ) ^ 2 - 1) = (((b ^ 2 - 1 : ℕ)) : ℂ) := by rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
  rw [h, Nat.cast_ne_zero]
  have : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb.out 2
  omega

def Ae (s : ℝ) (x : Cur b) (γ : ℂ) : ℂ := Lg s γ - Lg s (al x)

def Be (s : ℝ) (x : Cur b) (γ : ℂ) : ℂ := Lg (-s) (1 - γ) - Lg (-s) (be x)

/-- the transport of a point of the curve to the fibre over `γ` along the half plane -/
def TT (s : ℝ) (x : Cur b) (γ : ℂ) : ℂ × ℂ :=
  (x.1.1 * exp ((b * Ae s x γ - Be s x γ) / ((b : ℂ) ^ 2 - 1)), x.1.2 * exp ((b * Be s x γ - Ae s x γ) / ((b : ℂ) ^ 2 - 1)))

theorem neg_s (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num

theorem Ae_exp (hs : s = 1 ∨ s = -1) (x : Cur b) {γ : ℂ} (h0 : γ ≠ 0) : al x * exp (Ae s x γ) = γ := by
  unfold Ae; rw [exp_sub, Lg_exp hs h0, Lg_exp hs (al_ne0 x), mul_div_cancel₀ _ (al_ne0 x)]

theorem Be_exp (hs : s = 1 ∨ s = -1) (x : Cur b) {γ : ℂ} (h1 : γ ≠ 1) : be x * exp (Be s x γ) = 1 - γ := by
  unfold Be; rw [exp_sub, Lg_exp (neg_s hs) (sub_ne_zero.2 h1.symm), Lg_exp (neg_s hs) (be_ne0 x), mul_div_cancel₀ _ (be_ne0 x)]

theorem TT_al (hs : s = 1 ∨ s = -1) (x : Cur b) {γ : ℂ} (h0 : γ ≠ 0) : (TT s x γ).1 ^ b * (TT s x γ).2 = γ := by
  refine Eq.trans ?_ (Ae_exp hs x h0)
  unfold TT al
  dsimp only
  rw [mul_pow, ← exp_nat_mul]
  have : (b : ℂ) * ((b * Ae s x γ - Be s x γ) / ((b : ℂ) ^ 2 - 1)) + (b * Be s x γ - Ae s x γ) / ((b : ℂ) ^ 2 - 1) = Ae s x γ := by field_simp [mm_ne (b := b)]; ring
  rw [mul_mul_mul_comm, ← exp_add, this]

theorem TT_be (hs : s = 1 ∨ s = -1) (x : Cur b) {γ : ℂ} (h1 : γ ≠ 1) : (TT s x γ).1 * (TT s x γ).2 ^ b = 1 - γ := by
  refine Eq.trans ?_ (Be_exp hs x h1)
  unfold TT be
  dsimp only
  rw [mul_pow, ← exp_nat_mul]
  have : (b * Ae s x γ - Be s x γ) / ((b : ℂ) ^ 2 - 1) + (b : ℂ) * ((b * Be s x γ - Ae s x γ) / ((b : ℂ) ^ 2 - 1)) = Be s x γ := by field_simp [mm_ne (b := b)]; ring
  rw [mul_mul_mul_comm, ← exp_add, this]

/-- a value that the coordinate takes -/
def Ok (γ : ℂ) : Prop := γ ≠ 0 ∧ γ ≠ 1

open Classical in
def T (s : ℝ) (x : Cur b) (γ : ℂ) : Cur b := if h : (s = 1 ∨ s = -1) ∧ Ok γ then mkC (TT s x γ) (by rw [TT_al h.1 x h.2.1, TT_be h.1 x h.2.2]; ring) else x

theorem T_val (hs : s = 1 ∨ s = -1) (x : Cur b) {γ : ℂ} (h : Ok γ) : (T s x γ).1 = TT s x γ := by unfold T; rw [dite_eq_left ⟨hs, h⟩]; rfl

theorem T_al (hs : s = 1 ∨ s = -1) (x : Cur b) {γ : ℂ} (h : Ok γ) : al (T s x γ) = γ := by unfold al; rw [T_val hs x h]; exact TT_al hs x h.1

/-- the actions on the curve by the matrices `diag(ζ, ζ⁻¹)` and their products with the exchange of the coordinates, `ζ ^ b = ζ` -/
class CurA (N : Type) [Group N] (b : ℕ) [MulAction N (Cur b)] : Prop where
  act : ∀ n : N, ∃ ζ : ℂ, ζ ≠ 0 ∧ ζ ^ b = ζ ∧ ((∀ x : Cur b, (n • x).1 = (ζ * x.1.1, ζ⁻¹ * x.1.2)) ∨ ∀ x : Cur b, (n • x).1 = (ζ * x.1.2, ζ⁻¹ * x.1.1))
  faith : ∀ n : N, (∃ x : Cur b, n • x = x ∧ al x ≠ 1 / 2) → n = 1

variable {N : Type} [Group N] [MulAction N (Cur b)] [CurA N b]

/-- each element keeps the coordinate or exchanges `α` and `1 - α` -/
theorem T_act (n : N) : (∀ x : Cur b, al (n • x) = al x) ∧ (∀ {s : ℝ}, (s = 1 ∨ s = -1) → ∀ (x : Cur b) {γ : ℂ}, Ok γ → T s (n • x) γ = n • T s x γ) ∨
    (∀ x : Cur b, al (n • x) = 1 - al x) ∧ (∀ {s : ℝ}, (s = 1 ∨ s = -1) → ∀ (x : Cur b) {γ : ℂ}, Ok γ → T (-s) (n • x) (1 - γ) = n • T s x γ) := by
  obtain ⟨ζ, z0, zb, h | h⟩ := CurA.act (b := b) n
  · left
    have ha : ∀ x : Cur b, al (n • x) = al x := fun x => by
      unfold al; rw [h, mul_pow, zb]; field_simp
    refine ⟨ha, fun {s} hs x γ hγ => Subtype.ext ?_⟩
    have hA : Ae s (n • x) γ = Ae s x γ := by unfold Ae; rw [ha]
    have hB : Be s (n • x) γ = Be s x γ := by unfold Be; rw [al_be, al_be, ha]
    rw [T_val hs _ hγ, h, T_val hs _ hγ]
    unfold TT
    rw [hA, hB, h]
    dsimp only
    rw [mul_assoc, mul_assoc]
  · right
    have ha : ∀ x : Cur b, al (n • x) = 1 - al x := fun x => by
      rw [← al_be]; unfold al be; rw [h, mul_pow, zb]; field_simp
    refine ⟨ha, fun {s} hs x γ hγ => Subtype.ext ?_⟩
    have hγ' : Ok (1 - γ) := ⟨sub_ne_zero.2 hγ.2.symm, fun h => hγ.1 (by linear_combination -h)⟩
    have hA : Ae (-s) (n • x) (1 - γ) = Be s x γ := by unfold Ae Be; rw [ha, al_be]
    have hB : Be (-s) (n • x) (1 - γ) = Ae s x γ := by unfold Ae Be; rw [al_be, ha, neg_neg, sub_sub_cancel, sub_sub_cancel]
    rw [T_val (neg_s hs) _ hγ', h, T_val hs _ hγ]
    unfold TT
    rw [hA, hB, h]
    dsimp only
    rw [mul_assoc, mul_assoc]

end N3RATL.Cv

end PartVA

noncomputable section PartVB

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL.Cv

open Complex Set Topology

/-- the sign of a half plane -/
def sv (s : Bool) : ℝ := if s then 1 else -1

theorem sv_ok (s : Bool) : sv s = 1 ∨ sv s = -1 := by cases s <;> simp [sv]

theorem sv_not (s : Bool) : sv (!s) = -sv s := by cases s <;> simp [sv]

/-- the centres of the half planes and of the three intervals -/
def cc (s : Bool) : ℂ := 1 / 2 + sv s / 2 * I

def mj (j : Fin 3) : ℂ := ![1 / 2, 2, -1] j

theorem cc_im (s : Bool) : (cc s).im = sv s / 2 := by simp [cc]

def mr (j : Fin 3) : ℝ := ![1 / 2, 2, -1] j

theorem mj_eq (j : Fin 3) : mj j = (mr j : ℂ) := by fin_cases j <;> simp [mj, mr]

theorem mj_re (j : Fin 3) : (mj j).re = mr j := by rw [mj_eq]; exact ofReal_re _

theorem ok_of_im {γ : ℂ} (h : γ.im ≠ 0) : Ok γ := ⟨fun h' => h (by rw [h']; rfl), fun h' => h (by rw [h']; rfl)⟩

theorem mj_ok (j : Fin 3) : Ok (mj j) := by
  constructor <;> intro h <;> have h1 := congrArg re h <;> rw [mj_re] at h1 <;> revert h1 <;> fin_cases j <;> simp [mr] <;> norm_num

theorem sv_ne (s : Bool) : sv s ≠ 0 := by cases s <;> simp [sv]

theorem cc_ok (s : Bool) : Ok (cc s) := ok_of_im (by rw [cc_im]; exact div_ne_zero (sv_ne s) two_ne_zero)

/-- the exchange of the intervals -/
def tau : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem cc_not (s : Bool) : cc (!s) = 1 - cc s := by unfold cc; rw [sv_not]; push_cast; ring

theorem mj_tau (j : Fin 3) : mj (tau j) = 1 - mj j := by
  fin_cases j
  · change mj (Equiv.swap 1 2 0) = 1 - mj 0; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp [mj]; norm_num
  · change mj (Equiv.swap 1 2 1) = 1 - mj 1; rw [Equiv.swap_apply_left]; simp [mj]; norm_num
  · change mj (Equiv.swap 1 2 2) = 1 - mj 2; rw [Equiv.swap_apply_right]; simp [mj]; norm_num

/-- the distances from the three intervals -/
def dd (j : Fin 3) (γ : ℂ) : ℝ := ![max |γ.im| (max (-γ.re) (γ.re - 1)), max |γ.im| (1 - γ.re), max |γ.im| γ.re] j

theorem dd0 (γ : ℂ) : dd 0 γ = max |γ.im| (max (-γ.re) (γ.re - 1)) := rfl

theorem dd1 (γ : ℂ) : dd 1 γ = max |γ.im| (1 - γ.re) := rfl

theorem dd2 (γ : ℂ) : dd 2 γ = max |γ.im| γ.re := rfl

def ee (j : Fin 3) (γ : ℂ) : ℝ := ![dd 1 γ * dd 2 γ, dd 0 γ * dd 2 γ, dd 0 γ * dd 1 γ] j

def SS (γ : ℂ) : ℝ := dd 1 γ * dd 2 γ + dd 0 γ * dd 2 γ + dd 0 γ * dd 1 γ

/-- the weight of an interval -/
def lam (j : Fin 3) (γ : ℂ) : ℝ := max 0 (2 * (ee j γ / SS γ) - 1)

/-- the weight of the half planes -/
def lc (γ : ℂ) : ℝ := 1 - ∑ i, lam i γ

theorem dd_tau (j : Fin 3) (γ : ℂ) : dd (tau j) (1 - γ) = dd j γ := by
  have h1 : |(1 - γ).im| = |γ.im| := by rw [sub_im, one_im, zero_sub, abs_neg]
  have h2 : (1 - γ).re = 1 - γ.re := by rw [sub_re, one_re]
  fin_cases j
  · change dd (Equiv.swap 1 2 0) (1 - γ) = dd 0 γ
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), dd0, dd0, h1, h2, max_comm (-(1 - γ.re))]; congr 2 <;> ring
  · change dd (Equiv.swap 1 2 1) (1 - γ) = dd 1 γ
    rw [Equiv.swap_apply_left, dd1, dd2, h1, h2]
  · change dd (Equiv.swap 1 2 2) (1 - γ) = dd 2 γ
    rw [Equiv.swap_apply_right, dd1, dd2, h1, h2, sub_sub_cancel]

theorem lam_tau (j : Fin 3) (γ : ℂ) : lam (tau j) (1 - γ) = lam j γ := by
  have t0 : dd 0 (1 - γ) = dd 0 γ := by have := dd_tau 0 γ; rwa [show tau 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at this
  have t1 : dd 2 (1 - γ) = dd 1 γ := by have := dd_tau 1 γ; rwa [show tau 1 = 2 from Equiv.swap_apply_left _ _] at this
  have t2 : dd 1 (1 - γ) = dd 2 γ := by have := dd_tau 2 γ; rwa [show tau 2 = 1 from Equiv.swap_apply_right _ _] at this
  have hS : SS (1 - γ) = SS γ := by unfold SS; rw [t0, t1, t2]; ring
  have hE : ee (tau j) (1 - γ) = ee j γ := by
    fin_cases j
    · change ee (tau 0) (1 - γ) = ee 0 γ
      rw [show tau 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp only [ee, Matrix.cons_val_zero]; rw [t1, t2]; ring
    · change ee (tau 1) (1 - γ) = ee 1 γ
      rw [show tau 1 = 2 from Equiv.swap_apply_left _ _]; change dd 0 (1 - γ) * dd 1 (1 - γ) = dd 0 γ * dd 2 γ; rw [t0, t2]
    · change ee (tau 2) (1 - γ) = ee 2 γ
      rw [show tau 2 = 1 from Equiv.swap_apply_right _ _]; change dd 0 (1 - γ) * dd 2 (1 - γ) = dd 0 γ * dd 1 γ; rw [t0, t1]
  unfold lam; rw [hE, hS]

theorem lc_tau (γ : ℂ) : lc (1 - γ) = lc γ := by
  unfold lc
  rw [← Equiv.sum_comp tau]; exact congrArg _ (Finset.sum_congr rfl fun j _ => lam_tau j γ)

end N3RATL.Cv

end PartVB

noncomputable section PartVC

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL.Cv

open Complex Set Topology N3REC HXP3T95HT

open scoped unitInterval

variable {b : ℕ} [hb : Fact (2 ≤ b)]

theorem fib_fin {γ : ℂ} (h : Ok γ) : {x : Cur b | al x = γ}.Finite := by
  let p : Polynomial ℂ := Polynomial.C (1 - γ) * Polynomial.X ^ (b * b) - Polynomial.C (γ ^ b) * Polynomial.X
  have hbb : b * b ≠ 1 := by have := hb.out; nlinarith
  have hp : p ≠ 0 := fun h0 => by
    have h1 := congrArg (fun q => Polynomial.coeff q (b * b)) h0
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, Polynomial.coeff_zero, Polynomial.coeff_X_of_ne_one hbb, mul_one, mul_zero, sub_zero] at h1
    exact sub_ne_zero.2 h.2.symm h1
  refine Set.Finite.of_finite_image (f := fun x : Cur b => x.1.1) (Set.Finite.subset (Finset.finite_toSet p.roots.toFinset) ?_) fun x hx y hy hxy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : x.1.1 ^ b * x.1.2 = γ := hx
    have h2 : x.1.1 * x.1.2 ^ b = 1 - γ := by have := al_be x; rw [show al x = γ from hx] at this; exact this
    rw [← h2, ← h1, mul_pow, ← pow_mul]; ring
  · have h1 : x.1.1 ^ b * x.1.2 = γ := hx
    have h2 : y.1.1 ^ b * y.1.2 = γ := hy
    have hxy' : x.1.1 = y.1.1 := hxy
    have h3 : x.1.1 ^ b ≠ 0 := fun h0 => h.1 (by rw [← h1, h0, zero_mul])
    refine Subtype.ext (Prod.ext hxy' (mul_left_cancel₀ h3 (h1.trans ?_)))
    rw [hxy']; exact h2.symm

/-- the vertices -/
def Vx (b : ℕ) : Type := {x : Cur b // (∃ s, al x = cc s) ∨ ∃ j, al x = mj j}

instance : TopologicalSpace (Vx b) := inferInstanceAs (TopologicalSpace {x : Cur b // _})

instance : T2Space (Vx b) := inferInstanceAs (T2Space {x : Cur b // _})

instance : Finite (Vx b) := by
  have h : {x : Cur b | (∃ s, al x = cc s) ∨ ∃ j, al x = mj j}.Finite := by
    have h1 : {x : Cur b | (∃ s, al x = cc s) ∨ ∃ j, al x = mj j} = (⋃ s, {x | al x = cc s}) ∪ ⋃ j, {x | al x = mj j} := by ext x; simp
    rw [h1]; exact (Set.finite_iUnion fun s => fib_fin (cc_ok s)).union (Set.finite_iUnion fun j => fib_fin (mj_ok j))
  exact h

instance : Fintype (Vx b) := Fintype.ofFinite _

instance : DecidableEq (Vx b) := Classical.decEq _

def vc (s : Bool) (x : Cur b) : Vx b := ⟨T (sv s) x (cc s), Or.inl ⟨s, T_al (sv_ok s) x (cc_ok s)⟩⟩

def vm (s : Bool) (x : Cur b) (j : Fin 3) : Vx b := ⟨T (sv s) x (mj j), Or.inr ⟨j, T_al (sv_ok s) x (mj_ok j)⟩⟩

variable (b) in
/-- the graph -/
def KG : Finset (Finset (Vx b)) := by classical exact Finset.univ.filter fun ρ0 => ∃ (s : Bool) (w : Vx b) (j : Fin 3), ρ0 ⊆ {vc s w.1, vm s w.1 j}

theorem mem_KG {ρ0 : Finset (Vx b)} : ρ0 ∈ KG b ↔ ∃ (s : Bool) (w : Vx b) (j : Fin 3), ρ0 ⊆ {vc s w.1, vm s w.1 j} := by classical simp [KG]

theorem cur_ne : Nonempty (Cur b) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 2 : ℂ) (Nat.succ_pos b)
  refine ⟨⟨(z, z), ?_⟩⟩
  change z ^ b * z + z * z ^ b = 1
  rw [← pow_succ, ← pow_succ', hz]; norm_num

instance : Nonempty (Vx b) := cur_ne.map (vc true)

section act

variable {N : Type} [Group N] [MulAction N (Cur b)] [CurA N b]

theorem act_uni (n : N) : ∃ (ρ0 : Bool → Bool) (π : Equiv.Perm (Fin 3)) (e c : ℝ), (∀ x : Cur b, al (n • x) = e * al x + c) ∧ (∀ s, cc (ρ0 s) = e * cc s + c) ∧ (∀ j, mj (π j) = e * mj j + c) ∧ (∀ s, sv (ρ0 s) * e = sv s) ∧
    (∀ γ, lc (e * γ + c) = lc γ) ∧ (∀ j γ, lam (π j) (e * γ + c) = lam j γ) ∧ (∀ γ, Ok γ → Ok (e * γ + c)) ∧ ∀ s (x : Cur b) γ, Ok γ → T (sv (ρ0 s)) (n • x) (e * γ + c) = n • T (sv s) x γ := by
  rcases T_act (b := b) n with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have k : ∀ γ : ℂ, ((1 : ℝ) : ℂ) * γ + ((0 : ℝ) : ℂ) = γ := fun γ => by push_cast; ring
    exact ⟨id, 1, 1, 0, fun x => by rw [k, h1], fun s => (k _).symm, fun j => (k _).symm, fun s => mul_one _, fun γ => by rw [k], fun j γ => by rw [k]; rfl, fun γ h => by rwa [k], fun s x γ h => by rw [k]; exact h2 (sv_ok s) x h⟩
  · have k : ∀ γ : ℂ, ((-1 : ℝ) : ℂ) * γ + ((1 : ℝ) : ℂ) = 1 - γ := fun γ => by push_cast; ring
    refine ⟨not, tau, -1, 1, fun x => by rw [k, h1], fun s => by rw [k]; exact cc_not s, fun j => by rw [k]; exact mj_tau j, fun s => by rw [sv_not]; ring, fun γ => by rw [k]; exact lc_tau γ, fun j γ => by rw [k]; exact lam_tau j γ,
      fun γ h => by rw [k]; exact ⟨sub_ne_zero.2 h.2.symm, fun h' => h.1 (by linear_combination -h')⟩, fun s x γ h => by rw [k, sv_not]; exact h2 (sv_ok s) x h⟩

theorem vx_mem (n : N) (v : Vx b) : (∃ s, al (n • v.1) = cc s) ∨ ∃ j, al (n • v.1) = mj j := by
  obtain ⟨ρ0, π, e, c, h1, h2, h3, -⟩ := act_uni (b := b) n
  rcases v.2 with ⟨s, h⟩ | ⟨j, h⟩
  · exact Or.inl ⟨ρ0 s, by rw [h1, h, h2]⟩
  · exact Or.inr ⟨π j, by rw [h1, h, h3]⟩

instance : MulAction N (Vx b) where
  smul n v := ⟨n • v.1, vx_mem n v⟩
  one_smul v := Subtype.ext (one_smul N v.1)
  mul_smul n n' v := Subtype.ext (mul_smul n n' v.1)

theorem vx_val (n : N) (v : Vx b) : (n • v).1 = n • v.1 := rfl

theorem act_v (n : N) : ∃ (ρ0 : Bool → Bool) (π : Equiv.Perm (Fin 3)) (e c : ℝ), (∀ x : Cur b, al (n • x) = e * al x + c) ∧ (∀ s, sv (ρ0 s) * e = sv s) ∧ (∀ γ, lc (e * γ + c) = lc γ) ∧ (∀ j γ, lam (π j) (e * γ + c) = lam j γ) ∧
    (∀ s (x : Cur b) γ, Ok γ → T (sv (ρ0 s)) (n • x) (e * γ + c) = n • T (sv s) x γ) ∧ (∀ s (x : Cur b), vc (ρ0 s) (n • x) = n • vc s x) ∧ ∀ s (x : Cur b) j, vm (ρ0 s) (n • x) (π j) = n • vm s x j := by
  obtain ⟨ρ0, π, e, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := act_uni (b := b) n
  refine ⟨ρ0, π, e, c, h1, h4, h5, h6, h8, fun s x => Subtype.ext ?_, fun s x j => Subtype.ext ?_⟩
  · change T _ _ _ = n • T _ _ _; rw [h2, h8 s x _ (cc_ok s)]
  · change T _ _ _ = n • T _ _ _; rw [h3, h8 s x _ (mj_ok j)]

instance : GInv N (KG b) := ⟨fun n σ' hσ => by
  obtain ⟨s, w, j, h⟩ := mem_KG.1 hσ
  obtain ⟨ρ0, π, e, c, -, -, -, -, -, h1, h2⟩ := act_v (b := b) n
  refine mem_KG.2 ⟨ρ0 s, n • w, π j, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  have h3 := h hu
  rw [vx_val, h1, h2]
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
  exact h3.imp (congrArg _) (congrArg _)⟩

end act

end N3RATL.Cv

end PartVC

noncomputable section PartVE

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace N3RATL

open N3REC Topology Set HXP3T95HT Metric

open scoped unitInterval

/-- the interval property of the function `(t^2-1)^2 / t` -/
theorem int_prop {T C R : ℝ} (hT : 0 < T) (hC : 0 < C) (h : (T ^ 2 - 1) ^ 2 < R) (hb : (T ≤ C * T ∧ C * T ≤ 1) ∨ (1 ≤ C * T ∧ C * T ≤ T)) : ((C * T) ^ 2 - 1) ^ 2 < C * R := by
  have hR : 0 < R := lt_of_le_of_lt (sq_nonneg _) h
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hC1 : 1 ≤ C := by by_contra hc; push Not at hc; nlinarith
    have a1 : 0 ≤ 1 - (C * T) ^ 2 := by nlinarith [mul_pos hC hT]
    have a2 : 1 - (C * T) ^ 2 ≤ 1 - T ^ 2 := by nlinarith [mul_pos hC hT]
    have a3 : (1 - (C * T) ^ 2) ^ 2 ≤ (1 - T ^ 2) ^ 2 := pow_le_pow_left₀ a1 a2 2
    nlinarith
  · have hC1 : C ≤ 1 := by by_contra hc; push Not at hc; nlinarith
    have a1 : 0 ≤ (C * T) ^ 2 - 1 := by nlinarith
    have a2 : (C * T) ^ 2 - 1 ≤ C * (T ^ 2 - 1) := by nlinarith [mul_nonneg hC.le (mul_nonneg (sub_nonneg.2 hC1) (sq_nonneg T))]
    have a3 : ((C * T) ^ 2 - 1) ^ 2 ≤ (C * (T ^ 2 - 1)) ^ 2 := pow_le_pow_left₀ a1 a2 2
    have a4 : (C * (T ^ 2 - 1)) ^ 2 ≤ C * (T ^ 2 - 1) ^ 2 := by
      have : (C * (T ^ 2 - 1)) ^ 2 = C * (C * (T ^ 2 - 1) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (T ^ 2 - 1)]) hC.le
    nlinarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- a chart of `E` in a permutation space -/
structure Cht (G : Type) [Group G] [MulAction G ι] [DistribMulAction G E] (A : (ι → ℝ) →L[ℝ] E) (J : E →L[ℝ] (ι → ℝ)) : Prop where
  sec : ∀ y, A (J y) = y
  eA : ∀ (g : G) x, A (pa g x) = g • A x
  eJ : ∀ (g : G) y, J (g • y) = pa g (J y)

/-- the function of the finite model -/
def Ph (D : ℕ) (f : E → ℂ) (A : (ι → ℝ) →L[ℝ] E) (J : E →L[ℝ] (ι → ℝ)) (x : ι → ℝ) : ℝ := (f (A x)).re - ((‖A x‖ ^ 2) ^ D - 1) ^ 2 - ∑ i, (x i - J (A x) i) ^ 2

variable {G : Type} [Group G] [MulAction G ι] [DistribMulAction G E] {A : (ι → ℝ) →L[ℝ] E} {J : E →L[ℝ] (ι → ℝ)} {D : ℕ} {f : E → ℂ}

theorem Ph_inv [UA G E] [Iv G f] (c : Cht G A J) : Pv G (Ph D f A J) := ⟨fun g x => by
  unfold Ph
  rw [c.eA, iv_eq f, UA.nrm, c.eJ]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G)) fun i => (x i - J (A x) i) ^ 2⟩

theorem Ph_cd (hf : IsF D f) : ContDiff ℝ 1 (Ph D f A J) := by
  have h1 : ContDiff ℝ 1 fun x => f (A x) := (hf.cd.restrict_scalars ℝ).comp A.contDiff
  have h2 : ContDiff ℝ 1 fun x => ‖A x‖ ^ 2 := A.contDiff.norm_sq ℂ
  have h3 : ContDiff ℝ 1 fun x => (f (A x)).re := Complex.reCLM.contDiff.comp h1
  refine (h3.sub (((h2.pow D).sub contDiff_const).pow 2)).sub (ContDiff.sum fun i _ => ContDiff.pow (ContDiff.sub (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff ?_) 2)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (J.comp A)).contDiff

theorem IsF.bd (hf : IsF D f) (hD : 1 ≤ D) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, (f y).re ≤ M * ‖y‖ ^ D := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hf.cd.continuous.continuousOn
  refine ⟨|C|, abs_nonneg _, fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy, hf.zero hD, norm_zero, zero_pow (by omega), mul_zero]; exact le_rfl
  · have h1 : f y = ((‖y‖ ^ D : ℝ) : ℂ) * f (nm y) := by
      rw [← hf.homR]; unfold nm; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
    have h2 := hC (nm y) (by simpa using nm_norm hy)
    rw [h1, Complex.re_ofReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (((Complex.re_le_norm _).trans h2).trans (le_abs_self C)) (by positivity)

theorem Ph_line (hf : IsF D f) (c : Cht G A J) (y : E) (s : ℝ) : Ph D f A J (J (s • y)) = s ^ D * (f y).re - ((s ^ 2) ^ D * (‖y‖ ^ 2) ^ D - 1) ^ 2 := by
  unfold Ph
  simp only [c.sec, sub_self]
  rw [hf.homR, Complex.re_ofReal_mul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]; simp

theorem Ph_split (x : ι → ℝ) (c : Cht G A J) : Ph D f A J x = Ph D f A J (J (A x)) - ∑ i, (x i - J (A x) i) ^ 2 := by
  unfold Ph; simp [c.sec]

theorem Ph_bd (hf : IsF D f) (hD : 1 ≤ D) (c : Cht G A J) : ∃ B : ℝ, ∀ x, -1 ≤ Ph D f A J x → ‖x‖ ≤ B := by
  obtain ⟨M, hM, h⟩ := hf.bd hD
  refine ⟨‖J‖ * (2 + M) + (1 + M * (2 + M) ^ D), fun x hx => ?_⟩
  have hs : 0 ≤ ∑ i, (x i - J (A x) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e := h (A x)
  have hn := norm_nonneg (A x)
  have h1 : ‖A x‖ ≤ 2 + M := by
    by_contra hc
    push Not at hc
    set T := ‖A x‖ ^ D with hT
    have t1 : 2 + M < T := lt_of_lt_of_le hc (le_self_pow₀ (by linarith) (by omega))
    have t2 : (‖A x‖ ^ 2) ^ D = T ^ 2 := by rw [hT, ← pow_mul, ← pow_mul, mul_comm]
    unfold Ph at hx
    rw [t2] at hx
    have t3 : T ≤ T ^ 2 - 1 := by nlinarith
    have t4 : T ^ 2 ≤ (T ^ 2 - 1) ^ 2 := pow_le_pow_left₀ (by linarith) t3 2
    nlinarith
  have h2 : ∑ i, (x i - J (A x) i) ^ 2 ≤ 1 + M * (2 + M) ^ D := by
    have h3 : M * ‖A x‖ ^ D ≤ M * (2 + M) ^ D := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h1 D) hM
    unfold Ph at hx
    nlinarith [sq_nonneg ((‖A x‖ ^ 2) ^ D - 1)]
  have hK : 1 ≤ 1 + M * (2 + M) ^ D := by have : 0 ≤ M * (2 + M) ^ D := by positivity
                                          linarith
  have h4 : ‖x - J (A x)‖ ≤ 1 + M * (2 + M) ^ D := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by
    have h5 : (x i - J (A x) i) ^ 2 ≤ 1 + M * (2 + M) ^ D := (Finset.single_le_sum (f := fun i => (x i - J (A x) i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans h2
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq (h5.trans ?_) (by linarith)
    nlinarith
  calc ‖x‖ = ‖J (A x) + (x - J (A x))‖ := by rw [add_sub_cancel]
    _ ≤ ‖J (A x)‖ + ‖x - J (A x)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) h4

theorem dl_ph {Φ : (ι → ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ) {x : ι → ℝ} (h0 : fderiv ℝ Φ x = 0) {l : ℝ → ι → ℝ} {s : ℝ} {v : ι → ℝ} (hl : HasDerivAt l v s) (e : l s = x) {ψ : ℝ → ℝ} {d : ℝ} (h1 : ∀ t, Φ (l t) = ψ t)
    (h2 : HasDerivAt ψ d s) : d = 0 := by
  have h3 : HasDerivAt (fun t => Φ (l t)) (fderiv ℝ Φ (l s) v) s := ((hΦ.differentiable one_ne_zero) (l s)).hasFDerivAt.comp_hasDerivAt s hl
  rw [e, h0] at h3
  rw [funext h1] at h3
  exact h2.unique h3

theorem Ph_reg (hf : IsF D f) (hD : 1 ≤ D) (c : Cht G A J) (nd : ∀ y, y ≠ 0 → fderiv ℂ f y ≠ 0) (x : ι → ℝ) (hx : Ph D f A J x = 0) : fderiv ℝ (Ph D f A J) x ≠ 0 := by
  intro h0
  have cd : ContDiff ℝ 1 (Ph D f A J) := Ph_cd hf
  have a1 : ∑ i, (x i - J (A x) i) ^ 2 = 0 := by
    have l1 : ∀ t : ℝ, A (x + t • (x - J (A x))) = A x := fun t => by rw [map_add, map_smul, map_sub, c.sec, sub_self, smul_zero, add_zero]
    have := dl_ph cd h0 (l := fun t : ℝ => x + t • (x - J (A x))) (s := 0) (v := x - J (A x)) (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - J (A x))).const_add x) (by simp)
      (ψ := fun t => ((f (A x)).re - ((‖A x‖ ^ 2) ^ D - 1) ^ 2) - (1 + t) ^ 2 * ∑ i, (x i - J (A x) i) ^ 2) (d := -(2 * ∑ i, (x i - J (A x) i) ^ 2)) (fun t => by
        unfold Ph
        rw [l1, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring) (by
        have := (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (∑ i, (x i - J (A x) i) ^ 2)).const_sub ((f (A x)).re - ((‖A x‖ ^ 2) ^ D - 1) ^ 2))
        refine this.congr_deriv ?_
        simp)
    linarith
  have a2 : J (A x) = x := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 a1 i (Finset.mem_univ i)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  set y := A x with hy
  set N := (‖y‖ ^ 2) ^ D with hN
  have hN0 : 0 ≤ N := by positivity
  have b1 : (f y).re = (N - 1) ^ 2 := by
    have := Ph_line hf c y 1
    rw [one_smul, a2, hx] at this
    simp only [one_pow, one_mul] at this
    linarith
  have b2 : N = 1 := by
    have h1 := dl_ph cd h0 (l := fun t : ℝ => J (t • y)) (s := 1) (v := J y) (by
        have := (J.hasFDerivAt (x := (1 : ℝ) • y)).comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const y)
        exact HasDerivAt.congr_deriv this (by simp)) (by change J ((1 : ℝ) • y) = x; rw [one_smul, a2])
      (ψ := fun s => s ^ D * (f y).re - ((s ^ 2) ^ D * N - 1) ^ 2) (d := D * (f y).re - 2 * (N - 1) * (2 * D * N)) (fun t => Ph_line hf c y t) (by
        have d1 := (hasDerivAt_pow D (1 : ℝ)).mul_const (f y).re
        have d2 : HasDerivAt (fun s : ℝ => (s ^ 2) ^ D) (2 * D : ℝ) 1 := by
          have := hasDerivAt_pow (2 * D) (1 : ℝ)
          simp only [pow_mul, one_pow, mul_one] at this
          simpa using this
        have d3 := ((d2.mul_const N).sub_const 1).pow 2
        refine (d1.sub d3).congr_deriv ?_
        simp only [one_pow, one_mul, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
    rw [b1] at h1
    have h2 : (D : ℝ) * ((N - 1) * (-1 - 3 * N)) = 0 := by linear_combination h1
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hD') with h | h
    · linarith
    · nlinarith
  have hy0 : y ≠ 0 := by
    rintro h
    rw [hN, h, norm_zero, zero_pow two_ne_zero, zero_pow (by omega)] at b2
    exact zero_ne_one b2
  refine nd y hy0 (ContinuousLinearMap.ext fun v => ?_)
  have key : ∀ v : E, (fderiv ℂ f y v).re = 0 := fun v => by
    have dl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have dn : HasDerivAt (fun t : ℝ => (‖y + t • v‖ ^ 2) ^ D) (deriv (fun t : ℝ => (‖y + t • v‖ ^ 2) ^ D) 0) 0 := by
      have : ContDiff ℝ 1 fun t : ℝ => (‖y + t • v‖ ^ 2) ^ D := ((contDiff_const.add (contDiff_id.smul contDiff_const)).norm_sq ℂ).pow D
      exact ((this.differentiable one_ne_zero) 0).hasDerivAt
    refine dl_ph cd h0 (l := fun t : ℝ => J (y + t • v)) (s := 0) (v := J v) ?_ ?_ (ψ := fun t => (f (y + t • v)).re - ((‖y + t • v‖ ^ 2) ^ D - 1) ^ 2) (fun t => ?_) ?_
    · exact (J.hasFDerivAt (x := y + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) dl
    · change J (y + (0 : ℝ) • v) = x; rw [zero_smul, add_zero, a2]
    · unfold Ph; simp only [c.sec, sub_self]; simp
    · have e0 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
      have d0 := (((hf.cd.differentiable one_ne_zero) (y + (0 : ℝ) • v)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) dl
      have d1 : HasDerivAt (fun t : ℝ => (f (y + t • v)).re) (fderiv ℂ f (y + (0 : ℝ) • v) v).re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) d0
      rw [e0] at d1
      have d2 := (dn.sub_const 1).pow 2
      refine (d1.sub d2).congr_deriv ?_
      rw [e0, ← hN, b2]; simp
  refine Complex.ext (key v) ?_
  have h1 := key (Complex.I • v)
  rw [map_smul, smul_eq_mul, Complex.I_mul_re] at h1
  change _ = (0 : ℂ).im
  rw [Complex.zero_im]; linarith

/-- the retraction onto the sphere -/
theorem Ph_om [UA G E] [Iv G f] [Pv G (Ph D f A J)] (hf : IsF D f) (hD : 1 ≤ D) (c : Cht G A J) : GEquiv G (Om f) (Pos (Ph D f A J)) := by
  have pr : ∀ x : Pos (Ph D f A J), (((‖A x.1‖ ^ D) ^ 2 - 1) ^ 2 < (f (A x.1)).re) := fun x => by
    have h1 := x.2
    rw [Ph_split x.1 c] at h1
    have h2 : 0 ≤ ∑ i, (x.1 i - J (A x.1) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h3 := Ph_line hf c (A x.1) 1
    rw [one_smul] at h3
    simp only [one_pow, one_mul] at h3
    rw [← pow_mul, mul_comm D 2, pow_mul]
    linarith
  have pp : ∀ x : Pos (Ph D f A J), 0 < (f (A x.1)).re := fun x => lt_of_le_of_lt (sq_nonneg _) (pr x)
  have ne : ∀ x : Pos (Ph D f A J), A x.1 ≠ 0 := fun x => hf.ne hD (pp x)
  have cA : Continuous fun x : Pos (Ph D f A J) => A x.1 := A.continuous.comp continuous_subtype_val
  have u0 : ∀ x : Om f, 0 < Ph D f A J (J x.1) := fun x => by
    have h3 := Ph_line hf c x.1 1
    rw [one_smul, x.2.1] at h3
    rw [h3]; simpa using x.2.2
  let u : C(Om f, Pos (Ph D f A J)) := ⟨fun x => ⟨J x.1, u0 x⟩, Continuous.subtype_mk (f := fun x : Om f => J x.1) (J.continuous.comp continuous_subtype_val) u0⟩
  let w : C(Pos (Ph D f A J), Om f) := ⟨fun x => ⟨nm (A x.1), hf.nm_re hD (pp x)⟩, (nm_cont cA ne).subtype_mk _⟩
  have hu : ∀ (g : G) x, u (g • x) = g • u x := fun g x => Subtype.ext (c.eJ g x.1)
  have hw : ∀ (g : G) x, w (g • x) = g • w x := fun g x => Subtype.ext (by change nm (A (pa g x.1)) = g • nm (A x.1); rw [c.eA, nm_smul])
  have e1 : w.comp u = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (by change nm (A (J x.1)) = x.1; rw [c.sec, nm_one x.2.1])
  let H1 : I × Pos (Ph D f A J) → ι → ℝ := fun p => J (A p.2.1) + (1 - p.1.1) • (p.2.1 - J (A p.2.1))
  have hH1 : ∀ p, 0 < Ph D f A J (H1 p) := fun p => by
    have a1 : A (H1 p) = A p.2.1 := by change A (J _ + _ • (_ - J _)) = _; rw [map_add, map_smul, map_sub, c.sec, sub_self, smul_zero, add_zero]
    have a2 := p.2.2
    rw [Ph_split _ c] at a2 ⊢
    rw [a1]
    have a3 : ∑ i, (H1 p i - J (A p.2.1) i) ^ 2 = (1 - p.1.1) ^ 2 * ∑ i, (p.2.1 i - J (A p.2.1) i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (J (A p.2.1) i + (1 - p.1.1) * (p.2.1 i - J (A p.2.1) i) - J (A p.2.1) i) ^ 2 = _
      ring
    rw [a3]
    have a4 : 0 ≤ ∑ i, (p.2.1 i - J (A p.2.1) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have a5 : (1 - p.1.1) ^ 2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
    nlinarith
  let r : I × Pos (Ph D f A J) → ℝ := fun p => (1 - p.1.1) + p.1.1 * ‖A p.2.1‖⁻¹
  let H2 : I × Pos (Ph D f A J) → ι → ℝ := fun p => J (r p • A p.2.1)
  have hH2 : ∀ p, 0 < Ph D f A J (H2 p) := fun p => by
    have n0 : 0 < ‖A p.2.1‖ := norm_pos_iff.2 (ne p.2)
    have i0 : 0 < ‖A p.2.1‖⁻¹ := inv_pos.2 n0
    have t0 := p.1.2.1
    have t1 := p.1.2.2
    have r0 : 0 < r p := by
      change 0 < (1 - p.1.1) + p.1.1 * ‖A p.2.1‖⁻¹
      rcases eq_or_lt_of_le t0 with h | h
      · rw [← h]; simp
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t1) (mul_pos h i0)
    have rn : r p * ‖A p.2.1‖ = (1 - p.1.1) * ‖A p.2.1‖ + p.1.1 := by
      change ((1 - p.1.1) + p.1.1 * ‖A p.2.1‖⁻¹) * ‖A p.2.1‖ = _
      rw [add_mul, mul_assoc, inv_mul_cancel₀ n0.ne', mul_one]
    change 0 < Ph D f A J (J (r p • A p.2.1))
    rw [Ph_line hf c]
    have key := int_prop (T := ‖A p.2.1‖ ^ D) (C := r p ^ D) (pow_pos n0 D) (pow_pos r0 D) (pr p.2) (by
      rw [← mul_pow, rn]
      rcases le_total ‖A p.2.1‖ 1 with h | h
      · exact Or.inl ⟨pow_le_pow_left₀ n0.le (by nlinarith) D, pow_le_one₀ (by nlinarith) (by nlinarith)⟩
      · exact Or.inr ⟨one_le_pow₀ (by nlinarith), pow_le_pow_left₀ (by nlinarith) (by nlinarith) D⟩)
    have e : (r p ^ 2) ^ D * (‖A p.2.1‖ ^ 2) ^ D = (r p ^ D * ‖A p.2.1‖ ^ D) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 D]
    rw [e]; linarith
  have c1 : Continuous H1 := by
    have : Continuous fun p : I × Pos (Ph D f A J) => A p.2.1 := cA.comp continuous_snd
    exact (J.continuous.comp this).add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ((continuous_subtype_val.comp continuous_snd).sub (J.continuous.comp this)))
  have c2 : Continuous H2 := by
    have h : Continuous fun p : I × Pos (Ph D f A J) => A p.2.1 := cA.comp continuous_snd
    have hr : Continuous r := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add ((continuous_subtype_val.comp continuous_fst).mul (h.norm.inv₀ fun p => norm_ne_zero_iff.2 (ne p.2)))
    exact J.continuous.comp (hr.smul h)
  let m : C(Pos (Ph D f A J), Pos (Ph D f A J)) := ⟨fun x => ⟨H1 (1, x), hH1 _⟩, (c1.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have g1 : GHo G (ContinuousMap.id _) m := ⟨⟨⟨fun p => ⟨H1 p, hH1 p⟩, c1.subtype_mk _⟩, fun x => Subtype.ext (by
      change J (A x.1) + (1 - (0 : ℝ)) • (x.1 - J (A x.1)) = x.1
      rw [sub_zero, one_smul, add_sub_cancel]), fun x => rfl⟩, fun g t x => Subtype.ext (by
      change J (A (pa g x.1)) + (1 - t.1) • (pa g x.1 - J (A (pa g x.1))) = pa g (J (A x.1) + (1 - t.1) • (x.1 - J (A x.1)))
      rw [c.eA, c.eJ]; rfl)⟩
  have g2 : GHo G m (u.comp w) := ⟨⟨⟨fun p => ⟨H2 p, hH2 p⟩, c2.subtype_mk _⟩, fun x => Subtype.ext (by
      change J (((1 - (0 : ℝ)) + 0 * ‖A x.1‖⁻¹) • A x.1) = J (A x.1) + (1 - (1 : ℝ)) • (x.1 - J (A x.1))
      rw [sub_zero, zero_mul, add_zero, one_smul, sub_self, zero_smul, add_zero]), fun x => Subtype.ext (by
      change J (((1 - (1 : ℝ)) + 1 * ‖A x.1‖⁻¹) • A x.1) = J (nm (A x.1))
      rw [sub_self, zero_add, one_mul]; rfl)⟩, fun g t x => Subtype.ext (by
      change J (((1 - t.1) + t.1 * ‖A (pa g x.1)‖⁻¹) • A (pa g x.1)) = pa g (J (((1 - t.1) + t.1 * ‖A x.1‖⁻¹) • A x.1))
      rw [c.eA, UA.nrm, ← smul_real, c.eJ])⟩
  exact ⟨u, w, hu, hw, by rw [e1]; exact ⟨ContinuousMap.Homotopy.refl _, fun g t x => rfl⟩, (g1.trans g2).symm⟩

/-- **The level of a nondegenerate invariant form has a finite model.** -/
theorem lv_model [UA G E] [Iv G f] (hf : IsF D f) (hD : 1 ≤ D) (nd : ∀ y, y ≠ 0 → fderiv ℂ f y ≠ 0) (c : Cht G A J) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MulAction G V) (K : Finset (Finset V)) (_ : GInv G K), F1.IsComplex K ∧ GEquiv G (Lv f) (R K) := by
  have := Ph_inv (D := D) (f := f) c
  obtain ⟨B, hB⟩ := Ph_bd hf hD c
  obtain ⟨V, i1, i2, i3, K, i4, h1, h2⟩ := open_model (G := G) (Ph_cd (A := A) (J := J) hf) hB (Ph_reg hf hD c nd)
  exact ⟨V, i1, i2, i3, K, i4, h1, ((lv_om hf hD).trans (Ph_om hf hD c)).trans h2⟩

end N3RATL

end PartVE

noncomputable section PartVG

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL

open N3REC Topology Set HXP3T95HT N3LAT N3CANC N3SEC N3D N3FERM Topology.RelCWComplex AbstractSimplicialComplex HXN3SEC.TF

open scoped MonoidAlgebra ContinuousMap

/-- the symmetric group, as the group of the monomial matrices of type `(1,1)` -/
abbrev Gt (a : ℕ) : Type := ↥(⊤ : Subgroup (Mon 1 a))

/-- the permutation of an element -/
def sg {a : ℕ} : Gt a →* Equiv.Perm (Fin a) where
  toFun g := g.1.s
  map_one' := rfl
  map_mul' _ _ := rfl

variable {a b : ℕ}

instance rvAct : MulAction (Gt a) (RV a b) where
  smul g v := actR (sg g) v
  one_smul v := by
    change actR (sg 1) v = v
    cases v with
    | set S => exact congrArg RV.set (by rw [map_one]; exact Finset.image_id)
    | cone x => rfl
  mul_smul g g' v := by
    change actR (sg (g * g')) v = actR (sg g) (actR (sg g') v)
    cases v with
    | set S => exact congrArg RV.set (by rw [map_mul, Finset.image_image]; rfl)
    | cone x => refine congrArg RV.cone (funext fun i => ?_); rw [map_mul, mul_inv_rev]; rfl

variable [NeZero b]

instance rvInv : GInv (Gt a) (ratC a b) := ⟨fun g s hs => HXN3SEC.TG.ratC_act (sg g) hs⟩

/-- the finite complex of a finite simplicial complex -/
instance rlCW {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) : CWComplex (univ : Set (Realization (ChC K))) := realizationCWComplex (ChC K)

instance rlFin {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) : Topology.RelCWComplex.Finite (univ : Set (Realization (ChC K))) := by
  refine Topology.RelCWComplex.finite_of_finite_cells (Finite.of_injective (fun c : Σ m, Topology.RelCWComplex.cell (univ : Set (Realization (ChC K))) m => (show AbstractSimplicialComplex.RealizationCell (ChC K) c.1 from c.2).1.1) ?_)
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  let c' : AbstractSimplicialComplex.RealizationCell (ChC K) a := c
  let d' : AbstractSimplicialComplex.RealizationCell (ChC K) b := d
  have h' : c'.1.1 = d'.1.1 := h
  obtain rfl : a = b := by
    have hc := c'.2
    have hd := d'.2
    rw [h'] at hc
    omega
  exact congrArg (Sigma.mk a) (Subtype.ext (Subtype.ext h') : c' = d')

/-- the action on the cells -/
def rlN (G : Type) [Group G] {V : Type} [Fintype V] [DecidableEq V] [MulAction G V] (K : Finset (Finset V)) [GInv G K] : NCW G (Realization (ChC K)) := ncwO (ChC K)

/-- dimensions of the cells -/
theorem rl_dim {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) {M : ℕ} (hM : ∀ s ∈ K, s.card ≤ M) : ∀ n ≥ M, IsEmpty (cell (univ : Set (Realization (ChC K))) n) := fun n hn => ⟨fun e => by
  let c : RealizationCell (ChC K) n := e
  have hc : N3REC.IsCh c.1.1 := (mem_ChC.1 c.1.2).2
  have h3 : c.1.1.card ≤ (Finset.Icc 1 M).card := by
    refine Finset.card_le_card_of_injOn (fun q => q.s.card) (fun q hq => Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Finset.card_pos.2 q.ne, hM _ q.mem⟩)) fun q hq q' hq' hqq => hc.eq hq hq' hqq
  rw [c.2, Nat.card_Icc] at h3
  omega⟩

end N3RATL

end PartVG

noncomputable section PartVI

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL

open N3REC Topology Set Metric MvPolynomial N3LAST

open scoped unitInterval ContinuousMap

/-- an equivalence with action for the trivial action data is a homotopy equivalence -/
theorem GEq.he {G A B : Type} [Group G] [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] (h : GEquiv G A B) : Nonempty (A ≃ₕ B) := by
  obtain ⟨f, f', _, _, h1, h2⟩ := h
  exact ⟨⟨f, f', h1.hom, h2.hom⟩⟩

/-- a homeomorphism with action -/
theorem GEq.of_homeo {G A B : Type} [Group G] [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] (e : A ≃ₜ B) (h : ∀ (g : G) x, e (g • x) = g • e x) : GEquiv G A B := by
  refine ⟨e, e.symm, h, fun g x => ?_, ?_, ?_⟩
  · refine e.injective ?_
    change e (e.symm (g • x)) = e (g • e.symm x)
    rw [e.apply_symm_apply, h, e.apply_symm_apply]
  · rw [show (e.symm : C(B, A)).comp (e : C(A, B)) = ContinuousMap.id _ from ContinuousMap.ext fun x => e.symm_apply_apply x]
    exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩
  · rw [show (e : C(A, B)).comp (e.symm : C(B, A)) = ContinuousMap.id _ from ContinuousMap.ext fun x => e.apply_symm_apply x]
    exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩

section fix

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {G : Type} [Group G] [DistribMulAction G E] [UA G E]

/-- the fixed space -/
def EH (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E] [UA G E] (H : Subgroup G) : Submodule ℂ E where
  carrier := Fx H E
  zero_mem' := fun g _ => smul_zero g
  add_mem' := fun {x y} hx hy g hg => by rw [smul_add, hx g hg, hy g hg]
  smul_mem' := fun c x hx g hg => by rw [UA.comm, hx g hg]

theorem mem_EH {H : Subgroup G} {x : E} : x ∈ EH E H ↔ ∀ g ∈ H, g • x = x := Iff.rfl

variable (H : Subgroup G)

/-- a fixed point of the space as a point of the fixed set -/
def eF (x : EH E H) : Fx H E := ⟨x.1, x.2⟩

instance ehAct : MulAction (Nq H) (EH E H) where
  smul q x := ⟨(q • eF H x).1, (q • eF H x).2⟩
  one_smul x := Subtype.ext (congrArg Subtype.val (one_smul (Nq H) (eF H x)))
  mul_smul q q' x := Subtype.ext (congrArg Subtype.val (mul_smul q q' (eF H x)))

instance ehDist : DistribMulAction (Nq H) (EH E H) where
  smul_zero q := by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (smul_zero n.1)
  smul_add q x y := by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (smul_add n.1 x.1 y.1)

instance ehUA : UA (Nq H) (EH E H) where
  comm q c x := by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (UA.comm n.1 c x.1)
  nrm q x := by
    induction q using QuotientGroup.induction_on with
    | _ n => exact UA.nrm n.1 x.1

variable (f : E → ℂ)

/-- the restriction of a function to the fixed space -/
def rs (x : EH E H) : ℂ := f x.1

instance rsIv [Iv G f] : Iv (Nq H) (rs H f) := ⟨fun q x => by
  induction q using QuotientGroup.induction_on with
  | _ n => exact iv_eq f n.1 x.1⟩

variable {f} {D : ℕ}

theorem rs_pol (hf : PolF D f) : PolF D (rs H f) := hf.comp (EH E H).subtype

/-- the restriction of a nondegenerate form to a fixed space is nondegenerate, since the gradient at a fixed point is fixed -/
theorem rs_nd [Iv G f] (hf : IsF D f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) : ∀ x, x ≠ 0 → fderiv ℂ (rs H f) x ≠ 0 := fun x hx h => by
  have hd := hf.cd.differentiable one_ne_zero
  have h1 : gr f x.1 ∈ EH E H := fun g hg => by rw [← gr_smul hd, x.2 g hg]
  have h2 : HasFDerivAt (rs H f) ((fderiv ℂ f x.1).comp (EH E H).subtypeL) x := (hd x.1).hasFDerivAt.comp x (EH E H).subtypeL.hasFDerivAt
  rw [h2.fderiv] at h
  have h3 : fderiv ℂ f x.1 (gr f x.1) = 0 := congrArg (fun L : EH E H →L[ℂ] ℂ => L ⟨gr f x.1, h1⟩) h
  have h4 := gr_self f x.1
  rw [h3, Complex.zero_re] at h4
  have h5 : ‖gr f x.1‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 h4.symm
  exact gr_ne (nd x.1 fun h => hx (Subtype.ext h)) (norm_eq_zero.1 h5)

/-- the fixed set of the level -/
def lvH [Iv G f] : Fx H (Lv f) ≃ₜ Lv (rs H f) where
  toFun x := ⟨⟨x.1.1, fun g hg => congrArg Subtype.val (x.2 g hg)⟩, x.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, fun g hg => Subtype.ext (y.1.2 g hg)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun x : Fx H (Lv f) => x.1.1 := continuous_subtype_val.comp continuous_subtype_val
    exact continuous_induced_rng.2 (continuous_induced_rng.2 h)
  continuous_invFun := by
    have h : Continuous fun y : Lv (rs H f) => y.1.1 := continuous_subtype_val.comp continuous_subtype_val
    exact continuous_induced_rng.2 (continuous_induced_rng.2 h)

/-- **The fixed set of the level is the level of any other nondegenerate form on the fixed space.** -/
theorem fx_lv [Iv G f] {t : ℕ} (hf : PolF (t + 1) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (g : EH E H → ℂ) [Iv (Nq H) g] (hg : PolF (t + 1) g) (ng : ∀ x, x ≠ 0 → fderiv ℂ g x ≠ 0) :
    GEquiv (Nq H) (Fx H (Lv f)) (Lv g) := by
  have a1 : GEquiv (Nq H) (Fx H (Lv f)) (Lv (rs H f)) := GEq.of_homeo (lvH H) fun q x => by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (Subtype.ext rfl)
  exact ((a1.trans (lv_om (rs_pol H hf).isF (by omega))).trans (om_same (rs_pol H hf) hg (rs_nd H hf.isF nd) ng)).trans (lv_om hg.isF (by omega)).symm

end fix

section forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem nd_of {n : ℕ} (L : E ≃ₗ[ℂ] (Fin n → ℂ)) {p : Po n} (h : ∀ y, (∀ i, eval y (pderiv i p) = 0) → y = 0) : ∀ x, x ≠ 0 → fderiv ℂ (fun x => eval (L x) p) x ≠ 0 := fun x hx h0 => by
  refine hx ((LinearEquiv.map_eq_zero_iff L).1 (h _ fun i => ?_))
  have h2 : HasFDerivAt (fun x => eval (L x) p) _ x := (hasFD p (L x)).comp x L.toLinearMap.toContinuousLinearMap.hasFDerivAt
  rw [h2.fderiv] at h0
  have h3 := congrArg (fun T : E →L[ℂ] ℂ => T (L.symm (Pi.single i 1))) h0
  simpa [Pi.single_apply] using h3

/-- the Fermat form -/
def pF (n D : ℕ) : Po n := ∑ i, X i ^ D

theorem pF_h (n D : ℕ) : (pF n D).IsHomogeneous D := IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℂ i).pow D

theorem pF_ev {n D : ℕ} (y : Fin n → ℂ) : eval y (pF n D) = ∑ i, y i ^ D := by simp [pF]

theorem pF_nd (n t : ℕ) (y : Fin n → ℂ) (h : ∀ i, eval y (pderiv i (pF n (t + 2))) = 0) : y = 0 := funext fun i => by
  have := h i
  classical
  have e : eval y (pderiv i (pF n (t + 2))) = (t + 2 : ℂ) * y i ^ (t + 1) := by
    unfold pF
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · rw [pderiv_pow, pderiv_X_self]; simp
    · intro j _ hj; rw [pderiv_pow, pderiv_X_of_ne hj]; simp
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [e] at this
  have h2 : (t + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : t + 2 ≠ 0)
  exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 this).resolve_left h2)

/-- the level of the Fermat form in linear coordinates -/
def lvFer {n D : ℕ} (L : E ≃ₗ[ℂ] (Fin n → ℂ)) : Lv (fun x : E => eval (L x) (pF n D)) ≃ₜ N3FERM.Fer n D where
  toFun x := ⟨L x.1, by have h : eval (L x.1) (pF n D) = 1 := x.2; rw [pF_ev] at h; exact h⟩
  invFun y := ⟨L.symm y.1, by change eval (L (L.symm y.1)) _ = 1; rw [L.apply_symm_apply, pF_ev]; exact y.2⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x.1)
  right_inv y := Subtype.ext (L.apply_symm_apply y.1)
  continuous_toFun := continuous_induced_rng.2 (L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2 (L.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val)

theorem fer_wdg (n t : ℕ) (hn : 1 ≤ n) : Nonempty (N3FERM.Fer n (1 * (t + 2)) ≃ₕ Wdg ((t + 1) ^ n) (n - 1)) := by
  have : NeZero (1 * (t + 2)) := ⟨by omega⟩
  obtain ⟨e1⟩ := GEq.he (yf13 (r := 1) (n := n) (k := t + 2) ⊤)
  obtain ⟨e2⟩ := N3FERM.Y_wedge n (1 * (t + 2)) hn
  rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, show 1 * (t + 2) - 1 = t + 1 by omega] at e2
  obtain ⟨e3⟩ := wdg_of ((t + 1) ^ n) (n - 1)
  exact ⟨e1.symm.trans (e2.trans e3)⟩

variable {G : Type} [Group G] [DistribMulAction G E] [UA G E] (H : Subgroup G) {f : E → ℂ}

/-- **The fixed set of the level is a wedge of spheres.** -/
theorem lv_wed [Iv G f] {t : ℕ} (hf : PolF (t + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (h : 0 < Module.finrank ℂ (EH E H)) :
    Nonempty (Fx H (Lv f) ≃ₕ Wdg ((t + 1) ^ Module.finrank ℂ (EH E H)) (Module.finrank ℂ (EH E H) - 1)) := by
  let n := Module.finrank ℂ (EH E H)
  let L : EH E H ≃ₗ[ℂ] (Fin n → ℂ) := crd (EH E H)
  let T := (⊥ : Subgroup (Nq H))
  have h1 : ∀ g : T, g = 1 := fun g => Subtype.ext (Subgroup.mem_bot.1 g.2)
  have uT : UA T (EH E H) := ⟨fun g c x => by rw [h1 g, one_smul, one_smul], fun g x => by rw [h1 g, one_smul]⟩
  have i1 : Iv T (rs H f) := ⟨fun g x => by rw [h1 g, one_smul]⟩
  have i2 : Iv T (fun x : EH E H => eval (L x) (pF n (t + 2))) := ⟨fun g x => by rw [h1 g, one_smul]⟩
  have pg : PolF (t + 2) (fun x : EH E H => eval (L x) (pF n (t + 2))) := PolF.mk' (pF_h n (t + 2)) L.toLinearMap
  have a1 := ((lv_om (G := T) (rs_pol H hf).isF (by omega)).trans (om_same (G := T) (rs_pol H hf) pg (rs_nd H hf.isF nd) (nd_of L (pF_nd n t)))).trans (lv_om (G := T) pg.isF (by omega)).symm
  obtain ⟨e1⟩ := GEq.he a1
  obtain ⟨e2⟩ := fer_wdg n t h
  rw [show 1 * (t + 2) = t + 2 by omega] at e2
  exact ⟨(lvH H).toHomotopyEquiv.trans (e1.trans ((lvFer L).toHomotopyEquiv.trans e2))⟩

/-- the level is empty on a fixed space of dimension zero -/
theorem lv_emp [Iv G f] {D : ℕ} (hf : IsF D f) (hD : 1 ≤ D) (h : Module.finrank ℂ (EH E H) = 0) : Fx H (Lv f) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
  have h1 : (⟨x.1, fun g hg => congrArg Subtype.val (hx g hg)⟩ : EH E H) = 0 := (Module.finrank_zero_iff.1 h).elim _ _
  have h2 : x.1 = 0 := congrArg Subtype.val h1
  have h3 := x.2
  rw [h2, hf.zero hD] at h3
  exact zero_ne_one h3

/-- the level is finite on a fixed space of dimension one -/
theorem lv_fin [Iv G f] {t : ℕ} (hf : PolF (t + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (h : Module.finrank ℂ (EH E H) = 1) : _root_.Finite (Lv (rs H f)) := by
  obtain ⟨v, hv, hs⟩ := finrank_eq_one_iff'.1 h
  have hh := (rs_pol H hf).isF
  have h1 : ∀ x : Lv (rs H f), ∃ c : ℂ, c • v = x.1 ∧ c ^ (t + 2) * rs H f v = 1 := fun x => by
    obtain ⟨c, hc⟩ := hs x.1
    exact ⟨c, hc, by rw [← hh.hom, hc]; exact x.2⟩
  choose c hc hc' using h1
  have hfv : rs H f v ≠ 0 := fun h0 => by
    refine rs_nd H hf.isF nd v hv (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨r, rfl⟩ := hs w
    rw [map_smul]
    have d1 : HasDerivAt (fun s : ℂ => rs H f (s • v)) (fderiv ℂ (rs H f) ((1 : ℂ) • v) v) 1 := by
      have := ((hh.cd.differentiable one_ne_zero) ((1 : ℂ) • v)).hasFDerivAt.comp_hasDerivAt (1 : ℂ) ((hasDerivAt_id (1 : ℂ)).smul_const v)
      exact HasDerivAt.congr_deriv this (by simp)
    have d2 : HasDerivAt (fun s : ℂ => rs H f (s • v)) 0 1 := by
      rw [show (fun s : ℂ => rs H f (s • v)) = fun _ => 0 from funext fun s => by rw [hh.hom, h0, mul_zero]]
      exact hasDerivAt_const _ _
    have d3 := d1.unique d2
    rw [one_smul] at d3
    rw [d3]; simp
  let q : Polynomial ℂ := Polynomial.X ^ (t + 2) - Polynomial.C (rs H f v)⁻¹
  have hq : q ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) _
  have fin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have := fin.to_subtype
  refine Finite.of_injective (fun x : Lv (rs H f) => (⟨c x, by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
    change Polynomial.eval (c x) (Polynomial.X ^ (t + 2) - Polynomial.C (rs H f v)⁻¹) = 0
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    exact eq_inv_of_mul_eq_one_left (hc' x)⟩ : (q.roots.toFinset : Set ℂ))) fun x y hxy => Subtype.ext ?_
  rw [← hc x, ← hc y, Subtype.mk.inj hxy]

end forms

end N3RATL

end PartVI

noncomputable section PartVJ

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL

open N3REC Topology Set Metric MvPolynomial N3LAST N3D N3FERM

open scoped unitInterval ContinuousMap

variable {a b : ℕ}

/-- the complex sum-zero space -/
def Vs (a : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin a)) where
  carrier := {y | ∑ i, y i = 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change ∑ i, (x i + y i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, x i = 0 from hx, show ∑ i, y i = 0 from hy, add_zero]
  smul_mem' := fun c x hx => by
    change ∑ i, c * x i = 0
    rw [← Finset.mul_sum, show ∑ i, x i = 0 from hx, mul_zero]

/-- the coordinates of a point -/
def co (y : Vs a) (i : Fin a) : ℂ := y.1 i

theorem co_sum (y : Vs a) : ∑ i, co y i = 0 := y.2

/-- the point with given coordinates -/
def mkV (x : Fin a → ℂ) (h : ∑ i, x i = 0) : Vs a := ⟨WithLp.toLp 2 x, h⟩

theorem co_ext {x y : Vs a} (h : ∀ i, co x i = co y i) : x = y := Subtype.ext (PiLp.ext h)

theorem perm_sum {M : Type} [AddCommMonoid M] (s : Equiv.Perm (Fin a)) (x : Fin a → M) : ∑ i, x (s i) = ∑ i, x i := Equiv.sum_comp s x

instance vsAct : DistribMulAction (Gt a) (Vs a) where
  smul g y := mkV (fun i => co y ((sg g)⁻¹ i)) (by rw [perm_sum]; exact co_sum y)
  one_smul y := co_ext fun i => by change co y ((sg 1)⁻¹ i) = _; rw [map_one, inv_one]; rfl
  mul_smul g g' y := co_ext fun i => by change co y ((sg (g * g'))⁻¹ i) = co y ((sg g')⁻¹ ((sg g)⁻¹ i)); rw [map_mul, mul_inv_rev]; rfl
  smul_zero g := co_ext fun i => rfl
  smul_add g x y := co_ext fun i => rfl

instance vsUA : UA (Gt a) (Vs a) where
  comm g c x := co_ext fun i => rfl
  nrm g x := by
    change ‖(g • x).1‖ = ‖x.1‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact perm_sum (sg g)⁻¹ fun i => ‖co x i‖ ^ 2

/-- the real coordinates -/
abbrev Ix (a : ℕ) : Type := Fin a × Bool

instance ixAct : MulAction (Gt a) (Ix a) where
  smul g i := (sg g i.1, i.2)
  one_smul i := by change (sg 1 i.1, i.2) = i; rw [map_one]; rfl
  mul_smul g g' i := by change (sg (g * g') i.1, i.2) = _; rw [map_mul]; rfl

end N3RATL

end PartVJ

noncomputable section PartVK

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL

open N3REC Topology Set Metric MvPolynomial N3LAST N3D N3FERM HXP3T95HT N3LAT Topology.RelCWComplex AbstractSimplicialComplex Cv

open scoped unitInterval ContinuousMap Matrix

/-- an equivalence with action restricts to the fixed sets with the action of the normalizer quotient -/
theorem GEq.fxN {G A A' : Type} [Group G] [TopologicalSpace A] [TopologicalSpace A'] [MulAction G A] [MulAction G A'] (h : GEquiv G A A') (H : Subgroup G) : GEquiv (Nq H) (Fx H A) (Fx H A') := by
  obtain ⟨f, f', hf, hf', ⟨K, hK⟩, ⟨K', hK'⟩⟩ := h
  have k1 : ∀ p : I × Fx H A, K (p.1, p.2.1) ∈ Fx H A := fun p g hg => by rw [← hK, p.2.2 g hg]
  have k2 : ∀ p : I × Fx H A', K' (p.1, p.2.1) ∈ Fx H A' := fun p g hg => by rw [← hK', p.2.2 g hg]
  refine ⟨fxm f hf H, fxm f' hf' H, fun q x => ?_, fun q x => ?_, ⟨⟨⟨fun p => ⟨K (p.1, p.2.1), k1 p⟩, ?_⟩, fun x => ?_, fun x => ?_⟩, fun q t x => ?_⟩, ⟨⟨⟨fun p => ⟨K' (p.1, p.2.1), k2 p⟩, ?_⟩, fun x => ?_, fun x => ?_⟩, fun q t x => ?_⟩⟩
  · induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (hf n.1 x.1)
  · induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (hf' n.1 x.1)
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (K.apply_zero x.1)
  · exact Subtype.ext (K.apply_one x.1)
  · induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (hK n.1 t x.1)
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (K'.apply_zero x.1)
  · exact Subtype.ext (K'.apply_one x.1)
  · induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (hK' n.1 t x.1)

end N3RATL

end PartVK

noncomputable section PartVM

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL

open N3REC Topology Set Metric N3LAST N3D N3FERM HXP3T95HT N3LAT N3CANC N3SEC Topology.RelCWComplex AbstractSimplicialComplex

open scoped unitInterval ContinuousMap

section asm

variable {G : Type} [Group G] {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] [MulAction G A] [MulAction G Y]

/-- if two subgroups have the same fixed points in one space, the inclusion of the fixed sets in an equivalent space is an equivalence -/
theorem incl_eq (E : GEquiv G A Y) {H J : Subgroup G} (hJ : H ≤ J) (h : Fx H A ⊆ Fx J A) : ∃ e : Fx J Y ≃ₕ Fx H Y, ∀ x, (e x : Y) = x := by
  obtain ⟨f, f', hf, hf', ⟨K, hK⟩, ⟨K', hK'⟩⟩ := E
  have k2 : ∀ (J : Subgroup G) (p : I × Fx J Y), K' (p.1, p.2.1) ∈ Fx J Y := fun J p g hg => by rw [← hK', p.2.2 g hg]
  have m1 : ∀ y : Fx H Y, f (f' y.1) ∈ Fx J Y := fun y g hg => by
    rw [← hf, h (show f' y.1 ∈ Fx H A from fun g hg => by rw [← hf', y.2 g hg]) g hg]
  let i : C(Fx J Y, Fx H Y) := ⟨fun x => ⟨x.1, Fx_anti hJ x.2⟩, by fun_prop⟩
  let r : C(Fx H Y, Fx J Y) := ⟨fun y => ⟨f (f' y.1), m1 y⟩, by fun_prop⟩
  refine ⟨⟨i, r, ⟨⟨⟨fun p => ⟨K' (p.1, p.2.1), k2 J p⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩, ⟨⟨⟨fun p => ⟨K' (p.1, p.2.1), k2 H p⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩⟩, fun x => rfl⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (K'.apply_zero x.1)
  · exact Subtype.ext (K'.apply_one x.1)
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (K'.apply_zero x.1)
  · exact Subtype.ext (K'.apply_one x.1)

end asm

end N3RATL

end PartVM

noncomputable section PartVO

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace N3RATL

open N3SEC Topology

/-- the realization of the parking complex: barycentric coordinates on its vertices -/
def RealC (a b : ℕ) [NeZero b] : Type :=
  {t : RV a b → ℝ // (∀ v, 0 ≤ t v) ∧ ∃ s ∈ ratC a b, (∀ v, v ∉ s → t v = 0) ∧ ∑ v ∈ s, t v = 1}

instance (a b : ℕ) [NeZero b] : TopologicalSpace (RealC a b) := instTopologicalSpaceSubtype

/-- the level of a form on the complex sum-zero space -/
def Level (a : ℕ) (f : MvPolynomial (Fin a) ℂ) : Type := {x : Fin a → ℂ // ∑ i, x i = 0 ∧ MvPolynomial.eval x f = 1}

instance (a : ℕ) (f : MvPolynomial (Fin a) ℂ) : TopologicalSpace (Level a f) := instTopologicalSpaceSubtype

end N3RATL

end PartVO
