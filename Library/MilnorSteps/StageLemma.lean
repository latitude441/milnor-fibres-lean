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
public import Library.MilnorTools.SpecialPt
public import Library.MilnorTools.InnerSmulSmul
public import Library.MilnorTools.HeqOfHomotopic

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 7.2.

HAND PROOF

Lemma 7.2. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Choose representatives $H_1,\dots,H_k$ of the conjugacy classes of closed subgroups with $E_{H_i}\neq0$ in an order such that $\dim E_{H_i}$ does not decrease. Let $T_i=\bigcup_{j<i}G|\Delta|^{H_j}$, and suppose that we have a $G$-map $p\colon T_i\to Y$ that restricts to homotopy equivalences $|\Delta|^{H_j}\to Y^{H_j}$ for $j<i$. Let $H=H_i$ and $B=X_E\cap T_i$.

If $L$ is generated by $H$ and by $gH_jg^{-1}$ with $j<i$, or by $H$ and by $gHg^{-1}$ with $g\notin N_G(H)$, then $E_L\ne E$, by the order of the $H_j$. So $\dim|\Delta|^L\le s-2$, and the closure of $L$ is conjugate to some $H_j$ with $j<i$ or has $E_L=0$. It follows that $B$ is a $\Gamma$-stable subcomplex of dimension at most $s-2$, that $X'_E\subset B$, and that $X_E\cap gX_E\subset B$ for $g\notin N_G(H)$.

By the condition $p|_{X'_E}$ extends to a $\Gamma$-map $a\colon X_E\to Y_E$ that is a homotopy equivalence. The maps $a|_B$ and $p|_B$ agree on $X'_E$. The cells of $B$ outside $X'_E$ are permuted freely by $\Gamma$ and have dimension at most $s-2$, and $Y_E$ is $(s-2)$-connected. So there is a $\Gamma$-homotopy from $a|_B$ to $p|_B$ that is constant on $X'_E$. We extend it to $X_E$. This step is needed, because a point of $B$ whose stabiliser in $G$ is larger than $H$ can have a trivial stabiliser in $\Gamma$, and then it is not in $X'_E$. Its end is a $\Gamma$-map $X_E\to Y_E$ that is a homotopy equivalence and agrees with $p$ on $B$. So together with $p$ it defines a $G$-map on $T_{i+1}$. At the end we have a $G$-map $|\Delta|\to Y$ that is a homotopy equivalence on all fixed sets.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `Z3Stage.lem_stages` (Lemma 7.2). `StP E X Y H` is the condition of the lemma at `H`. The given map is a function on `X_E` with conditions only on `X'_E`, the points with a nontrivial stabiliser in `Γ`: there it is continuous and equivariant. It is a homotopy equivalence `X_{E'} → Y_{E'}` for each closed `H' > H` for which there is a group `J` with `H ≤ J ≤ N_G(H)`, `J ≤ H'` and `E_{H'} = E_J`; as `H'` is closed, it is the closure of `J`. `Closed E H` says that each larger subgroup has a smaller fixed space. The theorem is for each finite irreducible `W`, each `m ≥ 2` and each good form; `e^{2πi/D}` acts as `R`. The complex is the library model: its vertices are the coloured almost positive roots. The step of the proof for the points whose stabiliser in `G` is larger than `H`, but whose stabiliser in `Γ` is trivial, is `Z3Stage.fix`.
  AI reader verdict: SAME as the printed statement 7.2: The same condition for all closed H with s >= 1 and the same conclusion; the condition is a premise in print also. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option autoImplicit false


noncomputable section

namespace Z3Stage

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap Fr1G3 Fr1Q Metric TauCeti HXP3T95HT AbstractSimplicialComplex

open scoped unitInterval ContinuousMap

section fixs

variable {N : Type} [Group N] [Finite N] {Z T : Type} [TopologicalSpace Z] [T2Space Z] [MulAction N Z] [ContinuousConstSMul N Z] [CWComplex (univ : Set Z)]
  [TopologicalSpace T] [Nonempty T] [MulAction N T] [ContinuousConstSMul N T]

set_option maxHeartbeats 1600000 in
/-- **The correction of a map on free cells of low dimension** (steps (2) and (3) of the hand proof). `F` is an equivariant map, `g` an equivariant map on the invariant set `A`, equal to `F` at the points with a nontrivial
stabilizer, and these are in `A`. Each free cell is either in `A` and of dimension `n < q`, or its open cell does not meet `A`. The homotopy groups of the target vanish below `q`. Then `F` is equivariantly homotopic to a map
that is `g` on `A`. -/
theorem fix (c : NCW N Z) (q M : ℕ) (hT : ∀ k < q, ∀ t : T, Subsingleton (HomotopyGroup (Fin k) T t)) (hM : ∀ n ≥ M, IsEmpty (cell (univ : Set Z) n))
    (A : Set Z) (inv : ∀ (n : N), ∀ x ∈ A, n • x ∈ A)
    (hA : ∀ (n : ℕ) (j : cell (univ : Set Z) n), cst c j = ⊥ → (n + 1 ≤ q ∧ ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n j y ∈ A) ∨ ∀ y ∈ ball (0 : Fin n → ℝ) 1, map n j y ∉ A)
    (hX : ∀ x : Z, Mk (N := N) x → x ∈ A) (F : C(Z, T)) (hF : Eqv N F) (g : Z → T) (cg : ContinuousOn g A) (eg : ∀ (n : N), ∀ x ∈ A, g (n • x) = n • g x) (hg : ∀ x : Z, Mk (N := N) x → g x = F x) :
    ∃ F' : C(Z, T), Eqv N F' ∧ (∀ x ∈ A, F' x = g x) ∧ GHo N F F' := by
  classical
  let Q : Z → C(I, T) → Prop := fun x p => p 0 = F x ∧ (x ∈ A → p 1 = g x) ∧ (Mk (N := N) x → ∀ t, p t = F x)
  obtain ⟨P, e1, -, e3⟩ := c.eca.ece Q (fun n x p hp => by
      have im : Mk (N := N) (n • x) → Mk (N := N) x := fun h => by have := h.sm n⁻¹; rwa [inv_smul_smul] at this
      refine ⟨by change n • p 0 = _; rw [hp.1, hF], fun h => ?_, fun h t => by change n • p t = _; rw [hp.2.2 (im h), hF]⟩
      have hx : x ∈ A := by have := inv n⁻¹ _ h; rwa [inv_smul_smul] at this
      change n • p 1 = _; rw [hp.2.1 hx, eg n x hx])
    (fun x => ContinuousMap.const _ (F x)) (continuousOn_empty _) (fun _ _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)) M (sub_skel M hM)
    (fun n j F0 f1 f2 f3 _ => by
      have cκ : ContinuousOn (map n j) (closedBall (0 : Fin n → ℝ) 1) := continuousOn n j
      have cF0 : ContinuousOn (fun y => F0 (map n j y)) (sphere (0 : Fin n → ℝ) 1) := f1.comp (cκ.mono sphere_subset_closedBall) fun y hy => cell_sph n j hy
      by_cases hst : cst c j = ⊥
      · have nmk : ∀ y ∈ ball (0 : Fin n → ℝ) 1, ¬ Mk (N := N) (map n j y) := fun y hy ⟨k, hk, h⟩ => by
          have h1 : k ∈ MulAction.stabilizer N (map n j y) := h
          rw [stab_cell c j hy, hst] at h1
          exact hk (Subgroup.mem_bot.1 h1)
        have fx1 : ∀ (p : C(I, T)), p ∈ Fx (c.eca.st n j) C(I, T) := fun p k hk => by
          have h1 : k ∈ cst c j := hk
          rw [hst] at h1; rw [Subgroup.mem_bot.1 h1, one_smul]
        have fin : ∀ φ : (Fin n → ℝ) → C(I, T), (∀ y ∈ sphere (0 : Fin n → ℝ) 1, φ y = F0 (map n j y)) → (∀ y ∈ ball (0 : Fin n → ℝ) 1, φ y 0 = F (map n j y) ∧ (map n j y ∈ A → φ y 1 = g (map n j y))) →
            ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, φ y ∈ Fx (c.eca.st n j) C(I, T) ∧ Q (map n j y) (φ y) := fun φ h1 h2 y hy => by
          refine ⟨fx1 _, ?_⟩
          rw [← ball_union_sphere] at hy
          rcases hy with hy | hy
          · exact ⟨(h2 y hy).1, (h2 y hy).2, fun h => absurd h (nmk y hy)⟩
          · rw [h1 y hy]; exact f3 _ (cell_sph n j hy)
        rcases hA n j hst with ⟨hnq, hin⟩ | hout
        ·
          have cT : Continuous fun v : Fin (n + 1) → ℝ => Fin.tail v := continuous_pi fun i => continuous_apply _
          have nrm : ∀ v : Fin (n + 1) → ℝ, ‖v‖ ≤ 1 ↔ |v 0| ≤ 1 ∧ ‖Fin.tail v‖ ≤ 1 := fun v => by
            rw [pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ]; rfl
          have nrl : ∀ v : Fin (n + 1) → ℝ, ‖v‖ < 1 ↔ |v 0| < 1 ∧ ‖Fin.tail v‖ < 1 := fun v => by
            rw [pi_norm_lt_iff zero_lt_one, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_succ]; rfl
          let s : ℝ → I := fun r => projIcc 0 1 zero_le_one ((r + 1) / 2)
          have cs : Continuous s := continuous_projIcc.comp (by fun_prop)
          have s0 : s (-1) = 0 := by change projIcc 0 1 zero_le_one (((-1 : ℝ) + 1) / 2) = 0; rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num]; exact projIcc_left zero_le_one
          have s1 : s 1 = 1 := by change projIcc 0 1 zero_le_one (((1 : ℝ) + 1) / 2) = 1; rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num]; exact projIcc_right zero_le_one
          have st : ∀ t : I, s (2 * (t : ℝ) - 1) = t := fun t => by
            change projIcc 0 1 zero_le_one ((2 * (t : ℝ) - 1 + 1) / 2) = t
            rw [show (2 * (t : ℝ) - 1 + 1) / 2 = t by ring]; exact projIcc_val _ t
          let G : (Fin (n + 1) → ℝ) → T := fun v => if v 0 = -1 then F (map n j (Fin.tail v)) else if v 0 = 1 then g (map n j (Fin.tail v)) else F0 (map n j (Fin.tail v)) (s (v 0))
          let S1 : Set (Fin (n + 1) → ℝ) := {v | v 0 = -1 ∧ ‖Fin.tail v‖ ≤ 1}
          let S2 : Set (Fin (n + 1) → ℝ) := {v | v 0 = 1 ∧ ‖Fin.tail v‖ ≤ 1}
          let S3 : Set (Fin (n + 1) → ℝ) := {v | |v 0| ≤ 1 ∧ ‖Fin.tail v‖ = 1}
          have k1 : IsClosed S1 := (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_le cT.norm continuous_const)
          have k2 : IsClosed S2 := (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_le cT.norm continuous_const)
          have k3 : IsClosed S3 := (isClosed_le (continuous_apply (0 : Fin (n + 1))).abs continuous_const).inter (isClosed_eq cT.norm continuous_const)
          have G3 : ∀ v ∈ S3, G v = F0 (map n j (Fin.tail v)) (s (v 0)) := fun v hv => by
            have hs : Fin.tail v ∈ sphere (0 : Fin n → ℝ) 1 := mem_sphere_zero_iff_norm.2 hv.2
            have h3 := f3 _ (cell_sph n j hs)
            by_cases a1 : v 0 = -1
            · refine (if_pos a1).trans ?_; rw [a1, s0]; exact h3.1.symm
            · by_cases a2 : v 0 = 1
              · refine (if_neg a1).trans ((if_pos a2).trans ?_); rw [a2, s1]; exact (h3.2.1 (hin _ (sphere_subset_closedBall hs))).symm
              · exact (if_neg a1).trans (if_neg a2)
          have c1 : ContinuousOn G S1 := by
            have h1 : ContinuousOn (fun v : Fin (n + 1) → ℝ => F (map n j (Fin.tail v))) S1 := F.continuous.comp_continuousOn (cκ.comp cT.continuousOn fun v hv => mem_closedBall_zero_iff.2 hv.2)
            exact h1.congr fun v hv => if_pos hv.1
          have c2 : ContinuousOn G S2 := by
            have h1 : ContinuousOn (fun v : Fin (n + 1) → ℝ => g (map n j (Fin.tail v))) S2 := cg.comp (cκ.comp cT.continuousOn fun v hv => mem_closedBall_zero_iff.2 hv.2) fun v hv => hin _ (mem_closedBall_zero_iff.2 hv.2)
            exact h1.congr fun v hv => (if_neg (by rw [hv.1]; norm_num)).trans (if_pos hv.1)
          have c3 : ContinuousOn G S3 := by
            have h1 : ContinuousOn (fun v : Fin (n + 1) → ℝ => F0 (map n j (Fin.tail v))) S3 := cF0.comp cT.continuousOn fun v hv => mem_sphere_zero_iff_norm.2 hv.2
            have h2 : ContinuousOn (fun v : Fin (n + 1) → ℝ => F0 (map n j (Fin.tail v)) (s (v 0))) S3 := by
              rw [continuousOn_iff_continuous_domRestrict] at h1 ⊢
              exact h1.eval (cs.comp ((continuous_apply (0 : Fin (n + 1))).comp continuous_subtype_val))
            exact h2.congr G3
          have cov : sphere (0 : Fin (n + 1) → ℝ) 1 ⊆ (S1 ∪ S2) ∪ S3 := fun v hv => by
            have h1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
            have h2 := (nrm v).1 h1.le
            by_cases h3 : ‖Fin.tail v‖ = 1
            · exact Or.inr ⟨h2.1, h3⟩
            · have h4 : |v 0| = 1 := by
                by_contra h5
                exact absurd h1 (ne_of_lt ((nrl v).2 ⟨lt_of_le_of_ne h2.1 h5, lt_of_le_of_ne h2.2 h3⟩))
              rcases (abs_eq zero_le_one).1 h4 with h5 | h5
              · exact Or.inl (Or.inr ⟨h5, h2.2⟩)
              · exact Or.inl (Or.inl ⟨h5, h2.2⟩)
          obtain ⟨ψ, cψ, hψ⟩ := sph_ext q hT (n + 1) hnq G (((c1.union_of_isClosed c2 k1 k2).union_of_isClosed c3 (k1.union k2) k3).mono cov)
          let u : (Fin n → ℝ) × I → Fin (n + 1) → ℝ := fun p => Fin.cons (2 * (p.2 : ℝ) - 1) p.1
          have cu : Continuous u := continuous_pi fun i => by
            refine Fin.cases ?_ (fun i => ?_) i
            · change Continuous fun p : (Fin n → ℝ) × I => 2 * (p.2 : ℝ) - 1; fun_prop
            · change Continuous fun p : (Fin n → ℝ) × I => p.1 i; fun_prop
          have u0 : ∀ p, u p 0 = 2 * (p.2 : ℝ) - 1 := fun p => rfl
          have ut : ∀ p, Fin.tail (u p) = p.1 := fun p => rfl
          have ua : ∀ p, |u p 0| ≤ 1 := fun p => by rw [u0, abs_le]; constructor <;> linarith [p.2.2.1, p.2.2.2]
          have ub : ∀ p : (Fin n → ℝ) × I, ‖p.1‖ ≤ 1 → u p ∈ closedBall (0 : Fin (n + 1) → ℝ) 1 := fun p hp => mem_closedBall_zero_iff.2 ((nrm _).2 ⟨ua p, by rw [ut]; exact hp⟩)
          have us : ∀ p : (Fin n → ℝ) × I, ‖p.1‖ ≤ 1 → (|u p 0| = 1 ∨ ‖p.1‖ = 1) → u p ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := fun p hp h => by
            refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (ub p hp)) ?_)
            by_contra h1
            have h2 := (nrl _).1 (not_le.1 h1)
            rcases h with h | h
            · exact absurd h h2.1.ne
            · exact absurd h h2.2.ne
          let Φ : C(closedBall (0 : Fin n → ℝ) 1, C(I, T)) := ContinuousMap.curry ⟨fun p : closedBall (0 : Fin n → ℝ) 1 × I => ψ (u (p.1.1, p.2)), by
            exact cψ.comp_continuous (cu.comp (by fun_prop)) fun p => ub _ (mem_closedBall_zero_iff.1 p.1.2)⟩
          have hΦ : ∀ (y : closedBall (0 : Fin n → ℝ) 1) (t : I), Φ y t = ψ (u (y.1, t)) := fun y t => rfl
          let φ : (Fin n → ℝ) → C(I, T) := fun y => if hy : y ∈ closedBall (0 : Fin n → ℝ) 1 then Φ ⟨y, hy⟩ else ContinuousMap.const _ (F (map n j y))
          have hφ : ∀ y (hy : y ∈ closedBall (0 : Fin n → ℝ) 1), φ y = Φ ⟨y, hy⟩ := fun y hy => dite_eq_left hy
          have hsph : ∀ y ∈ sphere (0 : Fin n → ℝ) 1, φ y = F0 (map n j y) := fun y hy => by
            have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
            rw [hφ y (sphere_subset_closedBall hy)]
            refine ContinuousMap.ext fun t => ?_
            rw [hΦ, hψ _ (us (y, t) hy1.le (Or.inr hy1)), G3 _ ⟨ua (y, t), hy1⟩]
            change F0 (map n j y) (s (2 * (t : ℝ) - 1)) = _; rw [st]
          refine ⟨φ, ?_, hsph, fin φ hsph fun y hy => ?_⟩
          · rw [continuousOn_iff_continuous_domRestrict]
            exact Φ.continuous.congr fun y => (hφ y.1 y.2).symm
          · have hy' := ball_subset_closedBall hy
            have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy'
            have w0 : u (y, 0) 0 = -1 := by rw [u0]; norm_num
            have w1 : u (y, 1) 0 = 1 := by rw [u0]; norm_num
            rw [hφ y hy']
            refine ⟨?_, fun _ => ?_⟩
            · rw [hΦ, hψ _ (us (y, 0) hy1 (Or.inl (by rw [w0]; norm_num)))]; exact if_pos w0
            · rw [hΦ, hψ _ (us (y, 1) hy1 (Or.inl (by rw [w1]; norm_num)))]; exact (if_neg (by rw [w1]; norm_num)).trans (if_pos w1)
        ·
          let f : C(closedBall (0 : Fin n → ℝ) 1, T) := ⟨fun y => F (map n j y), F.continuous.comp (cκ.comp_continuous continuous_subtype_val fun y => y.2)⟩
          have c1 : Continuous fun y : (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (closedBall (0 : Fin n → ℝ) 1)) => F0 (map n j y.1.1) :=
            cF0.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2
          let H : C(I × (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (closedBall (0 : Fin n → ℝ) 1)), T) := ⟨fun p => F0 (map n j p.2.1.1) p.1, (c1.comp continuous_snd).eval continuous_fst⟩
          obtain ⟨K, l1, l2⟩ := hasHomotopyExtensionProperty_sphere_closedBall (E := Fin n → ℝ) f H fun y => (f3 _ (cell_sph n j y.2)).1
          let K' : C(closedBall (0 : Fin n → ℝ) 1, C(I, T)) := (K.comp ⟨fun p : closedBall (0 : Fin n → ℝ) 1 × I => (p.2, p.1), by fun_prop⟩).curry
          let φ : (Fin n → ℝ) → C(I, T) := fun y => if hy : y ∈ closedBall (0 : Fin n → ℝ) 1 then K' ⟨y, hy⟩ else ContinuousMap.const _ (F (map n j y))
          have hφ : ∀ y (hy : y ∈ closedBall (0 : Fin n → ℝ) 1), φ y = K' ⟨y, hy⟩ := fun y hy => dite_eq_left hy
          have hsph : ∀ y ∈ sphere (0 : Fin n → ℝ) 1, φ y = F0 (map n j y) := fun y hy => by
            rw [hφ y (sphere_subset_closedBall hy)]
            exact ContinuousMap.ext fun t => l2 t ⟨⟨y, sphere_subset_closedBall hy⟩, hy⟩
          refine ⟨φ, ?_, hsph, fin φ hsph fun y hy => ⟨?_, fun h => absurd h (hout y hy)⟩⟩
          · rw [continuousOn_iff_continuous_domRestrict]
            exact K'.continuous.congr fun y => (hφ y.1 y.2).symm
          · rw [hφ y (ball_subset_closedBall hy)]; exact l1 ⟨y, ball_subset_closedBall hy⟩
      ·
        obtain ⟨⟨k, hk⟩, hk0⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hst
        have hk1 : k ≠ 1 := fun h => hk0 (Subtype.ext h)
        have mk : ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, Mk (N := N) (map n j y) := fun y hy => ⟨k, hk1, c.eca.st_fix n j y hy k hk⟩
        refine ⟨fun y => ContinuousMap.const _ (F (map n j y)), ?_, fun y hy => ?_, fun y hy => ⟨fun k' hk' => ?_, rfl, fun _ => (hg _ (mk y hy)).symm, fun _ _ => rfl⟩⟩
        · exact (ContinuousMap.const' (X := I) (Y := T)).continuous.comp_continuousOn (F.continuous.comp_continuousOn cκ)
        · exact ContinuousMap.ext fun t => ((f3 _ (cell_sph n j hy)).2.2 (mk y (sphere_subset_closedBall hy)) t).symm
        · refine ContinuousMap.ext fun t => ?_
          change k' • F (map n j y) = F (map n j y)
          rw [← hF, c.eca.st_fix n j y hy k' hk'])
  refine ⟨⟨fun x => P x 1, P.continuous.eval continuous_const⟩, fun n x => ?_, fun x hx => (e3 x).2.1 hx, ⟨⟨⟨fun p => P p.2 p.1, (P.continuous.comp continuous_snd).eval continuous_fst⟩, fun x => (e3 x).1, fun x => rfl⟩, fun n t x => ?_⟩⟩
  · change P (n • x) 1 = n • P x 1; rw [e1]; rfl
  · change P (n • x) t = n • P x t; rw [e1]; rfl

end fixs

section cond

variable {G : Type} [Group G] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E]

/-- the closed subgroup `J` is generated, up to closure, by `H` and elements of `N_G(H)`: it contains a group `J₀` between `H` and `N_G(H)` with the same fixed space -/
def Gen (H J : Subgroup G) : Prop := ∃ J0 : Subgroup G, H ≤ J0 ∧ J0 ≤ Subgroup.normalizer (H : Set G) ∧ J0 ≤ J ∧ EH E J = EH E J0

/-- **The condition of lem:stages at `H`**: each `N_G(H)/H`-map on the points of `X^H` with a nontrivial stabilizer in `N_G(H)/H`, which is a homotopy equivalence `X^J → Y^J` for each closed `J > H` that is generated up to closure by `H`
and elements of `N_G(H)`, extends to an `N_G(H)/H`-map `X^H → Y^H` that is a homotopy equivalence -/
def StP (X Y : Type) [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] (H : Subgroup G) : Prop :=
  ∀ g : Fx H X → Fx H Y, ContinuousOn g {x | Mk (N := Nq H) x} → (∀ (n : Nq H) (x : Fx H X), Mk (N := Nq H) x → g (n • x) = n • g x) →
    (∀ J : Subgroup G, H < J → Closed E J → Gen E H J → HE g {x : Fx H X | x.1 ∈ Fx J X} {y : Fx H Y | y.1 ∈ Fx J Y}) →
    ∃ F : C(Fx H X, Fx H Y), Eqv (Nq H) F ∧ (∀ x, Mk (N := Nq H) x → F x = g x) ∧ ∃ e : Fx H X ≃ₕ Fx H Y, e.toFun = F

variable {E}

/-- a subgroup is `Closed` if and only if it contains every element that is the identity on its fixed space (the words of the paper) -/
theorem closed_iff [FiniteDimensional ℂ E] (H : Subgroup G) : Closed E H ↔ ∀ g : G, (∀ y ∈ EH E H, g • y = y) → g ∈ H := by
  constructor
  · intro h g hg
    by_contra hn
    have h1 : H < H ⊔ Subgroup.zpowers g := lt_of_le_of_ne le_sup_left fun e => hn (e ▸ (le_sup_right : _ ≤ H ⊔ Subgroup.zpowers g) (Subgroup.mem_zpowers g))
    have h2 : EH E H ≤ EH E (H ⊔ Subgroup.zpowers g) := fun y hy => by
      have h3 : H ⊔ Subgroup.zpowers g ≤ MulAction.stabilizer G y := sup_le (fun k hk => hy k hk) ((Subgroup.zpowers_le).2 (hg y hy))
      exact fun k hk => h3 hk
    exact absurd (Submodule.finrank_mono h2) (not_le.2 (h _ h1))
  · intro h J hJ
    have h1 : EH E J ≤ EH E H := fun y hy k hk => hy k (hJ.le hk)
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h1 fun e => ?_)
    obtain ⟨g, hg, hn⟩ := SetLike.exists_of_lt hJ
    exact hn (h g fun y hy => (e ▸ hy : y ∈ EH E J) g hg)

end cond

section step

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]
  {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **The step that the printed proof leaves out**: the condition of lem:stages at a closed `H` gives the stage with the prescribed map on ALL points whose stabilizer in `G` is larger than `H` -/
theorem stok_of_stp {c : NCW G X} {b : ℕ → ℕ} (R : RecD c (dm E) b) {H : Subgroup G} (hcl : Closed E H) (wY : Nonempty (Fx H Y ≃ₕ Wdg (b (dm E H)) (dm E H - 1))) (hs : StP E X Y H) : StOK X Y H := by
  classical
  refine stage_sp H fun g hg he => ?_
  have nY : Nonempty (Fx H Y) := ne_of_wedge wY
  obtain ⟨y0⟩ := id nY
  let A : Set (Fx H X) := Subtype.val ⁻¹' Sg H X
  have inv : ∀ n : Nq H, ∀ a ∈ A, n • a ∈ A := fun n a ha => @NCW.Sub.set_inv (Nq H) _ (Fx H X) _ _ _ _ (cwF c H) (ncwF c H) (sgS c H) n a ha
  let g0 : Fx H X → Fx H Y := fun x => if h : x ∈ A then (g ⟨x, h⟩ : Fx H Y) else y0
  have hg0 : ∀ x (h : x ∈ A), g0 x = g ⟨x, h⟩ := fun x h => dite_eq_left h
  have cg : ContinuousOn g0 A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr fun x => (hg0 x.1 x.2).symm
  have eg : ∀ (n : Nq H), ∀ x ∈ A, g0 (n • x) = n • g0 x := fun n x hx => by rw [hg0 x hx, hg0 _ (inv n x hx)]; exact hg n x hx _
  have hX : ∀ x : Fx H X, Mk (N := Nq H) x → x ∈ A := fun x ⟨n, hn, h⟩ => ns_sg H x n hn h
  obtain ⟨F1, a1, a2, e, ae⟩ := hs g0 (cg.mono hX) (fun n x hx => eg n x (hX x hx)) fun J hJ _ _ => by
    obtain ⟨e, h⟩ := he J hJ
    refine ⟨((fxJh hJ.le).symm.toHomotopyEquiv.trans (e.trans (fxJh hJ.le).toHomotopyEquiv) : (Subtype.val ⁻¹' Fx J X : Set (Fx H X)) ≃ₕ (Subtype.val ⁻¹' Fx J Y : Set (Fx H Y))), fun x => Subtype.ext ?_⟩
    have hx : x.1 ∈ A := Fx_sub_Sg hJ x.2
    rw [hg0 x.1 hx]
    exact h ⟨x.1.1, x.2⟩
  let _ : CWComplex (univ : Set (Fx H X)) := cwF c H
  let cA : NCW (Nq H) (Fx H X) := ncwF c H
  have hM : ∀ n ≥ dm E H, IsEmpty (cell (univ : Set (Fx H X)) n) := fun n hn => ⟨fun e => by have := R.dim H n (upc c H e).1 (upc c H e).2; omega⟩
  obtain ⟨F', b1, b2, b3⟩ := fix cA (dm E H - 1) (dm E H) (pi_of_wedge wY) hM A inv (fun n j hj => by
      by_cases h : H < cst c (upc c H j).1
      · left
        have h1 := R.dim _ n (upc c H j).1 le_rfl
        have h2 := hcl _ h
        refine ⟨by omega, fun y hy => ?_⟩
        change H < MulAction.stabilizer G (map n j y : Fx H X).1
        rw [upc_map c H j hy]
        exact lt_of_lt_of_le h fun k hk => c.eca.st_fix n _ y hy k hk
      · right
        intro y hy hyA
        have h1 : H < MulAction.stabilizer G (map n j y : Fx H X).1 := hyA
        rw [upc_map c H j (ball_subset_closedBall hy), stab_cell c _ hy] at h1
        exact h h1) hX F1 a1 g0 cg eg (fun x hx => (a2 x hx).symm)
  obtain ⟨e', he'⟩ := he_congr e F' (ae ▸ b3.hom)
  exact ⟨F', b1, fun x => (b2 x.1 x.2).trans (hg0 x.1 x.2), e', he'⟩

end step

section all

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]
  {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

/-- **lem:stages for a complex with the fixed sets of the paper** (each `X^H` a wedge of `b^s` spheres of dimension `s - 1`, `s = dim E_H`) -/
theorem stages {b : ℕ} (hb : 1 ≤ b) {f : E → ℂ} [Iv G f] (hf : PolF (b + 1) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (c : NCW G X) (h0E : 0 < Module.finrank ℂ E) (R0 : RecD c (dm E) fun q => b ^ q) (hs : ∀ H : Subgroup G, Closed E H → 1 ≤ dm E H → StP E X (Lv f) H) : GEquiv G X (Lv f) := by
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
  have wL : ∀ H : Subgroup G, 0 < δ H → Nonempty (Fx H (Lv f) ≃ₕ Wdg (b ^ δ H) (δ H - 1)) := fun H h => by
    obtain ⟨e2⟩ := lv_wed H hf' nd h
    rw [← ht] at e2
    exact ⟨e2⟩
  have wY : ∀ H : Subgroup G, 0 < δ H → Nonempty (Fx H Y ≃ₕ Wdg (b ^ δ H) (δ H - 1)) := fun H h => by
    obtain ⟨e1⟩ := E0.fxe H
    obtain ⟨e2⟩ := wL H h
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
    · exact stok_transfer c c' H M dX E0 (stok_of_stp R0 hcl (wL H h0) (hs H hcl h0))
    · push Not at hcl
      obtain ⟨J, hJ, hd⟩ := hcl
      have hdJ : δ J = δ H := le_antisymm (mono hJ.le) hd
      have hE : EH E J = EH E H := Submodule.eq_of_le_of_finrank_eq (eH hJ.le) hdJ
      have hL : Fx H (Lv f) ⊆ Fx J (Lv f) := fun x hx => by
        have h1 : x.1 ∈ EH E J := by rw [hE]; exact fun g hg => congrArg Subtype.val (hx g hg)
        exact fun g hg => Subtype.ext (h1 g hg)
      exact stage_open' H R0 c' (wY H h0) hJ hdJ h0 (incl_eq E0 hJ.le hL)
  exact (gequiv_of_stages c c' M dX dY st).trans E0.symm

end all

section main

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor AbstractSimplicialComplex

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- **lem:stages** (paper Z, oddexc1.tex, 18-20), for every finite irreducible `W` and every `m ≥ 2`: if the condition `StP` holds at each closed `H ≤ W × μ_D` with a fixed space of dimension at least 1, then `|CPF^(m)(W)|` and `{f = 1}` are
`W × μ_D`-homotopy equivalent. Hand proof (with the step that the printed proof leaves out) and fidelity: the head of the file. -/
theorem lem_stages (hA : IsFull A) (hI : IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (hs : ∀ H : Subgroup (GD χ m), Closed E H → 1 ≤ dm E H → StP E (Xc A) (Lv f) H) :
    GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) := by
  classical
  have hB : Nonempty B := hI.1
  have h0 : 0 < Module.finrank ℂ E := by
    rw [← L.finrank_eq, Module.finrank_baseChange, Module.finrank_finsupp_self]
    exact Fintype.card_pos
  refine (subdiv (G := GD χ m) (K := KA A) (KA_cx A hI (by omega))).symm.trans ?_
  exact stages (b := m * χ.order + 1) (by omega) hf nd (rlN (GD χ m) (KA A)) h0 (cpf_recD hL A hA hI hm) hs

end main

end Z3Stage

end
